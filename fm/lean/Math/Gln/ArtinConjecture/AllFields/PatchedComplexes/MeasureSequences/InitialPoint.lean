import Gln.ArtinConjecture.AllFields.PatchedComplexes.MeasureSequences.Defs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.Continuation
import Gln.ArtinConjecture.AllFields.PatchedComplexes.MeasureSequences.Katz
import Gln.ArtinConjecture.AllFields.PatchedComplexes.MeasureSequences.InitialPointOperator
import Gln.ArtinConjecture.AllFields.PatchedComplexes.MeasureSequences.InitialPointWord
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Completion
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Basic
namespace ArtinAllFields.CyclicPatchedModules.MeasureSequences
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n N : ℕ} {O C : Type} [CommRing O] [IsCoef p O] [CommRing C]
  {Pa : Patched E O} {Th : Theory E O}

private theorem exists_linear {A M M' : Type} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M'] (f : M → M')
    (h : ∀ (c : A) a b, f (c • a + b) = c • f a + f b) : ∃ g : M →ₗ[A] M', ∀ a, g a = f a :=
  ⟨⟨⟨f, by simpa using h 1⟩, fun c a => by simpa [show f 0 = 0 by simpa using h 1 0 0] using h c a 0⟩, fun _ => rfl⟩

set_option maxHeartbeats 600000 in
theorem exists_vanishes (H : IsReal Pa Th) (deep : S.IsDeep) {𝔰 : Ideal (S.𝔸 O (n + 2))} {θ : S.BoundedMeasures 𝔰} (hθ : Th.IsKatz θ) [IsLocalRing C] [IsArtinianRing C] [FFinite p C]
    {k : ℕ} {z : List (S.LevelClassGroup → S.𝔸 O k)} {y : (ℕ → S.𝔸 O (n + 2)) →+* C} (h : Pa.IsGoodPt z (fun _ => true) (.id _) y) {w}
    (hw : Pa.IsMoveWord z (fun _ => true) (.id _) y w) (on : Th.IsPointOfSheet (base y)) (cen : (base y).centre = 𝔰) :
    ∃ (M : ℕ → Iwasawa (S.𝔸 O (n + 2)) S.LevelClassGroup) (d : _), IsUnit (y d) ∧ (∀ m, Vanishes θ (base y) (M m)) ∧
      ∀ l r, OperatorCalculus.Val y (Pa.onSeq (.id _) (fun _ => true) w) (topDeg F (n + 2)) (zs Pa l) r → y d * r = y (integralSequence M l) := by
  subst cen
  have : CA.IsCNL (S.𝔸 O (n + 2)) := {}
  have nil : S.Nil (base y) := AdicCompletionLimits.nil_of_isArtinianRing on.near.seed
  have bot : Pa.toEnds.T (fun _ => true) (base y) = ⊥ := (H.gives.T_eq h.large _ nil).symm.trans
    (le_bot_iff.1 (le_sup_left.trans ((H.partI.le_sheet h.large on.near).trans on.eq_bot.le)))
  obtain ⟨z', b, c, hz, uc, cZ, ⟨cW, sp, vc, iW, iZ⟩, un⟩ := exists_seed_unit H.imports h hw nil
  obtain ⟨u, φ, uu, v₁, v₂⟩ := InitialPointOperator.exists_coeff_seq cZ (by
    obtain ⟨L, hL⟩ := OperatorCalculus.Lift.exists_const ℕ ((Pa.ch (.id (S.Tor (n + 2)))).Y (S.ends (fun _ => true) (n + 2)))
    rw [← cZ.ideal_lift (x := y) L, hL]; exact iZ.trans bot)
  obtain ⟨a, rd⟩ := InitialPointOperator.exists_read cW sp vc uc (iW.trans bot)
  let W (m) := Pa.on (.id (S.Tor (n + 2))) (fun _ => true) (w m) ^ a
  rw [Patched.onSeq, ArtinAllFieldsProofs.ColonsAlongFlatMaps.seq_pow] at rd
  obtain ⟨ud, rd⟩ := rd _ (v₂ fun m => W m * W m)
  obtain ⟨Z, hZ⟩ := exists_linear (A := S.𝔸 O (n + 2))
    (fun l : LocallyConstant S.LevelClassGroup (S.𝔸 O (n + 2)) => End.of ((Pa.ch (.id (S.Tor (n + 2)))).Z (S.ends (fun _ => true) (n + 2)) S l)) fun c l l' =>
    ((H.imports.at' h.large.toFull (S.Tor (n + 2))).basic (.id _) _ (CyclicPatchedModules.isSupport_ends _)).linear S le_rfl c l l' (isLetter_lc l) (isLetter_lc l')
  choose M hM using fun m => exists_meas (φ ∘ₗ LinearMap.mulRight _ (W m) ∘ₗ LinearMap.mulLeft _ (W m) ∘ₗ Z)
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, hZ] at hM
  refine ⟨M, _, isUnit_of_mul_isUnit_right ud, fun m => vanishes_sandwich H h.large deep hθ on rfl (w := (List.replicate a (w m)).flatten) hz (fun l hl => ?_) uu fun l lc => ?_, fun l r v => ?_⟩
  · obtain ⟨_, h₁, h₂⟩ := List.mem_flatten.1 hl
    obtain rfl := List.eq_of_mem_replicate h₁
    exact ⟨hw.letter m l h₂, un m l h₂⟩
  · erw [hM m ⟨l, lc⟩]
    convert v₁ _ using 1
    simp only [W, Patched.on, Chains.word, List.map_append, List.prod_append, List.map_cons, List.prod_cons, List.map_flatten, List.prod_flatten,
      List.map_replicate, List.prod_replicate]; rfl
  · have q := rd _ r v
    rw [zs, ArtinAllFieldsProofs.ColonsAlongFlatMaps.seq_mul, ArtinAllFieldsProofs.ColonsAlongFlatMaps.seq_mul] at q
    replace q := q.iff.1 (v₂ _)
    rw [iZ.trans bot, Ideal.mem_bot, sub_eq_zero] at q
    unfold integralSequence; simp only [hM]
    exact uu.mul_left_cancel (Eq.trans ((mul_assoc _ _ _).symm.trans (mul_comm _ _)) q)

end ArtinAllFields.CyclicPatchedModules.MeasureSequences
