import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.SpecialPointDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.MovedPoint
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.InitialPoint
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.Katz
import Gln.ArtinConjecture.AllFields.PatchedComplexes.MovedPoints.Tower
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Ends.Sheet
open scoped ArtinAllFields.CyclicPatchedModules.MovedPoints
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.S1
open ArtinAllFields ArtinAllFields.CyclicPatchedModules CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N k : ℕ} {O Γ R : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] {Pa : Patched E O} {z : List (S.LevelClassGroup → S.𝔸 O (k + 1))}

theorem exists_low [IsLocalRing R] {δ : S.Tor (k + 1) →ₜ* Γ} {y : (ℕ → Iwasawa O Γ) →+* R} {𝔰}
    (w : Pa.IsSeedWord (.id _) 𝔰 z) (ul : IsUltra 𝔰 (movedPointPullback y δ)) (hc : ((base y).pull δ).centre = 𝔰) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (x : Pt O (S.Tor (k + 1)) B) (G : UltraRing B →+* R) (h : B →+* R),
      x.Flat ∧ x.centre = 𝔰 ∧ IsLocalHom h ∧ h = G.comp (algebraMap B _) ∧ x.map h = (base y).pull δ ∧
        movedPointPullback y δ = G.comp (OperatorCalculus.ultra x) := by
  obtain ⟨hP, g, hg⟩ := ul
  obtain ⟨B, _, _, _, f, e, fl, loc, he⟩ := MovedPoints.ultra_compl (A := Localization.AtPrime 𝔰)
  let a := algebraMap (S.𝔸 O (k + 1)) (Localization.AtPrime 𝔰)
  have hy (s : ℕ → S.𝔸 O (k + 1)) : movedPointPullback y δ s = g (UltraRing.mk fun m => a (s m)) := by rw [hg]; rfl
  have hb (s : S.𝔸 O (k + 1)) : (base y).pull δ s = g (algebraMap _ _ (a s)) := by
    rw [UltraRing.algebraMap_eq]; exact hy fun _ => s
  have hgm : (maximalIdeal (UltraRing (Localization.AtPrime 𝔰))).map g ≤ maximalIdeal R := by
    rw [UltraRing.maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, Ideal.map_map,
      Ideal.map_le_iff_le_comap]
    intro s hs
    have : s ∈ ((base y).pull δ).centre := hc.symm ▸ hs
    rw [Ideal.mem_comap, RingHom.comp_apply, RingHom.comp_apply, ← hb]
    exact this
  have : IsLocalHom g := ((IsLocalRing.local_hom_TFAE g).out 1 3).2 hgm
  let x : Pt O (S.Tor (k + 1)) B := f.comp a
  let G : UltraRing B →+* R := g.comp e.symm.toRingHom
  have hG : G.comp (OperatorCalculus.ultra x) = movedPointPullback y δ := RingHom.ext fun s => by
    have := he fun m => a (s m)
    rw [hy]
    show g (e.symm _) = _
    congr 1
    rw [RingEquiv.symm_apply_eq, this]; rfl
  have : IsLocalHom e.symm.toRingHom := ⟨fun u hu => by simpa using hu.map e⟩
  have : IsLocalHom G := inferInstanceAs (IsLocalHom (g.comp e.symm.toRingHom))
  refine ⟨B, _, inferInstance, x, G, G.comp (algebraMap B _),
    RingHom.Flat.comp (RingHom.flat_algebraMap_iff.2 (IsLocalization.flat _ 𝔰.primeCompl)) fl, ?_,
    RingHom.isLocalHom_comp _ _, rfl, RingHom.ext fun s => ?_, hG.symm⟩
  · show (maximalIdeal B).comap (f.comp a) = 𝔰
    rw [← Ideal.comap_comap, maximalIdeal_comap f]; exact Localization.AtPrime.comap_maximalIdeal
  · show G (algebraMap B (UltraRing B) (x s)) = y fun _ => push O δ s
    rw [UltraRing.algebraMap_eq]
    exact RingHom.congr_fun hG fun _ => s

theorem lowestRankIdeal_eq_hat (H : Pa.Imports) (hS : S.Large) (e : ℕ → Bool) [IsCNL R] {δ : S.Tor (k + 1) →ₜ* Γ}
    {y : (ℕ → Iwasawa O Γ) →+* R} {𝔰} (w : Pa.IsSeedWord (.id _) 𝔰 z) (ul : IsUltra 𝔰 (movedPointPullback y δ))
    (hc : ((base y).pull δ).centre = 𝔰) :
    MovedPoints.lowestRankIdeal Pa z δ e y = Pa.toEnds.hat e ((base y).pull δ) := by
  obtain ⟨B, _, _, x, G, h, fl, hx, hh, h_eq, xh, hG⟩ := exists_low w ul hc
  subst 𝔰
  have u : MovedPoints.IsUltraMove Pa z δ y := ⟨H, hS, ⟨_, w, hx ▸ ul⟩⟩
  have seed : S.IsSeedPt x.centre := by have := w.seed; rwa [CyclicPatchedModules.Sd.comap_id, ← hx] at this
  have I := Sd.inv (O := O) H hS.polar e k
  obtain ⟨v, d⟩ := I.defines (δ := .id _) (Sd.ad_of_word (hx.symm ▸ w))
  obtain ⟨c, eqI, -⟩ := OperatorCalculus.Defines.move d
  obtain ⟨L, hL⟩ := MovedPoints.exists_lift e H hS (.id _) δ (δ' := δ) (ContinuousMonoidHom.ext fun _ => rfl)
  have hl := hL _ (MovedPoints.allLetters_rep u.ls)
  simp only [MovedPoints.pz, MovedPoints.map_rep] at hl
  have cz : OperatorCalculus.Cuts (movedPointPullback y δ) (Pa.onSeq (.id _) e (MovedPoints.rep z)) (topDeg F (k + 1)) := by
    rw [hG, MovedPoints.onSeq_rep]; exact c.map G
  have := OperatorCalculus.Cuts.ideal_lift (x := y) L cz
  rw [MovedPoints.lowestRankIdeal, show MovedPoints.pz δ z = z.map fun l => push O δ ∘ l from rfl]
  rw [← hl, this]
  show OperatorCalculus.ideal (movedPointPullback y δ) _ _ = _
  rw [hG, MovedPoints.onSeq_rep, c.ideal_map, eqI, Ideal.map_map, ← h_eq, Pt.pull_id, ← I.hat_map seed h, xh]

theorem hat_le_sheet {Th : Theory E O} (H : Pa.Imports) (G : Pa.toEnds.Gives Th) (P : Th.ComplexesTheorems) (hS : S.Large) (e : ℕ → Bool) [IsCNL R]
    {δ : S.Tor (k + 1) →ₜ* Γ} {y : (ℕ → Iwasawa O Γ) →+* R} {𝔰} (w : Pa.IsSeedWord (.id _) 𝔰 z)
    (ul : IsUltra 𝔰 (movedPointPullback y δ)) (hc : ((base y).pull δ).centre = 𝔰) (near : S.Near ((base y).pull δ)) :
    Pa.toEnds.hat e ((base y).pull δ) ≤ Th.sheet ((base y).pull δ) := by
  obtain ⟨B, _, _, x, G', h, fl, hx, hh, h_eq, xh, hG⟩ := exists_low w ul hc
  have seed : S.IsSeedPt x.centre := by have := w.seed; rwa [CyclicPatchedModules.Sd.comap_id, ← hx] at this
  have nx : S.Near x := .of_complete seed
  have I := Sd.inv (O := O) H hS.polar e k
  rw [← xh] at near ⊢
  rw [I.hat_map seed h, (P.atLevel hS k).sheet_map x h nx near]
  refine Ideal.map_mono fun r hr => ((P.atLevel hS k).mem_sheet x nx fl r).2 ?_
  obtain ⟨m, hm⟩ := Sd.agree H hS e Pa.toEnds.e₀ seed
  refine ⟨m, fun b hb => ?_⟩
  have := hm (Ideal.mul_mem_mul (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem x hb) hr)
  refine Ideal.mem_sup_left ?_
  refine AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun C _ _ _ q _ le => ?_
  have I₀ := Sd.inv (O := O) H hS.polar Pa.toEnds.e₀ k
  have nil := AdicCompletionLimits.nil_map seed q
  have e₁ := G.T_eq hS (x.map q) nil
  rw [(P.atLevel hS k).T_map x q nx (ArtinAllFields.AdicCompletionLimits.near_of_nil nil), Ideal.map_eq_bot_iff_le_ker _ |>.2 le, I₀.T_map seed q] at e₁
  exact (Ideal.map_eq_bot_iff_le_ker _).1 e₁.symm this

theorem movedModuleIdeal_eq_lowestRankIdeal (H : Pa.Imports) {e : ℕ → Bool} [IsCNL R] {δ : S.Tor (k + 1) →ₜ* Γ} {y : (ℕ → Iwasawa O Γ) →+* R}
    (h : Pa.IsGoodPt z e δ y) : Pa.movedModuleIdeal z e δ y = MovedPoints.lowestRankIdeal Pa z δ e y := by
  have u : MovedPoints.IsUltraMove Pa z δ y := ⟨H, h.large, by simpa only [MovedPoints.head_self] using h.ultra⟩
  have hw : Pa.IsMoveWord z e δ y (sandwich (MovedPoints.pz δ z) []) := by
    refine ⟨MovedPoints.ls_sandwich_of_ls (MovedPoints.ls_pz_of_ls δ u.ls) (by simp [MovedPoints.AllLetters]), fun _ i hi => absurd i.2 (by omega), [], by simp, fun m => ?_⟩
    rw [MovedPoints.down_top (MovedPoints.ls_sandwich_of_ls (MovedPoints.ls_pz_of_ls δ u.ls) (by simp [MovedPoints.AllLetters]) m), MovedPoints.head_self]
    exact List.forall₂_same.2 fun l _ g => by simp [MovedPoints.pz]
  obtain ⟨v, d⟩ := Patched.IsGoodPt.defines H h hw
  have hs : Pa.onSeq δ e (sandwich (MovedPoints.pz δ z) []) = Pa.onSeq δ e (MovedPoints.rep (MovedPoints.pz δ z)) ^ 2 := by
    rw [MovedPoints.onSeq_sandwich]; rfl
  rw [hs, MovedPoints.defines_sq] at d
  have c := (u.cuts e).1
  choose v' hv' using c.exists_val
  exact (d.unique (I' := MovedPoints.lowestRankIdeal Pa z δ e y) (v' := v') (maximalIdeal_le_jacobson _)
    fun T _ g _ => ⟨c.map g, c.ideal_map g, fun f => c.val_map g (hv' f)⟩).1

theorem not_lowVal (H : Pa.Imports) (hS : S.Large) (e : ℕ → Bool) {δ : S.Tor (k + 1) →ₜ* Γ}
    {y : (ℕ → Iwasawa O Γ) →+* R} (u : ∃ 𝔰, Pa.IsSeedWord (.id _) 𝔰 z ∧ IsUltra 𝔰 (movedPointPullback y δ))
    {K : Type} [CommRing K] [Nontrivial K] (g : R →+* K) (le : MovedPoints.lowestRankIdeal Pa z δ e y ≤ RingHom.ker g) :
    ¬ Pa.LowVal z e δ (g.comp y) 0 1 := by
  have u' : MovedPoints.IsUltraMove Pa z δ y := ⟨H, hS, u⟩
  rw [(u'.map g).zero, u'.lowestRankIdeal_comp_ringHom g, (Ideal.map_eq_bot_iff_le_ker _).2 le]
  exact fun h => one_ne_zero ((Ideal.mem_bot).1 h)

end ArtinAllFields.CyclicPatchedModules.S1
