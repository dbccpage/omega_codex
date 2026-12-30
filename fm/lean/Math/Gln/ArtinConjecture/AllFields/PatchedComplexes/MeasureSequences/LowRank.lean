import Gln.ArtinConjecture.AllFields.PatchedComplexes.MeasureSequences.Defs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.Continuation
import Gln.ArtinConjecture.AllFields.PatchedComplexes.MeasureSequences.LowRankLemmas
import Gln.ArtinConjecture.AllFields.PatchedComplexes.SpecialPoints.MovedStalk
namespace ArtinAllFields.CyclicPatchedModules.MeasureSequences
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
open scoped PolarWords
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n N : ℕ} {O C : Type} [CommRing O] [IsCoef p O] [CommRing C]
  {Pa : Patched E O} {Th : Theory E O}
variable {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H} (H : IsReal Pa Th) {a : At Pa σ 𝔤 c} {s : σ.Seed} (sm : a.Smooth s)
  {w : ℕ → List (S.LevelClassGroup → S.𝔸 O (n + 2))} (hw : Pa.IsMoveWord a.z (fun _ => true) (.id _) a.pt w)
  (hw' : Pa.IsMoveWord a.z (fun _ => true) (.id _) (s.φ.comp a.y) w) {val : _ → a.R}
  (df : OperatorCalculus.Defines a.pt (maximalIdeal a.R) (Pa.onSeq (.id _) (fun _ => true) w) (topDeg F (n + 2)) (a.T (fun _ => true) (n + 2)) val)
include H sm hw hw' df

theorem exists_low : ∃ (Θ : ℕ → Iwasawa (S.𝔸 O (n + 2)) S.LevelClassGroup) (d d' : _), IsUnit (a.y d) ∧ IsUnit (a.pt d') ∧ ∀ l,
    a.y (integralSequence Θ l - d * integralSequence (fun _ => Pa.tail (.id (S.Tor (n + 2))) le_rfl 0) l) ∈ maximalIdeal σ.B ∧
    a.pt d' * val (zs Pa l) - a.pt (integralSequence Θ l) ∈ a.X (n + 2) ⊔ a.𝔧 := by
  have gd := a.good fun _ => true
  have u : MovedPoints.IsUltraMove Pa a.z _ a.y := show MovedPoints.IsUltraMove Pa a.z ((ContinuousMonoidHom.id _).comp (head S _ (n + 2))) a.y from
    ⟨H.imports, σ.large, _, a.word, S1.isUltra_comap a.ultra (push O (head S (j + 1) (n + 2))).toRingHom⟩
  obtain ⟨K, _, _, g, ker⟩ : ∃ (K : Type) (_ : Field K) (_ : FFinite p K) (g : a.R →+* K), ∀ x, g x = 0 ↔ x ∈ a.X (n + 2) ⊔ a.𝔧 := by
    have := sm.eis_regular
    generalize a.X (n + 2) ⊔ a.𝔧 = I at this ⊢
    have := RegularLocalRings.isDomain (a.R ⧸ I)
    have := (Ideal.Quotient.isDomain_iff_prime I).1 this
    have := FFinite.of_completeNoetherianLocal p a.R
    exact ⟨I.ResidueField, _, inferInstance, algebraMap _ _, fun _ => Ideal.algebraMap_residueField_eq_zero⟩
  have cen : (maximalIdeal K).comap (g.comp a.f) = s.𝔢.comap σ.π := Ideal.ext fun b => by
    simpa [← ker, Spot.Seed.𝔪, Spot.Seed.𝔢, s.comm] using (At.mem_iff H sm 1 b).symm
  have := FFinite.of_completeNoetherianLocal p a.R
  have good : σ.eis.Good s.𝔢 := by
    have pr : (Ideal.span {(p : s.D)}).IsPrime := by simpa [ideal] using (s.smooth H.partI).isFrame.prime
    obtain ⟨g, hg, -⟩ := s.flat H.partI
    obtain ⟨a, b, h⟩ := (s.good H.partI).indep
    refine ⟨pr.comap _, ?_, a, b, fun m => h (le_maximalIdeal pr.ne_top m)⟩
    rw [Eis.J, Ideal.span_insert]
    refine sup_le (by simp [Spot.Seed.𝔢, σ.p_eq]) fun x hx => Ideal.mem_comap.2 ?_
    rw [← hg, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]
    exact zero_mem _
  obtain ⟨c₁, top⟩ := Lw.val_along H.imports g gd (a.isGoodPt H _ (g.comp a.f) good cen) hw df
  obtain ⟨c₀, low⟩ := Lw.val_closed (e := fun _ => true) (δ := (ContinuousMonoidHom.id _).comp (head S (j + 1) (n + 2))) H.imports σ.large
    (ArtinAllFieldsProofs.ColonsAlongFlatMaps.isPar_head gd.le) (S1.isUltra_comp a.ultra (residue σ.B)) (fun x m => (residue_eq_zero_iff (base a.y x)).2 (by rw [a.base_eq]; exact m)) a.word
  obtain ⟨d, r, φ, inv, v, lin⟩ := Lw.exists_lin (e := fun _ => true) u
  have L (l : LocallyConstant S.LevelClassGroup (S.𝔸 O (n + 2))) := isLetter_lc (p := p) l
  let κ (c : Oˣ) (_ : ℕ) := algebraMap O (S.𝔸 O (n + 2)) c
  have un (c) : IsUnit (a.y (κ c)) := (c.isUnit.map (algebraMap O _)).map (base a.y)
  have ud := IsUnit.of_mul_eq_one_right _ inv
  obtain ⟨Θ, e⟩ := exists_integrals_eq (p := p) (fun l => κ c₁ * φ fun m => conv (Pa.tail (.id (S.Tor (n + 2))) le_rfl (j + 1)) (l m)) fun c l l' => by
    rw [mul_left_comm, ← mul_add, ← lin _ _ _ (fun m => (L _).conv _) fun m => (L _).conv _]
    exact congrArg (_ * φ ·) (funext fun m => MovedPoints.conv_lin _ (c m) (L (l m)) (L (l' m)))
  refine ⟨Θ, κ c₁ * d * κ c₀, d, by rw [a.y.map_mul, a.y.map_mul]; exact ((un _).mul ud).mul (un _), ud.map a.f, fun l => ?_⟩
  replace v := v fun m => conv (Pa.tail (.id (S.Tor (n + 2))) le_rfl (j + 1)) (l m)
  rw [e]
  generalize φ _ = x at v ⊢
  constructor
  · have bot : MovedPoints.lowestRankIdeal Pa a.z _ (fun _ => true) _ = ⊥ := (u.lowestRankIdeal_comp_ringHom (residue σ.B)).trans (Ideal.map_mk_eq_bot_of_le (le_maximalIdeal fun t =>
      gd.on (((u.map a.f).map _).zero.2 (by rw [(u.map a.f).lowestRankIdeal_comp_ringHom, u.lowestRankIdeal_comp_ringHom, t, Ideal.map_top, Ideal.map_top]; trivial))))
    have q := Ideal.Quotient.eq.1 (sub_eq_zero.1 (bot.le ((OperatorCalculus.Val.iff (u.isLimitValue_map (residue σ.B) v)).1 (low _ fun m => (L (l m)).conv _))))
    have t : (fun m => (c₀ : O) • integ (Pa.tail ((ContinuousMonoidHom.id _).comp (head S (j + 1) (n + 2))) le_rfl 0)
        (conv (Pa.tail (.id (S.Tor (n + 2))) le_rfl (j + 1)) (l m))) = κ c₀ * integralSequence (fun _ => Pa.tail (.id (S.Tor (n + 2))) le_rfl 0) l := funext fun m => by
      rw [(L _).integ_conv, mul_comm, ← ArtinAllFieldsProofs.ColonsAlongFlatMaps.tail_split gd.le, Algebra.smul_def]; rfl
    rw [t] at q
    generalize integralSequence _ l = y at q ⊢
    convert Ideal.mul_mem_left _ (a.y (κ c₁) * a.y d) q using 1
    simp only [a.y.map_sub, a.y.map_mul]
    linear_combination -(a.y (κ c₁) * a.y x) * inv
  have q := top (l ·) _ (fun _ => L _) (u.isLimitValue_map a.f v)
  simp only [Patched.onSeq, MovedPoints.on_one] at q
  rw [← ker, g.map_sub, g.map_mul, sub_eq_zero]
  refine (congrArg (_ * ·) q).trans ?_
  simp only [RingHom.comp_apply, ← g.map_mul, ← a.f.map_mul, a.y.map_mul]
  exact congrArg (g <| a.f ·) (by linear_combination a.y (κ c₁) * a.y x * inv)

end ArtinAllFields.CyclicPatchedModules.MeasureSequences
