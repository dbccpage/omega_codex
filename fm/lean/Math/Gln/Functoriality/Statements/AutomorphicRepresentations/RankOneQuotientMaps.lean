import Gln.Functoriality.Statements.RealGroups.LanglandsQuotients.QuotientComposition
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CasselmanStatements
section
open Matrix Module Complex
open scoped ContDiff ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.RankOneQuotientMaps
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.E InducedModule InducedModule.QuotientMapComposite
variable {n : ℕ}
theorem gm_of {P' P : Submodule ℂ (Fn n)} (hP' : IsGK P') (hP : IsGK P) {A : P' →ₗ[ℂ] P} (h : IsHom hP' hP A) :
    ∃ B : Fn n →ₗ[ℂ] Fn n, IsGKModuleMap (MonoidHom.id _) P' P B ∧ ∀ w : P', B w.1 = (A w).1 := by
  obtain ⟨B, hB⟩ := (P.subtype ∘ₗ A).exists_extend
  have b (w : P') : B w.1 = (A w).1 := LinearMap.congr_fun hB w
  refine ⟨B, fun f hf => ?_, b⟩
  have b0 : B f = _ := b ⟨f, hf⟩
  refine ⟨b0 ▸ (A ⟨f, hf⟩).2, fun k hk => ?_, fun X g => ?_⟩
  · rw [show B (rt k f) = _ from b (RR hP' ⟨k, hk⟩ ⟨f, hf⟩), h.1, b0]; rfl
  · rw [show B (lieDerivativeAlong _ X f) = _ from b (DD hP' X ⟨f, hf⟩), h.2, b0]
    exact hasDerivAt_lD_of_smoothG (hP _ (A ⟨f, hf⟩).2).1 X g
variable {i j : Fin n} {k : Fin n → ℤ} {u : Fin n → ℂ}
theorem core (hE : Ext ℂ) (ij : i.val + 1 = j.val) {r : ℕ} (hr : (k i : ℂ) - k j = r) (hu : (u i).re ≤ (u j).re) :
    ∃ A : Fn n →ₗ[ℂ] Fn n, IsGKModuleMap (MonoidHom.id _) (PrincipalSeriesSubmodule₂ (ch (k ∘ Equiv.swap i j) (u ∘ Equiv.swap i j))) (PrincipalSeriesSubmodule₂ (ch k u)) A ∧
      ((∀ f ∈ PrincipalSeriesSubmodule₂ (ch k u), ∃ f' ∈ PrincipalSeriesSubmodule₂ (ch (k ∘ Equiv.swap i j) (u ∘ Equiv.swap i j)), A f' = f) ∨
        ∃ c : ℕ, 0 < c ∧ u j - u i - r / 2 = c ∧ ∃ D : Fn n →ₗ[ℂ] Fn n,
          IsGKModuleMap (MonoidHom.id _) (PrincipalSeriesSubmodule₂ (ch k u)) (PrincipalSeriesSubmodule₂ (ch (sh i j k c) (sh i j u (c / 2)))) D ∧
          (∀ y ∈ PrincipalSeriesSubmodule₂ (ch (sh i j k c) (sh i j u (c / 2))), ∃ f ∈ PrincipalSeriesSubmodule₂ (ch k u), D f = y) ∧
          ∀ f ∈ PrincipalSeriesSubmodule₂ (ch k u), D f = 0 → ∃ f' ∈ PrincipalSeriesSubmodule₂ (ch (k ∘ Equiv.swap i j) (u ∘ Equiv.swap i j)), A f' = f) := by
  have ne : i ≠ j := by grind
  by_cases hx : ∀ N : ℕ, u j - u i + r / 2 + N ≠ 0
  swap
  · push Not at hx
    obtain ⟨N, hN⟩ := hx
    have := congrArg re hN
    simp at this
    have r0 : (r : ℝ) = 0 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have N0 : (N : ℝ) = 0 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    obtain rfl : r = 0 := by exact_mod_cast r0
    obtain rfl : N = 0 := by exact_mod_cast N0
    have e1 : k i = k j := by exact_mod_cast (by simpa [sub_eq_zero] using hr : (k i : ℂ) = k j)
    have e2 : u j = u i := by simpa [sub_eq_zero] using hN
    rw [funext (Equiv.apply_swap_eq_self e1) (f := k ∘ _), funext (Equiv.apply_swap_eq_self e2.symm) (f := u ∘ _)]
    exact ⟨LinearMap.id, isLieCompactModuleMap_id₂ (gk _), .inl fun f hf => ⟨f, hf, rfl⟩⟩
  obtain ⟨A, a, b⟩ := opA hE ij (k' := k ∘ Equiv.swap i j) (u' := u ∘ Equiv.swap i j) hr
    (fun a h h' => ⟨swp k a h h', swp u a h h'⟩) (by simp) (by simp) (by simp) (by simp) rfl hx
  obtain ⟨A', a', hA⟩ := gm_of (gk _) (gk _) a
  by_cases s : ∃ s : ℕ, u j - u i + r / 2 = r + 1 + s
  · obtain ⟨s, hs⟩ := s
    have ex : u j - u i - r / 2 = (s + 1 : ℕ) := by push_cast; linear_combination hs
    obtain ⟨D, d1, d2, d3⟩ := opD hE ij (k' := sh i j k (s + 1 : ℕ)) (u' := sh i j u ((s + 1 : ℕ) / 2)) hr
      (fun a h h' => by simp [sh, h, h']) (s + 1) (by simp [sh, ne]) (by simp [sh, ne.symm]) (by simp [sh, ne])
      (by simp [sh, ne.symm]) ex
    obtain ⟨D', g, hD⟩ := gm_of (gk _) (gk _) d1
    refine ⟨A', a', .inr ⟨s + 1, by omega, ex, D', g, fun y hy => ?_, fun f hf z => ?_⟩⟩
    · obtain ⟨w, hw⟩ := d2 ⟨y, hy⟩
      exact ⟨w.1, w.2, by rw [hD, hw]⟩
    · have z' : D ⟨f, hf⟩ = 0 := Subtype.ext (by rw [← hD]; exact z)
      obtain ⟨w, hw⟩ := b ⟨f, hf⟩ _ (d3 _ z') fun m hm => cc_ne hx r m fun s' h' e' => by
        have : (s : ℂ) = s' := by linear_combination e' - hs
        have : s = s' := by exact_mod_cast this
        omega
      exact ⟨w.1, w.2, by rw [hA, hw]⟩
  · refine ⟨A', a', .inl fun f hf => ?_⟩
    obtain ⟨N, hN⟩ := exists_leftRootOperator_pow_coeff_eq_zero (gk _) ne.symm ev ⟨f, hf⟩
    obtain ⟨w, hw⟩ := b _ _ hN fun m _ => cc_ne hx r m fun s' _ e' => s ⟨s', e'⟩
    exact ⟨w.1, w.2, by rw [hA, hw]⟩
def conjugationPullback : Fn n →ₗ[ℂ] Fn n := LinearMap.funLeft ℂ ℂ cjG
theorem conjugationPullback_conjugationPullback (f : Fn n) : conjugationPullback (conjugationPullback f) = f := funext fun g => congrArg f (conjGL_conjGL₃ g)
variable {P P' Q Q' : Submodule ℂ (Fn n)} {A : Fn n →ₗ[ℂ] Fn n}
theorem isLieCompactModuleMap_conjugationPullback (h1 : ∀ f ∈ Q', f ∘ cjG ∈ P') (h2 : ∀ f ∈ P, f ∘ cjG ∈ Q) (a : IsGKModuleMap (MonoidHom.id _) P' P A) :
    IsGKModuleMap (MonoidHom.id _) Q' Q (conjugationPullback ∘ₗ A ∘ₗ conjugationPullback) := fun y hy =>
  ⟨h2 _ (a _ (h1 y hy)).1, fun k hk => funext fun g => by
    show A (rt k y ∘ cjG) (cjG g) = A (y ∘ cjG) (cjG (g * k))
    rw [map_mul, show rt k y ∘ cjG = rt (cjG k) (y ∘ cjG) from funext fun x => by simp [rt, Loc.conjGL_conjGL₃],
      (a _ (h1 y hy)).2.1 _ (conjGL_mem_unitaryMaximalCompact hk)]; rfl, fun X g => by
    obtain ⟨Y, hY⟩ := exists_conjGL_expG_eq X
    show HasDerivAt (fun t => A (y ∘ cjG) (cjG _)) (A (lieDerivativeAlong (MonoidHom.id _) X y ∘ cjG) (cjG g)) 0
    simp only [map_mul, MonoidHom.id_apply, hY]
    rw [show lieDerivativeAlong (MonoidHom.id _) X y ∘ cjG = lieDerivativeAlong (MonoidHom.id _) Y (y ∘ cjG) from funext fun x => by simp [lieDerivativeAlong, ← hY, Loc.conjGL_conjGL₃]]
    exact (a _ (h1 y hy)).2.2 Y _⟩
theorem exists_preimage_cjMap_comp_comp_cjMap (h3 : ∀ f ∈ Q, f ∘ cjG ∈ P) (h4 : ∀ f ∈ P', f ∘ cjG ∈ Q') (s : ∀ f ∈ P, ∃ f' ∈ P', A f' = f) :
    ∀ f ∈ Q, ∃ f' ∈ Q', (conjugationPullback ∘ₗ A ∘ₗ conjugationPullback) f' = f := fun f hf => by
  obtain ⟨y, hy, e⟩ := s _ (h3 f hf)
  refine ⟨_, h4 y hy, ?_⟩
  show conjugationPullback (A (conjugationPullback (conjugationPullback y))) = f
  rw [conjugationPullback_conjugationPullback, e]; exact conjugationPullback_conjugationPullback f
theorem ker_le_range_conjugationPullback {D : Fn n →ₗ[ℂ] Fn n} (h3 : ∀ f ∈ Q, f ∘ cjG ∈ P) (h4 : ∀ f ∈ P', f ∘ cjG ∈ Q')
    (s : ∀ f ∈ P, D f = 0 → ∃ f' ∈ P', A f' = f) :
    ∀ f ∈ Q, (conjugationPullback ∘ₗ D ∘ₗ conjugationPullback) f = 0 → ∃ f' ∈ Q', (conjugationPullback ∘ₗ A ∘ₗ conjugationPullback) f' = f := fun f hf z => by
  have z' : D (conjugationPullback f) = 0 := by
    have := congrArg conjugationPullback z
    rwa [LinearMap.comp_apply, LinearMap.comp_apply, conjugationPullback_conjugationPullback, map_zero] at this
  obtain ⟨y, hy, e⟩ := s _ (h3 f hf) z'
  refine ⟨_, h4 y hy, ?_⟩
  show conjugationPullback (A (conjugationPullback (conjugationPullback y))) = f
  rw [conjugationPullback_conjugationPullback, e]; exact conjugationPullback_conjugationPullback f
theorem core2 (hE : Ext ℂ) (ij : i.val + 1 = j.val) (hu : (u i).re ≤ (u j).re) :
    ∃ A : Fn n →ₗ[ℂ] Fn n, IsGKModuleMap (MonoidHom.id _) (PrincipalSeriesSubmodule₂ (ch (k ∘ Equiv.swap i j) (u ∘ Equiv.swap i j))) (PrincipalSeriesSubmodule₂ (ch k u)) A ∧
      ((∀ f ∈ PrincipalSeriesSubmodule₂ (ch k u), ∃ f' ∈ PrincipalSeriesSubmodule₂ (ch (k ∘ Equiv.swap i j) (u ∘ Equiv.swap i j)), A f' = f) ∨
        ∃ c : ℕ, 0 < c ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ 0 ≤ ε * (k i - k j) ∧ u j - u i - ε * (k i - k j) / 2 = c ∧
          ∃ D : Fn n →ₗ[ℂ] Fn n,
          IsGKModuleMap (MonoidHom.id _) (PrincipalSeriesSubmodule₂ (ch k u)) (PrincipalSeriesSubmodule₂ (ch (sh i j k (ε * c)) (sh i j u (c / 2)))) D ∧
          (∀ y ∈ PrincipalSeriesSubmodule₂ (ch (sh i j k (ε * c)) (sh i j u (c / 2))), ∃ f ∈ PrincipalSeriesSubmodule₂ (ch k u), D f = y) ∧
          ∀ f ∈ PrincipalSeriesSubmodule₂ (ch k u), D f = 0 → ∃ f' ∈ PrincipalSeriesSubmodule₂ (ch (k ∘ Equiv.swap i j) (u ∘ Equiv.swap i j)), A f' = f) := by
  rcases le_total (k j) (k i) with l | l
  · obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 l)
    have hr' : (k i : ℂ) - k j = r := by exact_mod_cast hr
    obtain ⟨A, a, s⟩ := core hE ij hr' hu
    refine ⟨A, a, s.imp id fun ⟨c, c0, b, d⟩ => ⟨c, c0, 1, .inl rfl, by omega, by simpa [hr'] using b, ?_⟩⟩
    simpa only [one_mul] using d
  · obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 l)
    have hr' : ((-k) i : ℂ) - (-k) j = r := by
      have : (k j : ℂ) - k i = r := by exact_mod_cast hr
      simp [← this]; ring
    obtain ⟨A, a, s⟩ := core hE ij hr' hu
    have c1 := comp_cjG_mem_PR (k := k ∘ Equiv.swap i j) (k' := (-k) ∘ Equiv.swap i j) (u := u ∘ Equiv.swap i j) (by simp)
    have c2 := comp_cjG_mem_PR (k := -k) (k' := k) (u := u) (by simp)
    have c3 := comp_cjG_mem_PR (k := k) (k' := -k) (u := u) (by simp)
    have c4 := comp_cjG_mem_PR (k := (-k) ∘ Equiv.swap i j) (k' := k ∘ Equiv.swap i j) (u := u ∘ Equiv.swap i j) (by simp)
    refine ⟨_, isLieCompactModuleMap_conjugationPullback c1 c2 a, ?_⟩
    rcases s with s | ⟨c, c0, b, D, d, ds, dk⟩
    · exact .inl (exists_preimage_cjMap_comp_comp_cjMap c3 c4 s)
    · have c5 := comp_cjG_mem_PR (k := sh i j k (-1 * c)) (k' := sh i j (-k) c) (u := sh i j u (c / 2)) fun a => by
        simp only [sh, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.single_apply]; split_ifs <;> ring
      have c6 := comp_cjG_mem_PR (k := sh i j (-k) c) (k' := sh i j k (-1 * c)) (u := sh i j u (c / 2)) fun a => by
        simp only [sh, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.single_apply]; split_ifs <;> ring
      refine .inr ⟨c, c0, -1, .inr rfl, by omega, ?_, _, isLieCompactModuleMap_conjugationPullback c3 c6 d, exists_preimage_cjMap_comp_comp_cjMap c5 c2 ds, ker_le_range_conjugationPullback c3 c4 dk⟩
      rw [← b, ← hr']; simp; ring
end AutomorphicRepComparison.RankOneQuotientMaps
end
end
section
open Matrix Module Complex
open scoped ContDiff ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.RankOneQuotientMaps
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.E InducedModule InducedModule.QuotientMapComposite
variable {n : ℕ} {N P0 P P' Q : Submodule ℂ (Fn n)}
theorem mem3 {a b c d : Fn n} (h1 : a - b ∈ N) (h2 : b - c ∈ N) (h3 : c - d ∈ N) : a - d ∈ N := by
  have := add_mem (add_mem h1 h2) h3
  rwa [show a - b + (b - c) + (c - d) = a - d by abel] at this
theorem lie_diff {a b : Fn n} (ha : SmoothG a) (hb : SmoothG b) (X) :
    lieDerivativeAlong (MonoidHom.id _) X (a - b) = lieDerivativeAlong (MonoidHom.id _) X a - lieDerivativeAlong (MonoidHom.id _) X b :=
  funext fun g => ((hasDerivAt_lD_of_smoothG ha X g).sub (hasDerivAt_lD_of_smoothG hb X g)).deriv
abbrev IsQuotientModuleMap (N P0 P : Submodule ℂ (Fn n)) (T : Fn n →ₗ[ℂ] Fn n) : Prop :=
  ∀ f ∈ (P : Set (Fn n)), T f ∈ P0 ∧ (∀ k ∈ UnitaryMaximalCompact ℂ (Fin n), T (rt k f) - rt (MonoidHom.id _ k) (T f) ∈ N) ∧
    ∀ X, T (lieDerivativeAlong (.id _) X f) - lieDerivativeAlong (.id _) X (T f) ∈ N
theorem receivesQuotient_of_comp {A T : Fn n →ₗ[ℂ] Fn n} (a : IsGKModuleMap (MonoidHom.id _) P' P A) (t : IsQuotientModuleMap N P0 P T) {v} (hv : v ∈ P')
    (e : T (A v) ∉ N) : HasNonzeroMapToQuotient N P0 P' := by
  refine ⟨T ∘ₗ A, ⟨v, hv, e⟩, fun f hf => ?_⟩
  obtain ⟨a1, a2, a3⟩ := a f hf
  obtain ⟨t1, t2, t3⟩ := t _ a1
  refine ⟨t1, fun k hk => ?_, fun X => ?_⟩
  · simp only [LinearMap.comp_apply]; rw [a2 k hk]; exact t2 k hk
  · simp only [LinearMap.comp_apply]; rw [← lie_map a hf X]; exact t3 X
theorem receivesQuotient_of_surjective {D T : Fn n →ₗ[ℂ] Fn n} (gN : IsGK N) (gP0 : IsGK P0) (hP : IsGK P)
    (d : IsGKModuleMap (MonoidHom.id _) P Q D) (s : ∀ y ∈ Q, ∃ f ∈ P, D f = y) (t : IsQuotientModuleMap N P0 P T) {f} (hf : f ∈ P)
    (e : T f ∉ N) (z : ∀ v ∈ P, D v = 0 → T v ∈ N) : HasNonzeroMapToQuotient N P0 Q := by
  let D₀ : P →ₗ[ℂ] Q := (D.domRestrict P).codRestrict Q fun w => (d w.1 w.2).1
  have sur : Function.Surjective D₀ := fun y => by
    obtain ⟨w, hw, e⟩ := s y.1 y.2
    exact ⟨⟨w, hw⟩, Subtype.ext e⟩
  obtain ⟨S, hS⟩ := D₀.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 sur)
  have sv (y : Q) : D (S y).1 = y.1 := congrArg Subtype.val (LinearMap.congr_fun hS y)
  obtain ⟨B, hB⟩ := (T ∘ₗ P.subtype ∘ₗ S).exists_extend
  have b (y : Q) : B y.1 = T (S y).1 := LinearMap.congr_fun hB y
  have bw (w) (hw : w ∈ P) : B (D w) - T w ∈ N := by
    rw [b ⟨D w, (d w hw).1⟩, ← map_sub]
    exact z _ (sub_mem (S _).2 hw) (by rw [map_sub, sv, sub_self])
  have pm (y) (hy : y ∈ Q) : B y ∈ P0 := by rw [b ⟨y, hy⟩]; exact (t _ (S _).2).1
  refine ⟨B, ⟨D f, (d f hf).1, fun c => e ?_⟩, fun y hy => ?_⟩
  · have := sub_mem c (bw f hf)
    rwa [sub_sub_cancel] at this
  obtain ⟨w, hw, rfl⟩ := s y hy
  obtain ⟨d1, d2, d3⟩ := d w hw
  obtain ⟨t1, t2, t3⟩ := t w hw
  have pw := pm _ d1
  refine ⟨pw, fun k hk => ?_, fun X => ?_⟩
  · have wk := (hP w hw).2.2.1 k hk
    have e1 : rt k (D w) = D (rt k w) := (d2 k hk).symm
    rw [e1]
    refine mem3 (bw _ wk) (t2 k hk) ?_
    have h := neg_mem ((gN _ (bw w hw)).2.2.1 k hk)
    convert h using 1
    ext g; simp [rt]
  · have wl := (hP w hw).2.2.2 X
    rw [lie_map d hw X]
    refine mem3 (bw _ wl) (t3 X) ?_
    have h := neg_mem ((gN _ (bw w hw)).2.2.2 X)
    rw [lie_diff (gP0 _ pw).1 (gP0 _ t1).1, neg_sub] at h
    exact h
variable {i j : Fin n} {k : Fin n → ℤ} {u : Fin n → ℂ}
theorem step2 (hE : Ext ℂ) (gN : IsGK N) (gP0 : IsGK P0) (ij : i.val + 1 = j.val) (hu : (u i).re ≤ (u j).re)
    (h : HasNonzeroMapToQuotient N P0 (PrincipalSeriesSubmodule₂ (ch k u))) :
    HasNonzeroMapToQuotient N P0 (PrincipalSeriesSubmodule₂ (ch (k ∘ Equiv.swap i j) (u ∘ Equiv.swap i j))) ∨ ∃ c : ℕ, 0 < c ∧ ∃ ε : ℤ,
      (ε = 1 ∨ ε = -1) ∧ 0 ≤ ε * (k i - k j) ∧ u j - u i - ε * (k i - k j) / 2 = c ∧
      HasNonzeroMapToQuotient N P0 (PrincipalSeriesSubmodule₂ (ch (sh i j k (ε * c)) (sh i j u (c / 2)))) := by
  obtain ⟨T, ⟨f, hf, e⟩, t⟩ := h
  obtain ⟨A, a, s⟩ := core2 (k := k) hE ij hu
  by_cases z : ∃ v ∈ PrincipalSeriesSubmodule₂ (ch (k ∘ Equiv.swap i j) (u ∘ Equiv.swap i j)), T (A v) ∉ N
  · obtain ⟨v, hv, e'⟩ := z
    exact .inl (receivesQuotient_of_comp a t hv e')
  push Not at z
  rcases s with s | ⟨c, c0, ε, h1, h2, h3, D, d, ds, dk⟩
  · obtain ⟨f', hf', rfl⟩ := s f hf
    exact absurd (z f' hf') e
  · exact .inr ⟨c, c0, ε, h1, h2, h3, receivesQuotient_of_surjective gN gP0 (gk _) d ds t hf e fun v hv w => by
      obtain ⟨f', hf', rfl⟩ := dk v hv w
      exact z f' hf'⟩
theorem exQuot (hE : Ext ℂ) (gN : IsGK N) (gP0 : IsGK P0) (h : HasNonzeroMapToQuotient N P0 (PrincipalSeriesSubmodule₂ (ch k u))) : ∃ φ, HasOrderedComplexPrincipalSeries (HasNonzeroMapToQuotient N P0) φ := by
  let p : Fin n → ℂ := fun a => u a + k a / 2
  let q : Fin n → ℂ := fun a => u a - k a / 2
  let S : Set (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) := {s | ∃ (k' : Fin n → ℤ) (u' : Fin n → ℂ),
    (∀ a, u' a + k' a / 2 = p (s.1 a)) ∧ (∀ a, u' a - k' a / 2 = q (s.2 a)) ∧ HasNonzeroMapToQuotient N P0 (PrincipalSeriesSubmodule₂ (ch k' u'))}
  obtain ⟨⟨σ, τ⟩, ⟨k', u', a, b, m⟩, mn⟩ := Set.exists_min_image S
    (fun s => ∑ a : Fin n, (a : ℝ) * (p (s.1 a)).re + ∑ a : Fin n, (a : ℝ) * (q (s.2 a)).re) S.toFinite
    ⟨(1, 1), k, u, fun _ => rfl, fun _ => rfl, h⟩
  dsimp only at a b
  have key : ∀ i j : Fin n, i.val + 1 = j.val → (u' j).re ≤ (u' i).re := fun i j ij => not_lt.1 fun l => by
    have ne : i ≠ j := by grind
    have s1 := sum_swap ij fun a => (p (σ a)).re
    have s2 := sum_swap ij fun a => (q (τ a)).re
    have t : ∀ (g : Fin n → ℂ) (g' : Fin n → ℂ), g i = g' j → g j = g' i → (∀ c, c ≠ i → c ≠ j → g c = g' c) →
        ∀ c, g c = g' (Equiv.swap i j c) := fun g g' x y z c => by
      rw [Equiv.swap_apply_def]; split_ifs with h h'
      · rw [h, x]
      · rw [h', y]
      · exact z c h h'
    rcases step2 hE gN gP0 ij l.le m with m' | ⟨c, c0, ε, rfl | rfl, -, e, m'⟩
    · have := mn (σ * Equiv.swap i j, τ * Equiv.swap i j) ⟨_, _, fun c => a _, fun c => b _, m'⟩
      simp only [Equiv.Perm.mul_apply, s1, s2] at this
      simp only [← a, ← b, add_re, sub_re] at this
      linarith
    · have := mn (σ * Equiv.swap i j, τ) ⟨_, _, t _ (fun c => p (σ c)) ?_ ?_ fun c x y => ?_, fun c => ?_, m'⟩
      · simp only [Equiv.Perm.mul_apply, s1] at this
        have x : p (σ j) - p (σ i) = c := by rw [← a, ← a, ← e]; push_cast; ring
        have x := congrArg re x
        have : (0 : ℝ) < c := by exact_mod_cast c0
        simp only [sub_re, natCast_re] at x
        linarith
      · simp [← a, sh, ne]; simp at e; linear_combination -e
      · simp [← a, sh, ne.symm]; simp at e; linear_combination e
      · simp [← a, sh, x, y]
      · simp only [← b, sh, Pi.add_apply, Pi.sub_apply, Pi.single_apply]; split_ifs <;> push_cast <;> ring
    · have := mn (σ, τ * Equiv.swap i j) ⟨_, _, fun c => ?_, t _ (fun c => q (τ c)) ?_ ?_ fun c x y => ?_, m'⟩
      · simp only [Equiv.Perm.mul_apply, s2] at this
        have x : q (τ j) - q (τ i) = c := by rw [← b, ← b, ← e]; push_cast; ring
        have x := congrArg re x
        have : (0 : ℝ) < c := by exact_mod_cast c0
        simp only [sub_re, natCast_re] at x
        linarith
      · simp only [← a, sh, Pi.add_apply, Pi.sub_apply, Pi.single_apply]; split_ifs <;> push_cast <;> ring
      · simp [← b, sh, ne]; simp at e; linear_combination -e
      · simp [← b, sh, ne.symm]; simp at e; linear_combination e
      · simp [← b, sh, x, y]
  refine ⟨_, fun a => (k' a, u' a), ?_, rfl, by rw [span_principalSeriesKFinite]; exact m⟩
  rcases n with _ | n
  · exact fun a => a.elim0
  · exact Fin.antitone_iff_succ_le.2 fun i => key _ _ (by simp)
end AutomorphicRepComparison.RankOneQuotientMaps
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
theorem aExC : ComplexPrincipalSeriesQuotientParameter := fun n l u N hN gN =>
  RankOneQuotientMaps.exQuot LocalHarmonicAnalysis.Lr.ext gN (LocalHarmonicAnalysis.Lr.E.gk _) (InducedModule.QuotientMapComposite.map_to_quotient_of_surjection hN (InducedModule.QuotientMapComposite.IsLieCompactModuleImage.refl (LocalHarmonicAnalysis.Lr.E.gk _)))
end AutomorphicRepComparison
end
end
