import Gln.Functoriality.Statements.Statements.LanglandsQuotients.InfinitePlaces
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.CyclicVectors
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SphericalFunctions
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.OppositeUnipotent
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.MeasureLemmas
open Matrix MeasureTheory
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.PrincipalSeriesFinGen
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def IsGroupFinite {A : Type} [CommRing A] [Algebra ℝ A] (f : G 𝕜 n → A) : Prop :=
  ∃ W : Submodule ℝ (G 𝕜 n → A), W.FG ∧ ∀ k, rt k f ∈ W
section
variable {A A' : Type} [CommRing A] [Algebra ℝ A] [CommRing A'] [Algebra ℝ A'] {f f' : G 𝕜 n → A}
theorem IsGroupFinite.mul (h : IsGroupFinite f) (h' : IsGroupFinite f') : IsGroupFinite (f * f') :=
  let ⟨W, a, b⟩ := h; let ⟨W', a', b'⟩ := h'; ⟨W * W', a.mul a', fun k => Submodule.mul_mem_mul (b k) (b' k)⟩
theorem IsGroupFinite.add (h : IsGroupFinite f) (h' : IsGroupFinite f') : IsGroupFinite (f + f') :=
  let ⟨W, a, b⟩ := h; let ⟨W', a', b'⟩ := h'; ⟨W ⊔ W', a.sup a', fun k => Submodule.add_mem_sup (b k) (b' k)⟩
theorem IsGroupFinite.inv (h : ∀ k, rt k f = f) : IsGroupFinite f :=
  ⟨_, Submodule.fg_span_singleton f, fun k => by rw [h k]; exact Submodule.mem_span_singleton_self f⟩
theorem IsGroupFinite.map (h : IsGroupFinite f) (L : A →ₗ[ℝ] A') : IsGroupFinite fun g => L (f g) :=
  let ⟨W, a, b⟩ := h; ⟨W.map (L.compLeft _), a.map _, fun k => ⟨_, b k, rfl⟩⟩
theorem IsGroupFinite.sum {ι : Type} (s : Finset ι) {f : ι → G 𝕜 n → A} (h : ∀ i, IsGroupFinite (f i)) : IsGroupFinite fun g => ∑ i ∈ s, f i g := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ _ (fun _ _ => IsGroupFinite.add) (IsGroupFinite.inv fun _ => rfl) fun i _ => h i
theorem IsGroupFinite.prod {ι : Type} (s : Finset ι) {f : ι → G 𝕜 n → A} (h : ∀ i, IsGroupFinite (f i)) : IsGroupFinite fun g => ∏ i ∈ s, f i g := by
  rw [← Finset.prod_fn]
  exact Finset.prod_induction _ _ (fun _ _ => IsGroupFinite.mul) (IsGroupFinite.inv fun _ => rfl) fun i _ => h i
theorem IsGroupFinite.pow (h : IsGroupFinite f) (m : ℕ) : IsGroupFinite fun g => f g ^ m := by
  simpa using IsGroupFinite.prod (Finset.range m) (f := fun _ => f) fun _ => h
end
theorem IsGroupFinite.ent (a b) : IsGroupFinite fun g : G 𝕜 n => g.val a b := by
  let L : (Fin n → 𝕜) →ₗ[ℝ] (G 𝕜 n → 𝕜) :=
    ⟨⟨fun v g => ∑ c, g.val a c * v c, fun v w => by funext g; simp [mul_add, Finset.sum_add_distrib]⟩,
      fun t v => by funext g; simp [Finset.smul_sum]⟩
  exact ⟨Submodule.map L ⊤, (Module.Finite.fg_top).map _, fun k => ⟨fun c => k.val c b, trivial, rfl⟩⟩
theorem IsGroupFinite.fin {f : G 𝕜 n → ℂ} (h : IsGroupFinite f) : IsRightTranslationFinite (Set.univ : Set (G 𝕜 n)) f := by
  obtain ⟨W, ⟨s, e⟩, b⟩ := h
  have := FiniteDimensional.span_finset ℂ s
  refine BadulescuRenardClassification.finiteUnder_of_rightTranslate_mem (Submodule.span ℂ (s : Set (G 𝕜 n → ℂ))) fun k _ => ?_
  have h := b k
  rw [← e] at h
  exact Submodule.span_subset_span ℝ ℂ _ h
theorem gFin_Dl_sq (i) : IsGroupFinite fun g : G 𝕜 n => ((RowExteriorNorm i g ^ 2 : ℝ) : ℂ) := by
  have hD : IsGroupFinite fun g : G 𝕜 n => (B.RowGramMatrix i g.val).det := by
    simp only [det_apply']
    refine IsGroupFinite.sum _ fun σ => IsGroupFinite.mul (IsGroupFinite.inv fun _ => rfl) (IsGroupFinite.prod _ fun a => ?_)
    unfold B.RowGramMatrix B.pad; split_ifs
    · simp only [mul_apply, conjTranspose_apply]
      exact IsGroupFinite.sum _ fun c => (IsGroupFinite.ent _ _).mul ((IsGroupFinite.ent _ _).map RCLike.conjAe.toLinearMap)
    · exact IsGroupFinite.inv fun _ => rfl
  have := (hD.map RCLike.reLm).map Complex.ofRealAm.toLinearMap
  simp only [B.det_Gm, RCLike.reLm_coe, RCLike.ofReal_re] at this
  exact this
def eig (N : ℕ) (g : G 𝕜 n) : ℂ := ∏ a : Fin n, (dI g a : ℂ) ^ (2 * N * (a.val + 1))
theorem eig_eq (N) (g : G 𝕜 n) : eig N g = ∏ i ∈ Finset.range n, ((RowExteriorNorm i g ^ 2 : ℝ) : ℂ) ^ N := by
  simp only [RowExteriorNorm, Finset.prod_filter, Complex.ofReal_pow, Complex.ofReal_prod, ← pow_mul, ← Finset.prod_pow]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Finset.prod_pow, ← Complex.ofReal_prod, ← Finset.prod_filter, Finset.prod_const,
    show (Finset.range n).filter (fun i => i ≤ a.val) = Finset.range (a.val + 1) by
      ext i; have := a.2; simp only [Finset.mem_filter, Finset.mem_range]; omega]
  rw [Finset.card_range, Complex.ofReal_pow, ← pow_mul, mul_comm]
theorem eig_fin (N) : IsRightTranslationFinite (Set.univ : Set (G 𝕜 n)) (eig N) := by
  rw [funext (eig_eq (𝕜 := 𝕜) (n := n) N)]
  exact (IsGroupFinite.prod _ fun i => (gFin_Dl_sq i).pow N).fin
theorem eig_ne (N) (g : G 𝕜 n) : eig N g ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun a _ => pow_ne_zero _ (by simpa using (B.iwasawaDiag_pos g a).ne')
theorem smooth_eigenfunction (N) : SmoothG (eig (𝕜 := 𝕜) (n := n) N) :=
  B.IsSmoothInEntries₂.prod _ fun a => (B.sm_fun_dI a).comp' (φ := fun x : ℝ => (x : ℂ) ^ (2 * N * (a.val + 1)))
    (Complex.ofRealCLM.contDiff.pow _)
theorem eig_sm' (N) : SmoothG fun g : G 𝕜 n => (eig N g)⁻¹ :=
  B.IsSmoothInEntries₂.comp (f := eig N) (smooth_eigenfunction N) (contDiffOn_inv ℝ) fun g => eig_ne N g
theorem eig_K (N) (g : G 𝕜 n) {k} (hk : k ∈ MaximalCompactGL 𝕜 n) : eig N (g * k) = eig N g := by simp only [eig, B.dI_mul_compact_eq g hk]
def mu (N : ℕ) (b : G 𝕜 n) : ℂ := ∏ a : Fin n, (‖b.val a a‖ : ℂ) ^ (2 * N * (a.val + 1))
theorem eig_B (N) {b : G 𝕜 n} (hb : b.val.BlockTriangular id) (g) : eig N (b * g) = mu N b * eig N g := by
  simp only [eig, mu, L.dI_blockTriangular_mul LocalHarmonicAnalysis.Lr.ext hb, Complex.ofReal_mul, mul_pow, Finset.prod_mul_distrib]
theorem mu_ne (N) {b : G 𝕜 n} (hb : b.val.BlockTriangular id) : mu N b ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun a _ => pow_ne_zero _ (by simpa using tri_ne hb a)
def auxiliaryTransform (N : ℕ) (χ : Fin n → 𝕜 → ℂ) (a : Fin n) (x : 𝕜) : ℂ := χ a x * ((‖x‖ : ℂ) ^ (2 * N * (a.val + 1)))⁻¹
theorem cB_shf_eq_mul_inv_mu (N) (χ : Fin n → 𝕜 → ℂ) (b) : cB (auxiliaryTransform N χ) b = cB χ b * (mu N b)⁻¹ := by
  simp only [cB, auxiliaryTransform, mu, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ => by ring
theorem cB_inv_shf_eq_mul_mu (N) (χ : Fin n → 𝕜 → ℂ) (b) :
    cB (fun a x => (auxiliaryTransform N χ a x)⁻¹) b = cB (fun a x => (χ a x)⁻¹) b * mu N b := by
  simp only [cB, auxiliaryTransform, mu, ← Finset.prod_mul_distrib, mul_inv, inv_inv]
  exact Finset.prod_congr rfl fun a _ => by ring
theorem qc_shf_of_qc (N) {χ : Fin n → 𝕜 → ℂ} (q : ∀ a, IsQuasiCharacter₂ (χ a)) (a) : IsQuasiCharacter₂ (auxiliaryTransform N χ a) :=
  ⟨by simp [auxiliaryTransform, (q a).one], fun x y hx hy => by
      simp only [auxiliaryTransform, (q a).mul x y hx hy, norm_mul, Complex.ofReal_mul, mul_pow, mul_inv]; ring,
    (q a).sm.mul (((Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_id.norm 𝕜 fun _ h => h)).pow _).inv
      fun x (hx : x ≠ 0) => pow_ne_zero _ (by simpa using hx)),
    fun x hx => by simp [auxiliaryTransform, hx, (q a).un x hx]⟩
theorem nrm_shf_sub_div (N) {χ : Fin n → 𝕜 → ℂ} {ν} (h : Nrm χ ν) :
    Nrm (auxiliaryTransform N χ) fun a => ν a - (2 * N * (a.val + 1) : ℕ) / dk 𝕜 := fun a x hx => by
  have d : (dk 𝕜 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [auxiliaryTransform, norm_mul, h a x hx, norm_inv, norm_pow, Complex.norm_real, norm_norm, mul_sub, mul_div_cancel₀ _ d,
    Real.rpow_sub (norm_pos_iff.2 hx), Real.rpow_natCast, div_eq_mul_inv]
theorem ex_N (ν : Fin n → ℝ) : ∃ N : ℕ, StrictAnti fun a : Fin n => ν a - (2 * N * (a.val + 1) : ℕ) / dk 𝕜 := by
  have d : (0 : ℝ) < dk 𝕜 := Nat.cast_pos.2 Module.finrank_pos
  obtain ⟨C, hC⟩ := (Set.finite_range fun p : Fin n × Fin n => dk 𝕜 * (ν p.1 - ν p.2)).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt |C|
  refine ⟨N, fun a b l => ?_⟩
  have h1 : dk 𝕜 * (ν b - ν a) ≤ C := hC ⟨(b, a), rfl⟩
  have h2 : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast l
  have h3 := le_abs_self C
  have h4 := abs_nonneg C
  have : ν b - ν a < ((2 * N * (b.val + 1) : ℕ) - (2 * N * (a.val + 1) : ℕ) : ℝ) / dk 𝕜 := by
    rw [lt_div_iff₀ d]; push_cast; nlinarith
  rw [sub_div] at this
  simp only; linarith
variable {χ : Fin n → 𝕜 → ℂ}
theorem rt_mem_PR {f} (h : f ∈ PrincipalSeriesSubmodule₂ χ) {k} (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) : rt k f ∈ PrincipalSeriesSubmodule₂ χ :=
  ⟨smoothG_rightTranslate h.1 k, finiteUnder_rightTranslate h.2.1 hk, fun b g hb => by simp only [rt, mul_assoc, h.2.2 b _ hb]⟩
theorem mul_translate_eigenfunction_mem_principalSeries (N) {f} (h : f ∈ PrincipalSeriesSubmodule₂ (auxiliaryTransform N χ)) (x) : f * rt x (eig N) ∈ PrincipalSeriesSubmodule₂ χ := by
  refine ⟨smoothG_mul h.1 (smoothG_rightTranslate (smooth_eigenfunction N) x), LocalHarmonicAnalysis.Lr.G.finiteUnder_mul_of_finiteUnder h.2.1 ?_, fun b g hb => ?_⟩
  · have : FiniteDimensional ℂ _ := eig_fin (𝕜 := 𝕜) (n := n) N
    exact BadulescuRenardClassification.finiteUnder_of_rightTranslate_mem _ fun k _ => by rw [← Loc.rightTranslate_mul_eq]; exact rightTranslate_mem_span_translates (S := Set.univ) _ trivial
  · have := (show Eqv (auxiliaryTransform N χ) f from h.2.2) b g hb
    have m := mu_ne N hb
    show f (b * g) * eig N (b * g * x) = cB χ b * (f g * eig N (g * x))
    rw [this, mul_assoc b, eig_B N hb, cB_shf_eq_mul_inv_mu]; field_simp
theorem mul_inv_eigenfunction_mem_principalSeries_shift (N) {f} (h : f ∈ PrincipalSeriesSubmodule₂ χ) : (f * fun g => (eig N g)⁻¹) ∈ PrincipalSeriesSubmodule₂ (auxiliaryTransform N χ) := by
  refine ⟨smoothG_mul h.1 (eig_sm' N), LocalHarmonicAnalysis.Lr.G.finiteUnder_mul_of_finiteUnder h.2.1 ?_, fun b g hb => ?_⟩
  · exact B.IsRightKFiniteAlgebraValued.fin (B.IsRightKFiniteAlgebraValued.inv fun k hk => funext fun g => by simp only [rt, eig_K N g hk])
  · have := (show Eqv χ f from h.2.2) b g hb
    show f (b * g) * (eig N (b * g))⁻¹ = cB (auxiliaryTransform N χ) b * (f g * (eig N g)⁻¹)
    rw [this, eig_B N hb, cB_shf_eq_mul_inv_mu]; ring
theorem ex_ext (q : ∀ a, IsQuasiCharacter₂ (χ a)) {f₀} (h : f₀ ∈ PrincipalSeriesSubmodule₂ χ) : ∃ v, L.ExtendsConj χ f₀ v := by
  obtain ⟨v, a, b, c, -⟩ := (LocalHarmonicAnalysis.Lr.ext n).2.2 (fun a x => (χ a x)⁻¹) (fun g => conj (f₀ g)) (fun a => L.qc_inv (q a))
    fun t ht tt k hk => by
      rw [(show Eqv χ f₀ from h.2.2) t k tt, map_mul, cB, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [L.tri_K ht tt, Complex.inv_def, Complex.normSq_eq_norm_sq, (q a).un _ (L.tri_K ht tt a)]; simp
  exact ⟨v, c (Complex.continuous_conj.comp (L.continuous_of_smoothG₄ h.1)), a, b⟩
theorem apply_inv_eq_integral_maximalCompact (q : ∀ a, IsQuasiCharacter₂ (χ a)) {f₀ v f} (x : L.ExtendsConj χ f₀ v) (h : f ∈ PrincipalSeriesSubmodule₂ χ) (g) :
    pr f₀ f g⁻¹ = ∫ k : MaximalCompactGL 𝕜 n, f k * v (k * g) ∂hm _ := by
  have := L.continuous_of_smoothG₄ h.1; have := x.c
  have := LocalHarmonicAnalysis.Lr.inv n _ (by fun_prop) (L.inDualPrincipalSeries_of_eqv_inv q (show Eqv χ f from h.2.2) x.e g⁻¹ 1) g
  simp only [mul_inv_cancel_right, mul_one] at this
  rw [this, LocalHarmonicAnalysis.Lr.pr]
  congr 1; funext k; rw [x.k k k.2, mul_comm]
theorem ex_one (h : PrincipalSeriesSubmodule₂ χ ≠ ⊥) : ∃ f ∈ PrincipalSeriesSubmodule₂ χ, f 1 ≠ 0 := by
  obtain ⟨f, hf, z⟩ := (Submodule.ne_bot_iff _).1 h
  by_contra! H
  refine z (funext fun g => ?_)
  obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ g
  have := H _ (rt_mem_PR hf hk)
  rw [rt, one_mul] at this
  rw [hf.2.2 b k hb, this, mul_zero]; rfl
theorem translate_mem_span_translates {H : Type} [Group H] {S : Subgroup H} (f : H → ℂ) {k} (hk : k ∈ S) {y}
    (hy : y ∈ Submodule.span ℂ ((fun k => rt k f) '' S)) : rt k y ∈ Submodule.span ℂ ((fun k => rt k f) '' S) :=
  (Submodule.span_le.2 (by
    rintro _ ⟨x, hx, rfl⟩; exact Submodule.subset_span ⟨k * x, S.mul_mem hk hx, Loc.rightTranslate_mul_eq _ _ _⟩) :
      Submodule.span ℂ ((fun k => rt k f) '' S) ≤ (Submodule.span ℂ ((fun k => rt k f) '' S)).comap (Loc.rtL k)) hy
end InducedModule.PrincipalSeriesFinGen
open InducedModule.PrincipalSeriesFinGen SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr in
theorem InducedModule.asFg : InducedModule.AsFg := fun hA hS 𝕜 _ n χ ν q hν => by
  by_cases z : PrincipalSeriesSubmodule₂ χ = ⊥
  · exact ⟨⊥, bot_le, inferInstance, fun k _ f hf => by rw [(Submodule.mem_bot ℂ).1 hf]; rfl,
      fun Q hQ _ _ => by rw [z] at hQ ⊢; exact le_bot_iff.1 hQ⟩
  obtain ⟨f1, h1, n1⟩ := ex_one z
  obtain ⟨N, sN⟩ := ex_N (𝕜 := 𝕜) ν
  obtain ⟨f', hf', cy⟩ := LocalHarmonicAnalysis.Lr.cyc n (auxiliaryTransform N χ) _ (qc_shf_of_qc N q) (nrm_shf_sub_div N hν) sN _ (mul_inv_eigenfunction_mem_principalSeries_shift N h1)
    (mul_ne_zero n1 (inv_ne_zero (eig_ne N 1)))
  let A := Submodule.span ℂ ((fun k => rt k f') '' (UnitaryMaximalCompact 𝕜 (Fin n) : Set (G 𝕜 n)))
  let E := Submodule.span ℂ ((fun k => rt k (eig N)) '' ((⊤ : Subgroup (G 𝕜 n)) : Set (G 𝕜 n)))
  have fA : FiniteDimensional ℂ A := hf'.2.1
  have fE : FiniteDimensional ℂ E := eig_fin N
  refine ⟨A * E, ?_, Module.Finite.iff_fg.2 ((Module.Finite.iff_fg.1 fA).mul (Module.Finite.iff_fg.1 fE)),
    fun k hk f hf => ?_, fun Q hQ gQ le => ?_⟩
  · rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨k, hk, rfl⟩, _, ⟨x, -, rfl⟩, rfl⟩
    exact mul_translate_eigenfunction_mem_principalSeries N (rt_mem_PR hf' hk) x
  · exact (Submodule.mul_le.2 fun a ha e he =>
      Submodule.mul_mem_mul (translate_mem_span_translates f' hk ha) (translate_mem_span_translates (S := ⊤) (eig N) (k := k) trivial he) :
        A * E ≤ (A * E).comap (Loc.rtL k)) hf
  by_contra ne
  obtain ⟨f₁, p1, p2⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hQ ne)
  obtain ⟨f₀, h0, o1, o2⟩ := (hS 𝕜 n χ (PrincipalSeriesSubmodule₂ χ) le_rfl fun k hk f hf => rt_mem_PR hf hk).1 Q hQ
    (fun k hk f hf => (gQ f hf).2.2.1 k hk) f₁ p1 p2
  have z0 : ∀ g : G 𝕜 n, pr (0 : G 𝕜 n → ℂ) 0 g = 0 := fun g => by simp [LocalHarmonicAnalysis.Lr.pr]
  have an := hA 𝕜 n χ χ (Q.prod ⊥) (fun a => ⟨q a, q a⟩) (by
    rintro ⟨f, g⟩ ⟨hf, hg⟩
    obtain rfl : g = 0 := (Submodule.mem_bot ℂ).1 hg
    exact ⟨hQ hf, zero_mem _, fun k hk => ⟨(gQ f hf).2.2.1 k hk, rfl⟩,
      fun X => ⟨(gQ f hf).2.2.2 X, funext fun g => by simp [lieDerivativeAlong]⟩⟩) f₀ h0 0 (zero_mem _) (by
    rintro ⟨f, g⟩ ⟨hf, hg⟩
    obtain rfl : g = 0 := (Submodule.mem_bot ℂ).1 hg
    rw [z0]; exact o1 f hf)
  obtain ⟨v, x⟩ := ex_ext q h0
  have v0 := cy (eig N * v) ((L.continuous_of_smoothG₄ (smooth_eigenfunction N)).mul x.c) (fun b g hb => by
    simp only [Pi.mul_apply, eig_B N hb, x.e b g hb, cB_inv_shf_eq_mul_mu]; ring) fun g => by
      have m : f' * rt g (eig N) ∈ Q := le (Submodule.mul_mem_mul
        (Submodule.subset_span ⟨1, one_mem _, funext fun y => by simp [rt]⟩) (Submodule.subset_span ⟨g, trivial, rfl⟩))
      have := congrFun (an (_, 0) ⟨m, zero_mem _⟩) g⁻¹
      simp only at this
      rw [z0, apply_inv_eq_integral_maximalCompact q x (hQ m)] at this
      simpa only [Pi.mul_apply, rt, mul_assoc] using this
  refine o2 ?_
  have : ∀ k : MaximalCompactGL 𝕜 n, conj (f₀ k) = 0 := fun k => by
    rw [← x.k k k.2]; exact (mul_eq_zero.1 (congrFun v0 k)).resolve_left (eig_ne N _)
  simp only [LocalHarmonicAnalysis.Lr.pr, this, zero_mul, integral_zero]
end
