import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Moments.PowerSeriesEmbeddings
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.InnerMapStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.LinearForm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part07

noncomputable section
namespace ProPGrothendieck.SO.A.U
open PowerSeries Matrix ProPGrothendieck.SO.P ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped Classical
theorem coord_eq_zero_of_vanish_on_commutators {V R : Type} [Group V] [CommRing R] [IsDomain R] (F : V →* R) {r : ℕ} {b : Fin (r + 1) → V → R} (li : LinearIndependent R b) (b0 : b 0 = ⇑F - 1) {v : Fin (r + 1) → R}
    (hc : ∀ y z, Fintype.linearCombination R b v (y * z) = Fintype.linearCombination R b v y + F y * Fintype.linearCombination R b v z) (hk : ∀ u ∈ commutator V, Fintype.linearCombination R b v u = 0) (a : Fin (r + 1)) (a0 : a ≠ 0) : v a = 0 := by
  set c := Fintype.linearCombination R b v with hcd
  have F1 : ∀ y z, F (y * z * y⁻¹ * z⁻¹) = 1 := fun y z => by
    rw [map_mul, map_mul, map_mul, mul_right_comm (F y), ← map_mul F y, mul_inv_cancel, map_one, one_mul, ← map_mul, mul_inv_cancel, map_one]
  have sy : ∀ y z, c (y * z) = c (z * y) := fun y z => by
    have e : y * z = y * z * y⁻¹ * z⁻¹ * (z * y) := by group
    have o : c (y * z * y⁻¹ * z⁻¹) = 0 := hk _ (Subgroup.commutator_mem_commutator (Subgroup.mem_top y) (Subgroup.mem_top z))
    rw [e, hc, F1, one_mul, o, zero_add]
  have q : ∀ y z, (F z - 1) * c y = (F y - 1) * c z := fun y z => by
    have := sy y z
    rw [hc, hc] at this
    linear_combination -this
  obtain ⟨z, hz⟩ : ∃ z, F z - 1 ≠ 0 := by
    by_contra! o
    exact li.ne_zero 0 (b0.trans (funext o))
  have w : ∑ i, ((F z - 1) * v i - if i = 0 then c z else 0) • b i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_smul, ← Finset.smul_sum]
    rw [← Fintype.linearCombination_apply, ← hcd, b0]
    funext y
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.one_apply]
    linear_combination q y z
  have := Fintype.linearIndependent_iff.1 li _ w a
  rw [if_neg a0, sub_zero] at this
  exact (mul_eq_zero.1 this).resolve_left hz
section
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (j : k⟦X⟧ →ₐ[k] Ω) (α β : k)
theorem gradedMap_equations_at_point {r m : ℕ} {P : Matrix (Fin r) (Fin m) (PolynomialPowerSeries k⟦X⟧)} {μ₁ : Fin r → k} {ν : Fin m → k} {B₁ : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧)} {B' : Matrix (Fin m) (Fin m) (PolynomialPowerSeries k⟦X⟧)} (h1 : ∀ a i, D0 α β (P a i) + μ₁ a • P a i = ν i • P a i)
    (h2 : ∀ a i, (B₁ * P) a i + X * dw (P a i) = (P * B') a i) (a i) : X * (WeightedDerivative (algebraMap k Ω β) (P.map (mp j.toRingHom) a i) + (algebraMap k Ω (μ₁ a) - algebraMap k Ω (ν i)) • P.map (mp j.toRingHom) a i) =
      ((j (C α * X) • B₁.map (mp j.toRingHom)) * P.map (mp j.toRingHom) - P.map (mp j.toRingHom) * (j (C α * X) • B'.map (mp j.toRingHom))) a i := by
  have e1 := congrArg (mp j.toRingHom) (h1 a i)
  rw [map_add, mp_d, mp_s, mp_s] at e1
  have e2 := congrArg (mp j.toRingHom) (h2 a i)
  have mm : ∀ {s t u : ℕ} (M : Matrix (Fin s) (Fin t) (PolynomialPowerSeries k⟦X⟧)) (M' : Matrix (Fin t) (Fin u) (PolynomialPowerSeries k⟦X⟧)) a i, mp j.toRingHom ((M * M') a i) = (M.map (mp j.toRingHom) * M'.map (mp j.toRingHom)) a i := fun M M' a i => by
    rw [← Matrix.map_mul]; rfl
  rw [map_add, map_mul, mm, mm, show mp j.toRingHom X = X from PowerSeries.map_X _] at e2
  rw [Matrix.sub_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply, ← e2]
  simp only [Matrix.map_apply, Algebra.smul_def, map_sub] at e1 ⊢
  linear_combination X * e1
end
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {U : Subgroup Q} {G : Subgroup (MulAut Q)} {θ d : MulAut Q →₀ ℂ_[p]} {α β : ℂ_[p]} {x : Q → ℂ_[p]} {a : Q → Polynomial ℂ_[p]}
omit [TopologicalSpace Q] in
theorem Ac_right_unique {L : (Q → ℂ_[p]) → Q → ℂ_[p]} {c c' c'' : U → PolynomialPowerSeries ℂ_[p]⟦X⟧} (h : ActsOnCoefficients L c c') (h' : ActsOnCoefficients L c c'') : c' = c'' := funext fun y => polynomialPowerSeries_coeff_ext fun i n j => (h i n j y).trans (h' i n j y).symm
variable [IsTopologicalGroup Q] (H : AdK p G) (o : IsOpen (U : Set Q))
include H o
theorem coboundary_weight_eq_zero (m : ∀ k ∈ θ.support, k ∈ G) {ψ : U →* ℂ_[p]} (hψ : ψ ∈ FiniteOrderCharacters₂ p U) (ψ1 : ψ ≠ 1) {μ : ℂ_[p]} (h : ActsOnCoefficients (lw θ) (PlaneCharacter x a ψ - 1) (D0 α β ∘ (PlaneCharacter x a ψ - 1) - μ • (PlaneCharacter x a ψ - 1))) : μ = 0 := by
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 ψ1
  have c0 : ∀ z : U, cf 0 0 0 ((PlaneCharacter x a ψ - 1) z) = ψ z - 1 := fun z => by
    rw [Pi.sub_apply, cf_eq_cl, map_sub, ← cf_eq_cl, ← cf_eq_cl, cf_Ex_eq]
    simp [cf]
  have c1 : cf 0 1 0 ((PlaneCharacter x a ψ - 1) y) = 0 := by
    rw [Pi.sub_apply, cf_eq_cl, map_sub, ← cf_eq_cl, ← cf_eq_cl, cf_Ex_eq]
    simp [cf, Polynomial.coeff_one]
  have e := h 0 0 0 y
  have r0 : lw θ (Function.extend (↑) (cf 0 0 0 ∘ (PlaneCharacter x a ψ - 1)) 0) y = 0 := by
    simp only [lw, Finsupp.sum, Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [ad_lc H (m k hk) (O := ψ.ker.map U.subtype) (by
      rw [Subgroup.coe_map]
      exact o.isOpenEmbedding_subtypeVal.isOpenMap _ (IsLocallyConstant.isOpen_fiber hψ 1)) (by
      rintro _ ⟨n, hn, rfl⟩
      have e1 : (U.subtype n * y.1 : Q) = ((n * y : U) : Q) := rfl
      rw [e1, Subtype.val_injective.extend_apply, Subtype.val_injective.extend_apply, Function.comp_apply, Function.comp_apply, c0, c0, map_mul, MonoidHom.mem_ker.1 hn, one_mul]), smul_zero]
  rw [r0, Pi.sub_apply, cf_eq_cl, map_sub, ← cf_eq_cl, ← cf_eq_cl, Function.comp_apply, cf_D0₂, Pi.smul_apply, cf_eq_cl _ _ _ (μ • _), map_smul, ← cf_eq_cl, c0, c1] at e
  have : μ * (ψ y - 1) = 0 := by simpa using e
  exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hy)
theorem column_equations_in_graded_basis (m : ∀ k ∈ θ.support ∪ d.support, k ∈ G) {E : U → PolynomialPowerSeries ℂ_[p]⟦X⟧} {r : ℕ} {b : Fin r → U → PolynomialPowerSeries ℂ_[p]⟦X⟧} {μ B} (q : ∀ c ∈ PlaneCocycles E, ∀ i n j, IsPolynomialAlongLayer (xt i n j c)) (s : Ba θ d α β E b μ B) (v z : Fin r → PolynomialPowerSeries ℂ_[p]⟦X⟧) (ν : ℂ_[p])
    (h1 : ActsOnCoefficients (lw θ) (Fintype.linearCombination _ b v) (D0 α β ∘ Fintype.linearCombination _ b v - ν • Fintype.linearCombination _ b v))
    (h2 : ActsOnCoefficients (lw d) (Fintype.linearCombination _ b v) ((fun y => X * dw (Fintype.linearCombination _ b v y)) - Fintype.linearCombination _ b z)) :
    (∀ a, D0 α β (v a) + μ a • v a = ν • v a) ∧ ∀ a, (B *ᵥ v) a + X * dw (v a) = z a := by
  obtain ⟨a1, a2⟩ := ax_ad_eq_de H o m q s _ rfl
  have inj := linearIndependent_iff_injective_fintypeLinearCombination.1 s.1
  have e1 : ν • Fintype.linearCombination _ b v = Fintype.linearCombination _ b fun a => D0 α β (v a) + μ a • v a := sub_right_injective (Ac_right_unique h1 (a1 v).ac)
  have e2 := Ac_right_unique h2 (a2 0 v).ac
  simp only [if_true, pow_zero, one_smul] at e2
  have e3 : Fintype.linearCombination _ b z = Fintype.linearCombination _ b (de α β μ B 0 v) := sub_right_injective e2
  have e4 : Fintype.linearCombination (PolynomialPowerSeries ℂ_[p]⟦X⟧) b (ν • v) = ν • Fintype.linearCombination _ b v := LinearMap.map_smul_of_tower _ ν v
  refine ⟨fun a => (congrFun (inj (e4.trans e1)) a).symm, fun a => ?_⟩
  rw [inj e3]
  simp [de]
end
theorem powerSeriesEmbedding_key (hl : ProPGrothendieck.VirtuallySolubleAction.LogarithmsOnPolynomialFunctions) (ba : P.GradedBasesMoments) (l2 : P.L2) (i : P.InnerMapsOnPlane) : P.ForallWeightPlanes fun p _ _ _ _ G θ d α β U x a => MulAut.conj.range ≤ G → ∀ ψ ∈ FiniteOrderCharacters₂ p U, ψ ≠ 1 → (∀ y : U, x y = 0 → ψ y = 1) →
    ∀ (r : ℕ) (b : Fin (r + 1) → U → PolynomialPowerSeries ℂ_[p]⟦X⟧) μ B, Ba θ d α β (PlaneCharacter x a ψ) b μ B → b 0 = PlaneCharacter x a ψ - 1 →
    ∀ (m : ℕ) (c : Fin (m + 1) → U → PolynomialPowerSeries ℂ_[p]⟦X⟧) (ν : Fin (m + 1) → ℂ_[p]) (B' : Matrix (Fin (m + 1)) (Fin (m + 1)) (PolynomialPowerSeries ℂ_[p]⟦X⟧)), LinearIndependent (PolynomialPowerSeries ℂ_[p]⟦X⟧) c → c 0 = PlaneCharacter x a (1 : U →* _) - 1 →
    (∀ i, c i ∈ PlaneCocycles (PlaneCharacter x a (1 : U →* _)) ∧ ActsOnCoefficients (lw θ) (c i) (D0 α β ∘ c i - ν i • c i) ∧ ActsOnCoefficients (lw d) (c i) ((fun y => X * dw (c i y)) - ∑ j, B' j i • c j)) →
    μ 0 = 0 ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ_[p] Ω) (j j' : ℂ_[p]⟦X⟧ →ₐ[ℂ_[p]] Ω) (u : Matrix (Fin (r + 1)) (Fin (m + 1)) (PolynomialPowerSeries Ω)), j' X ≠ 0 ∧ j' X = j X ∧ Function.Injective u.mulVec ∧ (∀ a ≠ 0, u a 0 = 0) ∧
      ∀ a b, X * (WeightedDerivative (algebraMap ℂ_[p] Ω β) (u a b) + algebraMap ℂ_[p] Ω (μ a - ν b) • u a b) = ((j' (C α * X) • B.map (mp j'.toRingHom)) * u - u * (j (C α * X) • B'.map (mp j.toRingHom))) a b := by
  rintro p _ Q _ _ _ _ _ _ g a' b' G₀ p2 pp sf i1 i2 E _ _ _ _ κ ct sm θ d U su op α β x a a0 pn le ψ hψ ψ1 xs r b μ B sb b0 m c ν B' ci c0 hc
  have H := ad_k hl p Q g a' b' G₀ p2 pp sf i1 i2 E κ ct sm
  have h1 : (1 : U →* ℂ_[p]) ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.const 1
  have hx := pn.1
  have ha := fun n => (pn.2.2.2.2.2 n _ rfl).1
  obtain ⟨k1, k2, k3, -⟩ := i p Q g a' b' G₀ p2 pp sf i1 i2 E κ ct sm θ d U su op α β x a a0 pn le _ rfl
  obtain ⟨r₀, hb⟩ := ba p Q g a' b' G₀ p2 pp sf i1 i2 E κ ct sm θ d U su op α β x a a0 pn
  obtain ⟨b₁, μ₁, B₁, -, -, s₁, -⟩ := hb 1 h1
  obtain ⟨b₂, μ₂, B₂, -, -, s₂, -⟩ := hb ψ hψ
  obtain rfl : r₀ = r + 1 := by
    have e1 := finrank_span_eq_card s₂.1
    have e2 := finrank_span_eq_card sb.1
    rw [s₂.2.1] at e1
    rw [sb.2.1] at e2
    simpa using e1.symm.trans e2
  obtain ⟨Ω, _, _, j, j', u, jX, jj, iw, fl⟩ := l2 p Q g a' b' G₀ p2 pp sf i1 i2 E κ ct sm θ d U su op α β x a a0 pn _ k1 k2 k3 1 h1 ψ hψ xs (r + 1) b₁ b μ₁ μ B₁ B s₁ (by rw [one_mul]; exact sb)
  simp only [one_mul] at fl
  have pq := fun c => coeff_planeCocycle_polynomial (x := x) (a := a) (c := c) h1 op fun O o => (H.2 O o).1
  have ex : ∀ i, ∃ v : Fin (r + 1) → PolynomialPowerSeries ℂ_[p]⟦X⟧, Fintype.linearCombination _ b₁ v = c i := fun i => by
    have := (hc i).1
    rw [← s₁.2.1] at this
    obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 this
    exact ⟨v, by rw [Fintype.linearCombination_apply]; exact hv⟩
  choose P hP using ex
  have col := fun i => column_equations_in_graded_basis H op su pq s₁ (P i) (∑ j, B' j i • P j) (ν i) (by rw [hP]; exact (hc i).2.1) (by rw [hP, map_sum]; simp only [map_smul, hP]; exact (hc i).2.2)
  let Pm : Matrix (Fin (r + 1)) (Fin (m + 1)) (PolynomialPowerSeries ℂ_[p]⟦X⟧) := of fun a i => P i a
  have q1 : ∀ a i, D0 α β (Pm a i) + μ₁ a • Pm a i = ν i • Pm a i := fun a i => (col i).1 a
  have q2 : ∀ a i, (B₁ * Pm) a i + X * dw (Pm a i) = (Pm * B') a i := fun a i => by
    simpa [Pm, Matrix.mul_apply, mulVec, dotProduct, Finset.sum_apply, mul_comm] using (col i).2 a
  have ji := injective_of_map_X_ne_zero j jX
  have li : LinearIndependent (PolynomialPowerSeries ℂ_[p]⟦X⟧) Pmᵀ := LinearIndependent.of_comp (Fintype.linearCombination _ b₁) (by convert ci using 1; exact funext hP)
  have inj := injective_mulVec_map_of_linearIndependent (mp j.toRingHom) (l2_i ji) Pm li
  have jc : j' (C α * X) = j (C α * X) := by rw [map_mul, map_mul, jj]; exact congrArg (· * _) ((j'.commutes α).trans (j.commutes α).symm)
  refine ⟨coboundary_weight_eq_zero H op (fun k hk => su k (Finset.mem_union_left _ hk)) hψ ψ1 (by have := (sb.2.2 0).1; rwa [b0] at this), Ω, _, _, j, j', u * Pm.map (mp j.toRingHom), jj ▸ jX, jj, fun v v' h => ?_, fun e e0 => ?_, fun e f => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec] at h
    exact inj (mulVec_injective_of_isUnit iw.1 h)
  · let F₁ : U →* PolynomialPowerSeries ℂ_[p]⟦X⟧ := ⟨⟨PlaneCharacter x a 1, Ex_one 1 hx ha⟩, Ex_mul 1 hx ha⟩
    let F₂ : U →* PolynomialPowerSeries ℂ_[p]⟦X⟧ := ⟨⟨PlaneCharacter x a ψ, Ex_one ψ hx ha⟩, Ex_mul ψ hx ha⟩
    have n1 : ⇑F₁ - 1 ≠ 0 := c0 ▸ ci.ne_zero 0
    have n2 : ⇑F₂ - 1 ≠ 0 := b0 ▸ sb.1.ne_zero 0
    have m1 : P 0 ∈ (WordKilledCocycles (⁅U, U⁆.map MulAut.conj) (PlaneCharacter x a 1) 1).comap (Fintype.linearCombination _ b₁) := by
      rw [Submodule.mem_comap, hP]
      exact (in_f F₁ n1 (hc 0).1).1.2 fun w hw => by rw [c0]; exact sub_eq_zero.2 (in_1 F₁ hw)
    have m2 : u *ᵥ (mp j.toRingHom ∘ P 0) ∈ Submodule.span (PolynomialPowerSeries Ω) ((mp j'.toRingHom ∘ ·) '' ((WordKilledCocycles (⁅U, U⁆.map MulAut.conj) (PlaneCharacter x a ψ) 1).comap (Fintype.linearCombination _ b) : Set _)) := by
      rw [← fl 1]
      exact Submodule.mem_map_of_mem (f := u.mulVecLin) (Submodule.subset_span ⟨P 0, m1, rfl⟩)
    refine Submodule.span_induction (p := fun w _ => w e = 0) ?_ rfl (fun _ _ _ _ s t => by rw [Pi.add_apply, s, t, add_zero]) (fun _ _ _ s => by rw [Pi.smul_apply, s, smul_zero]) m2
    rintro _ ⟨v, hv, rfl⟩
    have cz : Fintype.linearCombination _ b v ∈ PlaneCocycles (PlaneCharacter x a ψ) := (Submodule.span_le.2 fun c o => o.1 : WordKilledCocycles _ _ _ ≤ PlaneCocycles _) hv
    exact (congrArg (mp j'.toRingHom) (coord_eq_zero_of_vanish_on_commutators F₂ sb.1 b0 (mem_planeCocycles_iff.1 cz).2 ((in_f F₂ n2 cz).1.1 hv) e e0)).trans (map_zero _)
  · rw [jc, map_sub]
    exact intertwiner_mul (algebraMap _ Ω β) (μ := fun a => algebraMap _ Ω (μ a)) (μ₁ := fun a => algebraMap _ Ω (μ₁ a)) (ν := fun a => algebraMap _ Ω (ν a)) (fun a c => by rw [← map_sub]; exact iw.2 a c) (gradedMap_equations_at_point j α β q1 q2) e f
end ProPGrothendieck.SO.A.U
