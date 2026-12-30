import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.PlaneRepresentation.SimpleModuleComponent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.EquivariantMapsBound
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.PullbackAlongGroupMap

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.A
open Module Function TensorProduct ProPGrothendieck.AbsoluteGenusZero.N Polynomial
theorem a4_S {G R : Type} [Group G] [Ring R] (ρ : G →* R) {x i : G} {l : ℕ} (h : x ^ l = 1) (s : SemiconjBy i x x⁻¹) : Commute (ρ i) (∑ k ∈ Finset.range l, ρ x ^ k) := by
  have a : ∑ k ∈ Finset.range l, ρ (x⁻¹ ^ k) = ∑ k ∈ Finset.range l, ρ x ^ k := by
    have b := geom_sum_mul (ρ x) l
    rw [← map_pow, h, map_one, sub_self, mul_sub, mul_one, sub_eq_zero] at b
    rw [← b, Finset.sum_mul, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k m => ?_
    have := Finset.mem_range.1 m
    rw [← map_pow, ← map_mul, inv_pow, inv_eq_of_mul_eq_one_left (show x ^ k * x * x ^ (l - 1 - k) = 1 by rw [← pow_succ, ← pow_add, ← h]; congr 1; omega)]
  rw [Commute, SemiconjBy, Finset.mul_sum, ← a, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [← map_pow, ← map_mul, ← map_mul, (s.pow_right k).eq]
theorem a4_so {p : ℕ} [Fact p.Prime] {G Z M K Y : Type} [Group G] [AddCommGroup Z] [Module ℚ_[p] Z] [AddCommGroup M] [Module ℚ_[p] M] [Field K] [Algebra ℚ_[p] K] [AddCommGroup Y] [Module K Y] [Module ℚ_[p] Y]
    [IsScalarTower ℚ_[p] K Y] {C : Cy p G Z} {g : G → End ℚ_[p] M} {L S d m N} (so : C.DeterminantHypotheses g L S d m N) (r : (M →ₗ[ℚ_[p]] Z) →ₗ[ℚ_[p]] Y) (r0 : ∃ j ∈ L, r j ≠ 0) {θ : K} (hx : ∀ j, r (j ∘ₗ g d) = θ • r j)
    (Q : Submodule K Y → Prop) (hq : ∀ i, ∃ η : End K Y, (∀ j, r (C.q i ∘ₗ j) = η (r j)) ∧ ∀ D, Q D → ∀ y ∈ D, η y ∈ D)
    (ht : ∀ σ : S, ∃ η : End K Y, (∀ j, r (C.t σ.1⁻¹ ∘ₗ j ∘ₗ g σ) = η (r j)) ∧ ∀ D, Q D → ∀ y ∈ D, η y ∈ D) :
    finrank K (Submodule.span K (r '' L)) = 2 * N ∧ ∀ D ≤ Submodule.span K (r '' L), Q D → D = ⊥ ∨ D = Submodule.span K (r '' L) := by
  obtain ⟨-, rk, -, -, -, si, ce⟩ := s1_holds p G Z M C g L S d m N so _ rfl
  obtain ⟨j0, j1, j2⟩ := r0
  generalize hD : Submodule.span ℚ_[p] (L : Set (M →ₗ[ℚ_[p]] Z)) = D at rk si ce
  have mem : ∀ j ∈ L, j ∈ D := fun j o => hD ▸ Submodule.subset_span o
  have pp : p.Prime := Fact.out
  have : FiniteDimensional ℚ_[p] D := by
    by_contra n
    have := so.ac.1
    have k := so.rk
    rw [finrank_of_not_finite n] at rk
    have : Subsingleton M := finrank_zero_iff.1 (show finrank ℚ_[p] M = 0 by omega)
    exact j2 (by rw [Subsingleton.elim j0 0, map_zero])
  choose η h1 h2 using hq
  choose μ h3 h4 using ht
  let O : Fin 2 ⊕ S → End ℚ_[p] (M →ₗ[ℚ_[p]] Z) := Sum.elim (fun i => LinearMap.llcomp _ _ _ _ (C.q i)) fun σ => LinearMap.llcomp _ _ _ _ (C.t σ.1⁻¹) ∘ₗ LinearMap.lcomp _ _ (g σ)
  have st : ∀ γ, ∀ j ∈ D, O γ j ∈ D := fun γ => hD.ge.trans ((Submodule.span_le (p := D.comap (O γ))).2 fun j o => by
    rcases γ with i | σ
    exacts [mem _ ((so.la.2.2 j o).1 i), mem _ ((so.la.2.2 j o).2 _ (so.dk.1 σ.2))])
  have td : C.t d⁻¹ = 1 := by
    have := C.mul.2 d (so.dk.1 so.dk.2.1) _ (inv_mem (so.dk.1 so.dk.2.1))
    rwa [mul_inv_cancel, C.mul.1, so.dk.2.2.1, one_mul, eq_comm] at this
  let x := (O (.inr ⟨d, so.dk.2.1⟩)).restrict (st _)
  have hx' : ∀ j, (x j).1 = j.1 ∘ₗ g d := fun j => show C.t d⁻¹ ∘ₗ _ = _ by rw [td]; rfl
  have ae : ∀ (c : ℚ_[p][X]) j, (aeval x c j).1 = j.1 ∘ₗ aeval (g d) c := fun c j => by
    induction c using Polynomial.induction_on with
    | C a => simp [Algebra.algebraMap_eq_smul_one, LinearMap.comp_smul, End.one_eq_id]
    | add a b h1 h2 => simp [h1, h2, LinearMap.comp_add]
    | monomial e a h => rw [pow_succ, ← mul_assoc, map_mul (aeval (g d)), mul_comm, map_mul, aeval_X, aeval_X, End.mul_apply, hx', h]; rfl
  have := a4_den (s1_irr p m) (fun γ => (O γ).restrict (st γ)) x (LinearMap.ext fun j => Subtype.ext (by
      rw [ae, ← map_cyclotomic_int, ← algebraMap_int_eq, aeval_map_algebraMap, so.dk.2.2.2.1]; exact LinearMap.comp_zero _))
    (fun γ => LinearMap.ext fun j => Subtype.ext (by
      show O γ (x j).1 = (x _).1
      rw [hx', hx']
      rcases γ with i | σ
      · rfl
      · exact congrArg (C.t σ.1⁻¹ ∘ₗ j.1 ∘ₗ ·) (so.dk.2.2.2.2 _ (so.dk.1 σ.2)).eq.symm))
    (fun W h => (si (W.map D.subtype) (D.map_subtype_le _) (by
      rintro _ ⟨j, o, rfl⟩
      exact ⟨fun i => ⟨_, h (.inl i) j o, rfl⟩, fun σ s => ⟨_, h (.inr ⟨σ, s⟩) j o, rfl⟩⟩)).imp (fun e => Submodule.map_injective_of_injective D.injective_subtype (by simpa using e))
        fun e => Submodule.map_injective_of_injective D.injective_subtype (by simpa using e))
    (fun e h => by
      obtain ⟨f, hf⟩ := (D.subtype ∘ₗ e).exists_extend
      replace hf : ∀ j : D, f j = e j := LinearMap.congr_fun hf
      have k : ∀ γ j (o : j ∈ D), f (O γ j) = O γ (f j) := fun γ j o => by
        rw [hf ⟨_, st γ j o⟩, hf ⟨j, o⟩]
        exact congrArg Subtype.val (LinearMap.congr_fun (h γ).eq ⟨j, o⟩)
      obtain ⟨c, hc⟩ := ce f fun j o => ⟨(hf ⟨j, o⟩).symm ▸ (e _).2, fun i => k (.inl i) j o, fun σ s => k (.inr ⟨σ, s⟩) j o⟩
      exact ⟨c, LinearMap.ext fun j => Subtype.ext (by rw [ae, ← hf, hc _ j.2])⟩)
    (n := 2 * N) (by rw [rk, natDegree_cyclotomic, Nat.totient_prime_pow_succ pp]; ring) (r ∘ₗ D.subtype) (fun e => j2 (LinearMap.congr_fun e ⟨j0, mem _ j1⟩)) (θ := θ)
    (fun j => (congrArg r (hx' j)).trans (hx _)) (Sum.elim η μ) (by rintro (i | σ) j; exacts [h1 i j.1, h3 σ j.1])
  rw [show Submodule.span K (Set.range (r ∘ₗ D.subtype)) = Submodule.span K (r '' L) by
    rw [← LinearMap.coe_range, LinearMap.range_comp, Submodule.range_subtype, ← hD, Submodule.map_span, Submodule.span_span_of_tower]] at this
  exact ⟨this.1, fun W le q => this.2 W le (by rintro (i | σ); exacts [h2 i W q, h4 σ W q])⟩
section
variable {K Y : Type} [Field K] [AddCommGroup Y] [Module K Y] {D D' I : End K Y} {θ : K} (t0 : θ ≠ 0) (h1 : D * D' = 1) (h2 : D' * D = 1) (h3 : I * D = D' * I) (h4 : I * D' = D * I) {u v : Y}
include t0
include h1 h3 in
theorem a4_v (a : I v = v) (b : D v + D' v = (θ + θ⁻¹) • v) : D (D v - θ⁻¹ • v) = θ • (D v - θ⁻¹ • v) ∧ D v - θ⁻¹ • v + I (D v - θ⁻¹ • v) = (θ - θ⁻¹) • v := by
  have c := congrArg D b
  have e : I (D v) = D' (I v) := LinearMap.congr_fun h3 v
  rw [map_add, map_smul, show D (D' v) = v from LinearMap.congr_fun h1 v] at c
  rw [map_sub, map_sub, map_smul, map_smul, e, a, smul_sub, smul_smul, mul_inv_cancel₀ t0, one_smul]
  exact ⟨by linear_combination (norm := module) c, by linear_combination (norm := module) b⟩
include h2 h3 h4 in
theorem a4_u (a : D u = θ • u) : D' u = θ⁻¹ • u ∧ D (I u) = θ⁻¹ • I u ∧ D' (I u) = θ • I u ∧ D (u + I u) - θ⁻¹ • (u + I u) = (θ - θ⁻¹) • u := by
  have b : D' u = θ⁻¹ • u := by rw [eq_inv_smul_iff₀ t0, ← map_smul, ← a]; exact LinearMap.congr_fun h2 u
  have c : D (I u) = θ⁻¹ • I u := (LinearMap.congr_fun h4 u).symm.trans (by rw [End.mul_apply, b, map_smul])
  exact ⟨b, c, (LinearMap.congr_fun h3 u).symm.trans (by rw [End.mul_apply, a, map_smul]), by rw [map_add, a, c]; module⟩
theorem a4_k {G : Type} [Group G] (ρ : G →* End K Y) {d i : G} (ii : i * i = 1) (s : i * d * i = d⁻¹) {δ ν : G} (m : ν⁻¹ * δ ∈ Subgroup.closure {d, i}) (c1 : Commute δ d) (c2 : Commute ν i) (ne : θ - θ⁻¹ ≠ 0) :
    ∃ c : K, ∀ v, ρ i v = v → ρ d v + ρ d⁻¹ v = (θ + θ⁻¹) • v → ρ δ (ρ d v - θ⁻¹ • v) = c • (ρ d (ρ ν v) - θ⁻¹ • ρ ν v) := by
  have h1 : ρ d * ρ d⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h2 : ρ d⁻¹ * ρ d = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have h3 : ρ i * ρ d = ρ d⁻¹ * ρ i := by rw [← map_mul, ← map_mul, ← s, mul_assoc, ii, mul_one]
  have h4 : ρ i * ρ d⁻¹ = ρ d * ρ i := by rw [← map_mul, ← map_mul, ← s, ← mul_assoc, ← mul_assoc, ii, one_mul]
  have i2 : ∀ u, ρ i (ρ i u) = u := fun u => by rw [← End.mul_apply, ← map_mul, ii, map_one]; rfl
  obtain ⟨c, c', h⟩ : ∃ c c' : K, ∀ u, ρ d u = θ • u → ρ (ν⁻¹ * δ) u = c • u + c' • ρ i u := by
    generalize ν⁻¹ * δ = κ at m
    have k : ∀ y (c c' : K), (∀ u, ρ d u = θ • u → ρ y u = c • u + c' • ρ i u) → ∀ u, ρ d u = θ • u → ρ (i * y) u = c' • u + c • ρ i u := fun y c c' h u o => by
      rw [map_mul, End.mul_apply, h u o, map_add, map_smul, map_smul, i2, add_comm]
    induction m using Subgroup.closure_induction_left with
    | one => exact ⟨1, 0, by simp⟩
    | mul_left x o y _ h =>
      obtain ⟨c, c', h⟩ := h
      rcases o with rfl | rfl
      · exact ⟨c * θ, c' * θ⁻¹, fun u o => by rw [map_mul, End.mul_apply, h u o, map_add, map_smul, map_smul, o, (a4_u t0 h2 h3 h4 o).2.1, smul_smul, smul_smul]⟩
      · exact ⟨_, _, k y c c' h⟩
    | inv_mul_cancel x o y _ h =>
      obtain ⟨c, c', h⟩ := h
      rcases o with rfl | rfl
      · exact ⟨c * θ⁻¹, c' * θ, fun u o => by rw [map_mul, End.mul_apply, h u o, map_add, map_smul, map_smul, (a4_u t0 h2 h3 h4 o).1, (a4_u t0 h2 h3 h4 o).2.2.1, smul_smul, smul_smul]⟩
      · exact ⟨c', c, by rw [inv_eq_of_mul_eq_one_left ii]; exact k y c c' h⟩
  refine ⟨c + c', fun v a b => smul_right_injective _ ne ?_⟩
  obtain ⟨e1, e2⟩ := a4_v t0 h1 h3 a b
  generalize ρ d v - θ⁻¹ • v = u at e1 e2
  have e3 : ρ δ u = ρ ν (c • u + c' • ρ i u) := by rw [← h u e1, ← End.mul_apply, ← map_mul, mul_inv_cancel_left]
  have e4 : ρ δ u + ρ i (ρ δ u) = ((c + c') * (θ - θ⁻¹)) • ρ ν v := by
    rw [e3, ← End.mul_apply (ρ i), ← (c2.map ρ).eq, End.mul_apply, mul_smul, show (θ - θ⁻¹) • ρ ν v = ρ ν (u + ρ i u) by rw [e2, map_smul]]
    simp only [map_add, map_smul, i2]
    module
  have := (a4_u t0 h2 h3 h4 (u := ρ δ u) (by rw [← End.mul_apply, ← (c1.map ρ).eq, End.mul_apply, e1, map_smul])).2.2.2
  rw [e4, map_smul] at this
  linear_combination (norm := module) -this
end
variable {l : ℕ} [Fact l.Prime] {w : ℕ} {E : Subfield ℂ_[l]} (a : E →ₙ+* End ℚ_[l] (Fin w → ℚ_[l]))
theorem a4_q (q : ℚ) (x : E) : a (q • x) = (q : ℚ_[l]) • a x := map_ratCast_smul a ℚ ℚ_[l] q x
theorem mem_plane_iff_eigenvector (nf : NumberField E) {η : ℂ_[l]} (h : E = Subfield.closure {η}) {T} (ha : ∀ e : E, e.1 = η → a e = T * a 1) {v} :
    v ∈ pl a ↔ (a 1).baseChange ℂ_[l] v = v ∧ T.baseChange ℂ_[l] v = η • v := by
  simp only [pl, Submodule.mem_iInf, End.mem_eigenspace_iff]
  refine ⟨fun o => ?_, fun ⟨b, c⟩ => a4_ind nf h _ (by simpa using b) (fun e o => by rw [ha e o, LinearMap.baseChange_mul, End.mul_apply, b, c, o])
    (fun x y s t => by rw [map_add, LinearMap.baseChange_add, LinearMap.add_apply, s, t, ← add_smul]; rfl)
    (fun x y s t => by rw [map_mul, LinearMap.baseChange_mul, End.mul_apply, t, map_smul, s, smul_smul, mul_comm]; rfl) fun q x s => ?_⟩
  · have b := (o 1).trans (one_smul _ _)
    have c := o ⟨η, h.ge (Subfield.subset_closure rfl)⟩
    rw [ha _ rfl, LinearMap.baseChange_mul, End.mul_apply, b] at c
    exact ⟨b, c⟩
  · rw [a4_q, LinearMap.baseChange_smul, LinearMap.smul_apply, s, ← algebraMap_smul ℂ_[l], map_ratCast, smul_smul, Rat.smul_def]; rfl
theorem a4_P {z : End ℚ_[l] (Fin w → ℚ_[l])} (h : z ^ l = 1) {P} (hP : P = 1 - (l : ℚ_[l])⁻¹ • ∑ k ∈ Finset.range l, z ^ k) : (∀ x, P x ∈ (z - 1).range) ∧ (∀ v ∈ (z - 1).range, P v = v) ∧
    ∀ (ζ : ℂ_[l]) u, IsPrimitiveRoot ζ l → z.baseChange ℂ_[l] u = ζ • u → P.baseChange ℂ_[l] u = u := by
  have pp : l.Prime := Fact.out
  have l0 : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 pp.ne_zero
  refine ⟨fun x => ?_, ?_, fun ζ u t o => ?_⟩
  · have : P = -(l : ℚ_[l])⁻¹ • ∑ k ∈ Finset.range l, (z - 1) * ∑ j ∈ Finset.range k, z ^ j := by
      simp only [mul_geom_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℚ_[l], hP, smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ l0]
      module
    rw [this, ← Finset.mul_sum]
    exact Submodule.smul_mem _ _ ⟨_, rfl⟩
  · rintro _ ⟨x, rfl⟩
    rw [← End.mul_apply, hP, sub_mul, smul_mul_assoc, geom_sum_mul, h, sub_self, smul_zero, sub_zero, one_mul]
  · have k : ∀ j : ℕ, (z.baseChange ℂ_[l] ^ j) u = ζ ^ j • u := fun j => by
      induction j with
      | zero => simp
      | succ j b => rw [pow_succ, End.mul_apply, o, map_smul, b, smul_smul, pow_succ']
    have := congrArg (End.baseChangeHom ℚ_[l] ℂ_[l] _ · u) hP
    simp only [map_sub, map_one, map_smul, map_sum, map_pow, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply] at this
    refine this.trans ?_
    erw [Finset.sum_congr rfl fun j _ => k j]
    rw [← Finset.sum_smul, t.geom_sum_eq_zero pp.one_lt]; simp
end ProPGrothendieck.FourPuncturedLine.A
