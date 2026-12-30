import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.Statement
import Gln.Functoriality.SmallRank.PadicGroups.HyperspecialSubgroups.HermitianMatricesLocalRing
section
open Polynomial Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.TwistedOrbitalIntegral
section grp
variable {G : Type} [CommGroup G] [Finite G]

theorem herbrand_exists_norm_eq_of_hilbert90 (σ : G →* G) (hσ : ∀ x, σ (σ x) = x) (h90 : ∀ x, σ x * x = 1 → ∃ y, x = (σ y)⁻¹ * y) (z : G)
    (hz : σ z = z) : ∃ u, σ u * u = z := by
  let φ : G →* G := σ * MonoidHom.id _
  let ψ : G →* G := σ⁻¹ * MonoidHom.id _
  have hφ : ∀ x, φ x = σ x * x := fun x => rfl
  have hψ : ∀ x, ψ x = (σ x)⁻¹ * x := fun x => rfl
  have h1 : φ.range ≤ ψ.ker := by
    rintro _ ⟨x, rfl⟩
    rw [MonoidHom.mem_ker, hψ, hφ, map_mul, hσ, mul_comm x (σ x)]; exact inv_mul_cancel _
  have h2 : φ.ker ≤ ψ.range := fun x hx => by
    obtain ⟨y, hy⟩ := h90 x hx
    exact ⟨y, by rw [hψ, hy]⟩
  have c1 := φ.ker.card_mul_index
  have c2 := ψ.ker.card_mul_index
  rw [Subgroup.index_ker] at c1 c2
  have c3 := Subgroup.card_le_of_le h2
  have c4 : Nat.card ψ.ker ≤ Nat.card φ.range := by
    have p : 0 < Nat.card ψ.range := Nat.card_pos
    nlinarith
  have e := Subgroup.eq_of_le_of_card_ge h1 c4
  have : z ∈ ψ.ker := by rw [MonoidHom.mem_ker, hψ, hz]; exact inv_mul_cancel _
  obtain ⟨x, hx⟩ := e ▸ this
  exact ⟨x, hx⟩

theorem herbrand_mod_finite_index {H : Type} [CommGroup H] (V : Subgroup H) (hV : Finite (H ⧸ V)) (σ : H →* H)
    (hσ : ∀ x, σ (σ x) = x) (hσV : ∀ x ∈ V, σ x ∈ V)
    (h90 : ∀ x, σ x * x ∈ V → ∃ y, ((σ y)⁻¹ * y)⁻¹ * x ∈ V) (z : H) (hz : σ z = z) :
    ∃ u, (σ u * u)⁻¹ * z ∈ V := by
  let σ' : H ⧸ V →* H ⧸ V := QuotientGroup.map V V σ hσV
  have hσ' : ∀ x : H, σ' (x : H ⧸ V) = ((σ x : H) : H ⧸ V) := fun x => rfl
  obtain ⟨u, hu⟩ := herbrand_exists_norm_eq_of_hilbert90 σ' (fun x => by
      induction x using QuotientGroup.induction_on with | H x => rw [hσ', hσ', hσ])
    (fun x hx => by
      induction x using QuotientGroup.induction_on with | H x =>
      rw [hσ', ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff] at hx
      obtain ⟨y, hy⟩ := h90 x hx
      refine ⟨(y : H ⧸ V), ?_⟩
      rw [hσ', ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
      exact (QuotientGroup.eq.2 hy).symm) (z : H ⧸ V) (by rw [hσ', hz])
  induction u using QuotientGroup.induction_on with | H u =>
  rw [hσ', ← QuotientGroup.mk_mul] at hu
  exact ⟨u, QuotientGroup.eq.1 hu⟩
end grp

section ff
variable {k : Type} [Field k] [Finite k]

theorem exists_det_smul_one_add_smul_ne_zero (σ : k →+* k) (hσ : ∀ x, σ (σ x) = x) {a : k} (ha : σ a ≠ a) {q N : ℕ}
    (hq : Nat.card k = q ^ 2) (hN : N ≤ q) (X : Matrix (Fin N) (Fin N) k) :
    ∃ ξ : k, ξ ≠ 0 ∧ (ξ • (1 : Matrix (Fin N) (Fin N) k) + σ ξ • X).det ≠ 0 := by
  classical
  have := Fintype.ofFinite k
  let s : kˣ →* kˣ := Units.map σ.toMonoidHom
  let D : kˣ →* kˣ := s⁻¹ * MonoidHom.id _
  have hD : ∀ x, (D x : k) = (σ x)⁻¹ * x := fun x => by simp [D, s]
  have hk : Nat.card D.ker + 1 ≤ q := by
    let F : Finset k := Finset.univ.filter fun x => σ x = x
    have hF : (Nat.card D.ker) + 1 ≤ F.card := by
      have : Nat.card D.ker = ((F.erase 0)).card := by
        rw [← Nat.card_eq_finsetCard]
        refine Nat.card_congr ⟨fun x => ⟨x.1.1, by
            have h := congrArg Units.val x.2
            rw [hD] at h
            simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, F]
            refine ⟨x.1.ne_zero, ?_⟩
            have h0 : σ x.1.1 ≠ 0 := (map_ne_zero σ).2 x.1.ne_zero
            field_simp at h; simpa [Units.val_one] using h.symm⟩,
          fun y => ⟨Units.mk0 y.1 (Finset.mem_erase.1 y.2).1, by
            rw [MonoidHom.mem_ker]; refine Units.ext ?_
            rw [hD, Units.val_mk0, (Finset.mem_filter.1 (Finset.mem_erase.1 y.2).2).2]
            exact inv_mul_cancel₀ (Finset.mem_erase.1 y.2).1⟩,
          fun x => by ext; rfl, fun y => rfl⟩
      rw [this, Finset.card_erase_add_one]; simp [F]
    have hinj : F.card * F.card ≤ q ^ 2 := by
      rw [← hq, ← Finset.card_product, Nat.card_eq_fintype_card, ← Finset.card_univ]
      refine Finset.card_le_card_of_injOn (fun p => p.1 + p.2 * a) (fun _ _ => Finset.mem_univ _) ?_
      rintro ⟨x, y⟩ hp ⟨x', y'⟩ hp' e
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and, F] at hp hp' e
      have hd : a - σ a ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
      have e2 := congrArg σ e
      simp only [map_add, map_mul, map_sub, hσ, hp.1, hp.2, hp'.1, hp'.2] at e2
      have hy : y = y' := by
        have : (y - y') * (a - σ a) = 0 := by linear_combination e - e2
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hd)
      subst hy
      simp only [Prod.mk.injEq, and_true]; linear_combination e
    have : F.card ≤ q := by nlinarith
    omega
  have hrange : N < Nat.card D.range := by
    have c := D.ker.card_mul_index
    rw [Subgroup.index_ker, Nat.card_units, hq] at c
    by_contra h; push Not at h
    have k1 : 1 ≤ Nat.card D.ker := Nat.card_pos
    have r1 : 1 ≤ Nat.card D.range := Nat.card_pos
    have hq2 : 1 ≤ q ^ 2 := by nlinarith
    have c' : Nat.card D.ker * Nat.card D.range + 1 = q ^ 2 := by omega
    have hr : Nat.card D.range ≤ q := h.trans hN
    nlinarith
  let P : k[X] := (-X).charpoly
  have hP0 : P ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hPd : P.natDegree = N := by simp [P, Matrix.charpoly_natDegree_eq_dim]
  have hex : ∃ t ∈ D.range, ¬ P.IsRoot (t : k) := by
    by_contra H; push Not at H
    let Z : Finset k := Finset.univ.image (fun t : D.range => ((t : kˣ) : k))
    have hZ : Z.card = Nat.card D.range := by
      rw [Finset.card_image_of_injective _ (fun x y e => Subtype.ext (Units.ext e)), Finset.card_univ,
        Nat.card_eq_fintype_card]
    have := Polynomial.card_le_degree_of_subset_roots (p := P) (Z := Z) (fun z hz => by
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hz
      exact (mem_roots hP0).2 (H t.1 t.2))
    omega
  obtain ⟨_, ⟨ξ, rfl⟩, hr⟩ := hex
  refine ⟨ξ, ξ.ne_zero, fun h0 => hr ?_⟩
  have h1 : (ξ.1 • (1 : Matrix (Fin N) (Fin N) k) + σ ξ.1 • X) = σ ξ.1 • (Matrix.scalar (Fin N) (D ξ : k) - -X) := by
    rw [hD, sub_neg_eq_add, smul_add]
    congr 1
    ext i j
    simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.scalar_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs
    · field_simp [(map_ne_zero σ).2 ξ.ne_zero]
    · simp
  rw [h1, Matrix.det_smul, mul_eq_zero] at h0
  rcases h0 with h0 | h0
  · exact absurd (pow_eq_zero_iff'.1 h0).1 ((map_ne_zero σ).2 ξ.ne_zero)
  · rw [IsRoot, Matrix.eval_charpoly]; exact h0
end ff

section uq
variable {K : Type} [NormedField K]

abbrev NormValuationSubring₂ (K : Type) [NormedField K] [IsUltrametricDist K] : ValuationSubring K := (NormedField.valuation (K := K)).valuationSubring

theorem mem_valuationRing_iff_norm_le_one [IsUltrametricDist K] {x : K} : x ∈ NormValuationSubring₂ K ↔ ‖x‖ ≤ 1 := by
  show NormedField.valuation x ≤ 1 ↔ _
  rw [NormedField.valuation_apply, ← NNReal.coe_le_coe]; simp

theorem res_eq_iff [IsUltrametricDist K] (x y : NormValuationSubring₂ K) :
    IsLocalRing.residue _ x = IsLocalRing.residue _ y ↔ ‖(x : K) - y‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  show NormedField.valuation ((x : K) - y) < 1 ↔ _
  rw [NormedField.valuation_apply, ← NNReal.coe_lt_coe]; simp

variable [StarRing K] {q : ℕ} {ϖ : K}

@[reducible] def valuationRingStarRing [IsUltrametricDist K] (hv : ∀ x : K, ‖star x‖ = ‖x‖) : StarRing (NormValuationSubring₂ K) where
  star x := ⟨star x.1, mem_valuationRing_iff_norm_le_one.2 ((hv _).le.trans (mem_valuationRing_iff_norm_le_one.1 x.2))⟩
  star_involutive x := Subtype.ext (star_star x.1)
  star_mul x y := Subtype.ext (star_mul x.1 y.1)
  star_add x y := Subtype.ext (star_add x.1 y.1)

theorem exists_integral_det_norm_eq_one (h : IsUnramifiedQuadratic₂ K q ϖ) {N : ℕ} (hN : N ≤ q) (X : Matrix (Fin N) (Fin N) K) (hX : ∀ i j, ‖X i j‖ ≤ 1) :
    ∃ ξ : K, ‖ξ‖ ≤ 1 ∧ ‖(ξ • (1 : Matrix (Fin N) (Fin N) K) + star ξ • X).det‖ = 1 := by
  classical
  have := h.ultra
  let V := NormValuationSubring₂ K
  letI : StarRing V := valuationRingStarRing h.iso
  have hst : ∀ x : V, ((star x : V) : K) = star (x : K) := fun x => rfl
  let sV : V →+* V := starRingEnd V
  haveI : IsLocalHom sV := ⟨fun a ha => by
    have := ha.map sV
    rwa [show sV (sV a) = a from star_star a] at this⟩
  let k := IsLocalRing.ResidueField V
  let r : V →+* k := IsLocalRing.residue V
  let σ : k →+* k := IsLocalRing.ResidueField.map sV
  have hσr : ∀ x, σ (r x) = r (sV x) := fun x => rfl
  have rs : Function.Surjective r := IsLocalRing.residue_surjective
  have hσ : ∀ x, σ (σ x) = x := fun x => by
    obtain ⟨y, rfl⟩ := rs x; rw [hσr, hσr]; exact congrArg r (star_star y)
  obtain ⟨ω, hω1, hω2⟩ := h.unr
  let ω0 : V := ⟨ω, mem_valuationRing_iff_norm_le_one.2 hω1⟩
  have ha : σ (r ω0) ≠ r ω0 := by
    rw [hσr, Ne, res_eq_iff]; intro c
    have : ‖star ω - ω‖ = 1 := by rw [← norm_neg, neg_sub]; exact hω2
    have c' : ‖star ω - ω‖ < 1 := c
    rw [this] at c'; exact lt_irrefl 1 c'
  obtain ⟨s, hs, hs1, hs2, hs3⟩ := h.card
  have hk : Nat.card k = q ^ 2 := by
    rw [← hs]
    let f : s → k := fun x => r ⟨x.1, mem_valuationRing_iff_norm_le_one.2 (hs1 x.1 x.2)⟩
    have hf : Function.Bijective f := ⟨fun x y e => Subtype.ext (hs2 _ x.2 _ y.2 ((res_eq_iff _ _).1 e)),
      fun z => by
        obtain ⟨x, rfl⟩ := rs z
        obtain ⟨y, hy, e⟩ := hs3 x.1 (mem_valuationRing_iff_norm_le_one.1 x.2)
        exact ⟨⟨y, hy⟩, ((res_eq_iff _ _).2 (by rw [← norm_neg, neg_sub]; exact e))⟩⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_coe]
  have hq0 : q ≠ 0 := by
    rintro rfl
    obtain ⟨y, hy, -⟩ := hs3 0 (by simp)
    have : s = ∅ := Finset.card_eq_zero.1 (by simpa using hs)
    rw [this] at hy; simp at hy
  have : Finite k := Nat.finite_of_card_ne_zero (by rw [hk]; exact pow_ne_zero _ hq0)
  let X0 : Matrix (Fin N) (Fin N) V := Matrix.of fun i j => ⟨X i j, mem_valuationRing_iff_norm_le_one.2 (hX i j)⟩
  obtain ⟨ξ', -, hξ⟩ := exists_det_smul_one_add_smul_ne_zero σ hσ ha hk hN (r.mapMatrix X0)
  obtain ⟨ξ0, rfl⟩ := rs ξ'
  refine ⟨ξ0, mem_valuationRing_iff_norm_le_one.1 ξ0.2, ?_⟩
  let Y : Matrix (Fin N) (Fin N) V := ξ0 • 1 + sV ξ0 • X0
  have e1 : (V.subtype.mapMatrix Y) = ((ξ0 : K) • (1 : Matrix (Fin N) (Fin N) K) + star (ξ0 : K) • X) := by
    ext i j; simp [Y, X0, Matrix.one_apply]; split_ifs <;> simp [sV] <;> exact Or.inl rfl
  have e2 : r.mapMatrix Y = r ξ0 • 1 + σ (r ξ0) • r.mapMatrix X0 := by
    ext i j; simp [Y, Matrix.one_apply, hσr]; split_ifs <;> simp
  rw [← e1, ← RingHom.map_det]
  have h1 : ‖((Y.det : V) : K)‖ ≤ 1 := mem_valuationRing_iff_norm_le_one.1 Y.det.2
  have h2 : ¬ ‖((Y.det : V) : K) - (0 : V)‖ < 1 := fun c => hξ (by
    rw [← e2, ← RingHom.map_det, show r Y.det = r 0 from (res_eq_iff _ _).2 c, map_zero])
  simp only [ZeroMemClass.coe_zero, sub_zero, not_lt] at h2
  exact le_antisymm h1 h2
end uq
end UnitaryTraceFormula.TwistedOrbitalIntegral
end
end
section
open Polynomial Matrix Topology Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.TwistedOrbitalIntegral
section nrm
variable {K : Type} [NormedField K] [IsUltrametricDist K] {N : ℕ}

theorem ent_mul {A B : Matrix (Fin N) (Fin N) K} {r : ℝ} (hr : 0 ≤ r) (hA : ∀ i j, ‖A i j‖ ≤ r)
    (hB : ∀ i j, ‖B i j‖ ≤ 1) (i j : Fin N) : ‖(A * B) i j‖ ≤ r := by
  rw [Matrix.mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun l _ => by
    rw [norm_mul]; exact (mul_le_mul (hA _ _) (hB _ _) (norm_nonneg _) hr).trans_eq (mul_one r)

theorem ent_mul' {A B : Matrix (Fin N) (Fin N) K} {r : ℝ} (hr : 0 ≤ r) (hA : ∀ i j, ‖A i j‖ ≤ 1)
    (hB : ∀ i j, ‖B i j‖ ≤ r) (i j : Fin N) : ‖(A * B) i j‖ ≤ r := by
  rw [Matrix.mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun l _ => by
    rw [norm_mul]; exact (mul_le_mul (hA _ _) (hB _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul r)

variable (K N) in
def IntegralMatrixSubring₃ : Subring (Matrix (Fin N) (Fin N) K) where
  carrier := {x | ∀ i j, ‖x i j‖ ≤ 1}
  mul_mem' ha hb := ent_mul zero_le_one ha hb
  one_mem' i j := by rw [Matrix.one_apply]; split_ifs <;> simp
  add_mem' ha hb i j := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha i j) (hb i j))
  zero_mem' i j := by simp
  neg_mem' ha i j := by simpa using ha i j

theorem mem_integralMatrices_iff₂ {x : Matrix (Fin N) (Fin N) K} : x ∈ IntegralMatrixSubring₃ K N ↔ ∀ i j, ‖x i j‖ ≤ 1 := Iff.rfl

theorem isClosed_integralMatrices : IsClosed (IntegralMatrixSubring₃ K N : Set (Matrix (Fin N) (Fin N) K)) := by
  have : (IntegralMatrixSubring₃ K N : Set (Matrix (Fin N) (Fin N) K)) = ⋂ i, ⋂ j, (fun x : Matrix (Fin N) (Fin N) K => x i j) ⁻¹' Metric.closedBall 0 1 := by
    ext x; simp [mem_integralMatrices_iff₂]
  rw [this]
  exact isClosed_iInter fun i => isClosed_iInter fun j => Metric.isClosed_closedBall.preimage
    ((continuous_apply j).comp (continuous_apply i))

theorem isCompact_Bs [ProperSpace K] : IsCompact (IntegralMatrixSubring₃ K N : Set (Matrix (Fin N) (Fin N) K)) := by
  have : (IntegralMatrixSubring₃ K N : Set (Matrix (Fin N) (Fin N) K)) = Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0 : K) 1 := by
    ext x
    refine ⟨fun h => Set.mem_pi.2 fun i _ => Set.mem_pi.2 fun j _ => by simpa using h i j, fun h i j => ?_⟩
    simpa using Set.mem_pi.1 (Set.mem_pi.1 h i trivial) j trivial
  rw [this]
  exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _

theorem charpoly_int {x : Matrix (Fin N) (Fin N) K} (hx : x ∈ IntegralMatrixSubring₃ K N) (n : ℕ) : ‖x.charpoly.coeff n‖ ≤ 1 := by
  let V := NormValuationSubring₂ K
  let x0 : Matrix (Fin N) (Fin N) V := Matrix.of fun i j => ⟨x i j, mem_valuationRing_iff_norm_le_one.2 (hx i j)⟩
  have e : x = V.subtype.mapMatrix x0 := by ext i j; rfl
  rw [e, RingHom.mapMatrix_apply, Matrix.charpoly_map, coeff_map]
  exact mem_valuationRing_iff_norm_le_one.1 (x0.charpoly.coeff n).2

theorem inv_mem' (R : Subring (Matrix (Fin N) (Fin N) K)) (hR : R ≤ IntegralMatrixSubring₃ K N)
    (hsc : ∀ c : K, ‖c‖ ≤ 1 → algebraMap K _ c ∈ R) {x : Matrix (Fin N) (Fin N) K} (hx : x ∈ R)
    (hd : ‖x.det‖ = 1) : x⁻¹ ∈ R := by
  have hu : IsUnit x.det := isUnit_iff_ne_zero.2 (fun e => by simp [e] at hd)
  set χ := x.charpoly
  have c0 : χ.coeff 0 = (-1) ^ N * x.det := by
    rw [Matrix.det_eq_sign_charpoly_coeff]; simp [χ, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  have hc0 : ‖χ.coeff 0‖ = 1 := by rw [c0, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hd]
  have e1 : aeval x χ = 0 := Matrix.aeval_self_charpoly x
  have e2 := congrArg (aeval x) (X_mul_divX_add χ)
  rw [e1, map_add, map_mul, aeval_X, aeval_C] at e2
  have hinv : x⁻¹ = -algebraMap K _ (χ.coeff 0)⁻¹ * aeval x χ.divX := by
    refine Matrix.inv_eq_left_inv ?_
    have h0 : χ.coeff 0 ≠ 0 := fun e => by simp [e] at hc0
    have : aeval x χ.divX * x = x * aeval x χ.divX := by
      calc aeval x χ.divX * x = aeval x (χ.divX * X) := by rw [map_mul, aeval_X]
        _ = aeval x (X * χ.divX) := by rw [mul_comm]
        _ = _ := by rw [map_mul, aeval_X]
    calc -algebraMap K _ (χ.coeff 0)⁻¹ * aeval x χ.divX * x
        = -algebraMap K _ (χ.coeff 0)⁻¹ * (x * aeval x χ.divX) := by rw [mul_assoc, this]
      _ = -algebraMap K _ (χ.coeff 0)⁻¹ * (-algebraMap K _ (χ.coeff 0)) := by
          rw [show x * aeval x χ.divX = -algebraMap K _ (χ.coeff 0) from eq_neg_of_add_eq_zero_left e2]
      _ = 1 := by rw [neg_mul_neg, ← map_mul, inv_mul_cancel₀ h0, map_one]
  rw [hinv]
  refine R.mul_mem (R.neg_mem (hsc _ (by rw [norm_inv, hc0, inv_one]))) ?_
  rw [aeval_eq_sum_range]
  refine R.sum_mem fun n _ => ?_
  rw [Algebra.smul_def]
  refine R.mul_mem (hsc _ ?_) (R.pow_mem hx n)
  rw [coeff_divX]; exact charpoly_int (hR hx) _
end nrm
end UnitaryTraceFormula.TwistedOrbitalIntegral
end
end
section
open Polynomial Matrix Topology Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.TwistedOrbitalIntegral
section gen
variable {A : Type} [Ring A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]

theorem isClosed_centralizer_singleton (y : A) : IsClosed (Subring.centralizer {y} : Set A) := by
  have : (Subring.centralizer {y} : Set A) = {x | y * x = x * y} := by
    ext x; simp [Set.mem_centralizer_iff]
  rw [this]; exact isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)

theorem comm_closure {S : Set A} (hS : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a) :
    ∀ x ∈ (Subring.closure S).topologicalClosure, ∀ y ∈ (Subring.closure S).topologicalClosure, x * y = y * x := by
  have h1 : Subring.closure S ≤ Subring.centralizer S :=
    Subring.closure_le.2 fun a ha => Subring.mem_centralizer_iff.2 fun g hg => hS g hg a ha
  have h2 : ∀ y ∈ Subring.closure S, Subring.closure S ≤ Subring.centralizer {y} := fun y hy =>
    Subring.closure_le.2 fun a ha => Subring.mem_centralizer_iff.2 fun g hg => by
      rw [Set.mem_singleton_iff.1 hg]; exact (Subring.mem_centralizer_iff.1 (h1 hy) a ha).symm
  have h3 : ∀ y ∈ Subring.closure S, (Subring.closure S).topologicalClosure ≤ Subring.centralizer {y} := fun y hy =>
    Subring.topologicalClosure_minimal _ (h2 y hy) (isClosed_centralizer_singleton y)
  have h4 : ∀ x ∈ (Subring.closure S).topologicalClosure, (Subring.closure S).topologicalClosure ≤ Subring.centralizer {x} :=
    fun x hx => Subring.topologicalClosure_minimal _ (fun y hy => Subring.mem_centralizer_iff.2 fun g hg => by
      rw [Set.mem_singleton_iff.1 hg]
      exact (Subring.mem_centralizer_iff.1 (h3 y hy hx) y rfl).symm) (isClosed_centralizer_singleton x)
  intro x hx y hy
  exact (Subring.mem_centralizer_iff.1 (h4 x hx hy) x rfl)

theorem commute_of_mem_topologicalClosure_closure {S : Set A} {y : A} (hS : ∀ a ∈ S, y * a = a * y) :
    ∀ x ∈ (Subring.closure S).topologicalClosure, y * x = x * y := fun x hx => by
  have : (Subring.closure S).topologicalClosure ≤ Subring.centralizer {y} :=
    Subring.topologicalClosure_minimal _ (Subring.closure_le.2 fun a ha => Subring.mem_centralizer_iff.2 fun g hg => by
      rw [Set.mem_singleton_iff.1 hg]; exact hS a ha) (isClosed_centralizer_singleton y)
  exact (Subring.mem_centralizer_iff.1 (this hx) y rfl)

variable [StarRing A]
def StarPreimageSubring (R : Subring A) : Subring A where
  carrier := {x | star x ∈ R}
  mul_mem' {a b} ha hb := by
    show star (a * b) ∈ R
    rw [star_mul]; exact R.mul_mem hb ha
  one_mem' := by show star (1 : A) ∈ R; rw [star_one]; exact R.one_mem
  add_mem' {a b} ha hb := by show star (a + b) ∈ R; rw [star_add]; exact R.add_mem ha hb
  zero_mem' := by show star (0 : A) ∈ R; rw [star_zero]; exact R.zero_mem
  neg_mem' {a} ha := by show star (-a) ∈ R; rw [star_neg]; exact R.neg_mem ha

theorem star_closure [ContinuousStar A] {S : Set A} (hS : ∀ a ∈ S, star a ∈ S) :
    ∀ x ∈ (Subring.closure S).topologicalClosure, star x ∈ (Subring.closure S).topologicalClosure := by
  have h1 : Subring.closure S ≤ StarPreimageSubring (Subring.closure S) :=
    Subring.closure_le.2 fun a ha => Subring.subset_closure (hS a ha)
  have h2 : (Subring.closure S).topologicalClosure ≤ StarPreimageSubring (Subring.closure S).topologicalClosure :=
    Subring.topologicalClosure_minimal _ (fun x hx => Subring.le_topologicalClosure _ (h1 hx))
      ((Subring.isClosed_topologicalClosure _).preimage continuous_star)
  exact fun x hx => h2 hx
end gen
end UnitaryTraceFormula.TwistedOrbitalIntegral
end
end
section
open Polynomial Matrix Topology Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.TwistedOrbitalIntegral
section
variable {K : Type} [NormedField K] [StarRing K] {q : ℕ} {ϖ : K} {N : ℕ}

structure IsCompactMatrixOrder (R : Subring (Matrix (Fin N) (Fin N) K)) : Prop where
  comm : ∀ x ∈ R, ∀ y ∈ R, x * y = y * x
  st : ∀ x ∈ R, star x ∈ R
  int : ∀ x ∈ R, ∀ i j, ‖x i j‖ ≤ 1
  sc : ∀ c : K, ‖c‖ ≤ 1 → algebraMap K _ c ∈ R
  cpt : IsCompact (R : Set (Matrix (Fin N) (Fin N) K))

variable {R : Subring (Matrix (Fin N) (Fin N) K)}

@[reducible] def cR (hR : IsCompactMatrixOrder R) : CommRing R := { (inferInstance : Ring R) with mul_comm := fun a b => Subtype.ext (hR.comm _ a.2 _ b.2) }

def sR (hR : IsCompactMatrixOrder R) : letI := cR hR; R →+* R := by
  letI := cR hR
  exact { toFun := fun x => ⟨star x.1, hR.st _ x.2⟩
          map_one' := Subtype.ext (star_one _)
          map_mul' := fun x y => Subtype.ext (by
            show star (x.1 * y.1) = star x.1 * star y.1
            rw [star_mul]; exact hR.comm _ (hR.st _ y.2) _ (hR.st _ x.2))
          map_zero' := Subtype.ext (star_zero _)
          map_add' := fun x y => Subtype.ext (star_add _ _) }

theorem sR_val (hR : IsCompactMatrixOrder R) (x : R) : ((sR hR x : R) : Matrix (Fin N) (Fin N) K) = star x.1 := rfl

def UnitCongruenceSubgroup₂ (hR : IsCompactMatrixOrder R) [IsUltrametricDist K] (ϖ : K) (m : ℕ) : letI := cR hR; Subgroup Rˣ := by
  letI := cR hR
  exact { carrier := {g | ∀ i j, ‖((g : R) : Matrix (Fin N) (Fin N) K) i j - (1 : Matrix (Fin N) (Fin N) K) i j‖ ≤ ‖ϖ‖ ^ m}
          one_mem' := fun i j => by simp
          mul_mem' := fun {a b} ha hb i j => by
            have e : ((a * b : Rˣ) : R).1 - 1 = ((a : R).1 - 1) * (b : R).1 + ((b : R).1 - 1) := by
              simp only [Units.val_mul, Subring.coe_mul]; noncomm_ring
            have h1 := ent_mul (pow_nonneg (norm_nonneg ϖ) m) (A := (a : R).1 - 1) (B := (b : R).1)
              (fun i j => by rw [Matrix.sub_apply]; exact ha i j) (hR.int _ (b : R).2) i j
            rw [← Matrix.sub_apply, e, Matrix.add_apply]
            exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 (by rw [Matrix.sub_apply]; exact hb i j))
          inv_mem' := fun {a} ha i j => by
            have e : ((a⁻¹ : Rˣ) : R).1 - 1 = -(((a⁻¹ : Rˣ) : R).1 * ((a : R).1 - 1)) := by
              rw [mul_sub, ← Subring.coe_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Subring.coe_one, mul_one, neg_sub]
            rw [← Matrix.sub_apply, e, Matrix.neg_apply, norm_neg]
            exact ent_mul' (pow_nonneg (norm_nonneg ϖ) m) (hR.int _ (a⁻¹ : Rˣ).1.2)
              (fun i j => by rw [Matrix.sub_apply]; exact ha i j) i j }

theorem mem_orderCongruenceSubgroup (hR : IsCompactMatrixOrder R) [IsUltrametricDist K] (ϖ : K) (m : ℕ) (g) : letI := cR hR; g ∈ UnitCongruenceSubgroup₂ hR ϖ m ↔
    ∀ i j, ‖(((g : R) : Matrix (Fin N) (Fin N) K) - 1) i j‖ ≤ ‖ϖ‖ ^ m := by
  letI := cR hR; exact forall_congr' fun i => forall_congr' fun j => by rw [Matrix.sub_apply]

theorem finite_orderCongruenceSubgroup (hR : IsCompactMatrixOrder R) [IsUltrametricDist K] {ϖ : K} (h0 : ϖ ≠ 0) (m : ℕ) :
    letI := cR hR; Finite (Rˣ ⧸ UnitCongruenceSubgroup₂ hR ϖ m) := by
  letI := cR hR
  have hr : ‖ϖ‖ ^ m ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 h0)
  let I : AddSubgroup R :=
    { carrier := {x | ∀ i j, ‖x.1 i j‖ ≤ ‖ϖ‖ ^ m}
      zero_mem' := fun i j => by simp
      add_mem' := fun {a b} ha hb i j => by
        show ‖(a.1 + b.1) i j‖ ≤ _
        rw [Matrix.add_apply]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha i j) (hb i j))
      neg_mem' := fun {a} ha i j => by show ‖(-a.1) i j‖ ≤ _; rw [Matrix.neg_apply, norm_neg]; exact ha i j }
  have hIo : IsOpen (I : Set R) := by
    have : (I : Set R) = ⋂ i, ⋂ j, (fun x : R => x.1 i j) ⁻¹' Metric.closedBall 0 (‖ϖ‖ ^ m) := by
      ext x; simp [I]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      (IsUltrametricDist.isOpen_closedBall (0 : K) hr).preimage
        (show Continuous fun x : R => x.1 i j from continuous_subtype_val.matrix_elem i j)
  have : CompactSpace R := isCompact_iff_compactSpace.1 hR.cpt
  have hf : Finite (R ⧸ I) := AddSubgroup.quotient_finite_of_isOpen I hIo
  let f : Rˣ ⧸ UnitCongruenceSubgroup₂ hR ϖ m → R ⧸ I := Quotient.lift (fun g : Rˣ => ((g : R) : R ⧸ I)) (fun a b hab => by
    have hab' : a⁻¹ * b ∈ UnitCongruenceSubgroup₂ hR ϖ m := QuotientGroup.leftRel_apply.1 hab
    refine (QuotientAddGroup.eq.2 ?_)
    intro i j
    have e : (-(a : R) + (b : R)).1 = (a : R).1 * (((a⁻¹ * b : Rˣ) : R).1 - 1) := by
      simp only [Units.val_mul, Subring.coe_mul, Subring.coe_add, Subring.coe_neg, mul_sub, ← mul_assoc,
        ← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Subring.coe_one, one_mul, mul_one]
      abel
    show ‖(-(a : R) + (b : R)).1 i j‖ ≤ _
    rw [e]
    exact ent_mul' (pow_nonneg (norm_nonneg _) m) (hR.int _ (a : R).2) ((mem_orderCongruenceSubgroup hR ϖ m _).1 hab') i j)
  refine Finite.of_injective f fun x y e => ?_
  induction x using QuotientGroup.induction_on with | H a =>
  induction y using QuotientGroup.induction_on with | H b =>
  have e' : -(a : R) + (b : R) ∈ I := QuotientAddGroup.eq.1 e
  refine QuotientGroup.eq.2 ((mem_orderCongruenceSubgroup hR ϖ m _).2 fun i j => ?_)
  have e2 : (((a⁻¹ * b : Rˣ) : R).1 - 1) = ((a⁻¹ : Rˣ) : R).1 * (-(a : R) + (b : R)).1 := by
    simp only [Units.val_mul, Subring.coe_mul, Subring.coe_add, Subring.coe_neg, mul_add, mul_neg,
      ← Subring.coe_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Subring.coe_one]
    abel
  rw [e2]
  exact ent_mul' (pow_nonneg (norm_nonneg _) m) (hR.int _ (a⁻¹ : Rˣ).1.2) e' i j
end
end UnitaryTraceFormula.TwistedOrbitalIntegral
end
end
section
open Polynomial Matrix Topology Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.TwistedOrbitalIntegral
section
variable {K : Type} [NormedField K] [StarRing K] {q : ℕ} {ϖ : K} {N : ℕ} {R : Subring (Matrix (Fin N) (Fin N) K)}

def mkU [IsUltrametricDist K] (hR : IsCompactMatrixOrder R) (x : Matrix (Fin N) (Fin N) K) (hx : x ∈ R) (hd : ‖x.det‖ = 1) :
    letI := cR hR; Rˣ :=
  have hu : IsUnit x.det := isUnit_iff_ne_zero.2 (fun e => by simp [e] at hd)
  ⟨⟨x, hx⟩, ⟨x⁻¹, inv_mem' R (fun y hy => hR.int y hy) hR.sc hx hd⟩, Subtype.ext (Matrix.mul_nonsing_inv x hu),
    Subtype.ext (Matrix.nonsing_inv_mul x hu)⟩

theorem exists_star_mul_self_eq_of_isCompactMatrixOrder (h : IsUnramifiedQuadratic₂ K q ϖ) (hN : N ≤ q) (hR : IsCompactMatrixOrder R) (z : Matrix (Fin N) (Fin N) K) (hz : z ∈ R)
    (hd : ‖z.det‖ = 1) (hh : star z = z) : ∃ u ∈ R, star u * u = z := by
  haveI := h.ultra
  haveI := h.proper
  letI := cR hR
  let σ : Rˣ →* Rˣ := Units.map (sR hR).toMonoidHom
  have hσv : ∀ x : Rˣ, ((σ x : R) : Matrix (Fin N) (Fin N) K) = star ((x : R) : Matrix (Fin N) (Fin N) K) := fun x => rfl
  have hσ : ∀ x, σ (σ x) = x := fun x => Units.ext (Subtype.ext (by rw [hσv, hσv, star_star]))
  have key : ∀ m : ℕ, ∃ u ∈ R, ∀ i j, ‖(z - star u * u) i j‖ ≤ ‖ϖ‖ ^ m := fun m => by
    have hσV : ∀ x ∈ UnitCongruenceSubgroup₂ hR ϖ m, σ x ∈ UnitCongruenceSubgroup₂ hR ϖ m := fun x hx => (mem_orderCongruenceSubgroup hR ϖ m _).2 fun i j => by
      rw [hσv, ← star_one, ← star_sub, Matrix.star_apply, h.iso]; exact (mem_orderCongruenceSubgroup hR ϖ m _).1 hx j i
    have h90 : ∀ x, σ x * x ∈ UnitCongruenceSubgroup₂ hR ϖ m → ∃ y, ((σ y)⁻¹ * y)⁻¹ * x ∈ UnitCongruenceSubgroup₂ hR ϖ m := fun x hx => by
      set X := ((x : R) : Matrix (Fin N) (Fin N) K)
      obtain ⟨ξ, hξ1, hξ⟩ := exists_integral_det_norm_eq_one h hN X (hR.int _ (x : R).2)
      have hy : ξ • (1 : Matrix (Fin N) (Fin N) K) + star ξ • X ∈ R :=
        R.add_mem (by rw [Algebra.smul_def, mul_one]; exact hR.sc ξ hξ1)
          (by rw [Algebra.smul_def]; exact R.mul_mem (hR.sc _ (by rwa [h.iso])) (x : R).2)
      let y := mkU hR _ hy hξ
      refine ⟨y, (mem_orderCongruenceSubgroup hR ϖ m _).2 fun i j => ?_⟩
      set Y := ξ • (1 : Matrix (Fin N) (Fin N) K) + star ξ • X
      have hYv : ((y : R) : Matrix (Fin N) (Fin N) K) = Y := rfl
      have hYi : ((y⁻¹ : Rˣ) : R).1 * Y = 1 := by
        rw [← hYv, ← Subring.coe_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Subring.coe_one]
      have e1 : ((((σ y)⁻¹ * y)⁻¹ * x : Rˣ) : R).1 = ((y⁻¹ : Rˣ) : R).1 * star Y * X := by
        rw [_root_.mul_inv_rev, inv_inv]
        simp only [Units.val_mul, Subring.coe_mul, hσv, hYv]
        rfl
      have e2 : ((y⁻¹ : Rˣ) : R).1 * star Y * X - 1 = ((y⁻¹ : Rˣ) : R).1 * (ξ • (star X * X - 1)) := by
        have : star Y * X - Y = ξ • (star X * X - 1) := by
          simp only [Y, star_add, star_smul, star_star, star_one, add_mul, smul_mul_assoc, one_mul, smul_sub]
          abel
        rw [← this, mul_sub, ← mul_assoc, hYi]
      rw [e1, e2]
      refine ent_mul' (pow_nonneg (norm_nonneg _) m) (hR.int _ (y⁻¹ : Rˣ).1.2) (fun a b => ?_) i j
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) hξ1).trans ?_
      have := (mem_orderCongruenceSubgroup hR ϖ m _).1 hx a b
      simpa [hσv] using this
    let zU := mkU hR z hz hd
    obtain ⟨u, hu⟩ := herbrand_mod_finite_index (UnitCongruenceSubgroup₂ hR ϖ m) (finite_orderCongruenceSubgroup hR h.ne m) σ hσ hσV h90 zU (Units.ext (Subtype.ext (by
      rw [hσv]; exact hh)))
    refine ⟨(u : R).1, (u : R).2, fun i j => ?_⟩
    set W := ((σ u * u : Rˣ) : R).1
    have eW : W = star (u : R).1 * (u : R).1 := by simp only [W, Units.val_mul, Subring.coe_mul, hσv]
    have e : z - star (u : R).1 * (u : R).1 = W * (((((σ u * u)⁻¹ * zU : Rˣ) : R).1) - 1) := by
      rw [mul_sub, Units.val_mul, Subring.coe_mul, ← mul_assoc, ← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, Subring.coe_one, one_mul, mul_one, eW]
      rfl
    rw [e]
    exact ent_mul' (pow_nonneg (norm_nonneg _) m) (hR.int _ ((σ u * u : Rˣ) : R).2) ((mem_orderCongruenceSubgroup hR ϖ m _).1 hu) i j
  choose U hU hUz using key
  haveI : ContinuousStar K := ⟨(Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← star_sub, h.iso]).continuous⟩
  let f : Matrix (Fin N) (Fin N) K → Matrix (Fin N) (Fin N) K := fun u => uᴴ * u
  have hf : Continuous f := (continuous_id.matrix_conjTranspose).mul continuous_id
  have hC : IsClosed (f '' R) := (hR.cpt.image hf).isClosed
  have ht : Tendsto (fun m => f (U m)) atTop (𝓝 z) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg ϖ) h.lt)
    rw [← norm_neg, neg_sub]
    have := hUz m i j
    rwa [Matrix.sub_apply] at this
  obtain ⟨u, hu, e⟩ := hC.mem_of_tendsto ht (Eventually.of_forall fun m => ⟨U m, hU m, rfl⟩)
  exact ⟨u, hu, e⟩
end
end UnitaryTraceFormula.TwistedOrbitalIntegral
end
end
section
open Polynomial Matrix Topology Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.TwistedOrbitalIntegral
section
variable {K : Type} [NormedField K] [IsUltrametricDist K] {N : ℕ}

variable (K) in
def IntegralPolynomialSubring : Subring K[X] where
  carrier := {p | ∀ n, ‖p.coeff n‖ ≤ 1}
  mul_mem' {a b} ha hb n := by
    rw [coeff_mul]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => by
      rw [norm_mul]; exact mul_le_one₀ (ha _) (norm_nonneg _) (hb _)
  one_mem' n := by rw [coeff_one]; split_ifs <;> simp
  add_mem' ha hb n := by rw [coeff_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha n) (hb n))
  zero_mem' n := by simp
  neg_mem' ha n := by rw [coeff_neg, norm_neg]; exact ha n

def Og (γ : Matrix (Fin N) (Fin N) K) : Subring (Matrix (Fin N) (Fin N) K) := (IntegralPolynomialSubring K).map (aeval γ).toRingHom

theorem mem_polynomialOrder_iff {γ x : Matrix (Fin N) (Fin N) K} : x ∈ Og γ ↔ ∃ r : K[X], (∀ n, ‖r.coeff n‖ ≤ 1) ∧ aeval γ r = x := by
  simp [Og, IntegralPolynomialSubring, Subring.mem_map]

theorem algebraMap_mem_Og_of_norm_le_one (γ : Matrix (Fin N) (Fin N) K) (c : K) (hc : ‖c‖ ≤ 1) : algebraMap K _ c ∈ Og γ :=
  mem_polynomialOrder_iff.2 ⟨C c, fun n => by rw [coeff_C]; split_ifs <;> simp [hc], by simp⟩

theorem Og_le_Bs {γ : Matrix (Fin N) (Fin N) K} (hγ : ∀ i j, ‖γ i j‖ ≤ 1) : Og γ ≤ IntegralMatrixSubring₃ K N := fun x hx => by
  obtain ⟨r, hr, rfl⟩ := mem_polynomialOrder_iff.1 hx
  rw [aeval_eq_sum_range]
  refine (IntegralMatrixSubring₃ K N).sum_mem fun n _ => ?_
  rw [Algebra.smul_def]
  refine (IntegralMatrixSubring₃ K N).mul_mem (fun i j => ?_) ((IntegralMatrixSubring₃ K N).pow_mem hγ n)
  rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp [hr n]

theorem isClosed_Og [ProperSpace K] {γ : Matrix (Fin N) (Fin N) K} (hγ : ∀ i j, ‖γ i j‖ ≤ 1) :
    IsClosed (Og γ : Set (Matrix (Fin N) (Fin N) K)) := by
  let F : (Fin N → K) → Matrix (Fin N) (Fin N) K := fun c => ∑ i : Fin N, c i • γ ^ (i : ℕ)
  have hF : Continuous F := continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const
  have hB : IsCompact (Set.univ.pi fun _ : Fin N => Metric.closedBall (0 : K) 1) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  suffices e : (Og γ : Set (Matrix (Fin N) (Fin N) K)) = F '' Set.univ.pi fun _ => Metric.closedBall (0 : K) 1 by
    rw [e]; exact (hB.image hF).isClosed
  let V := NormValuationSubring₂ K
  let γ0 : Matrix (Fin N) (Fin N) V := Matrix.of fun i j => ⟨γ i j, mem_valuationRing_iff_norm_le_one.2 (hγ i j)⟩
  have eγ : γ = V.subtype.mapMatrix γ0 := by ext i j; rfl
  have hχ : γ.charpoly = γ0.charpoly.map V.subtype := by rw [eγ, RingHom.mapMatrix_apply, Matrix.charpoly_map]
  ext x
  constructor
  · intro hx
    obtain ⟨r, hr, rfl⟩ := mem_polynomialOrder_iff.1 hx
    let r0 : V[X] := ∑ n ∈ r.support, C ⟨r.coeff n, mem_valuationRing_iff_norm_le_one.2 (hr n)⟩ * X ^ n
    have er : r = r0.map V.subtype := by
      ext n; simp only [r0, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, finset_sum_coeff,
        coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single n (fun b _ hb => if_neg (Ne.symm hb)) (fun h => by simp [notMem_support_iff.1 h])]
      simp
    have hm : (r %ₘ γ.charpoly) = (r0 %ₘ γ0.charpoly).map V.subtype := by
      rw [er, hχ, map_modByMonic _ (Matrix.charpoly_monic _)]
    rcases Nat.eq_zero_or_pos N with h0 | hNp
    · subst h0
      exact ⟨fun _ => 0, fun i => i.elim0, Subsingleton.elim _ _⟩
    have hdeg : (r %ₘ γ.charpoly).natDegree < N := by
      have := natDegree_modByMonic_lt r (Matrix.charpoly_monic γ) (by
        intro e; have := congrArg natDegree e
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, natDegree_one] at this; omega)
      rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
    refine ⟨fun i => (r %ₘ γ.charpoly).coeff i, fun i _ => ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, hm]; dsimp only; rw [coeff_map]; exact mem_valuationRing_iff_norm_le_one.1 (Subtype.prop _)
    · rw [Matrix.aeval_eq_aeval_mod_charpoly, aeval_eq_sum_range' hdeg, Finset.sum_range]
  · rintro ⟨c, hc, rfl⟩
    refine (Og γ).sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact (Og γ).mul_mem (algebraMap_mem_Og_of_norm_le_one γ _ (by simpa using Set.mem_pi.1 hc i trivial))
      ((Og γ).pow_mem (mem_polynomialOrder_iff.2 ⟨X, fun n => by rw [coeff_X]; split_ifs <;> simp, aeval_X γ⟩) _)

theorem mul_comm_of_mem_Og {γ x y : Matrix (Fin N) (Fin N) K} (hx : x ∈ Og γ) (hy : y ∈ Og γ) : x * y = y * x := by
  obtain ⟨r, -, rfl⟩ := mem_polynomialOrder_iff.1 hx
  obtain ⟨s, -, rfl⟩ := mem_polynomialOrder_iff.1 hy
  rw [← map_mul, mul_comm, map_mul]

theorem commute_of_mem_Og {γ x y : Matrix (Fin N) (Fin N) K} (hx : x ∈ Og γ) (hy : Commute y γ) : Commute y x := by
  obtain ⟨r, -, rfl⟩ := mem_polynomialOrder_iff.1 hx
  rw [aeval_eq_sum_range]
  refine Commute.sum_right _ _ _ fun n _ => ?_
  rw [Algebra.smul_def]
  exact (Algebra.commute_algebraMap_right _ _).mul_right (hy.pow_right n)

theorem inv_mem_Og_of_norm_det_eq_one {γ x : Matrix (Fin N) (Fin N) K} (hγ : ∀ i j, ‖γ i j‖ ≤ 1) (hx : x ∈ Og γ) (hd : ‖x.det‖ = 1) :
    x⁻¹ ∈ Og γ := inv_mem' (Og γ) (Og_le_Bs hγ) (algebraMap_mem_Og_of_norm_le_one γ) hx hd

theorem X_mem (γ : Matrix (Fin N) (Fin N) K) : γ ∈ Og γ :=
  mem_polynomialOrder_iff.2 ⟨X, fun n => by rw [coeff_X]; split_ifs <;> simp, aeval_X γ⟩

variable [StarRing K]

theorem det_unitary {γ : Matrix (Fin N) (Fin N) K} (hiso : ∀ x : K, ‖star x‖ = ‖x‖) (hu : γᴴ * γ = 1) : ‖γ.det‖ = 1 := by
  have := congrArg (fun m => ‖Matrix.det m‖) hu
  simp only [det_mul, det_conjTranspose, norm_mul, hiso, det_one, norm_one] at this
  nlinarith [norm_nonneg γ.det]

theorem RD_Og_of_unitary [ProperSpace K] {γ : Matrix (Fin N) (Fin N) K} (hiso : ∀ x : K, ‖star x‖ = ‖x‖) (hu : γᴴ * γ = 1)
    (hγ : ∀ i j, ‖γ i j‖ ≤ 1) : IsCompactMatrixOrder (Og γ) := by
  have hs : γᴴ ∈ Og γ := by
    have : γᴴ = γ⁻¹ := (Matrix.inv_eq_left_inv hu).symm
    rw [this]; exact inv_mem_Og_of_norm_det_eq_one hγ (X_mem γ) (det_unitary hiso hu)
  refine ⟨fun x hx y hy => mul_comm_of_mem_Og hx hy, fun x hx => ?_, fun x hx => Og_le_Bs hγ hx, algebraMap_mem_Og_of_norm_le_one γ,
    isCompact_Bs.of_isClosed_subset (isClosed_Og hγ) (Og_le_Bs hγ)⟩
  obtain ⟨r, hr, rfl⟩ := mem_polynomialOrder_iff.1 hx
  rw [aeval_eq_sum_range, star_sum]
  refine (Og γ).sum_mem fun n _ => ?_
  rw [star_smul, star_pow, Algebra.smul_def]
  exact (Og γ).mul_mem (algebraMap_mem_Og_of_norm_le_one γ _ (by rw [hiso]; exact hr n)) ((Og γ).pow_mem hs n)

theorem nrm {q : ℕ} {ϖ : K} (h : IsUnramifiedQuadratic₂ K q ϖ) (hN : N ≤ q) {γ : Matrix (Fin N) (Fin N) K} (hu : γᴴ * γ = 1)
    (hγ : ∀ i j, ‖γ i j‖ ≤ 1) {z : Matrix (Fin N) (Fin N) K} (hz : z ∈ Og γ) (hd : ‖z.det‖ = 1) (hh : zᴴ = z) :
    ∃ u ∈ Og γ, ‖u.det‖ = 1 ∧ uᴴ * u = z ∧ u * uᴴ = z := by
  haveI := h.proper
  have hR := RD_Og_of_unitary h.iso hu hγ
  obtain ⟨u, hu', e⟩ := exists_star_mul_self_eq_of_isCompactMatrixOrder h hN hR z hz hd hh
  have hdu : ‖u.det‖ = 1 := by
    have := congrArg (fun m => ‖Matrix.det m‖) e
    simp only [det_mul, star_eq_conjTranspose, det_conjTranspose, norm_mul, h.iso, hd] at this
    nlinarith [norm_nonneg u.det]
  exact ⟨u, hu', hdu, e, by rw [← e]; exact (hR.comm _ hu' _ (hR.st _ hu'))⟩
end
end UnitaryTraceFormula.TwistedOrbitalIntegral
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace UnitaryTraceFormula.CayleyTransform
variable {K : Type} [NormedField K] [IsUltrametricDist K]
def oK (K : Type) [NormedField K] [IsUltrametricDist K] : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := by simp
lemma mem_integerRing_iff_norm_le_one₃ {x : K} : x ∈ oK K ↔ ‖x‖ ≤ 1 := Iff.rfl
def IsIntegralPolynomial (P : K[X]) : Prop := ∀ n, ‖P.coeff n‖ ≤ 1
def IsIntegralMatrix₁₁ {m n : Type} (M : Matrix m n K) : Prop := ∀ i j, ‖M i j‖ ≤ 1
variable {m n l : Type} [Fintype m] [Fintype n] [Fintype l] [DecidableEq n]
def lift {m n : Type} {M : Matrix m n K} (h : IsIntegralMatrix₁₁ M) : Matrix m n (oK K) := fun i j => ⟨M i j, h i j⟩
lemma lift_map {m n : Type} {M : Matrix m n K} (h : IsIntegralMatrix₁₁ M) : (lift h).map (oK K).subtype = M := by
  ext i j; rfl
lemma IM_of_map {m n : Type} (M : Matrix m n (oK K)) : IsIntegralMatrix₁₁ (M.map (oK K).subtype) := fun i j => (M i j).2
lemma IsIntegralMatrix₁₁.mul {A : Matrix m n K} {B : Matrix n l K} (ha : IsIntegralMatrix₁₁ A) (hb : IsIntegralMatrix₁₁ B) : IsIntegralMatrix₁₁ (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact (oK K).sum_mem fun k _ => (oK K).mul_mem (ha i k) (hb k j)
lemma IsIntegralMatrix₁₁.add {A B : Matrix m l K} (ha : IsIntegralMatrix₁₁ A) (hb : IsIntegralMatrix₁₁ B) : IsIntegralMatrix₁₁ (A + B) := fun i j =>
  (oK K).add_mem (ha i j) (hb i j)
lemma IsIntegralMatrix₁₁.sub {A B : Matrix m l K} (ha : IsIntegralMatrix₁₁ A) (hb : IsIntegralMatrix₁₁ B) : IsIntegralMatrix₁₁ (A - B) := fun i j =>
  (oK K).sub_mem (ha i j) (hb i j)
lemma IsIntegralMatrix₁₁.smul {A : Matrix m l K} {c : K} (hc : ‖c‖ ≤ 1) (ha : IsIntegralMatrix₁₁ A) : IsIntegralMatrix₁₁ (c • A) := fun i j =>
  (oK K).mul_mem hc (ha i j)
lemma IsIntegralMatrix₁₁.one : IsIntegralMatrix₁₁ (1 : Matrix n n K) := by
  intro i j
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h]
lemma IsIntegralMatrix₁₁.pow {A : Matrix n n K} (ha : IsIntegralMatrix₁₁ A) (k : ℕ) : IsIntegralMatrix₁₁ (A ^ k) := by
  induction k with
  | zero => simpa using IsIntegralMatrix₁₁.one
  | succ k ih => rw [pow_succ]; exact ih.mul ha
lemma IsIntegralMatrix₁₁.det {A : Matrix n n K} (ha : IsIntegralMatrix₁₁ A) : ‖A.det‖ ≤ 1 := by
  have : A.det = (oK K).subtype (lift ha).det := by
    rw [RingHom.map_det]; congr 1
  rw [this]; exact ((lift ha).det).2
lemma IsIntegralMatrix₁₁.adj {A : Matrix n n K} (ha : IsIntegralMatrix₁₁ A) : IsIntegralMatrix₁₁ A.adjugate := by
  have : A.adjugate = (lift ha).adjugate.map (oK K).subtype := by
    have := RingHom.map_adjugate (oK K).subtype (lift ha)
    rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at this
    rw [this]; congr 1
  rw [this]; exact IM_of_map _
lemma IsIntegralMatrix₁₁.inv {A : Matrix n n K} (ha : IsIntegralMatrix₁₁ A) (hd : ‖A.det‖ = 1) : IsIntegralMatrix₁₁ A⁻¹ := by
  rw [Matrix.inv_def]
  refine IsIntegralMatrix₁₁.smul ?_ ha.adj
  have : A.det ≠ 0 := by intro h; simp [h] at hd
  simp [Ring.inverse_eq_inv', hd]
lemma IsIntegralMatrix₁₁.charpoly {A : Matrix n n K} (ha : IsIntegralMatrix₁₁ A) : IsIntegralPolynomial A.charpoly := by
  intro k
  have : A.charpoly = (lift ha).charpoly.map (oK K).subtype := by
    rw [← Matrix.charpoly_map]; congr 1
  rw [this, coeff_map]; exact ((lift ha).charpoly.coeff k).2
lemma IsIntegralMatrix₁₁.trace {A : Matrix n n K} (ha : IsIntegralMatrix₁₁ A) : ‖A.trace‖ ≤ 1 := by
  rw [Matrix.trace]
  exact (oK K).sum_mem fun i _ => ha i i
lemma IsIntegralPolynomial.eval {P : K[X]} (h : IsIntegralPolynomial P) {x : K} (hx : ‖x‖ ≤ 1) : ‖P.eval x‖ ≤ 1 := by
  rw [Polynomial.eval_eq_sum_range]
  exact (oK K).sum_mem fun i _ => (oK K).mul_mem (h i) ((oK K).pow_mem hx i)
lemma IsIntegralPolynomial.aeval {P : K[X]} (h : IsIntegralPolynomial P) {A : Matrix n n K} (ha : IsIntegralMatrix₁₁ A) : IsIntegralMatrix₁₁ (aeval A P) := by
  rw [Polynomial.aeval_eq_sum_range]
  intro i j
  rw [Matrix.sum_apply]
  exact (oK K).sum_mem fun k _ => (IsIntegralMatrix₁₁.smul (h k) (ha.pow k)) i j
lemma IsIntegralPolynomial.of_mul {A B : K[X]} (ha : A.Monic) (hb : B.Monic) (h : IsIntegralPolynomial (A * B)) : IsIntegralPolynomial A ∧ IsIntegralPolynomial B := by
  have hna : IsNonarchimedean (NormedField.toAbsoluteValue K) := IsUltrametricDist.isNonarchimedean_norm
  have key := Polynomial.gaussNorm_mul hna (c := 1) one_pos A B
  have le : ∀ P : K[X], P.Monic → 1 ≤ P.gaussNorm (NormedField.toAbsoluteValue K) 1 := by
    intro P hP
    have := P.le_gaussNorm (NormedField.toAbsoluteValue K) (c := 1) zero_le_one P.natDegree
    simpa [hP.coeff_natDegree] using this
  have up : (A * B).gaussNorm (NormedField.toAbsoluteValue K) 1 ≤ 1 := by
    obtain ⟨i, hi⟩ := (A * B).exists_eq_gaussNorm (NormedField.toAbsoluteValue K) 1
    rw [hi]; simpa using (show (NormedField.toAbsoluteValue K) ((A * B).coeff i) ≤ 1 from h i)
  have hA := le A ha
  have hB := le B hb
  have a1 : A.gaussNorm (NormedField.toAbsoluteValue K) 1 ≤ 1 := by nlinarith
  have b1 : B.gaussNorm (NormedField.toAbsoluteValue K) 1 ≤ 1 := by nlinarith
  constructor
  · intro n
    have := A.le_gaussNorm (NormedField.toAbsoluteValue K) (c := 1) zero_le_one n
    simp at this; exact (show ‖A.coeff n‖ ≤ _ from this).trans a1
  · intro n
    have := B.le_gaussNorm (NormedField.toAbsoluteValue K) (c := 1) zero_le_one n
    simp at this; exact (show ‖B.coeff n‖ ≤ _ from this).trans b1
lemma IsIntegralPolynomial.mul {A B : K[X]} (ha : IsIntegralPolynomial A) (hb : IsIntegralPolynomial B) : IsIntegralPolynomial (A * B) := by
  intro n
  rw [Polynomial.coeff_mul]
  exact (oK K).sum_mem fun k _ => (oK K).mul_mem (ha _) (hb _)
end UnitaryTraceFormula.CayleyTransform
end
end
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace UnitaryTraceFormula.CayleyTransform
variable {L : Type} [Field L] (ξ ω ω' : L)
def MoebiusHomogenisation (d : ℕ) (A : L[X]) : L[X] :=
  ∑ i ∈ Finset.range (d + 1), C (A.coeff i * ξ ^ i) * ((X - C ω) ^ i * (X - C ω') ^ (d - i))
lemma eval_Hd_of_ne {d : ℕ} {A : L[X]} (hA : A.natDegree ≤ d) {t : L} (ht : t ≠ ω') :
    (MoebiusHomogenisation ξ ω ω' d A).eval t = (t - ω') ^ d * A.eval (ξ * (t - ω) / (t - ω')) := by
  have h0 : t - ω' ≠ 0 := sub_ne_zero.2 ht
  rw [MoebiusHomogenisation, eval_finset_sum, eval_eq_sum_range' (Nat.lt_succ_of_le hA), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hi'
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, Nat.add_sub_cancel_left]
  rw [div_pow, mul_pow, pow_add]
  field_simp
lemma natDegree_Hd_le (d : ℕ) (A : L[X]) : (MoebiusHomogenisation ξ ω ω' d A).natDegree ≤ d := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hm : ((X - C ω) ^ i * (X - C ω') ^ (d - i) : L[X]).Monic :=
    ((monic_X_sub_C _).pow _).mul ((monic_X_sub_C _).pow _)
  have hn : ((X - C ω) ^ i * (X - C ω') ^ (d - i) : L[X]).natDegree = d := by
    rw [((monic_X_sub_C _).pow _).natDegree_mul ((monic_X_sub_C _).pow _)]
    simp; omega
  exact (natDegree_C_mul_le _ _).trans hn.le
lemma coeff_Hd_eq_eval {d : ℕ} {A : L[X]} (hA : A.natDegree ≤ d) : (MoebiusHomogenisation ξ ω ω' d A).coeff d = A.eval ξ := by
  rw [MoebiusHomogenisation, finset_sum_coeff, eval_eq_sum_range' (Nat.lt_succ_of_le hA)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hm : ((X - C ω) ^ i * (X - C ω') ^ (d - i) : L[X]).Monic :=
    ((monic_X_sub_C _).pow _).mul ((monic_X_sub_C _).pow _)
  have hn : ((X - C ω) ^ i * (X - C ω') ^ (d - i) : L[X]).natDegree = d := by
    rw [((monic_X_sub_C _).pow _).natDegree_mul ((monic_X_sub_C _).pow _)]
    simp; omega
  have h1 := hm.coeff_natDegree
  rw [hn] at h1
  rw [coeff_C_mul, h1, mul_one]
def monicMoebiusTransform (A : L[X]) : L[X] := C (A.eval ξ)⁻¹ * MoebiusHomogenisation ξ ω ω' A.natDegree A
lemma monic_mobius {A : L[X]} (h : A.eval ξ ≠ 0) : (monicMoebiusTransform ξ ω ω' A).Monic := by
  have hd := natDegree_Hd_le ξ ω ω' A.natDegree A
  have hc := coeff_Hd_eq_eval ξ ω ω' (le_refl A.natDegree)
  have hn : (MoebiusHomogenisation ξ ω ω' A.natDegree A).natDegree = A.natDegree := by
    refine le_antisymm hd (le_natDegree_of_ne_zero ?_)
    rw [hc]; exact h
  rw [Monic, leadingCoeff, monicMoebiusTransform, natDegree_C_mul (inv_ne_zero h), hn, coeff_C_mul, hc, inv_mul_cancel₀ h]
lemma natDegree_mobius {A : L[X]} (h : A.eval ξ ≠ 0) : (monicMoebiusTransform ξ ω ω' A).natDegree = A.natDegree := by
  have hd := natDegree_Hd_le ξ ω ω' A.natDegree A
  have hc := coeff_Hd_eq_eval ξ ω ω' (le_refl A.natDegree)
  have hn : (MoebiusHomogenisation ξ ω ω' A.natDegree A).natDegree = A.natDegree := by
    refine le_antisymm hd (le_natDegree_of_ne_zero ?_)
    rw [hc]; exact h
  rw [monicMoebiusTransform, natDegree_C_mul (inv_ne_zero h), hn]
lemma eval_mobius_of_ne {A : L[X]} {t : L} (ht : t ≠ ω') :
    (monicMoebiusTransform ξ ω ω' A).eval t = (A.eval ξ)⁻¹ * ((t - ω') ^ A.natDegree * A.eval (ξ * (t - ω) / (t - ω'))) := by
  rw [monicMoebiusTransform, eval_mul, eval_C, eval_Hd_of_ne ξ ω ω' le_rfl ht]
lemma eq_of_eval_ne [Infinite L] {P Q : L[X]} (a : L) (h : ∀ t, t ≠ a → P.eval t = Q.eval t) : P = Q := by
  refine Polynomial.eq_of_infinite_eval_eq P Q ?_
  refine Set.Infinite.mono (s := {a}ᶜ) (fun t ht => h t ht) ?_
  exact (Set.finite_singleton a).infinite_compl
lemma moebius_mul₄ [Infinite L] {A B : L[X]} (ha : A.eval ξ ≠ 0) (hb : B.eval ξ ≠ 0) :
    monicMoebiusTransform ξ ω ω' (A * B) = monicMoebiusTransform ξ ω ω' A * monicMoebiusTransform ξ ω ω' B := by
  have hA : A ≠ 0 := by rintro rfl; simp at ha
  have hB : B ≠ 0 := by rintro rfl; simp at hb
  refine eq_of_eval_ne ω' fun t ht => ?_
  rw [eval_mul, eval_mobius_of_ne _ _ _ ht, eval_mobius_of_ne _ _ _ ht, eval_mobius_of_ne _ _ _ ht, natDegree_mul hA hB, eval_mul, eval_mul,
    pow_add, mul_inv]
  ring
lemma moebius_one₃ : monicMoebiusTransform ξ ω ω' (1 : L[X]) = 1 := by
  simp [monicMoebiusTransform, MoebiusHomogenisation]
def mu (z : L) : L := ω' + ξ * (ω' - ω) / (z - ξ)
lemma mobius_X_sub_C {z : L} (hz : z ≠ ξ) : monicMoebiusTransform ξ ω ω' (X - C z) = X - C (mu ξ ω ω' z) := by
  have h0 : ξ - z ≠ 0 := sub_ne_zero.2 hz.symm
  have h1 : z - ξ ≠ 0 := sub_ne_zero.2 hz
  have e : (ξ - z) * mu ξ ω ω' z = ξ * ω - z * ω' := by
    rw [mu, show ξ - z = -(z - ξ) by ring]; field_simp; ring
  have : MoebiusHomogenisation ξ ω ω' 1 (X - C z) = C (ξ - z) * (X - C (mu ξ ω ω' z)) := by
    rw [mul_sub, ← C_mul, e]
    simp [MoebiusHomogenisation, Finset.sum_range_succ, coeff_X, coeff_C]
    ring
  rw [monicMoebiusTransform, natDegree_X_sub_C, this, ← mul_assoc, ← C_mul]
  simp [h0]
lemma mobius_prod_X_sub_C [Infinite L] (s : Multiset L) (hs : ξ ∉ s) :
    monicMoebiusTransform ξ ω ω' (s.map (fun z => X - C z)).prod = ((s.map (mu ξ ω ω')).map (fun z => X - C z)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [moebius_one₃]
  | cons z s ih =>
    have hz : z ≠ ξ := fun h => hs (by simp [h])
    have hs' : ξ ∉ s := fun h => hs (by simp [h])
    have he : ((s.map (fun z => X - C z)).prod).eval ξ ≠ 0 := by
      rw [eval_multiset_prod]
      intro h0
      rw [Multiset.prod_eq_zero_iff] at h0
      simp only [Multiset.mem_map] at h0
      obtain ⟨p, ⟨w, hw, rfl⟩, h⟩ := h0
      have : ξ - w ≠ 0 := sub_ne_zero.2 fun e => hs' (e ▸ hw)
      simp at h
      exact this h
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [moebius_mul₄ _ _ _ (by simp [sub_ne_zero.2 hz.symm]) he, ih hs', mobius_X_sub_C _ _ _ hz]
lemma mu_sub {z w : L} (hz : z ≠ ξ) (hw : w ≠ ξ) :
    (mu ξ ω ω' z - mu ξ ω ω' w) * ((ξ - z) * (ξ - w)) = -(ξ * (ω' - ω)) * (z - w) := by
  have h1 : z - ξ ≠ 0 := sub_ne_zero.2 hz
  have h2 : w - ξ ≠ 0 := sub_ne_zero.2 hw
  rw [mu, mu, show ξ - z = -(z - ξ) by ring, show ξ - w = -(w - ξ) by ring]
  field_simp; ring
lemma res_one (z : L) (hz : z ≠ ξ) (t : Multiset L) (ht : ξ ∉ t) :
    (t.map (fun w => mu ξ ω ω' z - mu ξ ω ω' w)).prod * ((ξ - z) ^ (Multiset.card t) * (t.map (fun w => ξ - w)).prod) =
      (-(ξ * (ω' - ω))) ^ (Multiset.card t) * (t.map (fun w => z - w)).prod := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons w t ih =>
    have hw : w ≠ ξ := fun h => ht (by simp [h])
    have ht' : ξ ∉ t := fun h => ht (by simp [h])
    have := ih ht'
    have e := mu_sub ξ ω ω' hz hw
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
    calc _ = ((mu ξ ω ω' z - mu ξ ω ω' w) * ((ξ - z) * (ξ - w))) * ((t.map (fun w => mu ξ ω ω' z - mu ξ ω ω' w)).prod * ((ξ - z) ^ (Multiset.card t) * (t.map (fun w => ξ - w)).prod)) := by ring
      _ = _ := by rw [e, this]; ring
lemma res_prod (s t : Multiset L) (hs : ξ ∉ s) (ht : ξ ∉ t) :
    (((s.map (mu ξ ω ω')) ×ˢ (t.map (mu ξ ω ω'))).map (fun ij => ij.1 - ij.2)).prod *
      ((s.map (fun z => ξ - z)).prod ^ (Multiset.card t) * (t.map (fun w => ξ - w)).prod ^ (Multiset.card s)) =
      (-(ξ * (ω' - ω))) ^ (Multiset.card s * Multiset.card t) * ((s ×ˢ t).map (fun ij => ij.1 - ij.2)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hz : z ≠ ξ := fun h => hs (by simp [h])
    have hs' : ξ ∉ s := fun h => hs (by simp [h])
    have h1 := ih hs'
    have h2 := res_one ξ ω ω' z hz t ht
    simp only [Multiset.map_cons, Multiset.cons_product, Multiset.map_add, Multiset.prod_add, Multiset.prod_cons,
      Multiset.card_cons, Multiset.map_map, Function.comp_def, mul_pow, Nat.add_mul, one_mul, pow_add, pow_succ] at *
    calc _ = ((t.map (fun w => mu ξ ω ω' z - mu ξ ω ω' w)).prod * ((ξ - z) ^ (Multiset.card t) * (t.map (fun w => ξ - w)).prod)) *
          ((((s.map (mu ξ ω ω')) ×ˢ (t.map (mu ξ ω ω'))).map (fun ij => ij.1 - ij.2)).prod *
      ((s.map (fun z => ξ - z)).prod ^ (Multiset.card t) * (t.map (fun w => ξ - w)).prod ^ (Multiset.card s))) := by
          ring
      _ = _ := by rw [h1, h2]; ring
end UnitaryTraceFormula.CayleyTransform
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace UnitaryTraceFormula.CayleyTransform
section poly
variable {K : Type} [Field K] (ξ ω ω' : K)
lemma map_moebius {L : Type} [Field L] (φ : K →+* L) (A : K[X]) :
    (monicMoebiusTransform ξ ω ω' A).map φ = monicMoebiusTransform (φ ξ) (φ ω) (φ ω') (A.map φ) := by
  simp only [monicMoebiusTransform, MoebiusHomogenisation, Polynomial.map_mul, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, natDegree_map, coeff_map, map_mul, map_pow, map_inv₀, eval_map_apply]
lemma eval_mobius_prod_of_monic (A : K[X]) (hA : A.Monic) (hξ : A.eval ξ ≠ 0) :
    let L := AlgebraicClosure K
    let φ := algebraMap K L
    let s := (A.map φ).roots
    A.map φ = (s.map (fun z => X - C z)).prod ∧ φ ξ ∉ s ∧
      (monicMoebiusTransform ξ ω ω' A).map φ = ((s.map (mu (φ ξ) (φ ω) (φ ω'))).map (fun z => X - C z)).prod ∧
      (s.map (fun z => φ ξ - z)).prod = φ (A.eval ξ) := by
  intro L φ s
  have h1 : A.map φ = (s.map (fun z => X - C z)).prod :=
    (IsAlgClosed.splits _).eq_prod_roots_of_monic (hA.map φ)
  have h2 : φ ξ ∉ s := by
    intro h
    have := (mem_roots'.1 h).2
    rw [IsRoot, eval_map_apply] at this
    exact hξ (by simpa using this)
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [map_moebius, h1, mobius_prod_X_sub_C _ _ _ _ h2]
  · rw [← eval_map_apply, h1, eval_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun z _ => ?_
    simp
lemma resultant_mobius {A B : K[X]} (hA : A.Monic) (hB : B.Monic) (ha : A.eval ξ ≠ 0) (hb : B.eval ξ ≠ 0) :
    (monicMoebiusTransform ξ ω ω' A).resultant (monicMoebiusTransform ξ ω ω' B) A.natDegree B.natDegree * (A.eval ξ ^ B.natDegree * B.eval ξ ^ A.natDegree) =
      (-(ξ * (ω' - ω))) ^ (A.natDegree * B.natDegree) * A.resultant B A.natDegree B.natDegree := by
  obtain ⟨a1, a2, a3, a4⟩ := eval_mobius_prod_of_monic ξ ω ω' A hA ha
  obtain ⟨b1, b2, b3, b4⟩ := eval_mobius_prod_of_monic ξ ω ω' B hB hb
  set φ := algebraMap K (AlgebraicClosure K) with hφ
  set s := (A.map φ).roots with hs
  set t := (B.map φ).roots with ht
  have cs : Multiset.card s = A.natDegree := by
    rw [hs, ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map]
  have ct : Multiset.card t = B.natDegree := by
    rw [ht, ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map]
  have hinj : Function.Injective φ := φ.injective
  have ma := monic_mobius ξ ω ω' ha
  have mb := monic_mobius ξ ω ω' hb
  apply hinj
  have e1 : φ ((monicMoebiusTransform ξ ω ω' A).resultant (monicMoebiusTransform ξ ω ω' B) A.natDegree B.natDegree) =
      (((s.map (mu (φ ξ) (φ ω) (φ ω'))) ×ˢ (t.map (mu (φ ξ) (φ ω) (φ ω')))).map (fun ij => ij.1 - ij.2)).prod := by
    rw [← resultant_map_map, ← natDegree_mobius ξ ω ω' ha, ← natDegree_mobius ξ ω ω' hb,
      ← natDegree_map (p := monicMoebiusTransform ξ ω ω' A) φ, ← natDegree_map (p := monicMoebiusTransform ξ ω ω' B) φ]
    rw [resultant_eq_prod_roots_sub _ _ (ma.map φ) (mb.map φ) (IsAlgClosed.splits _) (IsAlgClosed.splits _), a3, b3,
      roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C]
  have e2 : φ (A.resultant B A.natDegree B.natDegree) = ((s ×ˢ t).map (fun ij => ij.1 - ij.2)).prod := by
    rw [← resultant_map_map, ← natDegree_map (p := A) φ, ← natDegree_map (p := B) φ]
    rw [resultant_eq_prod_roots_sub _ _ (hA.map φ) (hB.map φ) (IsAlgClosed.splits _) (IsAlgClosed.splits _)]
  have := res_prod (φ ξ) (φ ω) (φ ω') s t a2 b2
  rw [a4, b4, cs, ct] at this
  simp only [map_mul, map_pow, map_neg, map_sub, e1, e2]
  exact this
lemma separable_mobius {P : K[X]} (hP : P.Monic) (hs : P.Separable) (hξ : P.eval ξ ≠ 0) (h0 : ξ ≠ 0) (h1 : ω ≠ ω') :
    (monicMoebiusTransform ξ ω ω' P).Separable := by
  obtain ⟨a1, a2, a3, a4⟩ := eval_mobius_prod_of_monic ξ ω ω' P hP hξ
  set φ := algebraMap K (AlgebraicClosure K) with hφ
  set s := (P.map φ).roots with hss
  have hnd : s.Nodup := nodup_roots (hs.map)
  have hinj : Function.Injective φ := φ.injective
  rw [← separable_map φ, a3]
  have hnd' : (s.map (mu (φ ξ) (φ ω) (φ ω'))).Nodup := by
    refine hnd.map_on fun z hz w hw e => ?_
    have hz' : z ≠ φ ξ := fun h => a2 (h ▸ hz)
    have hw' : w ≠ φ ξ := fun h => a2 (h ▸ hw)
    have := mu_sub (φ ξ) (φ ω) (φ ω') hz' hw'
    rw [e, sub_self, zero_mul] at this
    have hc : φ ξ * (φ ω' - φ ω) ≠ 0 :=
      mul_ne_zero (by simpa using h0) (sub_ne_zero.2 fun h => h1 (hinj h).symm)
    have := this.symm
    rw [mul_eq_zero] at this
    rcases this with h | h
    · exact absurd (neg_eq_zero.1 h) hc
    · exact sub_eq_zero.1 h
  have := (nodup_roots_iff_of_splits (f := ((s.map (mu (φ ξ) (φ ω) (φ ω'))).map (fun z => X - C z)).prod) ?_ ?_).1 ?_
  · exact this
  · exact (monic_multiset_prod_of_monic _ _ fun z _ => monic_X_sub_C z).ne_zero
  · exact IsAlgClosed.splits _
  · rw [roots_multiset_prod_X_sub_C]; exact hnd'
end poly
section mat
variable {K : Type} [Field K] {n : Type} [Fintype n] [DecidableEq n]
lemma eval_charpoly_eq_det_smul_one_sub (M : Matrix n n K) (t : K) : M.charpoly.eval t = (t • (1 : Matrix n n K) - M).det := by
  rw [Matrix.eval_charpoly, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
lemma eval_cp' (M : Matrix n n K) (t : K) :
    M.charpoly.eval t = (-1) ^ Fintype.card n * (M - t • (1 : Matrix n n K)).det := by
  rw [eval_charpoly_eq_det_smul_one_sub, ← neg_sub, Matrix.det_neg]
lemma eval_charpoly_mobius_image (M : Matrix n n K) (α β c u : K) (hu : u ≠ β) (hD : (M - α • (1 : Matrix n n K)).det ≠ 0) :
    (β • (1 : Matrix n n K) + c • (M - α • (1 : Matrix n n K))⁻¹).charpoly.eval u * M.charpoly.eval α =
      (u - β) ^ Fintype.card n * M.charpoly.eval (α + c / (u - β)) := by
  set D := M - α • (1 : Matrix n n K) with hDd
  have h0 : u - β ≠ 0 := sub_ne_zero.2 hu
  have hDi : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hD)
  have hdi : D.det * D⁻¹.det = 1 := by rw [← Matrix.det_mul, hDi, Matrix.det_one]
  have key : u • (1 : Matrix n n K) - (β • (1 : Matrix n n K) + c • D⁻¹) =
      ((u - β) • (M - (α + c / (u - β)) • (1 : Matrix n n K))) * D⁻¹ := by
    have e : M - (α + c / (u - β)) • (1 : Matrix n n K) = D - (c / (u - β)) • 1 := by
      rw [hDd, add_smul]; abel
    rw [e, Matrix.smul_mul, Matrix.sub_mul, hDi, Matrix.smul_mul, Matrix.one_mul, smul_sub, smul_smul,
      mul_div_cancel₀ _ h0, sub_smul]
    abel
  rw [eval_charpoly_eq_det_smul_one_sub, key, Matrix.det_mul, Matrix.det_smul, eval_cp' M α, eval_cp' M (α + c / (u - β)), ← hDd]
  calc _ = (u - β) ^ Fintype.card n * ((-1) ^ Fintype.card n * (M - (α + c / (u - β)) • (1 : Matrix n n K)).det) * (D.det * D⁻¹.det) := by ring
    _ = _ := by rw [hdi, mul_one]
end mat
end UnitaryTraceFormula.CayleyTransform
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace UnitaryTraceFormula.CayleyTransform
variable {K : Type} [Field K] {n : Type} [Fintype n] [DecidableEq n] (ξ ω ω' : K)
def Rel (g Y : Matrix n n K) : Prop := (Y - ω' • (1 : Matrix n n K)) * (g - ξ • (1 : Matrix n n K)) = (ξ * (ω' - ω)) • (1 : Matrix n n K)
variable {ξ ω ω'} {g Y g' Y' : Matrix n n K}
lemma Rel.units (h : Rel ξ ω ω' g Y) (hc : ξ * (ω' - ω) ≠ 0) :
    (Y - ω' • (1 : Matrix n n K)).det ≠ 0 ∧ (g - ξ • (1 : Matrix n n K)).det ≠ 0 := by
  have e := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at e
  have : (ξ * (ω' - ω)) ^ Fintype.card n ≠ 0 := pow_ne_zero _ hc
  rw [← e] at this
  exact ⟨left_ne_zero_of_mul this, right_ne_zero_of_mul this⟩
lemma Rel.symm' (h : Rel ξ ω ω' g Y) (hc : ξ * (ω' - ω) ≠ 0) :
    (g - ξ • (1 : Matrix n n K)) * (Y - ω' • (1 : Matrix n n K)) = (ξ * (ω' - ω)) • (1 : Matrix n n K) := by
  have h1 : (Y - ω' • (1 : Matrix n n K)) * ((ξ * (ω' - ω))⁻¹ • (g - ξ • (1 : Matrix n n K))) = (1 : Matrix n n K) := by
    rw [Matrix.mul_smul, h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have h2 := mul_eq_one_comm.1 h1
  rw [Matrix.smul_mul] at h2
  calc _ = (ξ * (ω' - ω)) • ((ξ * (ω' - ω))⁻¹ • ((g - ξ • (1 : Matrix n n K)) * (Y - ω' • (1 : Matrix n n K)))) := by
        rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
    _ = _ := by rw [h2]
lemma Rel.comm (h : Rel ξ ω ω' g Y) (hc : ξ * (ω' - ω) ≠ 0) : Commute (Y - ω' • (1 : Matrix n n K)) g := by
  have e1 : (Y - ω' • (1 : Matrix n n K)) * g = (ξ * (ω' - ω)) • (1 : Matrix n n K) + ξ • (Y - ω' • (1 : Matrix n n K)) := by
    rw [← h, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]; abel
  have e2 : g * (Y - ω' • (1 : Matrix n n K)) = (ξ * (ω' - ω)) • (1 : Matrix n n K) + ξ • (Y - ω' • (1 : Matrix n n K)) := by
    rw [← h.symm' hc, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]; abel
  exact e1.trans e2.symm
lemma Rel.sub_smul_one_mul_eq (h : Rel ξ ω ω' g Y) : (Y - ω' • (1 : Matrix n n K)) * g = ξ • (Y - ω • (1 : Matrix n n K)) := by
  have e1 : (Y - ω' • (1 : Matrix n n K)) * g = (ξ * (ω' - ω)) • (1 : Matrix n n K) + ξ • (Y - ω' • (1 : Matrix n n K)) := by
    rw [← h, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]; abel
  rw [e1, smul_sub, smul_sub, mul_sub, sub_smul, smul_smul, smul_smul]; abel
lemma Rel.X_eq (h : Rel ξ ω ω' g Y) (hc : ξ * (ω' - ω) ≠ 0) :
    Y = ω' • (1 : Matrix n n K) + (ξ * (ω' - ω)) • (g - ξ • (1 : Matrix n n K))⁻¹ := by
  have hd := (h.units hc).2
  have : Y - ω' • (1 : Matrix n n K) = (ξ * (ω' - ω)) • (g - ξ • (1 : Matrix n n K))⁻¹ := by
    rw [← Matrix.one_mul (g - ξ • (1 : Matrix n n K))⁻¹, ← Matrix.smul_mul, ← h, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd), Matrix.mul_one]
  rw [← this]; abel
lemma Rel.g_eq (h : Rel ξ ω ω' g Y) (hc : ξ * (ω' - ω) ≠ 0) :
    g = ξ • (1 : Matrix n n K) + (ξ * (ω' - ω)) • (Y - ω' • (1 : Matrix n n K))⁻¹ := by
  have hd := (h.units hc).1
  have : g - ξ • (1 : Matrix n n K) = (ξ * (ω' - ω)) • (Y - ω' • (1 : Matrix n n K))⁻¹ := by
    rw [← Matrix.one_mul (Y - ω' • (1 : Matrix n n K))⁻¹, ← Matrix.smul_mul, ← h.symm' hc, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd), Matrix.mul_one]
  rw [← this]; abel
lemma rel_of_g (hc : ξ * (ω' - ω) ≠ 0) (hd : (g - ξ • (1 : Matrix n n K)).det ≠ 0) :
    Rel ξ ω ω' g (ω' • (1 : Matrix n n K) + (ξ * (ω' - ω)) • (g - ξ • (1 : Matrix n n K))⁻¹) := by
  rw [Rel, add_sub_cancel_left, Matrix.smul_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hd)]
lemma rel_of_X (hc : ξ * (ω' - ω) ≠ 0) (hd : (Y - ω' • (1 : Matrix n n K)).det ≠ 0) :
    Rel ξ ω ω' (ξ • (1 : Matrix n n K) + (ξ * (ω' - ω)) • (Y - ω' • (1 : Matrix n n K))⁻¹) Y := by
  rw [Rel, add_sub_cancel_left, Matrix.mul_smul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd)]
lemma Rel.aeval_moebiusHomogenisation (h : Rel ξ ω ω' g Y) (hc : ξ * (ω' - ω) ≠ 0) {d : ℕ} {A : K[X]} (hA : A.natDegree ≤ d) :
    aeval Y (MoebiusHomogenisation ξ ω ω' d A) = (Y - ω' • (1 : Matrix n n K)) ^ d * aeval g A := by
  have hcm := h.comm hc
  rw [MoebiusHomogenisation, map_sum, aeval_eq_sum_range' (Nat.lt_succ_of_le hA), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hi'
  have hX : aeval Y (Polynomial.X - C ω : K[X]) = Y - ω • (1 : Matrix n n K) := by
    simp [Algebra.algebraMap_eq_smul_one]
  have hX' : aeval Y (Polynomial.X - C ω' : K[X]) = Y - ω' • (1 : Matrix n n K) := by
    simp [Algebra.algebraMap_eq_smul_one]
  have hC : aeval Y (C (A.coeff i * ξ ^ i)) = (A.coeff i * ξ ^ i) • (1 : Matrix n n K) := by
    rw [aeval_C, Algebra.algebraMap_eq_smul_one]
  have e1 : ξ ^ i • (Y - ω • (1 : Matrix n n K)) ^ i = (Y - ω' • (1 : Matrix n n K)) ^ i * g ^ i := by
    rw [← hcm.mul_pow, h.sub_smul_one_mul_eq, _root_.smul_pow]
  have e2 : Commute (g ^ i) ((Y - ω' • (1 : Matrix n n K)) ^ e) := (hcm.symm.pow_pow i e)
  rw [map_mul (aeval Y), hC, map_mul (aeval Y), map_pow, map_pow, hX, hX', Nat.add_sub_cancel_left, Matrix.smul_mul, Matrix.one_mul,
    ← smul_smul, ← Matrix.smul_mul, e1, pow_add, Matrix.mul_smul, Matrix.mul_assoc, e2.eq, Matrix.mul_assoc]
lemma eval_Hd_at_pole (A : K[X]) (d : ℕ) : (MoebiusHomogenisation ξ ω ω' d A).eval ω' = A.coeff d * ξ ^ d * (ω' - ω) ^ d := by
  rw [MoebiusHomogenisation, eval_finset_sum, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp
  · intro i hi
    have : d - i ≠ 0 := by have := Finset.mem_range.1 hi; omega
    simp [this]
lemma Rel.cp (h : Rel ξ ω ω' g Y) (hc : ξ * (ω' - ω) ≠ 0) [Infinite K] {P : K[X]} (hn : P.natDegree = Fintype.card n)
    (hg : g.charpoly = P) : Y.charpoly = monicMoebiusTransform ξ ω ω' P := by
  have hd := (h.units hc).2
  have hξ : P.eval ξ ≠ 0 := by
    rw [← hg, eval_cp']; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hd
  have h0 : ξ ≠ 0 := left_ne_zero_of_mul hc
  refine eq_of_eval_ne ω' fun u hu => ?_
  have h1 : u - ω' ≠ 0 := sub_ne_zero.2 hu
  have := eval_charpoly_mobius_image g ξ ω' (ξ * (ω' - ω)) u hu hd
  rw [← h.X_eq hc, hg] at this
  have e : ξ + ξ * (ω' - ω) / (u - ω') = ξ * (u - ω) / (u - ω') := by field_simp; ring
  rw [eval_mobius_of_ne _ _ _ hu, hn, ← e, ← this]
  field_simp
lemma Rel.cp' (h : Rel ξ ω ω' g Y) (hc : ξ * (ω' - ω) ≠ 0) [Infinite K] {P : K[X]} (hP : P.Monic)
    (hn : P.natDegree = Fintype.card n) (hξ : P.eval ξ ≠ 0) (hY : Y.charpoly = monicMoebiusTransform ξ ω ω' P) : g.charpoly = P := by
  have hd := (h.units hc).1
  have h0 : ξ ≠ 0 := left_ne_zero_of_mul hc
  have h1 : ω' - ω ≠ 0 := right_ne_zero_of_mul hc
  refine eq_of_eval_ne ξ fun v hv => ?_
  have hv' : v - ξ ≠ 0 := sub_ne_zero.2 hv
  have := eval_charpoly_mobius_image Y ω' ξ (ξ * (ω' - ω)) v hv hd
  rw [← h.g_eq hc, hY] at this
  have hat : (monicMoebiusTransform ξ ω ω' P).eval ω' = (P.eval ξ)⁻¹ * (ξ * (ω' - ω)) ^ Fintype.card n := by
    rw [monicMoebiusTransform, eval_mul, eval_C, eval_Hd_at_pole, ← hn, hP.coeff_natDegree, one_mul, mul_pow]
  have hu : ω' + ξ * (ω' - ω) / (v - ξ) ≠ ω' := by
    intro e
    have : ξ * (ω' - ω) / (v - ξ) = 0 := by simpa using e
    exact div_ne_zero hc hv' this
  have e2 : ξ * (ω' + ξ * (ω' - ω) / (v - ξ) - ω) / (ω' + ξ * (ω' - ω) / (v - ξ) - ω') = v := by
    have : ω' + ξ * (ω' - ω) / (v - ξ) - ω' = ξ * (ω' - ω) / (v - ξ) := by ring
    rw [this]; field_simp; ring
  rw [eval_mobius_of_ne _ _ _ hu, e2, hat, hn, add_sub_cancel_left, div_pow] at this
  have hp : (ξ * (ω' - ω)) ^ Fintype.card n ≠ 0 := pow_ne_zero _ hc
  have hv2 : (v - ξ) ^ Fintype.card n ≠ 0 := pow_ne_zero _ hv'
  field_simp at this
  exact this
end UnitaryTraceFormula.CayleyTransform
end
end
section
open Polynomial Matrix Topology Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.TwistedOrbitalIntegral
section
variable {K : Type} [NormedField K] [StarRing K] {q : ℕ} {ϖ : K} {N : ℕ}

theorem q_pos (h : IsUnramifiedQuadratic₂ K q ϖ) : 1 ≤ q := by
  obtain ⟨s, hs, -, -, hs3⟩ := h.card
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · obtain ⟨y, hy, -⟩ := hs3 0 (by simp)
    have : s = ∅ := Finset.card_eq_zero.1 (by simpa using hs)
    rw [this] at hy; simp at hy
  · exact hq

theorem exists_star_mul_self_eq_of_norm_eq_one (h : IsUnramifiedQuadratic₂ K q ϖ) (u : K) (hs : star u = u) (hu : ‖u‖ = 1) : ∃ t : K, ‖t‖ = 1 ∧ star t * t = u := by
  haveI := h.ultra
  have hz : algebraMap K (Matrix (Fin 1) (Fin 1) K) u ∈ Og (1 : Matrix (Fin 1) (Fin 1) K) := algebraMap_mem_Og_of_norm_le_one _ _ hu.le
  obtain ⟨v, hv, hdv, e, -⟩ := nrm h (q_pos h) (γ := (1 : Matrix (Fin 1) (Fin 1) K)) (by simp) (fun i j => by
      rw [Matrix.one_apply]; split_ifs <;> simp) hz (by simp [Matrix.algebraMap_eq_diagonal, hu])
    (by ext i j; simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal, hs, Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j])
  refine ⟨v 0 0, by simpa [Matrix.det_unique] using hdv, ?_⟩
  have := congrArg (fun m => m 0 0) e
  simpa [Matrix.mul_apply, Matrix.algebraMap_eq_diagonal] using this

theorem herm (h : IsUnramifiedQuadratic₂ K q ϖ) (H : Matrix (Fin N) (Fin N) K) (hH : ∀ i j, ‖H i j‖ ≤ 1) (hd : ‖H.det‖ = 1)
    (hh : Hᴴ = H) : ∃ k : Matrix (Fin N) (Fin N) K, (∀ i j, ‖k i j‖ ≤ 1) ∧ ‖k.det‖ = 1 ∧ kᴴ * k = H := by
  haveI := h.ultra
  let v : Valuation K NNReal := NormedField.valuation
  have hvn : ∀ x : K, v x ≤ 1 ↔ ‖x‖ ≤ 1 := fun x => by
    show NormedField.valuation x ≤ 1 ↔ _
    rw [NormedField.valuation_apply, ← NNReal.coe_le_coe]; simp
  have hv1 : ∀ x : K, v x = 1 ↔ ‖x‖ = 1 := fun x => by
    show NormedField.valuation x = 1 ↔ _
    rw [NormedField.valuation_apply, ← NNReal.coe_inj]; simp
  have hv : ∀ x, v (star x) = v x := fun x => by
    show NormedField.valuation _ = NormedField.valuation _
    rw [NormedField.valuation_apply, NormedField.valuation_apply]; exact Subtype.ext (h.iso x)
  obtain ⟨ω, hω1, hω2⟩ := h.unr
  have hd0 : ω - star ω ≠ 0 := fun e => by simp [e] at hω2
  let β : K := ω / (ω - star ω)
  have hβ : β + star β = 1 := by
    simp only [β, star_div₀, star_sub, star_star]
    rw [show star ω - ω = -(ω - star ω) by ring, div_neg, ← sub_eq_add_neg, ← sub_div, div_self hd0]
  have hβ' : v β ≤ 1 := (hvn β).2 (by rw [norm_div, hω2, div_one]; exact hω1)
  have hN' : ∀ u, star u = u → v u = 1 → ∃ t, star t * t = u := fun u hs hu => by
    obtain ⟨t, -, ht⟩ := exists_star_mul_self_eq_of_norm_eq_one h u hs ((hv1 u).1 hu); exact ⟨t, ht⟩
  have hinv : H⁻¹ ∈ IntegralMatrixSubring₃ K N := inv_mem' (IntegralMatrixSubring₃ K N) le_rfl (fun c hc i j => by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp [hc]) hH hd
  have hu : IsUnit H.det := isUnit_iff_ne_zero.2 (fun e => by simp [e] at hd)
  obtain ⟨y, hy1, hy2, hy⟩ := DefiniteUnitaryGroup.herm_int hv hβ hβ' hN' hh (fun i j => (hvn _).2 (hH i j))
    (fun i j => (hvn _).2 (hinv i j)) (Matrix.mul_nonsing_inv H hu)
  refine ⟨(y⁻¹).1, fun i j => (hvn _).1 (hy2 i j), ?_, ?_⟩
  · have h1 : ∀ i j, ‖y.1 i j‖ ≤ 1 := fun i j => (hvn _).1 (hy1 i j)
    have h2 : ∀ i j, ‖(y⁻¹).1 i j‖ ≤ 1 := fun i j => (hvn _).1 (hy2 i j)
    have e : ‖y.1.det‖ * ‖(y⁻¹).1.det‖ = 1 := by
      rw [← norm_mul, ← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one, norm_one]
    have b1 : ‖y.1.det‖ ≤ 1 := by
      have := charpoly_int (K := K) (x := y.1) h1 0
      rw [Matrix.det_eq_sign_charpoly_coeff, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]; exact this
    have b2 : ‖(y⁻¹).1.det‖ ≤ 1 := by
      have := charpoly_int (K := K) (x := (y⁻¹).1) h2 0
      rw [Matrix.det_eq_sign_charpoly_coeff, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]; exact this
    nlinarith [norm_nonneg y.1.det, norm_nonneg (y⁻¹).1.det]
  · have e1 : (y⁻¹).1ᴴ * y.1ᴴ = 1 := by rw [← conjTranspose_mul, Units.mul_inv, conjTranspose_one]
    calc (y⁻¹).1ᴴ * (y⁻¹).1 = (y⁻¹).1ᴴ * (y.1ᴴ * H * y.1) * (y⁻¹).1 := by rw [hy, mul_one]
      _ = ((y⁻¹).1ᴴ * y.1ᴴ) * H * (y.1 * (y⁻¹).1) := by simp only [mul_assoc]
      _ = H := by rw [e1, Units.mul_inv, one_mul, mul_one]
end
end UnitaryTraceFormula.TwistedOrbitalIntegral
end
end
