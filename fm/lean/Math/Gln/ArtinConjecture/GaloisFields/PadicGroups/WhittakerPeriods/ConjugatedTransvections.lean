import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerPeriods.FunctionalExistence
import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.WhittakerFunctional
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WhittakerFunctionalSupport
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5_e1b ArtinGaloisProofs.WhittakerFunctionalLevelSubgroup

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem exists_whittakerFunctional_with_support (L : Lam x n) (hn : 1 ≤ n) (σ : LocalCorrespondence.Irr x n) (T : σ.V →ₗ[ℂ] (x.G n → L.V))
    (hmem : ∀ b, T b ∈ cIndSet L) (hT : ∀ g b y, T (σ.π g b) y = T b (y * g))
    (ψ : AddChar x.K Circle) (t : x.G n) (P : Module.Dual ℂ L.V)
    (hP : ∀ u : UnitriangularSubgroup₄ x n, u ∈ U0 t → ∀ v, P (L.ρ (cj t u) v) = psH ψ u * P v) :
    ∃ Λ : σ.V →ₗ[ℂ] ℂ, IsWhittakerFunctional ψ σ Λ ∧
      (∀ b, (∀ y, T b y ≠ 0 → ∃ k ∈ CenterMulIntegralPoints x n, y = k * t⁻¹) → Λ b = P (T b t⁻¹)) ∧
      ∀ b, Λ b ≠ 0 → ∃ u : x.G n, IsUpperUnitriangularLocal u ∧ T b (t⁻¹ * u) ≠ 0 := by
  let φ : σ.V → UnitriangularSubgroup₄ x n → ℂ := fun b u => psH ψ u * P (T b (t⁻¹ * (u⁻¹ : UnitriangularSubgroup₄ x n).1))
  have hinv : ∀ (b : σ.V) (u w : UnitriangularSubgroup₄ x n), w ∈ U0 t → φ b (u * w) = φ b u := by
    intro b u w hw
    have hwi : w⁻¹ ∈ U0 t := inv_mem hw
    have e1 : t⁻¹ * ((u * w)⁻¹ : UnitriangularSubgroup₄ x n).1 = cj t w⁻¹ * (t⁻¹ * (u⁻¹ : UnitriangularSubgroup₄ x n).1) := by
      rw [unipotentConj_apply, _root_.mul_inv_rev, Subgroup.coe_mul]; group
    simp only [φ]
    rw [e1, (hmem b).1 _ (mem_centreCompact_of_mem_integralGL hwi), hP _ hwi, map_mul, ← mul_assoc, mul_assoc (psH ψ u) (psH ψ w), ← map_mul (psH ψ) w,
      mul_inv_cancel, map_one, mul_one]
  let Φ : σ.V → (UnitriangularSubgroup₄ x n ⧸ U0 t) → ℂ := fun b => Quotient.lift (φ b) (fun u w huw => by
    have hm : u⁻¹ * w ∈ U0 t := QuotientGroup.leftRel_apply.1 huw
    calc φ b u = φ b (u * (u⁻¹ * w)) := (hinv b u _ hm).symm
      _ = φ b w := by rw [mul_inv_cancel_left])
  have hmk : ∀ b u, Φ b (QuotientGroup.mk u) = φ b u := fun b u => rfl
  have key : ∀ (u w : UnitriangularSubgroup₄ x n) (k k' c : x.G n), k ∈ CenterMulIntegralPoints x n → k' ∈ CenterMulIntegralPoints x n →
      t⁻¹ * (u⁻¹ : UnitriangularSubgroup₄ x n).1 = k * c → t⁻¹ * (w⁻¹ : UnitriangularSubgroup₄ x n).1 = k' * c → u⁻¹ * w ∈ U0 t := by
    intro u w k k' c hk hk' hu hw
    have e1 : cj t (u⁻¹ * w) = k * k'⁻¹ := by
      rw [unipotentConj_apply, Subgroup.coe_mul]
      calc t⁻¹ * ((u⁻¹ : UnitriangularSubgroup₄ x n).1 * w.1) * t = (t⁻¹ * (u⁻¹ : UnitriangularSubgroup₄ x n).1) * (t⁻¹ * (w⁻¹ : UnitriangularSubgroup₄ x n).1)⁻¹ := by
            simp only [Subgroup.coe_inv]; group
        _ = k * k'⁻¹ := by rw [hu, hw]; group
    show cj t (u⁻¹ * w) ∈ RamanujanSelberg.KO x.v n
    refine mem_KO_of_mem_ZK_of_det_eq_one hn ?_ (det_unipotentConj t _)
    rw [e1]
    exact centreCompact_mul_mem hk (centreCompact_inv_mem hk')
  have hnz : ∀ b u, φ b u ≠ 0 → T b (t⁻¹ * (u⁻¹ : UnitriangularSubgroup₄ x n).1) ≠ 0 := fun b u h0 h1 => h0 (by
    simp only [φ]; rw [h1, map_zero, mul_zero])
  have hfin : ∀ b, (Function.support (Φ b)).Finite := by
    intro b
    obtain ⟨C, hC⟩ := (hmem b).2.1
    let good : x.G n → Prop := fun c => ∃ u : UnitriangularSubgroup₄ x n, ∃ k ∈ CenterMulIntegralPoints x n, t⁻¹ * (u⁻¹ : UnitriangularSubgroup₄ x n).1 = k * c
    refine ((C.finite_toSet).image fun c => if hc : good c then (QuotientGroup.mk hc.choose : UnitriangularSubgroup₄ x n ⧸ U0 t)
      else QuotientGroup.mk 1).subset ?_
    intro q hq
    induction q using QuotientGroup.induction_on with
    | _ u =>
      obtain ⟨c, hc, k, hk, hkc⟩ := hC _ (hnz b u hq)
      have hg : good c := ⟨u, k, hk, hkc⟩
      refine ⟨c, hc, ?_⟩
      simp only [dif_pos hg]
      obtain ⟨k', hk', hkc'⟩ := hg.choose_spec
      exact QuotientGroup.eq.2 (key _ _ _ _ _ hk' hk hkc' hkc)
  have hadd : ∀ b c q, Φ (b + c) q = Φ b q + Φ c q := by
    intro b c q
    induction q using QuotientGroup.induction_on with
    | _ u => simp only [hmk, φ, map_add, Pi.add_apply, mul_add]
  have hsmul : ∀ (r : ℂ) b q, Φ (r • b) q = r * Φ b q := by
    intro r b q
    induction q using QuotientGroup.induction_on with
    | _ u => simp only [hmk, φ, map_smul, Pi.smul_apply, smul_eq_mul]; ring
  let Λ : σ.V →ₗ[ℂ] ℂ :=
    { toFun := fun b => ∑ᶠ q, Φ b q
      map_add' := fun b c => by
        rw [finsum_congr (hadd b c), finsum_add_distrib (hfin b) (hfin c)]
      map_smul' := fun r b => by
        show ∑ᶠ q, Φ (r • b) q = r * ∑ᶠ q, Φ b q
        rw [mul_finsum]; exact finsum_congr (hsmul r b) }
  refine ⟨Λ, fun u hu hd b => ?_, fun b hb => ?_, fun b hb => ?_⟩
  · let u' : UnitriangularSubgroup₄ x n := ⟨u, hu, hd⟩
    have hsh : ∀ q, Φ (σ.π u b) q = psH ψ u' * Φ b (u'⁻¹ • q) := by
      intro q
      induction q using QuotientGroup.induction_on with
      | _ w =>
        rw [MulAction.Quotient.smul_mk, smul_eq_mul, hmk, hmk]
        simp only [φ]
        rw [hT, mul_assoc t⁻¹, ← mul_assoc (psH ψ u'), ← map_mul, mul_inv_cancel_left]
        congr 4
    show ∑ᶠ q, Φ (σ.π u b) q = _ * ∑ᶠ q, Φ b q
    rw [finsum_congr hsh, ← mul_finsum _ _]
    congr 1
    exact finsum_comp_equiv (MulAction.toPerm u'⁻¹)
  · show ∑ᶠ q, Φ b q = _
    rw [finsum_eq_single _ (QuotientGroup.mk (1 : UnitriangularSubgroup₄ x n))]
    · rw [hmk]; simp [φ]
    · intro q hq
      induction q using QuotientGroup.induction_on with
      | _ u =>
        by_contra h0
        obtain ⟨k, hk, hke⟩ := hb _ (hnz b u h0)
        have := key u 1 k 1 t⁻¹ hk (one_mem (ZKs x n)) hke (by simp)
        exact hq (QuotientGroup.eq.2 this)
  · obtain ⟨q, hq⟩ : ∃ q, Φ b q ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hb ((finsum_congr hne).trans finsum_zero)
    induction q using QuotientGroup.induction_on with
    | _ u => exact ⟨_, (u⁻¹).2, hnz b u hq⟩

def dg (f : Fin n → x.Kˣ) : x.G n :=
  ⟨Matrix.diagonal (fun i => (f i : x.K)), Matrix.diagonal (fun i => ((f i)⁻¹ : x.Kˣ).val),
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; simp,
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; simp⟩

theorem diagonalUnits_comm (f g : Fin n → x.Kˣ) : dg f * dg g = dg g * dg f := by
  apply Units.ext
  simp only [dg, Units.val_mul, Matrix.diagonal_mul_diagonal]
  congr 1; funext i; ring

def tv (i j : Fin n) (h : i < j) (c : x.K) : UnitriangularSubgroup₄ x n :=
  ⟨⟨Matrix.transvection i j c, Matrix.transvection i j (-c),
      by rw [Matrix.transvection_mul_transvection_same _ _ h.ne, add_neg_cancel, Matrix.transvection_zero],
      by rw [Matrix.transvection_mul_transvection_same _ _ h.ne, neg_add_cancel, Matrix.transvection_zero]⟩,
    Matrix.blockTriangular_transvection (b := id) h.le c, fun k => by
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_eq]
      rw [Matrix.single_apply_of_ne]
      · simp
      · rintro ⟨h1, h2⟩; exact h.ne (h1.trans h2.symm)⟩

theorem superdiagSum_transvection (i j : Fin n) (h : i < j) (hij : i.val + 1 = j.val) (c : x.K) : superdiagSum₂ (tv i j h c).1.val = c := by
  show superdiagSum₂ (Matrix.transvection i j c) = c
  unfold superdiagSum₂
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · rw [if_pos hij]; simp [Matrix.transvection, Matrix.one_apply_ne h.ne]
  · intro b _ hb
    rw [if_neg]
    intro hb'
    exact hb (Fin.ext (by omega))
  · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    split_ifs with hab
    · have : a ≠ b := fun h => by subst h; omega
      simp [Matrix.transvection, Matrix.one_apply_ne this, Ne.symm ha]
    · rfl
  · simp

theorem transvection_mul_diagonal_eq (i j : Fin n) (h : i < j) (c : x.K) (f : Fin n → x.Kˣ) :
    (tv i j h c).1 * dg f = dg f * (tv i j h ((((f i)⁻¹ : x.Kˣ) : x.K) * c * (f j : x.K))).1 := by
  apply Units.ext
  ext a b
  simp only [tv, dg, Units.val_mul, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transvection, Matrix.add_apply,
    Matrix.one_apply, Matrix.single_apply]
  by_cases hab : a = b <;> by_cases hp : i = a ∧ j = b
  · exact absurd (hp.1.trans (hab.trans hp.2.symm)) h.ne
  · subst hab; simp [hp]
  · obtain ⟨rfl, rfl⟩ := hp
    rw [if_neg hab, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, zero_add, zero_add, ← mul_assoc, ← mul_assoc, Units.mul_inv,
      one_mul]
  · simp [hab, hp]

theorem transvection_mem_of_norm_le (δ : Fin n → x.Kˣ) (i j : Fin n) (h : i < j) (c : x.K)
    (hc : ‖c * ((δ j : x.K) / (δ i : x.K))‖ ≤ 1) : tv i j h c ∈ U0 (dg δ) := by
  refine mem_maximalCompact_of_integral_of_det_eq_one (g := cj (dg δ) (tv i j h c)) (fun a b => ?_) (det_unipotentConj _ _)
  rw [unipotentConj_apply, mul_assoc, transvection_mul_diagonal_eq, inv_mul_cancel_left]
  simp only [tv, Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases hab : a = b <;> by_cases hp : i = a ∧ j = b
  · exact absurd (hp.1.trans (hab.trans hp.2.symm)) h.ne
  · simp [hab, hp]
    aesop
  · simp only [if_neg hab, if_pos hp, zero_add]
    calc ‖_‖ = ‖c * ((δ j : x.K) / (δ i : x.K))‖ := by rw [Units.val_inv_eq_inv_val]; congr 1; ring
      _ ≤ 1 := hc
  · simp [hab, hp]

end ArtinGaloisProofs.WhittakerFunctionalSupport
