import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.InvertiblePart
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGaloisProofs.f43
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem jacquetAction_mul {σ : LocalCorrespondence.Irr x n} {i : ℕ} {g h : GL (Fin n) x.K} (hg : IsLev i g) (hh : IsLev i h) (y : Jac σ i) :
    piJ σ i (g * h) y = piJ σ i g (piJ σ i h y) := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [jacquetAction_mk ((TwoBlockLeviSubgroup i).mul_mem hg hh), jacquetAction_mk hh, jacquetAction_mk hg, map_mul, Module.End.mul_apply]

theorem mem_JE_iff {σ : LocalCorrespondence.Irr x n} {i : ℕ} {χ : x.K →*₀ ℂ} {y : Jac σ i} :
    y ∈ JacquetModuleEigenspace σ i χ ↔ ∀ k ∈ IntegralLeviSubgroup i, piJ σ i k y = χ (secondBlockDet i k) • y := by
  constructor
  · intro hy k hk
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, rfl, ha⟩ := hz
      rw [jacquetAction_mk (mem_integralLevi_iff.1 hk).1, ha k hk]
    | zero => rw [map_zero, smul_zero]
    | add u w _ _ hu hw => rw [map_add, hu, hw, smul_add]
    | smul r u _ hu => rw [map_smul, hu, smul_comm]
  · intro h
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine Submodule.subset_span ⟨a, rfl, fun l hl => ?_⟩
    rw [← jacquetAction_mk (mem_integralLevi_iff.1 hl).1]; exact h l hl

abbrev pm (i j : ℕ) : Fin n → Prop := fun a => i ≤ a.val ∧ a.val < i + j

theorem lm_eq (i j : ℕ) (ϖ : x.Kˣ) : ArtinGalois.CyclicBaseChangeInputs.lm (n := n) i j ϖ = dg ϖ (pm i j) := by
  unfold ArtinGalois.CyclicBaseChangeInputs.lm dg; congr 1; funext a
  by_cases h : i ≤ a.val ∧ a.val < i + j <;> simp [h]

theorem dg_central_mul_dg_eq (i j : ℕ) (ϖ : x.Kˣ) : dg (n := n) ϖ (pz (i + j)) = dg ϖ (pz i) * dg ϖ (pm i j) := by
  refine Units.ext ?_
  rw [Units.val_mul, uniformizerDiagonal_val₂, uniformizerDiagonal_val₂, uniformizerDiagonal_val₂, Matrix.diagonal_mul_diagonal]
  refine congrArg Matrix.diagonal (funext fun a => ?_)
  simp only [dv]
  by_cases h1 : a.val < i
  · simp [pz, pm, h1, show a.val < i + j by omega, show ¬ i ≤ a.val by omega]
  · by_cases h2 : a.val < i + j <;> simp [pz, pm, h1, h2, show i ≤ a.val by omega]

theorem secondBlockDet_centralDiagonal_mul {i : ℕ} {ϖ : x.Kˣ} (g : GL (Fin n) x.K) : secondBlockDet i (dg ϖ (pz i) * g) = secondBlockDet i g := by
  rw [secondBlockDet_levi_mul (isLev_dg i ϖ (pz i)), secondBlockDet_centralDiagonal, one_mul]

theorem commute_jacquetAction_central_leviHeckeOnJacquet {σ : LocalCorrespondence.Irr x n} {i : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} (hu : RamanujanSelberg.Unif x.v ϖ) (p : Fin n → Prop) :
    Commute (piJ σ i (dg ϖ (pz i))) (LeviHeckeOnJacquet σ i χ hu p) := by
  refine Commute.sum_right _ _ _ fun h hh => Commute.smul_right ?_ _
  have hl := out_lev ((orb_finite hu p).mem_toFinset.1 hh)
  refine LinearMap.ext fun y => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, ← jacquetAction_mul (isLev_dg i ϖ _) hl, ← jacquetAction_mul hl (isLev_dg i ϖ _), z_comm hl]

theorem piJ_dg_pz_mem_JE {σ : LocalCorrespondence.Irr x n} {i : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} {y : Jac σ i} (hy : y ∈ JacquetModuleEigenspace σ i χ) :
    piJ σ i (dg ϖ (pz i)) y ∈ JacquetModuleEigenspace σ i χ := by
  refine mem_JE_iff.2 fun k hk => ?_
  rw [← jacquetAction_mul (mem_integralLevi_iff.1 hk).1 (isLev_dg i ϖ _), ← z_comm (mem_integralLevi_iff.1 hk).1, jacquetAction_mul (isLev_dg i ϖ _) (mem_integralLevi_iff.1 hk).1,
    mem_JE_iff.1 hy k hk, map_smul]

theorem HQ_pz_add_eq_piJ_HQ_pm {σ : LocalCorrespondence.Irr x n} {i c j : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} (hχ : IsChi c ϖ χ) (hc : 1 ≤ c)
    {y : Jac σ i} (hy : y ∈ JacquetModuleEigenspace σ i χ) :
    LeviHeckeOnJacquet σ i χ hχ.1 (pz (i + j)) y = piJ σ i (dg ϖ (pz i)) (LeviHeckeOnJacquet σ i χ hχ.1 (pm i j) y) := by
  rw [LeviHeckeOnJacquet, LeviHeckeOnJacquet, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  have hz : ∀ g ∈ IntegralLeviSubgroup (x := x) (n := n) i, dg ϖ (pz i) * g = g * dg ϖ (pz i) := fun g hg => z_comm (mem_integralLevi_iff.1 hg).1
  symm
  refine Finset.sum_bij (fun h _ => dg (n := n) ϖ (pz i) • h) (fun h hh => ?_) (fun a _ b _ e => MulAction.injective _ e)
    (fun h hh => ?_) (fun h hh => ?_)
  · rw [Set.Finite.mem_toFinset] at hh ⊢
    obtain ⟨k, rfl⟩ := hh
    refine ⟨k, ?_⟩
    refine congrArg QuotientGroup.mk (?_ : k.1 * dg ϖ (pz (i + j)) = dg ϖ (pz i) * (k.1 * dg ϖ (pm i j)))
    rw [dg_central_mul_dg_eq, ← mul_assoc, ← mul_assoc, hz _ k.2]
  · rw [Set.Finite.mem_toFinset] at hh
    obtain ⟨k, rfl⟩ := hh
    refine ⟨k • ((dg ϖ (pm i j) : GL (Fin n) x.K) : GL (Fin n) x.K ⧸ IntegralLeviSubgroup (x := x) (n := n) i),
      (Set.Finite.mem_toFinset _).2 ⟨k, rfl⟩, ?_⟩
    refine congrArg QuotientGroup.mk (?_ : dg ϖ (pz i) * (k.1 * dg ϖ (pm i j)) = k.1 * dg ϖ (pz (i + j)))
    rw [dg_central_mul_dg_eq, ← mul_assoc, ← mul_assoc, hz _ k.2]
  · have hl := out_lev ((orb_finite hχ.1 _).mem_toFinset.1 hh)
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (IntegralLeviSubgroup (x := x) (n := n) i) (dg ϖ (pz i) * Quotient.out h)
    have e : dg (n := n) ϖ (pz i) • h = ((dg ϖ (pz i) * Quotient.out h : GL (Fin n) x.K) : GL (Fin n) x.K ⧸ IntegralLeviSubgroup (x := x) (n := n) i) := by
      conv_lhs => rw [← Quotient.out_eq h]
      rfl
    have hne : χ (secondBlockDet i k.1) ≠ 0 := chi_ne fun e => by
      have := valuation_secondBlockDet_eq_one hχ.1 hc (mem_parahoricCongruence_of_integralLevi (c := c) (ϖ := ϖ) k.2); simp [e] at this
    have hlev := (TwoBlockLeviSubgroup i).mul_mem (isLev_dg i ϖ (pz i)) hl
    rw [e, hk, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, secondBlockDet_levi_mul hlev, secondBlockDet_centralDiagonal_mul, map_mul,
      jacquetAction_mul hlev (mem_integralLevi_iff.1 k.2).1, mem_JE_iff.1 hy _ k.2, map_smul, smul_smul, jacquetAction_mul (isLev_dg i ϖ _) hl]
    congr 1
    field_simp

theorem card_scaledBlockPositions {i j k : ℕ} (hj : j ≤ i) (hk : i ≤ k) (hkn : k ≤ n) {p : Fin n → Prop}
    (h : ∀ a b : Fin n, a.val < i → i ≤ b.val → (p a ∧ ¬ p b ↔ a.val < j ∧ k ≤ b.val)) :
    Nat.card (ScaledBlockPositions i p) = j * (n - k) := by
  rw [Nat.card_congr (?_ : ScaledBlockPositions i p ≃ Fin j × Fin (n - k)), Nat.card_prod, Nat.card_fin, Nat.card_fin]
  exact
    { toFun := fun q => (⟨q.1.1.1.val, ((h _ _ q.1.2.1 q.1.2.2).1 q.2).1⟩,
        ⟨q.1.1.2.val - k, by have := ((h _ _ q.1.2.1 q.1.2.2).1 q.2).2; have := q.1.1.2.isLt; omega⟩)
      invFun := fun ab => ⟨⟨(⟨ab.1.val, by omega⟩, ⟨ab.2.val + k, by omega⟩),
        ⟨by show ab.1.val < i; omega, by show i ≤ ab.2.val + k; omega⟩⟩,
        (h _ _ (by show ab.1.val < i; omega) (by show i ≤ ab.2.val + k; omega)).2
          ⟨ab.1.isLt, by show k ≤ ab.2.val + k; omega⟩⟩
      left_inv := fun q => by
        have := ((h _ _ q.1.2.1 q.1.2.2).1 q.2).2
        exact Subtype.ext (Subtype.ext (Prod.ext rfl (Fin.ext (by simp; omega))))
      right_inv := fun ab => Prod.ext rfl (Fin.ext (by simp)) }

theorem idx_lp {i j : ℕ} (hj : j ≤ i) (hi : i ≤ n) {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) :
    idx i (dg (n := n) ϖ (pz j)) = x.q ^ (j * (n - i)) := by
  rw [unipotentIndex_uniformizerDiagonal hu fun a b ha hb hp => by simp only [pz] at hp ⊢; omega,
    card_scaledBlockPositions hj le_rfl hi fun a b ha hb => by simp only [pz]; omega]

theorem idx_dg_eq_of_add_le {i j : ℕ} (hj : i + j ≤ n) {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) :
    idx i (dg (n := n) ϖ (pz (i + j))) = x.q ^ (i * (n - (i + j))) := by
  rw [unipotentIndex_uniformizerDiagonal hu fun a b ha hb hp => by simp only [pz] at hp ⊢; omega,
    card_scaledBlockPositions le_rfl (Nat.le_add_right i j) hj fun a b ha hb => by simp only [pz]; omega]
