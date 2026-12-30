import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.ParahoricOrders
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.IdempotentFactorisation
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.JointEigenvaluesModuloPrimes
section

open scoped Matrix Classical NumberField
open Matrix MulAction IsDedekindDomain
open scoped WithZero
set_option linter.unusedSimpArgs false
namespace TameTaylorWilesSystems.ParahoricHeckeTheory
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}

theorem par_eq (b : Fin a → ℕ) : Par v b = ParahoricUnitGroup Valued.v b := by
  have : {g : Gv v a | (∀ i j, Valued.v (g.val i j) ≤ 1 ∧ Valued.v (g⁻¹.val i j) ≤ 1) ∧
      ∀ i j, b j < b i → Valued.v (g.val i j) < 1} = (ParahoricUnitGroup (F := Fv v) Valued.v b : Set (Gv v a)) := by
    ext g; exact mem_Pb'.symm
  rw [Par, this, Subgroup.closure_eq]

theorem dq_cast_eq_zero_of_absNorm_eq_one (A : Type) [CommRing A] (h : (Ideal.absNorm v.asIdeal : A) = 1) :
    (dq (Valued.v : Valuation (Fv v) _) : A) = 0 := by
  have e : dq (Valued.v : Valuation (Fv v) _) =
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))ˣ :=
    Nat.card_congr (ValuationSubring.unitsModPrincipalUnitsEquivResidueFieldUnits _).toEquiv
  have hf : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
    Nat.finite_of_card_ne_zero (by rw [AutomorphyLiftingStatement.card_res, Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)
  rw [e, Nat.card_units, AutomorphyLiftingStatement.card_res, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)), h]
  simp

theorem le_exp_of_lt {x : ℤᵐ⁰} (h : x < 1) : x ≤ WithZero.exp (-1 : ℤ) := by
  by_cases h0 : x = 0
  · simp [h0]
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  rw [← WithZero.exp_log h0, WithZero.exp_le_exp]; omega

theorem pow_bound (N : ℕ) (r : v.adicCompletionIntegers K)
    (hr : r ∈ (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) ^ N) :
    Valued.v (r : Fv v) ≤ WithZero.exp (-(N : ℤ)) := by
  induction N generalizing r with
  | zero => rw [Nat.cast_zero, neg_zero, WithZero.exp_zero]; exact r.2
  | succ N ih =>
    rw [pow_succ] at hr
    refine Submodule.mul_induction_on hr (fun x hx y hy => ?_) (fun x y hx hy => ?_)
    · have hy' : Valued.v (y : Fv v) < 1 := by
        have := (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (Fv v) ℤᵐ⁰)) (a := y)).1 hy
        exact this
      rw [MulMemClass.coe_mul, map_mul, show (-((N + 1 : ℕ) : ℤ)) = -(N : ℤ) + -1 by push_cast; ring,
        WithZero.exp_add]
      exact mul_le_mul' (ih x hx) (le_exp_of_lt hy')
    · rw [AddMemClass.coe_add]
      exact (Valuation.map_add _ _ _).trans (max_le hx hy)

theorem finite_quot {G β : Type} [Group G] [Finite β] (H : Subgroup G) (ψ : G → β)
    (h : ∀ x y, ψ x = ψ y → x⁻¹ * y ∈ H) : Finite (G ⧸ H) :=
  Finite.of_injective (fun q : G ⧸ H => ψ q.out) fun q q' e => by
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq]; exact h _ _ e

theorem mem_cap {G : Type} [Group G] {U V : Subgroup G} {g : G} {x : U} :
    x ∈ cap U V g ↔ g⁻¹ * x * g ∈ V := by
  rw [cap, Subgroup.mem_subgroupOf, Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, e⟩
    rw [← e]; simpa [MulAut.conj_apply, mul_assoc] using hy
  · intro h; exact ⟨_, h, by simp [MulAut.conj_apply, mul_assoc]⟩

section gen
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] {w : Valuation F Γ}
theorem entry_mul_le {A B : Matrix (Fin a) (Fin a) F} {α β : Γ} (hA : ∀ i j, w (A i j) ≤ α)
    (hB : ∀ i j, w (B i j) ≤ β) (i j) : w ((A * B) i j) ≤ α * β := by
  rw [mul_apply]
  refine (w.map_sum_le fun k _ => ?_)
  rw [map_mul]; exact mul_le_mul' (hA _ _) (hB _ _)
theorem near_one {b : Fin a → ℕ} {h : GL (Fin a) F} (hh : ∀ i j, w ((h.val - 1) i j) < 1) :
    h ∈ ParahoricUnitGroup w b := by
  have e : ∀ i j, h.val i j = (1 : Matrix (Fin a) (Fin a) F) i j + (h.val - 1) i j := fun i j => by
    simp
  have hle : ∀ i j, w (h.val i j) ≤ 1 := fun i j => by
    rw [e]; refine w.map_add_le ?_ (hh i j).le
    by_cases k : i = j <;> simp [one_apply, k]
  refine ⟨⟨hle, fun i j hij => ?_⟩, ?_⟩
  · have : i ≠ j := fun e' => by simp [e'] at hij
    rw [e]; simpa [one_apply, this] using hh i j
  · have := det_congr hle (fun i j => by by_cases k : i = j <;> simp [one_apply, k]) hh
    rw [det_one] at this
    rw [← sub_add_cancel h.val.det 1, add_comm]
    exact Valuation.map_one_add_of_lt w this
end gen

theorem fin_idx (b b' : Fin a → ℕ) (g : Gv v a) : Finite (Par v b ⧸ cap (Par v b) (Par v b') g) := by
  rw [par_eq, par_eq]
  set w : Valuation (Fv v) ℤᵐ⁰ := Valued.v
  set β : ℤᵐ⁰ := (Finset.univ : Finset (Fin a × Fin a)).sup
    (fun p => w (g.val p.1 p.2) ⊔ w (g⁻¹.val p.1 p.2)) ⊔ 1
  have hb1 : ∀ i j, w (g.val i j) ≤ β := fun i j =>
    le_sup_left.trans ((Finset.le_sup (f := fun p : Fin a × Fin a => w (g.val p.1 p.2) ⊔
      w (g⁻¹.val p.1 p.2)) (Finset.mem_univ (i, j))).trans le_sup_left)
  have hb2 : ∀ i j, w (g⁻¹.val i j) ≤ β := fun i j =>
    le_sup_right.trans ((Finset.le_sup (f := fun p : Fin a × Fin a => w (g.val p.1 p.2) ⊔
      w (g⁻¹.val p.1 p.2)) (Finset.mem_univ (i, j))).trans le_sup_left)
  have hβ0 : β ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one le_sup_right)
  set L := WithZero.log β
  have hL : 0 ≤ L := by
    have : (1 : ℤᵐ⁰) ≤ β := le_sup_right
    rw [← WithZero.exp_log hβ0, ← WithZero.exp_zero, WithZero.exp_le_exp] at this; exact this
  set N : ℕ := (2 * L + 1).toNat
  have hN : β * 1 * WithZero.exp (-(N : ℤ)) * β < 1 := by
    rw [mul_one, mul_comm, ← mul_assoc, ← WithZero.exp_log hβ0, ← WithZero.exp_add, ← WithZero.exp_add,
      ← WithZero.exp_zero, WithZero.exp_lt_exp]
    have : (N : ℤ) = 2 * L + 1 := Int.toNat_of_nonneg (by omega)
    omega
  have hf : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
    Nat.finite_of_card_ne_zero (by rw [AutomorphyLiftingStatement.card_res, Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)
  have : Finite (v.adicCompletionIntegers K ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) := hf
  have : Finite (v.adicCompletionIntegers K ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ N) :=
    Ideal.finite_quotient_pow (IsNoetherian.noetherian _) N
  refine finite_quot _ (fun x : ParahoricUnitGroup w b => fun i j =>
    Ideal.Quotient.mk (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ N)
      (⟨(x : Gv v a).val i j, x.2.1.1 i j⟩ : v.adicCompletionIntegers K)) fun x y e => ?_
  rw [mem_cap]
  have hE : ∀ i j, w (((y : Gv v a).val - (x : Gv v a).val) i j) ≤ WithZero.exp (-(N : ℤ)) := by
    intro i j
    have := congrFun (congrFun e i) j
    rw [Ideal.Quotient.eq] at this
    have := pow_bound N _ ((Ideal.neg_mem_iff _).2 this)
    simpa using this
  apply near_one
  have key : (g⁻¹ * ((x : Gv v a)⁻¹ * y) * g).val - 1 =
      g⁻¹.val * (x : Gv v a)⁻¹.val * ((y : Gv v a).val - (x : Gv v a).val) * g.val := by
    simp only [Units.val_mul, Matrix.mul_sub, Matrix.sub_mul, Units.inv_mul, Matrix.mul_one, Matrix.mul_assoc]
  intro i j
  rw [show ((x⁻¹ * y : ParahoricUnitGroup w b) : Gv v a) = (x : Gv v a)⁻¹ * y from rfl, key]
  exact (entry_mul_le (entry_mul_le (entry_mul_le hb2 (fun i j => ((ParahoricUnitGroup w b).inv_mem x.2).1.1 i j))
    hE) hb1 i j).trans_lt hN
end
end TameTaylorWilesSystems.ParahoricHeckeTheory
end
section

open scoped Matrix Classical NumberField
open Matrix IsDedekindDomain
open scoped WithZero
set_option linter.unusedSimpArgs false
namespace TameTaylorWilesSystems.ParahoricHeckeTheory
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}

theorem blockDet_one (b : Fin a → ℕ) (j : ℕ) : blockDet v b j 1 = 1 := by
  unfold blockDet
  exact (congrArg det (show _ = (1 : Matrix {i // b i = j} {i // b i = j} (Fv v)) from by
    ext i k; simp [one_apply, Subtype.ext_iff])).trans det_one

theorem valued_blockDet_eq_one {b : Fin a → ℕ} {x : Gv v a} (hx : x ∈ ParahoricUnitGroup Valued.v b) (j : ℕ) :
    Valued.v (blockDet v b j x) = 1 := by
  have h := blk_mul hx.1 ((ParahoricUnitGroup Valued.v b).inv_mem hx).1 j
  rw [← Units.val_mul, mul_inv_cancel] at h
  have h1 := blockDet_one (v := v) b j
  unfold blockDet at h1 ⊢
  rw [h1] at h
  have le : ∀ y : Gv v a, y ∈ ParahoricUnitGroup Valued.v b → Valued.v
      ((y.val.submatrix (fun i : {i // b i = j} => i.1) fun i => i.1).det) ≤ 1 :=
    fun y hy => det_le fun i k => hy.1.1 _ _
  refine eq_one_of_mul (le x hx) (le _ ((ParahoricUnitGroup Valued.v b).inv_mem hx)) ?_
  rw [← map_mul]
  have key : ∀ D : Fv v, Valued.v (1 - D) < 1 → Valued.v D = 1 := fun D hD => by
    simpa using Valuation.map_one_add_of_lt (Valued.v : Valuation (Fv v) ℤᵐ⁰) (x := -(1 - D))
      (by rw [Valuation.map_neg]; exact hD)
  exact key _ h

theorem tame_congr {A : Type} [CommRing A] {χ : Fv v → A} (hχ : IsTameChar v χ) {z z' : Fv v}
    (hz : Valued.v z = 1) (hz' : Valued.v z' = 1) (h : Valued.v (z - z') < 1) : χ z = χ z' := by
  have z0 : z ≠ 0 := fun e => by simp [e] at hz
  have e : z' = z * (z' / z) := by field_simp
  have hq : Valued.v (z' / z) = 1 := by rw [map_div₀, hz, hz', div_one]
  rw [e, hχ.2.1 _ _ hz hq, hχ.2.2 (z' / z) ?_, mul_one]
  rw [show z' / z - 1 = -(z - z') / z by field_simp; ring, map_div₀, Valuation.map_neg, hz, div_one]
  exact h

theorem finIdx : T.FinIdx := by
  intro K _ _ v a b b' g
  refine ⟨fin_idx b b' g, fun x => by rw [par_eq]; exact mem_Pb', fun A _ s χ hχ => ⟨?_, ?_, ?_⟩⟩
  · simp [chB, blockDet_one, fun j => (hχ j).1]
  · intro x hx y hy
    rw [par_eq] at hx hy
    rw [chB, chB, chB, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← (hχ j).2.1 _ _ (valued_blockDet_eq_one hx j) (valued_blockDet_eq_one hy j)]
    refine tame_congr (hχ j) (valued_blockDet_eq_one (mul_mem hx hy) j) ?_ (blk_mul hx.1 hy.1 j)
    rw [map_mul, valued_blockDet_eq_one hx, valued_blockDet_eq_one hy, mul_one]
  · intro ϖ n u _ _
    unfold chB
    refine Finset.prod_congr rfl fun j _ => congrArg _ ?_
    unfold blockDet
    have e : (((uniformiserDiagonal₂ ϖ n)⁻¹ * u * uniformiserDiagonal₂ ϖ n).val.submatrix (fun i : {i // b i = j} => i.1) fun i => i.1) =
        diagonal (fun i : {i // b i = j} => ((ϖ ^ (-n i.1) : (Fv v)ˣ) : Fv v)) *
          (u.val.submatrix (fun i : {i // b i = j} => i.1) fun i => i.1) *
          diagonal (fun i : {i // b i = j} => ((ϖ ^ (n i.1) : (Fv v)ˣ) : Fv v)) := by
      ext i k
      simp [uniformiserDiagonal₂, diagonal_mul, mul_diagonal]
    rw [e, det_mul, det_mul, det_diagonal, det_diagonal, mul_comm, ← mul_assoc,
      ← Finset.prod_mul_distrib]
    rw [Finset.prod_eq_one fun i _ => by rw [← Units.val_mul, ← _root_.zpow_add, add_neg_cancel, zpow_zero,
      Units.val_one], one_mul]
end
end TameTaylorWilesSystems.ParahoricHeckeTheory
end
section

open scoped Matrix Classical NumberField
open Matrix IsDedekindDomain MulAction
open scoped WithZero
set_option linter.unusedSimpArgs false
namespace TameTaylorWilesSystems.ParahoricHeckeTheory
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}
  {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]

def rb (ρ : Representation A (Gv v a) M) (V : Subgroup (Gv v a)) (m : M) (x : Gv v a ⧸ V) : M :=
  ρ x.out m

theorem iso_iff {ρ : Representation A (Gv v a) M} {U : Subgroup (Gv v a)} {m : M} :
    m ∈ Iso ρ U 1 ↔ ∀ u ∈ U, ρ u m = m := by
  simp [Iso, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

theorem rb_coset_eq_apply {ρ : Representation A (Gv v a) M} {V : Subgroup (Gv v a)} {m : M}
    (hm : m ∈ Iso ρ V 1) (g : Gv v a) : rb ρ V m (g : Gv v a ⧸ V) = ρ g m := by
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul V g
  rw [rb, e, map_mul, Module.End.mul_apply, iso_iff.1 hm h h.2]

theorem cosetTranslate_smul {ρ : Representation A (Gv v a) M} {V : Subgroup (Gv v a)} {m : M}
    (hm : m ∈ Iso ρ V 1) (g : Gv v a) (x : Gv v a ⧸ V) : rb ρ V m (g • x) = ρ g (rb ρ V m x) := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  rw [MulAction.Quotient.smul_mk, rb_coset_eq_apply hm, rb_coset_eq_apply hm, smul_eq_mul, map_mul, Module.End.mul_apply]

theorem out_smul {V : Subgroup (Gv v a)} (u : Gv v a) (x : Gv v a ⧸ V) :
    ∃ k ∈ V, (u • x).out = u * x.out * k := by
  have : ((u • x).out : Gv v a ⧸ V) = (u * x.out : Gv v a) := by
    rw [QuotientGroup.out_eq', show (u * x.out : Gv v a) = u • x.out from rfl,
      ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq']
  exact ⟨_, QuotientGroup.eq.1 this.symm, by group⟩

def cosetOrbitFinset (U V : Subgroup (Gv v a)) (g : Gv v a) : Finset (Gv v a ⧸ V) :=
  if h : (Set.range fun c : U ⧸ cap U V g => (((c.out : Gv v a) * g : Gv v a) : Gv v a ⧸ V)).Finite
  then h.toFinset else ∅

theorem mem_cosetOrbitFinset {U V : Subgroup (Gv v a)} {g : Gv v a} (h : Finite (U ⧸ cap U V g))
    (x : Gv v a ⧸ V) : x ∈ cosetOrbitFinset U V g ↔ ∃ u ∈ U, u • (g : Gv v a ⧸ V) = x := by
  rw [cosetOrbitFinset, dif_pos (Set.finite_range _), Set.Finite.mem_toFinset, Set.mem_range]
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨c.out, c.out.2, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨(⟨u, hu⟩ : U), ?_⟩
    obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul (cap U V g) (⟨u, hu⟩ : U)
    rw [MulAction.Quotient.smul_mk, e, QuotientGroup.eq]
    have := mem_cap.1 ((cap U V g).inv_mem k.2)
    simpa [mul_assoc] using this

theorem heckeOperator_eq_sum_cosetOrbitFinset {ρ : Representation A (Gv v a) M} {U V : Subgroup (Gv v a)} {g : Gv v a}
    (h : Finite (U ⧸ cap U V g)) {m : M} (hm : m ∈ Iso ρ V 1) :
    hkR ρ U V 1 g m = ∑ x ∈ cosetOrbitFinset U V g, rb ρ V m x := by
  haveI := Fintype.ofFinite (U ⧸ cap U V g)
  rw [hkR, finsum_eq_sum_of_fintype, LinearMap.sum_apply]
  simp only [Pi.one_apply, one_smul]
  refine Finset.sum_bij (fun c _ => (((c.out : Gv v a) * g : Gv v a) : Gv v a ⧸ V))
    (fun c _ => (mem_cosetOrbitFinset h _).2 ⟨c.out, c.out.2, rfl⟩) (fun c _ c' _ e => ?_) (fun x hx => ?_)
    (fun c _ => (rb_coset_eq_apply hm _).symm)
  · rw [QuotientGroup.eq] at e
    rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c', QuotientGroup.eq, mem_cap]
    simpa [mul_assoc] using e
  · obtain ⟨u, hu, rfl⟩ := (mem_cosetOrbitFinset h x).1 hx
    refine ⟨(⟨u, hu⟩ : U), Finset.mem_univ _, ?_⟩
    obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul (cap U V g) (⟨u, hu⟩ : U)
    rw [MulAction.Quotient.smul_mk, e, QuotientGroup.eq]
    have := mem_cap.1 ((cap U V g).inv_mem k.2)
    simpa [mul_assoc] using this

theorem orb_inv {ρ : Representation A (Gv v a) M} {U V : Subgroup (Gv v a)} {g : Gv v a}
    (h : Finite (U ⧸ cap U V g)) {m : M} (hm : m ∈ Iso ρ V 1) :
    (∑ x ∈ cosetOrbitFinset U V g, rb ρ V m x) ∈ Iso ρ U 1 := by
  refine iso_iff.2 fun u hu => ?_
  rw [map_sum]
  simp_rw [← cosetTranslate_smul hm]
  refine Finset.sum_nbij' (u • ·) (u⁻¹ • ·) (fun x hx => ?_) (fun x hx => ?_)
    (fun x _ => inv_smul_smul u x) (fun x _ => smul_inv_smul u x) (fun x _ => rfl)
  · obtain ⟨u', hu', rfl⟩ := (mem_cosetOrbitFinset h x).1 hx
    exact (mem_cosetOrbitFinset h _).2 ⟨u * u', mul_mem hu hu', mul_smul _ _ _⟩
  · obtain ⟨u', hu', rfl⟩ := (mem_cosetOrbitFinset h x).1 hx
    exact (mem_cosetOrbitFinset h _).2 ⟨u⁻¹ * u', mul_mem (inv_mem hu) hu', mul_smul _ _ _⟩
end
end TameTaylorWilesSystems.ParahoricHeckeTheory
end
section

open scoped Matrix Classical NumberField
open Matrix IsDedekindDomain MulAction
open scoped WithZero
set_option linter.unusedSimpArgs false
namespace TameTaylorWilesSystems.ParahoricHeckeTheory
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}

theorem finite_parahoric_quotient_inter (b b' : Fin a → ℕ) (g : Gv v a) :
    Finite (ParahoricUnitGroup Valued.v b ⧸ cap (ParahoricUnitGroup Valued.v b) (ParahoricUnitGroup Valued.v b') g) := by
  rw [← par_eq, ← par_eq]; exact fin_idx b b' g

theorem smul_mem_cosetOrbitFinset {U V : Subgroup (Gv v a)} {g : Gv v a} (h : Finite (U ⧸ cap U V g)) {u : Gv v a}
    (hu : u ∈ U) {x : Gv v a ⧸ V} (hx : x ∈ cosetOrbitFinset U V g) : u • x ∈ cosetOrbitFinset U V g := by
  obtain ⟨u', hu', rfl⟩ := (mem_cosetOrbitFinset h x).1 hx
  exact (mem_cosetOrbitFinset h _).2 ⟨u * u', mul_mem hu hu', mul_smul _ _ _⟩

theorem dvd_of_pair {Z Z' : Type} [MulAction (Gv v a) Z] [MulAction (Gv v a) Z'] {z : Z} {z' : Z'} {d : ℕ}
    (h : d ∣ ((stabilizer (Gv v a) z).comap (dT Valued.v)).index) :
    d ∣ ((stabilizer (Gv v a) (z, z')).comap (dT Valued.v)).index :=
  h.trans (Subgroup.index_dvd_of_le fun t ht => by
    simp only [Subgroup.mem_comap, mem_stabilizer_iff, Prod.smul_mk, Prod.mk.injEq] at ht ⊢
    exact ht.1)

theorem dvd_of_pair' {Z Z' : Type} [MulAction (Gv v a) Z] [MulAction (Gv v a) Z'] {z : Z} {z' : Z'} {d : ℕ}
    (h : d ∣ ((stabilizer (Gv v a) z').comap (dT Valued.v)).index) :
    d ∣ ((stabilizer (Gv v a) (z, z')).comap (dT Valued.v)).index :=
  h.trans (Subgroup.index_dvd_of_le fun t ht => by
    simp only [Subgroup.mem_comap, mem_stabilizer_iff, Prod.smul_mk, Prod.mk.injEq] at ht ⊢
    exact ht.2)

theorem h1 : T.H1 := by
  intro K _ _ v a A M _ _ _ ρ hq g g' hg hg' m hm
  have hgm : IsMonomialMatrix₃ g := hg
  have hgm' : IsMonomialMatrix₃ g' := hg'
  have hq' := dq_cast_eq_zero_of_absNorm_eq_one (v := v) A hq
  rw [IwahoriSubgroup₃, par_eq] at hm ⊢
  set I := ParahoricUnitGroup (Valued.v : Valuation (Fv v) ℤᵐ⁰) (fun i : Fin a => i.val) with hI
  have hF : ∀ g, Finite (I ⧸ cap I I g) := finite_parahoric_quotient_inter _ _
  rw [heckeOperator_eq_sum_cosetOrbitFinset (hF g') hm]
  have hm' := orb_inv (hF g') hm
  rw [heckeOperator_eq_sum_cosetOrbitFinset (hF g) hm', heckeOperator_eq_sum_cosetOrbitFinset (hF (g * g')) hm]
  set X1 := cosetOrbitFinset I I g
  set X2 := cosetOrbitFinset I I g'
  set s : Finset ((Gv v a ⧸ I) × (Gv v a ⧸ I)) :=
    X1.biUnion fun x => X2.image fun y => (x, x.out • y) with hs
  have mem_s : ∀ p, p ∈ s ↔ p.1 ∈ X1 ∧ p.1.out⁻¹ • p.2 ∈ X2 := fun p => by
    simp only [hs, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨hx, by simpa using hy⟩
    · rintro ⟨h1, h2⟩; exact ⟨p.1, h1, _, h2, by simp⟩
  have step1 : ∑ x ∈ X1, rb ρ I (∑ y ∈ X2, rb ρ I m y) x = ∑ p ∈ s, rb ρ I m p.2 := by
    rw [hs, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_image fun y _ y' _ e => smul_left_cancel _ (Prod.mk.inj e).2, rb, map_sum]
      exact Finset.sum_congr rfl fun y _ => (cosetTranslate_smul hm _ _).symm
    · intro x _ x' _ hne
      refine Finset.disjoint_left.2 fun p hp hp' => hne ?_
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨y', -, e⟩ := Finset.mem_image.1 hp'
      exact (Prod.mk.inj e).1.symm
  set z0 : (Gv v a ⧸ I) × (Gv v a ⧸ I) := ((g : Gv v a ⧸ I), ((g * g' : Gv v a) : Gv v a ⧸ I))
  have hsI : ∀ u : Gv v a, u ∈ Iw' (w := Valued.v) a → ∀ p ∈ s, u • p ∈ s := by
    intro u hu p hp
    rw [mem_s] at hp ⊢
    refine ⟨smul_mem_cosetOrbitFinset (hF g) hu hp.1, ?_⟩
    obtain ⟨k, hk, e⟩ := out_smul u p.1
    rw [Prod.smul_fst, Prod.smul_snd, e, show (u * p.1.out * k)⁻¹ • u • p.2 = k⁻¹ • p.1.out⁻¹ • p.2 by
      rw [smul_smul, smul_smul]; congr 1; group]
    exact smul_mem_cosetOrbitFinset (hF g') (inv_mem hk) hp.2
  have hz0 : z0 ∈ s := by
    rw [mem_s]
    refine ⟨(mem_cosetOrbitFinset (hF g) _).2 ⟨1, one_mem _, one_smul _ _⟩, ?_⟩
    obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul I g
    simp only [z0, e, MulAction.Quotient.smul_mk]
    refine (mem_cosetOrbitFinset (hF g') _).2 ⟨(k : Gv v a)⁻¹, inv_mem k.2, ?_⟩
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, smul_eq_mul]; congr 1; group
  rw [step1, red_sum (Z := (Gv v a ⧸ I) × (Gv v a ⧸ I)) Prod.snd (fun _ _ => rfl) le_rfl s {z0} hsI
    (Finset.singleton_subset_iff.2 hz0) (fun z hz => ⟨g * g', hgm.mul hgm', by
      rw [Finset.mem_singleton.1 hz]⟩) (fun z hz t => by
      rw [Finset.mem_singleton.1 hz, Prod.smul_mk, dT_smul_coset_eq_of_Df (hgm.df _), dT_smul_coset_eq_of_Df ((hgm.mul hgm').df _)])
    ?_ A hq', Finset.sum_singleton]
  · refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
    rw [Finset.mem_filter, Finset.mem_image, mem_cosetOrbitFinset (hF _)]
    constructor
    · rintro ⟨-, u, hu, e⟩; exact ⟨u, hu, e⟩
    · rintro ⟨u, hu, e⟩; exact ⟨⟨u • z0, hsI u hu _ hz0, e⟩, u, hu, e⟩
  · intro z hz hz0'
    by_contra hnd
    have hx : ConjDiagonalMemOrder Valued.v (fun i : Fin a => i.val) z.1.out := by
      by_contra h'; exact hnd (dvd_of_pair (dvd_of_not_df h' |>.trans (by rw [QuotientGroup.out_eq'])))
    have hy : ConjDiagonalMemOrder Valued.v (fun i : Fin a => i.val) z.2.out := by
      by_contra h'; exact hnd (dvd_of_pair' (dvd_of_not_df h' |>.trans (by rw [QuotientGroup.out_eq'])))
    rw [mem_s] at hz
    obtain ⟨u, hu, e1⟩ := (mem_cosetOrbitFinset (hF g) _).1 hz.1
    have ex : z.1 = (g : Gv v a ⧸ I) := by
      rw [← e1] at hx ⊢
      exact ConjDiagonalMemOrder.uniq hu hgm (ConjDiagonalMemOrder.of_eq hx (by rw [QuotientGroup.out_eq']; rfl))
    obtain ⟨u', hu', e2⟩ := (mem_cosetOrbitFinset (hF g') _).1 hz.2
    obtain ⟨k, ek⟩ := QuotientGroup.mk_out_eq_mul I g
    have e3 : z.2 = g • ((k * u' * g' : Gv v a) : Gv v a ⧸ I) := by
      have : z.2 = z.1.out • (u' • (g' : Gv v a ⧸ I)) := by rw [e2, smul_inv_smul]
      rw [this, ex, ek]
      simp only [smul_smul, MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc]
    have e4 : ((k * u' * g' : Gv v a) : Gv v a ⧸ I) = g' :=
      ConjDiagonalMemOrder.uniq (mul_mem k.2 hu') hgm' (ConjDiagonalMemOrder.conjDiagonalMemOrder_of_monomial_mul hgm (ConjDiagonalMemOrder.of_eq hy (by rw [QuotientGroup.out_eq', e3]; rfl)))
    apply hz0'
    rw [Finset.mem_singleton]
    refine Prod.ext ex ?_
    rw [e3, e4]; rfl
end
end TameTaylorWilesSystems.ParahoricHeckeTheory
end
section

open scoped Matrix Classical NumberField
open Matrix IsDedekindDomain MulAction
open scoped WithZero
set_option linter.unusedSimpArgs false
namespace TameTaylorWilesSystems.ParahoricHeckeTheory
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}
  {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]

abbrev IwahoriParahoric (a : ℕ) : Subgroup (Gv v a) := ParahoricUnitGroup Valued.v fun i : Fin a => i.val

theorem filt_eq {b : Fin a → ℕ} (s : Finset (Gv v a ⧸ ParahoricUnitGroup Valued.v b))
    (hs : ∀ u : Gv v a, u ∈ IwahoriParahoric a → ∀ z ∈ s, u • z ∈ s) {n : Gv v a}
    (hn : (n : Gv v a ⧸ ParahoricUnitGroup Valued.v b) ∈ s) :
    (s.image id).filter (· ∈ iwahoriOrbit₂ Valued.v (n : Gv v a ⧸ ParahoricUnitGroup Valued.v b)) =
      cosetOrbitFinset (IwahoriParahoric a) (ParahoricUnitGroup Valued.v b) n := by
  ext x
  rw [Finset.image_id, Finset.mem_filter, mem_cosetOrbitFinset (finite_parahoric_quotient_inter _ _ _)]
  constructor
  · rintro ⟨-, u, hu, e⟩; exact ⟨u, hu, e⟩
  · rintro ⟨u, hu, e⟩; exact ⟨e ▸ hs u hu _ hn, u, hu, e⟩

theorem iwahoriHecke_eq_sum {b : Fin a → ℕ} (hIP : IwahoriParahoric (v := v) a ≤ ParahoricUnitGroup Valued.v b) (hq : (dq (Valued.v : Valuation (Fv v) ℤᵐ⁰) : A) = 0)
    {ρ : Representation A (Gv v a) M} {m : M} (hm : m ∈ Iso ρ (ParahoricUnitGroup Valued.v b) 1) {n : Gv v a}
    (hn : IsMonomialMatrix₃ n) :
    hkR ρ (IwahoriParahoric a) (IwahoriParahoric a) 1 n m = ∑ x ∈ cosetOrbitFinset (IwahoriParahoric a) (ParahoricUnitGroup Valued.v b) n, rb ρ (ParahoricUnitGroup Valued.v b) m x := by
  have hmI : m ∈ Iso ρ (IwahoriParahoric a) 1 := iso_iff.2 fun u hu => iso_iff.1 hm u (hIP hu)
  rw [heckeOperator_eq_sum_cosetOrbitFinset (finite_parahoric_quotient_inter _ _ n) hmI]
  let φ : Gv v a ⧸ IwahoriParahoric (v := v) a → Gv v a ⧸ ParahoricUnitGroup Valued.v b := fun x => (x.out : Gv v a ⧸ ParahoricUnitGroup Valued.v b)
  have φmk : ∀ g : Gv v a, φ g = g := fun g => by
    obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul (IwahoriParahoric (v := v) a) g
    simp only [φ, e, QuotientGroup.eq]; simpa using inv_mem (hIP k.2)
  have hφ : ∀ (g : Gv v a) x, φ (g • x) = g • φ x := fun g x => by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    rw [MulAction.Quotient.smul_mk, φmk, φmk]; rfl
  have e1 : ∀ x, rb ρ (IwahoriParahoric a) m x = rb ρ (ParahoricUnitGroup Valued.v b) m (φ x) := fun x => by
    show ρ x.out m = rb ρ (ParahoricUnitGroup Valued.v b) m (x.out : Gv v a ⧸ ParahoricUnitGroup Valued.v b)
    rw [rb_coset_eq_apply hm]
  simp_rw [e1]
  set s := cosetOrbitFinset (IwahoriParahoric (v := v) a) (IwahoriParahoric a) n
  have hs : ∀ u : Gv v a, u ∈ Iw' (w := Valued.v) a → ∀ z ∈ s, u • z ∈ s :=
    fun u hu z hz => smul_mem_cosetOrbitFinset (finite_parahoric_quotient_inter _ _ _) hu hz
  have hn0 : (n : Gv v a ⧸ IwahoriParahoric (v := v) a) ∈ s := (mem_cosetOrbitFinset (finite_parahoric_quotient_inter _ _ _) _).2 ⟨1, one_mem _, one_smul _ _⟩
  rw [red_sum φ hφ hIP s {(n : Gv v a ⧸ IwahoriParahoric (v := v) a)} hs (Finset.singleton_subset_iff.2 hn0)
    (fun z hz => ⟨n, hn, by rw [Finset.mem_singleton.1 hz, φmk]⟩)
    (fun z hz t => by rw [Finset.mem_singleton.1 hz, dT_smul_coset_eq_of_Df (hn.df _)]) ?_ A hq, Finset.sum_singleton]
  · refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
    rw [Finset.mem_filter, Finset.mem_image, mem_cosetOrbitFinset (finite_parahoric_quotient_inter _ _ _), φmk]
    constructor
    · rintro ⟨-, u, hu, e⟩; exact ⟨u, hu, e⟩
    · rintro ⟨u, hu, e⟩
      exact ⟨⟨u • (n : Gv v a ⧸ IwahoriParahoric (v := v) a), hs u hu _ hn0, by rw [hφ, φmk, e]⟩, u, hu, e⟩
  · intro z hz hz0
    by_contra hnd
    have hx : ConjDiagonalMemOrder Valued.v (fun i : Fin a => i.val) z.out := by
      by_contra h'; exact hnd (by have := dvd_of_not_df h'; rwa [QuotientGroup.out_eq'] at this)
    obtain ⟨u, hu, e⟩ := (mem_cosetOrbitFinset (finite_parahoric_quotient_inter _ _ _) _).1 hz
    apply hz0
    rw [Finset.mem_singleton, ← e]
    exact ConjDiagonalMemOrder.uniq hu hn (ConjDiagonalMemOrder.of_eq hx (by rw [QuotientGroup.out_eq', ← e]; rfl))

theorem card_lastIndices {n : ℕ} (h : n ≤ a) : (lastIndices a n).card = n := by
  have : (lastIndices a n).map Fin.valEmbedding = Finset.Ico (a - n) a := by
    ext x
    simp only [lastIndices, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨by omega, i.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, by simp; omega, rfl⟩
  rw [← Finset.card_map, this, Nat.card_Ico]; omega

theorem b2_eq {n : ℕ} (i : Fin a) : b2 a n i = if i ∈ lastIndices a n then 1 else 0 := by
  simp only [b2, lastIndices, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> omega

theorem IP_le_of_monotone (b : Fin a → ℕ) (hb : Monotone b) : IwahoriParahoric (v := v) a ≤ ParahoricUnitGroup Valued.v b :=
  Pb_le_Pb_of_lt_imp_lt fun i j h => lt_of_not_ge fun h' => absurd h (not_lt.2 (hb h'))

theorem b2_mono (n : ℕ) : Monotone (b2 a n) := fun i j h => by
  simp only [b2]; split_ifs <;> omega
end
end TameTaylorWilesSystems.ParahoricHeckeTheory
end
section

open scoped Matrix Classical NumberField
open Matrix IsDedekindDomain MulAction
open scoped WithZero
set_option linter.unusedSimpArgs false
namespace TameTaylorWilesSystems.ParahoricHeckeTheory
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}
  {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]

def πS (a n : ℕ) (S : Finset (Fin a)) : Equiv.Perm (Fin a) :=
  if h : S.card = (lastIndices a n).card ∧ S ≠ lastIndices a n then
    (perm_exists Finset.univ S (lastIndices a n) (Finset.subset_univ _) (Finset.subset_univ _) h.1).choose
  else 1

theorem πS_spec {n : ℕ} (hn : n ≤ a) {S : Finset (Fin a)} (hS : S.card = n) (i : Fin a) :
    πS a n S i ∈ lastIndices a n ↔ i ∈ S := by
  by_cases e : S = lastIndices a n
  · subst e; simp [πS]
  · have h : S.card = (lastIndices a n).card ∧ S ≠ lastIndices a n := ⟨by rw [hS, card_lastIndices hn], e⟩
    rw [πS, dif_pos h]
    exact ((perm_exists Finset.univ S (lastIndices a n) (Finset.subset_univ _) (Finset.subset_univ _)
      h.1).choose_spec.2 i)

theorem b2_one {n : ℕ} (i : Fin a) : b2 a n i = 1 ↔ i ∈ lastIndices a n := by
  rw [b2_eq]; split_ifs with h <;> simp [h]

theorem pw_mem_Pb_b2_of_preserves_lastS {n : ℕ} {σ : Equiv.Perm (Fin a)} (h : ∀ i, σ i ∈ lastIndices a n ↔ i ∈ lastIndices a n) :
    (pw σ : Gv v a) ∈ ParahoricUnitGroup Valued.v (b2 a n) :=
  power_mem_aux.2 fun i => by rw [b2_eq, b2_eq]; simp only [h]; exact le_rfl

theorem card_perm (σ : Equiv.Perm (Fin a)) (T : Finset (Fin a)) :
    (Finset.univ.filter fun i => σ i ∈ T).card = T.card :=
  Finset.card_nbij' σ σ.symm (fun i hi => by simpa using hi) (fun i hi => by simpa using hi)
    (fun i _ => by simp) (fun i _ => by simp)

theorem h2a (n : ℕ) (hn : n ≤ a) (hq : (dq (Valued.v : Valuation (Fv v) ℤᵐ⁰) : A) = 0)
    (ρ : Representation A (Gv v a) M) (m : M) (hm : m ∈ Iso ρ (ParahoricUnitGroup Valued.v (b2 a n)) 1) :
    hkR ρ (ParahoricUnitGroup Valued.v fun _ => 0) (ParahoricUnitGroup Valued.v (b2 a n)) 1 1 m =
      ∑ S ∈ Finset.univ.powersetCard n, hkR ρ (IwahoriParahoric a) (IwahoriParahoric a) 1 (pw (πS a n S)) m := by
  set P := ParahoricUnitGroup (Valued.v : Valuation (Fv v) ℤᵐ⁰) (b2 a n)
  set K0 := ParahoricUnitGroup (Valued.v : Valuation (Fv v) ℤᵐ⁰) fun _ : Fin a => 0
  have hIP : IwahoriParahoric (v := v) a ≤ P := IP_le_of_monotone _ (b2_mono n)
  have hIK : IwahoriParahoric (v := v) a ≤ K0 := IP_le_of_monotone _ monotone_const
  rw [heckeOperator_eq_sum_cosetOrbitFinset (finite_parahoric_quotient_inter _ _ 1) hm, Finset.sum_congr rfl fun S _ => iwahoriHecke_eq_sum hIP hq hm (mn_pw_perm _)]
  set s := cosetOrbitFinset K0 P 1
  have hs : ∀ u : Gv v a, u ∈ Iw' (w := Valued.v) a → ∀ z ∈ s, u • z ∈ s :=
    fun u hu z hz => smul_mem_cosetOrbitFinset (finite_parahoric_quotient_inter _ _ _) (hIK hu) hz
  have wmem : ∀ S, ((pw (πS a n S) : Gv v a) : Gv v a ⧸ P) ∈ s := fun S =>
    (mem_cosetOrbitFinset (finite_parahoric_quotient_inter _ _ _) _).2 ⟨_, power_mem_aux.2 fun i => le_rfl, by
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]⟩
  have inj : Set.InjOn (fun S => ((pw (πS a n S) : Gv v a) : Gv v a ⧸ P))
      (Finset.univ.powersetCard n : Finset (Finset (Fin a))) := by
    intro S hS S' hS' e
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hS hS'
    have e' := QuotientGroup.eq.1 e
    rw [← permGL_inv, ← permGL_mul, power_mem_aux] at e'
    ext x
    rw [← πS_spec hn hS.2, ← πS_spec hn hS'.2, ← b2_one, ← b2_one]
    have := perm_blk e' (πS a n S x)
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at this
    rw [this]
  set s0 := (Finset.univ.powersetCard n).image fun S => ((pw (πS a n S) : Gv v a) : Gv v a ⧸ P)
  have key := red_sum (Z := Gv v a ⧸ P) id (fun _ _ => rfl) hIP s s0 hs
    (Finset.image_subset_iff.2 fun S _ => wmem S)
    (fun z hz => by obtain ⟨S, -, rfl⟩ := Finset.mem_image.1 hz; exact ⟨_, mn_pw_perm _, rfl⟩)
    (fun z hz t => by obtain ⟨S, -, rfl⟩ := Finset.mem_image.1 hz; exact dT_smul_coset_eq_of_Df ((mn_pw_perm _).df _) t)
    ?_ A hq (rb ρ P m)
  · simp only [id] at key
    rw [key, Finset.sum_image inj]
    exact Finset.sum_congr rfl fun S _ => by rw [filt_eq s hs (wmem S)]
  · intro z hz hz0
    by_contra hnd
    have hx : ConjDiagonalMemOrder Valued.v (b2 a n) z.out := by
      by_contra h'; exact hnd (by have := dvd_of_not_df h'; rwa [QuotientGroup.out_eq'] at this)
    obtain ⟨k, hk, e⟩ := (mem_cosetOrbitFinset (finite_parahoric_quotient_inter _ _ _) _).1 hz
    rw [MulAction.Quotient.smul_mk, smul_eq_mul] at e
    have h1 : IsMonomialMatrix₃ (1 : Gv v a) := by simpa [permGL_one] using mn_pw_perm (F := Fv v) (a := a) 1
    obtain ⟨σ, -, e2⟩ := ConjDiagonalMemOrder.perm hk h1 (ConjDiagonalMemOrder.of_eq hx (by rw [QuotientGroup.out_eq', ← e]))
    set S := Finset.univ.filter fun i => σ i ∈ lastIndices a n
    have hS : S.card = n := by rw [card_perm, card_lastIndices hn]
    refine hz0 (Finset.mem_image.2 ⟨S, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hS⟩, ?_⟩)
    rw [← e, e2, mul_one, QuotientGroup.eq, ← permGL_inv, ← permGL_mul]
    refine pw_mem_Pb_b2_of_preserves_lastS fun i => ?_
    simp only [Equiv.Perm.mul_apply]
    have := πS_spec hn hS ((πS a n S)⁻¹ i)
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
    rw [this]; simp [S]
end
end TameTaylorWilesSystems.ParahoricHeckeTheory
end
section

open scoped Matrix Classical NumberField
open Matrix IsDedekindDomain MulAction
open scoped WithZero
set_option linter.unusedSimpArgs false
namespace TameTaylorWilesSystems.ParahoricHeckeTheory
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}
  {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]

def tS (ϖ : (Fv v)ˣ) (S : Finset (Fin a)) : Fin a → (Fv v)ˣ := fun i => if i ∈ S then ϖ else 1

theorem diagonalPowerOnSet_eq_diagonalGL (ϖ : (Fv v)ˣ) (S : Finset (Fin a)) : diagonalPowerOnSet ϖ S = dg (tS ϖ S) := by
  ext i j
  simp only [diagonalPowerOnSet, uniformiserDiagonal₂, diagonalGL_val₂, tS]
  by_cases h : i = j
  · subst h; by_cases h' : i ∈ S <;> simp [h']
  · simp [h]

theorem pw_mul_diagonalPowerOnSet (ϖ : (Fv v)ˣ) (σ : Equiv.Perm (Fin a)) (S S' : Finset (Fin a))
    (h : ∀ i, σ i ∈ S' ↔ i ∈ S) : pw σ * diagonalPowerOnSet ϖ S' = diagonalPowerOnSet ϖ S * pw σ := by
  rw [diagonalPowerOnSet_eq_diagonalGL, diagonalPowerOnSet_eq_diagonalGL, permGL_mul_diagonalGL]
  congr 2; ext i; simp [tS, h]

theorem h2b (n : ℕ) (hn : n ≤ a) (hq : (dq (Valued.v : Valuation (Fv v) ℤᵐ⁰) : A) = 0)
    (ϖ : (Fv v)ˣ) (hϖ : Unif ϖ) (j : ℕ) (hj : j ≤ n)
    (ρ : Representation A (Gv v a) M) (m : M) (hm : m ∈ Iso ρ (ParahoricUnitGroup Valued.v (b2 a n)) 1) :
    hkR ρ (ParahoricUnitGroup Valued.v (b2 a n)) (ParahoricUnitGroup Valued.v (b2 a n)) 1 (diagonalPowerOnSet ϖ (lastIndices a j)) m =
      ∑ S ∈ (lastIndices a n).powersetCard j, hkR ρ (IwahoriParahoric a) (IwahoriParahoric a) 1 (diagonalPowerOnSet ϖ S) m := by
  set P := ParahoricUnitGroup (Valued.v : Valuation (Fv v) ℤᵐ⁰) (b2 a n)
  set d := diagonalPowerOnSet ϖ (lastIndices a j)
  have hIP : IwahoriParahoric (v := v) a ≤ P := IP_le_of_monotone _ (b2_mono n)
  have hmn : ∀ S : Finset (Fin a), IsMonomialMatrix₃ (diagonalPowerOnSet ϖ S) := fun S => by rw [diagonalPowerOnSet_eq_diagonalGL]; exact mn_dg_units _
  rw [heckeOperator_eq_sum_cosetOrbitFinset (finite_parahoric_quotient_inter _ _ d) hm, Finset.sum_congr rfl fun S _ => iwahoriHecke_eq_sum hIP hq hm (hmn S)]
  set s := cosetOrbitFinset P P d
  have hs : ∀ u : Gv v a, u ∈ Iw' (w := Valued.v) a → ∀ z ∈ s, u • z ∈ s :=
    fun u hu z hz => smul_mem_cosetOrbitFinset (finite_parahoric_quotient_inter _ _ _) (hIP hu) hz
  have hjn : lastIndices a j ⊆ lastIndices a n := fun i hi => by
    simp only [lastIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
  have hja : j ≤ a := hj.trans hn
  have wmem : ∀ S ∈ (lastIndices a n).powersetCard j, ((diagonalPowerOnSet ϖ S : Gv v a) : Gv v a ⧸ P) ∈ s := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    obtain ⟨σ, hB, hσ⟩ := perm_exists (lastIndices a n) S (lastIndices a j) hS.1 hjn
      (by rw [hS.2, card_lastIndices hja])
    refine (mem_cosetOrbitFinset (finite_parahoric_quotient_inter _ _ _) _).2 ⟨pw σ, pw_mem_Pb_b2_of_preserves_lastS hB, ?_⟩
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, pw_mul_diagonalPowerOnSet ϖ σ S _ hσ, QuotientGroup.eq]
    simpa using (P.inv_mem (pw_mem_Pb_b2_of_preserves_lastS hB))
  have hv : ∀ k : ℤ, Valued.v (((ϖ ^ k : (Fv v)ˣ) : Fv v)) = WithZero.exp (-k) := fun k => by
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hϖ, ← WithZero.exp_zsmul]; congr 1; simp
  have inj : Set.InjOn (fun S => ((diagonalPowerOnSet ϖ S : Gv v a) : Gv v a ⧸ P))
      ((lastIndices a n).powersetCard j : Finset (Finset (Fin a))) := by
    intro S _ S' _ e
    have e' := QuotientGroup.eq.1 e
    rw [diagonalPowerOnSet_eq_diagonalGL, diagonalPowerOnSet_eq_diagonalGL, ← map_inv, ← map_mul, diagonalGL_mem_parahoricUnitGroup_iff] at e'
    ext x
    have := e' x
    simp only [tS, Pi.mul_apply, Pi.inv_apply] at this
    by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ S' <;> simp only [h1, h2, if_true, if_false] at this ⊢
    all_goals
      simp at this
      rw [show Valued.v (ϖ : Fv v) = WithZero.exp (-1) from hϖ] at this
      simp at this
  set s0 := ((lastIndices a n).powersetCard j).image fun S => ((diagonalPowerOnSet ϖ S : Gv v a) : Gv v a ⧸ P)
  have key := red_sum (Z := Gv v a ⧸ P) id (fun _ _ => rfl) hIP s s0 hs
    (Finset.image_subset_iff.2 wmem)
    (fun z hz => by obtain ⟨S, -, rfl⟩ := Finset.mem_image.1 hz; exact ⟨_, hmn S, rfl⟩)
    (fun z hz t => by obtain ⟨S, -, rfl⟩ := Finset.mem_image.1 hz; exact dT_smul_coset_eq_of_Df ((hmn S).df _) t)
    ?_ A hq (rb ρ P m)
  · simp only [id] at key
    rw [key, Finset.sum_image inj]
    exact Finset.sum_congr rfl fun S hS => by rw [filt_eq s hs (wmem S hS)]
  · intro z hz hz0
    by_contra hnd
    have hx : ConjDiagonalMemOrder Valued.v (b2 a n) z.out := by
      by_contra h'; exact hnd (by have := dvd_of_not_df h'; rwa [QuotientGroup.out_eq'] at this)
    obtain ⟨p, hp, e⟩ := (mem_cosetOrbitFinset (finite_parahoric_quotient_inter _ _ _) _).1 hz
    rw [MulAction.Quotient.smul_mk, smul_eq_mul] at e
    obtain ⟨σ, hσb, e2⟩ := ConjDiagonalMemOrder.perm hp (hmn _) (ConjDiagonalMemOrder.of_eq hx (by rw [QuotientGroup.out_eq', ← e]))
    set S := Finset.univ.filter fun i => σ i ∈ lastIndices a j
    have hSn : S ⊆ lastIndices a n := fun i hi => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [← b2_one, ← perm_blk hσb i, b2_one]; exact hjn hi
    have hS : S.card = j := by rw [card_perm, card_lastIndices hja]
    refine hz0 (Finset.mem_image.2 ⟨S, Finset.mem_powersetCard.2 ⟨hSn, hS⟩, ?_⟩)
    rw [← e, e2, pw_mul_diagonalPowerOnSet ϖ σ S _ (fun i => by simp [S]), QuotientGroup.eq]
    have := (ParahoricUnitGroup Valued.v (b2 a n)).inv_mem (power_mem_aux.2 hσb : (pw σ : Gv v a) ∈ ParahoricUnitGroup Valued.v (b2 a n))
    simpa [mul_assoc] using this
end
end TameTaylorWilesSystems.ParahoricHeckeTheory
end
section

open scoped Matrix Classical NumberField
open Matrix IsDedekindDomain MulAction
open scoped WithZero
namespace TameTaylorWilesSystems.ParahoricHeckeTheory
noncomputable section

theorem h2 : T.H2 := by
  intro K _ _ v a n A M _ _ _ ρ ϖ hq hn hϖ
  have hq' := dq_cast_eq_zero_of_absNorm_eq_one (v := v) A hq
  simp only [Kx, IwahoriSubgroup₃, par_eq]
  refine ⟨⟨fun S => pw (πS a n S), fun S hS => ⟨πS a n S, rfl, ?_⟩, ?_,
    fun m hm => h2a n hn hq' ρ m hm⟩, fun j hj m hm => h2b n hn hq' ϖ hϖ j hj ρ m hm⟩
  · ext y
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (πS_spec hn hS x).2 hx
    · intro hy
      refine ⟨(πS a n S).symm y, (πS_spec hn hS _).1 (by simpa using hy), by simp⟩
  · simp [πS, permGL_one]
end
end TameTaylorWilesSystems.ParahoricHeckeTheory
end
section

open scoped Matrix Classical NumberField
open Matrix IsDedekindDomain MulAction
open scoped WithZero
set_option linter.unusedSimpArgs false
namespace TameTaylorWilesSystems.ParahoricHeckeTheory
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}
  {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]

theorem hkR_trivial_of_IP {b : Fin a → ℕ} (hIP : IwahoriParahoric (v := v) a ≤ ParahoricUnitGroup Valued.v b)
    (hq : (dq (Valued.v : Valuation (Fv v) ℤᵐ⁰) : A) = 0)
    {ρ : Representation A (Gv v a) M} {m : M} (hm : m ∈ Iso ρ (ParahoricUnitGroup Valued.v b) 1) {w : Gv v a}
    (hw : IsMonomialMatrix₃ w) (hwP : w ∈ ParahoricUnitGroup Valued.v b) : hkR ρ (IwahoriParahoric a) (IwahoriParahoric a) 1 w m = m := by
  rw [iwahoriHecke_eq_sum hIP hq hm hw]
  have e : cosetOrbitFinset (IwahoriParahoric a) (ParahoricUnitGroup Valued.v b) w = {((1 : Gv v a) : Gv v a ⧸ ParahoricUnitGroup Valued.v b)} := by
    ext x
    rw [mem_cosetOrbitFinset (finite_parahoric_quotient_inter _ _ _), Finset.mem_singleton]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
      simpa using (ParahoricUnitGroup Valued.v b).inv_mem ((ParahoricUnitGroup Valued.v b).mul_mem (hIP hu) hwP)
    · rintro rfl
      refine ⟨1, one_mem _, ?_⟩
      rw [one_smul, QuotientGroup.eq]; simpa using hwP
  rw [e, Finset.sum_singleton, rb_coset_eq_apply hm, map_one, Module.End.one_apply]

theorem iwahoriHecke_mem_invariants {ρ : Representation A (Gv v a) M} (g : Gv v a) {m : M} (hm : m ∈ Iso ρ (IwahoriParahoric a) 1) :
    hkR ρ (IwahoriParahoric a) (IwahoriParahoric a) 1 g m ∈ Iso ρ (IwahoriParahoric a) 1 := by
  rw [heckeOperator_eq_sum_cosetOrbitFinset (finite_parahoric_quotient_inter _ _ _) hm]; exact orb_inv (finite_parahoric_quotient_inter _ _ _) hm

variable (ρ : Representation A (Gv v a) M)
def InvariantsHeckeOperator (g : Gv v a) : Module.End A (Iso ρ (IwahoriParahoric a) 1) :=
  (hkR ρ (IwahoriParahoric a) (IwahoriParahoric a) 1 g).restrict fun _ hm => iwahoriHecke_mem_invariants g hm

theorem Tn_apply_eq_hkR (g : Gv v a) (m : Iso ρ (IwahoriParahoric a) 1) : (InvariantsHeckeOperator ρ g m : M) = hkR ρ (IwahoriParahoric a) (IwahoriParahoric a) 1 g m := rfl

variable {ρ}
theorem Tn_mul_Tn_of_Mn (hab : (Ideal.absNorm v.asIdeal : A) = 1) {g g' : Gv v a} (hg : IsMonomialMatrix₃ g) (hg' : IsMonomialMatrix₃ g') :
    InvariantsHeckeOperator ρ g * InvariantsHeckeOperator ρ g' = InvariantsHeckeOperator ρ (g * g') := by
  ext m
  have hm : (m : M) ∈ Iso ρ (IwahoriSubgroup₃ v a) 1 := by rw [IwahoriSubgroup₃, par_eq]; exact m.2
  have := h1 K v a A M ρ hab g g' hg hg' m hm
  simp only [IwahoriSubgroup₃, par_eq] at this
  exact this

theorem Tn_one_eq_one (hab : (Ideal.absNorm v.asIdeal : A) = 1) : InvariantsHeckeOperator ρ (1 : Gv v a) = 1 := by
  ext m
  exact hkR_trivial_of_IP le_rfl (dq_cast_eq_zero_of_absNorm_eq_one A hab) m.2 (by simpa [permGL_one] using mn_pw_perm (F := Fv v) (a := a) 1)
    (one_mem _)

theorem diagonalPowerOnSet_empty (ϖ : (Fv v)ˣ) : diagonalPowerOnSet ϖ (∅ : Finset (Fin a)) = 1 := by
  rw [diagonalPowerOnSet_eq_diagonalGL]
  have : tS ϖ (∅ : Finset (Fin a)) = 1 := funext fun i => by simp [tS]
  rw [this, map_one]

theorem diagonalPowerOnSet_insert (ϖ : (Fv v)ˣ) {i : Fin a} {S : Finset (Fin a)} (hi : i ∉ S) :
    diagonalPowerOnSet ϖ (insert i S) = diagonalPowerOnSet ϖ {i} * diagonalPowerOnSet ϖ S := by
  rw [diagonalPowerOnSet_eq_diagonalGL, diagonalPowerOnSet_eq_diagonalGL, diagonalPowerOnSet_eq_diagonalGL, ← map_mul]
  congr 1; ext j
  simp only [tS, Finset.mem_insert, Finset.mem_singleton, Pi.mul_apply]
  by_cases h : j = i
  · subst h; simp [hi]
  · simp [h]

theorem diagonalPowerOnSet_comm₂ (ϖ : (Fv v)ˣ) (S S' : Finset (Fin a)) : diagonalPowerOnSet ϖ S * diagonalPowerOnSet ϖ S' = diagonalPowerOnSet ϖ S' * diagonalPowerOnSet ϖ S := by
  rw [diagonalPowerOnSet_eq_diagonalGL, diagonalPowerOnSet_eq_diagonalGL, ← map_mul, ← map_mul, mul_comm]

theorem isMonomialMatrix_diagonalPowerOnSet (ϖ : (Fv v)ˣ) (S : Finset (Fin a)) : IsMonomialMatrix₃ (diagonalPowerOnSet ϖ S) := by rw [diagonalPowerOnSet_eq_diagonalGL]; exact mn_dg_units _
end
end TameTaylorWilesSystems.ParahoricHeckeTheory
end
section

open scoped Matrix Classical NumberField
open Matrix IsDedekindDomain MulAction
open scoped WithZero IsMulCommutative
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace TameTaylorWilesSystems.ParahoricHeckeTheory
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}
  {k M : Type} [Field k] [AddCommGroup M] [Module k M]

variable (ρ : Representation k (Gv v a) M) (ϖ : (Fv v)ˣ)
def θN (i : Fin a) : Module.End k (Iso ρ (IwahoriParahoric a) 1) := InvariantsHeckeOperator ρ (diagonalPowerOnSet ϖ {i})
def IwahoriThetaSubalgebra : Subalgebra k (Module.End k (Iso ρ (IwahoriParahoric a) 1)) := Algebra.adjoin k (Set.range (θN ρ ϖ))
def tB (i : Fin a) : IwahoriThetaSubalgebra ρ ϖ := ⟨θN ρ ϖ i, Algebra.subset_adjoin ⟨i, rfl⟩⟩

variable {ρ ϖ}
theorem isMulCommutative_Bs (hab : (Ideal.absNorm v.asIdeal : k) = 1) : IsMulCommutative (IwahoriThetaSubalgebra ρ ϖ) :=
  Algebra.isMulCommutative_adjoin k (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    simp only [θN, Commute, SemiconjBy]
    rw [Tn_mul_Tn_of_Mn hab (isMonomialMatrix_diagonalPowerOnSet _ _) (isMonomialMatrix_diagonalPowerOnSet _ _), Tn_mul_Tn_of_Mn hab (isMonomialMatrix_diagonalPowerOnSet _ _) (isMonomialMatrix_diagonalPowerOnSet _ _), diagonalPowerOnSet_comm₂])

theorem hprod (hab : (Ideal.absNorm v.asIdeal : k) = 1) [IsMulCommutative (IwahoriThetaSubalgebra ρ ϖ)]
    (S : Finset (Fin a)) : ((∏ i ∈ S, tB ρ ϖ i : IwahoriThetaSubalgebra ρ ϖ) : Module.End k (Iso ρ (IwahoriParahoric a) 1)) =
      InvariantsHeckeOperator ρ (diagonalPowerOnSet ϖ S) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty, diagonalPowerOnSet_empty, Tn_one_eq_one hab]; rfl
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Subalgebra.coe_mul, ih, diagonalPowerOnSet_insert ϖ hi,
      ← Tn_mul_Tn_of_Mn hab (isMonomialMatrix_diagonalPowerOnSet _ _) (isMonomialMatrix_diagonalPowerOnSet _ _)]
    rfl

theorem hes (hab : (Ideal.absNorm v.asIdeal : k) = 1) [IsMulCommutative (IwahoriThetaSubalgebra ρ ϖ)]
    (L : Finset (Fin a)) (j : ℕ) :
    (((L.val.map (tB ρ ϖ)).esymm j : IwahoriThetaSubalgebra ρ ϖ) : Module.End k (Iso ρ (IwahoriParahoric a) 1)) =
      ∑ S ∈ L.powersetCard j, InvariantsHeckeOperator ρ (diagonalPowerOnSet ϖ S) := by
  rw [Finset.esymm_map_val, AddSubmonoidClass.coe_finset_sum]
  exact Finset.sum_congr rfl fun S _ => hprod hab S

theorem restrict_pow {f : Module.End k M} {p : Submodule k M} (h : ∀ m ∈ p, f m ∈ p) (D : ℕ)
    (m : p) : (((f.restrict h) ^ D) m : M) = (f ^ D) m := by
  induction D generalizing m with
  | zero => rfl
  | succ D ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]; rfl
end
end TameTaylorWilesSystems.ParahoricHeckeTheory
end
section

open scoped Matrix Classical NumberField
open Matrix IsDedekindDomain MulAction
open scoped WithZero IsMulCommutative
set_option linter.unusedSimpArgs false
namespace TameTaylorWilesSystems.ParahoricHeckeTheory
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}
  {k M : Type} [Field k] [AddCommGroup M] [Module k M]
  {ρ : Representation k (Gv v a) M} {ϖ : (Fv v)ˣ}

theorem coe_VL_eq_sum_Tn_sub (hab : (Ideal.absNorm v.asIdeal : k) = 1) [IsMulCommutative (IwahoriThetaSubalgebra ρ ϖ)] (c : ℕ → k)
    (x : k) (n : ℕ) (L : Finset (Fin a)) :
    ((ElementarySymmetricCombination (tB ρ ϖ) c x n L : IwahoriThetaSubalgebra ρ ϖ) : Module.End k (Iso ρ (IwahoriParahoric a) 1)) =
      ∑ j ∈ Finset.range (n + 1), c j • ∑ S ∈ L.powersetCard j, InvariantsHeckeOperator ρ (diagonalPowerOnSet ϖ S) - x • 1 := by
  simp only [ElementarySymmetricCombination, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  simp [hes hab]

theorem hconj (hab : (Ideal.absNorm v.asIdeal : k) = 1) [IsMulCommutative (IwahoriThetaSubalgebra ρ ϖ)] (c : ℕ → k)
    (x : k) {n : ℕ} (hn : n ≤ a) {L : Finset (Fin a)} (hL : L.card = n) :
    InvariantsHeckeOperator ρ (pw (πS a n L)) * ((ElementarySymmetricCombination (tB ρ ϖ) c x n (lastIndices a n) : IwahoriThetaSubalgebra ρ ϖ) : Module.End k _) =
      ((ElementarySymmetricCombination (tB ρ ϖ) c x n L : IwahoriThetaSubalgebra ρ ϖ) : Module.End k _) * InvariantsHeckeOperator ρ (pw (πS a n L)) := by
  set π := πS a n L
  rw [coe_VL_eq_sum_Tn_sub hab, coe_VL_eq_sum_Tn_sub hab, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, mul_one, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_nbij' (fun S' => Finset.univ.filter fun i => π i ∈ S') (fun S => S.map π.toEmbedding)
    (fun S' hS' => ?_) (fun S hS => ?_) (fun S' _ => ?_) (fun S _ => ?_) (fun S' _ => ?_)
  · simp only [Finset.mem_coe, Finset.mem_powersetCard] at hS' ⊢
    refine ⟨fun i hi => ?_, by rw [card_perm, hS'.2]⟩
    rw [← πS_spec hn hL]; exact hS'.1 (Finset.mem_filter.1 hi).2
  · simp only [Finset.mem_coe, Finset.mem_powersetCard] at hS ⊢
    refine ⟨fun y hy => ?_, by rw [Finset.card_map, hS.2]⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hy
    exact (πS_spec hn hL i).2 (hS.1 hi)
  · ext y; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨i, hi, e⟩ => e ▸ hi, fun hy => ⟨π.symm y, by simpa using hy, by simp⟩⟩
  · ext i; simp [Finset.mem_map' π.toEmbedding]
  · rw [Tn_mul_Tn_of_Mn hab (mn_pw_perm _) (isMonomialMatrix_diagonalPowerOnSet _ _), Tn_mul_Tn_of_Mn hab (isMonomialMatrix_diagonalPowerOnSet _ _) (mn_pw_perm _),
      pw_mul_diagonalPowerOnSet ϖ π (Finset.univ.filter fun i => π i ∈ S') S' fun i => by simp]
end
end TameTaylorWilesSystems.ParahoricHeckeTheory
end
section

open scoped Matrix Classical NumberField
open Matrix IsDedekindDomain MulAction
open scoped WithZero IsMulCommutative
set_option linter.unusedSimpArgs false
namespace TameTaylorWilesSystems.ParahoricHeckeTheory
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}
  {k M : Type} [Field k] [AddCommGroup M] [Module k M]
  {ρ : Representation k (Gv v a) M} {ϖ : (Fv v)ˣ}

theorem sum_iwahoriHecke_sub_mem_invariants (j : ℕ) (e : k) (L : Finset (Fin a)) :
    ∀ m ∈ Iso ρ (IwahoriParahoric a) 1, (∑ S ∈ L.powersetCard j, hkR ρ (IwahoriParahoric a) (IwahoriParahoric a) 1 (diagonalPowerOnSet ϖ S) - e • 1) m ∈
      Iso ρ (IwahoriParahoric a) 1 := fun m hm => by
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    Module.End.one_apply]
  exact sub_mem (Submodule.sum_mem _ fun S _ => iwahoriHecke_mem_invariants _ hm) (Submodule.smul_mem _ _ hm)

theorem esymm_restrict (hab : (Ideal.absNorm v.asIdeal : k) = 1) [IsMulCommutative (IwahoriThetaSubalgebra ρ ϖ)]
    (j : ℕ) (e : k) (L : Finset (Fin a)) :
    (((L.val.map (tB ρ ϖ)).esymm j - algebraMap k (IwahoriThetaSubalgebra ρ ϖ) e : IwahoriThetaSubalgebra ρ ϖ) : Module.End k _) =
      (∑ S ∈ L.powersetCard j, hkR ρ (IwahoriParahoric a) (IwahoriParahoric a) 1 (diagonalPowerOnSet ϖ S) - e • 1).restrict (sum_iwahoriHecke_sub_mem_invariants j e L) := by
  ext m
  rw [AddSubgroupClass.coe_sub, LinearMap.sub_apply, hes hab, Subalgebra.coe_algebraMap,
    Algebra.algebraMap_eq_smul_one]
  simp [Tn_apply_eq_hkR, LinearMap.restrict_apply]

theorem isNilpotent_esymm_sub_algebraMap (hab : (Ideal.absNorm v.asIdeal : k) = 1) [IsMulCommutative (IwahoriThetaSubalgebra ρ ϖ)] (β : Multiset k)
    (hnil : ∀ j ≤ a, ∃ D : ℕ, ∀ m ∈ Iso ρ (IwahoriParahoric a) 1, ((∑ S ∈ Finset.univ.powersetCard j,
      hkR ρ (IwahoriParahoric a) (IwahoriParahoric a) 1 (diagonalPowerOnSet ϖ S) - β.esymm j • 1 : Module.End k M) ^ D) m = 0) :
    ∀ j ≤ a, IsNilpotent ((Finset.univ.val.map (tB ρ ϖ)).esymm j -
      algebraMap k (IwahoriThetaSubalgebra ρ ϖ) (β.esymm j)) := by
  intro j hj
  obtain ⟨D, hD⟩ := hnil j hj
  refine ⟨D, Subtype.val_injective ?_⟩
  rw [SubmonoidClass.coe_pow, esymm_restrict hab, ZeroMemClass.coe_zero]
  ext m
  rw [restrict_pow, hD m m.2]; rfl

theorem hkR_mem_Iso_Pb {b : Fin a → ℕ} (g : Gv v a) {y : M} (hy : y ∈ Iso ρ (ParahoricUnitGroup Valued.v b) 1) :
    hkR ρ (ParahoricUnitGroup Valued.v b) (ParahoricUnitGroup Valued.v b) 1 g y ∈ Iso ρ (ParahoricUnitGroup Valued.v b) 1 := by
  rw [heckeOperator_eq_sum_cosetOrbitFinset (finite_parahoric_quotient_inter _ _ _) hy]; exact orb_inv (finite_parahoric_quotient_inter _ _ _) hy

theorem hrel (hab : (Ideal.absNorm v.asIdeal : k) = 1) [IsMulCommutative (IwahoriThetaSubalgebra ρ ϖ)] {n : ℕ}
    (hn : n ≤ a) (hϖ : Unif ϖ) (c : ℕ → k) (x : k) {y : M} (hy : y ∈ Iso ρ (ParahoricUnitGroup Valued.v (b2 a n)) 1)
    (hyN : y ∈ Iso ρ (IwahoriParahoric a) 1) :
    (∑ j ∈ Finset.range (n + 1), c j • hkR ρ (ParahoricUnitGroup Valued.v (b2 a n)) (ParahoricUnitGroup Valued.v (b2 a n)) 1
      (diagonalPowerOnSet ϖ (lastIndices a j)) - x • 1) y =
      (((ElementarySymmetricCombination (tB ρ ϖ) c x n (lastIndices a n) : IwahoriThetaSubalgebra ρ ϖ) : Module.End k (Iso ρ (IwahoriParahoric a) 1)) ⟨y, hyN⟩ : M) := by
  rw [coe_VL_eq_sum_Tn_sub hab]
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    Module.End.one_apply, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h2b n hn (dq_cast_eq_zero_of_absNorm_eq_one k hab) ϖ hϖ j (by simpa [Nat.lt_succ_iff] using hj) ρ y hy]
  simp [Tn_apply_eq_hkR]
theorem M4B [IsMulCommutative (IwahoriThetaSubalgebra ρ ϖ)] {ι' : Type} (Ls : Finset ι') (V : ι' → IwahoriThetaSubalgebra ρ ϖ)
    (hP : IsNilpotent (∏ L ∈ Ls, V L)) (D : ℕ) (hD : 1 ≤ D)
    (hfit : ∀ L ∈ Ls, IsCompl (LinearMap.ker ((IwahoriThetaSubalgebra ρ ϖ).val (V L) ^ D)) (LinearMap.range ((IwahoriThetaSubalgebra ρ ϖ).val (V L) ^ D)))
    (m : Iso ρ (IwahoriParahoric a) 1) (hm : ∀ L ∈ Ls, m ∈ LinearMap.range ((IwahoriThetaSubalgebra ρ ϖ).val (V L) ^ D)) : m = 0 :=
  M4 (IwahoriThetaSubalgebra ρ ϖ).val Ls V hP D hD (fun L => (IwahoriThetaSubalgebra ρ ϖ).val (V L)) (fun L => rfl) hfit m hm
end
end TameTaylorWilesSystems.ParahoricHeckeTheory
end
section

open scoped Matrix Classical NumberField
open Matrix IsDedekindDomain MulAction Filter
open scoped WithZero IsMulCommutative
set_option linter.unusedSimpArgs false
namespace TameTaylorWilesSystems.ParahoricHeckeTheory
noncomputable section

theorem tw : T.TaylorWilesLevelResidual := by
  intro K _ _ v a n k M _ _ _ ρ ϖ β α c θ V x hab hϖ hβ hα hfd hθ hnil hV hx hsep
  have hna : n ≤ a := by rw [← hα, ← hβ]; exact Multiset.count_le_card α β
  have hq := dq_cast_eq_zero_of_absNorm_eq_one (v := v) k hab
  haveI := hfd
  have eI : Iso ρ (IwahoriParahoric (v := v) a) 1 ≤ Iso ρ (IwahoriSubgroup₃ v a) 1 := by rw [IwahoriSubgroup₃, par_eq]
  haveI : FiniteDimensional k (Iso ρ (IwahoriParahoric (v := v) a) 1) := Submodule.finiteDimensional_of_le eI
  simp only [Kx, IwahoriSubgroup₃, par_eq] at hθ hnil hV ⊢
  haveI := isMulCommutative_Bs (ρ := ρ) (ϖ := ϖ) hab
  set P := ParahoricUnitGroup (Valued.v : Valuation (Fv v) ℤᵐ⁰) (b2 a n) with hPdef
  set K0 := ParahoricUnitGroup (Valued.v : Valuation (Fv v) ℤᵐ⁰) fun _ : Fin a => 0 with hK0def
  set ι := (IwahoriThetaSubalgebra ρ ϖ).val
  set t := tB ρ ϖ
  set last := lastIndices a n
  have hlast : last.card = n := card_lastIndices hna
  have hE := isNilpotent_esymm_sub_algebraMap hab β hnil
  have hA1 := A1 t β hβ hE α n hα c x hx hsep last hlast
  have hA2 := A2 t β hβ hE α n hα c x hx hsep
  have hA3 := A3 t β hβ hE α n hα c x hx hsep
  have hIP : IwahoriParahoric (v := v) a ≤ P := IP_le_of_monotone _ (b2_mono n)
  have hIK : IwahoriParahoric (v := v) a ≤ K0 := IP_le_of_monotone _ monotone_const
  have hPK : P ≤ K0 := Pb_le_Pb_of_lt_imp_lt fun i j h => absurd h (lt_irrefl 0)
  have hPN : Iso ρ P 1 ≤ Iso ρ (IwahoriParahoric a) 1 := fun y hy => iso_iff.2 fun u hu => iso_iff.1 hy u (hIP hu)
  have hKP : Iso ρ K0 1 ≤ Iso ρ P 1 := fun y hy => iso_iff.2 fun u hu => iso_iff.1 hy u (hPK hu)
  haveI : FiniteDimensional k (Iso ρ P 1) := Submodule.finiteDimensional_of_le hPN
  have hVP : ∀ y ∈ Iso ρ P 1, (V - x • 1) y ∈ Iso ρ P 1 := fun y hy => by
    rw [hV]
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.one_apply]
    exact sub_mem (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hkR_mem_Iso_Pb _ hy))
      (Submodule.smul_mem _ _ hy)
  set VP := (V - x • 1).restrict hVP
  have hrelD : ∀ D y (hy : y ∈ Iso ρ P 1), ((V - x • 1) ^ D) y =
      ((ι (ElementarySymmetricCombination t c x n last) ^ D) ⟨y, hPN hy⟩ : M) := by
    intro D
    induction D with
    | zero => intro y hy; rfl
    | succ D ih =>
      intro y hy
      rw [pow_succ, Module.End.mul_apply, ih _ (hVP y hy), pow_succ, Module.End.mul_apply]
      congr 2
      exact Subtype.ext (by show (V - x • 1) y = _; rw [hV]; exact hrel hab hna hϖ c x hy (hPN hy))
  have hTw : ∀ L : Finset (Fin a), ∀ m (hm : m ∈ Iso ρ K0 1),
      InvariantsHeckeOperator ρ (pw (πS a n L)) ⟨m, hPN (hKP hm)⟩ = ⟨m, hPN (hKP hm)⟩ := fun L m hm =>
    Subtype.ext (hkR_trivial_of_IP hIK hq hm (mn_pw_perm _) (power_mem_aux.2 fun _ => le_rfl))
  have hsemi : ∀ L : Finset (Fin a), L.card = n → ∀ D,
      InvariantsHeckeOperator ρ (pw (πS a n L)) * ι (ElementarySymmetricCombination t c x n last) ^ D = ι (ElementarySymmetricCombination t c x n L) ^ D * InvariantsHeckeOperator ρ (pw (πS a n L)) :=
    fun L hL D => (SemiconjBy.pow_right (hconj hab c x hna hL) D : _)
  have ev := (eventually_fitting_isCompl (ι (ElementarySymmetricCombination t c x n last))).and ((eventually_fitting_isCompl VP).and
    (((Filter.eventually_all_finset last).2 fun i hi => M2 ι (hA1 i hi)).and
    (((Filter.eventually_all_finset (Finset.univ.powersetCard n)).2
      fun L _ => eventually_fitting_isCompl (ι (ElementarySymmetricCombination t c x n L))).and (eventually_ge_atTop 1))))
  obtain ⟨D₀, hD₀⟩ := Filter.eventually_atTop.1 ev
  refine ⟨D₀, fun D hD => ?_⟩
  obtain ⟨F1, F2, F3, F4, F5⟩ := hD₀ D hD
  have hmemL : ∀ L ∈ (Finset.univ : Finset (Fin a)).powersetCard n, L.card = n := fun L hL =>
    (Finset.mem_powersetCard.1 hL).2
  refine ⟨fun m hm ⟨y, hy, hmy⟩ => ?_, fun y hy hy0 => ⟨?_, fun i hi => ?_⟩⟩
  · have hmN : (⟨m, hPN (hKP hm)⟩ : Iso ρ (IwahoriParahoric a) 1) = (ι (ElementarySymmetricCombination t c x n last) ^ D) ⟨y, hPN hy⟩ :=
      Subtype.ext (hmy.trans (hrelD D y hy))
    have F4' : ∀ L ∈ (Finset.univ : Finset (Fin a)).powersetCard n, IsCompl
        (LinearMap.ker (ι (ElementarySymmetricCombination t c x n L) ^ D)) (LinearMap.range (ι (ElementarySymmetricCombination t c x n L) ^ D)) :=
      fun L hL => F4 L hL
    have hr : ∀ L ∈ (Finset.univ : Finset (Fin a)).powersetCard n,
        (⟨m, hPN (hKP hm)⟩ : Iso ρ (IwahoriParahoric a) 1) ∈ LinearMap.range (ι (ElementarySymmetricCombination t c x n L) ^ D) := by
      intro L hL
      refine ⟨InvariantsHeckeOperator ρ (pw (πS a n L)) ⟨y, hPN hy⟩, ?_⟩
      calc (ι (ElementarySymmetricCombination t c x n L) ^ D) (InvariantsHeckeOperator ρ (pw (πS a n L)) ⟨y, hPN hy⟩)
          = (ι (ElementarySymmetricCombination t c x n L) ^ D * InvariantsHeckeOperator ρ (pw (πS a n L))) ⟨y, hPN hy⟩ := rfl
        _ = (InvariantsHeckeOperator ρ (pw (πS a n L)) * ι (ElementarySymmetricCombination t c x n last) ^ D) ⟨y, hPN hy⟩ :=
          congrArg (fun f : Module.End k (Iso ρ (IwahoriParahoric a) 1) => f ⟨y, hPN hy⟩) (hsemi L (hmemL L hL) D).symm
        _ = InvariantsHeckeOperator ρ (pw (πS a n L)) ((ι (ElementarySymmetricCombination t c x n last) ^ D) ⟨y, hPN hy⟩) := rfl
        _ = InvariantsHeckeOperator ρ (pw (πS a n L)) ⟨m, hPN (hKP hm)⟩ := congrArg _ hmN.symm
        _ = ⟨m, hPN (hKP hm)⟩ := hTw L m hm
    exact congrArg Subtype.val
      (M4B ((Finset.univ : Finset (Fin a)).powersetCard n) (ElementarySymmetricCombination t c x n) hA3 D F5 F4' _ hr)
  · have h0 : (ι (ElementarySymmetricCombination t c x n last) ^ D) ⟨y, hPN hy⟩ = 0 := Subtype.ext (by rw [← hrelD D y hy]; exact hy0)
    have hTr := h2a n hna hq ρ y hy
    have hlm : last ∈ (Finset.univ : Finset (Fin a)).powersetCard n :=
      Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hlast⟩
    set Z : Iso ρ (IwahoriParahoric a) 1 := ∑ S ∈ (Finset.univ.powersetCard n).erase last,
      InvariantsHeckeOperator ρ (pw (πS a n S)) ⟨y, hPN hy⟩
    have h1y : hkR ρ (IwahoriParahoric a) (IwahoriParahoric a) 1 (pw (πS a n last)) y = y := by
      rw [show πS a n last = 1 by simp [πS, last], permGL_one]
      exact hkR_trivial_of_IP le_rfl hq (hPN hy) (by simpa [permGL_one] using mn_pw_perm (F := Fv v) (a := a) 1) (one_mem _)
    have hz : hkR ρ K0 P 1 1 y - y = (Z : M) := by
      rw [hTr, ← Finset.add_sum_erase _ _ hlm, h1y, add_sub_cancel_left]
      simp [Z, Tn_apply_eq_hkR]
    have hzP : hkR ρ K0 P 1 1 y - y ∈ Iso ρ P 1 :=
      sub_mem (hKP (by rw [heckeOperator_eq_sum_cosetOrbitFinset (finite_parahoric_quotient_inter _ _ 1) hy]; exact orb_inv (finite_parahoric_quotient_inter _ _ _) hy)) hy
    have hZr : Z ∈ LinearMap.range (ι (ElementarySymmetricCombination t c x n last) ^ D) := Submodule.sum_mem _ fun S hS => by
      obtain ⟨hne, hS'⟩ := Finset.mem_erase.1 hS
      apply M3 ι (hA2 last S hlast (hmemL S hS') (Ne.symm hne)) D
      rw [← Module.End.mul_apply, ← hsemi S (hmemL S hS') D, Module.End.mul_apply, h0, map_zero]
    have hmem : (⟨_, hzP⟩ : Iso ρ P 1) ∈ LinearMap.ker (VP ^ D) ⊔ LinearMap.range (VP ^ D) := by
      rw [F2.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨z1, hz1, z2, hz2, hsum⟩ := Submodule.mem_sup.1 hmem
    obtain ⟨y2, hy2⟩ := LinearMap.mem_range.1 hz2
    have hz2M : (z2 : M) = ((V - x • 1) ^ D) y2 := by rw [← hy2, restrict_pow]
    have hz1N : (⟨z1, hPN z1.2⟩ : Iso ρ (IwahoriParahoric a) 1) = 0 := by
      refine Submodule.disjoint_def.1 F1.disjoint _ ?_ ?_
      · have hk : (VP ^ D) z1 = 0 := LinearMap.mem_ker.1 hz1
        have hk' : ((V - x • 1) ^ D) (z1 : M) = 0 := (restrict_pow hVP D z1).symm.trans (congrArg Subtype.val hk)
        exact LinearMap.mem_ker.2 (Subtype.ext ((hrelD D z1 z1.2).symm.trans hk'))
      · have hs : (z1 : M) + z2 = hkR ρ K0 P 1 1 y - y := congrArg Subtype.val hsum
        have e1 : (z1 : M) = (Z : M) - ((ι (ElementarySymmetricCombination t c x n last) ^ D) ⟨y2, hPN y2.2⟩ : M) := by
          rw [← hz, ← hrelD D y2 y2.2, ← hz2M]; exact eq_sub_of_add_eq hs
        have e : (⟨z1, hPN z1.2⟩ : Iso ρ (IwahoriParahoric a) 1) = Z - (ι (ElementarySymmetricCombination t c x n last) ^ D) ⟨y2, hPN y2.2⟩ :=
          Subtype.ext e1
        rw [e]; exact sub_mem hZr (LinearMap.mem_range_self _ _)
    have hz1 : (z1 : M) = 0 := congrArg Subtype.val hz1N
    have hs : (z1 : M) + z2 = hkR ρ K0 P 1 1 y - y := congrArg Subtype.val hsum
    exact ⟨y2, y2.2, hs.symm.trans ((congrArg (· + (z2 : M)) hz1).trans ((zero_add _).trans hz2M))⟩
  · have h0 : (ι (ElementarySymmetricCombination t c x n last) ^ D) ⟨y, hPN hy⟩ = 0 := Subtype.ext (by rw [← hrelD D y hy]; exact hy0)
    have h3 := F3 i hi ⟨y, hPN hy⟩ h0
    have hθN : ∀ m ∈ Iso ρ (IwahoriParahoric a) 1, (θ i - α • 1) m ∈ Iso ρ (IwahoriParahoric a) 1 := fun m hm => by
      rw [hθ]; exact sub_mem (iwahoriHecke_mem_invariants _ hm) (Submodule.smul_mem _ _ hm)
    have e : ι (t i - algebraMap k (IwahoriThetaSubalgebra ρ ϖ) α) = (θ i - α • 1).restrict hθN := by
      ext m
      simp [ι, t, tB, θN, Tn_apply_eq_hkR, hθ, Algebra.algebraMap_eq_smul_one]
    rw [e] at h3
    have := congrArg Subtype.val h3
    rw [restrict_pow] at this
    exact this
end
end TameTaylorWilesSystems.ParahoricHeckeTheory
end
section

namespace TameTaylorWilesSystems

theorem finIdx : T.FinIdx := ParahoricHeckeTheory.finIdx
theorem h1 : T.H1 := ParahoricHeckeTheory.h1
theorem h2 : T.H2 := ParahoricHeckeTheory.h2
theorem tW : T.TaylorWilesLevelResidual := ParahoricHeckeTheory.tw

end TameTaylorWilesSystems
end
