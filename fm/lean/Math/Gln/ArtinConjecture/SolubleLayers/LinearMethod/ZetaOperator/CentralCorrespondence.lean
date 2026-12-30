import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.CohomologyClasses
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Adeles
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.WeightRepresentationProperties
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op.BoundaryVectorOperator
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂)
open Z.K (cob)
open Loc AdelicRules
local notation "sc" => GeneralLinearGroup.scalar
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}
  {K : IntermediateField ℚ Qb} [NumberField K] [Algebra k K] {P I : Type} [Fintype P] [DecidableEq P] [Fintype I] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {N : ℕ} (X : Frame Q K 𝒦) {𝒱 : Weight N} {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} (ϰ : U →* ℂ_[p]ˣ)

theorem exact_lin {δ : Type} [Fintype δ] [DecidableEq δ] {L : Level K N ℂ_[p] δ} {η : I → AdelicCochain K N ℂ_[p] δ} (c : I → ℂ_[p])
    (h : ∀ i, Exact L.IsCo (η i)) : Exact L.IsCo (∑ i, c i • η i) := by
  choose θ a b using h
  refine ⟨fun t => ∑ i, c i • θ i t, ⟨by simp [(a _).nil], by simp [(a _).left], fun u s g => by simp [(a _).right, sum_vecMul, smul_vecMul]⟩,
    funext fun s => ?_⟩
  rw [Z.K.cob_sum]; simp [Z.K.cob_smul, b]

theorem nebentypusIndicator_coe (u : U) : nebentypusIndicator U ϰ u = (ϰ u : ℂ_[p])⁻¹ := (Subtype.val_injective.extend_apply ..).trans (by simp)
theorem nebentypusIndicator_eq_zero_off_subgroup {x} (h : x ∉ U) : nebentypusIndicator U ϰ x = 0 := Function.extend_apply' _ _ _ fun ⟨y, e⟩ => h (e ▸ y.2)

theorem nebentypusIndicator_mul {x y : FiniteAdelicGeneralLinear₂ K N} (h : x * y ∈ U → x ∈ U) : nebentypusIndicator U ϰ (x * y) = nebentypusIndicator U ϰ x * nebentypusIndicator U ϰ y := by
  by_cases m : x * y ∈ U
  · lift x to U using h m
    lift y to U using (U.mul_mem_cancel_left x.2).1 m
    rw [← U.coe_mul, nebentypusIndicator_coe, nebentypusIndicator_coe, nebentypusIndicator_coe, map_mul, Units.val_mul, mul_inv]
  · rw [nebentypusIndicator_eq_zero_off_subgroup ϰ m, zero_eq_mul]
    exact (not_and_or.1 fun k : x ∈ U ∧ y ∈ U => m (mul_mem k.1 k.2)).imp (nebentypusIndicator_eq_zero_off_subgroup ϰ) (nebentypusIndicator_eq_zero_off_subgroup ϰ)

theorem map_sc {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (y : Aˣ) :
    GeneralLinearGroup.map f (sc (Fin N) y) = sc (Fin N) (y.map f.toMonoidHom) := Units.ext (diagonal_map (map_zero f))

theorem rep_sc (sum : ∑ i, 𝒱.wt i = 0) (y : (FiniteAdeles₈ K)ˣ) : X.rep 𝒱 (sc _ y) = (∏ v, (∏ σ, embIn ℂ_[p] σ (X.π v y)) ^ N.choose 2) • 1 := by
  have d : N * 𝒱.shift + (∑ i, 𝒱.hw i : ℕ) = N.choose 2 := by
    have := Fintype.sum_congr _ _ 𝒱.highestWeightEq
    rw [Nat.choose_two_right, ← Finset.sum_range_id, Finset.sum_range]
    simp [Finset.sum_add_distrib, sum, Weight.shift] at this ⊢; linarith
  have r (u : ℂ_[p]ˣ) : 𝒱.rep (sc _ u) = u.1 ^ N.choose 2 • 1 := by
    have : (sc (Fin N) u).1 = u.1 • 1 := (smul_one_eq_diagonal _).symm
    generalize sc (Fin N) u = g at this
    show ((g.det ^ 𝒱.shift : ℂ_[p]ˣ) : ℂ_[p]) • 𝒱.ρ g.1 = _
    rw [← zpow_natCast, ← d, Units.val_zpow_eq_zpow_val, GeneralLinearGroup.val_det_apply, this, 𝒱.ρ_smul, smul_smul, map_one,
      zpow_add₀ u.ne_zero, _root_.zpow_mul, zpow_natCast, zpow_natCast]
    simp
  refine (one_smul ℂ_[p] _).trans ?_
  simp only [map_sc, r]
  rw [← (𝒱.tens (S := AllEmbeddings 𝒦) (R := ℂ_[p])).map_one]
  ext u v
  simp [Weight.tens, Finset.prod_mul_distrib, Finset.prod_pow, Fintype.prod_sigma, -map_one]

def ideleOfLocalUnits (z : ∀ v, (𝒦 v)ˣ) : (FiniteAdeles₈ K)ˣ := ∏ v, X.inc v (z v)

theorem map_ideleOfLocalUnits (z v) : (ideleOfLocalUnits X z).map (X.π v).toMonoidHom = z v := Units.ext <| by
  refine (X.π_eq v _).trans ?_
  rw [← ev_apply, ideleOfLocalUnits, Units.coe_prod, map_prod, Fintype.prod_eq_single v, X.inc_eq, ev_idele]
  · exact (X.iso v).apply_symm_apply _
  · intro w h; rw [X.inc_eq, ev_idele_ne (X.pl.injective.ne h.symm)]

theorem part_scalar_ideleOfLocalUnits (z) : part (tame p K) (sc (Fin N) (ideleOfLocalUnits X z)) = 1 := cpt_ext fun w => by
  classical
  rw [cpt_part, map_one, ite_eq_right_iff, Units.ext_iff, val_cpt]
  refine fun h => (diagonal_map (map_zero _)).trans (diagonal_eq_one.2 (funext fun _ => (?_ : AdelicRules.ev w (ideleOfLocalUnits X z) = 1)))
  rw [ideleOfLocalUnits, Units.coe_prod, map_prod]
  exact Finset.prod_eq_one fun v _ => by rw [X.inc_eq, ev_idele_ne fun e => X.range_place.le ⟨v, e.symm⟩ h]

theorem nebentypusIndicator_central_idele_mul (prod : ∀ u ∈ U, part (tame p K) u ∈ U) {Φ : ∀ v, GL (Fin N) (𝒦 v) → ℂ_[p]}
    (h : ∀ a : FiniteAdelicGeneralLinear₂ K N, ∏ v, Φ v (a.map (X.π v)) = nebentypusIndicator U ϰ (part (tame p K)ᶜ a)) (z) (a : FiniteAdelicGeneralLinear₂ K N) :
    nebentypusIndicator U ϰ ((sc (Fin N) (ideleOfLocalUnits X z))⁻¹ * a) = nebentypusIndicator U ϰ (part (tame p K) a) * ∏ v, Φ v (sc (Fin N) (z v)⁻¹ * a.map (X.π v)) := by
  rw [← part_mul_compl (tame p K) (_ * a), nebentypusIndicator_mul ϰ (by rw [part_mul_compl]; exact prod _), ← h]
  simp only [map_mul, map_inv, part_scalar_ideleOfLocalUnits, inv_one, one_mul, map_sc, map_ideleOfLocalUnits]

variable (𝒱) (c : I → ℂ_[p]) (y : I → (FiniteAdeles₈ K)ˣ)

def cenCor (a : FiniteAdelicGeneralLinear₂ K N) := (∑ i, c i * nebentypusIndicator U ϰ ((sc (Fin N) (y i))⁻¹ * a)) • X.rep 𝒱 a⁻¹

variable {𝒱} {hU : IsNeat U}

theorem isCor_cen : IsCor (X.level 𝒱 hU ϰ) (X.level 𝒱 hU ϰ) (cenCor X 𝒱 ϰ c y) := by
  refine ⟨HasCompactSupport.smul_right (f' := fun a => X.rep 𝒱 a⁻¹) (f := fun a => ∑ i, c i * nebentypusIndicator U ϰ ((sc (Fin N) (y i))⁻¹ * a)) ?_,
    fun (u v : U) x => ?_⟩
  · rw [← Finset.sum_fn]
    exact Finset.sum_induction _ HasCompactSupport (fun _ _ => .add) .zero fun i _ =>
      ((HasCompactSupport.intro' hU.compact (U.isClosed_of_isOpen hU.isOpen) fun _ => nebentypusIndicator_eq_zero_off_subgroup ϰ).comp_homeomorph (.mulLeft _)).comp_left
        (g := (c i * ·)) (mul_zero _)
  have e (i) : c i * nebentypusIndicator U ϰ ((sc (Fin N) (y i))⁻¹ * x) = ϰ u * (c i * nebentypusIndicator U ϰ ((sc (Fin N) (y i))⁻¹ * (u * x * v))) * ϰ v := by
    have : (sc (Fin N) (y i))⁻¹ * u = u * (sc (Fin N) (y i))⁻¹ := Units.ext (Algebra.commutes (y i)⁻¹.1 u.1.1)
    rw [← mul_assoc _ _ v.1, ← mul_assoc _ u.1, this, mul_assoc u.1, nebentypusIndicator_mul ϰ (U.mul_mem_cancel_right v.2).1, nebentypusIndicator_mul ϰ fun _ => u.2, nebentypusIndicator_coe, nebentypusIndicator_coe]
    field_simp
  show (ϰ v : ℂ_[p]) • X.rep 𝒱 v * cenCor X 𝒱 ϰ c y (u * x * v) * (ϰ u : ℂ_[p]) • X.rep 𝒱 u = _
  simp only [cenCor, smul_mul_smul_comm, ← (X.rep 𝒱).map_mul, e, ← Finset.sum_mul, ← Finset.mul_sum]
  exact congrArg₂ _ (by ring) (congrArg _ (by group))

theorem hecke_cen {η} (h : (X.level 𝒱 hU ϰ).IsCo η) (s a) :
    hecke U (cenCor X 𝒱 ϰ c y) η s a = ∑ i, c i • η s (a * sc (Fin N) (y i)) ᵥ* X.rep 𝒱 (sc _ (y i)⁻¹) := by
  have z (g : FiniteAdelicGeneralLinear₂ K N) (x : FiniteAdelicGeneralLinear₂ K N ⧸ U) (h : x ≠ g) : nebentypusIndicator U ϰ (g⁻¹ * x.out) = 0 :=
    nebentypusIndicator_eq_zero_off_subgroup ϰ fun k => h (by rw [QuotientGroup.eq.2 k, QuotientGroup.out_eq'])
  simp only [hecke, cenCor, Finset.sum_smul, vecMul_sum]
  rw [finsum_sum_comm]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_inv]
    generalize sc (Fin N) (y i) = g
    obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U g
    have r : η s (a * g * u) = _ ᵥ* ((ϰ u : ℂ_[p]) • X.rep 𝒱 u) := h.right u s _
    rw [finsum_eq_single _ (g : FiniteAdelicGeneralLinear₂ K N ⧸ U) fun x k => by simp [z g x k], e, inv_mul_cancel_left, nebentypusIndicator_coe, ← mul_assoc, r, vecMul_vecMul,
      smul_mul_smul_comm, ← map_mul, _root_.mul_inv_rev, mul_inv_cancel_left, vecMul_smul, mul_left_comm, mul_inv_cancel₀ (Units.ne_zero _), mul_one]
  · exact fun i _ => (Set.finite_singleton (sc (Fin N) (y i) : FiniteAdelicGeneralLinear₂ K N ⧸ U)).subset (Function.support_subset_iff'.2 fun x k => by simp [z _ x k])

end ArtinSoluble.L.Op.BoundaryVectorOperator
