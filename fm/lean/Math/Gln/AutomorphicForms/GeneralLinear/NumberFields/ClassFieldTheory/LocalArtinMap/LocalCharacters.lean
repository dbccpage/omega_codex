import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.Steps

open NumberField Filter Complex RamanujanSelberg Matrix
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.GoodFieldModel (GoodField IsGoodFieldOrRankOne)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (cu)
open GeneralLinearForms.WeilForms (IC Unram heckeCharacterSystem s_hecke)
open GeneralLinearForms.WeilForms.Hecke (eta up exists_eta characterAt_iff unram_ae prime_eq)
open GaussianFoundations.Ideles (primeClass atFin fin pnorm)

namespace LocalArtinMap₄
variable {K : Type} [Field K] [NumberField K] {v : Pl K}

theorem small {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TotallyDisconnectedSpace G] {C : Subgroup G} (c : IsCompact (C : Set G)) (o : IsOpen (C : Set G))
    (l : G →ₜ* Circle) : IsOpen {x | l x = 1} ∧ ∃ d > 0, ∀ x ∈ C, l x ^ d = 1 := by
  have : CompactSpace C := isCompact_iff_compactSpace.1 c
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := C) (U := (fun x : C => l x) ⁻¹' Circle.centeredArc (Real.pi / 2))
    ((Circle.isOpen_centeredArc _).preimage (by fun_prop)) (by simpa [Circle.mem_centeredArc (half_le_self Real.pi_pos.le)] using Real.pi_pos)
  have h (x : C) (hx : x ∈ H.toSubgroup) : l x = 1 := Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun n _ => by
    simpa using hH (pow_mem hx n)
  have := H.toSubgroup.quotient_finite_of_isOpen H.isOpen
  refine ⟨Subgroup.isOpen_mono (H₁ := H.toSubgroup.map C.subtype) (H₂ := l.toMonoidHom.ker) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) (o.isOpenMap_subtype_val _ H.isOpen),
    H.toSubgroup.index, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite, fun x hx => ?_⟩
  simpa using h _ (H.toSubgroup.pow_index_mem ⟨x, hx⟩)

theorem pow_apply {G : Type} [Group G] [TopologicalSpace G] (l : G →ₜ* Circle) (n : ℕ) (x : G) : (l ^ n) x = l x ^ n :=
  map_pow (MonoidHom.mk' (fun l : G →ₜ* Circle => l x) fun _ _ => rfl) l n

theorem finOrder {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TotallyDisconnectedSpace G] {C : Subgroup G} (c : IsCompact (C : Set G)) (o : IsOpen (C : Set G))
    {g : G} (hg : ∀ x, ∃ j : ℤ, x / g ^ j ∈ C) {l : G →ₜ* Circle} (h : IsOfFinOrder (l g)) : IsOfFinOrder l := by
  obtain ⟨d, d0, hd⟩ := (small c o l).2
  obtain ⟨n, n0, hn⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨d * n, by positivity, ContinuousMonoidHom.ext fun x => ?_⟩
  obtain ⟨j, hj⟩ := hg x
  have := hd _ hj
  rw [map_div, map_zpow, div_pow, div_eq_one] at this
  rw [pow_apply, ContinuousMonoidHom.one_toFun, pow_mul, this, pow_right_comm, ← zpow_natCast, ← zpow_natCast, zpow_comm _ j, zpow_natCast, zpow_natCast, hn, _root_.one_zpow, one_pow]

def units (v : Pl K) : Subgroup (kv v)ˣ where
  carrier := {x | ‖x.val‖ = 1}
  one_mem' := by simp
  mul_mem' := by simp +contextual
  inv_mem' := by simp +contextual

theorem units_eq : (units v : Set (kv v)ˣ) = Units.val ⁻¹' Metric.sphere 0 1 := Set.ext fun _ => mem_sphere_zero_iff_norm.symm
theorem isOpen_units : IsOpen (units v : Set (kv v)ˣ) := units_eq (v := v) ▸ (IsUltrametricDist.isOpen_sphere _ one_ne_zero).preimage Units.continuous_val
theorem isCompact_units : IsCompact (units v : Set (kv v)ˣ) := by
  have : ProperSpace (kv v) := (Main.Top.s_GodementJacquet_St_lcF K v).1
  exact units_eq (v := v) ▸ Units.isEmbedding_val₀.isInducing.isCompact_preimage' (isCompact_sphere 0 1) fun x hx => ⟨.mk0 x (by rintro rfl; simp at hx), rfl⟩
theorem disconnected : TotallyDisconnectedSpace (kv v)ˣ :=
  ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn Units.val_injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

def unif (v : Pl K) : (kv v)ˣ := (prime_eq v).choose
theorem norm_unif (j : ℤ) : ‖(unif v ^ j).val‖ = (pnorm v : ℝ) ^ (-j) := by
  rw [Units.val_zpow_eq_zpow_val, _root_.norm_zpow, unif, GaussianFoundations.Ideles.norm_eq_zpow (prime_eq v).choose_spec.1, ← _root_.zpow_mul, neg_one_mul]
theorem div_mem_units {x : (kv v)ˣ} {j : ℤ} : x / unif v ^ j ∈ units v ↔ ‖x.val‖ = (pnorm v : ℝ) ^ (-j) := by
  show ‖_‖ = 1 ↔ _
  rw [Units.val_div_eq_div_val, norm_div, norm_unif, div_eq_one_iff_eq (zpow_pos (GaussianFoundations.Ideles.pnorm_pos v) _).ne']
theorem exists_zpow (x : (kv v)ˣ) : ∃ j : ℤ, x / unif v ^ j ∈ units v :=
  have ⟨j, h⟩ := GaussianFoundations.Ideles.exists_norm_eq_zpow x.ne_zero
  ⟨-j, div_mem_units.2 (by rwa [neg_neg])⟩
theorem finOrder_local {ξ : (kv v)ˣ →ₜ* Circle} (h : IsOfFinOrder (ξ (unif v))) : IsOfFinOrder ξ :=
  have := disconnected (v := v)
  finOrder isCompact_units isOpen_units exists_zpow h

def loc (v : Pl K) : (IC K →ₜ* Circle) →* ((kv v)ˣ →ₜ* Circle) :=
  MonoidHom.mk' (fun χ => ⟨(up χ).toMonoidHom.comp (atFin v), GaussianFoundations.Ideles.continuous_component (up χ) v⟩) fun _ _ => rfl
theorem loc_apply (χ : IC K →ₜ* Circle) (x : (kv v)ˣ) : loc v χ x = χ (atFin v x : IC K) := rfl
theorem cu_eta_eq_loc (χ : IC K →ₜ* Circle) (x : (kv v)ˣ) : cu (eta χ) v x = loc v χ x := by rw [cu, det_jFin]; rfl
theorem loc_unif (χ : IC K →ₜ* Circle) : loc v χ (unif v) = χ (primeClass v) := congrArg χ (prime_eq v).choose_spec.2.symm

def nrm (K : Type) [Field K] [NumberField K] (y : ℝ) : IC K →ₜ* Circle :=
  ⟨MonoidHom.mk' (fun c => Circle.exp (y * -GaussianFoundations.Ideles.pos c)) fun a b => by rw [GaussianFoundations.Ideles.pos_mul, neg_add, mul_add, Circle.exp_add],
    Circle.exp.continuous.comp (continuous_const.mul GaussianFoundations.Ideles.continuous_pos.neg)⟩
theorem loc_nrm (y : ℝ) (x : (kv v)ˣ) : loc v (nrm K y) x = Circle.exp (y * Real.log ‖x.val‖) := by
  show Circle.exp (y * -GaussianFoundations.Ideles.pos (atFin v x : IC K)) = _
  rw [GaussianFoundations.Ideles.pos_mk, neg_neg, GaussianFoundations.Ideles.inorm_apply, finprod_eq_single _ v fun u hu => by simp [GaussianFoundations.Ideles.fin_ne hu]]
  simp [GaussianFoundations.Ideles.inf_atFin, GaussianFoundations.Ideles.fin_self]
theorem log_pos : 0 < Real.log (pnorm v : ℝ) := Real.log_pos (GaussianFoundations.Ideles.one_lt_pnorm' v)
theorem nrm_unif (θ : ℝ) (j : ℤ) : loc v (nrm K (-θ / Real.log (pnorm v : ℝ))) (unif v ^ j) = Circle.exp (θ * j) := by
  rw [loc_nrm, norm_unif, Real.log_zpow]
  congr 1
  field_simp [log_pos.ne']
  push_cast; ring
theorem exists_nrm (z : Circle) : ∃ y, loc v (nrm K y) (unif v) = z := ⟨_, by simpa using nrm_unif (v := v) (arg z) 1⟩

theorem split (ξ : (kv v)ˣ →ₜ* Circle) : ∃ y, IsOfFinOrder (ξ / loc v (nrm K y)) :=
  have ⟨y, h⟩ := exists_nrm (v := v) (ξ (unif v))
  ⟨y, finOrder_local (by rw [show (ξ / loc v (nrm K y)) (unif v) = 1 from div_eq_one.2 h.symm]; exact .one)⟩

end LocalArtinMap₄
end GeneralLinearForms.Deligne
