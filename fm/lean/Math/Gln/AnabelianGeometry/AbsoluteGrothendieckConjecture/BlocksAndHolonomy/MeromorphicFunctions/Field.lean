import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.MeromorphicFunctions.Exponentials

set_option autoImplicit false

namespace AbsoluteGrothendieck.HolonomyTower.Rg
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {h : ℕ}

variable {β : Fin 2 → (Fin h → ℤ_[p]) → CC} {r : Fin 2 → ℝ}

theorem ik_comp_twist_injective (γ : CC ≃+* CC) {u : CC} (hu : ‖u‖ = 1) :
    Function.Injective ((ik : PS 1 CC →+* LeafSeriesFractionField 1 CC).comp (seriesTwistRingHom (γ : CC →+* CC) ![1, u])) := by
  have u0 : u ≠ 0 := fun e => by simp [e] at hu
  refine toFraction_injective₂.comp ((injective_iff_map_eq_zero (seriesTwistRingHom (γ : CC →+* CC) ![1, u])).2 fun f hf => ?_)
  ext I
  have h1 := congrArg (coeff I) hf
  rw [seriesTwistRingHom_apply, coeff_seriesTwist, Fin.prod_univ_two] at h1
  simpa [u0] using h1

def twistMap₂ (γ : CC ≃+* CC) {u : CC} (hu : ‖u‖ = 1) : LeafSeriesFractionField 1 CC →+* LeafSeriesFractionField 1 CC :=
  IsFractionRing.lift (A := PS 1 CC) (ik_comp_twist_injective γ hu)

theorem twistMap_ik (γ : CC ≃+* CC) {u : CC} (hu : ‖u‖ = 1) (f : PS 1 CC) :
    twistMap₂ γ hu (ik f) = ik (tw (γ : CC →+* CC) ![1, u] f) := IsFractionRing.lift_algebraMap (ik_comp_twist_injective γ hu) f

theorem twistMap_comp (γ γ' γ'' : CC ≃+* CC) {u u' u'' : CC} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) (hu'' : ‖u''‖ = 1)
    (e1 : ∀ x, γ'' x = γ (γ' x)) (e2 : u'' = u * γ u') (x : LeafSeriesFractionField 1 CC) :
    twistMap₂ γ'' hu'' x = twistMap₂ γ hu (twistMap₂ γ' hu' x) := by
  have : twistMap₂ γ'' hu'' = (twistMap₂ γ hu).comp (twistMap₂ γ' hu') := by
    refine IsFractionRing.ringHom_ext (A := PS 1 CC) fun f => ?_
    rw [RingHom.comp_apply, twistMap_ik, twistMap_ik, twistMap_ik]
    congr 1; ext I
    simp only [coeff_seriesTwist]
    simp [e1, e2, mul_pow, mul_assoc]
  exact DFunLike.congr_fun this x

theorem twistMap_refl (x : LeafSeriesFractionField 1 CC) : twistMap₂ (RingEquiv.refl CC) (norm_one : ‖(1 : CC)‖ = 1) x = x := by
  have : twistMap₂ (RingEquiv.refl CC) (norm_one : ‖(1 : CC)‖ = 1) = RingHom.id _ := by
    refine IsFractionRing.ringHom_ext (A := PS 1 CC) fun f => ?_
    rw [twistMap_ik, RingHom.id_apply]
    congr 1; ext I
    simp [coeff_seriesTwist, Fin.prod_univ_two]
  exact DFunLike.congr_fun this x

theorem adm_trans_mul {β' : (Fin h → ℤ_[p]) → CC} {γ γ' : CC ≃+* CC} {u u' : CC} (A : Adm β' γ u)
    (A' : Adm β' γ' u') : Adm β' (γ'.trans γ) (u * γ u') := by
  obtain ⟨a1, a2, q, a3⟩ := A
  obtain ⟨b1, b2, q', b3⟩ := A'
  refine ⟨fun x => by simp [a1, b1], by rw [norm_mul, a1, a2, b2, one_mul], q'.trans q, fun a => ?_⟩
  simp [a3, b3, mul_assoc]

theorem adm_symm_inv {β' : (Fin h → ℤ_[p]) → CC} {γ : CC ≃+* CC} {u : CC} (A : Adm β' γ u) :
    Adm β' γ.symm (γ.symm u⁻¹) := by
  obtain ⟨a1, a2, q, a3⟩ := A
  have u0 : u ≠ 0 := fun e => by simp [e] at a2
  have n1 : ∀ x, ‖γ.symm x‖ = ‖x‖ := fun x => by rw [← a1, γ.apply_symm_apply]
  refine ⟨n1, by rw [n1, norm_inv, a2, inv_one], q.symm, fun a => ?_⟩
  have h1 := a3 (q.symm a)
  rw [q.apply_symm_apply] at h1
  rw [h1, ← map_mul, inv_mul_cancel_left₀ u0, γ.symm_apply_apply]

variable [IsUltrametricDist CC] [CharZero CC] {io : ℂ_[p] →+* CC}

theorem radius_nonneg_of_lin (hl : Lin io β r) : ∀ i, 0 ≤ r i := fun i => (hl.2.2 i).1.le
theorem map_add_of_lin (hl : Lin io β r) : ∀ i a b, β i (a + b) = β i a + β i b := beta_add_of_lin io hl.2.1

def holomorphicSubring₃ (hl : Lin io β r) : Subring (PS 1 CC) :=
  thickLeafHolomorphicSubring β r (radius_nonneg_of_lin hl) (map_add_of_lin hl) ⊓ RingHom.eqLocus restrictionRingHom₂ (RingHom.id _)

theorem mem_holomorphicSubring (hl : Lin io β r) {f : PS 1 CC} : f ∈ holomorphicSubring₃ hl ↔ f ∈ HolomorphicFunctions β r ∧ res f = f := by
  rw [← resH_apply]; exact Iff.rfl

theorem C_mem_holomorphicSubring (hl : Lin io β r) (c : CC) : (C c : PS 1 CC) ∈ holomorphicSubring₃ hl :=
  (mem_holomorphicSubring hl).2 ⟨⟨_, HLe_C (additiveForm_apply_zero (map_add_of_lin hl)) c⟩, res_C₂ c⟩

theorem X_one_mem_holomorphicSubring (hl : Lin io β r) : (X 1 : PS 1 CC) ∈ holomorphicSubring₃ hl :=
  (mem_holomorphicSubring hl).2 ⟨⟨_, HLe_X (additiveForm_apply_zero (map_add_of_lin hl)) (radius_nonneg_of_lin hl) 1⟩, res_X1⟩

theorem euler_mem_holomorphicRing (hl : Lin io β r) (w : Fin 2 → ℤ) {f : PS 1 CC} (hf : f ∈ holomorphicSubring₃ hl) : WeightedEulerOperator w f ∈ holomorphicSubring₃ hl := by
  obtain ⟨⟨K, hK⟩, e⟩ := (mem_holomorphicSubring hl).1 hf
  refine (mem_holomorphicSubring hl).2 ⟨⟨_, hle_seriesEuler_max_mul (radius_nonneg_of_lin hl) w
    (B := ∑ i, ‖(w i : CC)‖ * (1 * ∑ l, ‖β i (Pi.single l 1)‖) * r i) (fun i a => ?_) hK⟩, by rw [res_euler, e]⟩
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ‖(w i : CC)‖ * (1 * ∑ l, ‖β i (Pi.single l 1)‖) * r i)
    (fun i _ => mul_nonneg (by positivity) (radius_nonneg_of_lin hl i)) (Finset.mem_univ i))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (W71.Fn.fn_beta_le hl.1 (hl.2.1 i) a fun l => PadicInt.norm_le_one _) (norm_nonneg _)) (radius_nonneg_of_lin hl i)

theorem tw_mem_holomorphicSubring (hl : Lin io β r) {γ : CC ≃+* CC} {u : CC} (A : Adm (β 1) γ u) {f : PS 1 CC}
    (hf : f ∈ holomorphicSubring₃ hl) : tw (γ : CC →+* CC) ![1, u] f ∈ holomorphicSubring₃ hl := by
  obtain ⟨⟨K, hK⟩, e⟩ := (mem_holomorphicSubring hl).1 hf
  refine (mem_holomorphicSubring hl).2 ⟨⟨K, ?_⟩, by rw [res_tw_comm, e]⟩
  obtain ⟨a1, a2, q, a3⟩ := A
  obtain ⟨T, g, eg, hg⟩ := HLe_res (radius_nonneg_of_lin hl) hK
  have e2 : tw (γ : CC →+* CC) ![1, u] f =
      ∑ a ∈ T, ex (fun i => β i ((![0, q a] : Fin 2 → Fin h → ℤ_[p]) i)) * tw (γ : CC →+* CC) ![1, u] (g a) := by
    rw [← e, eg, ← seriesTwistRingHom_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [seriesTwistRingHom_apply, seriesTwist_mul, seriesTwist_expSeries, ← ex_zero_cons_eq_ex_lift (additiveForm_apply_zero (map_add_of_lin hl))]
    congr 2; funext i; fin_cases i <;> simp [a3]
  rw [e2]
  exact hLe_sum_ex_mul (radius_nonneg_of_lin hl) T _ _ fun a ha =>
    gaussLe_seriesTwist _ a1 _ (fun i => by fin_cases i <;> simp [a2]) (hg a ha).1

def meromorphicField (hl : Lin io β r) : Subfield (LeafSeriesFractionField 1 CC) where
  carrier := {x | ∃ f ∈ holomorphicSubring₃ hl, ∃ g ∈ holomorphicSubring₃ hl, g ≠ 0 ∧ x * ik g = ik f}
  zero_mem' := ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp⟩
  one_mem' := ⟨1, one_mem _, 1, one_mem _, one_ne_zero, by simp⟩
  add_mem' := by
    rintro x y ⟨f, hf, g, hg, g0, e⟩ ⟨f', hf', g', hg', g0', e'⟩
    exact ⟨f * g' + f' * g, add_mem (mul_mem hf hg') (mul_mem hf' hg), g * g', mul_mem hg hg',
      mul_ne_zero g0 g0', by simp only [map_add, map_mul, ← e, ← e']; ring⟩
  mul_mem' := by
    rintro x y ⟨f, hf, g, hg, g0, e⟩ ⟨f', hf', g', hg', g0', e'⟩
    exact ⟨f * f', mul_mem hf hf', g * g', mul_mem hg hg',
      mul_ne_zero g0 g0', by simp only [map_mul, ← e, ← e']; ring⟩
  neg_mem' := by
    rintro x ⟨f, hf, g, hg, g0, e⟩
    exact ⟨-f, neg_mem hf, g, hg, g0, by rw [map_neg, ← e, neg_mul]⟩
  inv_mem' := by
    rintro x ⟨f, hf, g, hg, g0, e⟩
    by_cases x0 : x = 0
    · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [x0]⟩
    · refine ⟨g, hg, f, hf, fun f0 => ?_, by rw [← e, inv_mul_cancel_left₀ x0]⟩
      rw [f0, map_zero] at e
      exact mul_ne_zero x0 (toFraction_ne_zero g0) e

theorem ik_mem_meromorphicField (hl : Lin io β r) {f : PS 1 CC} (hf : f ∈ holomorphicSubring₃ hl) : ik f ∈ meromorphicField hl :=
  ⟨f, hf, 1, one_mem _, one_ne_zero, by simp⟩

theorem euler_mem_meromorphicField (hl : Lin io β r) (w : Fin 2 → ℤ) {x : LeafSeriesFractionField 1 CC} (hx : x ∈ meromorphicField hl) : EulerDerivationFractionField w x ∈ meromorphicField hl := by
  obtain ⟨f, hf, g, hg, g0, e⟩ := hx
  rw [fractionEuler_eq_quotient_rule w x f g g0 e]
  exact div_mem (sub_mem (mul_mem (ik_mem_meromorphicField hl (euler_mem_holomorphicRing hl w hf)) (ik_mem_meromorphicField hl hg))
    (mul_mem (ik_mem_meromorphicField hl hf) (ik_mem_meromorphicField hl (euler_mem_holomorphicRing hl w hg)))) (pow_mem (ik_mem_meromorphicField hl hg) 2)

theorem twistMap_mem_meromorphicField (hl : Lin io β r) {γ : CC ≃+* CC} {u : CC} (A : Adm (β 1) γ u) {x : LeafSeriesFractionField 1 CC}
    (hx : x ∈ meromorphicField hl) : twistMap₂ γ A.2.1 x ∈ meromorphicField hl := by
  obtain ⟨f, hf, g, hg, g0, e⟩ := hx
  rw [eq_div_of_mul_eq (toFraction_ne_zero g0) e, map_div₀, twistMap_ik, twistMap_ik]
  exact div_mem (ik_mem_meromorphicField hl (tw_mem_holomorphicSubring hl A hf)) (ik_mem_meromorphicField hl (tw_mem_holomorphicSubring hl A hg))

theorem exists_laurentEmbedding_eq_of_meromorphic (hl : Lin io β r) (a : meromorphicField hl) : ∃ z, laurentEmbedding z = (a : LeafSeriesFractionField 1 CC) := by
  obtain ⟨f, hf, g, hg, g0, e⟩ := a.2
  exact exists_laurentEmbedding_eq_of_quotient ((mem_holomorphicSubring hl).1 hf).2 ((mem_holomorphicSubring hl).1 hg).2 g0 e

def meromorphicFieldTwist (hl : Lin io β r) {γ : CC ≃+* CC} {u : CC} (A : Adm (β 1) γ u) : meromorphicField hl ≃+* meromorphicField hl where
  toFun a := ⟨twistMap₂ γ A.2.1 a, twistMap_mem_meromorphicField hl A a.2⟩
  invFun a := ⟨twistMap₂ γ.symm (adm_symm_inv A).2.1 a, twistMap_mem_meromorphicField hl (adm_symm_inv A) a.2⟩
  left_inv a := Subtype.ext <| by
    have u0 : u ≠ 0 := fun e => by simpa [e] using A.2.1
    exact (twistMap_comp _ _ _ _ _ norm_one (by simp) (by rw [← map_mul, inv_mul_cancel₀ u0, map_one]) _).symm.trans
      (twistMap_refl _)
  right_inv a := Subtype.ext <| by
    have u0 : u ≠ 0 := fun e => by simpa [e] using A.2.1
    exact (twistMap_comp _ _ _ _ _ norm_one (by simp) (by simp [u0]) _).symm.trans (twistMap_refl _)
  map_mul' a b := Subtype.ext (map_mul (twistMap₂ γ A.2.1) _ _)
  map_add' a b := Subtype.ext (map_add (twistMap₂ γ A.2.1) _ _)

end
end AbsoluteGrothendieck.HolonomyTower.Rg
