import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LeafModuleStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.LeafForms

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.FormCompletion
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem ex_sec (K L : Submodule ℤ_[p] (Fin h → ℤ_[p]))
    (sat : ∀ t : ℤ_[p], t ≠ 0 → ∀ a, t • a ∈ K → a ∈ K) :
    ∃ (n : ℕ) (π : L →ₗ[ℤ_[p]] (Fin n → ℤ_[p])) (Ψ : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] L),
      (∀ x, π (Ψ x) = x) ∧ ∀ y : L, π y = 0 ↔ y.1 ∈ K := by
  let f := K.mkQ ∘ₗ L.subtype
  haveI : Module.IsTorsionFree ℤ_[p] ((Fin h → ℤ_[p]) ⧸ K) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun t x hx => ?_
    obtain ⟨a, rfl⟩ := K.mkQ_surjective x
    by_cases ht : t = 0
    · exact Or.inl ht
    · refine Or.inr ?_
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact sat t ht a hx
  haveI : Module.Free ℤ_[p] (LinearMap.range f) := Module.free_of_finite_type_torsion_free'
  let e := (Module.finBasis ℤ_[p] (LinearMap.range f)).equivFun
  let π := e.toLinearMap ∘ₗ f.rangeRestrict
  have hπ : LinearMap.range π = ⊤ :=
    LinearMap.range_eq_top.2 (e.surjective.comp f.surjective_rangeRestrict)
  obtain ⟨Ψ, hΨ⟩ := π.exists_rightInverse_of_surjective hπ
  refine ⟨_, π, Ψ, fun x => LinearMap.congr_fun hΨ x, fun y => ?_⟩
  simp only [π, LinearMap.comp_apply, LinearEquiv.coe_coe, e.map_eq_zero_iff]
  rw [← Subtype.coe_inj]
  simp [f]

theorem ex_form_add (c : Fin h → ℂ_[p]) (a b : Fin h → ℤ_[p]) : form c (a + b) = form c a + form c b := by
  simp [form, add_mul, Finset.sum_add_distrib]
theorem ex_form_smul (c : Fin h → ℂ_[p]) (t : ℤ_[p]) (a : Fin h → ℤ_[p]) :
    form c (t • a) = GaussFieldAbelConverse.zc p t * form c a := by
  simp [form, Finset.mul_sum, mul_assoc]
theorem ex_form_zero (c : Fin h → ℂ_[p]) : form c 0 = 0 := by simp [form]
theorem ex_form_sub (c : Fin h → ℂ_[p]) (a b : Fin h → ℤ_[p]) : form c (a - b) = form c a - form c b := by
  simp [form, sub_mul, Finset.sum_sub_distrib]
theorem padicInt_coe_padicComplex_ne_zero {t : ℤ_[p]} (ht : t ≠ 0) : GaussFieldAbelConverse.zc p t ≠ 0 := by
  intro h0
  exact ht (Subtype.ext ((map_eq_zero (algebraMap ℚ_[p] ℂ_[p])).1 h0))

theorem ex_form_map {n : ℕ} (c : Fin h → ℂ_[p]) (q : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p]))
    (x : Fin n → ℤ_[p]) : form (fun l => form c (q (Pi.single l 1))) x = form c (q x) := by
  have ha : x = ∑ m, x m • (Pi.single m 1 : Fin n → ℤ_[p]) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [ha]
  simp only [form, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring

def formLinearMap₂ (p : ℕ) [Fact p.Prime] (h : ℕ) : (Fin h → ℂ_[p]) →ₗ[ℂ_[p]] ((Fin h → ℤ_[p]) → ℂ_[p]) where
  toFun c := form c
  map_add' c d := by funext a; simp [form, mul_add, Finset.sum_add_distrib]
  map_smul' t c := by funext a; simp [form, Finset.mul_sum, mul_left_comm]
theorem formLinearMap_apply (c : Fin h → ℂ_[p]) (a : Fin h → ℤ_[p]) : formLinearMap₂ p h c a = form c a := rfl
theorem formLinearMap_injective : Function.Injective (formLinearMap₂ p h) := fun c d hcd => funext fun l => by
  simpa [formLinearMap_apply, form_pi_single_one₂] using congrFun hcd (Pi.single l 1)

def ex_ann (K : Submodule ℤ_[p] (Fin h → ℤ_[p])) : Submodule ℂ_[p] (Fin h → ℂ_[p]) where
  carrier := {c | ∀ a ∈ K, form c a = 0}
  add_mem' := fun {c d} hc hd a ha => by
    have := congrFun ((formLinearMap₂ p h).map_add c d) a
    simp only [formLinearMap_apply, Pi.add_apply] at this
    rw [this, hc a ha, hd a ha, add_zero]
  zero_mem' := fun a _ => by simp [form]
  smul_mem' := fun t c hc a ha => by
    have := congrFun ((formLinearMap₂ p h).map_smul t c) a
    simp only [formLinearMap_apply, Pi.smul_apply] at this
    rw [this, hc a ha, smul_zero]

def formsCommonKernel {ι : Type} (u : ι → Fin h → ℂ_[p]) : Submodule ℤ_[p] (Fin h → ℤ_[p]) where
  carrier := {a | ∀ i, form (u i) a = 0}
  add_mem' := fun {a b} ha hb i => by rw [ex_form_add, ha i, hb i, add_zero]
  zero_mem' := fun i => ex_form_zero _
  smul_mem' := fun t a ha i => by rw [ex_form_smul, ha i, mul_zero]
theorem ex_ker_sat {ι : Type} (u : ι → Fin h → ℂ_[p]) (t : ℤ_[p]) (ht : t ≠ 0) (a : Fin h → ℤ_[p])
    (ha : t • a ∈ formsCommonKernel u) : a ∈ formsCommonKernel u := fun i => by
  have := ha i
  rw [ex_form_smul] at this
  exact (mul_eq_zero.1 this).resolve_left (padicInt_coe_padicComplex_ne_zero ht)

def ex_ac (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) : (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p]) where
  toFun := acZ p act σ
  map_add' a b := by funext j; simp [acZ, add_mul, Finset.sum_add_distrib]
  map_smul' t a := by funext j; simp [acZ, Finset.mul_sum, mul_assoc]
theorem ex_ac_apply (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) (a : Fin h → ℤ_[p]) : ex_ac act σ a = acZ p act σ a := rfl

variable (M : Dat p)
theorem ex_ac_coe (σ : padicInertiaSubgroup p) (a : Fin M.h → ℤ_[p]) :
    (fun j => (acZ p M.act σ a j : ℚ_[p])) = M.act σ fun j => (a j : ℚ_[p]) := by
  have ha : (fun j => (a j : ℚ_[p])) = ∑ m, (a m : ℚ_[p]) • (Pi.single m 1 : Fin M.h → ℚ_[p]) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [ha, map_sum]
  funext j
  simp only [acZ, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PadicInt.coe_sum, PadicInt.coe_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := M.lat σ (Pi.single i 1) (fun l => by by_cases hl : l = i <;> simp [Pi.single_apply, hl]) j
  have h2 : openActionMatrixEntry p M.act σ i j = ⟨M.act σ (Pi.single i 1) j, h1⟩ := dif_pos h1
  rw [h2]

theorem ex_ac_one (a : Fin M.h → ℤ_[p]) : acZ p M.act 1 a = a := by
  funext j
  have := congrFun (ex_ac_coe M 1 a) j
  simp only [OpenInertiaAction.fn, dif_pos M.act.G.one_mem] at this
  rw [show (⟨1, M.act.G.one_mem⟩ : M.act.G) = 1 from rfl, map_one] at this
  exact Subtype.ext this

theorem ex_ac_mul {σ τ : padicInertiaSubgroup p} (hσ : σ ∈ M.act.G) (hτ : τ ∈ M.act.G) (a : Fin M.h → ℤ_[p]) :
    acZ p M.act (σ * τ) a = acZ p M.act σ (acZ p M.act τ a) := by
  funext j
  have h1 := congrFun (ex_ac_coe M (σ * τ) a) j
  have h2 := congrFun (ex_ac_coe M σ (acZ p M.act τ a)) j
  rw [ex_ac_coe M τ a] at h2
  refine Subtype.ext (h1.trans (Eq.trans ?_ h2.symm))
  simp only [OpenInertiaAction.fn, dif_pos hσ, dif_pos hτ, dif_pos (M.act.G.mul_mem hσ hτ)]
  rw [show (⟨σ * τ, M.act.G.mul_mem hσ hτ⟩ : M.act.G) = ⟨σ, hσ⟩ * ⟨τ, hτ⟩ from rfl, map_mul]
  rfl

theorem ex_ac_cont {H : Subgroup (padicInertiaSubgroup p)} (hH : H ≤ M.act.G) (a : Fin M.h → ℤ_[p]) :
    Continuous fun σ : H => acZ p M.act σ a := by
  refine continuous_pi fun j => continuous_induced_rng.2 ?_
  have h1 := (continuous_apply j).comp ((M.cont fun j => (a j : ℚ_[p])).comp 
    (show Continuous fun σ : H => (⟨σ, hH σ.2⟩ : M.act.G) from continuous_subtype_val.subtype_mk _))
  refine h1.congr fun σ => ?_
  exact (congrFun (ex_ac_coe M σ a) j).symm

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.FormCompletion
