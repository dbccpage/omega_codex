import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLTower.TowerLevel

noncomputable section

namespace PadicSections
namespace G
namespace InertiaClosedness

variable {K : Type} [Field K]

theorem vlt {F : Type} [Field F] (A : ValuationSubring F) (x : F) :
    A.valuation x < 1 ↔ (x = 0 ∨ x⁻¹ ∉ A) := by
  by_cases hx : x = 0
  · simp [hx]
  · have h1 : A.valuation x ≠ 0 := by simpa using hx
    rw [← A.valuation_le_one_iff, map_inv₀]
    simp only [hx, false_or, not_le]
    exact (one_lt_inv₀ (zero_lt_iff.mpr h1)).symm

theorem mem_act (g : HE.GK K) (w : ValuationSubring (HE.Cl K)) (a : HE.Cl K) :
    a ∈ HE.act g w ↔ g.symm a ∈ w := Iff.rfl

theorem inert_one (w : ValuationSubring (HE.Cl K)) : HE.InertAt (1 : HE.GK K) w := by
  refine ⟨fun a => Iff.rfl, fun a _ => ?_⟩
  simp

theorem inert_mul {g h : HE.GK K} {w : ValuationSubring (HE.Cl K)} (hg : HE.InertAt g w) (hh : HE.InertAt h w) :
    HE.InertAt (g * h) w := by
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · rw [AlgEquiv.mul_apply, hg.1, hh.1]
  · rw [AlgEquiv.mul_apply]
    have hha : h a ∈ w := (hh.1 a).2 ha
    have : g (h a) - a = (g (h a) - h a) + (h a - a) := by ring
    rw [this]
    exact Valuation.map_add_lt _ (hg.2 _ hha) (hh.2 _ ha)

theorem inert_pow {g : HE.GK K} {w : ValuationSubring (HE.Cl K)} (hg : HE.InertAt g w) (m : ℕ) :
    HE.InertAt (g ^ m) w := by
  induction m with
  | zero => simpa using inert_one (K := K) w
  | succ m ih => rw [pow_succ]; exact inert_mul ih hg


theorem act_valuation_lt_one_iff₃ (g : HE.GK K) (w : ValuationSubring (HE.Cl K)) (x : HE.Cl K) :
    (HE.act g w).valuation x < 1 ↔ w.valuation (g.symm x) < 1 := by
  rw [vlt, vlt, mem_act, map_inv₀]
  simp

theorem inv_apply (g : HE.GK K) (a : HE.Cl K) : (g⁻¹ : HE.GK K) a = g.symm a := rfl

theorem inert_conj (g i : HE.GK K) (w : ValuationSubring (HE.Cl K)) :
    HE.InertAt i (HE.act g w) ↔ HE.InertAt (g⁻¹ * i * g) w := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun b => ?_, fun b hb => ?_⟩
    · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, inv_apply, ← mem_act, h1, mem_act, AlgEquiv.symm_apply_apply]
    · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, inv_apply]
      have hgb : g b ∈ HE.act g w := by rw [mem_act, AlgEquiv.symm_apply_apply]; exact hb
      have := (act_valuation_lt_one_iff₃ g w _).1 (h2 _ hgb)
      rwa [map_sub, AlgEquiv.symm_apply_apply] at this
  · rintro ⟨h1, h2⟩
    refine ⟨fun a => ?_, fun a ha => ?_⟩
    · have := h1 (g.symm a)
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, inv_apply, AlgEquiv.apply_symm_apply] at this
      rw [mem_act, mem_act, this]
    · rw [act_valuation_lt_one_iff₃, map_sub]
      have := h2 (g.symm a) ha
      rwa [AlgEquiv.mul_apply, AlgEquiv.mul_apply, inv_apply, AlgEquiv.apply_symm_apply] at this

theorem act_ne_top (g : HE.GK K) (w : ValuationSubring (HE.Cl K)) : HE.act g w ≠ ⊤ ↔ w ≠ ⊤ := by
  constructor
  · intro h hw; apply h; ext a; simp [mem_act, hw]
  · intro h hw; apply h; ext a
    have := congrArg (fun u : ValuationSubring (HE.Cl K) => g a ∈ u) hw
    simp only [mem_act, AlgEquiv.symm_apply_apply] at this
    simp [this]

theorem comap_act (F : IntermediateField K (HE.Cl K)) (g : HE.GK K) (hg : g ∈ F.fixingSubgroup)
    (w : ValuationSubring (HE.Cl K)) :
    (HE.act g w).comap (algebraMap F (HE.Cl K)) = w.comap (algebraMap F (HE.Cl K)) := by
  ext x
  simp only [ValuationSubring.mem_comap, mem_act]
  have hx : g.symm (algebraMap F (HE.Cl K) x) = algebraMap F (HE.Cl K) x := by
    have := (F.fixingSubgroup.inv_mem hg)
    exact (mem_fixingSubgroup_iff _).1 this _ x.2
  rw [hx]


theorem isOpen_eval (a : HE.Cl K) (P : HE.Cl K → Prop) : IsOpen {g : HE.GK K | P (g a)} := by
  rw [isOpen_iff_forall_mem_open]
  intro g hg
  refine ⟨(fun x => g⁻¹ * x) ⁻¹' (MulAction.stabilizer (HE.GK K) a : Set (HE.GK K)), ?_, ?_, ?_⟩
  · intro x hx
    simp only [Set.mem_preimage, SetLike.mem_coe, MulAction.mem_stabilizer_iff] at hx
    have : g.symm (x a) = a := hx
    have hxa : x a = g a := (AlgEquiv.apply_symm_apply g (x a)).symm.trans (by rw [this])
    show P (x a); rw [hxa]; exact hg
  · exact (stabilizer_isOpen_of_isIntegral a).preimage (continuous_const.mul continuous_id)
  · simp only [Set.mem_preimage, inv_mul_cancel, SetLike.mem_coe]; exact Subgroup.one_mem _

theorem isClosed_eval (a : HE.Cl K) (P : HE.Cl K → Prop) : IsClosed {g : HE.GK K | P (g a)} := by
  rw [← isOpen_compl_iff]
  exact isOpen_eval a (fun y => ¬ P y)

theorem isClosed_inert (w : ValuationSubring (HE.Cl K)) : IsClosed {i : HE.GK K | HE.InertAt i w} := by
  have : {i : HE.GK K | HE.InertAt i w} = (⋂ a, {i : HE.GK K | (i a ∈ w ↔ a ∈ w)}) ∩
      ⋂ a, {i : HE.GK K | a ∈ w → w.valuation (i a - a) < 1} := by
    ext i; simp [HE.InertAt, Set.mem_iInter]
  rw [this]
  exact (isClosed_iInter fun a => isClosed_eval a (fun y => (y ∈ w ↔ a ∈ w))).inter
    (isClosed_iInter fun a => isClosed_eval a (fun y => a ∈ w → w.valuation (y - a) < 1))
end InertiaClosedness
end G
end PadicSections
