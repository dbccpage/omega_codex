import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.Statement02
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.CharacterOperations

open NumberField Filter RamanujanSelberg
open Automorphic (IsChar)
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.Soluble
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.Local (lr sm Sliced)
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.NoTransfers (IsCuspidalSystemOfRank sysOf)
open GeneralLinearForms.ProductsFromTransfers (tn)
open GeneralLinearForms.WhittakerExponentBound (ind)
open Module (finrank)

namespace Stages
variable {G : Type} [Group G] {H : Subgroup G}

open Matrix _root_.GeneralLinearForms.Unique _root_.GeneralLinearForms.Unique.OpsP in
theorem induce [TopologicalSpace G] [IsTopologicalGroup G] [Fintype (G ⧸ H)] {f : G → ℂ} (o : IsOpen (H : Set G)) {d} (h : IsChar d fun u : H => f u)
    (z : ∀ g ∉ H, f g = 0) : ∃ e, IsChar e fun g => ∑ c : G ⧸ H, f (c.out⁻¹ * g * c.out) := by
  obtain ⟨ρ, cρ, e⟩ := Automorphic.isChar_iff.1 h
  let ρ : ModelCorollaries.Statement.Rep H d := ⟨ρ, cρ⟩
  let π : G →* Matrix (G ⧸ H) (G ⧸ H) (Mat d) := ⟨⟨fun g => .of fun a b => ex ρ (a.out⁻¹ * g * b.out), by
    refine Matrix.ext fun a b => ?_
    by_cases q : a = b
    · subst q; simp [ex_of ρ H.one_mem]; exact map_one ρ
    · rw [of_apply, one_apply_ne q, mul_one, ex_of_not ρ (QuotientGroup.eq.not.1 (by simpa))]⟩, fun g h => by
    refine Matrix.ext fun a b => ?_
    simpa only [mul_apply, of_apply, mul_assoc] using (sum_ex ρ (x := a.out⁻¹ * g) (y := h * b.out)).symm⟩
  obtain ⟨n, σ, hσ⟩ := isUnitaryCharacter_trace ((compRingEquiv _ _ ℂ).toMonoidHom.comp π)
    (continuous_matrix fun a b => ((continuous_ex ρ o).comp (by fun_prop : Continuous fun g => a.1.out⁻¹ * g * b.1.out)).matrix_elem a.2 b.2) fun g => by
      ext a b
      show (ex ρ (b.1.out⁻¹ * g * a.1.out))ᴴ a.2 b.2 = ex ρ (a.1.out⁻¹ * g⁻¹ * b.1.out) a.2 b.2
      rw [← ex_inv]; simp [mul_assoc]
  refine ⟨n, Automorphic.isChar_iff.2 ⟨σ.toMonoidHom, σ.continuous, fun g => (congrFun hσ g).trans ?_⟩⟩
  rw [trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  show (ex ρ (c.out⁻¹ * g * c.out)).trace = _
  by_cases k : c.out⁻¹ * g * c.out ∈ H
  · rw [ex_of ρ k]; exact e ⟨_, k⟩
  · rw [ex_of_not ρ k, trace_zero, z _ k]

theorem reps {H' : Subgroup G} {y : G} (m : ∀ u ∈ H', y⁻¹ * u * y ∈ H) (J : Subgroup H) (hJ : ∀ h : H, h ∈ J ↔ y * h * y⁻¹ ∈ H') :
    Function.Bijective fun x : (G ⧸ H) × (H ⧸ J) => ((x.1.out * x.2.out * y⁻¹ : G) : G ⧸ H') := by
  refine ⟨fun ⟨c, b⟩ ⟨c', b'⟩ e => ?_, fun g => ?_⟩
  · have e := QuotientGroup.eq.1 e
    obtain rfl : c = c' := by
      rw [← c.out_eq, ← c'.out_eq]
      refine QuotientGroup.eq.2 ?_
      simpa [mul_assoc] using mul_mem (mul_mem b.out.2 (m _ e)) (inv_mem b'.out.2)
    refine Prod.ext rfl ?_
    show b = b'
    rw [← b.out_eq, ← b'.out_eq]
    exact QuotientGroup.eq.2 ((hJ _).2 (by simpa [mul_assoc] using e))
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H (g * y)
    obtain ⟨j, e'⟩ := QuotientGroup.mk_out_eq_mul J h⁻¹
    refine ⟨(↑(g * y), ↑h⁻¹), (QuotientGroup.eq.2 ?_).symm⟩
    simpa [e, e', mul_assoc] using (hJ _).1 j.2

theorem ind_reps {Z : GaussianFoundations.Flow} {H : Subgroup Z} {ι : Type} [Fintype ι] (r : ι → Z) (b : Function.Bijective fun i => (r i : Z ⧸ H)) {f : H → ℂ}
    (c : ∀ g k, f (k * g * k⁻¹) = f g) (z : Z) : Automorphic.ind f z = ∑ i, extend f ((r i)⁻¹ * z * r i) := by
  have := Fintype.ofBijective _ b
  rw [Automorphic.Curve.ind_eq]
  refine (Fintype.sum_bijective _ b _ _ fun i => ?_).symm
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H (r i)
  rw [e, show (r i * h)⁻¹ * z * (r i * h) = h⁻¹ * ((r i)⁻¹ * z * r i) * h by simp [mul_assoc]]
  generalize (r i)⁻¹ * z * r i = x
  by_cases k : x ∈ H
  · have k' := mul_mem (mul_mem (inv_mem h.2) k) h.2
    simp only [extend, k, InvMemClass.coe_inv, k', dite_true]
    exact (c ⟨x, k⟩ h⁻¹).symm.trans (congrArg f (Subtype.ext (by simp)))
  · simp [extend, k, H.mul_mem_cancel_left, H.mul_mem_cancel_right]
end Stages

theorem s_stages : St_stages := by
  intro Z H H' y o o' fi m d ψ c
  let a : H →* Z := (MulAut.conj y).toMonoidHom.comp H.subtype
  have ca : Continuous a := show Continuous fun u : H => y * u * y⁻¹ by fun_prop
  let J := H'.comap a
  have b := Stages.reps m J fun _ => .rfl
  have := Finite.of_injective _ b.1
  have : Fintype (Z ⧸ H) := @Fintype.ofFinite _ (Finite.prod_left (H ⧸ J))
  have : Fintype (H ⧸ J) := @Fintype.ofFinite _ (Finite.prod_right (Z ⧸ H))
  obtain ⟨e, he⟩ := Stages.induce (H := J) (f := fun h => extend ψ (a h)) (o'.preimage ca) (d := d) (by
    convert c.comp ((a.comp J.subtype).codRestrict _ fun u => u.2) ((ca.comp continuous_subtype_val).subtype_mk _) using 2 with u
    exact dite_eq_left u.2) fun g hg => dite_eq_right hg
  refine ⟨e, ⟨_, he.continuous⟩, he, fun n φ φ' cφ t => funext fun z => ?_⟩
  have t' : ∀ u : H', φ' u = φ ⟨_, m u u.2⟩ := fun u => by simpa [extend, m u u.2] using t u u.2
  rw [Stages.ind_reps _ b (f := ⇑(ψ * φ')) fun g k => ?_, Automorphic.Curve.ind_eq, Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun s _ => ?_
    simp only [show ∀ h : Z, (s.out * h * y⁻¹)⁻¹ * z * (s.out * h * y⁻¹) = y * (h⁻¹ * (s.out⁻¹ * z * s.out) * h) * y⁻¹ from fun h => by group]
    generalize s.out⁻¹ * z * s.out = x
    by_cases k : x ∈ H
    · rw [extend, dite_eq_left k, ContinuousMap.mul_apply, ContinuousMap.coe_mk, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      show extend ψ (y * (s.out.1⁻¹ * x * s.out.1) * y⁻¹) * _ = _
      unfold extend
      split_ifs with l
      · rw [ContinuousMap.mul_apply, t', ← cφ.map_conj ⟨x, k⟩ s.out⁻¹]
        congr 2; ext; simp [mul_assoc]
      · exact zero_mul _
    · rw [extend, dite_eq_right k]
      refine (Finset.sum_eq_zero fun s _ => dite_eq_right fun l => k ?_).symm
      simpa [mul_assoc, H.mul_mem_cancel_left, H.mul_mem_cancel_right] using m _ l
  · rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, c.map_conj, t', t', ← cφ.map_conj ⟨_, m g g.2⟩ ⟨_, m k k.2⟩]
    congr 2; ext; simp [mul_assoc]

end GeneralLinearForms.Soluble
