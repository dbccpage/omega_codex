import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGenus.PrescribedOrders
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Axioms
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.GroupDatum

noncomputable section

namespace PadicSections
namespace G
namespace PrescribedOrdersModN

open B

theorem pat {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] (hF : IsFunField k F)
    {n : ℕ} (hn : 1 ≤ n) (hdiv : ∀ x : PicardZero k F, ∃ y : PicardZero k F, n • y = x)
    (S' : Finset (HPlace k F)) (w : HPlace k F → ZMod n) (hw : ∑ V ∈ S', w V = 0) :
    ∃ f ∈ twU k F S' n, ∃ D : HDiv k F, IsDivOf k F (f : F) D ∧
      ∀ V ∈ S', ((D V : ℤ) : ZMod n) = w V := by
  obtain ⟨-, hU, hD, -, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base k F hF
  let v : S' → ZMod n := fun V => w V.1
  have hv : v ∈ (coordinateSumHom S' n).ker := by
    rw [AddMonoidHom.mem_ker, coordinateSumHom_apply]
    rw [← hw]
    exact Finset.sum_coe_sort S' w
  obtain ⟨f, hf, hfv⟩ := exists_orderResidueHom_eq_of_sum_eq_zero hU hD hdeg1 hdiv hn v hv
  refine ⟨f, hf, unitDivisor k F hD f, unitDivisor_spec hD f, fun V hV => ?_⟩
  have := congrFun hfv ⟨V, hV⟩
  rw [orderResidueHom_apply] at this
  exact this

theorem evalZero {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (H : Subgroup G) (hH : IsOpen (H : Set G)) {m : ℕ} (ch : H →* Multiplicative (ZMod m))
    (hch : IsOpen (ch.ker : Set H)) (si si' : G)
    (hcl : (Subgroup.zpowers si).topologicalClosure = (Subgroup.zpowers si').topologicalClosure)
    (h0 : sdEval H ch (placeElement₂ H si' 1) = 0) : sdEval H ch (placeElement₂ H si 1) = 0 := by
  classical
  have hfin : H.index ≠ 0 := by
    have := Subgroup.quotient_finite_of_isOpen H hH
    exact Subgroup.index_ne_zero_of_finite
  set P : Set ℕ := {e : ℕ | 1 ≤ e ∧ si' ^ e ∈ H} with hPd
  have hP : P.Nonempty := by
    obtain ⟨n, hn, -, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hfin si'
    exact ⟨n, hn, hmem⟩
  have he' : sInf P ∈ P := Nat.sInf_mem hP
  set e' := sInf P with he'd
  have hpl : placeElement₂ H si' 1 = si' ^ e' := by
    simp only [placeElement₂, one_mul, inv_one, mul_one]
    rfl
  have hmin : ∀ e, 1 ≤ e → si' ^ e ∈ H → e' ≤ e := fun e h1 h2 => Nat.sInf_le ⟨h1, h2⟩
  have hx' : si' ^ e' ∈ H := he'.2
  have he1 : 1 ≤ e' := he'.1
  let K1 : Subgroup G := ch.ker.map H.subtype
  have hK1o : IsOpen (K1 : Set G) := by
    rw [Subgroup.coe_map]
    exact hH.isOpenMap_subtype_val _ hch
  have hK1c : IsClosed (K1 : Set G) := Subgroup.isClosed_of_isOpen K1 hK1o
  have hgen : si' ^ e' ∈ K1 := by
    refine ⟨⟨si' ^ e', hx'⟩, ?_, rfl⟩
    rw [hpl] at h0
    unfold sdEval at h0
    rw [dif_pos hx'] at h0
    show ch ⟨si' ^ e', hx'⟩ = 1
    exact toAdd_eq_zero.1 h0
  have hz : ∀ m : ℤ, si' ^ m ∈ H → si' ^ m ∈ K1 := by
    intro m hm
    have hq : si' ^ m = (si' ^ e') ^ (m / (e' : ℤ)) * si' ^ (m % (e' : ℤ)) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add, Int.mul_ediv_add_emod]
    have hr : si' ^ (m % (e' : ℤ)) ∈ H := by
      have : si' ^ (m % (e' : ℤ)) = ((si' ^ e') ^ (m / (e' : ℤ)))⁻¹ * si' ^ m := by
        rw [hq]; group
      rw [this]
      exact H.mul_mem (H.inv_mem (H.zpow_mem hx' _)) hm
    have hr0 : m % (e' : ℤ) = 0 := by
      by_contra hne
      have hnn : 0 ≤ m % (e' : ℤ) := Int.emod_nonneg _ (by omega)
      have hpos : 0 < m % (e' : ℤ) := lt_of_le_of_ne hnn (Ne.symm hne)
      have hlt : m % (e' : ℤ) < e' := Int.emod_lt_of_pos _ (by omega)
      have hm2 : si' ^ (m % (e' : ℤ)).toNat ∈ H := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hnn]; exact hr
      have := hmin (m % (e' : ℤ)).toNat (by omega) hm2
      omega
    rw [hq, hr0, zpow_zero, mul_one]
    exact K1.zpow_mem hgen _
  have hpl2 : placeElement₂ H si 1 = si ^ sInf {e : ℕ | 1 ≤ e ∧ si ^ e ∈ H} := by
    simp only [placeElement₂, one_mul, inv_one, mul_one]
  rw [hpl2]
  set x := si ^ sInf {e : ℕ | 1 ≤ e ∧ si ^ e ∈ H} with hxd
  unfold sdEval
  split_ifs with hxH
  · have hxK : x ∈ K1 := by
      by_contra hxK
      have hxc : x ∈ closure ((Subgroup.zpowers si') : Set G) := by
        rw [← Subgroup.topologicalClosure_coe, ← hcl, Subgroup.topologicalClosure_coe]
        exact subset_closure (Subgroup.npow_mem_zpowers si _)
      have hU : IsOpen ((H : Set G) ∩ (K1 : Set G)ᶜ) := hH.inter hK1c.isOpen_compl
      obtain ⟨y, ⟨hyH, hyK⟩, hyz⟩ := mem_closure_iff.1 hxc _ hU ⟨hxH, hxK⟩
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hyz
      exact hyK (hz m hyH)
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.1 hxK
    have hyeq : y = ⟨x, hxH⟩ := Subtype.ext hyx
    rw [hyeq, MonoidHom.mem_ker] at hy
    rw [hy]
    rfl
  · rfl

end PrescribedOrdersModN
end G
end PadicSections
