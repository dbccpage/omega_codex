import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopLemmas.Part01
import Mathlib.Tactic.Group
import Mathlib.Algebra.Group.TypeTags.Finite
noncomputable section
open Classical
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteLoopLemmas
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private lemma subgroupHom_map_one {A : Type} [Group A] {H : Subgroup G} {f : G → A} (hf : IsContinuousHomOn₂ H f) :
    f 1 = 1 := by
  have h := hf.1 1 H.one_mem 1 H.one_mem
  rw [mul_one] at h
  exact (mul_eq_left.mp h.symm)

private lemma isContinuousHomOn_map_inv₂ {A : Type} [Group A] {H : Subgroup G} {f : G → A} (hf : IsContinuousHomOn₂ H f)
    {x : G} (hx : x ∈ H) : f x⁻¹ = (f x)⁻¹ := by
  have h := hf.1 x⁻¹ (H.inv_mem hx) x hx
  rw [inv_mul_cancel, subgroupHom_map_one hf] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem hm_eqOn_cl_of_eqOn {A : Type} [Group A] {H : Subgroup G} {S : Set G} (hH : H = cl S)
    {f g : G → A} (hf : IsContinuousHomOn₂ H f) (hg : IsContinuousHomOn₂ H g) (h : ∀ s ∈ S, f s = g s) : ∀ x ∈ H, f x = g x := by
  have hHc : IsClosed (H : Set G) := by rw [hH]; exact Subgroup.isClosed_topologicalClosure _
  let E : Subgroup G :=
    { carrier := {x | x ∈ H ∧ f x = g x}
      mul_mem' := fun {a b} ha hb =>
        ⟨H.mul_mem ha.1 hb.1, by rw [hf.1 a ha.1 b hb.1, hg.1 a ha.1 b hb.1, ha.2, hb.2]⟩
      one_mem' := ⟨H.one_mem, by rw [subgroupHom_map_one hf, subgroupHom_map_one hg]⟩
      inv_mem' := fun {a} ha => ⟨H.inv_mem ha.1, by rw [isContinuousHomOn_map_inv₂ hf ha.1, isContinuousHomOn_map_inv₂ hg ha.1, ha.2]⟩ }
  have hEc : IsClosed (E : Set G) := by
    have h1 : IsClosed {x : H | f x = g x} := by
      rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro x hx
      refine ⟨(fun u : H => x⁻¹ * u) ⁻¹' ({u : H | f u = 1} ∩ {u : H | g u = 1}), ?_, ?_, ?_⟩
      · intro u hu hEq
        apply hx
        have a1 : f ((x⁻¹ * u : H) : G) = 1 := hu.1
        have a2 : g ((x⁻¹ * u : H) : G) = 1 := hu.2
        have e : ((x * (x⁻¹ * u) : H) : G) = u := by simp
        have kf := hf.1 x x.2 _ (x⁻¹ * u).2
        have kg := hg.1 x x.2 _ (x⁻¹ * u).2
        rw [a1, mul_one] at kf
        rw [a2, mul_one] at kg
        have hu' : f u = g u := hEq
        show f x = g x
        rw [← kf, ← kg]
        have e' : (x : G) * ((x⁻¹ * u : H) : G) = u := e
        rw [e']
        exact hu'
      · exact (hf.2.inter hg.2).preimage (continuous_const.mul continuous_id)
      · show f ((x⁻¹ * x : H) : G) = 1 ∧ g ((x⁻¹ * x : H) : G) = 1
        rw [inv_mul_cancel]
        exact ⟨subgroupHom_map_one hf, subgroupHom_map_one hg⟩
    have h2 := h1.trans hHc
    convert h2 using 1
    ext x
    constructor
    · intro hx; exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨a.2, ha⟩
  have hle : cl S ≤ E := by
    apply Subgroup.topologicalClosure_minimal _ _ hEc
    rw [Subgroup.closure_le]
    intro s hs
    refine ⟨?_, h s hs⟩
    rw [hH]
    exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hs)
  intro x hx
  rw [hH] at hx
  exact (hle hx).2

theorem isContinuousHomOn_map_conj {A : Type} [CommGroup A] {H : Subgroup G} {f : G → A} (hf : IsContinuousHomOn₂ H f) {g x : G}
    (hg : g ∈ H) (hx : x ∈ H) : f (g * x * g⁻¹) = f x := by
  rw [hf.1 _ (H.mul_mem hg hx) _ (H.inv_mem hg), hf.1 _ hg _ hx, isContinuousHomOn_map_inv₂ hf hg,
    mul_right_comm, mul_inv_cancel, one_mul]

theorem Fr_closed {ι : Type} {H : Subgroup G} {y : ι → G} (h : Fr H y) : IsClosed (H : Set G) := by
  rw [h.1]; exact Subgroup.isClosed_topologicalClosure _

theorem Fr_mem {ι : Type} {H : Subgroup G} {y : ι → G} (h : Fr H y) (i : ι) : y i ∈ H := by
  rw [h.1]; exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨i, rfl⟩)

theorem eq_of_conj_of_isFreeProfiniteOn {ι : Type} {H : Subgroup G} {y : ι → G} (h : Fr H y) {i j : ι}
    (hc : IsConjugateIn H (y i) (y j)) : i = j := by
  by_contra hij
  have : Finite (MultiplicativeZMod 2) := inferInstanceAs (Finite (Multiplicative (ZMod 2)))
  obtain ⟨χ, hχ, hy⟩ := h.2 (MultiplicativeZMod 2) (fun k => if k = i then Multiplicative.ofAdd 1 else 1)
  obtain ⟨g, hg, he⟩ := hc
  have := isContinuousHomOn_map_conj hχ hg (Fr_mem h j)
  rw [← he, hy, hy, if_pos rfl, if_neg (Ne.symm hij)] at this
  exact absurd this (by decide)

variable {J : Type} [Fintype J] {P Th Γ : Subgroup G} {y : J → G}
theorem Base.norm (hB : Base P Th Γ y) : ∀ g ∈ Γ, ∀ p ∈ P, g * p * g⁻¹ ∈ P := by
  intro g hg
  let K : Subgroup G := P.comap (MulAut.conj g).toMonoidHom
  have hK : ∀ x, x ∈ K ↔ g * x * g⁻¹ ∈ P := fun x => by
    simp only [K, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  have hKc : IsClosed (K : Set G) := by
    have : (K : Set G) = (fun x => g * x * g⁻¹) ⁻¹' (P : Set G) := by
      ext x; exact hK x
    rw [this]
    exact (Fr_closed hB.fr).preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have hle : cl (Set.range y) ≤ K := by
    apply Subgroup.topologicalClosure_minimal _ _ hKc
    rw [Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, hK]
    obtain ⟨p, hp, he⟩ := hB.cls g hg j
    rw [he]
    exact P.mul_mem (P.mul_mem hp (Fr_mem hB.fr j)) (P.inv_mem hp)
  intro p hp
  have hp' : p ∈ cl (Set.range y) := by rw [← hB.fr.1]; exact hp
  exact (hK p).mp (hle hp')

theorem Base.mem_inf_of_subgroupGeneratorCondition (hB : Base P Th Γ y) {j : J} {z : G} (hz : SubgroupGeneratorCondition P Th y j z) : z ∈ Th ⊓ P := by
  obtain ⟨hT, p, hp, rfl⟩ := hz
  exact Subgroup.mem_inf.mpr ⟨hT, P.mul_mem (P.mul_mem hp (Fr_mem hB.fr j)) (P.inv_mem hp)⟩

theorem Base.subgroupGeneratorCondition_conj (hB : Base P Th Γ y) {j : J} {z g : G} (hz : SubgroupGeneratorCondition P Th y j z) (hg : g ∈ Th) :
    SubgroupGeneratorCondition P Th y j (g * z * g⁻¹) := by
  obtain ⟨hT, p, hp, rfl⟩ := hz
  refine ⟨Th.mul_mem (Th.mul_mem hg hT) (Th.inv_mem hg), ?_⟩
  obtain ⟨q, hq, he⟩ := hB.cls (g * p) (Γ.mul_mem (hB.TΓ hg) (hB.PΓ hp)) j
  refine ⟨q, hq, ?_⟩
  rw [← he]; group

theorem Base.index_eq_of_cj_sup_inf (hB : Base P Th Γ y) (W : Subgroup G) {j j0 : J} {z ys : G}
    (hs : SubgroupGeneratorCondition P Th y j0 ys) (hz : SubgroupGeneratorCondition P Th y j z) (hc : IsConjugateIn (Th ⊔ (P ⊓ W)) z ys) : j = j0 := by
  obtain ⟨_, p, hp, rfl⟩ := hs
  obtain ⟨_, q', hq', hz'⟩ := hz
  obtain ⟨h, hh, hzh⟩ := hc
  have hhΓ : h ∈ Γ := (sup_le hB.TΓ (inf_le_left.trans hB.PΓ)) hh
  obtain ⟨q, hq, he⟩ := hB.cls (h * p) (Γ.mul_mem hhΓ (hB.PΓ hp)) j0
  apply eq_of_conj_of_isFreeProfiniteOn hB.fr
  refine ⟨q'⁻¹ * q, P.mul_mem (P.inv_mem hq') hq, ?_⟩
  have e2 : q' * y j * q'⁻¹ = q * y j0 * q⁻¹ := by
    rw [← hz', hzh, ← he]; group
  calc y j = q'⁻¹ * (q' * y j * q'⁻¹) * q' := by group
    _ = q'⁻¹ * q * y j0 * (q'⁻¹ * q)⁻¹ := by rw [e2]; group
end PadicSections.GrothendieckTeichmullerTheory.ProfiniteLoopLemmas
