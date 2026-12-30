import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Assembly.NodeFamilyGraph
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.RelatorNormalForm.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.FreeSystems.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.FreeSystems.CountInDouble
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.SharpCount.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SectionConsequences.Section

namespace AbsoluteGrothendieck.ProPTreeDecomposition.MarkedVertexGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem additive_padicInt_eq_toZMod_mul (φ : ℤ_[p] → ZMod p) (hφ : ∀ a b, φ (a + b) = φ a + φ b) (u : ℤ_[p]) :
    φ u = PadicInt.toZMod u * φ 1 := by
  let A : ℤ_[p] →+ ZMod p := AddMonoidHom.mk' φ hφ
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ZMod p) = PadicInt.toZMod u := ⟨_, ZMod.natCast_zmod_val _⟩
  have h0 : PadicInt.toZMod (u - (n : ℤ_[p])) = 0 := by
    rw [map_sub, map_natCast, hn, sub_self]
  have h1 : u - (n : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZMod (p := p)) := h0
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h1
  obtain ⟨w, hw⟩ := h1
  have hu : u = (n : ℤ_[p]) + (p : ℤ_[p]) * w := by rw [← hw]; ring
  have e1 : φ (n : ℤ_[p]) = (n : ZMod p) * φ 1 := by
    have := map_nsmul A n 1
    simpa [A, nsmul_eq_mul] using this
  have e2 : φ ((p : ℤ_[p]) * w) = 0 := by
    have := map_nsmul A p w
    simp only [A, AddMonoidHom.mk'_apply, nsmul_eq_mul] at this
    rw [this, ZMod.natCast_self, zero_mul]
  rw [← hn, hu, hφ, e1, e2, add_zero]

theorem padicInt_additive_eq_mul_apply_one (φ : ℤ_[p] → ℤ_[p]) (hc : Continuous φ) (hφ : ∀ a b, φ (a + b) = φ a + φ b)
    (u : ℤ_[p]) : φ u = u * φ 1 := by
  let A : ℤ_[p] →+ ℤ_[p] := AddMonoidHom.mk' φ hφ
  have hcl : IsClosed {u : ℤ_[p] | φ u = u * φ 1} :=
    isClosed_eq hc (continuous_id.mul continuous_const)
  refine PadicInt.denseRange_natCast.induction_on u hcl fun m => ?_
  have := map_nsmul A m 1
  simpa [A, nsmul_eq_mul] using this

theorem toZMod_units_ne_zero (u : ℤ_[p]ˣ) : PadicInt.toZMod (u : ℤ_[p]) ≠ 0 :=
  (u.isUnit.map PadicInt.toZMod).ne_zero

section
variable {F : Type} [Group F] [TopologicalSpace F]

def extendByZeroFromSubgroup {A : Type} [Zero A] (G : Subgroup F) (l : G → A) : F → A := by
  classical exact fun x => if h : x ∈ G then l ⟨x, h⟩ else 0

theorem extendByZeroFromSubgroup_coe {A : Type} [Zero A] (G : Subgroup F) (l : G → A) (x : G) :
    extendByZeroFromSubgroup G l x = l x := by
  unfold extendByZeroFromSubgroup
  rw [dif_pos x.2]

theorem ext_homP (G : Subgroup F) (l : G → ZMod p) (hl : l ∈ locallyConstantHomsZMod p G) :
    isLocallyConstantHomZMod p G (extendByZeroFromSubgroup G l) := by
  have he : (fun x : G => extendByZeroFromSubgroup G l x) = l := funext fun x => extendByZeroFromSubgroup_coe G l x
  refine ⟨by rw [he]; exact hl.1, fun x hx y hy => ?_⟩
  show extendByZeroFromSubgroup G l ((⟨x, hx⟩ * ⟨y, hy⟩ : G) : F) = extendByZeroFromSubgroup G l (⟨x, hx⟩ : G) + extendByZeroFromSubgroup G l (⟨y, hy⟩ : G)
  rw [extendByZeroFromSubgroup_coe G l ⟨x, hx⟩, extendByZeroFromSubgroup_coe G l ⟨y, hy⟩, extendByZeroFromSubgroup_coe G l (⟨x, hx⟩ * ⟨y, hy⟩)]
  exact hl.2 _ _

theorem ext_isHom (G : Subgroup F) (l : G → ℤ_[p]) (hl : IsHom p (⊤ : Subgroup G) l) :
    IsHom p G (extendByZeroFromSubgroup G l) := by
  have he : (fun x : G => extendByZeroFromSubgroup G l x) = l := funext fun x => extendByZeroFromSubgroup_coe G l x
  have hc : Continuous l := by
    have := hl.1
    rwa [Subgroup.coe_top, continuousOn_univ] at this
  refine ⟨continuousOn_iff_continuous_domRestrict.2 ?_, fun x hx y hy => ?_⟩
  · show Continuous fun x : G => extendByZeroFromSubgroup G l x
    rw [he]; exact hc
  · show extendByZeroFromSubgroup G l ((⟨x, hx⟩ * ⟨y, hy⟩ : G) : F) = extendByZeroFromSubgroup G l (⟨x, hx⟩ : G) + extendByZeroFromSubgroup G l (⟨y, hy⟩ : G)
    rw [extendByZeroFromSubgroup_coe G l ⟨x, hx⟩, extendByZeroFromSubgroup_coe G l ⟨y, hy⟩, extendByZeroFromSubgroup_coe G l (⟨x, hx⟩ * ⟨y, hy⟩)]
    exact hl.2 _ (Subgroup.mem_top _) _ (Subgroup.mem_top _)

theorem restrict_mem_modPHom (G : Subgroup F) (h : F → ZMod p) (hh : isLocallyConstantHomZMod p G h) :
    (fun x : G => h x) ∈ locallyConstantHomsZMod p G :=
  ⟨hh.1, fun x y => hh.2 x x.2 y y.2⟩

variable [IsTopologicalGroup F]

theorem cyc_le_of_isClosed₃ {G : Subgroup F} (hG : IsClosed (G : Set F)) {c : F} (hc : c ∈ G) : Cyc c ≤ G :=
  Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 hc) hG

theorem exists_padicPower_in_closed_subgroup [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (hP : ProP p F) {G : Subgroup F}
    (hG : IsClosed (G : Set F)) {c : F} (hc : c ∈ G) :
    ∃ E : Multiplicative ℤ_[p] →* G, Continuous E ∧ (E (Multiplicative.ofAdd 1) : F) = c ∧
      ∀ u : ℤ_[p]ˣ, Cyc (E (Multiplicative.ofAdd (u : ℤ_[p])) : F) = Cyc c := by
  obtain ⟨e, he, he1, -⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.exists_padicInt_hom_range_cyc p hP c
  have hmem : ∀ u, e u ∈ G := fun u => by
    have := AbsoluteGrothendieck.ProPTreeDecomposition.Top.padicPower_mul_mem_cyc p e he 1 (Multiplicative.toAdd u)
    rw [mul_one, ofAdd_toAdd, he1] at this
    exact cyc_le_of_isClosed₃ hG hc this
  refine ⟨e.codRestrict G hmem, ?_, he1, fun u => ?_⟩
  · show Continuous fun u => (⟨e u, hmem u⟩ : G)
    exact he.subtype_mk hmem
  · show Cyc (e (Multiplicative.ofAdd (u : ℤ_[p]))) = Cyc c
    refine le_antisymm (AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.cyc_le_cyc_of_mem ?_) (AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.cyc_le_cyc_of_mem ?_)
    · have := AbsoluteGrothendieck.ProPTreeDecomposition.Top.padicPower_mul_mem_cyc p e he 1 (u : ℤ_[p])
      rwa [mul_one, he1] at this
    · have := AbsoluteGrothendieck.ProPTreeDecomposition.Top.padicPower_mul_mem_cyc p e he (u : ℤ_[p]) ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
      rwa [Units.inv_mul, he1] at this
end

section
variable {X : Type} [Group X] (E : Multiplicative ℤ_[p] →* X)

theorem along_fp (T : X → ZMod p)
    (hT : ∀ a b : ℤ_[p], T (E (Multiplicative.ofAdd (a + b))) =
      T (E (Multiplicative.ofAdd a)) + T (E (Multiplicative.ofAdd b))) (u : ℤ_[p]) :
    T (E (Multiplicative.ofAdd u)) = PadicInt.toZMod u * T (E (Multiplicative.ofAdd 1)) :=
  additive_padicInt_eq_toZMod_mul p (fun a => T (E (Multiplicative.ofAdd a))) hT u

theorem hom_fp (T : X → ZMod p) (hT : ∀ a b, T (a * b) = T a + T b) (u : ℤ_[p]) :
    T (E (Multiplicative.ofAdd u)) = PadicInt.toZMod u * T (E (Multiplicative.ofAdd 1)) :=
  along_fp p E T (fun a b => by rw [ofAdd_add, map_mul, hT]) u

theorem hom_padicPow_eq_mul [TopologicalSpace X] (hE : Continuous E) (l : X → ℤ_[p]) (hc : Continuous l)
    (hl : ∀ a b, l (a * b) = l a + l b) (u : ℤ_[p]) :
    l (E (Multiplicative.ofAdd u)) = u * l (E (Multiplicative.ofAdd 1)) :=
  padicInt_additive_eq_mul_apply_one p (fun a => l (E (Multiplicative.ofAdd a))) (hc.comp (hE.comp continuous_ofAdd))
    (fun a b => by rw [ofAdd_add, map_mul, hl]) u
end

theorem sum_flags_at_vertex_eq_sum_equiv {A : Type} [AddCommMonoid A] {k R : ℕ} (ωs : Fin k × Bool → Fin R) (ω : Fin R) {n : ℕ}
    (φ : Fin n ≃ {f : Fin k × Bool // ωs f = ω}) (G : Fin k × Bool → A) :
    ∑ f ∈ Finset.univ.filter (fun f => ωs f = ω), G f = ∑ e, G (φ e) := by
  rw [Finset.sum_subtype (Finset.univ.filter (fun f => ωs f = ω)) (p := fun f => ωs f = ω)
    (fun x => by simp)]
  exact (Equiv.sum_comp φ (fun x => G x)).symm
end
end AbsoluteGrothendieck.ProPTreeDecomposition.MarkedVertexGroups
