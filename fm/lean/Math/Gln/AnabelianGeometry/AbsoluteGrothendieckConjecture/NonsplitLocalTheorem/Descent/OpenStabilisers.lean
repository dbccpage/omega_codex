import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Descent.ActionOnField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.FieldIsomorphisms.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main

namespace AbsoluteGrothendieck.CrossedProductExtension.KernelDescent₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProPCurveIsomorphisms
open AbsoluteGrothendieck.ClassGroupPTorsion (GaM)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem mem_cusp_place_iff_map_mem (hp : p ≠ 2) {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hP : ProP p F)
    (hMS : MarkSys p α β x) {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] {b : Fin n → AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place (Qb p) M}
    {S : Finset (AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place (Qb p) M)} {π0 : GaM M →* F} {ε : ℕ → Qb p} (hGr : CurveSurfaceGroup.Grp p S π0)
    (hEp : CurveSurfaceGroup.Eps p ε) (hCu : CurveSurfaceGroup.IsCuspGeneratorFamily p ε S π0 b x) (hx : ∀ c, x c ≠ 1) {σ : padicAbsGaloisGroup p} {ψ : M ≃+* M}
    {Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M} {φ : F ≃* F} (hs : Semi p σ ψ) (hI : Ind π0 π0 ψ Ψ φ)
    (hK : ∀ c, ∃ t : F, ∀ y : F, y ∈ Cyc (x c) ↔ φ y ∈ Cyc (t * x c * t⁻¹)) (c : Fin n) (z : M) :
    z ∈ (b c).1 ↔ ψ z ∈ (b c).1 := by
  obtain ⟨c', hc'⟩ := (((field_isomorphisms_holds p) M F n x b S π0 ε M F n x b S π0 ε σ ψ hGr hEp hCu hGr hEp hCu hs).2
    Ψ φ hI hx hx).1 c
  obtain ⟨t', ht'⟩ := Fn.exists_mem_cyc_iff_map_mem_cyc_conj (isomorphism_hypotheses_hold p) hGr hEp hCu hGr hEp hCu hI hc'
  obtain ⟨t, ht⟩ := hK c
  have hxc : x c ∈ Cyc (x c) := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
  have h1 := (ht _).1 hxc
  have h2 := (ht' _).1 hxc
  rw [PlaceStabilisers.mem_cyc_conj_iff₄] at h1 h2
  have hne : t⁻¹ * φ (x c) * t ≠ 1 := by
    intro h
    apply hx c
    apply φ.injective
    rw [map_one]
    calc φ (x c) = t * (t⁻¹ * φ (x c) * t) * t⁻¹ := by group
      _ = 1 := by rw [h]; group
  have h3 : (t'⁻¹ * t) * (t⁻¹ * φ (x c) * t) * (t'⁻¹ * t)⁻¹ ∈ Cyc (x c') := by
    have : (t'⁻¹ * t) * (t⁻¹ * φ (x c) * t) * (t'⁻¹ * t)⁻¹ = t'⁻¹ * φ (x c) * t' := by group
    rw [this]
    exact h2
  have := ((cuspDifferenceLowersWeight_holds₂ p hp F g n α β x hP hMS).2.2 c c' (t'⁻¹ * t) _ hne h1 h3).1
  subst this
  exact hc' z

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* Γ)

theorem isOpen_stabilizer_extension_action {G3 : Subgroup (padicAbsGaloisGroup p)} (hG3 : IsOpen (G3 : Set (padicAbsGaloisGroup p))) {s : G3 →* E}
    (hsc : Continuous s) (hπc : Continuous π) (hs : ∀ σ : G3, ((π (s σ) : Γ) : padicAbsGaloisGroup p) = σ)
    {ρ3 : G3 →* MulAut π.ker} (hρ : ∀ (σ : G3) (v : π.ker), ((ρ3 σ v : π.ker) : E) = s σ * v * (s σ)⁻¹)
    {L : Type} [Field L] (ac : E →* RingAut L) (z : L)
    (h3 : ∃ (N : Subgroup π.ker) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set π.ker) ∧
      IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ (e : E) (τ : G3) (u : π.ker), u ∈ N → ((π e : Γ) : padicAbsGaloisGroup p) ∈ U →
        ((π e : Γ) : padicAbsGaloisGroup p) = τ → (∀ y : π.ker, dsK π e y = u * ρ3 τ y * u⁻¹) → ac e z = z) :
    IsOpen {e : E | ac e z = z} := by
  obtain ⟨N, U, hN, hU, hz⟩ := h3
  let H : Subgroup E :=
    { carrier := {e | ac e z = z}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        show ac (a * b) z = z
        rw [map_mul]
        show ac a (ac b z) = z
        rw [show ac b z = z from hb, show ac a z = z from ha]
      inv_mem' := fun {a} ha => by
        show ac a⁻¹ z = z
        conv_lhs => rw [← show ac a z = z from ha]
        show (ac a⁻¹ * ac a) z = z
        rw [← map_mul, inv_mul_cancel, map_one]
        rfl }
  show IsOpen (H : Set E)
  let O : Set E := {e | ((π e : Γ) : padicAbsGaloisGroup p) ∈ G3}
  have hO : IsOpen O := hG3.preimage (continuous_subtype_val.comp hπc)
  let f : O → E := fun e => (e : E) * (s ⟨((π e : Γ) : padicAbsGaloisGroup p), e.2⟩)⁻¹
  have hf : ∀ e : O, f e = (e : E) * (s ⟨((π e : Γ) : padicAbsGaloisGroup p), e.2⟩)⁻¹ := fun _ => rfl
  have hfc : Continuous f := continuous_subtype_val.mul (hsc.comp
    (((continuous_subtype_val.comp hπc).comp continuous_subtype_val).subtype_mk fun e : O => e.2)).inv
  have hfk : ∀ e : O, f e ∈ π.ker := fun e => by
    rw [MonoidHom.mem_ker]
    apply Subtype.ext
    simp [hf, hs]
  let W : Set O := {e | ((π e : Γ) : padicAbsGaloisGroup p) ∈ U ∧ (⟨f e, hfk e⟩ : π.ker) ∈ N}
  have hW : IsOpen W := (hU.preimage ((continuous_subtype_val.comp hπc).comp continuous_subtype_val)).inter
    (hN.preimage (hfc.subtype_mk hfk))
  have h1 : (1 : E) ∈ O := by
    show ((π 1 : Γ) : padicAbsGaloisGroup p) ∈ G3
    simp [G3.one_mem]
  have e1 : (⟨((π 1 : Γ) : padicAbsGaloisGroup p), h1⟩ : G3) = 1 := Subtype.ext (by simp)
  have hf1 : (⟨f ⟨1, h1⟩, hfk _⟩ : π.ker) = 1 := Subtype.ext (by
    show (1 : E) * (s ⟨((π 1 : Γ) : padicAbsGaloisGroup p), h1⟩)⁻¹ = 1
    rw [e1, map_one, inv_one, one_mul])
  refine Subgroup.isOpen_of_mem_nhds H (Filter.mem_of_superset
    ((hO.isOpenMap_subtype_val W hW).mem_nhds ⟨⟨1, h1⟩, ⟨?_, ?_⟩, rfl⟩) ?_)
  · show ((π 1 : Γ) : padicAbsGaloisGroup p) ∈ U
    simp [U.one_mem]
  · show (⟨f ⟨1, h1⟩, hfk _⟩ : π.ker) ∈ N
    rw [hf1]
    exact N.one_mem
  · rintro _ ⟨e, ⟨he1, he2⟩, rfl⟩
    exact hz e ⟨_, e.2⟩ _ he2 he1 rfl fun y => Subtype.ext (by
      simp only [coe_kernelConj, hρ, Subgroup.coe_mul, Subgroup.coe_inv, hf]
      group)

end

end
end AbsoluteGrothendieck.CrossedProductExtension.KernelDescent₂
