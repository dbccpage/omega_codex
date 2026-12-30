import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Defs

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.Cv
open Polynomial
noncomputable section

def ComplexPoints₂ (R : Type) [CommRing R] [Algebra ℂ R] : Type := R →ₐ[ℂ] ℂ

namespace ComplexPoints₂
variable {R : Type} [CommRing R] [Algebra ℂ R]

def toA (P : ComplexPoints₂ R) : R →ₐ[ℂ] ℂ := P
def ofA (P : R →ₐ[ℂ] ℂ) : ComplexPoints₂ R := P

@[simp] theorem toA_ofA (P : R →ₐ[ℂ] ℂ) : (ofA P).toA = P := rfl

instance instTopologicalSpace : TopologicalSpace (ComplexPoints₂ R) :=
  TopologicalSpace.induced (fun P : ComplexPoints₂ R => fun f : R => P.toA f) inferInstance

theorem cont_ev (f : R) : Continuous fun P : ComplexPoints₂ R => P.toA f :=
  (continuous_apply f).comp continuous_induced_dom

theorem cont_to {Y : Type} [TopologicalSpace Y] {F : Y → ComplexPoints₂ R} (h : ∀ f : R, Continuous fun y => (F y).toA f) :
    Continuous F :=
  continuous_induced_rng.2 (continuous_pi h)

theorem ext' {P Q : ComplexPoints₂ R} (h : ∀ f : R, P.toA f = Q.toA f) : P = Q :=
  show P.toA = Q.toA from AlgHom.ext h

end ComplexPoints₂

variable {R : Type} [CommRing R] [Algebra ℂ R] {G : Type} [Group G]

theorem even_of_sec [Finite G] [TopologicalSpace G] [DiscreteTopology G] {ρ : G →* (R ≃ₐ[ℂ] R)} {x : R}
    {D : Finset ℂ} (hS : Setup ρ x D) {U : Set ℂ} (hU : IsOpen U) (hUD : ∀ u ∈ U, u ∉ D)
    (s : ℂ → (R →ₐ[ℂ] ℂ)) (hs : ∀ u ∈ U, s u x = u) (cs : ∀ f : R, ContinuousOn (fun u => s u f) U)
    {z : ℂ} (hz : z ∈ U) : IsEvenlyCovered (fun P : ComplexPoints₂ R => P.toA x) z G := by
  set p : ComplexPoints₂ R → ℂ := fun P => P.toA x with hp
  have pc : Continuous p := ComplexPoints₂.cont_ev x
  have hrel : ∀ Q : p ⁻¹' U, ∃! g : G, Rel ρ g (s (p Q)) Q.1.toA := fun Q =>
    hS.trans _ _ (hs _ Q.2) (by rw [hs _ Q.2]; exact hUD _ Q.2)
  let idx : p ⁻¹' U → G := fun Q => (hrel Q).exists.choose
  have idx_spec : ∀ Q, Rel ρ (idx Q) (s (p Q)) Q.1.toA := fun Q => (hrel Q).exists.choose_spec
  have idx_iff : ∀ Q g, idx Q = g ↔ Rel ρ g (s (p Q)) Q.1.toA := fun Q g =>
    ⟨fun h => h ▸ idx_spec Q, fun h => (hrel Q).unique (idx_spec Q) h⟩
  have hcl : ∀ g : G, IsClosed {Q : p ⁻¹' U | Rel ρ g (s (p Q)) Q.1.toA} := by
    intro g
    simp only [Rel]
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun f => isClosed_eq ((ComplexPoints₂.cont_ev f).comp continuous_subtype_val) ?_
    exact (cs (ρ g f)).comp_continuous (pc.comp continuous_subtype_val) fun Q => Q.2
  have idx_cont : Continuous idx := by
    refine continuous_discrete_rng.2 fun g => ?_
    have : idx ⁻¹' {g} = {Q : p ⁻¹' U | Rel ρ g (s (p Q)) Q.1.toA} := by
      ext Q; exact idx_iff Q g
    rw [this, ← isClosed_compl_iff]
    have hc : {Q : p ⁻¹' U | Rel ρ g (s (p Q)) Q.1.toA}ᶜ =
        ⋃ g' : {g' : G // g' ≠ g}, {Q : p ⁻¹' U | Rel ρ g'.1 (s (p Q)) Q.1.toA} := by
      ext Q
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hQ
        refine ⟨⟨idx Q, fun h => hQ (h ▸ idx_spec Q)⟩, idx_spec Q⟩
      · rintro ⟨⟨g', hg'⟩, h'⟩ h
        exact hg' ((hrel Q).unique h' h)
    rw [hc]
    exact isClosed_iUnion_of_finite fun g' => hcl g'.1
  have inv_mem : ∀ ug : U × G, ComplexPoints₂.ofA ((s ug.1).comp (ρ ug.2).toAlgHom) ∈ p ⁻¹' U := by
    intro ug
    show s ug.1 (ρ ug.2 x) ∈ U
    rw [hS.fix, hs _ ug.1.2]; exact ug.1.2
  have inv_p : ∀ ug : U × G, p (ComplexPoints₂.ofA ((s ug.1).comp (ρ ug.2).toAlgHom)) = ug.1 := by
    intro ug
    show s ug.1 (ρ ug.2 x) = ug.1
    rw [hS.fix, hs _ ug.1.2]
  refine ⟨inferInstance, U, hz, hU, hU.preimage pc, ?_⟩
  refine ⟨{ toFun := fun Q => (⟨p Q, Q.2⟩, idx Q)
            invFun := fun ug => ⟨ComplexPoints₂.ofA ((s ug.1).comp (ρ ug.2).toAlgHom), inv_mem ug⟩
            left_inv := ?_, right_inv := ?_, continuous_toFun := ?_, continuous_invFun := ?_ }, ?_⟩
  · intro Q
    apply Subtype.ext
    apply ComplexPoints₂.ext'
    intro f
    exact (idx_spec Q f).symm
  · rintro ⟨u, g⟩
    refine Prod.ext (Subtype.ext (inv_p (u, g))) ?_
    show idx _ = g
    rw [idx_iff]
    intro f
    show s u (ρ g f) = s (p _) (ρ g f)
    rw [inv_p (u, g)]
  · exact ((pc.comp continuous_subtype_val).subtype_mk _).prodMk idx_cont
  · refine Continuous.subtype_mk (ComplexPoints₂.cont_to fun f => ?_) _
    refine continuous_prod_of_discrete_right.2 fun g => ?_
    exact (cs (ρ g f)).comp_continuous continuous_subtype_val fun u => u.2
  · intro Q; rfl

end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.Cv
