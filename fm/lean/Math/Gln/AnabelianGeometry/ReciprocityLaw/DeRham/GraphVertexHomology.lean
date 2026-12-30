import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.GraphDefs
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.CurvePlaceDescent

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Graph.Vertex
open Matrix Reduction Weights.CurvePlace
open scoped Pointwise

variable {p N : ℕ} [Fact p.Prime]

section additive
variable {G : Type} [Group G] {f : G → ℚ_[p]} (hf : ∀ u w, f (u * w) = f u + f w)

def toHom : G →* Multiplicative ℚ_[p] := .mk' (fun u => .ofAdd (f u)) hf

theorem isClosed_ker [TopologicalSpace G] (hc : Continuous f) : IsClosed ((toHom hf).ker : Set G) :=
  show IsClosed {u | f u = 0} from isClosed_eq hc continuous_const

include hf in
theorem eq_of_isConj {u w : G} (h : IsConj u w) : f u = f w :=
  Multiplicative.ofAdd.injective (isConj_iff_eq.1 ((toHom hf).map_isConj h))

theorem exists_factor {F : Type} [Group F] {ρ : G →* F} (hs : Function.Surjective ρ)
    (h : ρ.ker ≤ (toHom hf).ker) :
    ∃ ψ : F → ℚ_[p], (∀ u w, ψ (u * w) = ψ u + ψ w) ∧ ∀ γ, ψ (ρ γ) = f γ :=
  ⟨fun u => (ρ.liftOfSurjective hs ⟨_, h⟩ u).toAdd, by simp, fun γ =>
    congrArg Multiplicative.toAdd (ρ.liftOfRightInverse_comp_apply _ _ ⟨_, h⟩ γ)⟩

end additive

section action
variable {k : Type} [Field k] {C : FieldCurve k} (b : Module.Basis (Fin N) ℚ_[p] (cohomology C p))

theorem exists_actsBy (s : C.Ω ≃ₐ[C.F] C.Ω) : ∃ A, ActsBy b s A := by
  let f (i : Fin N) : cohomology C p := ⟨fun x => (b i).1 (MulAut.conjNormal s x),
    (b i).2.1.comp (continuous_induced_rng.2
      ((continuous_const.mul continuous_subtype_val).mul continuous_const)),
    fun x y => by simp only [map_mul, (b i).2.2.1],
    fun V hV x hx => (b i).2.2.2 _ (C.smul_mem_places hV s) _
      ((C.mem_inertia_smul _ _).2 (by simpa [mul_assoc] using hx))⟩
  refine ⟨.of fun i j => b.repr (f i) j, fun x y h => funext fun i => ?_⟩
  obtain rfl : y = MulAut.conjNormal s x := Subtype.ext h
  have := congrArg (fun g : cohomology C p => g.1 x) (b.sum_repr (f i))
  simp only [Submodule.coe_sum, Finset.sum_apply] at this
  exact this.symm

theorem exists_actsBy_of_constants {κ : Type} [Field κ] [Algebra k κ] [IsAlgClosed κ]
    [Algebra.IsAlgebraic k κ] (θ : κ →ₐ[k] C.Ω) (g : κ → κ) :
    ∃ A, ∀ s : C.Ω ≃ₐ[C.F] C.Ω, (∀ y, θ (g y) = s (θ y)) → ActsBy b s A := by
  algebraize [θ.toRingHom]
  by_cases h : ∃ s : C.Ω ≃ₐ[C.F] C.Ω, ∀ y, θ (g y) = s (θ y)
  swap
  · exact ⟨1, fun s hs => (h ⟨s, hs⟩).elim⟩
  obtain ⟨s, hs⟩ := h
  obtain ⟨A, hA⟩ := exists_actsBy b s
  refine ⟨A, fun t ht x y hy => ?_⟩
  let d : C.geometric := ⟨s⁻¹ * t, (C.mem_geometric _).2 fun z hz => by
    obtain ⟨c, rfl⟩ := (isAlgebraic_iff_mem_range k κ).1 hz
    exact s.symm_apply_eq.2 ((ht c).symm.trans (hs c))⟩
  rw [hA (d * x * d⁻¹) y (by simp [hy, d, mul_assoc])]
  exact congrArg _ (funext fun i => (eq_of_isConj (b i).2.2.1 (isConj_iff.2 ⟨d, rfl⟩)).symm)

end action

def KeepsPlace (κ : Type) {M Ω : Type} [Field κ] [Field M] [Field Ω] [Algebra κ Ω] [Algebra M Ω]
    (δ : Ω ≃ₐ[M] Ω) : Prop :=
  ∃ V : ValuationSubring Ω, (V ≠ ⊤ ∧ ∀ c, algebraMap κ Ω c ∈ V) ∧ ∀ z, z ∈ V ↔ δ z ∈ V

section descent
variable {k κ M Ω E : Type} [Field k] [Field κ] [Field M] [Field Ω] [Algebra k κ] [Algebra κ M]
  [Algebra M Ω] [Algebra κ Ω] [Algebra k Ω] [Group E] [TopologicalSpace E] [IsScalarTower k κ Ω]
  [IsScalarTower κ M Ω] [IsTopologicalGroup E] [CompactSpace E] [IsGalois M Ω] [CharZero k]
  [IsAlgClosed Ω] [IsAlgClosed κ] [Algebra.IsAlgebraic k κ] (D : DescentDatum k κ M Ω E)

theorem keepsPlace_iff (δ : Ω ≃ₐ[M] Ω) :
    KeepsPlace κ δ ↔ ∃ V ∈ D.curve.places, D.inclusion δ ∈ D.curve.inertia V := by
  refine exists_congr fun V => ?_
  rw [D.mem_places]
  refine and_congr_right fun hV =>
    ⟨fun h x => valuation_sub_lt_one D.trdeg hV.1 hV.2 (δ.restrictScalars κ) h, fun h z => ?_⟩
  have e := ValuationSubring.smul_mem_pointwise_smul_iff (g := D.inclusion δ) (S := V) (x := z)
  rw [D.curve.smul_eq_of_mem_inertia h] at e
  exact e.symm

theorem exists_geometricEquiv :
    ∃ j : (Ω ≃ₐ[M] Ω) ≃ₜ* D.curve.geometric, ∀ γ, (j γ).1 = D.inclusion γ := by
  have : IsAlgClosure D.field Ω := ⟨inferInstance, inferInstance⟩
  have hc : Continuous D.inclusion := continuous_of_isOpen_preimage _
    (fun z : Ω => MulAction.stabilizer _ z) stabilizer_isOpen_of_isIntegral
    (fun _ h => AlgEquiv.ext fun z => h z) (stabilizer_isOpen_of_isIntegral (K := M))
  let j : (Ω ≃ₐ[M] Ω) ≃* D.curve.geometric := .ofBijective
    (D.inclusion.codRestrict D.curve.geometric fun γ => (D.mem_geometric _).2 ⟨γ, rfl⟩)
    ⟨fun γ δ h => AlgEquiv.ext fun z => congrArg (fun s : D.curve.geometric => s.1 z) h,
      fun s => ((D.mem_geometric _).1 s.2).imp fun _ h => Subtype.ext h⟩
  have hj : Continuous j.toEquiv := continuous_induced_rng.2 hc
  exact ⟨⟨j, hj, hj.continuous_symm_of_equiv_compact_to_t2⟩, fun _ => rfl⟩

end descent

theorem exists_cohomologyEquiv {k G F : Type} [Field k] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [Group F]
    [TopologicalSpace F] [T2Space F] {n : ℕ} {x : Fin n → F} {ρ : G →* F} (C : FieldCurve k)
    (j : G ≃ₜ* C.geometric) (I : G → Prop) (hI : ∀ δ, I δ ↔ ∃ V ∈ C.places, (j δ).1 ∈ C.inertia V)
    (hc : Continuous ρ) (hs : Function.Surjective ρ)
    (hzero : ∀ f ∈ filledH1 p x, ∀ δ, I δ → f (ρ δ) = 0) (hx : ∀ i, ∃ δ, I δ ∧ IsConj (ρ δ) (x i))
    (hker : ∀ U : Subgroup G, U.Normal → IsOpen (U : Set G) → (∀ δ, I δ → δ ∈ U) → ρ.ker ≤ U) :
    ∃ L : filledH1 p x ≃ₗ[ℚ_[p]] cohomology C p, ∀ f γ, (L f).1 (j γ) = f.1 (ρ γ) := by
  let L : filledH1 p x →ₗ[ℚ_[p]] cohomology C p :=
    { toFun f := ⟨fun y => f.1 (ρ (j.symm y)), f.2.1.comp (hc.comp j.symm.continuous),
        fun y z => by simp only [map_mul, f.2.2.1],
        fun V hV y hy => hzero _ f.2 _ ((hI _).2 ⟨V, hV, by rwa [j.apply_symm_apply]⟩)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hL (f γ) : (L f).1 (j γ) = f.1 (ρ γ) := congrArg (fun δ => f.1 (ρ δ)) (j.symm_apply_apply γ)
  clear_value L
  refine ⟨.ofBijective L ⟨fun f g h => ?_, fun g => ?_⟩, hL⟩
  · exact Subtype.ext (funext (hs.forall.2 fun γ => by rw [← hL, h, hL]))
  · have hadd (γ δ) : g.1 (j (γ * δ)) = g.1 (j γ) + g.1 (j δ) := by rw [map_mul, g.2.2.1]
    have hg : Continuous fun γ => g.1 (j γ) := g.2.1.comp j.continuous
    have h0 (δ) (h : I δ) : g.1 (j δ) = 0 := let ⟨V, hV, h⟩ := (hI δ).1 h; g.2.2.2 V hV _ h
    obtain ⟨ψ, hmul, hψ⟩ := exists_factor (f := fun γ => g.1 (j γ)) hadd hs fun γ hγ =>
      mem_of_forall_open_normal _ (isClosed_ker _ hg) fun U hn ho hU =>
        hker U hn ho (fun δ h => hU (h0 δ h)) hγ
    refine ⟨⟨ψ, ?_, hmul, fun i => ?_⟩,
      Subtype.ext (funext (j.surjective.forall.2 fun γ => (hL _ γ).trans (hψ γ)))⟩
    · exact (hc.isClosedMap.isQuotientMap hc hs).continuous_iff.2 (hg.congr fun γ => (hψ γ).symm)
    · obtain ⟨δ, hδ, h⟩ := hx i
      exact (eq_of_isConj hmul h.symm).trans ((hψ δ).trans (h0 δ hδ))

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Graph.Vertex
