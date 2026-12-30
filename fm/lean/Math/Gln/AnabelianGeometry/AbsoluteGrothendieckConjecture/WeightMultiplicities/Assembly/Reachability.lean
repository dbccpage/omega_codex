import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.SharpCount.SurfaceGroupHomomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Restriction.Main
namespace AbsoluteGrothendieck.SenWeightsSurfaceGroups.Top
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.SenWeightsSurfaceGroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem isLocallyConstant_of_mul_left_invariant₂ {F Y : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (N : Set F)
    (hN : IsOpen N) (h1 : (1 : F) ∈ N) (b : F → Y) (hb : ∀ τ ∈ N, ∀ g, b (τ * g) = b g) :
    IsLocallyConstant b := by
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  refine ⟨{h | h * g⁻¹ ∈ N}, hN.preimage (continuous_id.mul continuous_const), by simpa using h1,
    fun h hh => ?_⟩
  have := hb _ hh g
  rwa [inv_mul_cancel_right] at this

theorem eqvGen_neighbour_mul_left {F : Type} [Group F] {k r : ℕ} {D : Fin r → Subgroup F} {o t : Fin k → Fin r}
    {a a' : Fin k → F} (u : F) {q q' : Fin r × F} (h : Relation.EqvGen (Nbr D o t a a') q q') :
    Relation.EqvGen (Nbr D o t a a') (q.1, u * q.2) (q'.1, u * q'.2) := by
  induction h with
  | rel q q' h =>
    refine Relation.EqvGen.rel _ _ ?_
    rcases h with ⟨h1, h2⟩ | ⟨s, g, rfl, rfl⟩
    · refine Or.inl ⟨h1, ?_⟩
      have e : (u * q.2)⁻¹ * (u * q'.2) = q.2⁻¹ * q'.2 := by group
      simp only [e]
      exact h2
    · exact Or.inr ⟨s, u * g, by simp [mul_assoc], by simp [mul_assoc]⟩
  | refl q => exact Relation.EqvGen.refl _
  | symm q q' _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans q q' q'' _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

theorem tree_vertices_reachable : Reach_Cut p := by
  classical
  intro F _ _ _ _ _ _ n k r x z D o t a a' gv nv α β y hP hG V K q0 hV hK hJ
  have hc := hG.2.2.2.2
  let C : Fin r → F → Prop := fun v g => Relation.EqvGen (Nbr D o t a a') q0 (v, g)
  have hCD : ∀ v g, ∀ d ∈ D v, C v g → C v (g * d) := fun v g d hd h =>
    Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, by simpa using hd⟩))
  have hCE : ∀ s g, C (o s) (g * a s) ↔ C (t s) (g * a' s) := fun s g =>
    have h : Relation.EqvGen (Nbr D o t a a') (o s, g * a s) (t s, g * a' s) :=
      Relation.EqvGen.rel _ _ (Or.inr ⟨s, g, rfl, rfl⟩)
    ⟨fun h' => Relation.EqvGen.trans _ _ _ h' h,
      fun h' => Relation.EqvGen.trans _ _ _ h' (Relation.EqvGen.symm _ _ h)⟩
  have hall : ∀ v g, ∃ τ : V, C v (τ * g) := by
    have key := hc (fun v g => if ∃ τ : V, C v (τ * g) then 1 else 0)
      (fun v => isLocallyConstant_of_mul_left_invariant₂ V hV V.one_mem _ fun τ hτ g => by
        have : (∃ σ : V, C v (σ * (τ * g))) ↔ ∃ σ : V, C v (σ * g) :=
          ⟨fun ⟨σ, h⟩ => ⟨σ * ⟨τ, hτ⟩, by simpa [mul_assoc] using h⟩,
            fun ⟨σ, h⟩ => ⟨σ * ⟨τ, hτ⟩⁻¹, by simpa [mul_assoc] using h⟩⟩
        simp only [this])
      (fun v g d hd => by
        have : (∃ σ : V, C v (σ * (g * d))) ↔ ∃ σ : V, C v (σ * g) :=
          ⟨fun ⟨σ, h⟩ => ⟨σ, by simpa [mul_assoc] using hCD v _ d⁻¹ ((D v).inv_mem hd) h⟩,
            fun ⟨σ, h⟩ => ⟨σ, by simpa [mul_assoc] using hCD v _ d hd h⟩⟩
        simp only [this])
      (fun s g => by
        have : (∃ σ : V, C (o s) (σ * (g * a s))) ↔ ∃ σ : V, C (t s) (σ * (g * a' s)) :=
          exists_congr fun σ => by rw [← mul_assoc, ← mul_assoc]; exact hCE s _
        simp only [this])
    intro v g
    have h0 : ∃ τ : V, C q0.1 (τ * q0.2) := ⟨1, by simpa using Relation.EqvGen.refl q0⟩
    have := key v q0.1 g q0.2
    simp only [if_pos h0] at this
    by_contra hn
    rw [if_neg hn] at this
    exact zero_ne_one this
  intro w hwV
  by_contra hw
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hV).isCompact
  obtain ⟨m, ⟨hml, hmm⟩, ⟨u, hu⟩, hmK⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount.frattini_exists_hom_zmod_vanishing_on_closed_proper p (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hP hV)
    (K.subgroupOf V) (hK.preimage continuous_subtype_val) (y := ⟨w, hwV⟩) hw
  have hm1 : m 1 = 0 := hmK 1 (K.subgroupOf V).one_mem
  have hwd : ∀ v g (σ σ' : V), C v (σ * g) → C v (σ' * g) → m σ' = m σ := by
    intro v g σ σ' h h'
    have h1 := eqvGen_neighbour_mul_left ((σ' * σ⁻¹ : V) : F) h
    have e : ((σ' * σ⁻¹ : V) : F) * (σ * g) = σ' * g := by push_cast; group
    simp only [e] at h1
    have h2 := hJ _ (σ' * σ⁻¹).2 (Relation.EqvGen.trans _ _ _ h' (Relation.EqvGen.symm _ _ h1))
    have h3 := hmK (σ' * σ⁻¹) h2
    have h4 := hmm (σ' * σ⁻¹) σ
    rw [inv_mul_cancel_right, h3, zero_add] at h4
    exact h4
  choose γ hγ using hall
  have hshift : ∀ v g (τ : V), m (γ v g) = m (γ v (τ * g)) + m τ := fun v g τ => by
    rw [← hmm]
    exact hwd v g _ _ (by simpa [mul_assoc] using hγ v (τ * g)) (hγ v g)
  have hNo : IsOpen (Subtype.val '' {τ : V | m τ = 0}) :=
    hV.isOpenMap_subtype_val _ (hml {0})
  have key := hc (fun v g => m (γ v g))
    (fun v => isLocallyConstant_of_mul_left_invariant₂ _ hNo ⟨1, hm1, rfl⟩ _ (by
      rintro _ ⟨τ, hτ, rfl⟩ g
      have hτ' : m τ = 0 := hτ
      rw [hshift v g τ, hτ', add_zero]))
    (fun v g d hd => hwd v (g * d) _ _ (by simpa [mul_assoc] using hCD v _ d hd (hγ v g)) (hγ v _))
    (fun s g => by
      have h1 : C (t s) (γ (o s) (g * a s) * (g * a' s)) := by
        rw [← mul_assoc]
        exact (hCE s _).1 (by simpa [mul_assoc] using hγ (o s) (g * a s))
      exact hwd (t s) (g * a' s) _ _ (hγ _ _) h1) q0.1 q0.1 1 (u * 1)
  have h5 := hshift q0.1 1 u
  rw [key] at h5
  exact hu (by linear_combination -h5)

end
end AbsoluteGrothendieck.SenWeightsSurfaceGroups.Top
