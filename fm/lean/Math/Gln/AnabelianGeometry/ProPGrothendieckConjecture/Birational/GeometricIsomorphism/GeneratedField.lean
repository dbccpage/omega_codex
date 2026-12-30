import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.LineAutomorphismStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.LargestSurfaceQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.TripodFreeFactor.TripodPlaces

noncomputable section
namespace ProPGrothendieck.Birational₂
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.CurvesBelowTowersStatements ProPGrothendieck.ProSigmaSurfaceGroups ProPGrothendieck.HyperbolicCurves
theorem mem_open_subgroup_of_generators_mem {Γ E : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [Group E] [TopologicalSpace E] [T2Space E] {ρ : Γ →* E} (hc : Continuous ρ) (hs : Function.Surjective ρ)
    {n : ℕ} {a b : Fin n → Γ} (h : proPSurfacePresentation Set.univ (ρ ∘ a) (ρ ∘ b)) {N : Subgroup Γ} (o : IsOpen (N : Set Γ)) (k : ρ.ker ≤ N) (ha : ∀ i, a i ∈ N) (hb : ∀ i, b i ∈ N) (g : Γ) : g ∈ N := by
  classical
  have := Subgroup.quotient_finite_of_isOpen N o
  have := Subgroup.finiteIndex_of_finite_quotient (H := N)
  let t : Γ →* Equiv.Perm ((Γ ⧸ N) ⊕ Unit) := (Equiv.Perm.sumCongrHom _ _).comp ((MulAction.toPermHom Γ (Γ ⧸ N)).prod 1)
  have kt : N.normalCore ≤ t.ker := fun x m => by
    rw [N.normalCore_eq_ker, MonoidHom.mem_ker] at m
    show Equiv.Perm.sumCongrHom _ _ (_, 1) = 1
    rw [m]; exact map_one _
  let : TopologicalSpace (Equiv.Perm ((Γ ⧸ N) ⊕ Unit)) := ⊥
  have : DiscreteTopology (Equiv.Perm ((Γ ⧸ N) ⊕ Unit)) := ⟨rfl⟩
  have tc : Continuous t := continuous_of_continuousAt_one t (continuousAt_const.congr (Filter.mem_of_superset
    ((Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ (N.isClosed_of_isOpen o))).mem_nhds (one_mem _)) fun x m => (kt m).symm))
  obtain ⟨q, q1, q2⟩ := CurveSurfaceGroup.as_lift ρ t hc hs tc fun γ e => kt (Subgroup.normal_le_normalCore.2 k e)
  let s : Equiv.Perm ((Γ ⧸ N) ⊕ Unit) := Equiv.swap (.inl (1 : Γ)) (.inr ())
  have c : ∀ x ∈ N, q (ρ x) = (MulAut.conj s).toMonoidHom.comp q (ρ x) := fun x m => by
    show _ = s * q (ρ x) * s⁻¹
    rw [eq_mul_inv_iff_mul_eq, q2, Equiv.mul_swap_eq_swap_mul, show t x (.inl (1 : Γ)) = .inl (1 : Γ) from congrArg Sum.inl (QuotientGroup.eq.2 (by simpa using m))]
    rfl
  have lq := (IsLocallyConstant.iff_continuous _).2 q1
  have e : q (ρ g) = s * q (ρ g) * s⁻¹ := DFunLike.congr_fun (b1_ext h (fun _ _ _ => trivial) q ((MulAut.conj s).toMonoidHom.comp q) lq (lq.comp (MulAut.conj s)) (funext fun i => c _ (ha i)) (funext fun i => c _ (hb i))) _
  rw [eq_mul_inv_iff_mul_eq, q2] at e
  have := DFunLike.congr_fun e (.inr ())
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, show t g (.inr ()) = .inr () from rfl, Equiv.swap_apply_right] at this
  simpa using QuotientGroup.eq.1 (Sum.inl_injective this : ((g * 1 : Γ) : Γ ⧸ N) = (1 : Γ))
theorem completeCurveGroupFinitelyGenerated_holds : CompleteCurveGroupFinitelyGenerated := by
  classical
  rintro p _ ⟨K, Ω, L, f, _⟩ d ⟨ι⟩
  dsimp only [Fd.d] at d ι ⊢
  have : CharZero (algebraicClosure K Ω) := algebraRat.charZero _
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨n, hn, -⟩ := exists_genus_and_finite_places_above L d f
  have := isAlgebraic_constant_extension (L := L)
  have : CharZero (GeometricFunctionField L) := algebraRat.charZero _
  obtain ⟨_, _⟩ := isGalois_and_compactSpace_of_isAlgClosed (GeometricFunctionField L) Ω
  let ψ := geometricGroupEquiv L
  have hc : Continuous ψ := continuous_induced_rng.2 (continuous_galois_monoidHom_of_apply_eq ((Ge L).subtype.comp ψ.toMonoidHom) fun _ _ => rfl)
  obtain ⟨E, _, _, _, ρ, α, β, h1, h2, h3, h4, -⟩ := exists_surface_presentation_unramified (Ω := Ω) ⟨ι.comp (IsAlgClosed.lift : _ →ₐ[K] AlgebraicClosure K).toRingHom⟩ hn
  obtain ⟨a, rfl⟩ := h2.comp_left α
  obtain ⟨b, rfl⟩ := h2.comp_left β
  refine ⟨Finset.univ.image (ψ ∘ a) ∪ Finset.univ.image (ψ ∘ b), eq_top_iff.2 fun g _ => ?_⟩
  obtain ⟨g, rfl⟩ := ψ.surjective g
  generalize hH : Subgroup.topologicalClosure (G := Ge L) _ = H
  have cl : IsClosed (H : Set (Ge L)) := hH ▸ Subgroup.isClosed_topologicalClosure _
  obtain ⟨l1, l2⟩ := sup_le_iff.1 ((Subgroup.le_topologicalClosure _).trans hH.le)
  replace l2 := (Subgroup.closure_le _).1 l2
  refine (ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨H.comap ψ.toMonoidHom, cl.preimage hc⟩).ge (Subgroup.mem_sInf.2 fun N ⟨o, le⟩ =>
    mem_open_subgroup_of_generators_mem h1 h2 h3 o (fun γ e => le (l1 ?_)) (fun i => le (l2 (by simp))) (fun i => le (l2 (by simp))) g)
  exact Subgroup.mem_sInf.2 fun U ⟨k1, k2, _, k4⟩ => h4 γ e (U.comap ψ.toMonoidHom) (k1.comap _) (k2.preimage hc) fun V O δ _ i =>
    k4 O (pl_of_comap_eq_place i.1) (fun m => m) (ψ δ) ((mem_iff_map_mem_iff_valuation_sub_lt_one (k := algebraicClosure K Ω) O (ψ δ).1.toRingEquiv (geometricGroup_fixes_algebraicClosure L _) (isRationalPlace_algebraicClosure L d (pl_of_comap_eq_place i.1)).hr).1 i.2)
end ProPGrothendieck.Birational₂
