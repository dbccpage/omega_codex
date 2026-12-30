import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.StableSubfield.ProfiniteAction

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.StableSubfield
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section

theorem exists_galois_quotient_map {F M R : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [Field M] [CharZero M] [Field R] [Algebra M R] (ac : F →* RingAut R) (hi : Function.Injective ac)
    (ho : ∀ z, ∃ N : Subgroup F, IsOpen (N : Set F) ∧ ∀ d ∈ N, ac d z = z)
    (hf : ∀ z, (∀ d, ac d z = z) ↔ z ∈ Set.range (algebraMap M R)) :
    ∃ (ι : R →+* AlgebraicClosure M) (π : GaM M →* F),
      (∀ r, ι (algebraMap M R r) = algebraMap M (AlgebraicClosure M) r) ∧ Continuous π ∧ Function.Surjective π ∧
      ∀ γ z, γ (ι z) = ι (ac (π γ) z) := by
  obtain ⟨hg, φ, hφ, hc, hs⟩ := isGalois_and_exists_surjective_of_action ac ho hf
  have hφi : Function.Injective φ := fun d d' h => hi (RingEquiv.ext fun z => by rw [← hφ, ← hφ, h])
  have : T2Space (R ≃ₐ[M] R) := krullTopology_t2
  obtain ⟨ι, e1, e2, e3, -⟩ := W83.En.exists_embedding_valuationSubring_conj₂ M R
  have hex : ∀ γ : GaM M, ∃ d : F, ∀ z, γ (ι z) = ι (ac d z) := fun γ => by
    obtain ⟨g, hg⟩ := e2 γ
    obtain ⟨d, rfl⟩ := hs g
    exact ⟨d, fun z => by rw [hg, hφ]⟩
  choose π0 hπ0 using hex
  have huq : ∀ (γ : GaM M) (d : F), (∀ z, γ (ι z) = ι (ac d z)) → π0 γ = d := fun γ d h =>
    hi (RingEquiv.ext fun z => ι.injective ((hπ0 γ z).symm.trans (h z)))
  let π : GaM M →* F := MonoidHom.mk' π0 fun γ γ' => huq _ _ fun z => by
    rw [AlgEquiv.mul_apply, hπ0, hπ0, map_mul]; rfl
  refine ⟨ι, π, e1, ?_, fun d => ?_, hπ0⟩
  · refine continuous_of_continuousAt_one π fun W hW => ?_
    rw [map_one] at hW
    have hW' : φ '' W ∈ nhds (φ 1) :=
      (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hφi, hs⟩) hc).isOpenMap.image_mem_nhds hW
    rw [map_one] at hW'
    obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff _ _ _).mp hW'
    obtain ⟨n, s, hs'⟩ := Module.Finite.exists_fin (R := M) (M := E)
    have ho' : IsOpen (⋂ i, {γ : GaM M | γ (ι (s i)) = ι (s i)}) :=
      isOpen_iInter_of_finite fun i => open_eval (F := M) (ι (s i)) fun w => w = ι (s i)
    refine Filter.mem_map.2 <| Filter.mem_of_superset
      (ho'.mem_nhds (x := 1) (Set.mem_iInter.2 fun _ => rfl)) fun γ hγ => ?_
    have e : ((φ (π γ)).toLinearMap.comp E.val.toLinearMap : E →ₗ[M] R) = E.val.toLinearMap :=
      LinearMap.ext_on_range hs' fun i => (hφ _ _).trans
        (ι.injective ((hπ0 γ _).symm.trans (Set.mem_iInter.1 hγ i)))
    obtain ⟨w, hw, hw'⟩ := hEU (show φ (π γ) ∈ E.fixingSubgroup from
      (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => congrArg (fun f => f (⟨x, hx⟩ : E)) e)
    rw [hφi hw'] at hw
    exact hw
  · obtain ⟨T1, hT⟩ := e3 (ac d)
    refine ⟨{ T1 with commutes' := fun r => ?_ }, huq _ _ hT⟩
    rw [← e1]
    exact (hT _).trans (congrArg ι ((hf _).2 ⟨r, rfl⟩ d))

theorem finite_valuationSubring_same_restriction {R K : Type} [Field R] [CharZero R] [Field K] [Algebra R K] [FiniteDimensional R K]
    (O : ValuationSubring K) :
    {O' : ValuationSubring K | ∀ r : R, algebraMap R K r ∈ O' ↔ algebraMap R K r ∈ O}.Finite := by
  have : Algebra.IsAlgebraic R (AlgebraicClosure K) := Algebra.IsAlgebraic.trans R K _
  have : IsAlgClosure R (AlgebraicClosure K) := ⟨inferInstance, inferInstance⟩
  have : IsGalois R (AlgebraicClosure K) := inferInstance
  obtain ⟨O0, h0⟩ := exists_valuationSubring_comap_eq₁₇ (algebraMap K (AlgebraicClosure K)) O
  refine (Set.finite_range fun σ : K →ₐ[R] AlgebraicClosure K => O0.comap σ.toRingHom).subset fun O' hO' => ?_
  obtain ⟨O1, h1⟩ := exists_valuationSubring_comap_eq₁₇ (algebraMap K (AlgebraicClosure K)) O'
  obtain ⟨δ, hδ⟩ := valuationSubring_conj_of_isGalois (L := R) O1 O0 fun r => by
    have := hO' r
    rw [← h0, ← h1] at this
    exact this
  refine ⟨δ.toAlgHom.comp (IsScalarTower.toAlgHom R K _), ValuationSubring.ext _ _ fun z => ?_⟩
  rw [← h1]
  exact (hδ _).symm

theorem exists_pow_stabilises_valuationSubring {k K F : Type} [Field k] [Field K] [CharZero K] [Algebra k K] [Group F] (R : IntermediateField k K)
    [FiniteDimensional R K] (ac : F →* RingAut K) (O : ValuationSubring K) (d : F) (h1 : ∀ z ∈ R, ac d z ∈ R)
    (h2 : ∀ z ∈ R, z ∈ O ↔ ac d z ∈ O) : ∃ m : ℕ, 0 < m ∧ ∀ z, z ∈ O ↔ ac (d ^ m) z ∈ O := by
  have key : ∀ (n : ℕ), ∀ z ∈ R, ac (d ^ n) z ∈ O ↔ z ∈ O := fun n => by
    induction n with
    | zero => intro z _; rw [pow_zero, map_one]; rfl
    | succ n ih => intro z hz; rw [pow_succ, map_mul, RingAut.mul_apply, ih _ (h1 z hz), ← h2 z hz]
  obtain ⟨i, j, hij, e⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (t := {O' : ValuationSubring K | ∀ r : R, algebraMap R K r ∈ O' ↔ algebraMap R K r ∈ O})
    (f := fun n : ℕ => O.comap (ac (d ^ n)).toRingHom) (fun n (r : R) => key n r r.2) (finite_valuationSubring_same_restriction O)
  refine ⟨j - i, Nat.sub_pos_of_lt hij, fun z => ?_⟩
  obtain ⟨z, rfl⟩ := (ac (d ^ i)).surjective z
  rw [← RingAut.mul_apply, ← map_mul, ← pow_add, Nat.sub_add_cancel hij.le]
  exact SetLike.ext_iff.1 e z

end
end AbsoluteGrothendieck.ProPCurveIsomorphisms.StableSubfield
