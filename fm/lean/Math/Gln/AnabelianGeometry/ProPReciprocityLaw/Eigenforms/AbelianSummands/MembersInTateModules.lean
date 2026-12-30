import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.JordanHolder
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Dense.Goursat
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Germs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.NodesAndBigMonodromy
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.AbelianSummands.Layers
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.GlobalMembers

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Summands
open Filter Topology Matrix Module AnabelianReciprocityLaw ProP.Count ProP.Motives ProP.Motives.GlobalMembers

theorem span_eq_top_of_isFull {G k : Type} [Group G] [Field k] [CharZero k] {r : ℕ} {F : Filter G}
    {ρ : G → Mat r k} (hr : 2 ≤ r) (full : IsFull F ρ) {H : Subgroup G} (hH : (H : Set G) ∈ F)
    (φ : H →* Mat r k) (hφ : ∀ σ, φ σ = ρ σ) : Submodule.span k (Set.range φ) = ⊤ := by
  have mem (σ) : φ σ ∈ Submodule.span k (Set.range φ) := Submodule.subset_span ⟨σ, rfl⟩
  obtain ⟨σ, ne, hσ⟩ := ((Count.Dense.frequently_not_isDiag hr full).and_eventually hH).exists
  refine Count.Dense.eq_top_of_isFull (Nat.cast_ne_zero.2 (by omega)) full (φ.map_one ▸ mem 1) ?_
    (mem ⟨σ, hσ⟩) fun h => ne ?_
  · filter_upwards [hH] with τ hτ
    lift τ to H using hτ
    rw [← hφ, inv_eq_right_inv (map_mul_eq_one φ (mul_inv_cancel τ))]
    refine ⟨(Group.isUnit τ).map φ, fun X hX => (Submodule.span_le
      (p := .comap (LinearMap.mulLeftRight k (φ τ, φ τ⁻¹)) (.span k (Set.range φ)))).2 ?_ hX⟩
    exact Set.range_subset_iff.2 fun x => by simpa using mem (τ * x * τ⁻¹)
  · rw [← hφ ⟨σ, hσ⟩, sub_eq_zero.1 h]
    exact isDiag_one.smul _

variable {p g n : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Extension K} {P : Type} [Group P]
  [TopologicalSpace P] {m : Marking X P} {t : Character p P}

theorem isSubquotient_layer (surface : IsProSurfaceGroup p g X.Δ) (unmarked : X.cuspGroups = ∅)
    (Y : LevelAction m t.ker) (V : Y.toLevel.Layer p) {b : Basis (Fin n) (PadicAlgCl p) (cohomology t)}
    {s : AbelianCuspForms.Rep Y.L p n} (hs : ∀ r x, (s (Y.proj r)).val *ᵥ coordinates b x = coordinates b (Y.aut r x)) :
    Galois.IsSubquotient s (Galois.extend V.ρ) := by
  choose u mem hu using fun x : Y.proj.ker => Y.exists_eq x x.2
  have continuous : Continuous u := m.isEmbedding.continuous_iff.2 <|
    (continuous_subtype_val.comp continuous_subtype_val).congr fun x => (hu x).symm
  have mul (x y) : u (x * y) = u x * u y := m.isEmbedding.injective (by simp [hu])
  have conj (r x) : Y.aut r (u x) = u (MulAut.conjNormal r x) := Y.aut_eq (by simp [hu])
  let h (x) := algebraMap ℚ_[p] (PadicAlgCl p) ∘ coordinates V.basis x
  have hh (r x) : (Galois.extend V.ρ (Y.proj r)).val *ᵥ h x = h (MulAut.conjNormal r x) :=
    funext fun i => (RingHom.map_mulVec _ _ _ i).symm.trans (congrArg _ (congrFun (V.conj r x) i).symm)
  obtain ⟨π, hπ⟩ : ∃ π : (Fin V.N → PadicAlgCl p) →ₗ[PadicAlgCl p] Fin n → PadicAlgCl p,
      ∀ x, π (h x) = coordinates b (u x) := by
    choose c hc using fun i => exists_dotProduct_layer _ surface unmarked V ((b i).2.1.1.comp continuous)
      fun x y => (congrArg _ (mul x y)).trans ((b i).2.1.2.2 _ (mem x) _ (mem y))
    exact ⟨(of c).mulVecLin, fun x => funext fun i => (hc i x).symm⟩
  refine ⟨.span _ (Set.range h), π, Y.surjective.forall.2 fun r => ?_, ?_, Y.surjective.forall.2 fun r => ?_⟩
  · exact (Submodule.span_le (p := .comap (Galois.extend V.ρ (Y.proj r)).val.mulVecLin
      (.span _ (Set.range h)))).2 <| Set.range_subset_iff.2 fun x =>
        Submodule.subset_span (s := Set.range h) ⟨_, (hh r x).symm⟩
  · rw [eq_top_iff, ← span_coordinates b, Submodule.span_le, Set.range_subset_iff]
    intro y
    by_cases hy : y ∈ t.ker
    · obtain ⟨k, pos, -, hk⟩ := Y.R.toSubgroup.exists_pow_mem_of_index_ne_zero
        Subgroup.index_ne_zero_of_finite (m.hom y)
      let x : Y.proj.ker := ⟨⟨_, hk⟩, (Y.mem_ker_proj _).2 (pow_mem (m.hom y).2 k)⟩
      refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := PadicAlgCl p).2 pos.ne')).1
        ⟨h x, Submodule.subset_span ⟨x, rfl⟩, ?_⟩
      rw [hπ, show u x = y ^ k from m.isEmbedding.injective (by simp [hu, x]), Nat.cast_smul_eq_nsmul]
      exact funext fun i => map_pow (MonoidHom.mk' (fun z : t.ker => Multiplicative.ofAdd ((b i).1 z))
        fun z z' => (b i).2.1.2.2 _ z.2 _ z'.2) ⟨y, hy⟩ k
    · rw [show coordinates b y = 0 from funext fun i => (b i).2.1.2.1 y hy]
      exact zero_mem _
  · refine LinearMap.eqOn_span (f := π ∘ₗ (Galois.extend V.ρ (Y.proj r)).val.mulVecLin)
      (g := (s (Y.proj r)).val.mulVecLin ∘ₗ π) (Set.forall_mem_range.2 fun x => ?_)
    simp only [LinearMap.comp_apply, mulVecLin_apply, hh, hπ, hs, conj]

variable [NumberField K] {ι : AlgebraicClosure K →+* PadicAlgCl p} {Ψ : Automorphism p → MulAut P}
  (hΨ : m.Induces ι (globalGalois _) Ψ) (ht : IsOpen (t.ker : Set P))
include hΨ ht

theorem actsIrreducibly_of_isFull (hn : 2 ≤ n) (a : Basis (Fin n) (PadicAlgCl p) (Member t))
    (full : IsFull (globalGalois _) fun σ => LinearMap.toMatrix a a (memberAction t (Ψ σ))) :
    ActsIrreducibly t (globalGalois _) Ψ := fun S hS => by
  have : FiniteDimensional (PadicAlgCl p) (cohomology t) := (finite_dual_iff _).1 (.of_basis a)
  obtain ⟨Y⟩ := nonempty_levelAction m ht
  let b := finBasis (PadicAlgCl p) (cohomology t)
  obtain ⟨s, hs⟩ := Y.exists_rep b (fun _ hf => hf.1) Y.comp_mem_cohomology
  obtain ⟨T, -, hT⟩ := hasBasis_globalGalois.mem_iff.1 (inter_mem hS (Y.eventually_exists_aut hΨ univ_mem))
  let H := fixingSubgroup (Automorphism p) (T : Set (PadicAlgCl p))
  choose r _ above aut using fun σ : H => (hT σ.2).2
  let restriction : H →* GaloisGroup Y.L := .mk' (fun σ => Y.proj (r σ)) fun σ τ =>
    AlgEquiv.ext fun y => Y.τ.injective (ι.injective (by simp [above]))
  let φ : H →* Mat n (PadicAlgCl p) :=
    ((LinearMap.toMatrixAlgEquiv b.dualBasis).symm.trans (LinearMap.toMatrixAlgEquiv a)).toMonoidHom.comp
      ((Units.coeHom _).comp (s.toMonoidHom.comp restriction))
  have hφ (σ) : φ σ = LinearMap.toMatrix a a (memberAction t (Ψ σ)) :=
    congrArg (LinearMap.toMatrix a a) ((LinearMap.toMatrix b.dualBasis b.dualBasis).symm_apply_eq.2
      (aut σ ▸ (Y.toMatrix_memberAction hs (r σ)).symm))
  rw [← Submodule.map_eq_top_iff (e := LinearMap.toMatrix a a), eq_top_iff,
    ← span_eq_top_of_isFull hn full (hasBasis_globalGalois.mem_of_mem trivial) φ hφ, Submodule.span_le]
  exact Set.range_subset_iff.2 fun σ => ⟨_, Submodule.subset_span ⟨σ, (hT σ.2).1, rfl⟩, (hφ σ).symm⟩

theorem isTateSubrepresentation (weil : Galois.AbelianIffWeil) (hX : IsWeil p g X)
    (pos : 0 < finrank (PadicAlgCl p) (Member t)) (irreducible : ActsIrreducibly t (globalGalois _) Ψ) :
    IsTateSubrepresentation fun σ => memberAction t (Ψ σ) := by
  rw [Subspace.dual_finrank_eq] at pos
  have := Module.finite_of_finrank_pos pos
  obtain ⟨Y⟩ := nonempty_levelAction m ht
  obtain ⟨V⟩ := nonempty_layer Y.toLevel hX.surface hX.unmarked
  let b := finBasis (PadicAlgCl p) (cohomology t)
  obtain ⟨s, hs⟩ := Y.exists_rep b (fun _ hf => hf.1) Y.comp_mem_cohomology
  have span := Y.span_eq_top hs hΨ irreducible _ univ_mem
  rw [Set.image_univ] at span
  obtain ⟨A, T, i, simple, injective, hi⟩ := exists_tate pos span <|
    Galois.abelianSubquotient Galois.jordanHolder _ _ _ _ _ _ (isSubquotient_layer hX.surface hX.unmarked Y V hs)
      ((weil _ _ _ _).1.2 (hX.layers _ V))
  refine ⟨Y.L, inferInstance, inferInstance, ι.comp Y.τ.toRingEquiv.toRingHom, A, T,
    i ∘ₗ b.dualBasis.equivFun.toLinearMap, simple, injective.comp b.dualBasis.equivFun.injective, ?_⟩
  filter_upwards [Y.eventually_exists_aut hΨ univ_mem] with σ ⟨r, _, hσ, hr⟩
  refine ⟨Y.proj r, hσ, fun v => (congrArg i ?_).trans (hi _ _)⟩
  rw [← hr, ← Y.toMatrix_memberAction hs]
  exact (LinearMap.toMatrix_mulVec_repr b.dualBasis b.dualBasis _ v).symm

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Summands
