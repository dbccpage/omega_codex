import Gln.AnabelianGeometry.ReciprocityLaw.LObject.GroupRing

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.CompletedGroupRing
open Filter Topology Function

variable {ℓ : ℕ} [Fact ℓ.Prime] {G H M : Type} [Group G] [TopologicalSpace G] [Group H]
  [TopologicalSpace H] [AddCommGroup M] [Module ℤ_[ℓ] M] [TopologicalSpace M] [ContinuousAdd M]
  [ContinuousSMul ℤ_[ℓ] M]

variable (G) in
def wholeGroup : OpenNormalSubgroup G := ⟨⊤, ⟨fun _ _ _ => trivial⟩⟩

variable (ℓ G) in
def augmentation : CompletedGroupRing ℓ G →ₐ[ℤ_[ℓ]] ℤ_[ℓ] := lift ℓ (wholeGroup G) 1 fun _ _ => rfl

@[simp] theorem augmentation_of (g : G) : augmentation ℓ G (of ℓ g) = 1 := lift_of ..

def coefficients (a : CompletedGroupRing ℓ G) (N : OpenNormalSubgroup G) :
    G ⧸ N.toSubgroup → ℤ_[ℓ] := (component ℓ N a).coeff

instance instTopologicalSpace : TopologicalSpace (CompletedGroupRing ℓ G) := .induced coefficients inferInstance

theorem isEmbedding_coefficients : IsEmbedding (coefficients (ℓ := ℓ) (G := G)) :=
  ⟨⟨rfl⟩, fun _ _ h => ext fun N =>
    MonoidAlgebra.coeff_injective (DFunLike.coe_injective (congrFun h N))⟩

instance instT2Space : T2Space (CompletedGroupRing ℓ G) := isEmbedding_coefficients.t2Space

instance instTotallyDisconnectedSpace : TotallyDisconnectedSpace (CompletedGroupRing ℓ G) :=
  isEmbedding_coefficients.isTotallyDisconnected_range.1
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

theorem continuous_coeff (N : OpenNormalSubgroup G) (q : G ⧸ N.toSubgroup) :
    Continuous fun a : CompletedGroupRing ℓ G => (component ℓ N a).coeff q :=
  (continuous_apply q).comp ((continuous_apply N).comp isEmbedding_coefficients.continuous)

theorem continuous_of_coeff {X : Type} [TopologicalSpace X] {f : X → CompletedGroupRing ℓ G}
    (h : ∀ N q, Continuous fun x => (component ℓ N (f x)).coeff q) : Continuous f :=
  isEmbedding_coefficients.continuous_iff.2 (continuous_pi fun N => continuous_pi (h N))

instance instContinuousSMulPadicInt : ContinuousSMul ℤ_[ℓ] (CompletedGroupRing ℓ G) :=
  ⟨continuous_of_coeff fun N q => continuous_fst.mul (continuous_coeff N q).snd'⟩

theorem eventually_component {a : CompletedGroupRing ℓ G} {U : Set (CompletedGroupRing ℓ G)}
    (hU : U ∈ 𝓝 a) : ∀ᶠ N in atBot, ∀ b, component ℓ N b = component ℓ N a → b ∈ U := by
  rw [isEmbedding_coefficients.nhds_eq_comap, nhds_pi] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨I, hI, t, ht, htV⟩ := mem_pi.1 hV
  filter_upwards [hI.eventually_all.2 fun N _ => eventually_le_atBot N] with N hN b hb
  refine hVU (htV fun N' hN' => ?_)
  rw [coefficients, ← mapDomain_component b (hN N' hN'), hb, mapDomain_component a (hN N' hN')]
  exact mem_of_mem_nhds (ht N')

theorem dense_span_of :
    Dense (Submodule.span ℤ_[ℓ] (Set.range (of ℓ (G := G))) : Set (CompletedGroupRing ℓ G)) := by
  refine fun a => mem_closure_iff_nhds.2 fun U hU => ?_
  have : Nonempty (OpenNormalSubgroup G) := ⟨wholeGroup G⟩
  obtain ⟨N, hN⟩ := (eventually_component hU).exists
  obtain ⟨b, hb, h⟩ : component ℓ N a ∈
      (Submodule.span ℤ_[ℓ] (Set.range (of ℓ))).map (component ℓ N).toLinearMap := by
    induction component ℓ N a using MonoidAlgebra.induction_on with
    | of q =>
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨of ℓ g, Submodule.subset_span ⟨g, rfl⟩, rfl⟩
    | add _ _ hx hy => exact add_mem hx hy
    | smul c _ hx => exact Submodule.smul_mem _ c hx
  exact ⟨b, hN b h, hb⟩

theorem induction_closed {P : CompletedGroupRing ℓ G → Prop} (closed : IsClosed {a | P a})
    (group : ∀ g, P (of ℓ g)) (add : ∀ a b, P a → P b → P (a + b))
    (smul : ∀ (c : ℤ_[ℓ]) a, P a → P (c • a)) (a : CompletedGroupRing ℓ G) : P a :=
  dense_span_of.induction (fun _ h => Submodule.span_induction (p := fun a _ => P a)
    (Set.forall_mem_range.2 group) (by simpa using smul 0 _ (group 1)) (fun a b _ _ => add a b)
    (fun c a _ => smul c a) h) closed a

omit [ContinuousAdd M] [ContinuousSMul ℤ_[ℓ] M] in
theorem continuousLinearMap_ext [T2Space M] {Φ Ψ : CompletedGroupRing ℓ G →L[ℤ_[ℓ]] M}
    (h : ∀ g, Φ (of ℓ g) = Ψ (of ℓ g)) : Φ = Ψ :=
  ContinuousLinearMap.ext_on dense_span_of (Set.forall_mem_range.2 h)

variable [IsTopologicalGroup G]

theorem continuous_of : Continuous (of ℓ (G := G)) := continuous_of_coeff fun N q =>
  (continuous_of_discreteTopology (f := fun p : G ⧸ N.toSubgroup =>
    (MonoidAlgebra.single p (1 : ℤ_[ℓ])).coeff q)).comp QuotientGroup.continuous_mk

variable [CompactSpace G]

instance instIsTopologicalRing : IsTopologicalRing (CompletedGroupRing ℓ G) where
  continuous_add := continuous_of_coeff fun N q =>
    (continuous_coeff N q).fst'.add (continuous_coeff N q).snd'
  continuous_neg := continuous_of_coeff fun N q => (continuous_coeff N q).neg
  continuous_mul := continuous_of_coeff fun N q => by
    have := Fintype.ofFinite (G ⧸ N.toSubgroup)
    simp only [map_mul, MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype, zero_mul,
      implies_true]
    exact continuous_finsetSum _ fun p _ =>
      (continuous_coeff N _).fst'.mul (continuous_coeff N _).snd'

def ofCoefficients (N : OpenNormalSubgroup G) :
    (G ⧸ N.toSubgroup → ℤ_[ℓ]) ≃ₗ[ℤ_[ℓ]] MonoidAlgebra ℤ_[ℓ] (G ⧸ N.toSubgroup) :=
  (MonoidAlgebra.basis _ _).equivFun.symm

@[simp] theorem ofCoefficients_coefficients (a : CompletedGroupRing ℓ G) (N : OpenNormalSubgroup G) :
    ofCoefficients N (coefficients a N) = component ℓ N a :=
  (ofCoefficients N).apply_symm_apply (component ℓ N a)

theorem continuous_comp_component (N : OpenNormalSubgroup G)
    (φ : MonoidAlgebra ℤ_[ℓ] (G ⧸ N.toSubgroup) →ₗ[ℤ_[ℓ]] M) :
    Continuous fun a => φ (component ℓ N a) :=
  ((φ ∘ₗ (ofCoefficients N).toLinearMap).continuous_on_pi.comp
    (continuous_pi (continuous_coeff N))).congr fun a => congrArg φ (ofCoefficients_coefficients a N)

instance instCompactSpace : CompactSpace (CompletedGroupRing ℓ G) := by
  refine IsClosedEmbedding.compactSpace ⟨isEmbedding_coefficients, ?_⟩
  let push (N' N : OpenNormalSubgroup G) (h : N' ≤ N) := (ofCoefficients N).symm.toLinearMap ∘ₗ
    (MonoidAlgebra.mapDomainAlgHom ℤ_[ℓ] ℤ_[ℓ]
      (QuotientGroup.map N'.toSubgroup N.toSubgroup (.id G) h)).toLinearMap ∘ₗ
      (ofCoefficients N').toLinearMap
  have range : Set.range (coefficients (ℓ := ℓ) (G := G)) =
      ⋂ (N') (N) (h), {c | push N' N h (c N') = c N} := by
    ext c
    simp only [Set.mem_iInter, push, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_eq]
    constructor
    · rintro ⟨a, rfl⟩ N' N h
      simpa using mapDomain_component a h
    · exact fun h => ⟨⟨fun N => ofCoefficients N (c N), h⟩,
        funext fun N => (ofCoefficients N).symm_apply_apply (c N)⟩
  rw [range]
  exact isClosed_iInter fun N' => isClosed_iInter fun N => isClosed_iInter fun h =>
    isClosed_eq ((push N' N h).continuous_on_pi.comp (continuous_apply N')) (continuous_apply N)

theorem continuous_lift {A : Type} [Ring A] [Algebra ℤ_[ℓ] A] [TopologicalSpace A] [ContinuousAdd A]
    [ContinuousSMul ℤ_[ℓ] A] (N : OpenNormalSubgroup G) (r : G →* A) (h : N.toSubgroup ≤ r.ker) :
    Continuous (lift ℓ N r h) :=
  continuous_comp_component N
    (MonoidAlgebra.lift ℤ_[ℓ] A _ (QuotientGroup.lift N.toSubgroup r h)).toLinearMap

theorem continuous_augmentation : Continuous (augmentation ℓ G) := continuous_lift ..

theorem continuous_map (f : G →* H) (hf : Continuous f) : Continuous (map ℓ f hf) :=
  continuous_of_coeff fun N q => continuous_comp_component (preimage f hf N)
    ((MonoidAlgebra.basis _ ℤ_[ℓ]).coord q ∘ₗ (MonoidAlgebra.mapDomainAlgHom ℤ_[ℓ] ℤ_[ℓ]
      (QuotientGroup.map (preimage f hf N).toSubgroup N.toSubgroup f le_rfl)).toLinearMap)

theorem map_surjective (f : G →* H) (hf : Continuous f) (h : Surjective f) :
    Surjective (map ℓ f hf) := by
  refine induction_closed (isCompact_range (continuous_map f hf)).isClosed
    (h.forall.2 fun g => ⟨_, map_of f hf g⟩) ?_ ?_
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, map_add ..⟩
  · rintro c _ ⟨a, rfl⟩
    exact ⟨c • a, map_const_smul ..⟩

variable (ℓ) in
def integral (N : OpenNormalSubgroup G) (φ : G ⧸ N.toSubgroup → M) :
    CompletedGroupRing ℓ G →L[ℤ_[ℓ]] M :=
  ⟨(MonoidAlgebra.basis _ ℤ_[ℓ]).constr ℕ φ ∘ₗ (component ℓ N).toLinearMap,
    continuous_comp_component N ((MonoidAlgebra.basis _ ℤ_[ℓ]).constr ℕ φ)⟩

@[simp] theorem integral_of (N : OpenNormalSubgroup G) (φ : G ⧸ N.toSubgroup → M) (g : G) :
    integral ℓ N φ (of ℓ g) = φ g :=
  (MonoidAlgebra.basis _ ℤ_[ℓ]).constr_basis ℕ φ g

theorem eventually_eq_integral [DiscreteTopology M] (Φ : CompletedGroupRing ℓ G →L[ℤ_[ℓ]] M) :
    ∀ᶠ N in atBot, ∃ φ, integral ℓ N φ = Φ := by
  filter_upwards [eventually_component (a := 0)
    (((isOpen_discrete {0}).preimage Φ.continuous).mem_nhds Φ.map_zero)] with N hN
  refine ⟨fun q => Φ (of ℓ q.out), continuousLinearMap_ext fun g => ?_⟩
  rw [integral_of, ← sub_eq_zero, ← map_sub]
  exact hN _ (by simp)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.CompletedGroupRing
