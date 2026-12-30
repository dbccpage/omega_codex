import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.HodgeTateFiltrationNotKept
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.GenericCharacters

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two
open Filter Topology Descent Density Forms.Rigidity
open AnabelianReciprocityLaw.DeRham (act)

attribute [local instance] Levels.compactSpace_openSubgroup

variable {p g g' r : ℕ} [Fact p.Prime] {P P' : Type} [Group P] [TopologicalSpace P] [Group P'] [TopologicalSpace P']
  {Y : Curve p (PadicAlgCl p) P} {Y' : Curve p (PadicAlgCl p) P'} {ψ θ : Character p P}

theorem isWeightOne_of_isSemiInvariant {α : P → ℂ_[p]}
    (h : IsSemiInvariant (localAut Y) ⊤ (fun σ => (cyclotomicValue σ)⁻¹) α) : IsWeightOne Y α := by
  refine ⟨continuousOn_univ.1 h.1.1, fun x y => h.1.2 x trivial y trivial,
    eventually_map.2 (h.2.mono fun σ h y s cont hs => ?_)⟩
  have : ⇑s = act σ := UniformSpace.Completion.ext cont (AnabelianReciprocityLaw.DeRham.continuous_act σ) fun z =>
    (hs z).trans (AnabelianReciprocityLaw.DeRham.act_coe σ z).symm
  rw [this, h y trivial]
  exact (mul_inv_cancel_left₀ (a := cyclotomicValue σ) (by simp [cyclotomicValue]) _).symm

theorem Leaf.Contains.eq_one_of_weightOne {L : Leaf Y r} (h : L.Contains θ) {y : P}
    (hy : ∀ m, IsWeightOne Y m → m y = 0) : θ y = 1 := by
  obtain ⟨ε, pos, h⟩ := h
  refine h y ?_
  simp [Leaf.ω, hy _ (isWeightOne_of_isSemiInvariant L.weight₀), hy _ (isWeightOne_of_isSemiInvariant L.weight₁), pos.le]

variable [IsTopologicalGroup P] [IsTopologicalGroup P']

theorem Leaf.Contains.isOpen_ker_twist {L : Leaf Y r} (h : L.Contains θ) (hψ : IsOpen (ψ.ker : Set P)) :
    IsOpen ((ψ * θ).ker : Set P) := by
  obtain ⟨ε, pos, h⟩ := h
  have := continuousOn_univ.1 L.weight₀.1.1
  have := continuousOn_univ.1 L.weight₁.1.1
  have : Tendsto (‖L.ω ·‖) (𝓝 1) (𝓝 0) := Continuous.tendsto' (by unfold Leaf.ω; fun_prop) _ _ <| by
    simp [Leaf.ω, L.weight₀.1.map_one, L.weight₁.1.map_one]
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  filter_upwards [this.eventually_le_const pos, hψ.mem_nhds ψ.ker.one_mem] with y small hy
  simpa [h y small] using hy

variable (Y g) in
structure HasDichotomy : Prop where
  isDeep : IsDeep Y g
  facts : HasHodgeTateDecomposition₂ Y
  exists_leaf : ∃ L : Leaf Y (2 * g - 2), ∀ ψ : Character p P, IsOpen (ψ.ker : Set P) → ψ ≠ 1 →
    IsScalarAt Y ψ ∧ KeepsFiltration Y ψ ∨ L.IsBig ψ

variable [CompactSpace P] [TotallyDisconnectedSpace P] [RiemannExistence]

theorem IsGaloisCover.bigAtCharacter {j : P' →* P} (hj : IsGaloisCover Y Y' j) (h : HasDichotomy g Y)
    (h' : HasDichotomy g' Y') (hψ : IsOpen (ψ.ker : Set P)) (ne : ψ ≠ 1)
    (moves : ¬ (IsScalarAt Y ψ ∧ KeepsFiltration Y ψ)) (kills : ∀ y, ψ (j y) = 1) : BigAtCharacter Y' g' := by
  obtain ⟨deep, facts, L, h⟩ := h
  obtain ⟨L', h'⟩ := h'.exists_leaf
  obtain ⟨θ, hθ, ⟨_, ⟨y, rfl⟩, hy⟩, gram⟩ := (h ψ hψ ne).resolve_left moves ⟨j.range, hj.1.isOpen_range⟩
  have hψθ := hθ.isOpen_ker_twist hψ
  have hψθ' : IsOpen (((ψ * θ).comp j).ker : Set P') := hψθ.preimage hj.1.continuous
  have ne : ψ * θ ≠ 1 := DFunLike.ne_iff.2 ⟨_, hy⟩
  have := mt (hj.keepsFiltration deep.surface (le_trans (by decide) deep.six_le) hψθ) <|
    not_keepsFiltration deep.surface facts hψθ ne (Density.Torelli.actsIrreducibly clifford deep hψθ ne gram)
  obtain ⟨θ', hθ', ⟨z, -, hz⟩, gram⟩ := (h' _ hψθ' (DFunLike.ne_iff.2 ⟨y, hy⟩)).resolve_left (this ·.2) ⊤
  refine ⟨_, hθ'.isOpen_ker_twist hψθ', DFunLike.ne_iff.2 ⟨z, hz⟩, fun x hx => ?_, gram⟩
  simp [kills, hθ'.eq_one_of_weightOne hx, hθ.eq_one_of_weightOne (y := j x) fun m hm => hx _ (hj.isWeightOne hm)]

omit [RiemannExistence] [TotallyDisconnectedSpace P] in
variable (Y) in
theorem isGaloisCover_inclusion {V W : OpenNormalSubgroup P} (le : V.toSubgroup ≤ W.toSubgroup) :
    IsGaloisCover (Y.restrict W.toOpenSubgroup) (Y.restrict V.toOpenSubgroup) (Subgroup.inclusion le) where
  isOpenEmbedding := .inclusion le (V.isOpen.preimage continuous_subtype_val)
  normal := by rw [Subgroup.inclusion_range]; infer_instance
  map_aut := by
    filter_upwards [eventually_map.1 (Density.Torelli.eventually_mem_galois (Y.restrict V.toOpenSubgroup)),
      eventually_map.1 (Density.Torelli.eventually_mem_galois (Y.restrict W.toOpenSubgroup))] with σ hV hW y
    exact Subtype.ext ((Curve.coe_restrict_aut (h := hV) (γ := y)).trans
      (Curve.coe_restrict_aut (h := hW) (γ := Subgroup.inclusion le y)).symm)

theorem eventually_hasBigMonodromy_of (moves : SomeMemberMoves Y)
    (h : ∀ᶠ V : OpenNormalSubgroup P in atBot, ∃ g, HasDichotomy g (Y.restrict V.toOpenSubgroup)) :
    ∀ᶠ V : OpenNormalSubgroup P in atBot, HasBigMonodromy (Y.restrict V.toOpenSubgroup) := by
  obtain ⟨W, ⟨ψ, hψ, ne, moves⟩, g, hW⟩ := (moves.and_eventually h).exists
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (W.isOpen.isOpenMap_subtype_val _ hψ) ⟨1, ψ.ker.one_mem, rfl⟩
  filter_upwards [h, eventually_le_atBot W, eventually_le_atBot N] with V ⟨g', hV⟩ le le'
  exact hasBigMonodromy_of_bigAtCharacter hV.isDeep <| (isGaloisCover_inclusion Y le).bigAtCharacter hW hV hψ ne moves
    fun y => (Subtype.val_injective.mem_set_image (a := Subgroup.inclusion le y) (s := ψ.ker)).1 (hN (le' y.2))

end MainClauses.AnabelianReciprocity.ProP.Two
