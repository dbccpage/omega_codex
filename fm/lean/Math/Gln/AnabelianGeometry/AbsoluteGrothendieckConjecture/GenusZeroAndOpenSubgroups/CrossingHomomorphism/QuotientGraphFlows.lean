import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CrossingHomomorphism.Obstruction

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CrossingHomomorphism
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section graph
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ} (o t : Fin k → Ω)

theorem sum_comp_mul_eq_sum_fiber (φ : Ω → ZMod p) (z : Fin k → ZMod p) (m : Fin k → Ω) :
    ∑ s, φ (m s) * z s = ∑ ω, φ ω * ∑ s ∈ Finset.univ.filter (fun s => m s = ω), z s := by
  rw [← Finset.sum_fiberwise Finset.univ m (fun s => φ (m s) * z s)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [(Finset.mem_filter.1 hs).2]

theorem flow_iff (z : Fin k → ZMod p) :
    AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Flow p o t z ↔ ∀ φ : Ω → ZMod p, ∑ s, (φ (t s) - φ (o s)) * z s = 0 := by
  constructor
  · intro hz φ
    simp only [sub_mul, Finset.sum_sub_distrib, sum_comp_mul_eq_sum_fiber]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun ω _ => ?_
    rw [hz ω, sub_self]
  · intro h ω
    have e := h (fun ω' => if ω' = ω then 1 else 0)
    simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib] at e
    rw [Finset.sum_filter, Finset.sum_filter]
    exact sub_eq_zero.1 e
end graph

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} {k : ℕ} {c : Fin k → F}
  {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V] [MulAction F V] [ContinuousSMul F V]
  {o t : procyclicCosetSpace c → V}

def locallyConstantCombination (fs : Fin k → locallyConstantModP p V) (a : Fin k → ZMod p) : locallyConstantModP p V := ∑ s, a s • fs s

theorem locallyConstantCombination_apply (fs : Fin k → locallyConstantModP p V) (a : Fin k → ZMod p) (w : V) :
    locallyConstantCombination p fs a w = ∑ s, a s * fs s w := by
  unfold locallyConstantCombination
  rw [locallyConstant_zmod_sum_apply]
  rfl

theorem locallyConstantCombination_d (fs : Fin k → locallyConstantModP p V) (hfs : ∀ s e, fs s (t e) - fs s (o e) = edgeOrbitIndicator p c s e)
    (a : Fin k → ZMod p) (e : procyclicCosetSpace c) :
    locallyConstantCombination p fs a (t e) - locallyConstantCombination p fs a (o e) = a e.1 := by
  classical
  rw [locallyConstantCombination_apply, locallyConstantCombination_apply, ← Finset.sum_sub_distrib]
  simp only [← mul_sub, hfs, unit_ind_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

theorem partB_fwd (hT : isProfiniteTreeModP p c V o t) (fs : Fin k → locallyConstantModP p V)
    (hfs : ∀ s e, fs s (t e) - fs s (o e) = edgeOrbitIndicator p c s e) {Ω : Type} (r : Ω → V)
    (o' t' : Fin k → Ω) (ho' : ∀ s, ∃ x : F, x • r (o' s) = o (baseEdge c s))
    (ht' : ∀ s, ∃ x : F, x • r (t' s) = t (baseEdge c s)) (a : Fin k → ZMod p)
    (ha : ∀ z : F, ∑ s, a s * (fs s (z • o (baseEdge c s)) - fs s (o (baseEdge c s))) = 0) :
    ∃ φ : Ω → ZMod p, ∀ s, a s = φ (t' s) - φ (o' s) := by
  have hinv : ∀ (z : F) (w : V), locallyConstantCombination p fs a (z • w) = locallyConstantCombination p fs a w := by
    intro z w
    have e := ha z
    rw [locallyConstantCombination_apply, locallyConstantCombination_apply, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    rw [← e]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_sub, crossingHom_indep_vertex p hT s (fs s) (hfs s) z w]
  refine ⟨fun ω => locallyConstantCombination p fs a (r ω), fun s => ?_⟩
  obtain ⟨x, hx⟩ := ho' s
  obtain ⟨x', hx'⟩ := ht' s
  show a s = locallyConstantCombination p fs a (r (t' s)) - locallyConstantCombination p fs a (r (o' s))
  rw [← hinv x' (r (t' s)), ← hinv x (r (o' s)), hx, hx', locallyConstantCombination_d p fs hfs a (baseEdge c s)]
  rfl

theorem isLocallyConstant_orbit_map {Ω : Type} [Finite Ω] (r : Ω → V) (orb : V → Ω)
    (horb : ∀ w, ∃ x : F, x • r (orb w) = w) (hdist : ∀ ω ω' (x : F), x • r ω = r ω' → ω = ω') :
    IsLocallyConstant orb := by
  classical
  have exists_place_above₆ : ∀ ω, orb ⁻¹' {ω} = Set.range (fun x : F => x • r ω) := by
    intro ω
    ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro rfl
      exact horb w
    · rintro ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := horb (x • r ω)
      exact (hdist ω _ (y⁻¹ * x) (by rw [mul_smul, inv_smul_eq_iff]; exact hy.symm)).symm
  have hcl : ∀ ω, IsClosed (orb ⁻¹' {ω}) := fun ω => by
    rw [exists_place_above₆]
    exact (isCompact_range (continuous_id.smul continuous_const)).isClosed
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro ω
  have : orb ⁻¹' {ω} = (⋃ ω' ∈ {ω' : Ω | ω' ≠ ω}, orb ⁻¹' {ω'})ᶜ := by
    ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
      Set.mem_ofPred_eq, exists_prop, not_exists, not_and]
    exact ⟨fun h ω' h1 h2 => h1 (h2.symm.trans h), fun h => by_contra fun hne => h _ hne rfl⟩
  rw [this]
  exact (Set.Finite.isClosed_biUnion (Set.toFinite _) fun ω' _ => hcl ω').isOpen_compl

theorem sum_coboundary_mul_crossing_eq_zero (hT : isProfiniteTreeModP p c V o t) (fs : Fin k → locallyConstantModP p V)
    (hfs : ∀ s e, fs s (t e) - fs s (o e) = edgeOrbitIndicator p c s e) {Ω : Type} [Finite Ω] (r : Ω → V)
    (hcover : ∀ w, ∃ ω, ∃ x : F, x • r ω = w) (hdist : ∀ ω ω' (x : F), x • r ω = r ω' → ω = ω')
    (o' t' : Fin k → Ω) (ho' : ∀ s, ∃ x : F, x • r (o' s) = o (baseEdge c s))
    (ht' : ∀ s, ∃ x : F, x • r (t' s) = t (baseEdge c s)) (φ : Ω → ZMod p) (z : F) :
    ∑ s, (φ (t' s) - φ (o' s)) * (fs s (z • o (baseEdge c s)) - fs s (o (baseEdge c s))) = 0 := by
  classical
  rcases isEmpty_or_nonempty (Fin k) with hk | ⟨⟨s0⟩⟩
  · simp
  set a : Fin k → ZMod p := fun s => φ (t' s) - φ (o' s) with hadef
  choose orb horb using hcover
  have hlc := isLocallyConstant_orbit_map r orb horb hdist
  have horb_eq : ∀ ω (x : F), orb (x • r ω) = ω := by
    intro ω x
    obtain ⟨y, hy⟩ := horb (x • r ω)
    exact (hdist ω _ (y⁻¹ * x) (by rw [mul_smul, inv_smul_eq_iff]; exact hy.symm)).symm
  have horb_smul : ∀ (x : F) w, orb (x • w) = orb w := by
    intro x w
    obtain ⟨y, hy⟩ := horb w
    rw [← hy, ← mul_smul, horb_eq, horb_eq]
  let gφ : locallyConstantModP p V := ⟨fun w => φ (orb w), hlc.comp φ⟩
  have hgt : ∀ e, gφ (t e) - gφ (o e) = a e.1 := by
    intro e
    obtain ⟨-, -, heo, het, -⟩ := hT
    rw [edge_eq_out_smul_baseEdge c e]
    obtain ⟨x, hx⟩ := ho' e.1
    obtain ⟨x', hx'⟩ := ht' e.1
    show φ (orb (t (_ • baseEdge c e.1))) - φ (orb (o (_ • baseEdge c e.1))) = a e.1
    rw [het, heo, horb_smul, horb_smul, ← hx, ← hx', horb_eq, horb_eq]
  obtain ⟨C, hC⟩ := hT.2.2.2.2.2.1 (locallyConstantCombination p fs a - gφ) (fun e => by
    show locallyConstantCombination p fs a (t e) - gφ (t e) = locallyConstantCombination p fs a (o e) - gφ (o e)
    linear_combination locallyConstantCombination_d p fs hfs a e - hgt e)
  set w := o (baseEdge c s0)
  have e1 : locallyConstantCombination p fs a (z • w) - gφ (z • w) = C := hC _
  have e2 : locallyConstantCombination p fs a w - gφ w = C := hC _
  have e3 : gφ (z • w) = gφ w := by
    show φ (orb (z • w)) = φ (orb w)
    rw [horb_smul]
  have e4 : locallyConstantCombination p fs a (z • w) - locallyConstantCombination p fs a w = 0 := by
    linear_combination e1 - e2 + e3
  rw [locallyConstantCombination_apply, locallyConstantCombination_apply, ← Finset.sum_sub_distrib] at e4
  rw [← e4]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← mul_sub, crossingHom_indep_vertex p hT s (fs s) (hfs s) z (o (baseEdge c s)) w]

theorem flow_iff_exists_hom_eq_unit_mul (H : orthogonalProcyclicHypotheses p g a b c) (hT : isProfiniteTreeModP p c V o t)
    (hU : ∀ s, (∃ l ∈ locallyConstantHomsZMod p F, l (c s) ≠ 0) → ∀ f : locallyConstantModP p V,
      (∀ e, f (t e) - f (o e) = edgeOrbitIndicator p c s e) → ∃ (z : F) (v : V), f (z • v) ≠ f v)
    (Ω : Type) [Fintype Ω] [DecidableEq Ω] (r : Ω → V)
    (hcover : ∀ w, ∃ ω, ∃ x : F, x • r ω = w) (hdist : ∀ ω ω' (x : F), x • r ω = r ω' → ω = ω')
    (o' t' : Fin k → Ω) (ho' : ∀ s, ∃ x : F, x • r (o' s) = o (baseEdge c s))
    (ht' : ∀ s, ∃ x : F, x • r (t' s) = t (baseEdge c s)) :
    ∃ u : Fin k → ZMod p, (∀ s, u s ≠ 0) ∧ ∀ z : Fin k → ZMod p,
      AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Flow p o' t' z ↔ ∃ l ∈ locallyConstantHomsZMod p F, ∀ s, z s = u s * l (c s) := by
  classical
  choose u hu hul using intersectionFormModP_crossing_eq_unit_mul p H hT hU
  choose fs hfs using fun s => hT.2.2.2.2.2.2 (edgeOrbitIndicator p c s)
  set la : Fin k → F → ZMod p := fun s z => fs s (z • o (baseEdge c s)) - fs s (o (baseEdge c s)) with hladef
  have hlam : ∀ s, la s ∈ locallyConstantHomsZMod p F := fun s => (crossingHom_mem_H0 p hT s (fs s) (hfs s) _).1
  have hom : ∀ s, ∀ l ∈ locallyConstantHomsZMod p F, intersectionFormModP p a b l (la s) = u s * l (c s) :=
    fun s l hl => hul s (fs s) (hfs s) _ l hl
  let Ψ : locallyConstantHomsZMod p F →ₗ[ZMod p] (Fin k → ZMod p) :=
    { toFun := fun l s => u s * (l : F → ZMod p) (c s)
      map_add' := fun l l' => by ext s; simp [mul_add]
      map_smul' := fun m l => by ext s; simp; ring }
  refine ⟨u, hu, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · by_contra hn
    have hnz : z ∉ LinearMap.range Ψ := by
      rintro ⟨l, rfl⟩
      exact hn ⟨l, l.2, fun s => rfl⟩
    obtain ⟨f, hfz, hfW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnz inferInstance
    set α : Fin k → ZMod p := fun s => f (fun j => if s = j then 1 else 0) with hα
    have hf : ∀ y : Fin k → ZMod p, f y = ∑ s, y s * α s := by
      intro y
      rw [LinearMap.pi_apply_eq_sum_univ f y]
      rfl
    have hW : ∀ l ∈ locallyConstantHomsZMod p F, ∑ s, α s * intersectionFormModP p a b l (la s) = 0 := by
      intro l hl
      have h1 : f (Ψ ⟨l, hl⟩) = 0 := by
        have : f (Ψ ⟨l, hl⟩) ∈ (LinearMap.range Ψ).map f := ⟨Ψ ⟨l, hl⟩, ⟨⟨l, hl⟩, rfl⟩, rfl⟩
        rw [hfW] at this
        exact this
      rw [hf] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hom s l hl]
      show α s * (u s * l (c s)) = u s * l (c s) * α s
      ring
    have hsum : (fun z' => ∑ s, α s * la s z') ∈ locallyConstantHomsZMod p F := by
      have : (fun z' => ∑ s, α s * la s z') = ∑ s, α s • la s := by
        ext z'
        simp [Finset.sum_apply]
      rw [this]
      exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (hlam s)
    have hz0 : ∀ z', ∑ s, α s * la s z' = 0 := by
      intro z'
      refine eq_zero_of_forall_intersectionFormModP_eq_zero p H _ hsum (fun l hl => ?_) z'
      rw [intersectionFormModP_sum_right]
      exact hW l hl
    obtain ⟨φ, hφ⟩ := partB_fwd p hT fs hfs r o' t' ho' ht' α hz0
    apply hfz
    rw [hf]
    have := (flow_iff p o' t' z).1 hz φ
    rw [← this]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hφ s, mul_comm]
  · obtain ⟨l, hl, hzl⟩ := hz
    rw [flow_iff]
    intro φ
    have e := sum_coboundary_mul_crossing_eq_zero p hT fs hfs r hcover hdist o' t' ho' ht' φ
    have h0 : intersectionFormModP p a b l (fun z' => ∑ s, (φ (t' s) - φ (o' s)) * la s z') = 0 := by
      have : (fun z' => ∑ s, (φ (t' s) - φ (o' s)) * la s z') = fun _ => 0 := funext e
      rw [this]
      simp [intersectionFormModP]
    rw [intersectionFormModP_sum_right] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hzl s, hom s l hl]
end
end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CrossingHomomorphism
