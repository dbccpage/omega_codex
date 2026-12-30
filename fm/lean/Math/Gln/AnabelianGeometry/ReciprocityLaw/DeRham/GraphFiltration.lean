import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.GraphHomology
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalData

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Graph
open Filter Topology Matrix MulAut
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal (padicAbsGaloisGroup)
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups E1 VertexStabiliser₂ St inc prj)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (yG prV)
open AbsoluteGrothendieck.NodalCurveGraphOfGroups (ProfinitePresentationProperty PwA chA)
open AbsoluteGrothendieck.ClosedProfiniteNodalTheorem (IsClosedSurfaceGroupExtension₂ LeglessNodalConclusion)

variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] {π : E →* Γ}

theorem exists_inv_mul_mem {H H' : Subgroup E} (h : H.map π = H'.map π) {e : E} (he : e ∈ H') :
    ∃ a : π.ker, (a : E)⁻¹ * e ∈ H := by
  obtain ⟨γ, hγ, hπ⟩ := h.ge ⟨e, he, rfl⟩
  exact ⟨⟨e * γ⁻¹, by simp [hπ]⟩, by simpa using hγ⟩

variable [TopologicalSpace E] {l : π.ker → ℚ_[p]}

theorem apply_conj_inv_mul (hl : l ∈ filledH1 p (nl π.ker)) (a : π.ker) (e : E) (u : π.ker) :
    l (conjNormal ((a : E)⁻¹ * e) u) = l (conjNormal e u) := by
  rw [show conjNormal ((a : E)⁻¹ * e) u = a⁻¹ * conjNormal e u * a from
    Subtype.ext (by simp [mul_assoc]), hl.2.1, hl.2.1, apply_inv hl, neg_add_cancel_comm]

variable [IsTopologicalGroup E] {k g N : ℕ} {G : CuspidalGraphOfGroups π.ker k 0}

theorem comp_conj_mem (hl : l ∈ filledH1 p (nl π.ker)) (e : E) :
    (fun u => l (conjNormal e u)) ∈ filledH1 p (nl π.ker) :=
  ⟨hl.1.comp (continuous_induced_rng.2 ((continuous_subtype_val.const_mul e).mul_const e⁻¹)),
    by simp only [map_mul, hl.2.1, implies_true], (·.elim0)⟩

theorem conj_mem_vertex {v} {γ : E} (hγ : γ ∈ VertexStabiliser₂ G v) (d : G.D v) : conjNormal γ d.1 ∈ G.D v :=
  (Subgroup.mem_map_iff_mem π.ker.subtype_injective).1
    ((Subgroup.mem_normalizer_iff.1 hγ.2 _).1 ⟨d, d.2, rfl⟩)

variable (G) in
structure IsGraphOfCurves : Prop where
  continuous : Continuous π
  presentation : ProfinitePresentationProperty G
  isOpen : IsOpen (((E1 G).map π).map Γ.subtype : Set (padicAbsGaloisGroup p))
  isClosed : ∀ v, IsClosed (G.D v : Set π.ker)
  isClosed_vertex : ∀ v, IsClosed (VertexStabiliser₂ G v : Set E)
  map_vertex : ∀ v, (VertexStabiliser₂ G v).map π = (E1 G).map π
  mem_vertex : ∀ v (a : π.ker), (a : E) ∈ VertexStabiliser₂ G v → a ∈ G.D v
  flag_le : ∀ b, St G b ≤ VertexStabiliser₂ G (G.vx b)
  map_flag : ∀ b, (St G b).map π = (E1 G).map π
  conj_flag : ∀ b, ∀ γ ∈ St G b, PwA (G.y b) (chA p (π γ).1) (conjNormal γ (G.y b))
  edge : ∀ i, ∀ γ ∈ St G (.inl (i, true)), (G.t i : E)⁻¹ * γ * G.t i ∈ St G (.inl (i, false))
  curve : ∀ v, AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.IsQuotE p (inc G v) (prV G v) (yG G v) (G.gv v) True

theorem IsGraphOfCurves.apply_conj_flag (hG : IsGraphOfCurves G) (hl : l ∈ filledH1 p (nl π.ker))
    {e : E} (he : e ∈ E1 G) (b) : l (conjNormal e (G.y b)) = cyclotomic (π e).1 * l (G.y b) := by
  obtain ⟨a, ha⟩ := exists_inv_mul_mem (hG.map_flag b) he
  rw [← apply_conj_inv_mul hl a, apply_cyclotomic_power hl (hG.conj_flag b _ ha), map_mul, map_inv,
    MonoidHom.mem_ker.1 a.2, inv_one, one_mul]

variable [CompactSpace E]

omit [IsTopologicalGroup E] in
theorem compactSpace_ker (h : Continuous π) : CompactSpace π.ker :=
  isCompact_iff_compactSpace.1 (isClosed_singleton.preimage h).isCompact

theorem IsGraphOfCurves.apply_conj (hG : IsGraphOfCurves G) (hl : l ∈ filledH1 p (nl π.ker))
    (hD : ∀ v (d : G.D v), l d = 0) {e : E} (he : e ∈ E1 G) (u : π.ker) :
    l (conjNormal e u) - l u = 0 := by
  have := compactSpace_ker hG.continuous
  choose a ha using fun v => exists_inv_mul_mem (hG.map_vertex v) he
  have huniq (v) (a' : π.ker) (h : (a' : E)⁻¹ * e ∈ VertexStabiliser₂ G v) : l (a v) = l a' := by
    have := hD v ⟨(a v)⁻¹ * a', hG.mem_vertex v _ (by
      simpa [mul_assoc] using mul_mem (ha v) (inv_mem h))⟩
    rwa [hl.2.1, apply_inv hl, neg_add_eq_zero] at this
  refine eq_zero_of_coboundary hG.presentation (sub_mem (comp_conj_mem hl e) hl) (fun v d => ?_)
    (fun v => l (a v)) (fun i => ?_) u
  · rw [Pi.sub_apply, hD, sub_zero, ← apply_conj_inv_mul hl (a v)]
    exact hD v ⟨_, conj_mem_vertex (ha v) d⟩
  · obtain ⟨s, hs⟩ := exists_inv_mul_mem (hG.map_flag (.inl (i, true))) he
    rw [huniq (G.vt i) s (hG.flag_le _ hs), huniq (G.vo i) ((conjNormal e (G.t i))⁻¹ * s * G.t i)
      (hG.flag_le _ (by simpa [mul_assoc] using hG.edge i _ hs)), hl.2.1, hl.2.1, apply_inv hl,
      Pi.sub_apply]
    ring

variable [T2Space E]

theorem isGraphOfCurves [TotallyDisconnectedSpace E] (hp : p ≠ 2) {α β : Fin g → π.ker}
    (hπ : IsClosedSurfaceGroupExtension₂ p π α β) (hG : LeglessNodalConclusion p π g G) : IsGraphOfCurves G := by
  obtain ⟨-, -, -, ho, -, -, hv, hb, he⟩ := AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.nodal_stabiliser_properties_holds p hp Γ E π g 0 α β _ k G
    (AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.surfaceExtension_no_cusps_of_closed hπ) (AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.nodal_of_leglessNodalConclusion hG)
  obtain ⟨hΓ, hc, hs, -⟩ := hπ
  obtain ⟨-, hstr, -, -, hpres, -, -, -, -, -, hcurve⟩ := hG
  have := compactSpace_ker hc
  exact {
    continuous := hc
    presentation := AbsoluteGrothendieck.NodalCurveGraphOfGroups.profinite_universal_property_holds _ _ _ G hpres
    isOpen := hΓ.isOpenMap_subtype_val _ <| (MonoidHom.isOpenQuotientMap_of_isQuotientMap
      (hc.isClosedMap.isQuotientMap hc hs)).isOpenMap _ ho
    isClosed v := (hstr.1 v).1
    isClosed_vertex v := (hv v).1
    map_vertex v := (hv v).2.1
    mem_vertex v a h := (Subgroup.mem_map_iff_mem π.ker.subtype_injective).1 ((hv v).2.2.le ⟨h, a.2⟩)
    flag_le b := (hb b).2.1
    map_flag b := (hb b).2.2.1
    conj_flag b := (hb b).2.2.2.2.2.1
    edge i γ := ((he _ _ _ ⟨i, .inl ⟨rfl, rfl, rfl⟩⟩).2 γ).1
    curve := hcurve }

variable (hC : FilledIsCurveRep)
include hC

theorem IsGraphOfCurves.exists_vertexRep (hG : IsGraphOfCurves G) {v}
    (b : Module.Basis (Fin N) ℚ_[p] (filledH1 p (yG G v))) :
    ∃ τ, IsCurveRep N τ ∧ ∀ (γ : E) (hγ : γ ∈ VertexStabiliser₂ G v) (d : G.D v),
      cls b ⟨_, conj_mem_vertex hγ d⟩ = τ (π γ).1 *ᵥ cls b d := by
  have := compactSpace_ker hG.continuous
  have : CompactSpace (G.D v) := isCompact_iff_compactSpace.1 (hG.isClosed v).isCompact
  have : CompactSpace (VertexStabiliser₂ G v) := isCompact_iff_compactSpace.1 (hG.isClosed_vertex v).isCompact
  have hopen : IsOpen ((prj π (VertexStabiliser₂ G v)).range : Set (padicAbsGaloisGroup p)) := by
    rw [prj, MonoidHom.range_comp, MonoidHom.range_comp, Subgroup.range_subtype, hG.map_vertex]
    exact hG.isOpen
  have hker (γ : VertexStabiliser₂ G v) : γ ∈ (prV G v).ker ↔ γ.1 ∈ π.ker :=
    Subtype.ext_iff.trans (Subtype.ext_iff (a1 := π γ) (a2 := 1)).symm
  obtain ⟨τ, hτ, h⟩ := hC p _ _ _ (inc G v) (prV G v) _ _ N _ b hopen
    (continuous_induced_rng.2 (hG.continuous.comp continuous_subtype_val).subtype_val)
    (MonoidHom.rangeRestrict_surjective _)
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (VertexStabiliser₂ G v).subtype h)))
    (le_antisymm (by rintro _ ⟨d, rfl⟩; exact (hker _).2 d.1.2)
      fun γ h => ⟨⟨⟨γ, (hker γ).1 h⟩, hG.mem_vertex v _ γ.2⟩, rfl⟩) (hG.curve v)
  exact ⟨τ, hτ, fun γ hγ d => h ⟨γ, hγ⟩ d _ rfl⟩

variable (b : Module.Basis (Fin N) ℚ_[p] (filledH1 p (nl π.ker))) {τ : LocalRep p N}
  (hτ : ∀ e u, τ (π e).1 *ᵥ cls b u = cls b (conjNormal e u))
include hτ

theorem IsGraphOfCurves.hasFiltration (hG : IsGraphOfCurves G) : HasFiltration IsCurveRep τ := by
  have := compactSpace_ker hG.continuous
  have := Module.Finite.of_basis b
  have hext (v) (f : filledH1 p (yG G v)) :=
    exists_extension (x := nl π.ker) hG.presentation hG.isClosed (Pi.single v f)
  have (v : Fin (G.r + 1)) : Module.Finite ℚ_[p] (filledH1 p (yG G v)) := by
    refine Submodule.finiteDimensional_of_le (S₂ := (filledH1 p (nl π.ker)).map
      (LinearMap.funLeft ℚ_[p] ℚ_[p] (G.D v).subtype)) fun f hf => ?_
    obtain ⟨l, hl, h⟩ := hext v ⟨f, hf⟩
    exact ⟨l, hl, funext fun d => by simpa using h v d⟩
  have hbasis (v) : ∃ n, Nonempty (Module.Basis (Fin n) ℚ_[p] (filledH1 p (yG G v))) :=
    ⟨_, ⟨Module.finBasis _ _⟩⟩
  choose n hn using hbasis
  have B (v) := (hn v).some
  choose τ' hcurve hτ' using fun v => hG.exists_vertexRep hC (B v)
  have hproj (v) : ∃ q : Matrix (Fin (n v)) (Fin N) ℚ_[p],
      (∀ d : G.D v, q *ᵥ cls b d = cls (B v) d) ∧ ∀ w, w ≠ v → ∀ d : G.D w, q *ᵥ cls b d = 0 := by
    choose l hl h using fun i => hext v (B v i)
    choose q hq using fun i => exists_dotProduct_cls b (hl i)
    exact ⟨q, fun d => funext fun i => (hq i d).trans (by simp [h, cls]),
      fun w hw d => funext fun i => (hq i d).trans (by simp [h, Pi.single_eq_of_ne hw])⟩
  choose q hsame hne using hproj
  let V₁ := Submodule.span ℚ_[p] {z | ∃ (v : _) (d : G.D v), cls b d = z}
  have hV (v) (d : G.D v) : cls b d ∈ V₁ := Submodule.subset_span ⟨v, d, rfl⟩
  have hrow {c c' : Fin N → ℚ_[p]} (h : ∀ v (d : G.D v), c ⬝ᵥ cls b d = c' ⬝ᵥ cls b d) {z}
      (hz : z ∈ V₁) : c ⬝ᵥ z = c' ⬝ᵥ z :=
    LinearMap.eqOn_span (f := dotProductEquiv ℚ_[p] _ c) (g := dotProductEquiv ℚ_[p] _ c')
      (by rintro _ ⟨v, d, rfl⟩; exact h v d) hz
  refine ⟨V₁, _, n, τ', q, hcurve, fun y => ?_,
    mem_of_superset (hG.isOpen.mem_nhds (one_mem _)) ?_⟩
  · let W := V₁.map (LinearMap.pi fun v => (q v).mulVecLin)
    suffices y ∈ W from this.imp fun _ h => ⟨h.1, congrFun h.2⟩
    rw [← Finset.univ_sum_single y]
    refine sum_mem fun v _ => mem_of_cls_mem (B v)
      (W := W.comap (LinearMap.single ℚ_[p] (fun v => Fin (n v) → ℚ_[p]) v))
      (fun d => ⟨_, hV v d, funext fun w => ?_⟩) (y v)
    obtain rfl | h := eq_or_ne w v
    · simpa using hsame w d
    · simpa [h] using hne w v h.symm d
  rintro _ ⟨_, ⟨e, he, rfl⟩, rfl⟩
  rw [Subgroup.subtype_apply]
  refine ⟨?_, fun v z hz => ?_, fun z hz hq => ?_⟩
  · let A : Module.End ℚ_[p] (Fin N → ℚ_[p]) := (τ (π e).1).mulVecLin - 1
    refine mem_of_cls_mem b (W := V₁.comap A) fun u => ?_
    change τ (π e).1 *ᵥ cls b u - cls b u ∈ V₁
    refine mem_of_dotProduct fun c hc => ?_
    rw [hτ, dotProduct_sub]
    exact hG.apply_conj (dotProduct_cls_mem b c) (fun v d => hc _ (hV v d)) he u
  · suffices h : ∀ w (d : G.D w),
        (q v * τ (π e).1) *ᵥ cls b d = (τ' v (π e).1 * q v) *ᵥ cls b d by
      rw [mulVec_mulVec, mulVec_mulVec]
      exact funext fun i => hrow (fun w d => congrFun (h w d) i) hz
    intro w d
    obtain ⟨γ, hγ, hπ⟩ := (hG.map_vertex w).ge ⟨e, he, rfl⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hπ, hτ]
    obtain rfl | h := eq_or_ne w v
    · rw [hsame, ← hτ' w γ hγ, ← hsame]
    · rw [hne v w h d, hne v w h ⟨_, conj_mem_vertex hγ d⟩, mulVec_zero]
  · let A := τ (π e).1 - cyclotomic (π e).1 • 1
    have hA (z) : A *ᵥ z = τ (π e).1 *ᵥ z - cyclotomic (π e).1 • z := by
      simp [A, sub_mulVec, smul_mulVec]
    have hedge (f) : A *ᵥ cls b (G.y f) = 0 := by
      rw [hA, hτ, sub_eq_zero]
      exact funext fun i => hG.apply_conj_flag (b i).2 he f
    rw [← sub_eq_zero, ← hA]
    ext i
    have hl := dotProduct_cls_mem b (A i)
    choose c hc using fun v => exists_dotProduct_cls (B v) (f := fun d : G.D v => A i ⬝ᵥ cls b d)
      ⟨hl.1.comp continuous_subtype_val, fun u w => hl.2.1 u w, fun j => congrFun (hedge _) i⟩
    refine (hrow (c := A i) (c' := ∑ v, c v ᵥ* q v) (fun v d => ?_) hz).trans ?_ <;>
      simp only [sum_dotProduct, ← dotProduct_mulVec]
    · rw [Fintype.sum_eq_single v fun w h => by rw [hne w v h.symm, dotProduct_zero], hsame, hc]
    · simp [hq]

theorem hasFiltration_of_smooth {α β : Fin g → π.ker} (hπ : IsClosedSurfaceGroupExtension₂ p π α β)
    (h : AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.IsQuotE p π.ker.subtype π (nl π.ker) g True) : HasFiltration IsCurveRep τ := by
  obtain ⟨hΓ, hc, hs, -⟩ := hπ
  have := compactSpace_ker hc
  obtain ⟨τ', hcurve, hτ'⟩ :=
    hC p Γ E _ _ π 0 g N _ b hΓ hc hs π.ker.subtype_injective π.ker.range_subtype h
  refine ⟨⊤, 1, fun _ => N, fun _ => τ', fun _ => 1, fun _ => hcurve, by simp,
    mem_of_superset (hΓ.mem_nhds Γ.one_mem) fun σ hσ => ⟨by simp, fun _ z _ => ?_, by simp⟩⟩
  obtain ⟨e, he⟩ := hs ⟨σ, hσ⟩
  obtain rfl : (π e).1 = σ := congrArg Subtype.val he
  rw [one_mulVec, one_mulVec]
  exact mem_of_cls_mem b (W := LinearMap.eqLocus (τ (π e).1).mulVecLin (τ' (π e).1).mulVecLin)
    (fun u => (hτ e u).trans (hτ' e u _ rfl)) z

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Graph
