import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CuspFormNondegeneracy.HeisenbergMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.EquivariantQuotient.MarkedSystems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.RankFormulas.SchreierFormula
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.OpenSubgroupRank

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.BetaCaseModular
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section gen
variable {X Y : Type} [Group X] [TopologicalSpace X] [Group Y] [TopologicalSpace Y]

theorem comp_mem_contHomZMod (f : X →* Y) (hf : Continuous f) (l : Y → ZMod p) (hl : l ∈ locallyConstantHomsZMod p Y) :
    (fun z => l (f z)) ∈ locallyConstantHomsZMod p X :=
  ⟨hl.1.comp_continuous hf, fun a b => by
    show l (f (a * b)) = l (f a) + l (f b)
    rw [map_mul, hl.2]⟩

theorem heisenberg_a_mem_contHomZMod (h : X →* grp_Heis p) (hlc : IsLocallyConstant h) :
    (fun z => (h z).a) ∈ locallyConstantHomsZMod p X :=
  ⟨hlc.comp grp_Heis.a, fun a b => by
    show (h (a * b)).a = (h a).a + (h b).a
    rw [map_mul]; rfl⟩

theorem heisenberg_b_mem_contHomZMod (h : X →* grp_Heis p) (hlc : IsLocallyConstant h) :
    (fun z => (h z).b) ∈ locallyConstantHomsZMod p X :=
  ⟨hlc.comp grp_Heis.b, fun a b => by
    show (h (a * b)).b = (h a).b + (h b).b
    rw [map_mul]; rfl⟩

theorem apply_one_of_mem_contHomZMod (l : X → ZMod p) (hl : l ∈ locallyConstantHomsZMod p X) : l 1 = 0 := by
  have e2 := hl.2 1 1
  rw [mul_one] at e2
  linear_combination -e2

theorem cuspForm_l_conj (l : X → ZMod p) (hl : l ∈ locallyConstantHomsZMod p X) (a b : X) : l (a * b * a⁻¹) = l b := by
  have e := hl.2 a a⁻¹
  rw [mul_inv_cancel, apply_one_of_mem_contHomZMod p l hl] at e
  rw [hl.2, hl.2]
  linear_combination -e

def heisenbergHomOfTriple (l l' T : X → ZMod p) (hl : l ∈ locallyConstantHomsZMod p X) (hl' : l' ∈ locallyConstantHomsZMod p X)
    (hT : ∀ a b, T (a * b) = T a + T b + l a * l' b) : X →* grp_Heis p where
  toFun z := ⟨l z, l' z, T z⟩
  map_one' := by
    have e := hT 1 1
    rw [mul_one, apply_one_of_mem_contHomZMod p l hl, zero_mul] at e
    have e3 : T 1 = 0 := by linear_combination -e
    rw [apply_one_of_mem_contHomZMod p l hl, apply_one_of_mem_contHomZMod p l' hl', e3]; rfl
  map_mul' a b := by rw [hl.2, hl'.2, hT]; rfl

theorem isLocallyConstant_heisenbergHomOfTriple (l l' T : X → ZMod p) (hl : l ∈ locallyConstantHomsZMod p X) (hl' : l' ∈ locallyConstantHomsZMod p X)
    (hT : ∀ a b, T (a * b) = T a + T b + l a * l' b) (hTl : IsLocallyConstant T) :
    IsLocallyConstant (heisenbergHomOfTriple p l l' T hl hl' hT) := by
  have h := ((hl.1.prodMk hl'.1).prodMk hTl).comp
    (fun q : (ZMod p × ZMod p) × ZMod p => (⟨q.1.1, q.1.2, q.2⟩ : grp_Heis p))
  exact h
end gen

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}
  {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
  [TotallyDisconnectedSpace D] {G : ℕ} {A B : Fin G → (⊤ : Subgroup D)} {i i' : F →* D} {r : D →* F}
  {t : Fin n → D} {c0 : Fin n}

theorem exists_double_retraction_kills_stableLetters (hP : ProP p F) (hD : Dbl p x A B i i' r t c0) :
    ∃ r' : D →* F, Dbl p x A B i i' r' t c0 ∧ ∀ c, r' (t c) = 1 := by
  obtain ⟨h1, h2, h3, h4, -, -, -, h8, h9, hU, hF⟩ := hD
  obtain ⟨r', ⟨hc, hi, hi', ht⟩, -⟩ := hU F hP (MonoidHom.id F) (MonoidHom.id F) (fun _ => 1)
    continuous_id continuous_id rfl (fun c => by simp)
  exact ⟨r', ⟨h1, h2, h3, h4, hc, hi, hi', h8, h9, hU, hF⟩, ht⟩

theorem exists_freeSys_and_surfSys_comap (hP : ProP p F) (hM : MarkSys p α β x) (hD : Dbl p x A B i i' r t c0)
    (V : Subgroup F) (hV : IsOpen (V : Set F)) :
    (∃ (R : ℕ) (aV : Fin R → V), FreeSys p V R aV) ∧
      ∃ (R' : ℕ) (aW bW : Fin R' → V.comap r), SurfSys p (V.comap r) R' aW bW := by
  constructor
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := hM.1; omega⟩
    obtain ⟨h, a, ha⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_free α β x hM
    obtain ⟨h', a', ha', -⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.RankFormulas.schreier_exists_freeSys_rank p hP a ha V hV
    exact ⟨h', a', ha'⟩
  · have hW : IsOpen ((V.comap r : Subgroup D) : Set D) := hV.preimage hD.2.2.2.2.1
    refine AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.IndexPInduction.openSubgroupIndexPInduction_holds (p := p) D hD.1 (fun W => ∃ (R' : ℕ) (aW bW : Fin R' → W),
      SurfSys p W R' aW bW) ⟨G, A, B, hD.2.1⟩ ?_ (V.comap r) hW
    rintro U U' - ⟨h, a1, b1, hS1⟩ hI
    have hh := hS1.1
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    obtain ⟨a2, b2, hS2⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.exists_surfSys_of_index_p p U U' k a1 b1 hI hS1
    exact ⟨_, a2, b2, hS2⟩

theorem cuspForm_core (hUPW : WreathExtensionOfMaps p) (hP : ProP p F) (hM : MarkSys p α β x)
    (hD : Dbl p x A B i i' r t c0) (hr : ∀ c, r (t c) = 1)
    (V : Subgroup F) (hV : IsOpen (V : Set F)) {m : ℕ} {cu : Fin (m + 1) → Fin n}
    {τ : Fin (m + 1) → F} {μ : Fin (m + 1) → ℕ} {y : Fin (m + 1) → V} (hC : CuspData x V cu τ μ y)
    (hinj : ∀ L ∈ locallyConstantHomsZMod p (V.comap r), (∀ (v : V) hv, L ⟨i v, hv⟩ = 0) →
      (∀ (v : V) hv, L ⟨i' v, hv⟩ = 0) →
      (∀ e hv, L ⟨i (τ e) * t (cu e) * (i' (τ e))⁻¹, hv⟩ = 0) → L = 0)
    {R R' : ℕ} (aV : Fin R → V) (aW bW : Fin R' → V.comap r) (hfV : FreeSys p V R aV)
    (hsW : SurfSys p (V.comap r) R' aW bW)
    (l : V → ZMod p) (hl : l ∈ locallyConstantHomsZMod p V) (hly : ∀ e, l (y e) = 0)
    (hH : ∀ l' ∈ locallyConstantHomsZMod p V, (∀ e, l' (y e) = 0) → HasHeisenbergMapKilling p y l l') : l = 0 := by
  have hic : Continuous i := hD.2.2.1
  have hic' : Continuous i' := hD.2.2.2.1
  have hrc : Continuous r := hD.2.2.2.2.1
  have hri : ∀ z, r (i z) = z := hD.2.2.2.2.2.1
  have hri' : ∀ z, r (i' z) = z := hD.2.2.2.2.2.2.1
  have ht0 : t c0 = 1 := hD.2.2.2.2.2.2.2.1
  have hix : ∀ c, i (x c) = t c * i' (x c) * (t c)⁻¹ := hD.2.2.2.2.2.2.2.2.1
  let rW : V.comap r →* V :=
    { toFun := fun w => ⟨r w, w.2⟩, map_one' := Subtype.ext (map_one r),
      map_mul' := fun a b => Subtype.ext (map_mul r (a : D) (b : D)) }
  have hrW : Continuous rW := Continuous.subtype_mk (hrc.comp continuous_subtype_val) _
  have hmi : ∀ v : V, i v ∈ V.comap r := fun v => by
    rw [Subgroup.mem_comap, hri]; exact v.2
  have hmi' : ∀ v : V, i' v ∈ V.comap r := fun v => by
    rw [Subgroup.mem_comap, hri']; exact v.2
  let iW : V →* V.comap r :=
    { toFun := fun v => ⟨i v, hmi v⟩, map_one' := Subtype.ext (map_one i),
      map_mul' := fun a b => Subtype.ext (map_mul i (a : F) (b : F)) }
  let iW' : V →* V.comap r :=
    { toFun := fun v => ⟨i' v, hmi' v⟩, map_one' := Subtype.ext (map_one i'),
      map_mul' := fun a b => Subtype.ext (map_mul i' (a : F) (b : F)) }
  have hiW : Continuous iW := Continuous.subtype_mk (hic.comp continuous_subtype_val) _
  have hiW' : Continuous iW' := Continuous.subtype_mk (hic'.comp continuous_subtype_val) _
  have hrs : ∀ e, r (i (τ e) * t (cu e) * (i' (τ e))⁻¹) = 1 := fun e => by
    rw [map_mul, map_mul, map_inv, hri, hri', hr, mul_one, mul_inv_cancel]
  have hms : ∀ e, i (τ e) * t (cu e) * (i' (τ e))⁻¹ ∈ V.comap r := fun e => by
    rw [Subgroup.mem_comap, hrs]; exact V.one_mem
  let s : Fin (m + 1) → V.comap r := fun e => ⟨_, hms e⟩
  have hrWi : ∀ v, rW (iW v) = v := fun v => Subtype.ext (hri v)
  have hrWi' : ∀ v, rW (iW' v) = v := fun v => Subtype.ext (hri' v)
  have hyp481 : ∀ e, rW (s e) = 1 := fun e => Subtype.ext (hrs e)
  have hconj : ∀ e, iW (y e) = s e * iW' (y e) * (s e)⁻¹ := fun e => by
    apply Subtype.ext
    show i (y e) = i (τ e) * t (cu e) * (i' (τ e))⁻¹ * i' (y e) * (i (τ e) * t (cu e) * (i' (τ e))⁻¹)⁻¹
    rw [(hC.1 e).1, map_mul, map_mul, map_pow, map_inv, hix, conj_pow, map_mul, map_mul, map_pow,
      map_inv]
    group
  have hLr : (fun w => l (rW w)) ∈ locallyConstantHomsZMod p (V.comap r) := comp_mem_contHomZMod p rW hrW l hl
  have hzero : (fun w => l (rW w)) = 0 := by
    refine eq_zero_of_forall_exists_heisenberg_map p (V.comap r) aW bW hsW _ hLr ?_
    intro L1 hL1
    have hl2 : (fun v => L1 (iW' v)) ∈ locallyConstantHomsZMod p V := comp_mem_contHomZMod p iW' hiW' L1 hL1
    have hl2r : (fun w => L1 (iW' (rW w))) ∈ locallyConstantHomsZMod p (V.comap r) :=
      comp_mem_contHomZMod p rW hrW _ hl2
    have hL' : (fun w => L1 w - L1 (iW' (rW w))) ∈ locallyConstantHomsZMod p (V.comap r) :=
      Submodule.sub_mem _ hL1 hl2r
    set L' : V.comap r → ZMod p := fun w => L1 w - L1 (iW' (rW w)) with hL'def
    have hL'i' : ∀ v, L' (iW' v) = 0 := fun v => by
      show L1 (iW' v) - L1 (iW' (rW (iW' v))) = 0
      rw [hrWi', sub_self]
    have hl' : (fun v => L' (iW v)) ∈ locallyConstantHomsZMod p V := comp_mem_contHomZMod p iW hiW L' hL'
    have hl'y : ∀ e, L' (iW (y e)) = 0 := fun e => by
      rw [hconj, cuspForm_l_conj p L' hL', hL'i']
    obtain ⟨T, hTl, hT, hTy⟩ := hH _ hl' hl'y
    have h0 : (0 : V → ZMod p) ∈ locallyConstantHomsZMod p V := Submodule.zero_mem _
    have hT0 : ∀ a b : V, (0 : V → ZMod p) (a * b) =
        (0 : V → ZMod p) a + (0 : V → ZMod p) b + l a * (0 : V → ZMod p) b := fun a b => by simp
    let θ : V →* grp_Heis p := heisenbergHomOfTriple p l (fun v => L' (iW v)) T hl hl' hT
    let θ' : V →* grp_Heis p := heisenbergHomOfTriple p l 0 0 hl h0 hT0
    let κ : Fin (m + 1) → grp_Heis p := fun e => ⟨0, L' (s e), 0⟩
    have hθy : ∀ e, θ (y e) = 1 := fun e => by
      show (⟨l (y e), L' (iW (y e)), T (y e)⟩ : grp_Heis p) = ⟨0, 0, 0⟩
      rw [hly, hl'y e, hTy]
    have hθy' : ∀ e, θ' (y e) = 1 := fun e => by
      show (⟨l (y e), 0, 0⟩ : grp_Heis p) = ⟨0, 0, 0⟩
      rw [hly]
    have := grp_heis_finite p
    obtain ⟨h, κ0, hlc, ⟨e0, v0, hκ0, hcu, a0, ha0⟩, hi, hi', hs⟩ :=
      hUPW F g n α β x hP hM D G A B i i' r t c0 hD hr V hV m cu τ μ y hC (grp_Heis p)
        (grp_heis_pgroup p) θ θ' κ (isLocallyConstant_heisenbergHomOfTriple p _ _ _ hl hl' hT hTl)
        (isLocallyConstant_heisenbergHomOfTriple p _ _ _ hl h0 hT0 (IsLocallyConstant.const 0))
        (fun e => by rw [hθy, hθy', mul_one, mul_inv_cancel])
    have hκa : κ0.a = 0 := by
      rw [hκ0]
      show l v0 + 0 + -(l v0) = 0
      ring
    have hse0 : iW v0 * s e0 = iW' v0 := by
      apply Subtype.ext
      show i v0 * (i (τ e0) * t (cu e0) * (i' (τ e0))⁻¹) = i' v0
      have e1 : (v0 : F) * τ e0 = (x c0 ^ a0)⁻¹ := eq_inv_of_mul_eq_one_left ha0
      have hx : i (x c0) = i' (x c0) := by
        have := hix c0
        rw [ht0] at this
        simpa using this
      have e2 : i ((v0 : F) * τ e0) = i' ((v0 : F) * τ e0) := by
        rw [e1, map_inv, map_inv, map_pow, map_pow, hx]
      rw [hcu, ht0, mul_one, ← mul_assoc, ← map_mul, e2, map_mul, mul_inv_cancel_right]
    have hκb : κ0.b = 0 := by
      rw [hκ0]
      show L' (iW v0) + L' (s e0) + -0 = 0
      rw [neg_zero, add_zero, ← hL'.2, hse0, hL'i']
    have hA : (fun w => (h w).a - l (rW w)) = 0 := by
      refine hinj _ (Submodule.sub_mem _ (heisenberg_a_mem_contHomZMod p h hlc) hLr) ?_ ?_ ?_
      · intro v hv
        show (h ⟨i v, hv⟩).a - l (rW (iW v)) = 0
        rw [hi, hrWi]
        exact sub_self _
      · intro v hv
        show (h ⟨i' v, hv⟩).a - l (rW (iW' v)) = 0
        rw [hi', hrWi']
        show κ0.a + l v + -κ0.a - l v = 0
        ring
      · intro e hv
        show (h ⟨_, hv⟩).a - l (rW (s e)) = 0
        rw [hs, hyp481, apply_one_of_mem_contHomZMod p l hl]
        show 0 + -κ0.a - 0 = 0
        rw [hκa]; ring
    have hB : (fun w => (h w).b - L' w) = 0 := by
      refine hinj _ (Submodule.sub_mem _ (heisenberg_b_mem_contHomZMod p h hlc) hL') ?_ ?_ ?_
      · intro v hv
        show (h ⟨i v, hv⟩).b - L' (iW v) = 0
        rw [hi]
        exact sub_self _
      · intro v hv
        show (h ⟨i' v, hv⟩).b - L' (iW' v) = 0
        rw [hi', hL'i']
        show κ0.b + 0 + -κ0.b - 0 = 0
        ring
      · intro e hv
        show (h ⟨_, hv⟩).b - L' (s e) = 0
        rw [hs]
        show L' (s e) + -κ0.b - L' (s e) = 0
        rw [hκb]; ring
    have hA' : ∀ w, (h w).a = l (rW w) := fun w => sub_eq_zero.1 (congrFun hA w)
    have hB' : ∀ w, (h w).b = L' w := fun w => sub_eq_zero.1 (congrFun hB w)
    obtain ⟨T2, -, hT2⟩ := free_heis p V aV hfV l _ hl hl2
    refine ⟨fun w => (h w).c + T2 (rW w), fun a b => ?_⟩
    show (h (a * b)).c + T2 (rW (a * b)) = (h a).c + T2 (rW a) + ((h b).c + T2 (rW b)) + l (rW a) * L1 b
    rw [map_mul, map_mul, hT2, grp_heis_mul]
    show (h a).c + (h b).c + (h a).a * (h b).b + _ = _
    rw [hA', hB']
    show _ + _ + l (rW a) * (L1 b - L1 (iW' (rW b))) + _ = _
    ring
  funext v
  have e := congrFun hzero (iW v)
  rw [← hrWi v]
  exact e
end

def comapHomsGivenByValues : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), ProP p F → MarkSys p α β x →
    ∀ (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    [TotallyDisconnectedSpace D] (G : ℕ) (A B : Fin G → (⊤ : Subgroup D)) (i i' : F →* D) (r : D →* F)
    (t : Fin n → D) (c0 : Fin n), Dbl p x A B i i' r t c0 → G + 1 = 2 * g + n → (∀ c, r (t c) = 1) →
    ∀ V : Subgroup F, IsOpen (V : Set F) → ∀ m cu τ μ (y : Fin (m + 1) → V), CuspData x V cu τ μ y →
    ∀ L ∈ locallyConstantHomsZMod p (V.comap r), (∀ (v : V) hv, L ⟨i v, hv⟩ = 0) →
      (∀ (v : V) hv, L ⟨i' v, hv⟩ = 0) →
      (∀ e hv, L ⟨i (τ e) * t (cu e) * (i' (τ e))⁻¹, hv⟩ = 0) → L = 0

theorem cuspidalFormNondegenerate_of_comapHoms (hc : WreathExtensionOfMaps p → comapHomsGivenByValues p) : CuspidalFormNondegenerate p := by
  intro hDBL hUPW _ _ F _ _ _ _ _ _ g n α β x hP hM V hV m cu τ μ y hC l hl hly hH
  obtain ⟨D, _, _, _, _, _, _, A, B, i, i', r, t, c0, hD, -⟩ := hDBL F g n α β x hP hM
  obtain ⟨r', hD', hr'⟩ := exists_double_retraction_kills_stableLetters p hP hD
  have hn := hM.1
  have hinj := hc hUPW F g n α β x hP hM D _ A B i i' r' t c0 hD' (by omega) hr' V hV m cu τ μ y hC
  obtain ⟨⟨R, aV, hfV⟩, R', aW, bW, hsW⟩ := exists_freeSys_and_surfSys_comap p hP hM hD' V hV
  exact cuspForm_core p hUPW hP hM hD' hr' V hV hC hinj aV aW bW hfV hsW l hl hly hH
end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.BetaCaseModular
