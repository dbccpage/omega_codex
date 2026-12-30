import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.DivisionStatements

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups

namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem gmap_cls_eq_cls_map₂ {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B))
    {a b : A} (p : Path a b) : profinitePathMap f (cls p) = cls (p.map f.continuous) := by
  unfold profinitePathMap cls
  rw [Hat.lift_of]
  simp [umap, PathGroupoidUniversalGroup.lift_apply_ucls]

theorem l3_cls_eq {A : Type} [TopologicalSpace A] {a b a' b' : A} (p : Path a b)
    (p' : Path a' b') (h : ∀ s, p s = p' s) : cls p = cls p' := by
  have ha : a = a' := by rw [← p.source, ← p'.source]; exact h 0
  have hb : b = b' := by rw [← p.target, ← p'.target]; exact h 1
  subst ha hb
  have : p = p' := Path.ext (funext h)
  rw [this]

theorem l3_aff (c : ProfiniteIntegerRing₂) (A : M2) (u : Fin 2 → ProfiniteIntegerRing₂) :
    aff (c • 1) 0 * aff A (c • u) = aff A u * aff (c • 1) 0 := by
  unfold aff
  rw [fromBlocks_multiply, fromBlocks_multiply]
  congr 1
  · simp
  · simp
  · ext i j; simp [Matrix.mul_apply, mul_comm]
  · simp

theorem l3_fg (e : El) (K : Type) [Finite K] (z z' : X K) (h : z.1.1 = z'.1.1) :
    fg .inl (e.Wm K z) = fg .inl (e.Wm K z') := by
  obtain ⟨a, ha, ha'⟩ := e.cov.rep K z
  obtain ⟨b, hb, hb'⟩ := e.cov.rep K z'
  rw [ha', hb']
  show Quotient.mk _ (forgetConfiguration _ a) = Quotient.mk _ (forgetConfiguration _ b)
  congr 1
  apply Subtype.ext
  funext k
  simp only [forgetConfiguration, ContinuousMap.coe_mk]
  rw [ha, hb]
  simp [h]

theorem rowMul_smul (c : ℝ) (v : V) (g : SL(2, ℤ)) : rm (c • v) g = c • rm v g := by
  simp [rm, Matrix.smul_vecMul]

theorem isDeckRelated_scaled {K : Type} (L : ℕ) {x x' y y' : X K} (hx1 : x.1.1 = x'.1.1)
    (hx2 : x.1.2 = (L : ℝ) • x'.1.2) (hy1 : y.1.1 = y'.1.1) (hy2 : y.1.2 = (L : ℝ) • y'.1.2)
    {g : SL(2, ℤ)} {s : K → ℤˣ} {t : K → Fin 2 → ℤ} (h : IsDeckRelated x' y' g s t) :
    IsDeckRelated x y g s (fun i k => (L : ℤ) * t i k) := by
  obtain ⟨hg, h1, h2⟩ := h
  refine ⟨hg, by rw [hx1, hy1]; exact h1, fun i => ?_⟩
  rw [hy2, hx2, Pi.smul_apply, Pi.smul_apply, h2 i, rowMul_smul]
  funext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring


theorem l3_disc (e : El) (K : Type) [Finite K] (L : ℕ) (x x' : X K) (hx1 : x.1.1 = x'.1.1)
    (hx2 : x.1.2 = (L : ℝ) • x'.1.2) (y y' : X K) (p : Path x y) (p' : Path x' y')
    (hp : ∀ s, (p s).1.1 = (p' s).1.1 ∧ (p s).1.2 = (L : ℝ) • (p' s).1.2)
    (hw : e.Wm K y' = e.Wm K x') :
    e.w (cls p) ∈ ProfiniteFundamentalGroup (e.Wm K x) ∧ e.w (cls p') ∈ ProfiniteFundamentalGroup (e.Wm K x') ∧
      profinitePathMap (fg .inl) (e.w (cls p)) = profinitePathMap (fg .inl) (e.w (cls p')) ∧
      ∀ i, aff ((L : ProfiniteIntegerRing₂) • 1) 0 * e.om x i (e.w (cls p)) =
        e.om x' i (e.w (cls p')) * aff ((L : ProfiniteIntegerRing₂) • 1) 0 := by
  have hy := hp 1
  rw [p.target, p'.target] at hy
  obtain ⟨g, s, t, hd'⟩ := (e.cov.fib K x' y').1 hw.symm
  have hd := isDeckRelated_scaled L hx1 hx2 hy.1 hy.2 hd'
  have hwy : e.Wm K x = e.Wm K y := (e.cov.fib K x y).2 ⟨_, _, _, hd⟩
  have mem : ∀ (z z' : X K) (r : Path z z'), e.Wm K z = e.Wm K z' → e.w (cls r) ∈ ProfiniteFundamentalGroup (e.Wm K z) := by
    intro z z' r hz
    have h1 : e.w (cls r) = cls ((r.map (e.Wm K).continuous).cast rfl hz) := by
      unfold El.w
      rw [gmap_cls_eq_cls_map₂]
      exact l3_cls_eq _ _ fun _ => rfl
    rw [h1]
    exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨_, rfl⟩)
  refine ⟨mem x y p hwy, mem x' y' p' hw.symm, ?_, fun i => ?_⟩
  · unfold El.w
    rw [gmap_cls_eq_cls_map₂, gmap_cls_eq_cls_map₂, gmap_cls_eq_cls_map₂, gmap_cls_eq_cls_map₂]
    exact l3_cls_eq _ _ fun s => l3_fg e K _ _ (hp s).1
  · have h1 := e.auxiliaryActionDatum K x y p g s (fun i k => (L : ℤ) * t i k) i hd
    have h2 := e.auxiliaryActionDatum K x' y' p' g s t i hd'
    unfold El.w
    rw [h1, h2]
    convert l3_aff (L : ProfiniteIntegerRing₂) (((s i : ℤ) • g.1.map Int.cast)) (fun k => ((2 * t i k : ℤ) : ProfiniteIntegerRing₂)) using 3
    funext k
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    ring

theorem l3_all (e : El) (K : Type) [Finite K] (L : ℕ) (x x' : X K) (hx1 : x.1.1 = x'.1.1)
    (hx2 : x.1.2 = (L : ℝ) • x'.1.2) : ∀ q ∈ e.DivisionRelation L x x',
    q.1 ∈ ProfiniteFundamentalGroup (e.Wm K x) ∧ q.2 ∈ ProfiniteFundamentalGroup (e.Wm K x') ∧ profinitePathMap (fg .inl) q.1 = profinitePathMap (fg .inl) q.2 ∧
      ∀ i, aff ((L : ProfiniteIntegerRing₂) • 1) 0 * e.om x i q.1 = e.om x' i q.2 * aff ((L : ProfiniteIntegerRing₂) • 1) 0 := by
  set S : Set (G (MM K) × G (MM K)) := {q | ∃ (y y' : X K) (p : Path x y) (p' : Path x' y'),
    (∀ s, (p s).1.1 = (p' s).1.1 ∧ (p s).1.2 = (L : ℝ) • (p' s).1.2) ∧ e.Wm K y' = e.Wm K x' ∧
      q = (e.w (cls p), e.w (cls p'))} with hSdef
  have hDV : e.DivisionRelation L x x' = closure S := rfl
  have hS : ∀ q ∈ S, q.1 ∈ ProfiniteFundamentalGroup (e.Wm K x) ∧ q.2 ∈ ProfiniteFundamentalGroup (e.Wm K x') ∧
      profinitePathMap (fg .inl) q.1 = profinitePathMap (fg .inl) q.2 ∧
      ∀ i, aff ((L : ProfiniteIntegerRing₂) • 1) 0 * e.om x i q.1 = e.om x' i q.2 * aff ((L : ProfiniteIntegerRing₂) • 1) 0 := by
    rintro _ ⟨y, y', p, p', hp, hw, rfl⟩
    exact l3_disc e K L x x' hx1 hx2 y y' p p' hp hw
  set T : Set (G (MM K) × G (MM K)) := (ProfiniteFundamentalGroup (e.Wm K x) : Set _) ×ˢ (ProfiniteFundamentalGroup (e.Wm K x') : Set _)
  have hT : IsClosed T :=
    (Subgroup.isClosed_topologicalClosure _).prod (Subgroup.isClosed_topologicalClosure _)
  have hST : closure S ⊆ T := closure_minimal (fun q hq => ⟨(hS q hq).1, (hS q hq).2.1⟩) hT
  have hF : closure S ⊆ {q | profinitePathMap (fg .inl) q.1 = profinitePathMap (fg .inl) q.2} :=
    closure_minimal (fun q hq => (hS q hq).2.2.1)
      (isClosed_eq ((map_continuous _).comp continuous_fst) ((map_continuous _).comp continuous_snd))
  rw [hDV]
  intro q hq
  refine ⟨(hST hq).1, (hST hq).2, hF hq, fun i => ?_⟩
  have hf : ContinuousOn (fun q : G (MM K) × G (MM K) => aff ((L : ProfiniteIntegerRing₂) • 1) 0 * e.om x i q.1) T :=
    continuousOn_const.mul ((e.omega_compatibility K x i).1.comp continuous_fst.continuousOn fun q hq => hq.1)
  have hg : ContinuousOn (fun q : G (MM K) × G (MM K) => e.om x' i q.2 * aff ((L : ProfiniteIntegerRing₂) • 1) 0) T :=
    ((e.omega_compatibility K x' i).1.comp continuous_snd.continuousOn fun q hq => hq.2).mul continuousOn_const
  have hE : Set.EqOn (fun q : G (MM K) × G (MM K) => aff ((L : ProfiniteIntegerRing₂) • 1) 0 * e.om x i q.1)
      (fun q => e.om x' i q.2 * aff ((L : ProfiniteIntegerRing₂) • 1) 0) S := fun q hq => (hS q hq).2.2.2 i
  exact hE.of_subset_closure (hf.mono hST) (hg.mono hST) subset_closure subset_rfl hq

theorem divisionPairsMatrixRelation_of (hy : Hy) : DivisionPairsMatrixRelation := by
  intro e K _ L x x' _ hx1 hx2 q hq
  have h := l3_all e K L x x' hx1 hx2 q hq
  exact ⟨h.2.2.1, h.2.2.2⟩

end PadicSections.GrothendieckTeichmullerTheory.R
