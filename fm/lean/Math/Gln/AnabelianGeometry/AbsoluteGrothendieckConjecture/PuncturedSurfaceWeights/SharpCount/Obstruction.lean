import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.SharpCount.SurfaceGroupHomomorphisms

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem homP_conj {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (S C : Subgroup G) (x : G) (hx : ∀ y ∈ C, x⁻¹ * y * x ∈ S) (h : G → ZMod p)
    (hh : isLocallyConstantHomZMod p S h) : isLocallyConstantHomZMod p C (fun y => h (x⁻¹ * y * x)) := by
  refine ⟨?_, fun y hy z hz => ?_⟩
  · have hc : Continuous (fun y : C => (⟨x⁻¹ * (y : G) * x, hx y y.2⟩ : S)) :=
      ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
    exact hh.1.comp_continuous hc
  · show h (x⁻¹ * (y * z) * x) = h (x⁻¹ * y * x) + h (x⁻¹ * z * x)
    rw [← hh.2 _ (hx y hy) _ (hx z hz)]
    congr 1
    group

theorem homP_sub {G : Type} [Group G] [TopologicalSpace G] (C : Subgroup G) (h h' : G → ZMod p)
    (hh : isLocallyConstantHomZMod p C h) (hh' : isLocallyConstantHomZMod p C h') : isLocallyConstantHomZMod p C (fun y => h y - h' y) :=
  ⟨hh.1.sub hh'.1, fun x hx y hy => by
    show h (x * y) - h' (x * y) = (h x - h' x) + (h y - h' y)
    rw [hh.2 x hx y hy, hh'.2 x hx y hy]; ring⟩

theorem cupExtension_conj_eq_of_fst_eq_one {F : Type} [Group F] [TopologicalSpace F] (L L' : locallyConstantHomsZMod p F)
    (x z : cupExtension p L L') (hz : cupExtensionFst L L' z = 1) : x⁻¹ * z * x = z := by
  rw [cupExtension_ext_iff]
  refine ⟨by simp [hz], ?_⟩
  simp only [cupExtensionSnd_mul, cupExtensionSnd_inv, cupExtensionFst_mul, cupExtensionFst_inv, hz, mul_one, contHomZMod_map_one, contHomZMod_map_inv]
  ring

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F] {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)}

theorem exists_cup_coboundary_on_proper_closed_subgroup (hP : ProP p F) (hS : SurfSys p ⊤ g a b) (l l' : F → ZMod p)
    (hl : l ∈ locallyConstantHomsZMod p F) (hl' : l' ∈ locallyConstantHomsZMod p F) (h1 : intersectionFormModP p a b l l' = 1)
    (G : Subgroup F) (hG : IsClosed (G : Set F)) {y : F} (hy : y ∉ G) :
    ∃ f : F → ZMod p, IsLocallyConstant f ∧
      ∀ x ∈ G, ∀ z, f (x * z) = f x + f z + l x * l' z := by
  obtain ⟨m, hm, hne, hmG⟩ := frattini_exists_hom_zmod_vanishing_on_closed_proper p hP G hG hy
  obtain ⟨m', hm', h2⟩ := exists_dual_intersectionFormModP_eq_one p hS m hm hne
  obtain ⟨f, hf, hfm⟩ := exists_coboundary_of_intersectionFormModP_eq p hS l l' m m' hl hl' hm hm' (h1.trans h2.symm)
  exact ⟨f, hf, fun x hx z => by rw [hfm, hmG x hx, zero_mul, sub_zero]⟩

variable {k : ℕ} (c : Fin k → F)
  {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V] [MulAction F V] [ContinuousSMul F V]
  (o t : procyclicCosetSpace c → V)

theorem smul_edge_endpoint_eq_of_mem_cyc (hT : isProfiniteTreeModP p c V o t) (i : Fin k) (s : Bool) (y : F) (hy : y ∈ Cyc (c i)) :
    y • baseEdgeEndpoint c o t (i, s) = baseEdgeEndpoint c o t (i, s) := by
  obtain ⟨-, -, heo, het, -, -, -⟩ := hT
  have hc : y • baseEdge c i = baseEdge c i := smul_baseEdge_of_mem_cyc c i y hy
  cases s
  · show y • o (baseEdge c i) = o (baseEdge c i)
    rw [← heo, hc]
  · show y • t (baseEdge c i) = t (baseEdge c i)
    rw [← het, hc]

theorem central_extension_obstruction_false (hE : vertexPreimageHomsExtend p) (hSp : centralRetractionKillsForm p) (hP : ProP p F) (hS : SurfSys p ⊤ g a b)
    (hT : isProfiniteTreeModP p c V o t) (hnf : ∀ v : V, ∃ z : F, z • v ≠ v) (Ω : Type) (r : Ω → V)
    (hcover : ∀ w, ∃ ω, ∃ x : F, x • r ω = w) (hdist : ∀ ω ω' (x : F), x • r ω = r ω' → ω = ω')
    (ω0 : Ω) (ωs : Fin k × Bool → Ω) (xs : Fin k × Bool → F)
    (hxs : ∀ s, xs s • r (ωs s) = baseEdgeEndpoint c o t s)
    (hall : ∀ β : Fin k → ZMod p, ∃ h : Ω → F → ZMod p,
      (∀ ω, isLocallyConstantHomZMod p (MulAction.stabilizer F (r ω)) (h ω)) ∧
      ∀ i, h (ωs (i, true)) ((xs (i, true))⁻¹ * c i * xs (i, true)) -
        h (ωs (i, false)) ((xs (i, false))⁻¹ * c i * xs (i, false)) = β i) : False := by
  obtain ⟨l, hl, l', hl', h1⟩ := exists_pair_intersectionFormModP_eq_one p hS
  let L : locallyConstantHomsZMod p F := ⟨l, hl⟩
  let L' : locallyConstantHomsZMod p F := ⟨l', hl'⟩
  have hf : ∀ ω, ∃ f : F → ZMod p, IsLocallyConstant f ∧
      ∀ x ∈ MulAction.stabilizer F (r ω), ∀ z, f (x * z) = f x + f z + l x * l' z := by
    intro ω
    obtain ⟨y, hy⟩ := hnf (r ω)
    have hcl : IsClosed (MulAction.stabilizer F (r ω) : Set F) := by
      have : (MulAction.stabilizer F (r ω) : Set F) = {z : F | z • r ω = r ω} := by
        ext z; simp [MulAction.mem_stabilizer_iff]
      rw [this]
      exact isClosed_eq (continuous_id.smul continuous_const) continuous_const
    exact exists_cup_coboundary_on_proper_closed_subgroup p hP hS l l' hl hl' h1 _ hcl (y := y) hy
  choose f hflc hf using hf
  have hf1 : ∀ ω, f ω 1 = 0 := by
    intro ω
    have e := hf ω 1 (one_mem _) 1
    have e1 : l 1 = 0 := contHomZMod_map_one p L
    rw [mul_one, e1, zero_mul] at e
    linear_combination -e
  let s : Ω → cupExtension p L L' → ZMod p := fun ω e => cupExtensionSnd L L' e - f ω (cupExtensionFst L L' e)
  let xt : Fin k × Bool → cupExtension p L L' := fun q => cupExtensionMk L L' (xs q) 0
  let ct : Fin k → cupExtension p L L' := fun i => cupExtensionMk L L' (c i) 0
  obtain ⟨h, hh, hβ⟩ := hall (fun i => -(s (ωs (i, true)) ((xt (i, true))⁻¹ * ct i * xt (i, true)) -
    s (ωs (i, false)) ((xt (i, false))⁻¹ * ct i * xt (i, false))))
  let H : Ω → cupExtension p L L' → ZMod p := fun ω e => s ω e + h ω (cupExtensionFst L L' e)
  have hH : ∀ ω, isLocallyConstantHomZMod p ((MulAction.stabilizer F (r ω)).comap (cupExtensionProj L L')) (H ω) := by
    intro ω
    refine ⟨?_, fun x hx y hy => ?_⟩
    · have c1 : IsLocallyConstant (cupExtensionSnd L L') :=
        (IsLocallyConstant.iff_continuous _).2 (continuous_cupExtensionSnd L L')
      have c2 : IsLocallyConstant (fun e => f ω (cupExtensionFst L L' e)) :=
        (hflc ω).comp_continuous (continuous_cupExtensionFst L L')
      have c3 : Continuous (fun e : (MulAction.stabilizer F (r ω)).comap (cupExtensionProj L L') =>
          (⟨cupExtensionFst L L' e, e.2⟩ : MulAction.stabilizer F (r ω))) :=
        ((continuous_cupExtensionFst L L').comp continuous_subtype_val).subtype_mk _
      exact ((c1.sub c2).comp_continuous continuous_subtype_val).add ((hh ω).1.comp_continuous c3)
    · have hx' : cupExtensionFst L L' x ∈ MulAction.stabilizer F (r ω) := hx
      have hy' : cupExtensionFst L L' y ∈ MulAction.stabilizer F (r ω) := hy
      simp only [H, s, cupExtensionSnd_mul, cupExtensionFst_mul]
      rw [hf ω _ hx', (hh ω).2 _ hx' _ hy']
      show _ + _ + l _ * l' _ - _ + _ = _
      ring
  have descentField1 : ∀ ω (z : cupExtension p L L'), cupExtensionFst L L' z = 1 → H ω z = cupExtensionSnd L L' z := by
    intro ω z hz
    simp only [H, s, hz, hf1, homP_map_one p (hh ω)]
    ring
  have hmem : ∀ i (q : Bool) ω (x : cupExtension p L L'), cupExtensionProj L L' x • r ω = baseEdgeEndpoint c o t (i, q) →
      ∀ y ∈ (Cyc (c i)).comap (cupExtensionProj L L'),
        x⁻¹ * y * x ∈ (MulAction.stabilizer F (r ω)).comap (cupExtensionProj L L') := by
    intro i q ω x hx y hy
    rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, map_mul, map_mul, map_inv, mul_smul,
      mul_smul, hx, smul_edge_endpoint_eq_of_mem_cyc p c o t hT i q _ hy, ← hx, inv_smul_smul]
  have hct : ∀ i, ct i ∈ (Cyc (c i)).comap (cupExtensionProj L L') := fun i =>
    Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
  have hval : ∀ i (q : Bool) ω (x : cupExtension p L L'), cupExtensionProj L L' x • r ω = baseEdgeEndpoint c o t (i, q) →
      H ω (x⁻¹ * ct i * x) = H (ωs (i, q)) ((xt (i, q))⁻¹ * ct i * xt (i, q)) := by
    intro i q ω x hx
    have hω : ω = ωs (i, q) := hdist ω _ ((xs (i, q))⁻¹ * cupExtensionProj L L' x) (by
      rw [mul_smul, hx, ← hxs, inv_smul_smul])
    subst hω
    refine hom_conj_eq_of_mem_coset p _ _ (hH _).2 x _ _ ?_ (hmem i q _ x hx _ (hct i))
    rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, map_mul, map_inv, mul_smul]
    have : cupExtensionProj L L' (xt (i, q)) • r (ωs (i, q)) = baseEdgeEndpoint c o t (i, q) := hxs (i, q)
    rw [this, ← hx, inv_smul_smul]
  obtain ⟨χ, -, hadd, hres⟩ := hE F (cupExtension p L L') (cupExtensionProj L L') (continuous_cupExtensionProj L L') (cupExtensionProj_surjective L L')
    k c V o t hT Ω r hcover hdist H hH (by
      intro i ω ω' x x' hx hx' y hy
      have hD := homP_sub p _ _ _ (homP_conj p _ _ x (hmem i true ω x hx) _ (hH ω))
        (homP_conj p _ _ x' (hmem i false ω' x' hx') _ (hH ω'))
      have h0 := hom_eq_zero_on_comap_cyc p (cupExtensionProj L L') (continuous_cupExtensionProj L L') (ct i) _ hD (fun z hz => by
        show H ω (x⁻¹ * z * x) - H ω' (x'⁻¹ * z * x') = 0
        rw [cupExtension_conj_eq_of_fst_eq_one p L L' x z hz, cupExtension_conj_eq_of_fst_eq_one p L L' x' z hz, descentField1 ω z hz, descentField1 ω' z hz,
          sub_self]) (by
        show H ω (x⁻¹ * ct i * x) - H ω' (x'⁻¹ * ct i * x') = 0
        rw [hval i true ω x hx, hval i false ω' x' hx']
        have e := hβ i
        show (s _ _ + h _ ((xs (i, true))⁻¹ * c i * xs (i, true))) -
          (s _ _ + h _ ((xs (i, false))⁻¹ * c i * xs (i, false))) = 0
        linear_combination e) y hy
      exact sub_eq_zero.1 h0)
  have h0 := hSp F g a b hS L L' χ hadd (fun u => by
    rw [hres ω0 _ (show cupExtensionProj L L' (cupExtensionMk L L' 1 u) ∈ MulAction.stabilizer F (r ω0) from one_mem _),
      descentField1 ω0 _ rfl]
    rfl)
  have h2 : intersectionFormModP p a b l l' = 0 := h0
  rw [h1] at h2
  exact one_ne_zero h2
end
end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount
