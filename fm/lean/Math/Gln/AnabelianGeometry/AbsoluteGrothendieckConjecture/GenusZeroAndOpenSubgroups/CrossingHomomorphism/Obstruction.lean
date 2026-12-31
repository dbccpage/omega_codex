import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CrossingHomomorphism.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.SharpCount.Main

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CrossingHomomorphism
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} {k : ℕ} {c : Fin k → F}
  {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V] [MulAction F V] [ContinuousSMul F V]
  {o t : procyclicCosetSpace c → V}

theorem edgeOrbitIndicator_smul (s : Fin k) (z : F) (e : procyclicCosetSpace c) : edgeOrbitIndicator p c s (z • e) = edgeOrbitIndicator p c s e := rfl

theorem smul_sub_eq_smul_sub_of_invariant_coboundary (hT : isProfiniteTreeModP p c V o t) (f : locallyConstantModP p V)
    (hinv : ∀ (z : F) e, f (t (z • e)) - f (o (z • e)) = f (t e) - f (o e)) (z : F) (v v' : V) :
    f (z • v) - f v = f (z • v') - f v' := by
  obtain ⟨-, -, heo, het, -, hconst, -⟩ := hT
  let fz : locallyConstantModP p V := ⟨fun w => f (z • w) - f w,
    (f.isLocallyConstant.comp_continuous (continuous_const_smul z)).sub f.isLocallyConstant⟩
  obtain ⟨C, hC⟩ := hconst fz (fun e => by
    show f (z • t e) - f (t e) = f (z • o e) - f (o e)
    rw [← heo, ← het]
    linear_combination hinv z e)
  exact (hC v).trans (hC v').symm

theorem crossingHom_indep_vertex (hT : isProfiniteTreeModP p c V o t) (s : Fin k) (f : locallyConstantModP p V)
    (hf : ∀ e, f (t e) - f (o e) = edgeOrbitIndicator p c s e) (z : F) (v v' : V) :
    f (z • v) - f v = f (z • v') - f v' :=
  smul_sub_eq_smul_sub_of_invariant_coboundary p hT f (fun z e => by rw [hf, hf, edgeOrbitIndicator_smul]) z v v'

theorem crossingHom_mem_H0 (hT : isProfiniteTreeModP p c V o t) (s : Fin k) (f : locallyConstantModP p V)
    (hf : ∀ e, f (t e) - f (o e) = edgeOrbitIndicator p c s e) (v : V) :
    (fun z => f (z • v) - f v) ∈ homsVanishingOnStabilizers p F V := by
  have hind := crossingHom_indep_vertex p hT s f hf
  refine ⟨⟨?_, fun x y => ?_⟩, fun w y hy => ?_⟩
  · have hc : Continuous (fun z : F => f (z • v) - f v) :=
      (f.continuous.comp (continuous_id.smul continuous_const)).sub continuous_const
    exact (IsLocallyConstant.iff_continuous _).2 hc
  · show f ((x * y) • v) - f v = (f (x • v) - f v) + (f (y • v) - f v)
    have e1 := hind x (y • v) v
    rw [mul_smul]
    linear_combination e1
  · show f (y • v) - f v = 0
    rw [hind y v w, hy, sub_self]

theorem intersectionFormModP_antisymm (l m : F → ZMod p) : intersectionFormModP p a b l m = - intersectionFormModP p a b m l := by
  unfold intersectionFormModP
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem intersectionFormModP_sub_mul_left (l l0 m : F → ZMod p) (μ : ZMod p) :
    intersectionFormModP p a b (fun z => l z - μ * l0 z) m = intersectionFormModP p a b l m - μ * intersectionFormModP p a b l0 m := by
  unfold intersectionFormModP
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem intersectionFormModP_sum_right {ι : Type} (S : Finset ι) (l : F → ZMod p) (m : ι → F → ZMod p) (w : ι → ZMod p) :
    intersectionFormModP p a b l (fun z => ∑ q ∈ S, w q * m q z) = ∑ q ∈ S, w q * intersectionFormModP p a b l (m q) := by
  unfold intersectionFormModP
  simp only [Finset.mul_sum, mul_sub]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun q _ => by ring

theorem eq_zero_of_forall_intersectionFormModP_eq_zero (H : orthogonalProcyclicHypotheses p g a b c) (m : F → ZMod p) (hm : m ∈ locallyConstantHomsZMod p F)
    (h0 : ∀ l ∈ locallyConstantHomsZMod p F, intersectionFormModP p a b l m = 0) (z : F) : m z = 0 := by
  by_contra hz
  obtain ⟨m', hm', h1⟩ := exists_dual_intersectionFormModP_eq_one p H.2.1 m hm ⟨z, hz⟩
  have := h0 m' hm'
  rw [intersectionFormModP_antisymm, h1] at this
  exact one_ne_zero (neg_eq_zero.1 this)

theorem intersectionFormModP_crossing_eq_zero_of_gluing (H : orthogonalProcyclicHypotheses p g a b c) (hT : isProfiniteTreeModP p c V o t) (Ω : Type) (r : Ω → V)
    (hcover : ∀ w, ∃ ω, ∃ x : F, x • r ω = w) (hdist : ∀ ω ω' (x : F), x • r ω = r ω' → ω = ω')
    (s : Fin k) (f : locallyConstantModP p V) (hf : ∀ e, f (t e) - f (o e) = edgeOrbitIndicator p c s e)
    (l : F → ZMod p) (hl : l ∈ locallyConstantHomsZMod p F)
    (h0 : Ω → F → ZMod p) (hh0 : ∀ ω, isLocallyConstantHomZMod p (MulAction.stabilizer F (r ω)) (h0 ω))
    (hd0 : ∀ i ω ω' (x x' : F), x • r ω = t (baseEdge c i) → x' • r ω' = o (baseEdge c i) →
      h0 ω (x⁻¹ * c i * x) - h0 ω' (x'⁻¹ * c i * x') = if i = s then -l (c s) else 0)
    (v : V) : intersectionFormModP p a b l (fun z => f (z • v) - f v) = 0 := by
  classical
  have hla := crossingHom_mem_H0 p hT s f hf v
  have hind := crossingHom_indep_vertex p hT s f hf
  obtain ⟨L, rfl⟩ : ∃ L : locallyConstantHomsZMod p F, (L : F → ZMod p) = l := ⟨⟨l, hl⟩, rfl⟩
  obtain ⟨La, hLa⟩ : ∃ La : locallyConstantHomsZMod p F, ∀ z, (La : F → ZMod p) z = f (z • v) - f v :=
    ⟨⟨_, hla.1⟩, fun _ => rfl⟩
  have hLaf : (fun z => f (z • v) - f v) = (La : F → ZMod p) := funext fun z => (hLa z).symm
  rw [hLaf]
  have hlaw : ∀ z w, (La : F → ZMod p) z = f (z • w) - f w := fun z w => (hLa z).trans (hind z v w)
  have htfix : ∀ i, ∀ y ∈ Cyc (c i), y • t (baseEdge c i) = t (baseEdge c i) :=
    fun i y hy => smul_edge_endpoint_eq_of_mem_cyc p c o t hT i true y hy
  have hofix : ∀ i, ∀ y ∈ Cyc (c i), y • o (baseEdge c i) = o (baseEdge c i) :=
    fun i y hy => smul_edge_endpoint_eq_of_mem_cyc p c o t hT i false y hy
  have hci : ∀ i, c i ∈ Cyc (c i) := fun i => Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
  have hLac : ∀ i, (La : F → ZMod p) (c i) = 0 := fun i => by
    rw [hlaw (c i) (t (baseEdge c i)), htfix i _ (hci i), sub_self]
  let Hf : Ω → cupExtension p L La → ZMod p := fun ω e =>
    cupExtensionSnd L La e + h0 ω (cupExtensionFst L La e) + f (r ω) * (L : F → ZMod p) (cupExtensionFst L La e)
  have hlstab : ∀ ω y, y ∈ MulAction.stabilizer F (r ω) → (La : F → ZMod p) y = 0 := by
    intro ω y hy
    rw [hlaw y (r ω), MulAction.mem_stabilizer_iff.1 hy, sub_self]
  have hH : ∀ ω, isLocallyConstantHomZMod p ((MulAction.stabilizer F (r ω)).comap (cupExtensionProj L La)) (Hf ω) := by
    intro ω
    refine ⟨?_, fun x hx y hy => ?_⟩
    · have c1 : IsLocallyConstant (cupExtensionSnd L La) :=
        (IsLocallyConstant.iff_continuous _).2 (continuous_cupExtensionSnd L La)
      have c3 : Continuous (fun e : (MulAction.stabilizer F (r ω)).comap (cupExtensionProj L La) =>
          (⟨cupExtensionFst L La e, e.2⟩ : MulAction.stabilizer F (r ω))) :=
        ((continuous_cupExtensionFst L La).comp continuous_subtype_val).subtype_mk _
      have c4 : IsLocallyConstant (fun e => f (r ω) * (L : F → ZMod p) (cupExtensionFst L La e)) :=
        (L.2.1.comp_continuous (continuous_cupExtensionFst L La)).comp (fun q => f (r ω) * q)
      exact ((c1.comp_continuous continuous_subtype_val).add ((hh0 ω).1.comp_continuous c3)).add
        (c4.comp_continuous continuous_subtype_val)
    · have hx' : cupExtensionFst L La x ∈ MulAction.stabilizer F (r ω) := hx
      have hy' : cupExtensionFst L La y ∈ MulAction.stabilizer F (r ω) := hy
      simp only [Hf, cupExtensionSnd_mul, cupExtensionFst_mul]
      rw [(hh0 ω).2 _ hx' _ hy', contHomZMod_map_mul p L, hlstab ω _ hy']
      ring
  have descentField1 : ∀ ω (z : cupExtension p L La), cupExtensionFst L La z = 1 → Hf ω z = cupExtensionSnd L La z := by
    intro ω z hz
    simp only [Hf, hz, homP_map_one p (hh0 ω), contHomZMod_map_one, mul_zero, add_zero]
  have hmem : ∀ i ω (x : cupExtension p L La) (w : V), (∀ y ∈ Cyc (c i), y • w = w) → cupExtensionProj L La x • r ω = w →
      ∀ y ∈ (Cyc (c i)).comap (cupExtensionProj L La),
        x⁻¹ * y * x ∈ (MulAction.stabilizer F (r ω)).comap (cupExtensionProj L La) := by
    intro i ω x w hw hx y hy
    rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, map_mul, map_mul, map_inv, mul_smul,
      mul_smul, hx, hw _ hy, ← hx, inv_smul_smul]
  let ct : Fin k → cupExtension p L La := fun i => cupExtensionMk L La (c i) 0
  have eH : ∀ i ω (x : cupExtension p L La), Hf ω (x⁻¹ * ct i * x) =
      (L : F → ZMod p) (c i) * (La : F → ZMod p) (cupExtensionFst L La x) +
        h0 ω ((cupExtensionFst L La x)⁻¹ * c i * cupExtensionFst L La x) + f (r ω) * (L : F → ZMod p) (c i) := by
    intro i ω x
    simp only [Hf, ct, cupExtensionSnd_mul, cupExtensionFst_mul, cupExtensionSnd_inv, cupExtensionFst_inv, cupExtensionSnd_mk, cupExtensionFst_mk, contHomZMod_map_mul, contHomZMod_map_inv,
      hLac i]
    ring
  obtain ⟨χ, -, hadd, hres⟩ := vertexPreimageHomsExtend_holds p F (cupExtension p L La) (cupExtensionProj L La) (continuous_cupExtensionProj L La) (cupExtensionProj_surjective L La)
    k c V o t hT Ω r hcover hdist Hf hH (by
      intro i ω ω' x x' hx hx' y hy
      have hD := homP_sub p _ _ _ (homP_conj p _ _ x (hmem i ω x _ (htfix i) hx) _ (hH ω))
        (homP_conj p _ _ x' (hmem i ω' x' _ (hofix i) hx') _ (hH ω'))
      have hz := hom_eq_zero_on_comap_cyc p (cupExtensionProj L La) (continuous_cupExtensionProj L La) (ct i) _ hD (fun z hz => by
        show Hf ω (x⁻¹ * z * x) - Hf ω' (x'⁻¹ * z * x') = 0
        rw [cupExtension_conj_eq_of_fst_eq_one p L La x z hz, cupExtension_conj_eq_of_fst_eq_one p L La x' z hz, descentField1 ω z hz, descentField1 ω' z hz,
          sub_self]) (by
        show Hf ω (x⁻¹ * ct i * x) - Hf ω' (x'⁻¹ * ct i * x') = 0
        rw [eH, eH, hlaw _ (r ω), hlaw _ (r ω')]
        have hx1 : cupExtensionFst L La x • r ω = t (baseEdge c i) := hx
        have hx2 : cupExtensionFst L La x' • r ω' = o (baseEdge c i) := hx'
        rw [hx1, hx2]
        have e1 := hd0 i ω ω' _ _ hx1 hx2
        have e2 := hf (baseEdge c i)
        rw [unit_ind_apply] at e2
        by_cases his : i = s
        · subst his
          rw [if_pos rfl] at e1
          rw [if_pos (show (baseEdge c i).1 = i from rfl)] at e2
          linear_combination (L : F → ZMod p) (c i) * e2 + e1
        · have his' : (baseEdge c i).1 ≠ s := his
          simp only [if_neg his, if_neg his'] at e1 e2
          linear_combination (L : F → ZMod p) (c i) * e2 + e1) y hy
      exact sub_eq_zero.1 hz)
  obtain ⟨ω0, -⟩ := hcover v
  exact centralRetractionKillsForm_holds p F g a b H.2.1 L La χ hadd (fun u => by
    rw [hres ω0 _ (show cupExtensionProj L La (cupExtensionMk L La 1 u) ∈ MulAction.stabilizer F (r ω0) from one_mem _),
      descentField1 ω0 _ rfl]
    rfl)

theorem hom_conj_eq_of_smul_rep_eq {Ω : Type} (r : Ω → V) (i : Fin k) (ω : Ω) (h : F → ZMod p)
    (hh : isLocallyConstantHomZMod p (MulAction.stabilizer F (r ω)) h) (w : V) (hw : ∀ y ∈ Cyc (c i), y • w = w)
    (x x2 : F) (hx : x • r ω = w) (hx2 : x2 • r ω = w) :
    h (x⁻¹ * c i * x) = h (x2⁻¹ * c i * x2) := by
  have hci : c i ∈ Cyc (c i) := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
  refine hom_conj_eq_of_mem_coset p _ h hh.2 x x2 (c i) ?_ ?_
  · rw [MulAction.mem_stabilizer_iff, mul_smul, hx2, ← hx, inv_smul_smul]
  · rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hx, hw _ hci, ← hx, inv_smul_smul]

theorem crossing_invariant_of_single_mem_range (H : orthogonalProcyclicHypotheses p g a b c) (hT : isProfiniteTreeModP p c V o t) (Ω : Type) (r : Ω → V)
    (hcover : ∀ w, ∃ ω, ∃ x : F, x • r ω = w) (hdist : ∀ ω ω' (x : F), x • r ω = r ω' → ω = ω')
    (ωs : Fin k × Bool → Ω) (xs : Fin k × Bool → F)
    (hxs : ∀ q, xs q • r (ωs q) = baseEdgeEndpoint c o t q) (s : Fin k)
    (hPh : ∃ h : Ω → F → ZMod p, (∀ ω, isLocallyConstantHomZMod p (MulAction.stabilizer F (r ω)) (h ω)) ∧
      ∀ i, h (ωs (i, true)) ((xs (i, true))⁻¹ * c i * xs (i, true)) -
        h (ωs (i, false)) ((xs (i, false))⁻¹ * c i * xs (i, false)) = if i = s then 1 else 0)
    (f : locallyConstantModP p V) (hf : ∀ e, f (t e) - f (o e) = edgeOrbitIndicator p c s e) (z : F) (v : V) :
    f (z • v) = f v := by
  classical
  obtain ⟨h, hh, hβ⟩ := hPh
  have hla := crossingHom_mem_H0 p hT s f hf v
  have htfix : ∀ i, ∀ y ∈ Cyc (c i), y • t (baseEdge c i) = t (baseEdge c i) :=
    fun i y hy => smul_edge_endpoint_eq_of_mem_cyc p c o t hT i true y hy
  have hofix : ∀ i, ∀ y ∈ Cyc (c i), y • o (baseEdge c i) = o (baseEdge c i) :=
    fun i y hy => smul_edge_endpoint_eq_of_mem_cyc p c o t hT i false y hy
  have key : ∀ l ∈ locallyConstantHomsZMod p F, intersectionFormModP p a b l (fun z => f (z • v) - f v) = 0 := by
    intro l hl
    refine intersectionFormModP_crossing_eq_zero_of_gluing p H hT Ω r hcover hdist s f hf l hl (fun ω y => -l (c s) * h ω y)
      (fun ω => ⟨(hh ω).1.comp (fun q => -l (c s) * q), fun x hx y hy => by
        show -l (c s) * h ω (x * y) = -l (c s) * h ω x + -l (c s) * h ω y
        rw [(hh ω).2 x hx y hy]; ring⟩) ?_ v
    intro i ω ω' x x' hx hx'
    have ht : xs (i, true) • r (ωs (i, true)) = t (baseEdge c i) := hxs (i, true)
    have ho : xs (i, false) • r (ωs (i, false)) = o (baseEdge c i) := hxs (i, false)
    have hw1 : ω = ωs (i, true) := hdist ω _ ((xs (i, true))⁻¹ * x) (by
      rw [mul_smul, hx, ← ht, inv_smul_smul])
    have hw2 : ω' = ωs (i, false) := hdist ω' _ ((xs (i, false))⁻¹ * x') (by
      rw [mul_smul, hx', ← ho, inv_smul_smul])
    subst hw1 hw2
    have e1 := hom_conj_eq_of_smul_rep_eq p r i _ (h _) (hh _) _ (htfix i) x (xs (i, true)) hx ht
    have e2 := hom_conj_eq_of_smul_rep_eq p r i _ (h _) (hh _) _ (hofix i) x' (xs (i, false)) hx' ho
    show -l (c s) * h _ (x⁻¹ * c i * x) - -l (c s) * h _ (x'⁻¹ * c i * x') = _
    rw [e1, e2]
    have e3 := hβ i
    split_ifs at e3 ⊢ with his
    · linear_combination (-l (c s)) * e3
    · linear_combination (-l (c s)) * e3
  have := eq_zero_of_forall_intersectionFormModP_eq_zero p H _ hla.1 key z
  exact sub_eq_zero.1 this

theorem crossingHom_indep_primitive (hT : isProfiniteTreeModP p c V o t) (s : Fin k) (f f' : locallyConstantModP p V)
    (hf : ∀ e, f (t e) - f (o e) = edgeOrbitIndicator p c s e) (hf' : ∀ e, f' (t e) - f' (o e) = edgeOrbitIndicator p c s e)
    (z : F) (v : V) : f (z • v) - f v = f' (z • v) - f' v := by
  obtain ⟨C, hC⟩ := hT.2.2.2.2.2.1 (f - f') (fun e => by
    show f (t e) - f' (t e) = f (o e) - f' (o e)
    linear_combination hf e - hf' e)
  have a1 : f (z • v) - f' (z • v) = C := hC _
  have a2 : f v - f' v = C := hC _
  linear_combination a1 - a2

theorem exists_orbit_representatives (V : Type) [MulAction F V] :
    ∃ (Ω : Type) (r : Ω → V), (∀ w, ∃ ω, ∃ x : F, x • r ω = w) ∧
      ∀ ω ω' (x : F), x • r ω = r ω' → ω = ω' := by
  refine ⟨MulAction.orbitRel.Quotient F V, fun ω => Quotient.out ω, fun w => ?_, fun ω ω' x h => ?_⟩
  · refine ⟨Quotient.mk (MulAction.orbitRel F V) w, ?_⟩
    have h1 : MulAction.orbitRel F V (Quotient.out (Quotient.mk (MulAction.orbitRel F V) w)) w :=
      Quotient.mk_out w
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at h1
    obtain ⟨y, hy⟩ := h1
    exact ⟨y⁻¹, by show y⁻¹ • Quotient.out (Quotient.mk _ w) = w; rw [← hy, inv_smul_smul]⟩
  · have h' : x • Quotient.out ω = Quotient.out ω' := h
    rw [← Quotient.out_eq ω, ← Quotient.out_eq ω']
    apply Quotient.sound
    show MulAction.orbitRel F V (Quotient.out ω) (Quotient.out ω')
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    exact ⟨x⁻¹, by rw [← h', inv_smul_smul]⟩

theorem intersectionFormModP_crossing_eq_unit_mul (H : orthogonalProcyclicHypotheses p g a b c) (hT : isProfiniteTreeModP p c V o t)
    (hU : ∀ s, (∃ l ∈ locallyConstantHomsZMod p F, l (c s) ≠ 0) → ∀ f : locallyConstantModP p V,
      (∀ e, f (t e) - f (o e) = edgeOrbitIndicator p c s e) → ∃ (z : F) (v : V), f (z • v) ≠ f v)
    (s : Fin k) : ∃ u : ZMod p, u ≠ 0 ∧ ∀ f : locallyConstantModP p V, (∀ e, f (t e) - f (o e) = edgeOrbitIndicator p c s e) →
      ∀ v : V, ∀ l ∈ locallyConstantHomsZMod p F, intersectionFormModP p a b l (fun z => f (z • v) - f v) = u * l (c s) := by
  classical
  obtain ⟨fs, hfs⟩ := hT.2.2.2.2.2.2 (edgeOrbitIndicator p c s)
  obtain ⟨Ω, r, hcover, hdist⟩ := exists_orbit_representatives (F := F) V
  set v0 := o (baseEdge c s) with hv0
  set la0 : F → ZMod p := fun z => fs (z • v0) - fs v0 with hla0
  have hla0m : la0 ∈ locallyConstantHomsZMod p F := (crossingHom_mem_H0 p hT s fs hfs v0).1
  have hvan : ∀ l ∈ locallyConstantHomsZMod p F, l (c s) = 0 → intersectionFormModP p a b l la0 = 0 := fun l hl hls =>
    intersectionFormModP_crossing_eq_zero_of_gluing p H hT Ω r hcover hdist s fs hfs l hl (fun _ _ => 0)
      (fun ω => ⟨IsLocallyConstant.const 0, fun _ _ _ _ => by simp⟩)
      (fun i ω ω' x x' _ _ => by rw [hls]; simp) v0
  have hall : ∃ u : ZMod p, u ≠ 0 ∧ ∀ l ∈ locallyConstantHomsZMod p F, intersectionFormModP p a b l la0 = u * l (c s) := by
    by_cases hex : ∃ l0 ∈ locallyConstantHomsZMod p F, l0 (c s) ≠ 0
    · obtain ⟨l0, hl0, hl0s⟩ := hex
      have hform : ∀ l ∈ locallyConstantHomsZMod p F, intersectionFormModP p a b l la0 =
          intersectionFormModP p a b l0 la0 / l0 (c s) * l (c s) := by
        intro l hl
        set μ := l (c s) / l0 (c s) with hμ
        have hl' : (fun z => l z - μ * l0 z) ∈ locallyConstantHomsZMod p F :=
          (locallyConstantHomsZMod p F).sub_mem hl ((locallyConstantHomsZMod p F).smul_mem μ hl0)
        have hls : l (c s) - μ * l0 (c s) = 0 := by
          rw [hμ, div_mul_cancel₀ _ hl0s, sub_self]
        have e := hvan _ hl' hls
        rw [intersectionFormModP_sub_mul_left] at e
        rw [hμ] at e
        linear_combination e
      refine ⟨intersectionFormModP p a b l0 la0 / l0 (c s), fun hu => ?_, hform⟩
      obtain ⟨z, v, hzv⟩ := hU s ⟨l0, hl0, hl0s⟩ fs hfs
      have hz : la0 z ≠ 0 := by
        show fs (z • v0) - fs v0 ≠ 0
        rw [crossingHom_indep_vertex p hT s fs hfs z v0 v]
        exact sub_ne_zero.2 hzv
      obtain ⟨m', hm', h1⟩ := exists_dual_intersectionFormModP_eq_one p H.2.1 la0 hla0m ⟨z, hz⟩
      have h2 := hform m' hm'
      rw [hu, zero_mul, intersectionFormModP_antisymm, h1] at h2
      exact one_ne_zero (neg_eq_zero.1 h2)
    · push Not at hex
      exact ⟨1, one_ne_zero, fun l hl => by rw [hvan l hl (hex l hl), hex l hl, mul_zero]⟩
  obtain ⟨u, hu, hul⟩ := hall
  refine ⟨u, hu, fun f hf v l hl => ?_⟩
  have e : (fun z => f (z • v) - f v) = la0 := funext fun z => by
    rw [crossingHom_indep_primitive p hT s f fs hf hfs z v, crossingHom_indep_vertex p hT s fs hfs z v v0]
  rw [e]
  exact hul l hl
end
end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CrossingHomomorphism
