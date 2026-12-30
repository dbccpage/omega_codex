import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ClassPreservationStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CrossingHomomorphism.QuotientGraphFlows

namespace AbsoluteGrothendieck.ProPTreeDecomposition.TreeRankCount
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CrossingHomomorphism
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} {k : ℕ} {c : Fin k → F}
  {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V] [MulAction F V] [ContinuousSMul F V]
  {o t : procyclicCosetSpace c → V}

theorem hom_eq_zero_of_intersectionFormModP_eq_zero (hS : SurfSys p ⊤ g a b) (m : F → ZMod p) (hm : m ∈ locallyConstantHomsZMod p F)
    (h0 : ∀ l ∈ locallyConstantHomsZMod p F, intersectionFormModP p a b l m = 0) (z : F) : m z = 0 := by
  by_contra hz
  obtain ⟨m', hm', h1⟩ := exists_dual_intersectionFormModP_eq_one p hS m hm ⟨z, hz⟩
  have := h0 m' hm'
  rw [intersectionFormModP_antisymm, h1] at this
  exact one_ne_zero (neg_eq_zero.1 this)

theorem intersectionFormModP_crossing_eq_zero_of_glue (hS : SurfSys p ⊤ g a b) (hT : isProfiniteTreeModP p c V o t) (Ω : Type) (r : Ω → V)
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
  exact centralRetractionKillsForm_holds p F g a b hS L La χ hadd (fun u => by
    rw [hres ω0 _ (show cupExtensionProj L La (cupExtensionMk L La 1 u) ∈ MulAction.stabilizer F (r ω0) from one_mem _),
      descentField1 ω0 _ rfl]
    rfl)

theorem invariant_of_jump_eq_indicator_of_mem_range (hS : SurfSys p ⊤ g a b) (hT : isProfiniteTreeModP p c V o t) (Ω : Type) (r : Ω → V)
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
    refine intersectionFormModP_crossing_eq_zero_of_glue p hS hT Ω r hcover hdist s f hf l hl (fun ω y => -l (c s) * h ω y)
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
  have := hom_eq_zero_of_intersectionFormModP_eq_zero p hS _ hla.1 key z
  exact sub_eq_zero.1 this

end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.TreeRankCount
