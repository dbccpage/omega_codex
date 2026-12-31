import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ClassPreservationStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CrossingHomomorphism.QuotientGraphFlows

namespace AbsoluteGrothendieck.ProPTreeDecomposition.TreeRankCount
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CrossingHomomorphism MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} {k : ℕ} {c : Fin k → F}
  {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V] [MulAction F V] [ContinuousSMul F V]
  {o t : procyclicCosetSpace c → V}

theorem twisted_additive_apply_one {G : Subgroup F} (L La : locallyConstantHomsZMod p F) (T : F → ZMod p)
    (hTa : ∀ x ∈ G, ∀ y ∈ G, T (x * y) = T x + T y + (L : F → ZMod p) x * (La : F → ZMod p) y) :
    T 1 = 0 := by
  have e := hTa 1 (one_mem _) 1 (one_mem _)
  rw [mul_one, contHomZMod_map_one] at e
  linear_combination -e

theorem heisenberg_intersectionFormModP_eq_zero_of_twisted_vertex_maps (hS : SurfSys p ⊤ g a b) (hT : isProfiniteTreeModP p c V o t) (Ω : Type) (r : Ω → V)
    (hcover : ∀ w, ∃ ω, ∃ x : F, x • r ω = w) (hdist : ∀ ω ω' (x : F), x • r ω = r ω' → ω = ω')
    (ω0 : Ω) (L La : locallyConstantHomsZMod p F) (hL : ∀ i, (L : F → ZMod p) (c i) = 0)
    (hLa : ∀ i, (La : F → ZMod p) (c i) = 0) (T : Ω → F → ZMod p)
    (hTl : ∀ ω, IsLocallyConstant (fun x : stabilizer F (r ω) => T ω x))
    (hTa : ∀ ω, ∀ x ∈ stabilizer F (r ω), ∀ y ∈ stabilizer F (r ω),
      T ω (x * y) = T ω x + T ω y + (L : F → ZMod p) x * (La : F → ZMod p) y)
    (hTc : ∀ i ω (x : F), (x • r ω = t (baseEdge c i) ∨ x • r ω = o (baseEdge c i)) →
      T ω (x⁻¹ * c i * x) = 0) :
    intersectionFormModP p a b L La = 0 := by
  classical
  have htfix : ∀ i, ∀ y ∈ Cyc (c i), y • t (baseEdge c i) = t (baseEdge c i) :=
    fun i y hy => smul_edge_endpoint_eq_of_mem_cyc p c o t hT i true y hy
  have hofix : ∀ i, ∀ y ∈ Cyc (c i), y • o (baseEdge c i) = o (baseEdge c i) :=
    fun i y hy => smul_edge_endpoint_eq_of_mem_cyc p c o t hT i false y hy
  let Hf : Ω → cupExtension p L La → ZMod p := fun ω e => cupExtensionSnd L La e - T ω (cupExtensionFst L La e)
  have hH : ∀ ω, isLocallyConstantHomZMod p ((stabilizer F (r ω)).comap (cupExtensionProj L La)) (Hf ω) := by
    intro ω
    refine ⟨?_, fun x hx y hy => ?_⟩
    · have c1 : IsLocallyConstant (cupExtensionSnd L La) :=
        (IsLocallyConstant.iff_continuous _).2 (continuous_cupExtensionSnd L La)
      have c3 : Continuous (fun e : (stabilizer F (r ω)).comap (cupExtensionProj L La) =>
          (⟨cupExtensionFst L La e, e.2⟩ : stabilizer F (r ω))) :=
        ((continuous_cupExtensionFst L La).comp continuous_subtype_val).subtype_mk _
      exact (c1.comp_continuous continuous_subtype_val).sub ((hTl ω).comp_continuous c3)
    · have hx' : cupExtensionFst L La x ∈ stabilizer F (r ω) := hx
      have hy' : cupExtensionFst L La y ∈ stabilizer F (r ω) := hy
      simp only [Hf, cupExtensionSnd_mul, cupExtensionFst_mul]
      rw [hTa ω _ hx' _ hy']
      ring
  have descentField1 : ∀ ω (z : cupExtension p L La), cupExtensionFst L La z = 1 → Hf ω z = cupExtensionSnd L La z := by
    intro ω z hz
    simp only [Hf, hz, twisted_additive_apply_one p L La (T ω) (hTa ω), sub_zero]
  have hmem : ∀ i ω (x : cupExtension p L La) (w : V), (∀ y ∈ Cyc (c i), y • w = w) → cupExtensionProj L La x • r ω = w →
      ∀ y ∈ (Cyc (c i)).comap (cupExtensionProj L La),
        x⁻¹ * y * x ∈ (stabilizer F (r ω)).comap (cupExtensionProj L La) := by
    intro i ω x w hw hx y hy
    rw [Subgroup.mem_comap, mem_stabilizer_iff, map_mul, map_mul, map_inv, mul_smul,
      mul_smul, hx, hw _ hy, ← hx, inv_smul_smul]
  let ct : Fin k → cupExtension p L La := fun i => cupExtensionMk L La (c i) 0
  have eH : ∀ i ω (x : cupExtension p L La), (cupExtensionFst L La x • r ω = t (baseEdge c i) ∨
      cupExtensionFst L La x • r ω = o (baseEdge c i)) → Hf ω (x⁻¹ * ct i * x) = 0 := by
    intro i ω x hx
    have e1 : cupExtensionSnd L La (x⁻¹ * ct i * x) = cupExtensionSnd L La (ct i) :=
      cupExtensionSnd_conj p L La x (ct i) (hL i) (hLa i)
    simp only [Hf, e1, cupExtensionFst_mul, cupExtensionFst_inv]
    have e2 : cupExtensionFst L La (ct i) = c i := rfl
    have e3 : cupExtensionSnd L La (ct i) = 0 := rfl
    rw [e2, e3, hTc i ω _ hx, sub_self]
  obtain ⟨χ, -, hadd, hres⟩ := vertexPreimageHomsExtend_holds p F (cupExtension p L La) (cupExtensionProj L La) (continuous_cupExtensionProj L La)
    (cupExtensionProj_surjective L La) k c V o t hT Ω r hcover hdist Hf hH (by
      intro i ω ω' x x' hx hx' y hy
      have hD := homP_sub p _ _ _ (homP_conj p _ _ x (hmem i ω x _ (htfix i) hx) _ (hH ω))
        (homP_conj p _ _ x' (hmem i ω' x' _ (hofix i) hx') _ (hH ω'))
      have hz := hom_eq_zero_on_comap_cyc p (cupExtensionProj L La) (continuous_cupExtensionProj L La) (ct i) _ hD (fun z hz => by
        show Hf ω (x⁻¹ * z * x) - Hf ω' (x'⁻¹ * z * x') = 0
        rw [cupExtension_conj_eq_of_fst_eq_one p L La x z hz, cupExtension_conj_eq_of_fst_eq_one p L La x' z hz, descentField1 ω z hz, descentField1 ω' z hz,
          sub_self]) (by
        show Hf ω (x⁻¹ * ct i * x) - Hf ω' (x'⁻¹ * ct i * x') = 0
        rw [eH i ω x (Or.inl hx), eH i ω' x' (Or.inr hx'), sub_self]) y hy
      exact sub_eq_zero.1 hz)
  exact centralRetractionKillsForm_holds p F g a b hS L La χ hadd (fun u => by
    rw [hres ω0 _ (show cupExtensionProj L La (cupExtensionMk L La 1 u) ∈ stabilizer F (r ω0) from one_mem _),
      descentField1 ω0 _ rfl]
    rfl)

theorem exists_hom_extending_vertex_homs (hT : isProfiniteTreeModP p c V o t) (Ω : Type) (r : Ω → V)
    (hcover : ∀ w, ∃ ω, ∃ x : F, x • r ω = w) (hdist : ∀ ω ω' (x : F), x • r ω = r ω' → ω = ω')
    (ωs : Fin k × Bool → Ω) (xs : Fin k × Bool → F)
    (hxs : ∀ q, xs q • r (ωs q) = baseEdgeEndpoint c o t q)
    (h : Ω → F → ZMod p) (hh : ∀ ω, isLocallyConstantHomZMod p (stabilizer F (r ω)) (h ω))
    (hj : ∀ i, h (ωs (i, true)) ((xs (i, true))⁻¹ * c i * xs (i, true)) =
        h (ωs (i, false)) ((xs (i, false))⁻¹ * c i * xs (i, false))) :
    ∃ l ∈ locallyConstantHomsZMod p F, ∀ ω, ∀ y ∈ stabilizer F (r ω), l y = h ω y := by
  classical
  have htfix : ∀ i, ∀ y ∈ Cyc (c i), y • t (baseEdge c i) = t (baseEdge c i) :=
    fun i y hy => smul_edge_endpoint_eq_of_mem_cyc p c o t hT i true y hy
  have hofix : ∀ i, ∀ y ∈ Cyc (c i), y • o (baseEdge c i) = o (baseEdge c i) :=
    fun i y hy => smul_edge_endpoint_eq_of_mem_cyc p c o t hT i false y hy
  have hh' : ∀ ω, isLocallyConstantHomZMod p ((stabilizer F (r ω)).comap (MonoidHom.id F)) (h ω) := by
    intro ω
    rw [Subgroup.comap_id]
    exact hh ω
  have hmem : ∀ i ω (x : F) (w : V), (∀ y ∈ Cyc (c i), y • w = w) → x • r ω = w →
      ∀ y ∈ (Cyc (MonoidHom.id F (c i))).comap (MonoidHom.id F),
        x⁻¹ * y * x ∈ (stabilizer F (r ω)).comap (MonoidHom.id F) := by
    intro i ω x w hw hx y hy
    have hy' : y ∈ Cyc (c i) := hy
    show (x⁻¹ * y * x) • r ω = r ω
    rw [mul_smul, mul_smul, hx, hw _ hy', ← hx, inv_smul_smul]
  obtain ⟨χ, hlc, hadd, hres⟩ := vertexPreimageHomsExtend_holds p F F (MonoidHom.id F) continuous_id
    (fun x => ⟨x, rfl⟩) k c V o t hT Ω r hcover hdist h hh' (by
      intro i ω ω' x x' hx hx' y hy
      have hx1 : x • r ω = t (baseEdge c i) := hx
      have hx2 : x' • r ω' = o (baseEdge c i) := hx'
      have hD := homP_sub p _ _ _ (homP_conj p _ _ x (hmem i ω x _ (htfix i) hx1) _ (hh' ω))
        (homP_conj p _ _ x' (hmem i ω' x' _ (hofix i) hx2) _ (hh' ω'))
      have hz := hom_eq_zero_on_comap_cyc p (MonoidHom.id F) continuous_id (c i) _ hD (fun z hz => by
        have hz1 : z = 1 := hz
        subst hz1
        show h ω (x⁻¹ * 1 * x) - h ω' (x'⁻¹ * 1 * x') = 0
        simp only [mul_one, inv_mul_cancel, homP_map_one p (hh ω), homP_map_one p (hh ω'),
          sub_self]) (by
        show h ω (x⁻¹ * c i * x) - h ω' (x'⁻¹ * c i * x') = 0
        have ht : xs (i, true) • r (ωs (i, true)) = t (baseEdge c i) := hxs (i, true)
        have ho : xs (i, false) • r (ωs (i, false)) = o (baseEdge c i) := hxs (i, false)
        have hw1 : ω = ωs (i, true) := hdist ω _ ((xs (i, true))⁻¹ * x) (by
          rw [mul_smul, hx1, ← ht, inv_smul_smul])
        have hw2 : ω' = ωs (i, false) := hdist ω' _ ((xs (i, false))⁻¹ * x') (by
          rw [mul_smul, hx2, ← ho, inv_smul_smul])
        subst hw1 hw2
        rw [hom_conj_eq_of_smul_rep_eq p r i _ (h _) (hh _) _ (htfix i) x (xs (i, true)) hx1 ht,
          hom_conj_eq_of_smul_rep_eq p r i _ (h _) (hh _) _ (hofix i) x' (xs (i, false)) hx2 ho, hj i, sub_self]) y hy
      exact sub_eq_zero.1 hz)
  refine ⟨χ, ⟨hlc, hadd⟩, fun ω y hy => hres ω y hy⟩
end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.TreeRankCount
