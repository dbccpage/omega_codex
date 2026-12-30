import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.AlgebraicCharacterExistence
import Mathlib.GroupTheory.CosetCover
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ClassicalPointWeights.Zero
open ArtinSoluble ArtinSoluble.P Filter Topology
open scoped Pointwise
open PadicHodge (Γ Qp epsL Deg)
variable {p : ℕ} [Fact p.Prime]

theorem IsHom_sub {H : Subgroup (Γ p)} {l : Γ p → Qp p} (h : P.IsHom H l) (c : Qp p) (o : IsOpen (H : Set (Γ p))) :
    P.IsHom H fun g => l g - c * logOf epsL g := by
  have e := P.PadicPeriodWeights.isHom_log (P.PadicPeriodWeights.isChar_eps (H := H)) o
  exact ⟨fun a ha b hb => by simp only [h.1 a ha b hb, e.1 a ha b hb]; ring, h.2.sub (continuousOn_const.mul e.2)⟩

theorem wt_of_cover {H : Subgroup (Γ p)} {l : Γ p → Qp p} (o : IsOpen (H : Set (Γ p))) (h : P.IsHom H l)
    (I : Subgroup (Γ p)) (hI : ∀ g, g ∈ I ↔ Deg g 0 0)
    {ι : Type} [Fintype ι] (c : ι → Qp p) (hc : ∀ g ∈ H, Deg g 0 0 → ∃ i, l g = c i * logOf epsL g) :
    ∃ i, P.HasWt l 1 (c i) := by
  classical
  let W : Subgroup (Γ p) := H ⊓ I
  let f : ι → W →* Multiplicative (Qp p) := fun i =>
    MonoidHom.mk' (fun g => .ofAdd (l g.1 - c i * logOf epsL g.1)) fun a b =>
      congrArg Multiplicative.ofAdd ((IsHom_sub h (c i) o).1 _ a.2.1 _ b.2.1)
  have cover : ⋃ i ∈ (Finset.univ : Finset ι), (1 : W) • ((f i).ker : Set W) = Set.univ := by
    refine Set.eq_univ_of_forall fun g => ?_
    obtain ⟨i, e⟩ := hc g.1 g.2.1 ((hI _).1 g.2.2)
    refine Set.mem_iUnion₂.2 ⟨i, Finset.mem_univ i, ?_⟩
    rw [one_smul]
    show f i g = 1
    simp [f, e]
  obtain ⟨i, -, fi⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover cover
  refine ⟨i, ?_⟩
  have z : ∀ g ∈ H, Deg g 0 0 → l g - c i * logOf epsL g = 0 := fun g hg d => by
    obtain ⟨n, n0, -, hn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero fi.index_ne_zero (⟨g, hg, (hI g).2 d⟩ : W)
    have hn' : f i ⟨g, hg, (hI g).2 d⟩ ^ n = 1 := by rw [← map_pow]; exact hn
    have := congrArg Multiplicative.toAdd hn'
    simp [f, n0.ne'] at this
    exact this
  have w := ((IsHom_sub h (c i) o).hasWt_unram o z (s := 1)).add ((P.HasWt.eps (p := p) (s := 1)).const_mul (c i))
  simpa using w

end ArtinAllFieldsProofs.ClassicalPointWeights.Zero
