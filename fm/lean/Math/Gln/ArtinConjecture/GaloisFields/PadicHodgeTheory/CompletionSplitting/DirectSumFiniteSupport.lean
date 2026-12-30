import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.CircleModules
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology
namespace ArtinGaloisProofs.DirectSumFiniteSupport
noncomputable section
variable {p : ℕ} [Fact p.Prime]

lemma act_zero (z : Fl p) (c : ℕ) (g : Γ p) : ArtinGalois.FrobeniusAnnulusCircle.act z c g 0 = 0 := by
  simp [ArtinGalois.FrobeniusAnnulusCircle.act, ArtinGalois.FrobeniusAnnulusCircle.untwistedCircleAction, ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow]

lemma mulX_apply_add (z : Fl p) (k : ℕ) (x : ArtinGalois.FrobeniusAnnulusCircle.Circ p) (m : ℤ) :
    ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z k x (m + k) = ArtinGalois.FrobeniusAnnulusCircle.varpi z ^ k * x m := by
  unfold ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow
  rw [Finsupp.mapDomain_apply_of_injective (add_left_injective _)]
  simp

lemma cong_mulX_zero (z : Fl p) (c a : ℕ) (x : ArtinGalois.FrobeniusAnnulusCircle.Circ p) (h : ArtinGalois.FrobeniusAnnulusCircle.Cong z c x 0) :
    ArtinGalois.FrobeniusAnnulusCircle.Cong z c (ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z a x) 0 := by
  intro n
  have e := mulX_apply_add z a x (n - a)
  simp only [sub_add_cancel] at e
  have h1 := h (n - a)
  simp only [sub_zero] at h1 ⊢
  rw [e]
  exact dvd_mul_of_dvd_right h1 _

lemma finite_support (G'' : Subgroup (Γ p)) (hG : IsOpen (G'' : Set (Γ p))) (z : Fl p) (c : ℕ)
    {ι : Type} (y : Γ p → ι →₀ ArtinGalois.FrobeniusAnnulusCircle.Circ p)
    (hc : ∀ g₀ ∈ G'', ∀ᶠ g in 𝓝[(G'' : Set (Γ p))] g₀, ∀ i, ArtinGalois.FrobeniusAnnulusCircle.Cong z c (y g i) (y g₀ i)) :
    ∃ S : Finset ι, ∀ g ∈ G'', ∀ i ∉ S, ArtinGalois.FrobeniusAnnulusCircle.Cong z c (y g i) 0 := by
  classical
  have hK : IsCompact (G'' : Set (Γ p)) := (Subgroup.isClosed_of_isOpen G'' hG).isCompact
  obtain ⟨t, -, ht⟩ := hK.elim_nhdsWithin_subcover
    (fun g₀ => {g | ∀ i, ArtinGalois.FrobeniusAnnulusCircle.Cong z c (y g i) (y g₀ i)}) hc
  refine ⟨t.biUnion (fun g₀ => (y g₀).support), ?_⟩
  intro g hg i hi
  obtain ⟨g₀, hg₀, hgg⟩ := Set.mem_iUnion₂.1 (ht hg)
  have h0 : y g₀ i = 0 := by
    by_contra hne
    exact hi (Finset.mem_biUnion.2 ⟨g₀, hg₀, Finsupp.mem_support_iff.2 hne⟩)
  have := hgg i
  rwa [h0] at this

theorem sum_main (q : ℕ) [Fact q.Prime] : ArtinGalois.CircleBaseChangeModule.Sum q := by
  intro z G'' hG a c hyp ι y hcont hcoc
  classical
  obtain ⟨S, hS⟩ := finite_support G'' hG z c y hcont
  have hW : ∀ i, ∃ w, ∀ g ∈ G'', ArtinGalois.FrobeniusAnnulusCircle.Cong z c (ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z a (y g i))
      (ArtinGalois.FrobeniusAnnulusCircle.act z c g w - w) := by
    intro i
    apply hyp (fun g => y g i)
    · intro g₀ hg₀
      exact (hcont g₀ hg₀).mono fun g hg => hg i
    · intro g hg h hh
      exact hcoc g hg h hh i
  choose W hW using hW
  refine ⟨∑ i ∈ S, Finsupp.single i (W i), ?_⟩
  intro g hg i
  by_cases hi : i ∈ S
  · have e : (∑ j ∈ S, Finsupp.single j (W j)) i = W i := by
      rw [Finsupp.finsetSum_apply]
      simp [Finsupp.single_apply, hi]
    rw [e]
    exact hW i g hg
  · have e : (∑ j ∈ S, Finsupp.single j (W j)) i = 0 := by
      rw [Finsupp.finsetSum_apply]
      simp [Finsupp.single_apply, hi]
    rw [e, act_zero, sub_zero]
    exact cong_mulX_zero z c a _ (hS g hg i hi)

end
end ArtinGaloisProofs.DirectSumFiniteSupport
