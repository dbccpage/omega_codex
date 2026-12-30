import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Part05
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Part07
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Part10
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Part17
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem injOn_forget_of_base_I (L : BaseFacts) (e : El) (K : Type) [Finite K] (x : X K) (hI : x.1.1 = I)
    (hr : ∀ i n, ∃ r : ℚ, x.1.2 i n = r) : Set.InjOn (profinitePathMap (fg .inl)) (e.ModuliLoopsAtRest x) := 
  have _ := hI
  injOn_forget_of_rational (K0_of_Lib L) (J1_of_K0_J0_ZD L (K0_of_Lib L) (J0_of_Lib L) (zd_of_lib L)) (finiteIndexRelationClosure_of_lib L) e K x hr

theorem iInter_closure_discreteImages_subset (L : BaseFacts) (e : El) (κ : Type) [Finite κ] (K : κ → Type) [∀ k, Finite (K k)]
    (x : ∀ k, X (K k)) (hx : ∀ k, (x k).1.1 = I ∧ ∀ i n, ∃ r : ℚ, (x k).1.2 i n = r) :
    (⋂ k, closure (DiscreteImagesInFourPointGroup e (x k))) ⊆
      closure {ρ | ∃ γ, ∀ k, ∃ q, e.IsModuliLoopAtRest γ (x k) q ∧ ρ = profinitePathMap (fg .inl) q} := 
  iInter_closure_discreteImages_subset_closure L (K0_of_Lib L) (J1_of_K0_J0_ZD L (K0_of_Lib L) (J0_of_Lib L) (zd_of_lib L)) (fi_of_lib L) e κ K x hx

end PadicSections.GrothendieckTeichmullerTheory.R
