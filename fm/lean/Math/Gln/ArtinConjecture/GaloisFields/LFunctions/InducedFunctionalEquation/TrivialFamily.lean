import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedFunctionalEquation.ArchimedeanFactors
import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedFunctionalEquation.LocalEpsilonRatio
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField ArtinGalois.Par Filter Complex
open LocalCorrespondence (lf WD)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InductionFunctionalEquation

def triv (K : Type) [Field K] [NumberField K] (m : ℕ) : Fam K where
  n := m
  fin w := trivialWeilDeligneOfRank (lf w) m
  re _ _ := Multiset.replicate m ((.inl (false, 0) : SymmetricPowerDeduction.RI), (0 : ℝ))
  co _ _ := Multiset.replicate m ((0 : ℤ), (0 : ℂ))
  dimR _ _ := by simp [SymmetricPowerDeduction.RI.dim]
  dimC _ _ := by simp
  unr := Filter.Eventually.of_forall fun w => ⟨rfl, by
    refine eq_top_iff.2 fun u _ => ?_
    simp [WD.inv, trivialWeilDeligneOfRank]⟩

theorem infiniteEpsilon_trivial (K : Type) [Field K] [NumberField K] (m : ℕ) : epsilonInfinite (triv K m) = 1 := by
  unfold epsilonInfinite
  refine Finset.prod_eq_one fun w _ => ?_
  split_ifs
  · simp [triv, realEpsilon_eq_prod, WeilDeligneTheory.realEpsilon]
  · simp [triv, epsilonComplex]

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

def PlacesAboveFinset (S : Finset (RamanujanSelberg.Pl F)) : Finset (RamanujanSelberg.Pl K) := S.biUnion fib

theorem mem_placesAboveFinset {S : Finset (RamanujanSelberg.Pl F)} {w : RamanujanSelberg.Pl K} : w ∈ PlacesAboveFinset S ↔ w.under (𝓞 F) ∈ S := by
  simp [PlacesAboveFinset, mem_fib]

theorem prod_placesAboveFinset (S : Finset (RamanujanSelberg.Pl F)) (f : RamanujanSelberg.Pl K → ℂ) : ∏ w ∈ PlacesAboveFinset S, f w = ∏ v ∈ S, ∏ w ∈ fib v, f w := by
  unfold PlacesAboveFinset
  refine Finset.prod_biUnion fun v _ v' _ hne => Finset.disjoint_left.2 fun w h1 h2 => hne ?_
  exact (mem_fib.1 h1).symm.trans (mem_fib.1 h2)

theorem epsSupp {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hP : ArtinGalois.DeligneLocalConstants.Loc) (φ : Fam F)
    {D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (lf v)} {Φ : ∀ v : RamanujanSelberg.Pl F, (lf v).W} (hD : StdPsi D) (hΦ : IsGeometricFrobeniusFamily Φ) :
    ∃ S0 : Finset (RamanujanSelberg.Pl F), ∀ v ∉ S0, ∀ s, (φ.fin v).eps ε (Φ v) (D v).ψ s = 1 := by
  have h := (φ.unr.and hD.1).and ((hP.2.2 F).2 D hD)
  refine ⟨(Filter.eventually_cofinite.1 h).toFinset, fun v hv s => ?_⟩
  have hv' : ((φ.fin v).Unr ∧ ∀ y : (lf v).K, ‖y‖ ≤ 1 → (D v).ψ y = 1) ∧
      ∃ y : (lf v).K, ‖y‖ ≤ (lf v).q ∧ (D v).ψ y ≠ 1 := by
    by_contra hc; exact hv ((Set.Finite.mem_toFinset _).2 hc)
  exact (hP.2.1 a ε r hL (lf v) (D v) _ (φ.fin v) (Φ v) (hΦ v)).2 hv'.1.1 hv'.1.2 hv'.2 s

theorem eps_ne {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hP : ArtinGalois.DeligneLocalConstants.Loc) {x : LocalCorrespondence.LF}
    (D : LocalCorrespondence.Ms x) {n : ℕ} (V : WD x n) {Φ : x.W} (hΦ : LocalCorrespondence.LF.deg Φ = -1) (s : ℂ) : V.eps ε Φ D.ψ s ≠ 0 := by
  obtain ⟨b, f, hb, h⟩ := (hP.2.1 a ε r hL x D n V Φ hΦ).1
  rw [h]; exact mul_ne_zero hb (ArtinGaloisProofs.e_e22.q_pow x _)

theorem q_over (w : RamanujanSelberg.Pl K) (v : RamanujanSelberg.Pl F) (hv : w.under (𝓞 F) = v) :
    (lf w).q = (lf v).q ^ w.asIdeal.inertiaDeg (𝓞 F) := by
  subst hv
  have hdeg := ArtinGalois.AbelianUnramifiedComparison.nDeg_holds llc F K
  obtain ⟨e, he⟩ := (hdeg w).1
  exact ((hdeg w).2 e he).2

theorem inertia_pos (w : RamanujanSelberg.Pl K) : 1 ≤ w.asIdeal.inertiaDeg (𝓞 F) := by
  by_contra h0
  have h1 := q_over (F := F) w _ rfl
  rw [show w.asIdeal.inertiaDeg (𝓞 F) = 0 by omega, pow_zero] at h1
  have := ArtinGaloisProofs.DegreeOneTowerBaseChange.q_gt (lf w)
  rw [h1] at this
  simp at this

theorem finprod_S {β : Type} (g : β → ℂ) (S : Finset β) (h : ∀ b ∉ S, g b = 1) : ∏ᶠ b, g b = ∏ b ∈ S, g b :=
  finprod_eq_prod_of_mulSupport_subset _ fun b hb => by by_contra h'; exact hb (h b h')

end ArtinGaloisProofs.InductionFunctionalEquation
