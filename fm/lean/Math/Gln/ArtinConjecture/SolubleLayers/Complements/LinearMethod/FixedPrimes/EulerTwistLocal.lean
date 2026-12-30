import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.TwistedEulerPolynomialCharacters
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.LocalExactness
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Fix.EulerPolynomialTwist
open Filter Fam Fam.FamilyFunctionalEquation Z.Form Z.Form.FC
open Z (Form IsPadicAvatar₂)
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {k : GQ → ℤ} {π : Form} {v : QPlace} {χ : GQ → ℂ_[p]}
  {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

set_option maxHeartbeats 1000000 in
open Polynomial Classical in
theorem twist_euler (L : LocalCorrespondence.IsLocalLanglandsData a ε r) {V} (hV : π.IsPar (π.pl v) V) (N : V.N = 0) {d : _ → Fin π.f.n → ℂ} (hd : ∀ u, V.ρ u = .diagonal (d u))
    (le : π.G ≤ B.E) (wt : HasWt B π.G χ k) {η : AutomorphicRepresentationsGL.Hecke π.K} (av : IsPadicAvatar₂ B.ι η χ) {Φ} (hΦ : LocalCorrespondence.LF.deg Φ = -1) :
    (twist B π χ).euler (Z.Form.pl _ v) = ∏ j with ∀ u, LocalCorrespondence.LF.deg u = 0 → d u j * η.loc (π.pl v) (a (LocalCorrespondence.lf (π.pl v)) u) = 1,
      (1 - C (((LocalCorrespondence.lf (π.pl v)).q : ℂ) ^ (-π.x : ℂ) * (d Φ j * η.loc (π.pl v) (a (LocalCorrespondence.lf (π.pl v)) Φ))) * X) := by
  obtain ⟨_, n, al, av'⟩ := exists_hecke (K := π.K) wt
  obtain rfl := av.unique av'
  obtain ⟨P, hP⟩ := π.exists_isCusp
  obtain ⟨y, hy⟩ := ((AutomorphicRepresentationsGL.heckeAbs π.K).2 η).1
  have u := hP.unitary.tw ((unitary_iff _ _).2 hy)
  have inf (σ) : (P.tw (unit η y)).inf σ = ((π.weights σ).image (· + n σ)).val.map fun k : ℤ => (k : ℂ) - (π.x + y : ℝ) := by
    rw [inf_tw P (z := n σ - y) (by simp [unit_inf, alg_iff.1 al]), hP.inf,
      Finset.image_val_of_injOn (add_left_injective _).injOn, Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun _ _ => by simp; ring
  let π' := ofCusp _ u π.odd _ _ inf
  have tw : π.IsTwist B.ι χ π' := by
    refine ⟨rfl, (Aut.isTwist wt).alg, ?_⟩
    filter_upwards [Z.PadicHeckeCharacter.tendsto_place_cofinite₃.eventually (LocalCoefficients.BaseChangeRankOne.unr_ae η), (eventually_ne_atTop p).comap QPlace.char] with v (un : η.Unr (π.pl v)) ne φ hφ
    obtain ⟨_, hϖ⟩ := Z.PadicHeckeCharacter.frob_recip (K := π.K) hφ
    generalize Z.PadicHeckeCharacter.recip π.K v _ = ϖ at hϖ
    obtain ⟨Φ, hΦ⟩ := exists_frob (LocalCorrespondence.lf (π.pl v))
    obtain ⟨V, U, Y, hV, hU, hN, hX⟩ := par_tw L hP _ u _ _ inf (π.pl v)
    rw [av.frob ne un hφ hϖ, H, H, ← map_C, ← map_X B.ι, ← Polynomial.map_mul, ← Polynomial.map_comp]
    refine congrArg _ (Polynomial.funext fun t => (hU.eval_euler hΦ t).trans ((det_tw Y hN hX (fun z hz => ?_) rfl _).trans ?_))
    · have := (L.1 _).2.1 z
      rw [hz, zpow_zero] at this
      rw [unit_loc, un _ this, this]; simp
    rw [eval_comp, hV.eval_euler hΦ, eval_mul, eval_C, eval_X]
    refine congrArg (fun z : ℂ => LinearMap.det (1 - z • frob V Φ)) (Eq.trans ?_ (congrArg (· * t * _) (unit_frob un y L.1 hΦ hϖ)))
    change t * ((LocalCorrespondence.lf (π.pl v)).q : ℂ) ^ (-((π.x + y : ℝ) : ℂ)) * _ = _ * t * _
    rw [Complex.ofReal_add, neg_add, Complex.cpow_add _ _ (q_ne _)]; ring
  have tc : ArtinGalois.Z.IsOverTotallyComplexField π' := Aut.tc le
  have e := ((Fam.Partner.locWell.2.2.2 _ _ 1 tc (Z.PartialLFunctionIdentity.isConj tw (Aut.isTwist wt) ⟨by simp, by simp⟩ (by simp))).2.2 v).1
  rw [one_smul, show π'.pl v = π.pl v from rfl] at e
  obtain ⟨V', U, X, hV', hU, hN, hX⟩ := par_tw L hP _ u _ _ inf (π.pl v)
  refine e.trans (Polynomial.funext fun t => (hU.eval_euler hΦ t).trans (det_twist N hd (hV.unique hV') X
    (b := fun u => η.loc (π.pl v) (a (LocalCorrespondence.lf (π.pl v)) u)) hN hX (s := π.x) (y := y) (fun g => ?_) hΦ t))
  have : ‖(show (AdelicSymplecticBasics.Fv π.K (π.pl v))ˣ from a (LocalCorrespondence.lf (π.pl v)) g).1‖ = _ := (L.1 _).2.1 g
  rw [unit_loc, this, ← Real.rpow_intCast, ← Complex.cpow_mul_ofReal_nonneg (by positivity)]
  push_cast; rfl

end ArtinSoluble.L.Fix.EulerPolynomialTwist
