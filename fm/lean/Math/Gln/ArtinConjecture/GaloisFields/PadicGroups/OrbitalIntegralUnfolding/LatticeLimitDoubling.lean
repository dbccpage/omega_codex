import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.JointIntegrability
import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitalIntegralUnfolding.LatticeLimit
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.InertLatticeLimit
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.a5y_x1j (q_gt lev_ex latticeAverage_act_eq_of_level test_latticeAverage orbitZetaIntegral_eq_mul_flickerIntegral)
open ArtinGaloisProofs.TestFunctionAverage (box_meas)

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem main (h1 : InertOrbitalIterationDoubling (F := F) (k := k)) (h2 : InertZetaUnfolding (F := F) (k := k)) (h3 : InertLatticeAverageFubini (F := F) (k := k)) :
    InertUnfoldingQuadraticLatticeGrowth (F := F) (k := k) := by
  intro G m r' hodd hr Q a εf rr lam hL hLam hx hy
  obtain ⟨c, j, M, hu⟩ := h2 G m r' hodd hr Q a εf rr lam hL hLam hx hy
  obtain ⟨M', hf⟩ := h3 G m r' hr Q hx hy
  obtain ⟨c', j', L₀, hit⟩ := h1 G m r' hr Q a εf rr lam hL hLam hx hy
  refine ⟨![c 0 * c', c 1, c 2], j + j', max M M', ?_⟩
  intro ω Φ hΦ _ σ' ωP hg hE hcc V _ _ _ _ W' hW _
  obtain ⟨V', hV', hinvV⟩ := hΦ.2.1
  obtain ⟨lev, hlev⟩ := lev_ex hV'
  refine ⟨lev + L₀, fun lv hlv s hs => ?_⟩
  obtain ⟨J, hJ, hint, hJeq⟩ := hu ω Φ hΦ σ' ωP hg hE hcc W' hW s (le_trans (le_max_left _ _) hs)
  refine ⟨J, hJ, ?_⟩
  have hlam : lam ≠ 0 := by
    obtain ⟨D', U, U', -, -, -, -, rfl⟩ := hLam
    exact div_ne_zero (hL.2.1.ne _ _ _ _) (hL.2.1.ne _ _ _ _)
  have hn : ∀ u : kˣ, ((‖algebraMap k Q.x.K u‖ : ℝ) : ℂ) ≠ 0 := fun u => by
    simp [map_eq_zero]
  set κ : ℂ := ((‖algebraMap k Q.x.K c'‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * lam ^ j' with hκ
  have hκ0 : κ ≠ 0 := mul_ne_zero ((Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 (hn c'))
    (zpow_ne_zero _ hlam)
  have hd0 : Q.inertProportionalityFactor c j lam ωP s ≠ 0 := by
    have hp : ∀ u : kˣ, ∀ w : ℂ, ((‖algebraMap k Q.x.K u‖ : ℝ) : ℂ) ^ w ≠ 0 := fun u w h =>
      hn u (Complex.cpow_eq_zero_iff _ _ |>.1 h).1
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hp _ _) (hp _ _)) (Units.ne_zero _)) (zpow_ne_zero _ hlam)
  have hd : Q.inertProportionalityFactor ![c 0 * c', c 1, c 2] (j + j') lam ωP s = Q.inertProportionalityFactor c j lam ωP s * κ := by
    simp only [QL.inertProportionalityFactor, hκ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Units.val_mul, map_mul, norm_mul, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _), zpow_add₀ hlam]
    ring
  set f : (Fin (r' + 1) → Q.x.K) → ℂ := fun z =>
    Q.OrbitalZetaIntegral (m + 1) (r' + 1) (Q.trS (Q.nUp (m + 1) (r' + 1) (r' + 1) z) Φ) W' s *
      (Q.Dx.ψ (-(z (Fin.last r'))) : ℂ) with hf'
  set S : ℕ → Set (Fin (r' + 1) → Q.x.K) := fun L => {z | ∀ i, ‖z i‖ ≤ (Q.x.q : ℝ) ^ L} with hS
  have hmono : Monotone S := fun L L' hLL z hz i => (hz i).trans (pow_le_pow_right₀ (q_gt Q.x).le hLL)
  have hU : (⋃ L, S L) = Set.univ := Set.eq_univ_of_forall fun z => by
    obtain ⟨L, hL'⟩ := pow_unbounded_of_one_lt ‖z‖ (q_gt Q.x)
    exact Set.mem_iUnion.2 ⟨L, fun i => (norm_le_pi_norm z i).trans hL'.le⟩
  have ht := tendsto_setIntegral_of_monotone (fun L => box_meas (r' + 1) _) hmono
    (show IntegrableOn f (⋃ L, S L) (Measure.pi fun _ => Q.Dx.dx) from hint.integrableOn)
  rw [hU, setIntegral_univ] at ht
  have key : ∀ L, Q.InertUnfoldedZetaIntegral (m + 1) (r' + 1) (Q.natPhi (m + 1) (r' + 1) (lv L) (Q.TwistedColumnLatticeAverage (m + 1) r' L Φ)) W' s =
      (∫ z in S L, f z ∂Measure.pi fun _ => Q.Dx.dx) / κ := by
    intro L
    have hor := hit ω (Q.TwistedColumnLatticeAverage (m + 1) r' L Φ) (2 * L + lev) (test_latticeAverage Q hΦ L)
      (latticeAverage_act_eq_of_level Q (fun s' g hg' => hinvV s' g (hlev g hg')) L) (lv L)
      (by have := (hlv L).1; omega) (fun i => by have := (hlv L).2 i; omega)
    rw [eq_div_iff hκ0, ← hf ω Φ hΦ σ' hg hE W' hW L s (le_trans (le_max_right _ _) hs),
      orbitZetaIntegral_eq_mul_flickerIntegral Q hW κ s (fun g => by rw [hor g]; push_cast; ring), mul_comm]
  simp only [key]
  rw [hd, hJeq, mul_div_mul_left _ _ hd0]
  exact ht.div_const κ

end ArtinGaloisProofs.InertLatticeLimit

theorem ArtinGalois.EllipticWhittakerLocal.inertUnfoldingOfDoublingIteration_holds : ArtinGalois.EllipticWhittakerLocal.InertUnfoldingOfDoublingIteration :=
  fun _ _ _ _ _ _ _ => ArtinGaloisProofs.InertLatticeLimit.main
