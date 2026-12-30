import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.CriticalForms
import Gln.ArtinConjecture.GaloisFields.Statements.Families.CentralCharacter
import Gln.ArtinConjecture.GaloisFields.Statements.HidaComplexes.SpecializationLeviOperators
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisDeformations.CrystallineLiftingRings
import Gln.ArtinConjecture.GaloisFields.LFunctions.EulerPolynomials.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergLogarithm.SphericalConvergence
import Gln.Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Places
set_option autoImplicit false
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BracketBaseChangeFromLocalFactors

theorem summable_q (K : IntermediateField ℚ Qb) [NumberField K] {c : ℝ} (hc : 1 < c) :
    Summable fun v : RamanujanSelberg.Pl K => ((LocalCorrespondence.lf v).q : ℝ) ^ (-c) :=
  (DirichletSeriesPositivity.ideal_summable K hc).comp_injective (i := fun v : RamanujanSelberg.Pl K => v.asIdeal)
    fun _ _ h => IsDedekindDomain.HeightOneSpectrum.ext h

theorem euler_roots_bound (π : Form) : ∀ᶠ w in cofinite, ∃ a : Multiset ℂ, π.euler w = ofRoots a ∧ a.card = π.N ∧
    ∀ z ∈ a, ‖z‖ ≤ ((LocalCorrespondence.lf w).q : ℝ) ^ (1 / 2 - π.x) := by
  obtain ⟨n, P, hn, hu, hP⟩ := ArtinGaloisProofs.i0.model π.f
  let S := ArtinGaloisProofs.i0.bad π.f π.sph
  have sf : ∀ v ∉ S, ∃ a, RamanujanSelberg.Sat v π.f.φ a := fun v hv => not_not.1 fun h => hv (ArtinGaloisProofs.i0.mem_bad.2 h)
  choose! α hα eα rα using fun v (hv : v ∉ S) => hP v (sf v hv)
  have js := (RankinSelbergTheory.Main.js π.K n P S α hn hu hα).1
  refine S.finite_toSet.subset fun w hw => by_contra fun hS => hw ?_
  obtain ⟨V, hV⟩ := π.exists_isPar w
  obtain ⟨Φ, hΦ⟩ := Form.FC.exists_frob (LocalCorrespondence.lf w)
  have hs : ArtinGalois.Fam.SatAt w π.f.φ (ArtinGalois.Pair.sat π.f.φ w) :=
    ArtinSoluble.Main.LayerFamilies.satAt π.f.cusp π.sph (ArtinGaloisProofs.i0.sat_spec (sf w hS))
  obtain ⟨u, e⟩ := (ArtinGaloisProofs.EulerPolynomialBaseChange.sat_par hV _).1 hs
  set q := (LocalCorrespondence.lf w).q with hq
  let c : ℂ := (q : ℂ) ^ (-π.x : ℂ)
  refine ⟨((V.ρ Φ).charpoly.roots).map (c * ·), Polynomial.funext fun t => ?_, ?_, ?_⟩
  · refine (hV.eval_euler hΦ t).trans ?_
    have top : V.inertiaInvariantsKerMonodromy = ⊤ := eq_top_iff.2 fun y _ =>
      Form.FC.mem_inertiaInvariants_ker_monodromy₂.2 ⟨Form.FC.mem_inv.1 (u.2 ▸ trivial), by simp [u.1]⟩
    have k : (V.ρ Φ ^ 1).charpolyRev = ofRoots ((V.ρ Φ).charpoly.roots.map (· ^ 1)) :=
      Polynomial.map_id.symm.trans (ArtinSoluble.Z.charpolyRev_pow (.id ℂ) _ 1)
    simp only [pow_one, Multiset.map_id'] at k
    have d : (V.ρ Φ).charpolyRev.eval (t * c) = (1 - (t * c) • V.ρ Φ).det :=
      (RingHom.map_det (evalRingHom (t * c)) _).trans (congrArg _ (by
        ext i j; by_cases h : i = j <;> simp [h, mul_comm (t * c)]))
    refine Eq.trans ?_ (show (ofRoots (V.ρ Φ).charpoly.roots).eval (t * c) = _ by
      simp [ofRoots, eval_multiset_prod, Multiset.map_map, Function.comp_def, mul_comm t c, mul_left_comm, mul_assoc])
    rw [← k, d, ← LinearMap.det_toLin', ← LinearMap.det_conj _ (.ofTop _ top), map_sub, map_smul, Matrix.toLin'_one]
    rfl
  · rw [Multiset.card_map, ← (IsAlgClosed.splits (V.ρ Φ).charpoly).natDegree_eq_card_roots,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    rfl
  · simp only [Multiset.mem_map]
    rintro _ ⟨z, hz, rfl⟩
    rw [e Φ hΦ, ← eα w hS] at hz
    obtain ⟨i, rfl⟩ : ∃ i, α w i = z := by simpa [AutomorphicRepresentationsGL.ms] using hz
    have q0 : (0 : ℝ) < q := by exact_mod_cast (Form.FC.one_lt_q (LocalCorrespondence.lf w)).trans' zero_lt_one
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by exact_mod_cast q0), Complex.neg_re, Complex.ofReal_re,
      show (1 / 2 - π.x : ℝ) = -π.x + 1 / 2 by ring, Real.rpow_add q0, ← Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (js w hS i).le) (by positivity)

theorem norm_prod_sub_one (a : Multiset ℂ) {r : ℝ} (h : ∀ z ∈ a, ‖z‖ ≤ r) :
    ‖(a.map fun z => 1 - z).prod - 1‖ ≤ (1 + r) ^ a.card - 1 := by
  induction a using Multiset.induction with
  | empty => simp
  | cons z a ih =>
    have hz := h z (Multiset.mem_cons_self _ _)
    have ih' := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    have r0 : 0 ≤ r := (norm_nonneg _).trans hz
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    set P := (a.map fun z => 1 - z).prod
    rw [show (1 - z) * P - 1 = (1 - z) * (P - 1) + (-z) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_neg, pow_succ]
    have h1 : ‖1 - z‖ ≤ 1 + r := (norm_sub_le _ _).trans (by simp [hz])
    nlinarith [mul_le_mul h1 ih' (norm_nonneg _) (by linarith)]

theorem pow_sub_one_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : ∀ n : ℕ, (1 + r) ^ n - 1 ≤ 2 ^ n * r
  | 0 => by simpa using h0
  | n + 1 => by
    have := pow_sub_one_le h0 h1 n
    have h2 : (1 + r) ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    rw [pow_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right h2 h0]

theorem multipliable_euler (π : Form) : ∃ c : ℝ, ∀ (s : ℂ), c < s.re → ∀ A : Set (RamanujanSelberg.Pl π.K),
    Multipliable fun w : {w // w ∉ A} => ((π.euler w.1).eval (((LocalCorrespondence.lf w.1).q : ℂ) ^ (-s)))⁻¹ := by
  refine ⟨max (3 / 2 - π.x) 1, fun s hs A => ?_⟩
  have hσ : 1 < s.re - (1 / 2 - π.x) := by linarith [le_max_left (3 / 2 - π.x) 1]
  let f : RamanujanSelberg.Pl π.K → ℂ := fun w => (π.euler w).eval (((LocalCorrespondence.lf w).q : ℂ) ^ (-s))
  have hsum : Summable fun w : RamanujanSelberg.Pl π.K => ‖(f w)⁻¹ - 1‖ := by
    have hs2 := summable_q π.K hσ
    refine .of_norm_bounded_eventually (hs2.mul_left (2 * 2 ^ π.N)) ?_
    filter_upwards [euler_roots_bound π, hs2.tendsto_cofinite_zero.eventually
      (eventually_lt_nhds (show (0 : ℝ) < 1 / (2 * 2 ^ π.N) by positivity))] with w ⟨a, he, hc, hb⟩ hsmall
    set q := (LocalCorrespondence.lf w).q
    have q1 : (1 : ℝ) < q := by exact_mod_cast Form.FC.one_lt_q (LocalCorrespondence.lf w)
    set r : ℝ := (q : ℝ) ^ (-(s.re - (1 / 2 - π.x)))
    have r0 : 0 ≤ r := by positivity
    have hr : r * (2 * 2 ^ π.N) ≤ 1 := ((lt_div_iff₀ (by positivity)).1 hsmall).le
    have r1 : r ≤ 1 := by nlinarith [one_le_pow₀ (M₀ := ℝ) one_le_two (n := π.N)]
    have hd : ‖f w - 1‖ ≤ 2 ^ π.N * r := by
      have e : f w = ((a.map (· * (q : ℂ) ^ (-s))).map fun z => 1 - z).prod := by
        simp [f, he, ofRoots, eval_multiset_prod, Multiset.map_map, Function.comp_def, q]
      refine e ▸ (norm_prod_sub_one _ (r := r) ?_).trans ?_
      · simp only [Multiset.mem_map]
        rintro _ ⟨z, hz, rfl⟩
        rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by exact_mod_cast (by linarith : (0:ℝ) < q)), Complex.neg_re]
        calc ‖z‖ * (q : ℝ) ^ (-s.re) ≤ (q : ℝ) ^ (1 / 2 - π.x) * (q : ℝ) ^ (-s.re) := by
              gcongr; exact hb z hz
          _ = r := by rw [← Real.rpow_add (by linarith)]; congr 1; ring
      · rw [Multiset.card_map, hc]; exact pow_sub_one_le r0 r1 _
    have h2 : (1 / 2 : ℝ) ≤ ‖f w‖ := by
      have := norm_sub_norm_le (1 : ℂ) (f w)
      rw [norm_sub_rev] at hd
      simp only [norm_one] at this
      nlinarith
    have hne : f w ≠ 0 := norm_pos_iff.1 (by linarith)
    rw [norm_norm, show (f w)⁻¹ - 1 = (1 - f w) / f w by field_simp, norm_div, div_le_iff₀ (by linarith), norm_sub_rev]
    nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 ^ π.N * r by positivity)]
  have := multipliable_one_add_of_summable (f := fun w : {w // w ∉ A} => (f w.1)⁻¹ - 1)
    (hsum.comp_injective Subtype.val_injective)
  simpa using this

end ArtinGaloisProofs.BracketBaseChangeFromLocalFactors
