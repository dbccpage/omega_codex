import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.Section
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergSmoothing.TestFunctionAverage
import Gln.ArtinConjecture.GaloisFields.LFunctions.FlickerIntegrals.FoldingLemmas
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a5y_x1j
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.TestFunctionAverage (act_mul columnUnipotent_inv₂ continuous_columnUnipotent₆ box_cpt box_meas test_weightedAverage_inert)

theorem q_gt (x : LocalCorrespondence.LF) : (1 : ℝ) < x.q := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm x.v

theorem lev_ex {x : LocalCorrespondence.LF} {n : ℕ} {V : Set (Matrix (Fin n) (Fin n) x.K)} (hV : V ∈ 𝓝 1) :
    ∃ lev : ℕ, ∀ g : Matrix (Fin n) (Fin n) x.K,
      (∀ i j, ‖g i j - (1 : Matrix (Fin n) (Fin n) x.K) i j‖ ≤ (x.q : ℝ) ^ (-(lev : ℤ))) → g ∈ V := by
  by_contra h
  push Not at h
  choose g hg hgV using h
  have ht : Tendsto g atTop (𝓝 1) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun l => hg l i j) ?_)
    simp only [_root_.zpow_neg, zpow_natCast]
    exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (q_gt x))
  obtain ⟨l, hl⟩ := (ht.eventually hV).exists
  exact hgV l hl

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)

theorem nUp_bd {n r c : ℕ} {R : ℝ} (hR : 1 ≤ R) {z : Fin r → Q.x.K} (hz : ∀ i, ‖z i‖ ≤ R) (i j : Fin n) :
    ‖Q.nUp n r c z i j‖ ≤ R := by
  have h0 : (0 : ℝ) ≤ R := le_trans zero_le_one hR
  simp only [QL.nUp, Matrix.of_apply]
  split_ifs
  · simpa using hR
  · exact hz _
  · simpa using h0

theorem latticeAverage_act_eq_of_level {n r' lev : ℕ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ}
    (hinv : ∀ (s g : Matrix (Fin n) (Fin n) Q.x.K), (∀ i j, ‖g i j - (1 : Matrix (Fin n) (Fin n) Q.x.K) i j‖ ≤
        (Q.x.q : ℝ) ^ (-(lev : ℤ))) → Φ (Q.act s g) = Φ s) (L : ℕ) :
    ∀ (s g : Matrix (Fin n) (Fin n) Q.x.K), (∀ i j, ‖g i j - (1 : Matrix (Fin n) (Fin n) Q.x.K) i j‖ ≤
        (Q.x.q : ℝ) ^ (-((2 * L + lev : ℕ) : ℤ))) → Q.TwistedColumnLatticeAverage n r' L Φ (Q.act s g) = Q.TwistedColumnLatticeAverage n r' L Φ s := by
  intro s g hg
  refine setIntegral_congr_fun (box_meas (r' + 1) _) fun z hz => ?_
  congr 1
  set N : (Fin (r' + 1) → Q.x.K) → Matrix (Fin n) (Fin n) Q.x.K := Q.nUp n (r' + 1) (r' + 1) with hN'
  have hi := columnUnipotent_inv₂ le_rfl N (fun _ _ _ => rfl) z
  rw [act_mul, show g * N z = N z * (N (-z) * g * N z) by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hi.2.1, Matrix.one_mul], ← act_mul]
  refine hinv _ _ fun i j => ?_
  have e : N (-z) * g * N z - 1 = N (-z) * (g - 1) * N z := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hi.2.2]
  rw [← Matrix.sub_apply, e, Matrix.mul_apply]
  have hq0 : (0 : ℝ) < Q.x.q := zero_lt_one.trans (q_gt Q.x)
  have hR : 1 ≤ (Q.x.q : ℝ) ^ L := one_le_pow₀ (q_gt Q.x).le
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (zpow_nonneg hq0.le _) fun l _ => ?_
  rw [norm_mul]
  have h2 : ‖(N (-z) * (g - 1)) i l‖ ≤ (Q.x.q : ℝ) ^ L * (Q.x.q : ℝ) ^ (-((2 * L + lev : ℕ) : ℤ)) := by
    rw [Matrix.mul_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun t _ => ?_
    rw [norm_mul]
    exact mul_le_mul (nUp_bd Q hR (fun q => by simpa using hz q) i t) (by simpa using hg t l) (norm_nonneg _)
      (by positivity)
  refine (mul_le_mul h2 (nUp_bd Q hR hz l j) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [← zpow_natCast, ← zpow_add₀ hq0.ne', ← zpow_add₀ hq0.ne']
  congr 1
  push_cast
  ring

theorem test_latticeAverage {n r' : ℕ} {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) (L : ℕ) :
    Q.Test ω (Q.TwistedColumnLatticeAverage n r' L Φ) :=
  test_weightedAverage_inert Q le_rfl hΦ (box_cpt (r' + 1) _) (box_meas (r' + 1) _) (fun z => (Q.Dx.ψ (-(z (Fin.last r'))) : ℂ)) _

theorem orbitZetaIntegral_eq_mul_flickerIntegral {n r : ℕ} {Φ Ψ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} {σ : LocalCorrespondence.Irr Q.x r} {W' : Q.x.G r → ℂ}
    (hW : W' ∈ σ.Wh Q.Dx.ψ⁻¹) (κ : ℂ) (s : ℂ)
    (h : ∀ g : Q.x.G r, Q.OrbitalIntegral₂ n r Φ g.val = κ * Q.absDetPow g (((n : ℂ) - r - 1) / 2) *
      ∫ b : Tri r → Q.y.K, Q.InertPartialOrbitalIntegral n r Ψ (Q.unipotentQuotientRepresentative b * g.val) (Q.eLast r) * conj (Q.inertBaseUnipotentCharacter b)
        ∂Measure.pi fun _ => Q.Dy.dx) :
    Q.OrbitalZetaIntegral n r Φ W' s = κ * Q.InertUnfoldedZetaIntegral n r Ψ W' s := by
  unfold QL.OrbitalZetaIntegral QL.InertUnfoldedZetaIntegral
  rw [← ArtinGaloisProofs.FlickerIntegralFold.iwasawaIntegral_const_mul₂]
  congr 1
  funext g
  have hd : ((‖g.val.det‖ : ℝ) : ℂ) ≠ 0 := by
    simpa using Matrix.GeneralLinearGroup.det_ne_zero g
  have e : Q.absDetPow g s = Q.absDetPow g (((n : ℂ) - r - 1) / 2) * Q.absDetPow g (s - ((n : ℂ) - r - 1) / 2) := by
    simp only [QL.absDetPow]
    rw [← Complex.cpow_add _ _ hd]
    congr 1
    ring
  have eb : ∀ b : Tri r → Q.y.K,
      LocalCorrespondence.ev (fun a' : Q.x.G r => Q.InertPartialOrbitalIntegral n r Ψ a'.val (Q.eLast r) * W' a' * Q.absDetPow a' s) (Q.unipotentQuotientRepresentative b * g.val) =
      Q.InertPartialOrbitalIntegral n r Ψ (Q.unipotentQuotientRepresentative b * g.val) (Q.eLast r) * conj (Q.inertBaseUnipotentCharacter b) * (W' g * Q.absDetPow g s) := by
    intro b
    rw [← ArtinGaloisProofs.FlickerIntegralFold.unipotentGeneralLinear_val, ← Units.val_mul, ArtinGaloisProofs.FlickerIntegralFold.ev_val, ArtinGaloisProofs.FlickerIntegralFold.apply_unipotentGeneralLinear_mul_of_mem_Wh Q hW,
      ArtinGaloisProofs.FlickerIntegralFold.absDet_unipotentGeneralLinear_mul]
    ring
  simp only [eb, integral_mul_const]
  rw [h, e]
  ring

theorem main (h1 : InertOrbitalIteration (F := F) (k := k)) (h2 : InertZetaUnfolding (F := F) (k := k)) (h3 : InertLatticeAverageFubini (F := F) (k := k)) :
    InertOrbitalUnfoldingLatticeGrowth (F := F) (k := k) := by
  intro G m r' hodd hr Q a εf rr lam hL hLam hx hy
  obtain ⟨c, j, M, hu⟩ := h2 G m r' hodd hr Q a εf rr lam hL hLam hx hy
  obtain ⟨M', hf⟩ := h3 G m r' hr Q hx hy
  obtain ⟨c', j', L₀, hit⟩ := h1 G m r' hr Q a εf rr lam hL hLam hx hy
  refine ⟨![c 0 * c', c 1, c 2], j + j', max M M', ?_⟩
  intro ω Φ hΦ σ' ωP hg hE hcc V _ _ _ _ W' hW _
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

end ArtinGaloisProofs.a5y_x1j

theorem ArtinGalois.EllipticWhittakerLocal.inertOrbitalUnfoldingOfParts_holds : ArtinGalois.EllipticWhittakerLocal.InertOrbitalUnfoldingOfParts :=
  fun _ _ _ _ _ _ _ => ArtinGaloisProofs.a5y_x1j.main
