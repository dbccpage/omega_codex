import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.SenOperatorTilt.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLatticeBound.RootsOfUnity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.TateLatticeBound.Approximation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.GaloisAutomorphisms.FiniteExtensionAutomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.SpectralNorms.AxLemma
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTower.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.TotallyRamified.Approximation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.TotallyRamified.SpectralNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLeafTheorem.GaloisPreliminaries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.ResidueField.FiniteResidues

namespace AbsoluteGrothendieck.SenDataFromTilt.CyclotomicKernelFixedField₂

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def teichmullerSetCp : Set ℂ_[p] :=
  {c | c = 0 ∨ ∃ a ∈ padicPrimeToPRootsOfUnity p, c = algebraMap (PadicAlgCl p) ℂ_[p] a}

variable {p}

theorem teichmuller_mem_completedMaxUnramified {c : ℂ_[p]} (hc : c ∈ teichmullerSetCp p) : c ∈ completedMaxUnramified p := by
  rcases hc with rfl | ⟨a, ha, rfl⟩
  · exact zero_mem _
  · exact AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Res.maxUnramifiedImage_le p (Subfield.mem_map.2
      ⟨a, IntermediateField.subset_adjoin ℚ_[p] (padicPrimeToPRootsOfUnity p) ha, rfl⟩)

theorem teichmullerSetCp_norm {c : ℂ_[p]} (hc : c ∈ teichmullerSetCp p) : ‖c‖ ≤ 1 := by
  rcases hc with rfl | ⟨a, ha, rfl⟩
  · simp
  · rw [← PadicComplex.coe_eq, PadicComplex.norm_extends, AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.K0.norm_eq_one_of_mem_primeToPRootsOfUnity₂ ha]

theorem teichmullerSetCp_root {c : ℂ_[p]} (hc : c ∈ teichmullerSetCp p) (hc0 : c ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ ¬ p ∣ N ∧ c ^ N = 1 := by
  rcases hc with rfl | ⟨a, ⟨N, hN, hpN, haN⟩, rfl⟩
  · exact absurd rfl hc0
  · exact ⟨N, hN, hpN, by rw [← map_pow, haN, map_one]⟩

theorem exists_norm_eq_zpow_of_mem_completedMaxUnramified (x : ℂ_[p]) (hx : x ∈ completedMaxUnramified p) (hx0 : x ≠ 0) :
    ∃ n : ℤ, ‖x‖ = (p : ℝ) ^ n := by
  have h := (AbsoluteGrothendieck.PadicGaloisTowers.Top.unramifiedDiscreteProps_holds p).K0_discrete
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  obtain ⟨y, hyS, hxy⟩ := Metric.mem_closure_iff.1 hx ‖x‖ hxpos
  obtain ⟨a, ha, rfl⟩ := Subfield.mem_map.1 hyS
  have hyx : ‖((algebraMap (PadicAlgCl p) ℂ_[p]) a)‖ = ‖x‖ := by
    have hd : ‖(algebraMap (PadicAlgCl p) ℂ_[p]) a - x‖ < ‖x‖ := by
      rw [← dist_eq_norm, dist_comm]; exact hxy
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hd.ne'
    rw [add_sub_cancel, max_eq_left hd.le] at this
    exact this
  have hnorm : ‖((algebraMap (PadicAlgCl p) ℂ_[p]) a)‖ = ‖a‖ := by
    rw [← PadicComplex.coe_eq]; exact PadicComplex.norm_extends p a
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, map_zero, norm_zero] at hyx
    exact hxpos.ne hyx
  obtain ⟨n, hn⟩ := h a ha ha0
  exact ⟨n, by rw [← hyx, hnorm, hn]⟩

theorem norm_pow_totient_le_of_mem_cyclotomicLayer (m : ℕ) (hm : 1 ≤ m) (ζ : ℂ_[p]) (hζ : IsPrimitiveRoot ζ (p ^ m))
    (z : ℂ_[p]) (hz : z ∈ AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.cyclotomicLayer p ζ) (hz1 : ‖z‖ < 1) :
    ‖z‖ ^ Nat.totient (p ^ m) ≤ (p : ℝ)⁻¹ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have htot : 0 < Nat.totient (p ^ m) := Nat.totient_pos.2 (pow_pos (Fact.out : p.Prime).pos _)
  by_cases hz0 : z = 0
  · rw [hz0, norm_zero, zero_pow htot.ne']; positivity
  obtain ⟨hfd, hrk⟩ := (AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.cyclotomicTowerProperties_holds p).2.1 m hm ζ hζ
  obtain ⟨x, hxK, hx0, hxz⟩ := AbsoluteGrothendieck.PadicGaloisTowers.TotallyRamified₂.normPowFinrankMemValueGroup_holds _ hfd z hz hz0
  rw [hrk] at hxz
  obtain ⟨n, hn⟩ := exists_norm_eq_zpow_of_mem_completedMaxUnramified x hxK hx0
  rw [hxz, hn]
  have hlt : (p : ℝ) ^ n < 1 := by
    rw [← hn, ← hxz]; exact pow_lt_one₀ (norm_nonneg _) hz1 htot.ne'
  have hn1 : n ≤ -1 := by
    by_contra hc
    have : 0 ≤ n := by omega
    exact absurd hlt (not_lt.2 (one_le_zpow₀ hp1.le this))
  calc (p : ℝ) ^ n ≤ (p : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ hp1.le hn1
    _ = (p : ℝ)⁻¹ := zpow_neg_one _

theorem exists_teichmullerSetCp_norm_sub_lt_one (E : IntermediateField (completedMaxUnramified p) ℂ_[p]) (hE : FiniteDimensional (completedMaxUnramified p) E)
    (z : ℂ_[p]) (hz : z ∈ E) (hz1 : ‖z‖ ≤ 1) : ∃ c ∈ teichmullerSetCp p, ‖z - c‖ < 1 := by
  obtain ⟨x, hxK, hzx⟩ := AbsoluteGrothendieck.PadicGaloisTowers.TotallyRamified₂.residueFieldApproximation_holds (p := p) E hE z hz hz1
  obtain ⟨b, hbS, hxb⟩ := AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Res.exists_maxUnramifiedImage_norm_sub_lt_one x hxK
  obtain ⟨a, -, rfl⟩ := Subfield.mem_map.1 hbS
  have hx1 : ‖x‖ ≤ 1 := by
    have h1 := IsUltrametricDist.norm_add_le_max z (x - z)
    rw [add_sub_cancel] at h1
    exact h1.trans (max_le hz1 (by rw [norm_sub_rev]; exact hzx.le))
  have hna : ‖algebraMap (PadicAlgCl p) ℂ_[p] a‖ = ‖a‖ := by
    rw [← PadicComplex.coe_eq]; exact PadicComplex.norm_extends p a
  have ha1 : ‖a‖ ≤ 1 := by
    rw [← hna]
    have h1 := IsUltrametricDist.norm_add_le_max x (algebraMap (PadicAlgCl p) ℂ_[p] a - x)
    rw [add_sub_cancel] at h1
    exact h1.trans (max_le hx1 (by rw [norm_sub_rev]; exact hxb.le))
  have key : ∃ c ∈ teichmullerSetCp p, ‖algebraMap (PadicAlgCl p) ℂ_[p] a - c‖ < 1 := by
    rcases ha1.lt_or_eq with hlt | heq
    · exact ⟨0, Or.inl rfl, by rw [sub_zero, hna]; exact hlt⟩
    obtain ⟨m, hm, hpm, hzm⟩ := AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Res.residuesInFiniteFields_holds (p := p) a heq
    have : NeZero (m : PadicAlgCl p) := ⟨Nat.cast_ne_zero.2 hm.ne'⟩
    obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) m
    have hprod := Polynomial.X_pow_sub_one_eq_prod hm hω
    have hev : a ^ m - 1 = ∏ b ∈ Polynomial.nthRootsFinset m (1 : PadicAlgCl p), (a - b) := by
      have := congrArg (Polynomial.eval a) hprod
      simpa [Polynomial.eval_prod] using this
    by_contra hno
    have hall : ∀ b ∈ Polynomial.nthRootsFinset m (1 : PadicAlgCl p), 1 ≤ ‖a - b‖ := by
      intro b hb
      have hbm : b ^ m = 1 := (Polynomial.mem_nthRootsFinset hm 1).1 hb
      by_contra h
      refine hno ⟨algebraMap (PadicAlgCl p) ℂ_[p] b, Or.inr ⟨b, ⟨m, hm, hpm, hbm⟩, rfl⟩, ?_⟩
      rw [← map_sub, ← PadicComplex.coe_eq, PadicComplex.norm_extends]
      exact not_le.1 h
    have h2 : 1 ≤ ‖a ^ m - 1‖ := by
      rw [hev, norm_prod]
      calc (1 : ℝ) = ∏ b ∈ Polynomial.nthRootsFinset m (1 : PadicAlgCl p), (1 : ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) hall
    linarith
  obtain ⟨c, hcT, hac⟩ := key
  refine ⟨c, hcT, ?_⟩
  have e : z - c = (z - x) + ((x - algebraMap (PadicAlgCl p) ℂ_[p] a) +
      (algebraMap (PadicAlgCl p) ℂ_[p] a - c)) := by ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hzx ?_)
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hxb hac)

theorem exists_teichmuller_digits_norm_sub_sum_le (m : ℕ) (hm : 1 ≤ m) (ζ : ℂ_[p]) (hζ : IsPrimitiveRoot ζ (p ^ m))
    (z : ℂ_[p]) (hz : z ∈ AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.cyclotomicLayer p ζ) (hz1 : ‖z‖ ≤ 1) (k : ℕ) :
    ∃ c : ℕ → ℂ_[p], (∀ i, c i ∈ teichmullerSetCp p) ∧
      ‖z - ∑ i ∈ Finset.range k, c i * (ζ - 1) ^ i‖ ≤ ‖ζ - 1‖ ^ k := by
  set K := AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.cyclotomicLayer p ζ with hK
  obtain ⟨hfd, -⟩ := (AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.cyclotomicTowerProperties_holds p).2.1 m hm ζ hζ
  have hnorm := (AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.cyclotomicTowerProperties_holds p).1 m hm ζ hζ
  have htot : 0 < Nat.totient (p ^ m) := Nat.totient_pos.2 (pow_pos (Fact.out : p.Prime).pos _)
  have hπ0 : 0 < ‖ζ - 1‖ := by
    by_contra h
    have h0 : ‖ζ - 1‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [h0, zero_pow htot.ne'] at hnorm
    have : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)
    linarith
  have hζK : ζ ∈ K := IntermediateField.mem_adjoin_simple_self _ ζ
  have hπK : ζ - 1 ∈ K := sub_mem hζK (one_mem _)
  have hcK : ∀ c ∈ teichmullerSetCp p, c ∈ K := fun c hc =>
    IntermediateField.algebraMap_mem K (⟨c, teichmuller_mem_completedMaxUnramified hc⟩ : completedMaxUnramified p)
  induction k with
  | zero => exact ⟨fun _ => 0, fun _ => Or.inl rfl, by simpa using hz1⟩
  | succ k ih =>
    obtain ⟨c, hcT, hck⟩ := ih
    set S := ∑ i ∈ Finset.range k, c i * (ζ - 1) ^ i with hS
    have hSK : S ∈ K := sum_mem fun i _ => mul_mem (hcK _ (hcT i)) (pow_mem hπK i)
    have hpk : 0 < ‖ζ - 1‖ ^ k := pow_pos hπ0 k
    set w := (z - S) / (ζ - 1) ^ k with hw
    have hwK : w ∈ K := div_mem (sub_mem hz hSK) (pow_mem hπK k)
    have hw1 : ‖w‖ ≤ 1 := by
      rw [hw, norm_div, norm_pow, div_le_one hpk]; exact hck
    obtain ⟨d, hdT, hwd⟩ := exists_teichmullerSetCp_norm_sub_lt_one K hfd w hwK hw1
    have hwdK : w - d ∈ K := sub_mem hwK (hcK d hdT)
    have hsmall : ‖w - d‖ ≤ ‖ζ - 1‖ := by
      have h1 := norm_pow_totient_le_of_mem_cyclotomicLayer m hm ζ hζ (w - d) hwdK hwd
      rw [← hnorm] at h1
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) htot.ne').1 h1
    refine ⟨Function.update c k d, fun i => ?_, ?_⟩
    · by_cases hi : i = k
      · subst hi; simp [hdT]
      · simp [Function.update_of_ne hi, hcT i]
    · rw [Finset.sum_range_succ, Function.update_self]
      have hsum : ∑ i ∈ Finset.range k, Function.update c k d i * (ζ - 1) ^ i = S := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (Finset.mem_range.1 hi).ne]
      rw [hsum]
      have hpk0 : (ζ - 1) ^ k ≠ 0 := pow_ne_zero _ (norm_pos_iff.1 hπ0)
      have e : z - (S + d * (ζ - 1) ^ k) = (ζ - 1) ^ k * (w - d) := by
        rw [hw, mul_sub, mul_div_cancel₀ _ hpk0]; ring
      rw [e, norm_mul, norm_pow, pow_succ]
      exact mul_le_mul_of_nonneg_left hsmall hpk.le

theorem exists_level_norm_smul_sub_le (y : ℂ_[p]) (hy : isFixedBySubgroup p (cyclotomicCharKer p) y) (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, ∀ σ : padicInertiaSubgroup p, ‖((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ)) →
      ‖σ • y - y‖ ≤ ε := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  by_contra hcon
  push Not at hcon
  let t : ℕ → Set (padicInertiaSubgroup p) := fun m =>
    {σ | ‖((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ)) ∧ ε ≤ ‖σ • y - y‖}
  have hc1 : Continuous fun σ : padicInertiaSubgroup p => ‖((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ :=
    (inertiaCyclotomicChar_cont.sub continuous_const).norm
  have hc2 : Continuous fun σ : padicInertiaSubgroup p => ‖σ • y - y‖ :=
    ((sub_orbit_cont (padicInertiaSubgroup p) y).sub continuous_const).norm
  have hcl : ∀ m, IsClosed (t m) := fun m =>
    (isClosed_le hc1 continuous_const).inter (isClosed_le continuous_const hc2)
  have hdec : ∀ m, t (m + 1) ⊆ t m := by
    intro m σ ⟨h1, h2⟩
    refine ⟨h1.trans (zpow_le_zpow_right₀ hp1.le (by push_cast; omega)), h2⟩
  have hne : ∀ m, (t m).Nonempty := fun m => by
    obtain ⟨σ, h1, h2⟩ := hcon m
    exact ⟨σ, h1, h2.le⟩
  obtain ⟨σ, hσ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t hdec hne
    (hcl 0).isCompact hcl
  rw [Set.mem_iInter] at hσ
  have h0 : ‖((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ = 0 := by
    by_contra hne0
    have hpos : 0 < ‖((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne0)
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hpos (inv_lt_one_of_one_lt₀ hp1)
    have := (hσ m).1
    rw [zpow_neg, zpow_natCast, ← inv_pow] at this
    linarith
  have hchi : inertiaCyclotomicChar p σ = 1 := Units.ext (sub_eq_zero.1 (norm_eq_zero.1 h0))
  have hfix := hy σ (MonoidHom.mem_ker.2 hchi)
  have h3 : ‖σ • y - y‖ = 0 := by rw [norm_eq_zero, sub_eq_zero]; exact hfix
  exact absurd ((hσ 0).2.trans_eq h3) (not_le.2 hε)

theorem ax_exists_cyclotomic_approx_of_fixed (ζ : ℕ → ℂ_[p]) (hζ : ∀ m, 1 ≤ m → IsPrimitiveRoot (ζ m) (p ^ m))
    (y : ℂ_[p]) (hy : isFixedBySubgroup p (cyclotomicCharKer p) y) (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ z ∈ AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.cyclotomicLayer p (ζ m), ‖y - z‖ ≤ ε := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  obtain ⟨m0, hm0⟩ := exists_level_norm_smul_sub_le y hy (ε / (p : ℝ) ^ 2) (div_pos hε hp2)
  refine ⟨m0 + 1, by omega, ?_⟩
  obtain ⟨hfd, -⟩ := (AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.cyclotomicTowerProperties_holds p).2.1 (m0 + 1) (by omega) (ζ (m0 + 1))
    (hζ _ (by omega))
  obtain ⟨x, hxK, hx⟩ := AbsoluteGrothendieck.PadicGaloisTowers.TateBoundApproximation.axApproximationFiniteExtension_holds p (AbsoluteGrothendieck.PadicGaloisTowers.Gal.conjugateInducedByInertia_holds p)
    (AbsoluteGrothendieck.PadicGaloisTowers.SpectralNorms.axLemmaMinpolyRoots_holds p) _ hfd y (ε / (p : ℝ) ^ 2) (div_pos hε hp2) (by
      intro σ hσ
      have hfz : σ • ζ (m0 + 1) = ζ (m0 + 1) :=
        hσ _ (IntermediateField.mem_adjoin_simple_self _ _)
      have hb := (AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup.fixesRootOfUnityIff_holds (p := p) (m0 + 1) (ζ (m0 + 1)) (hζ _ (by omega)) σ).1 hfz
      exact hm0 σ (hb.trans (zpow_le_zpow_right₀ hp1.le (by push_cast; omega))))
  refine ⟨x, hxK, ?_⟩
  rw [mul_div_cancel₀ _ hp2.ne'] at hx
  exact hx

theorem exists_teichmuller_cyclotomic_approx_mod_prime (ζ : ℕ → ℂ_[p]) (hζ : ∀ m, 1 ≤ m → IsPrimitiveRoot (ζ m) (p ^ m))
    (y : ℂ_[p]) (hy : isFixedBySubgroup p (cyclotomicCharKer p) y) (hy1 : ‖y‖ ≤ 1) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ c : ℕ → ℂ_[p], (∀ i, c i ∈ teichmullerSetCp p) ∧
      ‖y - ∑ i ∈ Finset.range (Nat.totient (p ^ m)), c i * (ζ m - 1) ^ i‖ ≤ (p : ℝ)⁻¹ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpi : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  obtain ⟨m, hm, z, hzK, hyz⟩ := ax_exists_cyclotomic_approx_of_fixed ζ hζ y hy (p : ℝ)⁻¹ (inv_pos.2 hp0)
  have hz1 : ‖z‖ ≤ 1 := by
    have h1 := IsUltrametricDist.norm_add_le_max y (z - y)
    rw [add_sub_cancel] at h1
    exact h1.trans (max_le hy1 (by rw [norm_sub_rev]; exact hyz.trans hpi))
  obtain ⟨c, hcT, hc⟩ := exists_teichmuller_digits_norm_sub_sum_le m hm (ζ m) (hζ m hm) z hzK hz1 (Nat.totient (p ^ m))
  rw [(AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.cyclotomicTowerProperties_holds p).1 m hm (ζ m) (hζ m hm)] at hc
  refine ⟨m, hm, c, hcT, ?_⟩
  have e : y - ∑ i ∈ Finset.range (Nat.totient (p ^ m)), c i * (ζ m - 1) ^ i =
      (y - z) + (z - ∑ i ∈ Finset.range (Nat.totient (p ^ m)), c i * (ζ m - 1) ^ i) := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hyz hc)

end

end AbsoluteGrothendieck.SenDataFromTilt.CyclotomicKernelFixedField₂
