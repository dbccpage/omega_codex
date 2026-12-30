import Gln.Functoriality.SmallRank.LFunctions.Unfolding.FourierExpansion
import Gln.Functoriality.SmallRank.LFunctions.Unfolding.EulerProduct
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E6
open AdelicSymplecticBasics AbstractUnfolding AdelicThetaCover E4
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
variable {κ : ℝ} {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n}
  {C : SemilocalMetaplecticCovers ψ n} {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)}
  {f : AdelicMetaplecticGroup C M → ℂ} {ΦR : C.S} {Φ : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1}
def IwasawaHeightCpow (s : ℂ) (g : GA F S0 n) : ℂ := (AdelicIwasawaHeight g : ℂ) ^ s
theorem Hs_ne (s : ℂ) (g : GA F S0 n) : IwasawaHeightCpow s g ≠ 0 := by simp [IwasawaHeightCpow, (adelicHeight_pos g).ne']
theorem Hs_cont (s : ℂ) : Continuous (IwasawaHeightCpow s : GA F S0 n → ℂ) :=
  (Complex.continuous_ofReal.comp continuous_adelicHeight).cpow continuous_const fun g =>
    Complex.ofReal_mem_slitPlane.2 (adelicHeight_pos g)
theorem adelicHeight_siegelRadical_mul {u : GA F S0 n} (hu : u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) (g) : AdelicIwasawaHeight (u * g) = AdelicIwasawaHeight g := by
  simpa [adelicSiegelLevi_one, abDet_one] using adelicHeight_siegelParabolic_mul 1 hu g
theorem adelicHeight_mA_mul_of_abDet_eq_one {a : AdelicGL F S0 (Fin n)} (ha : abDet a = 1) (g) : AdelicIwasawaHeight (mA a * g) = AdelicIwasawaHeight g := by
  simpa [ha] using adelicHeight_siegelParabolic_mul a (one_mem _) g
theorem adelicHeight_rational_levi_mul (a : GL (Fin n) F) (g : GA F S0 n) : AdelicIwasawaHeight (ιG S0 (mS a) * g) = AdelicIwasawaHeight g := by
  rw [← mA_ratGL_eq_siegelLevi, adelicHeight_mA_mul_of_abDet_eq_one (adelicAbsDet_rationalGL a)]
theorem adelicIwasawaHeight_borelRadical_mul {x : GA F S0 n} (hx : x ∈ adelicUnipotentRadicalSp S0 (wtB n)) (g) : AdelicIwasawaHeight (x * g) = AdelicIwasawaHeight g := by
  obtain ⟨a, ha, u, hu, rfl⟩ := exists_borelRadical_decomposition hx
  rw [mul_assoc, adelicHeight_mA_mul_of_abDet_eq_one (mem_normOneAdelicGL_iff.1 (adelicRadicalGL_le_normOne _ ha)), adelicHeight_siegelRadical_mul hu]
theorem theta_eis (hε : IsEps C M ε) (hΦ : IsPureSchwartzTensor Φ) (h : Gen f) (Rp : Set (Sp n F)) (s : ℂ) (g) :
    theta C M ΦR Φ (liftH C M g) * eis C M ε Rp (fl C M s f) (liftH C M g) =
      ∑' γ : Rp, IwasawaHeightCpow s (ιG S0 γ.1 * g) * ∑' y, T1 f ΦR Φ y (ιG S0 γ.1 * g) := by
  rw [eis, ← tsum_mul_left]
  refine tsum_congr fun γ => ?_
  have e : prH C M (liftH C M (ιG S0 γ.1) * liftH C M g) = ιG S0 γ.1 * g := by
    rw [metaplecticProjection_mul, metaplecticProjection_lift, metaplecticProjection_lift]
  simp only [T1_eq hΦ h e, tsum_mul_right]
  rw [eisT, fl, e, ← mul_assoc, mul_comm _ (ε _),
    ← (hε _ (by rw [metaplecticProjection_lift]; exact mem_ΓG.2 ⟨_, rfl⟩)).2 ΦR Φ _ hΦ, theta, IwasawaHeightCpow]
  ring
theorem int_add {X : Type} [MeasurableSpace X] {μ : Measure X} {a b : X → ℂ} (ha : Integrable a μ)
    (h0 : ∫ x, a x ∂μ = 0) : ∫ x, a x + b x ∂μ = ∫ x, b x ∂μ := by
  by_cases hb : Integrable b μ
  · rw [integral_add ha hb, h0, zero_add]
  · rw [integral_undef hb, integral_undef fun h => hb ((h.sub ha).congr (.of_forall fun x => by simp))]
def mQ : GL (Fin n) F →* GA F S0 n := MonoidHom.mk' (fun a => ιG S0 (mS a)) fun a b => by rw [siegelLevi_mul, ιG_mul]
theorem zero_part (hn : 1 ≤ n) (J : InMeas m) (I : InputsEis ψ m σ0 ℒ M C l ε) (hθ : StTheta ψ M C)
    (hΦ : IsPureSchwartzTensor Φ) (hρ : l.Cusp ρ) (h : Sec C M ρ false f)
    (hB : ∃ B, ∀ x, ‖f x‖ ≤ B * AdelicIwasawaHeight (prH C M x) ^ (((n : ℝ) + 1) / 2)) (hc : Continuous (T1 f ΦR Φ 0))
    {φ : GA F S0 n → ℂ} (hφ : φ ∈ C2 (ΓG S0 n) (𝒩G S0 n) m.μ m.D)
    (hd : ∀ N : ℕ, ∃ B, ∀ g, ∃ γ, ‖φ g‖ * (1 + htA (ιG S0 γ * g)) ^ N ≤ B) {Rp} (hR : IsRepsP Rp) {s : ℂ}
    (hs : (n : ℝ) / 2 < s.re) :
    (∀ g, Summable fun γ : Rp => IwasawaHeightCpow s (ιG S0 γ.1 * g) * T1 f ΦR Φ 0 (ιG S0 γ.1 * g)) ∧
    Integrable (fun g => (∑' γ : Rp, IwasawaHeightCpow s (ιG S0 γ.1 * g) * T1 f ΦR Φ 0 (ιG S0 γ.1 * g)) * φ g)
      (m.μ.restrict m.D) ∧
    ∫ g in m.D, (∑' γ : Rp, IwasawaHeightCpow s (ιG S0 γ.1 * g) * T1 f ΦR Φ 0 (ιG S0 γ.1 * g)) * φ g ∂m.μ = 0 := by
  have : NeZero n := ⟨by omega⟩
  have := m.haar
  obtain ⟨ν, E, q⟩ := I.qU
  have := q.1
  have := q.isRight
  have := haar_inv_of_right ν
  obtain ⟨B, hB⟩ := hB
  obtain ⟨B', r, hB'⟩ := (hθ ΦR Φ hΦ).1
  obtain ⟨B0, hB0⟩ := hd 0
  have hb : ∀ g, ‖φ g‖ ≤ B0 := fun g => by obtain ⟨γ, h⟩ := hB0 g; simpa using h
  have hT : ∀ g, ‖IwasawaHeightCpow s g * T1 f ΦR Φ 0 g‖ ≤ |B'| * |B| * AdelicIwasawaHeight g ^ (s.re + 1 / 2 + ((n : ℝ) + 1) / 2) := fun g => by
    have p := adelicHeight_pos g
    have a := (hB' (liftH C M g)).2
    have b := hB (liftH C M g)
    rw [metaplecticProjection_lift] at a b
    rw [norm_mul, IwasawaHeightCpow, Complex.norm_cpow_eq_rpow_re_of_pos p, T1, norm_mul, Real.rpow_add p, Real.rpow_add p]
    calc _ ≤ AdelicIwasawaHeight g ^ s.re * ((|B'| * AdelicIwasawaHeight g ^ (1 / 2 : ℝ)) * (|B| * AdelicIwasawaHeight g ^ (((n : ℝ) + 1) / 2))) := by
          gcongr
          · exact a.trans (by gcongr; exact le_abs_self _)
          · exact b.trans (by gcongr; exact le_abs_self _)
      _ = _ := by ring
  obtain ⟨h1, K, hK, h2⟩ := zero_bd I.god hR (by linarith) (fun g => (adelicHeight_pos g).le)
    (fun a b g => by rw [ιG_mul, mul_assoc, adelicHeight_rational_levi_mul, adelicHeight_siegelRadical_mul (rationalEmbedding_mem_adelicUnipotentRadicalSp.2 (mem_siegelRadical_iff.2 ⟨_, rfl⟩))]) hT hd
  refine ⟨h1, zero_term (μ := m.μ) (T := fun g => IwasawaHeightCpow s g * T1 f ΦR Φ 0 g) (r := fun γ : Rp => ιG S0 γ.1) mQ m.fd q.2.1
    q.2.2.1 (representatives_siegelRadical hR) (fun j u hu => ?_) ((Hs_cont s).mul hc).measurable (fun u hu g => ?_) (fun j g => ?_)
    hφ.1.measurable (C := B0) hb hφ.2.1
    (hφ.2.2.2 _ ⟨n, hn, le_rfl, rfl⟩ ν E q) ?_⟩
  · have := mA_conj_mem_siegelRadical (rationalToAdelicGL₃ j) hu
    rwa [mA_ratGL_eq_siegelLevi] at this
  · rw [T1_U hΦ h hu, IwasawaHeightCpow, adelicHeight_siegelRadical_mul hu, IwasawaHeightCpow]
  · exact congrArg₂ (· * ·) (congrArg (fun r : ℝ => (r : ℂ) ^ s) (adelicHeight_rational_levi_mul j g))
      ((T1_m hn hΦ hρ h j 0 g).trans (by rw [zero_vecMul]))
  · refine ne_top_of_le_ne_top ?_ (lintegral_mono h2)
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top hK J.2.2.1.ne
theorem pairing_eisenstein_unfolding (hn : 1 ≤ n) (J : InMeas m) (I : InputsEis ψ m σ0 ℒ M C l ε) (hθ : StTheta ψ M C)
    (hΦ : IsPureSchwartzTensor Φ) (hρ : l.Cusp ρ) (h : Sec C M ρ false f)
    (hK : ∀ k, prH C M k ∈ AdelicMaximalCompactSp S0 n → IsSmoothKFiniteGL (Psi f k))
    (hB : ∃ B, ∀ x, ‖f x‖ ≤ B * AdelicIwasawaHeight (prH C M x) ^ (((n : ℝ) + 1) / 2)) (hc : ∀ y, Continuous (T1 f ΦR Φ y))
    {φ : GA F S0 n → ℂ} (hφ : φ ∈ C2 (ΓG S0 n) (𝒩G S0 n) m.μ m.D)
    (hd : ∀ N : ℕ, ∃ B, ∀ g, ∃ γ, ‖φ g‖ * (1 + htA (ιG S0 γ * g)) ^ N ≤ B) {Rp} (hR : IsRepsP Rp) {s : ℂ}
    (hs : (n : ℝ) / 2 < s.re) {β : GA F S0 n → ℂ} (hβ : Measurable β) {c : ℂ} (hc0 : c ≠ 0)
    (hβc : ∀ g, ∫ x, β (x.1 * g) ∂m.ν = c)
    (hi : Integrable (fun g => β g * (IwasawaHeightCpow s g * W1 l f ΦR Φ g)) m.μ) :
    c * pairII ψ m M C φ ΦR Φ (eis C M ε Rp (fl C M s f)) =
      ∫ g, β g * (IwasawaHeightCpow s g * W1 l f ΦR Φ g) * Wφ ψ m φ g ∂m.μ := by
  classical
  have := m.haar
  have := m.q.1
  have := m.q.isRight
  have := haar_inv_of_right m.ν
  obtain ⟨R, hRL⟩ := exists_unipotentCosetRepresentatives (F := F) (n := n)
  obtain ⟨B0, hB0⟩ := hd 0
  obtain ⟨z1, z2, z3⟩ := zero_part hn J I hθ hΦ hρ h hB (hc 0) hφ hd hR hs
  have hm : Measurable fun g => β g * (IwasawaHeightCpow s g * W1 l f ΦR Φ g) := hβ.mul ((Hs_cont s).measurable.mul (W1_meas (l := l) hΦ h (hc _)))
  have U := unfold_int (μ := m.μ) (χ := fun x => ψ.N x.1) m.fd m.q.2.1 m.q.2.2.1 (representatives_borelRadical hR hRL)
    hm hi (ψ.N_cont.comp continuous_subtype_val).measurable
    (fun x => ψ.N_norm _) (fun x => ψ.N_inv x.2)
    (fun δ hδ x => by rw [Subgroup.coe_mul, ψ.N_mul δ.2 x.2, ψ.N_Γ hδ, one_mul]) hφ.1.measurable
    (C := B0) (fun g => by simpa using (hB0 g).choose_spec) hφ.2.1
  have S := ae_summable (μ := m.μ) (χ := fun x => ψ.N x.1) m.fd m.q.2.1 m.q.2.2.1 (representatives_borelRadical hR hRL)
    hm hi fun x => ψ.N_norm _
  have e : ∀ g, ∫ x, β (x.1 * g) * (IwasawaHeightCpow s (x.1 * g) * W1 l f ΦR Φ (x.1 * g)) * (ψ.N x.1)⁻¹ ∂m.ν =
      c * (IwasawaHeightCpow s g * W1 l f ΦR Φ g) := fun g => by
    rw [← hβc g, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have := ψ.N_ne x.1
    simp only [W1_N hn hΦ hρ h x.2, IwasawaHeightCpow, adelicIwasawaHeight_borelRadical_mul x.2]
    field_simp
  simp only [e] at U S
  refine Eq.trans ?_ U
  rw [← int_add (z2.const_mul c) (by rw [integral_const_mul, z3, mul_zero]), pairII, ← integral_const_mul]
  refine integral_congr_ae (S.mono fun g hg => ?_)
  have e2 : ∀ γ : Rp, ∑' r : R, c * (IwasawaHeightCpow s (ιG S0 (mS r.1) * ιG S0 γ.1 * g) *
      W1 l f ΦR Φ (ιG S0 (mS r.1) * ιG S0 γ.1 * g)) =
      c * (IwasawaHeightCpow s (ιG S0 γ.1 * g) * ∑' y, if y = 0 then 0 else T1 f ΦR Φ y (ιG S0 γ.1 * g)) := fun γ => by
    have := hg.prod_factor γ
    simp only [mul_assoc (ιG S0 _), IwasawaHeightCpow, adelicHeight_rational_levi_mul] at this ⊢
    rw [tsum_mul_left, tsum_mul_left, sum_W1 hn I.four hΦ hρ h hK hRL _
      ((summable_mul_left_iff (Hs_ne s _)).1 ((summable_mul_left_iff hc0).1 this))]
  have s2 := hg.prod
  dsimp only at s2 ⊢
  rw [hg.tsum_prod]
  simp only [e2] at s2 ⊢
  rw [mul_assoc (φ g), theta_eis I.eps hΦ (GenFn.gen h.1), tsum_mul_left, mul_comm (φ g), mul_assoc c,
    ← mul_add, ← add_mul, ← (z1 g).tsum_add ((summable_mul_left_iff hc0).1 s2)]
  congr 2
  refine tsum_congr fun γ => ?_
  obtain ⟨B', r, hB'⟩ := (hθ ΦR Φ hΦ).1
  rw [← mul_add]
  congr 1
  have : Summable fun y => T1 f ΦR Φ y (ιG S0 γ.1 * g) :=
    (Summable.of_norm (summable_of_sum_le (fun _ => norm_nonneg _) (hB' _).1)).mul_right _
  convert this.tsum_eq_add_tsum_ite 0
end SymplecticTransfer.E6
