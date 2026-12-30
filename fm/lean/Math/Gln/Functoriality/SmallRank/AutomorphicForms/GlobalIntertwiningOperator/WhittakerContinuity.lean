import Gln.Functoriality.SmallRank.AutomorphicForms.GlobalIntertwiningOperator.UnipotentCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.UnipotentHaarMeasure
import Gln.Functoriality.SmallRank.LFunctions.LocalSections.ZetaIntegralUntwisting
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.GlobalIntertwining
open AdelicSymplecticBasics
open AdelicThetaCover E6
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ}

def RationalSiegelParabolic (n : ℕ) (F : Type) [Field F] : Subgroup (Sp n F) where
  carrier := {g | ∃ a b, g = mS a * nS b}
  one_mem' := ⟨1, 0, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩
    exact ⟨a * a', _, by rw [mul_assoc, ← mul_assoc (nS b), siegelUnipotent_mul_siegelLevi, mul_assoc, ← siegelUnipotent_add₂, siegelLevi_mul, mul_assoc]⟩
  inv_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨a⁻¹, _, by rw [_root_.mul_inv_rev, ← siegelUnipotent_neg₂, ← siegelLevi_inv, siegelUnipotent_mul_siegelLevi]⟩
theorem exists_shift {Rp : Set (Sp n F)} (h : IsRepsP Rp) (g : Sp n F) :
    ∃ e : Rp ≃ Rp, ∀ r, r.1 * g * (e r).1⁻¹ ∈ RationalSiegelParabolic n F := by
  have ex : ∀ (g : Sp n F) (r : Rp), ∃ r' : Rp, r.1 * g * r'.1⁻¹ ∈ RationalSiegelParabolic n F := fun g r => by
    obtain ⟨r', h1, a, b, h2⟩ := (h (r.1 * g)).exists
    exact ⟨⟨r', h1⟩, a, b, by rw [h2]; simp⟩
  choose e he using ex
  have k : ∀ g r, e g⁻¹ (e g r) = r := fun g r => by
    obtain ⟨a, b, h1⟩ := (RationalSiegelParabolic n F).mul_mem (he g r) (he g⁻¹ (e g r))
    refine Subtype.ext ((h r.1).unique ⟨(e g⁻¹ (e g r)).2, a, b, ?_⟩ ⟨r.2, 1, 0, by simp⟩)
    rw [← h1]; group
  exact ⟨⟨e g, e g⁻¹, k g, fun r => by simpa using k g⁻¹ r⟩, he g⟩
theorem lift_Γ (γ : Sp n F) : prH C M (liftH C M (ιG S0 γ)) ∈ ΓG S0 n := by
  rw [metaplecticProjection_lift]; exact mem_ΓG.2 ⟨γ, rfl⟩
theorem eis_inv (hε : IsEps C M ε) (hc : StCov ψ M C l ε) {Rp} (hR : IsRepsP Rp) {ρ du f} (hρ : l.Cusp ρ)
    (hf : Sec C M ρ du f) (s) {γ : AdelicMetaplecticGroup C M} (hγ : prH C M γ ∈ ΓG S0 n) (x) :
    eis C M ε Rp (fl C M s f) (γ * x) = ε γ * eis C M ε Rp (fl C M s f) x := by
  obtain ⟨g, hg⟩ := mem_ΓG.1 hγ
  obtain ⟨e, he⟩ := exists_shift hR g
  rw [eis, eis, ← e.tsum_eq fun r => eisT C M ε _ x r.1, ← tsum_mul_left]
  refine tsum_congr fun r => ?_
  obtain ⟨a, b, h⟩ := he r
  set p := liftH C M (ιG S0 r.1) * γ * (liftH C M (ιG S0 (e r).1))⁻¹ with hp
  have h1 : prH C M p = ιG S0 (mS a * nS b) := by
    simp only [hp, metaplecticProjection_mul, metaplecticProjection_inv, metaplecticProjection_lift, ← hg, ← h, ιG_mul, ιG_inv]
  have h2 : prH C M p ∈ ΓG S0 n := h1 ▸ mem_ΓG.2 ⟨_, rfl⟩
  have h3 : liftH C M (ιG S0 r.1) * γ = p * liftH C M (ιG S0 (e r).1) := by simp [hp]
  have h4 := congrArg ε h3
  rw [eps_mul hε (lift_Γ _) hγ, eps_mul hε h2 (lift_Γ _)] at h4
  rw [eisT, eisT, ← mul_assoc, h3, mul_assoc p, hc.2.2.2.2.2.2.2.2 ρ du f s p _ hρ hf ⟨a, b, h1⟩]
  have h5 := eps_sq hε hγ
  have h6 := eps_sq hε h2
  linear_combination (fl C M s f (liftH C M (ιG S0 (e r).1) * x)) *
    (ε p * ε γ * h4 - ε (liftH C M (ιG S0 r.1)) * ε p * h5 + ε γ * ε (liftH C M (ιG S0 (e r).1)) * h6)
theorem eps_norm (hε : IsEps C M ε) {γ : AdelicMetaplecticGroup C M} (hγ : prH C M γ ∈ ΓG S0 n) : ‖ε γ‖ = 1 := by
  rcases (hε γ hγ).1 with h | h <;> simp [h]
theorem eis_bd (hn : 1 ≤ n) (I : InputsEis ψ m σ0 ℒ M C l ε) {Rp} (hR : IsRepsP Rp) {ρ du f} (hρ : l.Cusp ρ)
    (hf : Sec C M ρ du f) {s : ℂ} (hs : (n : ℝ) + 1 < s.re) : ∃ B r : ℝ, ∀ x,
    Summable (fun γ : Rp => eisT C M ε (fl C M s f) x γ) ∧
      ‖eis C M ε Rp (fl C M s f) x‖ ≤ B * (1 + htA (prH C M x)) ^ r := by
  obtain ⟨B, hB⟩ := sec_bd hn I hρ hf
  obtain ⟨B', r, h⟩ := I.god Rp hR (s.re + ((n : ℝ) + 1) / 2) (by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith)
  refine ⟨|B| * B', r, fun x => ?_⟩
  have k : ∀ t : Finset Rp, ∑ γ ∈ t, ‖eisT C M ε (fl C M s f) x γ‖ ≤ |B| * B' * (1 + htA (prH C M x)) ^ r := fun t => by
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h (prH C M x) t) (abs_nonneg B))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun γ _ => ?_
    rw [eisT, norm_mul, eps_norm I.eps (lift_Γ _), one_mul, norm_flatSection, Real.rpow_add (adelicHeight_pos _), mul_left_comm]
    have := hB (liftH C M (ιG S0 γ.1) * x)
    rw [metaplecticProjection_mul, metaplecticProjection_lift] at this ⊢
    exact mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_right (le_abs_self B)
      (Real.rpow_nonneg (adelicHeight_pos _).le _))) (Real.rpow_nonneg (adelicHeight_pos _).le _)
  have hs := summable_of_sum_le (fun _ => norm_nonneg _) k
  exact ⟨hs.of_norm, (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_of_sum_le k)⟩
theorem pair_bd (hn : 1 ≤ n) (hε : IsEps C M ε) (hθ : StTheta ψ M C) {φ : GA F S0 n → ℂ}
    (hd : ∀ N : ℕ, ∃ B, ∀ g, ∃ γ, ‖φ g‖ * (1 + htA (ιG S0 γ * g)) ^ N ≤ B) (ΦR) {Φ} (hΦ : IsPureSchwartzTensor Φ) (B r : ℝ) :
    ∃ c : ℝ, ∀ E : AdelicMetaplecticGroup C M → ℂ, (∀ γ x, prH C M γ ∈ ΓG S0 n → E (γ * x) = ε γ * E x) →
      (∀ x, ‖E x‖ ≤ B * (1 + htA (prH C M x)) ^ r) →
      ∀ g, ‖φ g * theta C M ΦR Φ (liftH C M g) * E (liftH C M g)‖ ≤ c := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨B1, r1, h1⟩ := (hθ ΦR Φ hΦ).1
  obtain ⟨N, hN⟩ := exists_nat_ge (r1 + r)
  obtain ⟨B0, h0⟩ := hd N
  refine ⟨|B1| * |B| * B0, fun E hE hb g => ?_⟩
  obtain ⟨γ, hγ⟩ := h0 g
  set y := liftH C M (ιG S0 γ) * liftH C M g
  have hy : prH C M y = ιG S0 γ * g := by simp only [y, metaplecticProjection_mul, metaplecticProjection_lift]
  have e1 : ‖theta C M ΦR Φ (liftH C M g)‖ = ‖theta C M ΦR Φ y‖ := by
    rw [(hε _ (lift_Γ γ)).2 ΦR Φ _ hΦ, norm_mul, eps_norm hε (lift_Γ γ), one_mul]
  have e2 : ‖E (liftH C M g)‖ = ‖E y‖ := by rw [hE _ _ (lift_Γ γ), norm_mul, eps_norm hε (lift_Γ γ), one_mul]
  have hs := summable_of_sum_le (fun _ => norm_nonneg _) (h1 y).1
  have b1 : ‖theta C M ΦR Φ y‖ ≤ _ := (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_of_sum_le (h1 y).1)
  have b2 := hb y
  rw [hy] at b1 b2
  set t := 1 + htA (ιG S0 γ * g)
  have ht : 1 ≤ t := le_add_of_nonneg_right (htA_pos _).le
  have b3 : t ^ r1 * t ^ r ≤ t ^ N := by
    rw [← Real.rpow_add (by positivity), ← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le ht hN
  rw [norm_mul, norm_mul, e1, e2]
  calc _ ≤ ‖φ g‖ * (|B1| * t ^ r1) * (|B| * t ^ r) := by
        gcongr
        · exact b1.trans (by gcongr; exact le_abs_self _)
        · exact b2.trans (by gcongr; exact le_abs_self _)
    _ = |B1| * |B| * (‖φ g‖ * (t ^ r1 * t ^ r)) := by ring
    _ ≤ _ := by gcongr; exact le_trans (by gcongr) hγ
theorem eis_int (hn : 1 ≤ n) (P : TransferHypotheses₂ ψ m σ0 ℒ M) (I : InputsEis ψ m σ0 ℒ M C l ε) (hc : StCov ψ M C l ε)
    (hθ : StTheta ψ M C) {Rp} (hR : IsRepsP Rp) {ρ du f} (hρ : l.Cusp ρ) (hf : Sec C M ρ du f) {s : ℂ}
    (hs : (n : ℝ) + 1 < s.re) {φ : GA F S0 n → ℂ} (hφ : Continuous φ)
    (hd : ∀ N : ℕ, ∃ B, ∀ g, ∃ γ, ‖φ g‖ * (1 + htA (ιG S0 γ * g)) ^ N ≤ B) (ΦR) {Φ} (hΦ : IsPureSchwartzTensor Φ) :
    Integrable (fun g => φ g * theta C M ΦR Φ (liftH C M g) * eis C M ε Rp (fl C M s f) (liftH C M g))
      (m.μ.restrict m.D) := by
  have : IsFiniteMeasure (m.μ.restrict m.D) := ⟨by simpa using P.1.meas.2.2.1⟩
  obtain ⟨B, r, h⟩ := eis_bd hn I hR hρ hf hs
  obtain ⟨c, hc'⟩ := pair_bd hn I.eps hθ hd ΦR hΦ B r
  refine .of_bound ?_ c (.of_forall (hc' _ (fun γ x hγ => eis_inv I.eps hc hR hρ hf s hγ x) fun x => (h x).2))
  simp only [mul_assoc, eis, ← tsum_mul_left (a := theta _ _ _ _ _)]
  refine (hφ.measurable.mul (meas_tsum (fun γ => Continuous.measurable ?_)
    fun g => (h _).1.mul_left _)).aestronglyMeasurable
  refine ((continuous_const (y := ε (liftH C M (ιG S0 γ.1)))).mul (((continuous_adelicIwasawaHeight_cpow s).comp
    (continuous_const_mul (ιG S0 γ.1))).mul (desc_cont (hθ ΦR Φ hΦ).2.2
      (gen_left hf.1 (liftH C M (ιG S0 γ.1)))))).congr fun g => ?_
  simp only [eisT, fl, metaplecticProjection_mul, metaplecticProjection_lift, Pi.mul_apply, Function.comp]; ring
theorem continuous_and_bounded_of_occW (hn : 1 ≤ n) (P : TransferHypotheses₂ ψ m σ0 ℒ M) (I : InputsEis ψ m σ0 ℒ M C l ε) {σ 𝒲}
    (hσ : InT ψ m σ0 σ) (h𝒲 : IsComp ψ m σ 𝒲) {WR} (h : WhittakerOccursIn ψ m σ WR) :
    Continuous WR ∧ ∃ B, ∀ g, ‖WR g‖ ≤ B := by
  obtain ⟨φ, h1, h2, h0, rfl⟩ := h
  obtain ⟨B, hB⟩ := (I.whR σ 𝒲 hσ h𝒲).2.2 φ h1 h2 0
  have hb : ∀ g, ‖φ g‖ ≤ B := fun g => by simpa using hB g
  have hc : Continuous φ := (hσ.1.1.1 h1).1
  have := m.q.prob
  refine ⟨continuous_of_dominated (bound := fun _ => B) (fun g => Continuous.aestronglyMeasurable ?_)
    (fun g => .of_forall fun u => by simpa [ψ.N_norm] using hb _) (integrable_const _)
    (.of_forall fun u => ?_), B, fun g => AbstractUnfolding.Wφ_bd hb _⟩
  · exact (hc.comp (by fun_prop)).mul (ψ.N_cont.comp continuous_subtype_val)
  · exact (hc.comp (by fun_prop)).mul continuous_const
theorem continuous_whittaker_integrand₃ (hn : 1 ≤ n) {ρ du f} (hρ : l.Cusp ρ) (hf : Sec C M ρ du f) (s x) : Continuous fun a : LeviUnipotentRadical F S0 n =>
    (γH C M (a.1 * 1))⁻¹ * fl C M s f (mH C M (a.1 * 1) * x) * (ψL ψ a.1)⁻¹ := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨ρ', hρ', hf'⟩ := sec_false hn hρ hf
  obtain ⟨φ, h1, h2⟩ := hf'.2.2.2 x
  refine ((continuous_const (y := (AdelicIwasawaHeight (prH C M x) : ℂ) ^ s)).mul (((ex_cont hn hρ' h1).comp
    continuous_subtype_val).mul (ψL_inv_cont (ψ := ψ)))).congr fun a => ?_
  have := γH_ne (C := C) (M := M) a.1
  simp only [fl, h2, mul_one, abDet_N a.2, Real.one_rpow, metaplecticProjection_mul, metaplecticProjection_leviLift, adelicIwasawaHeight_leviUnipotent_mul a.2, Bool.false_eq_true, if_false,
    Complex.ofReal_one, Pi.mul_apply, Function.comp]
  field_simp
end SymplecticTransfer.GlobalIntertwining
