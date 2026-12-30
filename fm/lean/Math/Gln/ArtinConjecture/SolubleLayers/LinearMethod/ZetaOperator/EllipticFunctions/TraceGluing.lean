import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.TraceResidues
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open Filter Topology PowerSeries
namespace ArtinSoluble.L.Op.EllipticFunctions.Tr
open C.Rec Loc
variable {p : ℕ} [hp : Fact p.Prime] {B : ℝ} (𝔈 : Curve p) (s : Bool) {Ψ : Q2 p → ℂ_[p]} {g : (Unit → 𝔈.X) → ℂ_[p]}

theorem cl_sum (hg : g ∈ (𝔈.disc Unit).hol) (S : Finset (Q2 p)) (c : Q2 p → ℂ_[p]) (n r : ℕ) :
    cl 𝔈 s (∑ b ∈ S, c b • ball n b) r g = ∑ b ∈ S, c b • cl 𝔈 s (ball n b) r g := by
  refine And.right (a := IsCc (∑ b ∈ S, c b • ball (A := ℂ_[p]) n b)) ?_
  have sm (c : ℂ_[p]) (b) : cl 𝔈 s (c • ball n b) r g = c • cl 𝔈 s (ball n b) r g :=
    LinearMap.congr_fun ((ok 𝔈 s (isCc_ball n b) hg).smul_left c) _
  induction S using Finset.cons_induction with
  | empty => exact ⟨⟨.const 0, .zero⟩, by simpa using sm 0 0⟩
  | cons b S _ ih =>
    have k : IsCc (c b • ball (A := ℂ_[p]) n b) := ⟨(isCc_ball n b).1.comp (c b • ·), (isCc_ball n b).2.mul_left⟩
    rw [Finset.sum_cons, Finset.sum_cons, ← ih.2, ← sm]
    exact ⟨⟨k.1.add ih.1.1, k.2.add ih.1.2⟩, LinearMap.congr_fun ((ok 𝔈 s k hg).add_left (ok 𝔈 s ih.1 hg)) _⟩

theorem eventually_sum (h : IsCc Ψ) : ∀ᶠ n in atTop, ∃ (S : Finset (Q2 p)) (c : Q2 p → ℂ_[p]), Ψ = ∑ b ∈ S, c b • ball n b := by
  filter_upwards [(tendsto_pow_atTop_nhdsWithin_zero_of_lt_one (Div.p_pos (p := p)) Div.p_lt).eventually
    (IsSchwartz.exists_sum ⟨h.1, h.2⟩)] with n ⟨S, _, e⟩
  refine ⟨S, Ψ, e.trans (Finset.sum_congr rfl fun b _ => congrArg _ (funext fun x => ?_))⟩
  simp only [norm_p, Set.indicator_apply, ball, Set.mem_setOf_eq, Pi.one_apply]

def lam (n : ℕ) : cv p := ⟨(p : ℂ_[p]) ^ n • Lam 𝔈 s, ((converges_hondaLog 1).smul _).smul _⟩

theorem lam_near (n : ℕ) (x) : ‖(level 𝔈 s n).up (lam 𝔈 s n) x - 𝔈.coord s (!s) (x ())‖ ≤
    ‖(p : ℂ_[p]) ^ n * (𝔈.per s (!s) / (p : ℂ_[p]) ^ rot s)‖ * (p : ℝ)⁻¹ := by
  refine le_of_eq_of_le (congrArg norm ?_) (norm_mul_le_of_le le_rfl (norm_ev_Lg_one_sub_le 𝔈 s (((p : Q2 p) ^ n)⁻¹ • x ())))
  have := Div.p_ne (p := p)
  simp only [Level.up_apply, lam, Lam, ev_smul, un, Curve.coord, 𝔈.q_smul, map_inv₀, map_pow, map_natCast]
  field_simp

theorem tendsto_lam (h : IsCc Ψ) (r j : ℕ) : Tendsto (fun n => cl 𝔈 s Ψ r ((level 𝔈 s n).up (lam 𝔈 s n ^ j))) atTop (𝓝 (univariateClassicalVector 𝔈 s Ψ r j)) := by
  let w (n) := (level 𝔈 s n).up (lam 𝔈 s n)
  let z (x : Unit → 𝔈.X) := 𝔈.coord s (!s) (x ())
  have hw (n) : w n ∈ (𝔈.disc Unit).hol := Level.up_mem _ _
  have hz : z ∈ (𝔈.disc Unit).hol := 𝔈.coord_mem _ _ _
  suffices ∀ g ∈ (𝔈.disc Unit).hol, Tendsto (fun n => cl 𝔈 s Ψ r (w n ^ j * g)) atTop (𝓝 (cl 𝔈 s Ψ r (z ^ j * g))) by
    replace := this 1 (one_mem _)
    simp only [mul_one, map_pow] at this ⊢
    exact this
  induction j with
  | zero => simp
  | succ j ih =>
    intro g hg
    have l := (((tendsto_p.mul_const (𝔈.per s (!s) / (p : ℂ_[p]) ^ rot s)).norm).mul_const (p : ℝ)⁻¹).mul (ih g hg).norm
    simp only [zero_mul, norm_zero] at l
    replace l := (squeeze_zero_norm (fun n => Disc.norm_mul_le (sub_mem (hw n) hz) (lam_near 𝔈 s n) _) l).add (ih _ (mul_mem hz hg))
    rw [zero_add, ← mul_assoc, ← pow_succ] at l
    refine l.congr fun n => ?_
    have m := mul_mem (pow_mem (hw n) j) hg
    rw [cl, cl, (ok 𝔈 s h m).mul_dfrac _ (sub_mem (hw n) hz), ← LinearMap.add_apply,
      ← (ok 𝔈 s h (mul_mem (sub_mem (hw n) hz) m)).add_right (ok 𝔈 s h (mul_mem (pow_mem (hw n) j) (mul_mem hz hg)))]
    exact congrArg (cl 𝔈 s Ψ r) (by ring)

variable {𝔈 s}

theorem expand {e : (Q2 p → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} {n j r : ℕ} {h : ℂ_[p]⟦X⟧} {g : ℕ → ℂ_[p]⟦X⟧} {L} {G : ℕ → _}
    (hh : Conv h) (hg : ∀ i, Conv (g i)) (R : IsRes 𝔈 s L n h) (RG : ∀ i, IsRes 𝔈 s (G i) n (g i))
    (he : ∀ a : Q2 p, (p : ℂ_[p]) ^ (n * (r + 1)) * e (ball n (p ^ n * a)) =
      (p : ℂ_[p]) ^ (n * j) * jet 𝔈 s (Lam 𝔈 s ^ j * h + ∑ i ∈ .range j, Lam 𝔈 s ^ i * g i) r a)
    (hΨ : ∃ (S : Finset (Q2 p)) (c : Q2 p → ℂ_[p]), Ψ = ∑ b ∈ S, c b • ball n b) :
    e Ψ = L (cl 𝔈 s Ψ r ((level 𝔈 s n).up (lam 𝔈 s n ^ j))) +
      ∑ i ∈ .range j, ((p : ℂ_[p]) ^ n) ^ (j - i) * G i (cl 𝔈 s Ψ r ((level 𝔈 s n).up (lam 𝔈 s n ^ i))) := by
  obtain ⟨S, c, rfl⟩ := hΨ
  simp only [cl_sum 𝔈 s (Level.up_mem _ _), map_sum, map_smul, Finset.mul_sum, mul_smul_comm]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.smul_sum, ← smul_add]
  obtain ⟨a, rfl⟩ : ∃ a, b = (p : Q2 p) ^ n * a := ⟨((p : Q2 p) ^ n)⁻¹ * b, by simp [hp.out.ne_zero]⟩
  refine congrArg _ (mul_left_cancel₀ (pow_ne_zero _ Div.p_ne) ((he a).trans ?_))
  rw [mul_add (_ ^ _), Finset.mul_sum]
  simp only [mul_left_comm ((p : ℂ_[p]) ^ (n * (r + 1))), ← R.jet_mul hh, ← (RG _).jet_mul (hg _)]
  obtain ⟨F, hF⟩ : ∃ F : cv p →ₗ[ℂ_[p]] ℂ_[p], ∀ g, jet 𝔈 s g.1 r a = F g := ⟨_, fun g => (J_der 𝔈 s (tor_lt 𝔈 s a) r g).symm⟩
  obtain ⟨h, rfl⟩ : ∃ H : cv p, H.1 = h := ⟨⟨h, hh⟩, rfl⟩
  obtain ⟨g, rfl⟩ : ∃ H : ℕ → cv p, (fun i => (H i).1) = g := ⟨fun i => ⟨_, hg i⟩, rfl⟩
  obtain ⟨l, e1, e2⟩ : ∃ l : cv p, Lam 𝔈 s = l.1 ∧ lam 𝔈 s n = (p : ℂ_[p]) ^ n • l := ⟨⟨Lam 𝔈 s, (converges_hondaLog 1).smul _⟩, rfl, rfl⟩
  simp only [e1, ← Subalgebra.coe_pow, ← Subalgebra.coe_mul, ← AddSubmonoidClass.coe_finset_sum, ← Subalgebra.coe_add, hF]
  simp only [e2, smul_pow, smul_mul_assoc, map_smul, map_add, map_sum, smul_eq_mul, mul_add, pow_mul, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i hi => by rw [← mul_assoc, pow_sub_mul_pow _ (Finset.mem_range.1 hi).le])

theorem exists_lim {L : ℕ → M p Unit →L[ℂ_[p]] ℂ_[p]} (hL : ∀ n, HasNormAtMost (L n) B) {e : ℕ → ℕ → ℂ_[p]}
    (he : ∀ n, ∀ᶠ m in atTop, ∀ r, e n r = L m (univariateClassicalVector 𝔈 s (ball n 0) r 0)) (a : Pole p Unit) :
    ∃ c, Tendsto (L · (.single a)) atTop (𝓝 c) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨n, hn⟩ := (((tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_symbol_single 𝔈 s a)).const_mul B).eventually_lt_const ((mul_zero B).trans_lt hε)).exists
  obtain ⟨N, hN⟩ := eventually_atTop.1 (he n)
  refine ⟨N, fun m hm => ?_⟩
  obtain ⟨h, hh, R⟩ := exists_res 𝔈 s ⟨norm_nonneg (L m - L N), (L m - L N).le_opNorm⟩ n
  obtain rfl := eq_zero_of_jets (𝔈.per_ne_zero s s) (tor_lt 𝔈 s 0) hh fun r =>
    (R.jet hh.conv r _).trans (by simp [← hN m hm, ← hN N le_rfl])
  have := R.apply_symbol_pow_eq_coeff (idx s a n)
  simp [sub_eq_zero] at this
  simpa [dist_eq_norm, this] using Ser.sub_lt' (((hL N).2 _).trans_lt hn) (((hL m).2 _).trans_lt hn)

theorem glue (e : ℕ → ℕ → (Q2 p → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (h : ℕ → ℂ_[p]⟦X⟧) (hh : ∀ n, SeriesBoundedBy (h n) B)
    (he : ∀ j, ∃ B, ∀ n : ℕ, ∃ g : ℕ → ℂ_[p]⟦X⟧, (∀ i, SeriesBoundedBy (g i) B) ∧ ∀ (a : Q2 p) r,
      (p : ℂ_[p]) ^ (n * (r + 1)) * e r j (ball n (p ^ n * a)) =
        (p : ℂ_[p]) ^ (n * j) * jet 𝔈 s (Lam 𝔈 s ^ j * h n + ∑ i ∈ .range j, Lam 𝔈 s ^ i * g i) r a) :
    ∃ μ : Pole p Unit → ℂ_[p], (∀ Ψ, IsCc Ψ → ∀ r j, M.pair μ (univariateClassicalVector 𝔈 s Ψ r j) = e r j Ψ) ∧
      ∀ a, Tendsto (fun n : ℕ => 𝔈.per s s * coeff (idx s a n) (X * h n * CompatibilityTheory.PowerSeries.derivative ℂ_[p] (HondaQuasiLog₂ p 0))) atTop (𝓝 (μ a)) := by
  choose A g hg he using he
  choose L hL R using fun n => exists_of_le 𝔈 s (hh n) n
  choose G hG RG using fun j n i => exists_of_le 𝔈 s (hg j n i) n
  have E {Ψ} (k : IsCc Ψ) := (eventually_sum k).mono fun n k j r =>
    expand (hh n).conv (fun i => (hg j n i).conv) (R n) (RG j n) (he j n · r) k
  choose μ l using exists_lim (𝔈 := 𝔈) (s := s) hL (e := fun n r => e r 0 (ball n 0)) fun n => (E (isCc_ball n 0)).mono fun m k r => by
    simpa [cl, univariateClassicalVector, Curve.cls, Pi.one_def] using k 0 r
  obtain ⟨T, -, rfl⟩ := exists_form fun a => le_of_tendsto' (l a).norm fun n => ((hL n).2 _).trans
    (mul_le_of_le_one_right (hL n).1 (M.norm_le_iff.2 (Symb.single_mem (padicComplexIntegers₄ p) a)))
  refine ⟨fun a => T (.single a), fun Ψ k r j => ?_, fun a => (tendsto_form hL l (tendsto_symbol_single 𝔈 s a)).congr fun n => (R n).apply_symbol_pow_eq_coeff _⟩
  refine .trans (b := T (univariateClassicalVector 𝔈 s Ψ r j) + ∑ i ∈ Finset.range j, 0) (by simp [pair_eq])
    (tendsto_nhds_unique_of_eventuallyEq ?_ tendsto_const_nhds ((E k).mono fun n k => (k j r).symm))
  refine (tendsto_form hL l (tendsto_lam 𝔈 s k r j)).add (tendsto_finset_sum _ fun i hi =>
    squeeze_zero_norm (fun n => norm_mul_le_of_le le_rfl ((hG j n i).2 _)) ?_)
  have := ((tendsto_p (p := p)).pow (j - i)).norm.mul ((tendsto_lam 𝔈 s k r i).norm.const_mul (‖𝔈.per s s‖ * (A j * 1)))
  rwa [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi)), norm_zero, zero_mul] at this

end ArtinSoluble.L.Op.EllipticFunctions.Tr
