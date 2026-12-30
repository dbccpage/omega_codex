import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.FreeSmoothCompact

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubRows
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc
open _root_.ArtinAllFields.EF.An

variable {p N : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] {s : Bool} {𝒱 : Weight N}

omit [HasQuad K] in
theorem nsmul_ap (n : ℕ) (f : Crit K s 𝒱) (ω : AffinoidPoint K N) : (n • f) ω = (n : ℂ_[p]) * f ω := by
  rw [← Nat.cast_smul_eq_nsmul (NormalClosureIntegers K)[X], Crit.smul_apply, map_natCast]

omit [HasQuad K] in
theorem exists_div {a : NormalClosureIntegers K} {c : ℕ} (h : ‖algebraMap (NormalClosureIntegers K) ℂ_[p] a‖ ≤ (p : ℝ)⁻¹ ^ c) :
    ∃ t : NormalClosureIntegers K, algebraMap (NormalClosureIntegers K) ℂ_[p] a = (p : ℂ_[p]) ^ c * algebraMap (NormalClosureIntegers K) ℂ_[p] t := by
  have hb : algebraMap (NormalClosureIntegers K) ℂ_[p] a * ((p : ℂ_[p]) ^ c)⁻¹ ∈ CritCl.NormalClosureCoefficientField K :=
    mul_mem (CritCl.algebraMap_normalClosureIntegers_mem a) (inv_mem (pow_mem (natCast_mem (CritCl.NormalClosureCoefficientField K) p) c))
  obtain ⟨b, hb', e⟩ := hb
  have hn : ‖algebraMap (PadicAlgCl p) ℂ_[p] b‖ ≤ 1 := by
    rw [e, norm_mul, norm_inv, norm_pow, CritCl.np]
    exact mul_inv_le_one_of_le₀ h (by positivity)
  refine ⟨⟨b, hb', hn⟩, ?_⟩
  show _ = _ * algebraMap (PadicAlgCl p) ℂ_[p] b
  rw [e, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ CritCl.p0), mul_one]

section
variable (hp : 2 < p)
include hp

theorem ofRow_zero (ω : AffinoidPoint K N) : Crit.ofRow s 𝒱 0 ω = 0 := by
  simp [RatioSeries.ofRow_eq hp]

theorem ofRow_add (r r' : (Emb p K → 𝒱.d) → NormalClosureIntegers K) (ω : AffinoidPoint K N) :
    Crit.ofRow s 𝒱 (r + r') ω = Crit.ofRow s 𝒱 r ω + Crit.ofRow s 𝒱 r' ω := by
  simp [RatioSeries.ofRow_eq hp, add_mul, Finset.sum_add_distrib]

theorem ofRow_sub (r r' : (Emb p K → 𝒱.d) → NormalClosureIntegers K) (ω : AffinoidPoint K N) :
    Crit.ofRow s 𝒱 (r - r') ω = Crit.ofRow s 𝒱 r ω - Crit.ofRow s 𝒱 r' ω := by
  simp [RatioSeries.ofRow_eq hp, sub_mul, Finset.sum_sub_distrib]

theorem ofRow_smul (a : NormalClosureIntegers K) (r : (Emb p K → 𝒱.d) → NormalClosureIntegers K) (ω : AffinoidPoint K N) :
    Crit.ofRow s 𝒱 (a • r) ω = algebraMap (NormalClosureIntegers K) ℂ_[p] a * Crit.ofRow s 𝒱 r ω := by
  simp [RatioSeries.ofRow_eq hp, Finset.mul_sum, mul_assoc]

theorem ofRow_bound : ∃ k : ℕ, ∀ (r : (Emb p K → 𝒱.d) → NormalClosureIntegers K) (b : ℝ),
    (∀ ω : AffinoidPoint K N, ω.w = 0 → ‖Crit.ofRow s 𝒱 r ω‖ ≤ b) → ∀ u, ‖(p : ℂ_[p]) ^ k * algebraMap (NormalClosureIntegers K) ℂ_[p] (r u)‖ ≤ b := by
  obtain ⟨k, l⟩ := (RatioSeries.row_le K 𝒱 0).exists
  refine ⟨k, fun r b h u => l u (fun u => algebraMap _ ℂ_[p] (r u)) b fun x hx => ?_⟩
  obtain ⟨ω, w, y⟩ : ∃ ω : AffinoidPoint K N, ω.w = 0 ∧ ω.y = 1 := ⟨RatioSeries.Lam.zero.pt (w := 0) (by simp), rfl, add_zero _⟩
  have := h (ω.mul x) ((ω.mul_w x).trans w)
  simp only [RatioSeries.ofRow_eq hp, RatioSeries.gen_zero_eq_weightPow_mul, AffinoidPoint.mul_w, w, CritCl.pw0, one_mul, ω.mul_y (RatioSeries.lev_mon hx), y, mul_one] at this
  exact this

variable (K s 𝒱)

theorem rows_data : ∃ lo hi : Submodule (NormalClosureIntegers K)[X] (Crit K s 𝒱),
    lo ≤ hi ∧ (∀ x ∈ mon K N, ∀ f ∈ lo, Crit.act s 𝒱 x f ∈ lo) ∧ (∀ x ∈ mon K N, ∀ f ∈ hi, Crit.act s 𝒱 x f ∈ hi) ∧
    (∀ f, p • f ∈ lo → f ∈ lo) ∧ (∀ M ∈ [lo, hi], ∀ f, (∀ e : ℕ, ∃ g, f - p ^ e • g ∈ M) → f ∈ M) ∧
    (∃ c : ℕ, ∀ f (n : ℕ), p ^ n • f ∈ hi → p ^ c • f ∈ hi) ∧
    (∀ f, f ∈ hi ↔ ∃ r, f - Crit.ofRow s 𝒱 r ∈ lo) ∧ ∀ f, f ∈ lo ↔ ∃ g, f = (.X : (NormalClosureIntegers K)[X]) • g := by
  let lo : Submodule (NormalClosureIntegers K)[X] (Crit K s 𝒱) :=
    { carrier := {f | ∀ ω : AffinoidPoint K N, ω.w = 0 → f ω = 0}
      zero_mem' := fun _ _ => Crit.zero_apply
      add_mem' := fun a b ω h => by rw [Crit.add_apply, a ω h, b ω h, add_zero]
      smul_mem' := fun Q f a ω h => by rw [Crit.smul_apply, a ω h, mul_zero] }
  let hi : Submodule (NormalClosureIntegers K)[X] (Crit K s 𝒱) :=
    { carrier := {f | ∃ r, ∀ ω : AffinoidPoint K N, ω.w = 0 → f ω = Crit.ofRow s 𝒱 r ω}
      zero_mem' := ⟨0, fun ω _ => by rw [Crit.zero_apply, ofRow_zero hp]⟩
      add_mem' := fun ⟨r, a⟩ ⟨r', b⟩ => ⟨r + r', fun ω h => by rw [Crit.add_apply, a ω h, b ω h, ofRow_add hp]⟩
      smul_mem' := fun Q f ⟨r, a⟩ => ⟨Q.coeff 0 • r, fun ω h => by
        rw [Crit.smul_apply, a ω h, ofRow_smul hp, h, Polynomial.coeff_zero_eq_aeval_zero']⟩ }
  have hlo (f : Crit K s 𝒱) : f ∈ lo ↔ ∃ g, f = (.X : (NormalClosureIntegers K)[X]) • g := (Crit.X_dvd_iff K s 𝒱 hp).symm
  have hhi (f : Crit K s 𝒱) : f ∈ hi ↔ ∃ r, f - Crit.ofRow s 𝒱 r ∈ lo :=
    exists_congr fun r => forall₂_congr fun ω _ => by rw [Crit.sub_apply, sub_eq_zero]
  have le : lo ≤ hi := fun f a => ⟨0, fun ω h => by rw [a ω h, ofRow_zero hp]⟩
  have hfil : hi ≤ Crit.fil s 𝒱 ∅ := by
    intro f hf
    obtain ⟨r, a⟩ := (hhi f).1 hf
    have z : f - Crit.ofRow s 𝒱 r ∈ Crit.fil s 𝒱 ∅ :=
      Crit.mem_fil.2 fun ε pos => ⟨0, zero_mem _, fun ω h => by
        show ‖(f - Crit.ofRow s 𝒱 r) ω - 0‖ ≤ ε
        rw [a ω h, sub_zero, norm_zero]; exact pos.le⟩
    simpa using add_mem z (Crit.ofRow_mem K s 𝒱 hp r)
  have act_lo : ∀ x ∈ mon K N, ∀ f ∈ lo, Crit.act s 𝒱 x f ∈ lo := by
    intro x _ f hf
    obtain ⟨g, rfl⟩ := (hlo f).1 hf
    exact (hlo _).2 ⟨Crit.act s 𝒱 x g, map_smul _ _ _⟩
  refine ⟨lo, hi, le, act_lo, fun x hx f hf => ?_, fun f hf ω h => ?_, ?_, ?_, hhi, hlo⟩
  · obtain ⟨r, a⟩ := (hhi f).1 hf
    refine ⟨Matrix.vecMul r (rho 𝒱 x), fun ω h => ?_⟩
    have := act_lo x hx _ a ω h
    rw [map_sub, Crit.sub_apply, Crit.act_ofRow hp hx r h, sub_eq_zero] at this
    exact this
  · have := hf ω h
    rw [nsmul_ap, mul_eq_zero] at this
    exact this.resolve_left CritCl.p0
  · intro M hM f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl
    · intro ω h
      refine norm_le_zero_iff.1 (ge_of_tendsto' (CritCl.tend (p := p)) fun e => ?_)
      obtain ⟨g, hg⟩ := hf e
      have := hg ω h
      rw [Crit.sub_apply, sub_eq_zero] at this
      rw [this]
      exact Crit.pow_dvd_iff.1 ⟨g, rfl⟩ ω
    · have hff : f ∈ Crit.fil s 𝒱 ∅ := Crit.fil_closed fun e => (hf e).imp fun g m => hfil m
      obtain ⟨c, onto⟩ := Crit.ofRow_onto K s 𝒱 hp
      obtain ⟨r, g₀, hr⟩ := onto f hff
      obtain ⟨k, hk⟩ := ofRow_bound (K := K) (s := s) (𝒱 := 𝒱) hp
      obtain ⟨g, r', hr'⟩ := hf k
      have val (ω : AffinoidPoint K N) (h : ω.w = 0) : (p : ℂ_[p]) ^ c * f ω = Crit.ofRow s 𝒱 r ω := by
        have := congrArg (fun v : Crit K s 𝒱 => v ω) hr
        simpa [nsmul_ap, Crit.smul_apply, h] using this
      have val' (ω : AffinoidPoint K N) (h : ω.w = 0) : f ω - (p : ℂ_[p]) ^ k * g ω = Crit.ofRow s 𝒱 r' ω := by
        simpa [nsmul_ap] using hr' ω h
      have small (u) : ‖(p : ℂ_[p]) ^ k * algebraMap (NormalClosureIntegers K) ℂ_[p] ((r - ((p ^ c : ℕ) : NormalClosureIntegers K) • r') u)‖ ≤ (p : ℝ)⁻¹ ^ (k + c) := by
        refine hk _ _ (fun ω h => ?_) u
        rw [ofRow_sub hp, ofRow_smul hp, map_natCast, Nat.cast_pow, ← val ω h, ← val' ω h]
        have e1 : (p : ℂ_[p]) ^ c * f ω - (p : ℂ_[p]) ^ c * (f ω - (p : ℂ_[p]) ^ k * g ω) = ((p ^ (k + c) • g : Crit K s 𝒱)) ω := by
          rw [nsmul_ap, Nat.cast_pow, pow_add]; ring
        rw [e1]
        exact Crit.pow_dvd_iff.1 ⟨g, rfl⟩ ω
      have dv (u) : ∃ t : NormalClosureIntegers K, algebraMap (NormalClosureIntegers K) ℂ_[p] ((r - ((p ^ c : ℕ) : NormalClosureIntegers K) • r') u) = (p : ℂ_[p]) ^ c * algebraMap (NormalClosureIntegers K) ℂ_[p] t := by
        refine exists_div ?_
        have := small u
        rw [norm_mul, norm_pow, CritCl.np, pow_add] at this
        exact le_of_mul_le_mul_left this (RatioSeries.inv_prime_pow_pos₂ p k)
      choose t ht using dv
      refine ⟨r' + t, fun ω h => mul_left_cancel₀ (pow_ne_zero c CritCl.p0) ?_⟩
      have et : Crit.ofRow s 𝒱 (r - ((p ^ c : ℕ) : NormalClosureIntegers K) • r') ω = (p : ℂ_[p]) ^ c * Crit.ofRow s 𝒱 t ω := by
        simp only [RatioSeries.ofRow_eq hp, Finset.mul_sum, ht, mul_assoc]
      rw [ofRow_sub hp, ofRow_smul hp, map_natCast, Nat.cast_pow] at et
      rw [val ω h, ofRow_add hp, mul_add, ← et, add_sub_cancel]
  · obtain ⟨c, onto⟩ := Crit.ofRow_onto K s 𝒱 hp
    refine ⟨c, fun f n hn => ?_⟩
    have sat : ∀ (n : ℕ) (f : Crit K s 𝒱), p ^ n • f ∈ Crit.fil s 𝒱 ∅ → f ∈ Crit.fil s 𝒱 ∅ := by
      intro n
      induction n with
      | zero => intro f h; simpa using h
      | succ n ih => intro f h; exact Crit.fil_sat (ih _ (by rwa [smul_smul, ← pow_succ]))
    obtain ⟨r, g, e⟩ := onto f (sat n f (hfil hn))
    exact (hhi _).2 ⟨r, (hlo _).2 ⟨g, by rw [e, add_sub_cancel_left]⟩⟩

end
end ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubRows
