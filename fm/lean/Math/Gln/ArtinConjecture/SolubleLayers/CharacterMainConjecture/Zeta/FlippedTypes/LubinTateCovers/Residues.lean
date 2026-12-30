import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.Cauchy
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
open Rec Filter Topology Function
set_option linter.unusedSectionVars false
variable {p f : ℕ} [Fact p.Prime] {K₀ κ : Type} [NormedField K₀] [NormedAlgebra ℚ_[p] K₀] [FiniteDimensional ℚ_[p] K₀]
  [Field κ] [Fintype κ] [CharP κ p] {Ω : Type} [NormedField Ω] [NormedAlgebra (PadicAlgCl p) Ω] {B : P.Boundary p Ω}
  {d : Type} [Fintype d] [DecidableEq d]
open P.Phase hiding Rad ppow
open P.LubinTateResidues
variable [IsUltrametricDist Ω] [CompleteSpace Ω] {U : Unr p f K₀} {L : P.Cover B f κ} {C : Rec.Cover p K₀ Unit} {n : ℕ} (D : Bridge U C L n) (h : ℕ)

theorem Unr.e_eq {a b : ℕ} : U.e a = U.e b ↔ a ≡ b [MOD f] := by rw [← (LeftInverse.injective U.e_r).eq_iff, U.r_e, U.r_e]; rfl

theorem Unr.prod_compl {R : Type} [CommMonoid R] (F : Emb p K₀ → R) : ∏ τ ∈ {U.e n}ᶜ, F τ = ∏ i : Fin (f - 1), F (U.e (n + 1 + i)) := by
  let φ : Fin (f - 1) ↪ Emb p K₀ := ⟨fun i => U.e (n + 1 + i), fun i j e =>
    Fin.ext (((U.e_eq.1 e).add_left_cancel' _).eq_of_lt_of_lt (by omega) (by omega))⟩
  rw [← Finset.eq_of_subset_of_card_le (s := .map φ .univ) (t := {U.e n}ᶜ) (Finset.forall_mem_map.2 fun i _ => ?_), Finset.prod_map]; rfl
  · rw [Finset.card_compl, card_emb, Module.finrank_eq_card_basis U.basis.choose]; simp
  · refine Finset.mem_compl.2 fun e => ?_
    have := U.e_eq.1 (Finset.mem_singleton.1 e)
    rw [add_assoc] at this
    have := (Nat.ModEq.add_left_cancel' (b := 0) n this).eq_of_lt_of_lt; have := i.2; omega

theorem ser_poly {σ : Type} [Fintype σ] (r) (Q : MvPolynomial σ Ω) : P.LubinTateResidues.Ser r (Q.eval ·) :=
  ⟨Q, tendsto_nhds_of_eventually_eq (Q.support.eventually_cofinite_notMem.mono fun m o => by simp [MvPolynomial.notMem_support_iff.1 o]),
    fun z _ => (tsum_eq_sum (s := Q.support) fun m o => mul_eq_zero_of_left (MvPolynomial.notMem_support_iff.1 o) _).symm⟩

theorem norm_add_iff {V : Type} [NormedAddCommGroup V] [IsUltrametricDist V] {a b : V} {r} (h : ‖b‖ ≤ r) : ‖a + b‖ ≤ r ↔ ‖a‖ ≤ r :=
  ⟨fun k => by simpa using norm_sub_le_of_le_ultrametric₂ k h, fun k => norm_add_le_of_le_ultrametric₄ k h⟩

namespace Bridge
variable {g : (d → C.X) → ℂ_[p]}
open Metric

theorem x_add (y : d → C.X) (b) : D.x ∘ y + L.cen b = D.x ∘ (y + fun i => D.o (b i) • D.ξ) := by ext; simp [D.smul, D.x_ξ, LT.cen]

theorem res_eq (k : d → ℕ) (hg : g ∈ (C.D.power d).hol) (b) {F} (hF : ∀ y ∈ D.Tor d h,
    D.c ((∏ i, (C.q (U.e n) (y i) ^ (k i + 1))⁻¹) * g (y + fun i => D.o (b i) • D.ξ)) = F (D.x ∘ y + L.cen b)) (a) :
    Res L n h b F (idx a) = D.c (PowerCoverFraction C (U.e n) D.ξ k ((closedBall (D.o ∘ b) ((p : ℝ)⁻¹ ^ h)).indicator 1) g a) := by
  have := LF.ultra p K₀; have := LF.proper p K₀
  have ok {g} := fractionHypotheses_power (g := g) D.base k (indicator_closedBall_mem_schwartz 0 (ppos (p := p) 0))
  have q y (c : K₀) : C.q (U.e n) (y + c • D.ξ) = C.q (U.e n) y := by rw [C.q_add, D.base.zeros.zero () c, add_zero]
  have key {g e} (hg : g ∈ (C.D.power d).hol) (he : e ∈ (C.D.power d).hol) (s : Finset ℂ_[p])
      (hs : (fun x => ∏ c ∈ s, (e x - c)) ∈ (C.D.power d).ideal fun a => (fun x => C.q (U.e n) (x a)) ^ (k a + 1))
      (z : d → K₀) (hz : ‖z‖ ≤ 1) (ev : ∀ c, e (c · • D.ξ) = (closedBall z ((p : ℝ)⁻¹ ^ h)).indicator 1 c) :
      D.IsPrincipalPart 0 (PowerCoverFraction C (U.e n) D.ξ k ((closedBall z ((p : ℝ)⁻¹ ^ h)).indicator 1) g) fun x => (∏ i, (C.q (U.e n) (x i) ^ (k i + 1))⁻¹) * (e * g) x := by
    have H := D.cauchy 0 k (mul_mem he hg)
    rw [PowerCoverFraction, ← (ok hg).mul_frac he, (ok hg).mul_frac_of_sep he s hs] at H
    have : closedBall z ((p : ℝ)⁻¹ ^ h) ⊆ closedBall 0 ((p : ℝ)⁻¹ ^ 0) := fun c o => by
      simpa using nle ((mem_closedBall_iff_norm.1 o).trans (pow_le_one₀ (by positivity) inv_prime_lt_one₆.le)) hz
    simp only [ev] at H
    rwa [← Set.inter_eq_left.2 this, Set.inter_indicator_one]
  obtain ⟨e, he, ⟨-, ⟨s, hs⟩, -⟩, -, ev⟩ := exists_idem (ok hg).zeros
    (IsUltrametricDist.isClopen_closedBall (D.o ∘ b) (ppos (p := p) h).ne') (isCompact_closedBall ..)
  have γ := mor_add fun i => D.o (b i) • D.ξ
  have H := key (γ.comp_mem hg) (γ.comp_mem he) s (Disc.ReciprocityFractions.back (u := fun x => ∏ c ∈ s, (e x - c)) γ hs fun i => Disc.ReciprocityFractions.ofEq (Disc.ReciprocityFractions.gen i) (by ext; simp [q])) 0 (by simp)
    fun c => by simpa [add_smul, Set.indicator, Pi.add_def, dist_eq_norm, Pi.sub_def] using ev (c + D.o ∘ b)
  have E := funext (idx.surjective.forall.2 fun a =>
    (principalPart_eq_shnirelman (G := fun x => F (x + L.cen b)) hF _).symm.trans (((D.cauchy h k (γ.comp_mem hg)).2 a).symm.trans (H.2 a)))
  rw [(key hg he s hs (D.o ∘ b) ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (D.norm_o _).trans_le (norm_type_le ..)) ev).2]
  refine (congrFun ((congrArg _ E).trans ((D.isSampleSet_torus d 0).op_principalPart (admissible_radius_zero (-b)) .one ?_ H.1)) _).trans (principalPart_eq_shnirelman (fun y _ => ?_) _).symm
  · rintro _ ⟨y, o, rfl⟩
    have := (admissible_radius_zero (-b)).mapsTo o
    rw [LT.aff_one, x_add] at this ⊢; exact ⟨_, this, rfl⟩
  · rw [LT.aff_one, x_add, up_x]; simp only [Pi.add_def, q, comp_apply]; simp

def lg (y : d → C.X) (s : d × Fin (f - 1)) : ℂ_[p] := C.q (U.e (n + 1 + s.2)) (y s.1) / C.q (U.e (n + 1 + s.2)) D.ξ

theorem eval_lg_mem_hol (Q : MvPolynomial (d × Fin (f - 1)) ℂ_[p]) : (fun y => Q.eval (D.lg y)) ∈ (C.D.power d).hol := by
  induction Q using MvPolynomial.induction_on with
  | C c => simpa using Disc.ReciprocityFractions.cmem c
  | add _ _ a b => simpa [Pi.add_def] using add_mem a b
  | mul_X _ s a =>
    simpa [Pi.mul_def, lg, div_eq_inv_mul] using mul_mem a
      (hol_eval (Disc.ReciprocityFractions.smul_mem_hol (C.q (U.e (n + 1 + s.2)) D.ξ)⁻¹ (Disc.mem_hol (C.q_mem (U.e (n + 1 + s.2))))) s.1)

theorem sum_cosets {x : d → K₀} (hx : ‖x‖ ≤ 1) {R} (R0 : (p : ℝ)⁻¹ ^ h ≤ R) (R1 : R ≤ 1) :
    (closedBall x R).indicator (1 : (d → K₀) → ℂ_[p]) = ∑ b : d → TruncatedWittVector p h κ,
      (closedBall x R).indicator (1 : (d → K₀) → ℂ_[p]) (D.o ∘ rep b) • (closedBall (D.o ∘ rep b) ((p : ℝ)⁻¹ ^ h)).indicator 1 := by
  classical
  have := LF.ultra p K₀
  ext c
  trans (closedBall x R).indicator 1 c * ∑ b : d → TruncatedWittVector p h κ, if ‖c - D.o ∘ rep b‖ ≤ (p : ℝ)⁻¹ ^ h then 1 else 0
  · by_cases o : c ∈ closedBall x R
    · choose a e using fun i => D.onto (c i) ((norm_le_pi_norm c i).trans (nle ((mem_closedBall_iff_norm.1 o).trans R1) hx))
      simp only [pi_norm_le_iff_of_nonneg (ppos (p := p) h).le, Pi.sub_apply, ← e, comp_apply, ← map_sub, norm_o, norm_type_le_iff,
        dvd_iff_truncate, truncate_rep, ← funext_iff]
      simp
    · simp [Set.indicator_of_notMem o]
  rw [Finset.mul_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Pi.smul_apply, Set.indicator, mem_closedBall_iff_norm, Pi.one_apply, smul_eq_mul]
  by_cases o : ‖c - D.o ∘ rep b‖ ≤ (p : ℝ)⁻¹ ^ h
  · simp only [← norm_add_iff (a := D.o ∘ rep b - x) (o.trans R0), sub_add_sub_cancel']
  · simp only [if_neg o, mul_zero]

theorem tv_closedBall_indicator {x : d → K₀} (hx : ‖x‖ ≤ 1) {R} (R0 : 0 < R) (R1 : R ≤ 1) (Q : MvPolynomial (d × Fin (f - 1)) ℂ_[p]) (k : d →₀ ℕ) (a) :
    D.c (PowerCoverFraction C (U.e n) D.ξ k ((closedBall x R).indicator 1) (fun y => Q.eval (D.lg y)) a) = (∏ i, ((p : Ω) ^ (n / f)) ^ (k i + 1)) *
      L.tv n (fun b => D.c ((closedBall x R).indicator 1 (D.o ∘ b)) * Q.eval₂ D.c (movingEmbeddings L n b)) k (idx a) := by
  classical
  let Ψ (z : d × Fin (f - 1) → Ω) := if ∀ i, ‖z (i, ⟨0, by have := L.two_le; omega⟩) - D.c (U.e (n + 1) (x i))‖ ≤ R then Q.eval₂ D.c z else 0
  have E b z (o : ‖z‖ ≤ R) : Ψ (movingEmbeddings L n b + z) = D.c ((closedBall x R).indicator 1 (D.o ∘ b)) * Q.eval₂ D.c (movingEmbeddings L n b + z) := by
    simp only [Ψ, Pi.add_apply, add_sub_right_comm, norm_add_iff ((norm_le_pi_norm z _).trans o), zz_apply_eq_type, ← D.e_o, add_zero, ← map_sub,
      D.norm_c, LF.norm_emb]
    simp [Set.indicator, dist_eq_norm, pi_norm_le_iff_of_nonneg R0.le]
  have sm := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_prime_lt_one₆ (p := p))).eventually_le_const R0
  have H : Ana L n Ψ := sm.mono fun h o b => by
    obtain ⟨S, c, e⟩ := ser_poly ((p : ℝ)⁻¹ ^ h) (D.c ((closedBall x R).indicator 1 (D.o ∘ b)) •
      (Q.map D.c).eval₂ MvPolynomial.C fun s => .C (movingEmbeddings L n b s) + .X s)
    refine ⟨S, c, fun z l => (E b z (l.trans o)).trans (.trans ?_ (e z l))⟩
    simp only [MvPolynomial.smul_eval, ← MvPolynomial.eval_assoc]; simp [comp_def, Pi.add_def]
  obtain ⟨h, o, tv, ls⟩ := (sm.and (H.tv.and (log_small L n d R0))).exists
  have E0 b := E b 0 (by simpa using R0.le)
  simp only [add_zero] at E0
  conv_lhs => rw [D.sum_cosets h hx o R1, fr_sum D.base _ (D.eval_lg_mem_hol Q) _ _ fun _ => indicator_closedBall_mem_schwartz _ (ppos h)]
  rw [← funext E0, tv, Tot, Finset.mul_sum]
  refine (map_sum (AddMonoidHom.mk' (fun α : M p d => D.c (α a)) (by simp)) ..).trans (Finset.sum_congr rfl fun b _ => ?_)
  have p0 : ∏ i, ((p : Ω) ^ (n / f)) ^ (k i + 1) ≠ 0 := by simp [Finset.prod_eq_zero_iff, D.p_ne]
  rw [D.res_eq h k (mul_mem (Disc.ReciprocityFractions.cmem ((∏ i, ((p : ℂ_[p]) ^ (n / f)) ^ (k i + 1))⁻¹ * (closedBall x R).indicator 1 (D.o ∘ rep b)))
    (D.eval_lg_mem_hol Q)) _ fun y hy => ?_]
  · simp only [PowerCoverFraction]
    rw [← (fractionHypotheses_power D.base k (indicator_closedBall_mem_schwartz _ (ppos h)) (D.eval_lg_mem_hol Q)).mul_frac (Disc.ReciprocityFractions.cmem _), Disc.mul_const]
    simp [mul_assoc, p0]
  have lo (y : d → C.X) : L.log n (D.x ∘ y) = D.c ∘ D.lg y := by
    ext s; simp [P.Cover.log, ← D.x_ξ, D.q_eq, lg, mul_div_mul_left, D.p_ne]
  rw [frac_add, log_add, E _ _ (ls _ fun i => (hy i).le), ← log_add, x_add, lo, ← MvPolynomial.eval₂_comp]
  simp [Lo_apply, D.q_eq, mul_pow, Finset.prod_mul_distrib]; ring

theorem pull_pow (D : Bridge U C L n) (s : ℕ) (α : M p d) {a b : Rec.Pole p d} (e : b.e = p ^ (f * s) • a.e) :
    (C.D.power d).pull (C.D.power d) ((p : K₀) ^ s • ·) α b = α a := by
  have q0 : p ^ (f * s) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have S (a : Rec.Pole p d) : (C.D.power d).pull (C.D.power d) ((p : K₀) ^ s • ·) (.single a) =
      .single ⟨p ^ (f * s) • a.e, fun i => nsmul_pos (a.pos i) q0⟩ := by
    simp only [← Disc.inv_pows (D := C.D.power d)]
    rw [(adic_smul (norm_pos_iff.1 (by rw [norm_pow, LF.norm_p p]; exact ppos s))).pull_inv (Disc.isSys_pows a)]
    refine congrArg _ (funext₂ fun i y => D.c.injective ?_)
    change D.c (C.D.T ((p : K₀) ^ s • y i) () (a.e i)) = D.c (C.D.T (y i) () (p ^ (f * s) • a.e i))
    rw [AddChar.map_nsmul_eq_pow, map_pow, coordinate_eq_teichmuller_pow, coordinate_eq_teichmuller_pow, ← map_natCast D.o, ← map_pow D.o, D.smul, L.c_ppow]
    induction p ^ (f * s) <;> simp [pow_succ, mul_fracPow, *]
  have := Div.hasSum_apply (((C.D.power d).pull (C.D.power d) ((p : K₀) ^ s • ·)).hasSum α.hasSum_single) b
  refine (this.unique (hasSum_single a fun c o => ?_)).trans ?_ <;>
    simp only [map_smul, S, ZeroAtInftyContinuousMap.smul_apply, M.single_apply, Pole.ext_iff, e]
  · rw [if_neg fun e => o (Pole.ext (funext fun i => Subtype.ext (nsmul_right_injective q0 (congrArg Subtype.val (congrFun e i)).symm))), smul_zero]
  · simp

theorem testVector_eq {s m : ℕ} (hm : m ≠ 0) (x : d → K₀) (hx : ∀ a, ‖(p : K₀) ^ s * x a‖ ≤ 1) (w : d → Emb p K₀ → ℕ)
    (α : P.Phase.Idx p d) (β : Rec.Pole p d) (e : ∀ a, (β.e a : ℚ) = p ^ (f * s) * α.1 a) :
    D.c (PowerCoverFraction C (U.e n) D.ξ (w · (U.e n)) ((closedBall x ‖(m : K₀)‖).indicator 1)
      (fun y => ∏ a, ∏ τ ∈ {U.e n}ᶜ, (C.q τ (y a) / C.q τ D.ξ) ^ w a τ) β) =
    (∏ a, ((p : Ω) ^ s * p ^ (n / f)) ^ (w a (U.e n) + 1)) * L.tv n (fun y => ∏ a, if ‖D.o (y a) / p ^ s - x a‖ ≤ ‖(m : K₀)‖ then
      ∏ i : Fin (f - 1), (B.type L.τ₀ (n + 1 + i) (y a) / p ^ s) ^ w a (U.e (n + 1 + i)) else 0)
      (Finsupp.equivFunOnFinite.symm fun a => w a (U.e n)) α := by
  have := LF.ultra p K₀
  have := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K₀).injective
  obtain ⟨α, rfl⟩ := idx.surjective α
  have p0 : (p : K₀) ^ s ≠ 0 := by simp [(Fact.out : p.Prime).ne_zero]
  have R0 : 0 < ‖(p : K₀) ^ s‖ * ‖(m : K₀)‖ := mul_pos (norm_pos_iff.2 p0) (by simpa)
  let Q : MvPolynomial (d × Fin (f - 1)) ℂ_[p] := ∏ a, ∏ i : Fin (f - 1), (.X (a, i) * .C ((p : ℂ_[p]) ^ s)⁻¹) ^ w a (U.e (n + 1 + i))
  have T := D.tv_closedBall_indicator (x := (p : K₀) ^ s • x) ((pi_norm_le_iff_of_nonneg zero_le_one).2 hx) R0
    (by simpa using IsUltrametricDist.norm_natCast_le_one K₀ (p ^ s * m)) Q (Finsupp.equivFunOnFinite.symm fun a => w a (U.e n)) α
  have S := fr_smul D.base (w · (U.e n)) (indicator_closedBall_mem_schwartz ((p : K₀) ^ s • x) R0) (D.eval_lg_mem_hol Q) p0
  have I : (closedBall ((p : K₀) ^ s • x) (‖(p : K₀) ^ s‖ * ‖(m : K₀)‖)).indicator 1 ∘ ((p : K₀) ^ s • ·) =
      (closedBall x ‖(m : K₀)‖).indicator (1 : (d → K₀) → ℂ_[p]) := by
    ext; simp only [comp_apply, Set.indicator, mem_closedBall, dist_smul₀, mul_le_mul_iff_right₀ (norm_pos_iff.2 p0), Pi.one_apply]
  rw [show (fun y : d → C.X => ∏ a, ∏ τ ∈ {U.e n}ᶜ, (C.q τ (y a) / C.q τ D.ξ) ^ w a τ) = (fun y => Q.eval (D.lg y)) ∘ ((p : K₀) ^ s • ·) by
      ext; simp [Q, lg, U.prod_compl, C.q_smul, mul_div_assoc, mul_comm _ ((p : ℂ_[p]) ^ s)⁻¹, (Fact.out : p.Prime).ne_zero],
    ← I, S, ZeroAtInftyContinuousMap.smul_apply, D.pull_pow s _ (a := α) (funext fun a => Subtype.ext ((e a).trans (by simp; rfl))),
    smul_eq_mul, map_mul]
  refine (congrArg _ T).trans ((mul_assoc ..).symm.trans (congrArg₂ (· * L.tv n · _ _) (by simp [mul_pow, Finset.prod_mul_distrib]) (funext fun b => ?_)))
  have I := congrFun I (((p : K₀) ^ s)⁻¹ • (D.o ∘ b))
  rw [comp_apply, smul_inv_smul₀ p0] at I
  rw [I, Fintype.prod_ite_zero]
  simp [Set.indicator, dist_eq_norm, pi_norm_le_iff_of_nonneg, Q, div_eq_mul_inv, mul_comm, zz_apply_eq_type]

end Bridge

end ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
