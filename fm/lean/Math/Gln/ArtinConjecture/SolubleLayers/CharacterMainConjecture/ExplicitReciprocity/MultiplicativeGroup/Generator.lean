import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.MultiplicativeGroup.CharacterCover
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Statement
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Division.Main
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Families.Hartogs
open Filter Topology
open scoped Nat
namespace ArtinSoluble.C.Rec.MultiplicativeGroup
variable {p : ℕ} [hp : Fact p.Prime] {K ι X : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  [Fintype ι] [DecidableEq ι] {Ψ : K → ℂ_[p]}

theorem mul_frac_root {D : Disc p ι X} {f : ι → X → ℂ_[p]} {v : K → X} (h : D.FractionHypotheses f v Ψ 1 1) (idem : Ψ * Ψ = Ψ) (g : D.hol) {Ψ'}
    (h' : D.FractionHypotheses f v Ψ' 1 1) (val : ∀ a, g.1 (v a) * Ψ a = Ψ' a) {m : ℕ} (hm : m ≠ 0)
    (H : ∀ (A : Type) [CommRing A] (θ : D.hol →+* A), (∀ i, θ ⟨f i, h.zeros.mem i⟩ = 0) →
      (∀ u : D.hol, (∀ a, Ψ a ≠ 0 → u.1 (v a) ≠ 0) → IsUnit (θ u)) → θ g ^ m = 1) :
    D.mul g (D.frac f v Ψ 1 1) = D.frac f v Ψ' 1 1 := by
  have Z := h.zeros
  obtain ⟨e, g₀, hg, st, rfl, eq, res⟩ := Disc.FractionHypotheses.isFrac (D := D) (f := f) (v := v) (Ψ := Ψ) (u := g) (w := 1) { h with num := g.2 }
  rw [mul_one] at eq
  let J : Ideal D.hol := (D.ideal f).comap (LinearMap.toSpanSingleton D.hol _ e)
  obtain ⟨A, _, θ, ker⟩ : ∃ (A : Type) (_ : CommRing A) (θ : D.hol →+* A), ∀ u u', θ u = θ u' ↔ e * (u.1 - u'.1) ∈ D.ideal f :=
    ⟨_, inferInstance, Ideal.Quotient.mk J, fun _ _ => by rw [Ideal.Quotient.eq, mul_comm, Submodule.mem_comap, LinearMap.toSpanSingleton_apply, Subring.smul_def, smul_eq_mul, AddSubgroupClass.coe_sub]⟩
  have sm {a x} (ha : a ∈ D.hol) (hx : x ∈ D.ideal f) : a * x ∈ D.ideal f := (D.ideal f).smul_mem ⟨a, ha⟩ hx
  have root : θ g ^ m = 1 := (by
    refine H A θ (fun i => ?_) fun u hu => ?_
    · rw [← map_zero θ, ker]; exact sm st.mem (sub_mem (Submodule.subset_span ⟨i, rfl⟩) (zero_mem _))
    obtain ⟨y, hy, a⟩ := Z.exists_inverse st u.2 hu
    exact isUnit_iff_exists_inv'.2 ⟨θ ⟨y, hy⟩, by rw [← map_mul, ← map_one θ, ker, Subring.coe_mul, Subring.coe_one]; exact a⟩)
  have e1 : θ ⟨e, st.mem⟩ = θ 1 := by rw [ker, mul_sub]; simpa using Z.step_unique (Z.step_mul st st) st idem
  replace root := (ker ((⟨e, st.mem⟩ * ⟨g₀, hg⟩) ^ m) 1).1 (by
    rw [map_pow, map_mul, e1, ← map_mul, one_mul, (ker ⟨g₀, hg⟩ g).2 eq, root, map_one])
  simp only [Subring.coe_pow, Subring.coe_mul, Subring.coe_one] at root
  rw [h.mul_frac g.2, mul_one]
  refine (h'.frac_eq ⟨e * g₀, 1, one_mem _, ⟨mul_mem st.mem hg, ?_, st.fin.imp fun P a => ⟨a.1, fun i => ?_⟩⟩, funext fun a => ?_, by simp, by rwa [mul_one]⟩).symm
  · classical
    have : NeZero m := ⟨hm⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] m
    refine ⟨insert 0 (Polynomial.nthRootsFinset m 1), ?_⟩
    refine (congrArg (· ∈ D.ideal f) ?_).mpr (sm hg root)
    ext x
    have := hζ.pow_sub_pow_eq_prod_sub_mul ((e * g₀) x) 1 hm.bot_lt
    simp only [mul_one] at this
    rw [Finset.prod_insert (by simp [Polynomial.mem_nthRootsFinset hm.bot_lt, hm]), ← this]; simp [Subring.smul_def]; ring
  · rw [mul_comm e, mul_assoc]; exact sm hg (a.2 i)
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 eq
    have : e (v a) * (g₀ (v a) - g.1 (v a)) = 0 := (congrFun hc (v a)).symm.trans (by simp [Subring.smul_def, Z.zero])
    rw [← val]; simp only [Function.comp, Pi.mul_apply]; linear_combination this

theorem exp_sum {A σ : Type} [CommRing A] [Algebra ℚ A] (s : Finset σ) {f : σ → A} (h : ∀ i, IsNilpotent (f i)) :
    IsNilpotent.exp (∑ i ∈ s, f i) = ∏ i ∈ s, IsNilpotent.exp (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [Finset.sum_cons, Finset.prod_cons, IsNilpotent.exp_add_of_commute (.all _ _) (h i) (isNilpotent_sum fun i _ => h i), ih]

noncomputable def at' (a : Pole p ι) : M p ι →L[ℂ_[p]] ℂ_[p] :=
  LinearMap.mkContinuous ⟨⟨(· a), fun _ _ => rfl⟩, fun _ _ => rfl⟩ 1 fun α => M.norm_le_iff.1 (one_mul ‖α‖).ge a

variable (p K ι) in
structure Data where
  (G : Cover p K ι) (w : AddChar G.X ℂ_[p]) (c : Emb p K → ℂ_[p]) (z : P.Roots p) (U : Unif p K) (I : ι → Emb p K) (v : G.X)
  (mult : G.IsMult w c) (base : G.IsBase I v) (val : ∀ a : K, w (a • v) = psi z a)

namespace Data
variable (S : Data p K ι) (k : Emb p K → ℕ)

theorem bij : Function.Bijective S.I := bijective S.mult S.base.inj
theorem pre : Pre S.G.D S.w (MultiplicativeGroup.pre S.mult).choose := (MultiplicativeGroup.pre S.mult).choose_spec

noncomputable def wH (a : K) : S.G.D.hol := ⟨_, Disc.mem_hol (S.pre.mem a)⟩
noncomputable def tH (a : K) (M : ℕ) : S.G.D.hol := ⟨_, Disc.mem_hol (S.pre.tail_mem M a)⟩
noncomputable def qH (τ : Emb p K) : S.G.D.hol := ⟨_, Disc.mem_hol (S.G.q_mem τ)⟩
noncomputable def cH : ℂ_[p] →+* S.G.D.hol := (Pi.constRingHom _ _).codRestrict _ fun _ => Disc.const_mem trivial
@[simp] theorem constHol_apply (r x) : (S.cH r).1 x = r := rfl

theorem log_eq (a : K) (x) : tail 0 (S.w (a • x) - 1) * (S.w (a • x) - 1) = ∑ τ, S.c τ * τ a * S.G.q τ x := by
  simp [← padicLog_eq_tail_mul (S.pre.lt _), S.mult.log, S.G.q_smul, mul_assoc]

theorem logH (a : K) : S.tH a 0 * (S.wH a - 1) = ∑ τ, S.cH (S.c τ * τ a) * S.qH τ := by ext x; simp [tH, wH, qH, log_eq]
theorem tH_succ (a M) : S.tH a M = S.cH (lc M) + S.tH a (M + 1) * (S.wH a - 1) := by ext x; exact tail_succ (S.pre.lt _) M

noncomputable def fr (Ψ : K → ℂ_[p]) : M p ι := S.G.D.frac (fun i => S.G.q (S.I i) ^ (k (S.I i) + 1)) (fun a : K => a • S.v) Ψ 1 1

theorem fr_eq (Ψ) : S.fr k Ψ = S.G.frac S.I S.v Ψ fun τ => (k τ + 1 : ℕ) := by
  simp only [Cover.frac, Int.toNat_natCast, Int.toNat_neg_natCast, Finset.image_univ_of_surjective S.bij.2]; simp [fr]

theorem ok (h : IsSchwartz Ψ) {u} (hu : u ∈ S.G.D.hol) : S.G.D.FractionHypotheses (fun i => S.G.q (S.I i) ^ (k (S.I i) + 1)) (fun a : K => a • S.v) Ψ u 1 :=
  ⟨S.base.zeros.pow fun _ => Nat.succ_ne_zero _, h.1, h.2, hu, one_mem _, fun _ _ => one_ne_zero⟩

theorem fr_smul (h : IsSchwartz Ψ) (r : ℂ_[p]) : S.fr k (r • Ψ) = r • S.fr k Ψ := (S.ok k h (one_mem _)).frac_smul r

theorem lower (h : IsSchwartz Ψ) {j} (hj : j ≤ k) : S.G.D.mul (∏ τ, S.qH τ ^ j τ).1 (S.fr k Ψ) = S.fr (k - j) Ψ := by
  have e : (Matrix.diagonal fun i => S.G.q (S.I i) ^ j (S.I i)).mulVec (fun i => S.G.q (S.I i) ^ ((k - j) (S.I i) + 1)) =
      fun i => S.G.q (S.I i) ^ (k (S.I i) + 1) := funext fun i => by
    rw [Matrix.mulVec_diagonal, ← pow_add, ← add_assoc, Pi.sub_apply, Nat.add_sub_cancel' (hj _)]
  rw [fr, (S.ok k h (one_mem _)).mul_frac (Subtype.prop _), mul_one, ← e]
  refine Disc.FractionHypotheses.frac_congr (fun a b => ?_) (S.ok _ h (one_mem _)) (e ▸ S.ok k h (Subtype.prop _)) ?_
  · rw [Matrix.diagonal_apply]; split; exacts [pow_mem (S.qH _).2 _, zero_mem _]
  · simp [S.bij.prod_comp fun τ => S.G.q τ ^ j τ, qH]

noncomputable def W (a : K) : M p ι →L[ℂ_[p]] M p ι := S.G.D.exists_mulHom.choose ⟨_, Disc.holIn_mono inf_le_right (S.pre.mem (-a))⟩

theorem W_eq (a α) : S.W a α = S.G.D.mul (S.wH (-a)) α := S.G.D.exists_mulHom.choose_spec _ α

theorem norm_W (a α) : ‖S.W a α‖ ≤ ‖α‖ := by
  rw [W_eq, ← one_mul ‖α‖]; exact Disc.norm_mul_le (S.wH _).2 (Disc.mem_int.1 (Disc.holIn_mono inf_le_right (S.pre.mem (-a)))).2 α

noncomputable def co (a : K) : ℂ_[p] := ∏ τ, ((k τ)! : ℂ_[p])⁻¹ * (S.c τ * τ a) ^ k τ

set_option maxHeartbeats 400000 in
theorem translate (h : IsSchwartz Ψ) (idem : Ψ * Ψ = Ψ) (a : K) (h' : IsSchwartz fun y => psi S.z (-(a * y)) * Ψ y) :
    S.fr k (fun y => psi S.z (-(a * y)) * Ψ y) = S.W a (∑ j ∈ .Iic k, S.co j a • S.fr (k - j) Ψ) := by
  obtain ⟨E, hE⟩ : ∃ E, E = ∏ τ, ∑ j ∈ .range (k τ + 1), S.cH (j ! : ℂ_[p])⁻¹ * (S.cH (S.c τ * τ a) * S.qH τ) ^ j := ⟨_, rfl⟩
  have fin : S.G.D.IsFin (S.fr k Ψ) := (S.ok k h (one_mem _)).isFin
  let μ : S.G.D.hol →+ M p ι := .mk' (S.G.D.mul · (S.fr k Ψ)) fun x y => fin.add_mul x.2 y.2
  have h1 : μ E = ∑ j ∈ .Iic k, S.co j a • S.fr (k - j) Ψ := by
    rw [hE, Finset.prod_univ_sum, map_sum]
    refine Finset.sum_congr (by ext; simp [Pi.le_def]) fun j hj => ?_
    rw [← S.lower k h (Finset.mem_Iic.1 hj), ← Disc.mul_const (D := S.G.D), ← fin.mul_mul (Disc.const_mem trivial) (Subtype.prop _)]
    simp only [μ, AddMonoidHom.mk'_apply]
    refine congrArg (S.G.D.mul · _) (funext fun x => ?_)
    simp [co, Finset.prod_mul_distrib, mul_pow, mul_assoc]
  obtain ⟨B, hB⟩ := h.2.isCompact.isBounded.exists_norm_le
  obtain ⟨N, hN⟩ := (((tendsto_mul p a).norm.mul_const B).eventually_le_const (u := 1) (by simp)).exists
  rw [← h1, W_eq]
  refine (mul_frac_root (S.ok k h (one_mem _)) idem (S.wH (-a) * E) (S.ok k h' (one_mem _)) (fun y => ?_)
    (pow_ne_zero N hp.out.ne_zero) fun A _ θ z un => ?_).symm.trans (fin.mul_mul (S.wH _).2 E.2)
  · have : ∀ τ, S.G.q τ (y • S.v) = 0 := S.bij.2.forall.2 fun i => S.base.zeros.zero i y
    simp [hE, wH, qH, this, Finset.sum_range_succ', smul_smul, ← S.val]
  let _ : Algebra ℚ A := (θ.comp (S.cH.comp (Rat.castHom _))).toAlgebra
  have alg (r : ℚ) : algebraMap ℚ A r = θ (S.cH r) := rfl
  replace z : ∀ τ r, θ (S.cH r * S.qH τ) ^ (k τ + 1) = 0 := S.bij.2.forall.2 fun i r => by
    rw [← map_pow, mul_pow, map_mul]; exact mul_eq_zero_of_right _ (z i)
  have nil (a : K) : IsNilpotent (∑ τ, θ (S.cH (S.c τ * τ a) * S.qH τ)) := isNilpotent_sum fun τ _ => ⟨_, z τ _⟩
  have e1 : θ E = IsNilpotent.exp (∑ τ, θ (S.cH (S.c τ * τ a) * S.qH τ)) := by
    rw [exp_sum _ fun τ => ⟨_, z τ _⟩, hE, map_prod]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [IsNilpotent.exp_eq_sum (z τ _)]; simp [Algebra.smul_def, alg]
  have e2 := congrArg θ (S.logH (p ^ N * a))
  rw [map_mul, map_sum] at e2
  have u := un (S.tH (p ^ N * a) 0) fun y hy => by
    simp only [tH, smul_smul, S.val, psi_eq_one ((norm_mul_le_of_le le_rfl (hB y (subset_tsupport _ hy))).trans hN)]
    rw [tail_succ (by simp)]; simp [lc]
  have e3 := exp_log ((u.isNilpotent_unit_mul_of_commute_iff (.all _ _)).1 (e2 ▸ nil _)) (θ ∘ S.tH (p ^ N * a)) fun M => by
    simp only [Function.comp, alg, ← map_mul, ← map_add, ← tH_succ]
  have e4 := exp_sum (.range (p ^ N)) fun _ => nil a
  rw [Finset.prod_const, Finset.sum_const, Finset.card_range, ← e1] at e4
  rw [Function.comp, e2, map_sub, map_one, add_sub_cancel] at e3
  have e5 : θ E ^ p ^ N = θ (S.wH (p ^ N * a)) := by
    rw [← e3, ← e4, Finset.smul_sum]; exact congrArg _ (Finset.sum_congr rfl fun _ _ => by simp; ring)
  rw [map_mul, mul_pow, e5, ← map_pow, ← map_mul, ← map_one θ]
  congr 1; ext x
  change ch K S.w x (-a) ^ p ^ N * ch K S.w x (p ^ N * a) = 1
  rw [char_pow, ← AddChar.map_add_eq_mul]; simp

noncomputable def Fr (Ψ : K → ℂ_[p]) : M p ι := S.fr k (fourier S.z Ψ)
noncomputable def ball (a : K) (N : ℕ) : K → ℂ_[p] := Set.indicator {y | ‖y - a‖ ≤ ‖S.U.π‖ ^ N} 1
noncomputable def dual (N : ℕ) : K → ℂ_[p] := Set.indicator {y | ∀ a : K, ‖a‖ ≤ ‖S.U.π‖ ^ N → psi S.z (a * y) = 1} 1

theorem isSchwartz_ball (a N) : IsSchwartz (S.ball a N) := LF.isSchwartz_indicator_ball a (pow_pos (norm_pos_iff.2 S.U.ne) N)
theorem dual_idem (N) : S.dual N * S.dual N = S.dual N := by rw [dual, ← Set.inter_indicator_one, Set.inter_self]

theorem Fr_ball (a N) : (IsSchwartz fun y => psi S.z (-(a * y)) * S.dual N y) ∧
    ∀ k, S.Fr k (S.ball a N) = (((p : ℂ_[p]) ^ S.U.f) ^ N)⁻¹ • S.fr k fun y => psi S.z (-(a * y)) * S.dual N y := by
  classical
  have e : fourier S.z (S.ball a N) = (((p : ℂ_[p]) ^ S.U.f) ^ N)⁻¹ • fun y => psi S.z (-(a * y)) * S.dual N y := by
    rw [ball, ← zpow_natCast, fourier_ball]; ext; simp [dual, Set.indicator_apply]
  have := LF.isSchwartz_smul (((p : ℂ_[p]) ^ S.U.f) ^ N) ((S.isSchwartz_ball a N).fourier (z := S.z))
  rw [e, smul_inv_smul₀ (by simp [hp.out.ne_zero])] at this
  exact ⟨this, fun k => by rw [Fr, e, S.fr_smul k this]⟩

theorem Fr_zero (N) : IsSchwartz (S.dual N) ∧ ∀ k, S.Fr k (S.ball 0 N) = (((p : ℂ_[p]) ^ S.U.f) ^ N)⁻¹ • S.fr k (S.dual N) := by
  simpa [psi_eq_one] using S.Fr_ball 0 N

theorem Fr_expand (a N) : S.Fr k (S.ball a N) = ∑ j ∈ .Iic k, S.co j a • S.W a (S.Fr (k - j) (S.ball 0 N)) := by
  rw [(S.Fr_ball a N).2, S.translate k (S.Fr_zero N).1 (S.dual_idem N) a (S.Fr_ball a N).1]
  simp only [(S.Fr_zero N).2, map_sum, map_smul, Finset.smul_sum, smul_smul, mul_comm]

theorem Fr_shift (a N) : S.Fr 0 (S.ball a N) = S.W a (S.Fr 0 (S.ball 0 N)) := by
  rw [Fr_expand, show Finset.Iic (0 : Emb p K → ℕ) = {0} by ext; simp]; simp [co]

theorem Fr_scale (N : ℕ) : ∃ r ∈ CompletedUnramifiedField p K, ‖r‖ = (‖S.U.π‖ ^ ∑ τ, k τ) ^ N ∧ S.Fr k (S.ball 0 N) = r • S.G.act (S.U.π ^ N) (S.fr k (S.dual 0)) := by
  classical
  have ne := pow_ne_zero N S.U.ne
  have := Cover.FractionHypotheses.act_frac (k := fun τ => (k τ + 1 : ℕ)) ⟨S.base, (S.Fr_zero 0).1, by simp, .inr fun τ n => (n (S.bij.2 τ)).elim⟩ ne
  have e : (fun x => S.dual 0 (S.U.π ^ N * x)) = S.dual N := funext fun y => by
    simp only [dual, Set.indicator_apply]
    refine if_congr ((Equiv.mulRight₀ _ ne).forall_congr fun a => ?_) rfl rfl
    simp [mul_assoc, pow_pos (norm_pos_iff.2 S.U.ne) N]
  rw [← fr_eq, ← fr_eq, e] at this
  simp only [algChar, zpow_natCast] at this
  refine ⟨(((p : ℂ_[p]) ^ S.U.f) ^ N)⁻¹ * ∏ τ : Emb p K, τ (S.U.π ^ N) ^ (k τ + 1),
    mul_mem (inv_mem_Wf (pow_mem (pow_mem (natCast_mem _ _) _) _)) (prod_mem fun _ _ => pow_mem (LF.emb_mem_Wf _ _) _), ?_, ?_⟩
  · simp [norm_emb, LF.norm_p p ℂ_[p], Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib]
    linear_combination (‖S.U.π‖ ^ ∑ τ, k τ) ^ N * congrArg (· ^ N) S.U.norm_pow
  · rw [this, mul_smul, smul_inv_smul₀ (by simp [Finset.prod_eq_zero_iff, S.U.ne]), (S.Fr_zero N).2]

open Matrix in
theorem integral₀ : ∃ C ∈ CompletedUnramifiedField p K, ‖C‖ * rootDisc p K = 1 ∧ ∀ a, ((C / ∏ τ, S.c τ) • S.fr 0 (S.dual 0)) a ∈ CompletedUnramifiedIntegers p K := by
  obtain ⟨B, int, hB⟩ := exists_intBasis p K
  set N := of fun σ τ : Emb p K => σ (B τ)
  refine ⟨N.det⁻¹, inv_mem_Wf (det_mem fun _ _ => LF.emb_mem_Wf _ _), by rw [norm_inv, hB, inv_mul_cancel₀ rootDisc_pos.ne'], ?_⟩
  let P (j : ι) (x : S.G.X) := S.w (B (S.I j) • x) - 1
  have mP (j) : P j ∈ S.G.D.holIn (CompletedUnramifiedIntegers p K) := sub_mem (S.pre.mem _) (one_mem _)
  have span {a : K} (ha : ‖a‖ ≤ 1) : ∃ A : ι → S.G.D.int, ∀ x, S.w (a • x) - 1 = ∑ j, (A j).1 x * P j x :=
    let ⟨A, e⟩ := S.pre.span B ((int a).1 ha); ⟨A ∘ S.I, fun x => (e x).trans (S.bij.sum_comp _).symm⟩
  have sys : S.G.D.IsSys P := by
    obtain ⟨b, H⟩ := MultiplicativeGroup.pre S.mult
    obtain ⟨n, hn⟩ := (eventually_all.2 fun i => (tendsto_mul p (b i)).norm.eventually_le_const (u := 1) (by simp)).exists
    choose A hA using fun i => span (hn i)
    refine ⟨fun j => Disc.holIn_mono inf_le_right (mP j), _, LF.norm_p_lt p ℂ_[p], ⟨fun _ => p ^ n • 1, fun _ => nsmul_pos one_pos (pow_ne_zero n hp.out.ne_zero)⟩,
      of fun i j => A i j, norm_nonneg _, fun i j => (A i j).2, fun i x => ?_⟩
    have e (n : ℕ) : S.G.D.T ((p : K) ^ n • x) i 1 = S.G.D.T x i 1 ^ p ^ n := by
      induction n with | zero => simp | succ n ih => rw [pow_succ', mul_smul, H.frob, ih, pow_succ, pow_mul]
    have := (H.tilts ((p : K) ^ n • x) i).near 0
    rw [ppow_nil, e, pow_zero, div_one, character_apply_eq_smul, smul_smul, mul_comm, hA] at this
    simpa only [Disc.pows, AddChar.map_nsmul_eq_pow, mulVec, dotProduct, Finset.sum_apply, Pi.mul_apply, of_apply] using this
  obtain ⟨Q, dQ, hQ⟩ : ∃ Q : Matrix ι ι ℂ_[p], Q.det = (∏ τ, S.c τ) * N.det ∧ ∀ x, Q *ᵥ (fun i => S.G.q (S.I i) x) = fun j => tail 0 (P j x) * P j x :=
    ⟨(diagonal S.c * N)ᵀ.submatrix (Equiv.ofBijective _ S.bij) (Equiv.ofBijective _ S.bij), by rw [det_submatrix_equiv_self, det_transpose, det_mul, det_diagonal],
      fun x => funext fun j => by rw [S.log_eq, ← S.bij.sum_comp]; exact Finset.sum_congr rfl fun i _ => congrArg (· * _) (diagonal_mul S.c N _ _)⟩
  have un : IsUnit Q.det := dQ ▸ (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun τ _ => S.mult.c_ne τ) (norm_pos_iff.1 (hB ▸ rootDisc_pos))).isUnit
  let A : Matrix ι ι (S.G.X → ℂ_[p]) := (Pi.constRingHom _ _).mapMatrix Q⁻¹ * diagonal fun j => (S.tH (B (S.I j)) 0).1
  have eA : A *ᵥ P = fun i => S.G.q (S.I i) ^ (0 + 1) := by
    ext i x
    have := congrArg (fun y => (Q⁻¹ *ᵥ y) i) (hQ x)
    simp only [mulVec_mulVec, nonsing_inv_mul _ un, one_mulVec] at this
    simp [this, A, mulVec, dotProduct, tH, P, mul_assoc]
  have t0 : tail 0 (0 : ℂ_[p]) = 1 := by rw [tail_succ (by simp)]; simp [lc]
  have one (y : K) (h : ∀ i, P i (y • S.v) = 0) : (∏ j, S.tH (B (S.I j)) 0).1 (y • S.v) = 1 := by simp only [P] at h; simp [tH, h, t0]
  have dA : A.det = (fun _ => Q.det⁻¹) * (∏ j, S.tH (B (S.I j)) 0).1 := by rw [det_mul, ← RingHom.map_det]; ext; simp
  have eZ : Set.indicator {y : K | ∀ i, P i (y • S.v) = 0} 1 = S.dual 0 := congrArg (Set.indicator · 1) (Set.ext fun y => ⟨fun h a ha => by
      obtain ⟨A, e⟩ := span (a := a) (by simpa using ha)
      simpa [h _, smul_smul, S.val, sub_eq_zero] using e (y • S.v), fun h i => by
      simp only [P, smul_smul, S.val, sub_eq_zero]
      exact h _ (by rw [pow_zero, int]; intro τ; rw [B.repr_self_apply]; split <;> simp)⟩)
  have ok := S.ok 0 (S.Fr_zero 0).1 (one_mem _)
  have := sys.inv_eq_frac (A := A) (v := fun a : K => a • S.v) (fun i j => by simp only [A, mul_diagonal]; exact (S.cH _ * S.tH _ 0).2)
    (by rw [eA]; exact ok.zeros) fun y h => by rw [dA, Pi.mul_apply, one y h]; simpa using un
  rw [eA, eZ, ← mul_one A.det, dA] at this
  replace this := this.trans (ok.mul_frac (mul_mem (Disc.const_mem trivial) (Subtype.prop _))).symm
  rw [ok.isFin.mul_mul (Disc.const_mem trivial) (Subtype.prop _), Disc.mul_const, mul_frac_root ok (S.dual_idem 0) _ ok ?_ one_ne_zero, dQ, _root_.mul_inv_rev] at this
  · rw [fr, div_eq_mul_inv, ← this]; exact sys.inv_mem mP
  · intro R _ θ z u
    replace z : ∀ τ, θ (S.qH τ) = 0 := S.bij.2.forall.2 fun i => by simpa [qH] using z i
    rw [pow_one, map_prod]
    refine Finset.prod_eq_one fun j _ => ?_
    have u := u (S.tH (B (S.I j)) 0) fun y hy => by
      rw [← eZ] at hy
      exact ne_zero_of_eq_one ((congrArg (tail 0) (Set.mem_of_indicator_ne_zero hy j)).trans t0)
    have : θ (S.wH (B (S.I j)) - 1) = 0 := by rw [← u.mul_right_eq_zero, ← map_mul, logH]; simp [z]
    rw [tH_succ, map_add, map_mul, this]; simp [lc]
  · intro y
    by_cases h : ∀ i, P i (y • S.v) = 0
    · rw [one y h, one_mul]
    · rw [← eZ, Set.indicator_of_notMem (by exact h), mul_zero]

theorem integral {r : ℂ_[p]} (h : ∀ b, (r • S.fr 0 (S.dual 0)) b ∈ CompletedUnramifiedIntegers p K) (a N b) : (r • S.Fr 0 (S.ball a N)) b ∈ CompletedUnramifiedIntegers p K := by
  have cl {σ : Type} {f : σ → ℂ_[p]} {y} (s : HasSum f y) (m : ∀ i, f i ∈ CompletedUnramifiedIntegers p K) : y ∈ CompletedUnramifiedIntegers p K := s.tsum_eq ▸ tsum_mem IsRingOfIntegersOfClosed.closed m
  obtain ⟨u, u1, u2, e⟩ := S.Fr_scale 0 N
  rw [Fr_shift, ← map_smul, e, smul_comm, ← map_smul _ r, W_eq]
  refine cl (Disc.hasSum_mul (Disc.holIn_mono inf_le_right (S.pre.mem (-a))) _ b) fun i =>
    mul_mem (Disc.coeff_mem IsRingOfIntegersOfClosed.closed (S.pre.mem _) i) ((CompletedUnramifiedIntegers p K).mul_mem (x := u) ⟨u1, by simp [u2]⟩ ?_)
  refine cl (((M.hasSum_single _).mapL (S.G.act _)).mapL (at' (b.add i))) fun j => ?_
  rw [map_smul, map_smul]; exact mul_mem (h j) (S.G.isOver_act (pow_ne_zero N S.U.ne) j _)

theorem Fr_add {Φ} (h : IsSchwartz Ψ) (h' : IsSchwartz Φ) (r : ℂ_[p]) : S.Fr k (r • Ψ + Φ) = r • S.Fr k Ψ + S.Fr k Φ := by
  rw [Fr, Fr, LF.fourier_add, LF.fourier_smul, ← S.fr_smul k h.fourier]
  exact (S.ok k (LF.isSchwartz_smul r h.fourier) (one_mem _)).frac_add (S.ok k h'.fourier (one_mem _))

noncomputable def step (s : Finset K) (N : ℕ) (f : K → ℂ_[p]) : K → ℂ_[p] := ∑ a ∈ s, f a • S.ball a N

theorem isSchwartz_step (s N f) : IsSchwartz (S.step s N f) :=
  Finset.sum_induction _ IsSchwartz (fun _ _ => LF.isSchwartz_add) LF.isSchwartz_zero fun _ _ => LF.isSchwartz_smul _ (S.isSchwartz_ball _ _)

theorem Fr_step (s N f) : S.Fr k (S.step s N f) = ∑ a ∈ s, f a • S.Fr k (S.ball a N) := by
  induction s using Finset.cons_induction with
  | empty => simpa [step] using S.Fr_add k LF.isSchwartz_zero LF.isSchwartz_zero 1
  | cons a s ha ih => rw [Finset.sum_cons, ← ih, ← S.Fr_add k (S.isSchwartz_ball _ _) (S.isSchwartz_step ..), step, Finset.sum_cons, step]

theorem radii : Tendsto (fun N : ℕ => ‖S.U.π‖ ^ N) atTop (𝓝[>] 0) := tendsto_pow_atTop_nhdsWithin_zero_of_lt_one (norm_pos_iff.2 S.U.ne) S.U.lt

theorem norm_Fr (h : IsSchwartz Ψ) {ε : ℝ} (b : ∀ a, ‖Ψ a‖ ≤ ε) : ‖S.Fr 0 Ψ‖ ≤ ‖S.fr 0 (S.dual 0)‖ * ε := by
  obtain ⟨N, s, -, e : Ψ = S.step s N Ψ⟩ := (S.radii.eventually h.exists_sum).exists
  obtain ⟨u, -, u2, e'⟩ := S.Fr_scale 0 N
  rw [e, Fr_step]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (b 0))) fun a _ => ?_
  grw [norm_smul, Fr_shift, norm_W, e', norm_smul, S.G.norm_act (pow_ne_zero N S.U.ne), u2, b]; simp [mul_comm]

def Fine (s : ℕ → Finset K) : Prop := ∀ δ > 0, ∀ᶠ N in atTop, ∀ y, ∃ y', ‖y - y'‖ < δ ∧ ∀ f : K → ℂ_[p], (∀ a, 1 < ‖a‖ → f a = 0) → S.step (s N) N f y = f y'

theorem exists_fine : ∃ s, S.Fine s := (S.radii.eventually (S.isSchwartz_ball 0 0).exists_sum).choice.imp fun s hs δ hδ => by
  have := LF.ultra p K
  filter_upwards [hs, (S.radii.mono_right nhdsWithin_le_nhds).eventually_lt_const hδ] with N ⟨pw, e⟩ lt y
  by_cases h : ∃ a ∈ s N, ‖y - a‖ ≤ ‖S.U.π‖ ^ N
  · obtain ⟨a, ha, l⟩ := h
    refine ⟨a, l.trans_lt lt, fun f _ => ?_⟩
    rw [step, Finset.sum_apply, Finset.sum_eq_single_of_mem a ha fun b hb n => ?_]
    · simp [ball, l]
    have : ¬ ‖y - b‖ ≤ ‖S.U.π‖ ^ N := fun l' => (pw hb ha n).not_ge ((LF.norm_sub_le_max b y a).trans (max_le (by rwa [norm_sub_rev]) l))
    simp [ball, this]
  have z (f) : S.step (s N) N f y = 0 := by
    rw [step, Finset.sum_apply]; exact Finset.sum_eq_zero fun b hb => by simp [ball, show ¬ _ from fun l => h ⟨b, hb, l⟩]
  exact ⟨y, by simpa, fun f hf => (z f).trans (hf y (by simpa [ball] using (congrFun e y).trans (z _))).symm⟩

variable {S} {s : ℕ → Finset K}

theorem Fine.cauchy (hs : S.Fine s) {f : K → ℂ_[p]} (c : Continuous f) (z : ∀ a, 1 < ‖a‖ → f a = 0) : CauchySeq fun N => S.Fr 0 (S.step (s N) N f) := by
  have := LF.proper p K
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨η, hη, lt⟩ := exists_pos_mul_lt hε ‖S.fr 0 (S.dual 0)‖
  obtain ⟨δ, hδ, u⟩ := Metric.uniformContinuous_iff.1 ((HasCompactSupport.intro (isCompact_closedBall (0 : K) 1) (by simpa using z)).uniformContinuous_of_continuous c) η hη
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hs δ hδ)
  simp only [dist_eq_norm] at u ⊢
  have near (n) (hn : N ≤ n) (y) : ‖f y - S.step (s n) n f y‖ ≤ η := let ⟨_, a, b⟩ := hN n hn y; b f z ▸ (u a).le
  refine ⟨N, fun n hn => lt_of_le_of_lt ?_ lt⟩
  rw [sub_eq_neg_add, ← neg_one_smul ℂ_[p], ← S.Fr_add 0 (S.isSchwartz_step ..) (S.isSchwartz_step ..)]
  refine S.norm_Fr (LF.isSchwartz_add (LF.isSchwartz_smul _ (S.isSchwartz_step ..)) (S.isSchwartz_step ..)) fun y => ?_
  rw [neg_one_smul, neg_add_eq_sub]
  exact (LF.norm_sub_le_max _ (f y) _).trans (max_le ((norm_sub_rev _ _).trans_le (near n hn y)) (near N le_rfl y))

theorem Fine.tendsto (hs : S.Fine s) (h : IsSchwartz Ψ) (z : ∀ a, 1 < ‖a‖ → Ψ a = 0) :
    Tendsto (fun N => S.Fr 0 (S.step (s N) N (Ψ * S.co k))) atTop (𝓝 (S.Fr k Ψ)) := by
  obtain ⟨δ, hδ, u⟩ := LF.isSchwartz_uniformly_locally_constant h
  have small : ∀ j ∈ Finset.Iio k, Tendsto (fun N => ∑ a ∈ s N, (Ψ * S.co j) a • S.W a (S.Fr (k - j) (S.ball 0 N))) atTop (𝓝 0) := fun j hj => by
    have c (τ : Emb p K) : Continuous τ := τ.toLinearMap.continuous_of_finiteDimensional
    obtain ⟨B, hB⟩ := (h.2.mul_right (f' := S.co j)).exists_bound_of_continuous (h.1.continuous.mul (continuous_finset_prod _ fun τ _ => (((c τ).const_mul _).pow _).const_mul _))
    have ne : ∑ τ, (k - j) τ ≠ 0 := by simpa [Nat.sub_eq_zero_iff_le] using (Pi.lt_def.1 (Finset.mem_Iio.1 hj)).2
    have B0 := (norm_nonneg _).trans (hB 0)
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (pow_lt_one₀ (norm_nonneg _) S.U.lt ne)).mul_const ‖S.fr (k - j) (S.dual 0)‖).const_mul B
    rw [zero_mul, mul_zero] at this
    refine squeeze_zero_norm (fun N => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun a _ => ?_) this
    obtain ⟨r, -, r2, e⟩ := S.Fr_scale (k - j) N
    grw [norm_smul, norm_W, e, norm_smul, S.G.norm_act (pow_ne_zero N S.U.ne), r2, hB]
  have := (tendsto_finset_sum _ small).const_sub (S.Fr k Ψ)
  rw [Finset.sum_const_zero, sub_zero] at this
  refine this.congr' ((hs δ hδ).mono fun N hN => sub_eq_iff_eq_add.2 ?_)
  have e : Ψ = S.step (s N) N Ψ := funext fun y => let ⟨_, a, b⟩ := hN y; (u _ _ a).trans (b Ψ z).symm
  beta_reduce
  rw [congrArg (S.Fr k) e, Fr_step, Fr_step, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fr_expand, S.Fr_shift a, Finset.smul_sum, Finset.Iic_eq_cons_Iio, Finset.sum_cons]; simp [smul_smul]

variable (S) in
theorem exists_gen {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] (art : Kˣ →ₜ* 𝒢) :
    ∃ (gen : Char p 𝒢 → M p ι) (C : ℂ_[p]), IsFam (CompletedUnramifiedIntegers p K) gen ∧ C ∈ CompletedUnramifiedField p K ∧ ‖C‖ * rootDisc p K = 1 ∧
      ∀ χ k, HasIntegerWeights (χ.on art) k → (∀ τ, 1 ≤ k τ) →
        gen χ - (C * gammaStar S.z S.U (χ.on art) k * ∏ τ, (S.c τ)⁻¹ ^ k τ) • S.G.frac S.I S.v (onUnits (smooth (χ.on art) k)) k ∈
          S.G.cob S.U (χ.on art S.U.π) := by
  classical
  have := LF.ultra p K
  have := LF.proper p K
  obtain ⟨C, c1, c2, int⟩ := S.integral₀
  obtain ⟨s, hs⟩ := S.exists_fine
  have unit (χ : Char p 𝒢) (u : Kˣ) : χ.on art u = χ.toC (art u) := by simp [Char.on]
  have ne {a : K} (h : ‖a‖ = 1) : a ≠ 0 := norm_ne_zero_iff.1 (ne_zero_of_eq_one h)
  let f (χ : Char p 𝒢) (a : K) := if ‖a‖ = 1 then χ.on art a * (∏ τ : Emb p K, τ a)⁻¹ else 0
  have cf (χ) : Continuous (f χ) := by
    have cl : IsClopen {a : K | ‖a‖ = 1} := by simpa [Metric.sphere] using IsUltrametricDist.isClopen_sphere (0 : K) one_ne_zero
    refine continuous_if (by simp [cl.frontier_eq]) (fun a ha => ?_) continuousOn_const
    lift a to Kˣ using (ne (cl.1.closure_subset ha)).isUnit
    refine ((Units.isOpenEmbedding_val.continuousAt_iff.1 ?_).mul ((continuous_finset_prod _ fun (τ : Emb p K) _ =>
      τ.toLinearMap.continuous_of_finiteDimensional).continuousAt.inv₀ (by simp [Finset.prod_eq_zero_iff]))).continuousWithinAt
    exact (((continuous_algebraMap (PadicAlgCl p) ℂ_[p]).comp (Units.continuous_val.comp (χ.continuous.comp art.continuous))).congr fun u => (unit χ u).symm).continuousAt
  choose g hg using fun χ => cauchySeq_tendsto_of_complete (hs.cauchy (cf χ) fun a h => if_neg h.ne')
  refine ⟨fun χ => (C / ∏ τ, S.c τ) • g χ, C, fun b => ?_, c1, c2, fun χ k wt pos => ?_⟩
  · refine iwasawaFunctionRing₂.isClosed.mem_of_tendsto (f := fun N χ => at' b ((C / ∏ τ, S.c τ) • S.Fr 0 (S.step (s N) N (f χ))))
      (tendsto_pi_nhds.2 fun χ => ((at' b).continuous.tendsto _).comp ((hg χ).const_smul _)) (.of_forall fun N => ?_)
    have (χ a) (α : M p ι) : at' b ((C / ∏ τ, S.c τ) • f χ a • α) = f χ a * ((C / ∏ τ, S.c τ) • α) b := mul_left_comm _ _ _
    simp only [Fr_step, Finset.smul_sum, map_sum, this, ← Finset.sum_fn]
    refine Subring.sum_mem _ fun a _ => mul_mem (?_ : (f · a) ∈ _) (iwasawaFunctionRing₂.const_mem (S.integral int a N b))
    by_cases h : ‖a‖ = 1 <;> simp only [f, h, if_true, if_false]
    · lift a to Kˣ using (ne h).isUnit
      simp only [unit]
      exact mul_mem (iwasawaFunctionRing₂.toC_mem_iwasawa _) (iwasawaFunctionRing₂.const_mem (R := CompletedUnramifiedIntegers p K) ⟨inv_mem_Wf (prod_mem fun _ _ => LF.emb_mem_Wf _ _), by simp [norm_emb, h]⟩)
    · exact zero_mem _
  obtain ⟨n, hn⟩ : ∃ n : Emb p K → ℕ, ∀ τ, k τ = (n τ + 1 : ℕ) := ⟨fun τ => (k τ - 1).toNat, fun τ => by have := pos τ; simp only; omega⟩
  have sch : IsSchwartz (onUnits (smooth (χ.on art) k)⁻¹) := LF.isSchwartz_onUnits₂ fun a h => (LF.smooth_eventually wt h).mono fun _ => congrArg Inv.inv
  have e : f χ = fun a => (∏ τ, (n τ)! * (S.c τ)⁻¹ ^ n τ) * (onUnits (smooth (χ.on art) k)⁻¹ * S.co n) a := funext fun a => by
    by_cases h : ‖a‖ = 1 <;> simp only [f, Pi.mul_apply, onUnits, h, if_true, if_false, zero_mul, mul_zero]
    rw [Pi.inv_apply, inv_inv, smooth, mul_left_comm, div_eq_mul_inv, mul_assoc]
    simp only [algChar, hn, zpow_natCast, co, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun τ _ => ?_)
    have := (map_ne_zero τ).2 (ne h)
    have := S.mult.c_ne τ
    have := (Nat.cast_ne_zero (R := ℂ_[p])).2 (n τ).factorial_ne_zero
    rw [inv_pow, mul_pow, pow_succ]; field_simp
  replace e := tendsto_nhds_unique (hg χ) (((hs.tendsto n sch fun a h => if_neg h.ne').const_smul (∏ τ, (n τ)! * (S.c τ)⁻¹ ^ n τ)).congr fun N => by
    simp only [Fr_step, e, Finset.smul_sum, smul_smul])
  have := S.base.frac_fourier S.U S.z wt (fun τ => iff_of_true (pos τ) (S.bij.2 τ)) ⟨S.U.π, S.U.ne, fun e => by
    have h := congrArg norm ((eq_of_div_eq_one e).symm.trans (unit χ (.mk0 _ S.U.ne)))
    have := LF.nonempty_emb p K
    simp only [Char.norm_toC, algChar, hn, zpow_natCast, norm_prod, norm_pow, norm_emb, Finset.prod_pow_eq_pow_sum] at h
    exact (pow_lt_one₀ (norm_nonneg _) S.U.lt (by simp)).ne h⟩
  convert Submodule.smul_mem _ ((C / ∏ τ, S.c τ) * ∏ τ, (n τ)! * (S.c τ)⁻¹ ^ n τ) this using 1
  simp only [e, Fr, fr_eq, ← hn, smul_sub, smul_smul]
  congr 2
  simp only [gammaStar, hn, zpow_natCast, Int.toNat_neg_natCast, pow_succ]
  simp [Finset.prod_mul_distrib]; ring

end Data
end ArtinSoluble.C.Rec.MultiplicativeGroup
