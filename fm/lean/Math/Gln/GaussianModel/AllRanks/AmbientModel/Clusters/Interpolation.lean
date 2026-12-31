import Gln.GaussianModel.AllRanks.AmbientModel.LucasCongruence

noncomputable section
namespace Grand.Clusters
open GaussianFoundations Maass RankTwoForms.Planes Filter Polynomial Finset
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {R : (τ → Qbar) → Prop} {J : Type} [Fintype J] [DecidableEq J] {c : J → Qbar} {δ ε : Qbar} {n d : τ → ℕ}

def near (η c : Qbar) : Qbar[X] →ₐ[Qbar] Qbar[X] := aeval (C η * X + C c)

theorem near_eq (η c f) : near η c f = f.comp (C η * X + C c) := rfl
@[simp] theorem near_X (η c) : near η c X = C η * X + C c := aeval_X _
@[simp] theorem near_C (η c a) : near η c (C a) = C a := aeval_C ..
theorem near_mul (δ ε c f) : near (δ * ε) c f = near ε 0 (near δ c f) := by simp [near_eq, comp_assoc, mul_assoc]

def potential (c : J → Qbar) (j : J) : Qbar := ∏ l ∈ univ.erase j, (c j - c l)

structure Centres (R : (τ → Qbar) → Prop) (c : J → Qbar) (δ : Qbar) : Prop where
  inj : c.Injective
  ne : δ ≠ 0
  apart (j l) : Powers R (δ / (c j - c l))
  even (j l) : Powers R (potential c j / potential c l)

variable [PolyClosed R]

theorem near_mem {f} (p : Powers R ε) (h : f ∈ powerRing R) : near ε 0 f ∈ powerRing R := fun _ s => by
  simpa only [near_eq, pow_comp] using (IsOper.affine p .zero).poly (h s)

namespace Centres
variable (h : Centres R c δ)
include h

theorem exists_lagrange (l) : ∃ ℓ : Qbar[X], ℓ.natDegree + 1 ≤ Fintype.card J ∧ ℓ.eval (c l) = 1 ∧ (∀ j ≠ l, X - C (c j) ∣ ℓ) ∧
    ∀ j, near δ (c j) ℓ ∈ powerRing R ∧ C δ⁻¹ * near δ (c j) (ℓ * (X - C (c l))) ∈ powerRing R := by
  have z : potential c l ≠ 0 := prod_ne_zero_iff.2 fun j m => sub_ne_zero.2 (h.inj.ne (ne_of_mem_erase m).symm)
  refine ⟨C (potential c l)⁻¹ * ∏ j ∈ univ.erase l, (X - C (c j)), ?_, by simpa [eval_prod, potential] using inv_mul_cancel₀ z,
    fun j n => (dvd_prod_of_mem (fun j => X - C (c j)) (by simpa)).mul_left _, fun j => ?_⟩
  · grw [natDegree_C_mul_le, natDegree_finsetProd_X_sub_C_eq_card, card_erase_add_one (mem_univ l), card_univ]
  let d (i) := if i = j then δ else c j - c i
  have (i : J) : ∃ b ∈ powerRing R, d i ≠ 0 ∧ Powers R (δ / d i) ∧ near δ (c j) (X - C (c i)) = C (d i) * b := by
    by_cases e : i = j
    · exact ⟨X, by simp [d, e, h.ne]⟩
    have n := sub_ne_zero.2 (h.inj.ne (Ne.symm e))
    simp only [d, e, ite_false]
    exact ⟨_, add_mem (one_mem _) (Subring.mul_mem _ (h.apart j i).mem X_mem_powerRing), n, h.apart j i, by
      rw [mul_add, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ n]; simp; ring⟩
  choose b m n o e using this
  have all : ∏ i ∈ univ.erase l, d i = δ / d l * potential c j := by
    rw [div_mul_eq_mul_div, eq_div_iff (n l), prod_erase_mul _ _ (mem_univ l), ← mul_prod_erase _ _ (mem_univ j)]
    exact congrArg₂ _ (by simp [d]) (prod_congr rfl fun i m => by simp [d, ne_of_mem_erase m])
  have rest := Subring.mul_mem _ (h.even j l).mem (prod_mem (t := univ.erase l) fun i _ => m i)
  simp only [map_mul (near ..), map_prod (near ..), e, near_C, prod_mul_distrib, ← map_prod C, all]
  constructor
  · convert Subring.mul_mem _ (o l).mem rest using 1; simp only [div_eq_mul_inv, C_mul]; ring
  · convert Subring.mul_mem _ rest (m l) using 1
    rw [show potential c j / potential c l = δ⁻¹ * (potential c l)⁻¹ * (δ / d l * potential c j) * d l by have := h.ne; have := n l; field_simp]
    simp only [C_mul]; ring

variable (p : Powers R ε) (z : ε ≠ 0) (s : Short n)
include p z s

theorem exists_hermite (l) : ∃ H : τ → Qbar[X] → Qbar[X], (∀ j, IsOper R fun i f => C (ε ^ n i) * near δ (c j) (H i f)) ∧
    (∀ i f, (H i f).degree < (Fintype.card J * n i : ℕ)) ∧
      ∀ i f j, (X - C (c j)) ^ n i ∣ H i (near (δ * ε) (c l) f %ₘ X ^ n i) - if l = j then f else 0 := by
  obtain ⟨ℓ, deg, one, zero, int⟩ := h.exists_lagrange l
  have G : near (δ * ε) (c l) ℓ ∈ powerRing R := by rw [near_mul]; exact near_mem p (int l).1
  obtain ⟨g, v, o, -, e⟩ := exists_add_pow G (sub_mem (one_mem _) G) s s
  let y := C (δ * ε)⁻¹ * (X - C (c l))
  refine ⟨fun i f => ℓ ^ n i * ((g i * f) %ₘ X ^ n i).comp y, fun j => ?_, fun i f => ?_, fun i f j => ?_⟩
  · refine IsOper.comp (T := fun i f => C (ε ^ n i) * near δ (c j) (ℓ ^ n i * (f %ₘ X ^ n i).comp y))
      (.of_monomials (fun i => ⟨fun _ _ => by simp [add_modByMonic, mul_add], fun _ _ => by simp [smul_modByMonic]⟩) fun m t => ?_) (.mul o)
    rcases τ.𝒰.em fun i => m i < n i with k | k
    · refine ((IsPoly.pow (n := n - m) (Subring.mul_mem _ p.mem (int j).1) (s.mono (.of_forall fun _ => Nat.sub_le ..))).mul (.pow (int j).2 t)).congr (k.mono fun i k => ?_)
      obtain ⟨r, e⟩ := Nat.exists_eq_add_of_le k.le
      rw [cut_eq_self (by simpa), Pi.sub_apply, e, Nat.add_sub_cancel_left, show δ⁻¹ = ε * (δ * ε)⁻¹ by have := h.ne; field_simp]
      simp only [y, X_pow_comp, map_mul, map_pow, near_C, mul_pow]; ring
    · exact IsPoly.zero.congr (k.mono fun i k => by simp [(modByMonic_eq_zero_iff_dvd (monic_X_pow _)).2 (pow_dvd_pow (X : Qbar[X]) (not_lt.1 k))])
  · rw [show y = C (δ * ε)⁻¹ * X + C (-((δ * ε)⁻¹ * c l)) by simp only [y, C_neg, C_mul]; ring]
    refine (Acts.degree_mul_lt_add natDegree_pow_le ((Acts.degree_affine_le ..).trans_lt (degree_cut_lt _ (n i)))).trans_le (Nat.cast_le.2 ?_)
    grw [← deg]; exact le_of_eq (by ring)
  split_ifs with k
  swap; simpa using (pow_dvd_pow_of_dvd (zero j (Ne.symm k)) _).mul_right _
  subst k
  have back (f) : (near (δ * ε) (c l) f).comp y = f := by
    rw [near_eq, comp_assoc, add_comp, C_mul_comp, X_comp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (mul_ne_zero h.ne z)]; simp
  obtain ⟨q, x⟩ : X ∣ 1 - near (δ * ε) (c l) ℓ := X_dvd_iff.2 (by simp [coeff_zero_eq_eval_zero, near_eq, one])
  have (f : Qbar[X]) : X ^ n i ∣ near (δ * ε) (c l) ℓ ^ n i * ((g i * (f %ₘ X ^ n i)) %ₘ X ^ n i) - f := by
    have e := congrArg (AdjoinRoot.mk (X ^ n i)) (e i)
    rw [add_sub_cancel, one_pow, x, mul_pow] at e
    simp only [← AdjoinRoot.mk_eq_mk, modByMonic_eq_sub_mul_div, map_mul, map_add, _root_.map_sub, map_one, AdjoinRoot.mk_self] at e ⊢
    linear_combination AdjoinRoot.mk _ f * e
  refine (pow_dvd_pow_of_dvd (show X - C (c l) ∣ y from dvd_mul_left _ _) _).trans ?_
  simpa [back] using _root_.map_dvd (compRingHom y) (this (near (δ * ε) (c l) f))

theorem exists_tail (s' : Short d) (a) : ∃ U : J → τ → Qbar[X] → Qbar[X], (∀ l, IsOper R (U l)) ∧ ∀ i (f : Qbar[X]), f.degree < (Fintype.card J * n i : ℕ) →
    near (δ * ε) (c a) f %ₘ X ^ (n i + d i) + ∑ l, ε ^ d i • U l i (near (δ * ε) (c l) f %ₘ X ^ n i) = near (δ * ε) (c a) f := by
  choose H int deg dvd using h.exists_hermite p z s
  obtain ⟨_, r⟩ := (s.add s').exists_ratio
  refine ⟨fun l i f => X ^ (n i + d i) * near ε 0 ((C (ε ^ n i) * near δ (c a) (H l i f)) /ₘ X ^ (n i + d i)),
    fun l => (IsOper.mul (.X_pow (s.add s'))).comp ((IsOper.affine p .zero).comp ((IsMonic.X_pow r).quo.comp (int l a))), fun i f small => ?_⟩
  have sum : ∑ l, H l i (near (δ * ε) (c l) f %ₘ X ^ n i) = f := by
    refine sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt (Fintype.prod_dvd_of_coprime (s := fun j => (X - C (c j)) ^ n i)
      (fun _ _ n => (pairwise_coprime_X_sub_C h.inj n).pow) fun j => by simpa using dvd_sum (s := univ) fun l _ => dvd l i f j) ?_)
    simpa [degree_prod] using mem_degreeLT.1 (sub_mem (sum_mem (t := univ) fun l _ => mem_degreeLT.2 (deg l i (near (δ * ε) (c l) f %ₘ X ^ n i))) (mem_degreeLT.2 small))
  have key (K : Qbar[X]) : near ε 0 K %ₘ X ^ (n i + d i) + ε ^ d i • (X ^ (n i + d i) * near ε 0 ((C (ε ^ n i) * K) /ₘ X ^ (n i + d i))) = near ε 0 K := by
    have e := congrArg (near ε 0) (modByMonic_add_div K (X ^ (n i + d i)))
    rw [map_add, map_mul, map_pow, near_X, C_0, add_zero, mul_comm _ X, mul_pow, mul_assoc] at e
    rw [(div_modByMonic_unique _ _ (monic_X_pow _) ⟨e, (Acts.degree_affine_le ..).trans_lt (degree_modByMonic_lt _ (monic_X_pow _))⟩).2,
      C_mul', (divByMonic_linear (monic_X_pow _)).map_smul, map_smul, ← e]
    simp only [smul_eq_C_mul, C_pow]; ring
  have := sum_congr (s₁ := univ) rfl fun l _ => key (near δ (c a) (H l i (near (δ * ε) (c l) f %ₘ X ^ n i)))
  simp only [← near_mul, sum_add_distrib, ← modByMonicHom_apply (X ^ (n i + d i)), ← map_sum, sum] at this
  exact this

end Centres

theorem even_fin {q : ℕ} (h : ∀ j l : Fin q, Powers R (q / ((j : ℕ) - (l : ℕ)))) (j l : Fin q) :
    Powers R (potential (fun j : Fin q => (j : ℕ)) j / potential (fun j : Fin q => (j : ℕ)) l) := by
  have := j.neZero
  have e (j) : potential (fun j : Fin q => (j : ℕ)) j = ∏ m ∈ univ.erase 0, ((j : ℕ) - ((j + m : Fin q) : ℕ) : Qbar) :=
    (prod_equiv (.addLeft j) (by simp) fun _ _ => rfl).symm
  have k (j m : Fin q) := congrArg ((↑) : ℕ → Qbar) (Nat.mod_add_div (j + m) q)
  simp only [← Fin.val_add, Nat.cast_add, Nat.cast_mul] at k
  rw [e, e, ← prod_div_distrib]
  refine prod_induction _ _ (fun _ _ => .mul) .one fun m n => ?_
  have z : ((l : ℕ) - ((l + m : Fin q) : ℕ) : Qbar) ≠ 0 := by simpa [sub_eq_zero, Fin.val_inj] using n
  convert Powers.one.add (((Powers.nat ((j + m : ℕ) / q)).sub (.nat ((l + m : ℕ) / q))).mul (h l (l + m))) using 1
  field_simp; linear_combination k l m - k j m

theorem centres_fin {L : Lin} [World L] {W : AllFields τ L} {V : L.Div} {p : Nat.Primes} {r : ℝ} {q k : ℕ} (e : q = (p : ℕ) ^ k) (z : 0 ≤ V)
    (d : V ≤ r • W.splitting.div p) : Centres (W.Integral V) (fun j : Fin q => (j : ℕ)) (q / (p : ℕ)) := by
  have := fact_infty z d
  have := Fact.mk p.2
  have p0 := p.2.ne_zero
  have q0 : q ≠ 0 := e ▸ pow_ne_zero _ p0
  have apart (j l : Fin q) : Powers (W.Integral V) (q / (p : ℕ) / ((j : ℕ) - (l : ℕ))) := by
    rcases eq_or_ne j l with rfl | n
    · simp
    have n : (j - l : ℤ) ≠ 0 := by omega
    have : padicValInt p (j - l) < k := not_le.1 fun h => n (Int.eq_zero_of_abs_lt_dvd ((padicValInt_dvd_iff (p := p) k _).2 (.inr h))
      (by rw [← Nat.cast_pow, ← e, abs_lt]; omega))
    suffices Powers (W.Integral V) (Rat.castHom Qbar (q / (p : ℕ) / (j - l : ℤ))) by simpa using this
    refine Powers.of_abs _ z d ((Real.log_nonpos_iff (Spot.abs_nonneg ..)).1 ?_)
    rw [← Logs.logs_apply, Logs.logs_rat, neg_nonpos]
    refine mul_nonneg (Int.cast_nonneg ?_) (Real.log_natCast_nonneg _)
    rw [padicValRat.div (by positivity) (mod_cast n), padicValRat.div (mod_cast q0) (mod_cast p0), padicValRat.of_int, padicValRat.of_nat, padicValRat.of_nat,
      show padicValNat p q = k by simp [e], padicValNat_self]; omega
  exact ⟨Nat.cast_injective.comp Fin.val_injective, by simp [p0, q0], apart, even_fin fun j l => by
    convert (apart j l).mul (.nat p) using 1; rw [div_right_comm, div_mul_cancel₀ _ (mod_cast p0)]⟩

end Grand.Clusters
