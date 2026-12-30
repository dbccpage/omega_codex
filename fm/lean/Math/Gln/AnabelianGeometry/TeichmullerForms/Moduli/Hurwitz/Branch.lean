import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Hurwitz.NormalCrossings

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Hurwitz
open Polynomial

variable {k A B α β : Type} [Field k] [CommRing A] [Algebra k A] [CommRing B]

def factor (l : α → A) (a c : β → A) : α ⊕ β → A[X] :=
  Sum.elim (fun j => X - C (l j)) fun e => (X - C (a e)) ^ 2 - C (c e)

theorem factor_map (φ : A →+* B) (l : α → A) (a c : β → A) (i) :
    (factor l a c i).map φ = factor (fun j => φ (l j)) (fun e => φ (a e)) (fun e => φ (c e)) i := by
  cases i <;> simp [factor]

theorem isMonicOfDegree_node [Nontrivial A] (a c : A) : IsMonicOfDegree ((X - C a) ^ 2 - C c) 2 :=
  ((isMonicOfDegree_X_sub_one a).pow 2).sub (by simp)

variable [Fintype α] [Fintype β]

structure Factors (Δ : A[X]) (l : α → A) (a c : β → A) : Prop where
  eq_prod : Δ = ∏ i, factor l a c i
  isCoprime : Pairwise (Function.onFun IsCoprime (factor l a c))

variable {Δ : A[X]} {l : α → A} {a c : β → A}

theorem Factors.map (h : Factors Δ l a c) (φ : A →+* B) :
    Factors (Δ.map φ) (fun j => φ (l j)) (fun e => φ (a e)) fun e => φ (c e) :=
  ⟨by simp only [h.1, Polynomial.map_prod, factor_map],
    fun i j hij => by simpa [factor_map] using (h.2 hij).map (mapRingHom φ)⟩

theorem Factors.dvd (h : Factors Δ l a c) (i) : factor l a c i ∣ Δ :=
  h.1 ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

theorem Factors.natDegree [Nontrivial A] (h : Factors Δ l a c) : Δ.natDegree = Fintype.card (α ⊕ β ⊕ β) := by
  rw [h.1, natDegree_prod_of_monic]
  · simp [factor, (monic_X_sub_C _).natDegree_pow, mul_two]
  · rintro (j | e) -
    exacts [monic_X_sub_C _, (isMonicOfDegree_node ..).monic]

theorem Factors.exists_dvd_sub (h : Factors Δ l a c) (r : α ⊕ β → A[X]) : ∃ p, ∀ i, factor l a c i ∣ p - r i := by
  simpa only [Ideal.mem_span_singleton] using Ideal.exists_forall_sub_mem_ideal
    (I := fun i => .span {factor l a c i}) (fun i j hij => (Ideal.isCoprime_span_singleton_iff _ _).2 (h.2 hij)) r

theorem Factors.separable_iff [CharZero k] {Δ : k[X]} {l : α → k} {a c : β → k} (h : Factors Δ l a c) :
    Δ.Separable ↔ ∀ e, c e ≠ 0 := by
  refine ⟨fun hs e he => not_isUnit_X_sub_C (a e) (hs.squarefree _ ?_), fun hc => h.1 ▸ separable_prod h.2 ?_⟩
  · simpa [factor, he, sq] using h.dvd (.inr e)
  rintro (j | e)
  · exact separable_X_sub_C
  refine ⟨-2 * C (2 * c e)⁻¹, C (2 * c e)⁻¹ * (X - C (a e)), Polynomial.funext fun x => ?_⟩
  have := hc e
  simp [factor, derivative_sq]; field_simp; ring

theorem exists_factors_of_isAlgClosed [IsAlgClosed k] {Δ : k[X]} (hΔ : Δ.Monic)
    (h : ∀ x, Δ.rootMultiplicity x ≤ 2) : ∃ (r m : ℕ) (l : Fin r → k) (a : Fin m → k), Factors Δ l a 0 := by
  classical
  let P (x : Δ.roots.toFinset) := Δ.rootMultiplicity x.1 = 1
  let e₁ := (Fintype.equivFin {x // P x}).symm
  let e₂ := (Fintype.equivFin {x // ¬P x}).symm
  let e := (e₁.sumCongr e₂).trans (.sumCompl P)
  have : factor (fun j => (e₁ j).1.1) (fun j => (e₂ j).1.1) 0 =
      fun i => (X - C (e i).1) ^ Δ.rootMultiplicity (e i).1 := by
    refine _root_.funext ?_
    rintro (j | j)
    · simp [factor, e, show Δ.rootMultiplicity _ = 1 from (e₁ j).2]
    · have h1 : Δ.rootMultiplicity _ ≠ 1 := (e₂ j).2
      have h2 := Multiset.count_pos.2 (Multiset.mem_toFinset.1 (e₂ j).1.2)
      rw [count_roots] at h2
      simp [factor, e, (h (e₂ j).1.1).antisymm (by omega)]
  refine ⟨_, _, fun j => (e₁ j).1.1, fun j => (e₂ j).1.1, ?_, ?_⟩ <;> rw [this]
  · rw [e.prod_comp fun x => (X - C x.1) ^ Δ.rootMultiplicity x.1,
      Finset.prod_coe_sort _ fun x => (X - C x) ^ Δ.rootMultiplicity x, ← prod_multiset_root_eq_finset_root]
    exact (IsAlgClosed.splits Δ).eq_prod_roots_of_monic hΔ
  · exact fun i j hij => (pairwise_coprime_X_sub_C (Subtype.val_injective.comp e.injective) hij).pow

theorem exists_factors [IsAlgClosed k] [CharZero k] (t : A →ₐ[k] k) (hΔ : Δ.Monic)
    (h : Ideal.span {Δ, Δ.derivative, Δ.derivative.derivative} = ⊤) :
    ∃ (N : EtaleNhd t) (r m : ℕ) (l : Fin r → N.B) (a c : Fin m → N.B),
      Factors (Δ.map (N.hom : A →+* N.B)) l a c ∧ ∀ e, N.point (c e) = 0 := by
  obtain ⟨r, m, l₀, a₀, h₀⟩ := exists_factors_of_isAlgClosed (hΔ.map (t : A →+* k)) fun x => by
    by_contra! hx
    have (j : ℕ) (hj : j ≤ 2) : derivative^[j] Δ ∈ RingHom.ker (eval₂RingHom (t : A →+* k) x) := by
      simpa [eval_map] using isRoot_iterate_derivative_of_lt_rootMultiplicity (hj.trans_lt hx)
    refine RingHom.ker_ne_top (eval₂RingHom (t : A →+* k) x) (top_unique (h.ge.trans (Ideal.span_le.2 ?_)))
    rintro _ (rfl | rfl | rfl)
    exacts [this 0 (by simp), this 1 (by simp), this 2 le_rfl]
  obtain ⟨N, F, h1, h2, h3⟩ := EtaleNhd.exists_prod_eq
    (by rintro (j | e); exacts [monic_X_sub_C _, (isMonicOfDegree_node ..).monic]) h₀.2 .univ hΔ h₀.1
  simp only [Finset.mem_univ, forall_const] at h1 h2
  have := N.point.toRingHom.domain_nontrivial
  have hd (i) : (F i).natDegree = (factor l₀ a₀ 0 i).natDegree := by rw [← (h1 i).2, (h1 i).1.natDegree_map]
  have hl (j) : ∃ l, F (.inl j) = X - C l :=
    ⟨-(F (.inl j)).coeff 0, by simpa using (h1 (.inl j)).1.eq_X_add_C (by simp [hd, factor])⟩
  have hc (e) : ∃ a c, F (.inr e) = (X - C a) ^ 2 - C c := by
    obtain ⟨u, v, huv⟩ := (isMonicOfDegree_two_iff' (f := F (.inr e))).1 ⟨by simp [hd, factor], (h1 _).1⟩
    obtain ⟨a, rfl⟩ := (isUnit_natCast k two_ne_zero).dvd (a := u)
    exact ⟨a, a ^ 2 - v, by simp [huv, map_ofNat]; ring⟩
  choose l hl using hl
  choose a c hc using hc
  obtain rfl : F = factor l a c := _root_.funext (Sum.rec hl hc)
  refine ⟨N, r, m, l, a, c, ⟨h3, h2⟩, fun e => ?_⟩
  have e1 := congrArg (eval (a₀ e)) (h1 (.inr e)).2
  have e2 := congrArg (eval (N.point (a e))) (h1 (.inr e)).2
  simp [factor] at e1 e2
  linear_combination -(e1 + e2) / 2

def onCoeff (D : Derivation k A A) : Derivation k A[X] A[X] :=
  PolynomialModule.equivPolynomialSelf.toLinearMap.compDer D.mapCoeffs

@[simp] theorem coeff_onCoeff (D : Derivation k A A) (p : A[X]) (j) : (onCoeff D p).coeff j = D (p.coeff j) := rfl

@[simp] theorem onCoeff_C (D : Derivation k A A) (a : A) : onCoeff D (C a) = C (D a) := by
  ext; simp [coeff_C, apply_ite D]

@[simp] theorem onCoeff_X (D : Derivation k A A) : onCoeff D X = 0 := by ext; simp [coeff_X, apply_ite D]

def Keeps (Δ : A[X]) (D' : Derivation k A A) (q : A[X]) (D : Derivation k A A) (p : A[X]) : Prop :=
  Δ ∣ onCoeff D' Δ + q * onCoeff D Δ + p * Δ.derivative

variable {D D' : Derivation k A A} {p q : A[X]}

theorem Keeps.factor (H : Keeps Δ D' q D p) (h : Factors Δ l a c) (i) : Keeps (factor l a c i) D' q D p := by
  classical
  obtain ⟨F, hF, rfl⟩ : ∃ F, IsCoprime (Hurwitz.factor l a c i) F ∧ Δ = Hurwitz.factor l a c i * F :=
    ⟨_, .prod_right fun j hj => h.2 (Finset.ne_of_mem_erase hj).symm,
      h.1.trans (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm⟩
  obtain ⟨r, hr⟩ := H
  simp only [Derivation.leibniz, smul_eq_mul, derivative_mul] at hr
  exact hF.dvd_of_dvd_mul_left ⟨F * r - (onCoeff D' F + q * onCoeff D F + p * F.derivative), by
    linear_combination hr⟩

theorem Keeps.simple {l q₀ p₀ : A} (H : Keeps (X - C l) D' q D p) (hq : X - C l ∣ q - C q₀)
    (hp : X - C l ∣ p - C p₀) : D' l + q₀ * D l = p₀ := by
  simp [Keeps, dvd_iff_isRoot] at H hq hp
  linear_combination hp - H - D l * hq

theorem Keeps.node [CharZero k] {a c q₀ p₀ p₁ : A} (H : Keeps ((X - C a) ^ 2 - C c) D' q D p)
    (hq : (X - C a) ^ 2 - C c ∣ q - C q₀) (hp : (X - C a) ^ 2 - C c ∣ p - (C p₀ + C p₁ * (X - C a))) :
    D' a + q₀ * D a = p₀ ∧ D' c + q₀ * D c = c * (2 * p₁) := by
  nontriviality A
  have key {u v : A} (h : (X - C a) ^ 2 - C c ∣ C u * (X - C a) + C v) : u = 0 ∧ v = 0 := by
    have : C u * (X - C a) + C v = 0 := by
      by_contra h0
      refine (isMonicOfDegree_node a c).monic.not_dvd_of_natDegree_lt h0 ?_ h
      rw [(isMonicOfDegree_node a c).natDegree_eq, Nat.lt_succ_iff]
      compute_degree
    exact ⟨by simpa using congrArg derivative this, by simpa using congrArg (eval a) this⟩
  obtain ⟨r, hr⟩ := H
  obtain ⟨q', hq⟩ := hq
  obtain ⟨p', hp⟩ := hp
  obtain ⟨h1, h2⟩ := key (u := 2 * (D' a + q₀ * D a - p₀)) (v := D' c + q₀ * D c - c * (2 * p₁))
    ⟨2 * (X - C a) * (p' - q' * C (D a)) - q' * C (D c) + 2 * C p₁ - r, by
      simp [derivative_sq, map_ofNat] at hr ⊢
      linear_combination 2 * (X - C a) * hp - (2 * (X - C a) * C (D a) + C (D c)) * hq - hr⟩
  exact ⟨sub_eq_zero.1 ((isUnit_natCast k two_ne_zero).mul_right_eq_zero.1 h1), sub_eq_zero.1 h2⟩

variable (k) in
def Movable (Δ : A[X]) : Prop := ∀ q (D : Derivation k A A) p, ∃ D', Keeps Δ D' q D p

variable [CharZero k] (H : Movable k Δ) (h : Factors Δ l a c)
include H h

theorem Movable.exists_apply_eq (D : Derivation k A A) (q : β → A) (v : α ⊕ β ⊕ β → A) :
    ∃ D' : Derivation k A A, (∀ j, D' (l j) = v (.inl j)) ∧ (∀ e, D' (a e) = v (.inr (.inl e))) ∧
      ∀ e, D' (c e) = q e * D (c e) + c e * v (.inr (.inr e)) := by
  choose u hu using fun e => (isUnit_natCast k two_ne_zero).dvd (a := v (.inr (.inr e)))
  obtain ⟨Q, hQ⟩ := h.exists_dvd_sub (Sum.elim (fun _ => C 0) fun e => C (-q e))
  obtain ⟨P, hP⟩ := h.exists_dvd_sub (Sum.elim (fun j => C (v (.inl j)))
    fun e => C (v (.inr (.inl e)) - q e * D (a e)) + C (u e) * (X - C (a e)))
  obtain ⟨D', hD⟩ := H Q D P
  have h1 (j) := (hD.factor h (.inl j)).simple (hQ (.inl j)) (hP (.inl j))
  have h2 (e) := (hD.factor h (.inr e)).node (hQ (.inr e)) (hP (.inr e))
  exact ⟨D', by simpa using h1, fun e => by linear_combination (h2 e).1,
    fun e => by rw [hu]; linear_combination (h2 e).2⟩

variable [DecidableEq α] [DecidableEq β]

theorem Movable.exists_field (i) : ∃ θ : Derivation k A A,
    ∀ j, θ (Sum.elim l (Sum.elim a c) j) = if i = j then Sum.elim (1 : α → A) (Sum.elim (1 : β → A) c) i else 0 := by
  obtain ⟨θ, h1, h2, h3⟩ := H.exists_apply_eq h 0 0 fun j => if i = j then 1 else 0
  exact ⟨θ, by rintro (j | j | j) <;> split_ifs with hi <;> simp [h1, h2, h3, hi]⟩

theorem Movable.exists_component (i) (D : Derivation k A A) : ∃ D' : Derivation k A A,
    ∀ j, D' (Sum.elim l (Sum.elim a c) j) = if i = j then D (Sum.elim l (Sum.elim a c) i) else 0 := by
  obtain ⟨θ, h1, h2, h3⟩ := H.exists_apply_eq h D (fun e => if i = .inr (.inr e) then 1 else 0)
    fun j => if i = j then D (Sum.elim l (Sum.elim a 0) j) else 0
  exact ⟨θ, by rintro (j | j | j) <;> simp +contextual [h1, h2, h3]⟩

end MainClauses.AnabelianReciprocity.Forms.Moduli.Hurwitz
