import Gln.GaussianModel.ArthurParameters.AmbientVariety.Zip.Length

noncomputable section

namespace ArthurParameters.Ambient.Zip

open Matrix Finset

variable {K R S : Type} [Field K] [CommRing R] [CommRing S]

theorem Link.prod_principalMinor_cut_eq_pow {N p e : ℕ} [Fact p.Prime] [CharP R p] {C : Finset (Fin N)} {X Y : Matrix _ _ R} (h : Link C (p ^ e) X Y) (J) :
    ∏ b, principalMinor Y (cut Cᶜ b J) = (principalMinor X J * principalMinor X Cᶜ) ^ p ^ e := by
  have k (A) (l : A ⊆ C ∨ A ⊆ Cᶜ) : principalMinor Y A = principalMinor X A ^ p ^ e := by
    rw [← iterateFrobenius_def, ← principalMinor_map]; unfold principalMinor; congr 1; ext i j
    exact h.eq i j (l.elim (fun l => iff_of_true (l i.2) (l j.2)) fun l => iff_of_false (mem_compl.1 (l i.2)) (mem_compl.1 (l j.2)))
  rw [Fintype.prod_bool, cut_true, cut_false, h.left.principalMinor_eq_mul_inter_compl J, h.right.principalMinor_eq_mul_inter_compl (J ∪ Cᶜ), union_inter_cancel_right,
    show (J ∪ Cᶜ) ∩ Cᶜᶜ = J ∩ C by ext; simp; tauto, k _ (by simp), k _ (by simp), k _ (by simp)]
  ring

namespace Shape

variable {𝔗 : Shape} {τ τ' : 𝔗.Kind} {x y : 𝔗.Point K} {n : ℕ} {c c' : K}

namespace Kind

theorem Has.eq (h : τ.Has x) (n : τ.hasse x ≠ 0) (h' : τ'.Has y) (n' : τ'.hasse y ≠ 0) (γ : 𝔗.Iso x y) : τ' = τ ∧ τ.Kept γ := by
  have m (l s) := Meets.mk (h l s) (τ.hasse_ne.1 n l s) (τ.std l s)
  have m' (l s) := Meets.mk (h' l s) (τ'.hasse_ne.1 n' l s) (τ'.std l s)
  have step {l s} (k : τ'.A l s = τ.A l s ∧ Sends (γ.Φ l).1 (τ.A l s) (τ.A l s)) :
      τ'.J l s = τ.J l s ∧ ∀ b, Sends (γ.h l).1 (cut (𝔗.C l) b (τ.J l s)) (cut (𝔗.C l) b (τ.J l s)) := by
    replace m' := k.1 ▸ m' l s
    have e := eq_of_subset_of_card_le ((m l s).subset m' (γ.eq l) (γ.link l).left k.2) (by rw [m'.card, τ.card])
    exact ⟨e.symm, (m l s).sends (e ▸ m') (γ.eq l) (γ.link l).left k.2⟩
  have all : ∀ s l, τ'.A l s = τ.A l s ∧ Sends (γ.Φ l).1 (τ.A l s) (τ.A l s) := by
    refine 𝔗.M.induction (by simp [Kind.start, sends_empty]) fun b s ih => Bool.involutive_not.surjective.forall.2 fun l => ?_
    rw [τ.next, τ'.next, (step (ih l)).1]; exact ⟨rfl, (γ.link l).sends ((step (ih l)).2 _)⟩
  exact ⟨Kind.ext (funext₂ fun l s => (all s l).1) (funext₂ fun l s => (step (all s l)).1), fun l s => (step (all s l)).2⟩

theorem Splits.hasse_eq [CharP K 𝔗.p] (h : τ.Splits x) {γ : 𝔗.Iso x y} (k : τ.Kept γ) : γ.char ^ 𝔗.M.W * τ.hasse y = τ.hasse x := by
  let P (f : Bool → 𝔗.M.Q → K) := ∏ l, ∏ s, f l s ^ (𝔗.p ^ 𝔗.e l * 𝔗.M.w l s)
  have a : τ.hasse y * P (fun l s => principalMinor (γ.Φ l).1 (τ.A l s)) = P (fun l s => principalMinor (γ.h l).1 (τ.J l s)) * τ.hasse x := by
    simp only [hasse, P, ← prod_mul_distrib, ← mul_pow, ← fun l s => (k.sends l s).minor_mul_eq_minor_mul_principalMinor (X := (y l).1) (B := τ.J l s),
      ← fun l s => (h l s).minor_mul_eq_principalMinor_mul_minor (X := (γ.h l).1), ← Units.val_mul, γ.eq]
  have b : P (fun l s => principalMinor (γ.Φ l).1 (τ.A l s)) = P (fun l s => principalMinor (γ.h l).1 (τ.J l s)) * γ.char ^ 𝔗.M.W := by
    simp only [P, Iso.char]
    rw [← prod_pow, ← prod_mul_distrib, ← Bool.involutive_not.bijective.prod_comp]
    refine prod_congr rfl fun l _ => ?_
    rw [𝔗.M.balance l (by simp [τ.start]), ← 𝔗.M.W_eq l, mul_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    simp only [τ.next, (γ.link l).prod_principalMinor_cut_eq_pow, mul_pow, pow_mul]
  refine mul_right_cancel₀ (b := P fun l s => principalMinor (γ.Φ l).1 (τ.A l s))
    (prod_ne_zero_iff.2 fun l _ => prod_ne_zero_iff.2 fun s _ => pow_ne_zero _ (k.sends l s).isUnit.ne_zero) ?_
  rw [mul_assoc, a, b]; ring

end Kind

def Below (n : ℕ) (x : 𝔗.Point K) : Prop := ∃ y, Nonempty (𝔗.Iso y x) ∧ ∃ τ : 𝔗.Kind, τ.Splits y ∧ τ.length < n

def Value (n : ℕ) (x : 𝔗.Point R) (c : R) : Prop :=
  ∃ (y : _) (γ : 𝔗.Iso x y) (τ : 𝔗.Kind), τ.Has y ∧ τ.length ≤ n ∧ c = if τ.length = n then γ.char ^ 𝔗.M.W * τ.hasse y else 0

theorem Value.map {x : 𝔗.Point R} {c : R} (f : R →+* S) : Value n x c → Value n (x.map f) (f c) := fun ⟨_, γ, τ, h, l, e⟩ =>
  ⟨_, γ.map f, τ, fun l s => (h l s).map f, l, by simp [e, apply_ite f, γ.char_map, τ.hasse_map]⟩

variable [CharP K 𝔗.p]

theorem exists_splits (x : 𝔗.Point K) : ∃ y, Nonempty (𝔗.Iso y x) ∧ ∃ τ : 𝔗.Kind, τ.Splits y :=
  let ⟨_, ⟨γ⟩, τ, h, n⟩ := exists_kind x; let ⟨z, ⟨δ⟩, s⟩ := h.exists_splits n; ⟨z, ⟨δ.trans γ.symm⟩, τ, s⟩

variable (𝔗) in
def dim : ℕ := ∑ l, #(𝔗.C l)ᶜ * #(𝔗.C l)

theorem below_dim (x : 𝔗.Point K) : Below (𝔗.dim + 1) x :=
  let ⟨y, γ, τ, s⟩ := exists_splits x
  ⟨y, γ, τ, s, Nat.lt_succ_of_le (sum_le_sum fun _ _ => (pairs_mono (by simp +contextual)).trans_eq (pairs_prod ..))⟩

theorem Value.iso (γ : 𝔗.Iso x y) : Value n y c → Value n x (γ.char ^ 𝔗.M.W * c) := fun ⟨_, δ, τ, h, l, e⟩ =>
  ⟨_, γ.trans δ, τ, h, l, by simp [e, γ.char_trans, mul_pow, mul_assoc]⟩

theorem Value.eq (v : Value n x c) (γ : 𝔗.Iso y x) (s : τ.Splits y) :
    τ.length ≤ n ∧ γ.char ^ 𝔗.M.W * c = if τ.length = n then τ.hasse y else 0 := by
  obtain ⟨z, δ, τ', h, l, rfl⟩ := v
  by_cases e : τ'.hasse z = 0
  · have := (s.length_lt (γ.trans δ) h e).trans_le l
    simp [e, this.le, this.ne]
  · obtain ⟨rfl, k⟩ := s.has.eq s.ne h e (γ.trans δ)
    simp [l, ← s.hasse_eq k, γ.char_trans, mul_pow, mul_assoc]

theorem Value.unique (v : Value n x c) (v' : Value n x c') : c = c' :=
  let ⟨_, ⟨γ⟩, _, s⟩ := exists_splits x
  mul_left_cancel₀ (pow_ne_zero _ (left_ne_zero_of_mul_eq_one γ.char_symm)) ((v.eq γ s).2.trans (v'.eq γ s).2.symm)

theorem Value.eq_zero (v : Value n x c) : c = 0 ↔ Below n x := by
  refine ⟨?_, fun ⟨y, ⟨γ⟩, τ, s, l⟩ => by simpa [l.ne, left_ne_zero_of_mul_eq_one γ.char_symm] using (v.eq γ s).2⟩
  rintro rfl
  obtain ⟨y, ⟨γ⟩, τ, s⟩ := exists_splits x
  exact ⟨y, ⟨γ⟩, τ, s, (v.eq γ s).1.lt_of_ne fun e => by simpa [e, s.ne.symm] using (v.eq γ s).2⟩

theorem exists_value [IsDomain R] [ValuationRing R] {f : R →+* K} (inj : Function.Injective f) {x : 𝔗.Point R} (h : Below (n + 1) (x.map f)) :
    ∃ c, Value n x c := by
  have := f.charP inj 𝔗.p
  obtain ⟨y, ⟨γ⟩, τ, has, ne⟩ := exists_kind x
  obtain ⟨z, ⟨δ⟩, τ', s, l⟩ := h
  obtain ⟨rfl, -⟩ := s.has.eq s.ne (τ' := τ) (y := y.map f) (fun l s => (has l s).map f) (by rwa [τ.hasse_map, map_ne_zero_iff f inj])
    (δ.trans (γ.map f))
  exact ⟨_, y, γ, τ, has, by omega, rfl⟩

end Shape

end ArthurParameters.Ambient.Zip
