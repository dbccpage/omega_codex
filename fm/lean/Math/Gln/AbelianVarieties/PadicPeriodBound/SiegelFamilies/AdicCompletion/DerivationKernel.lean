import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Rows

open MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.M
variable {R : Type} [CommRing R] {g : ℕ}

def ev (C : Subring R) (ph : Fin g → R) : MvPolynomial (Fin g) C →+* R := eval₂Hom C.subtype ph
theorem ev_C (S : Subring R) (ph : Fin g → R) (x : S) : ev S ph (C x) = x := by simp [ev]
theorem ev_X (S : Subring R) (ph : Fin g → R) (k) : ev S ph (X k) = ph k := by simp [ev]

theorem ev_sub (S : Subring R) (ph : Fin g → R) (T : AddSubgroup R) (P : MvPolynomial (Fin g) S)
    (h : ∀ a ≠ 0, (P.coeff a : R) * ∏ i ∈ a.support, ph i ^ a i ∈ T) : ev S ph P - (P.coeff 0 : S) ∈ T := by
  rw [← QuotientAddGroup.eq_iff_sub_mem]
  change QuotientAddGroup.mk' T (eval₂ S.subtype ph P) = QuotientAddGroup.mk' T _
  rw [eval₂_eq, map_sum, Finset.sum_eq_single 0]
  · simp
  · exact fun a _ ha => (QuotientAddGroup.eq_zero_iff _).2 (h a ha)
  · intro h0
    simp [notMem_support_iff.1 h0]

theorem ex_poly {S S' : Subring R} (h : S ≤ S') (ph : Fin g → R) {x : R} (hx : x ∈ Subring.closure ((S : Set R) ∪ Set.range ph)) :
    ∃ P : MvPolynomial (Fin g) S', (∀ a, ((P.coeff a : S') : R) ∈ S) ∧ ev S' ph P = x := by
  have h1 : Subring.closure ((S : Set R) ∪ Set.range ph) ≤ ((ev S' ph).comp (MvPolynomial.map (Subring.inclusion h))).range := by
    rw [Subring.closure_le]
    rintro y (hy | ⟨k, rfl⟩)
    · exact ⟨C ⟨y, hy⟩, by simp [ev_C]⟩
    · exact ⟨X k, by simp [ev_X]⟩
  obtain ⟨P, rfl⟩ := h1 hx
  exact ⟨_, fun a => by rw [coeff_map]; exact (P.coeff a).2, rfl⟩

theorem ev_mem {S' : Subring R} (S : Subring R) (ph : Fin g → R) (hp : ∀ k, ph k ∈ S) (P : MvPolynomial (Fin g) S')
    (h : ∀ a, ((P.coeff a : S') : R) ∈ S) : ev S' ph P ∈ S := by
  change eval₂ S'.subtype ph P ∈ S
  rw [eval₂_eq]
  exact sum_mem fun a _ => mul_mem (h a) (prod_mem fun i _ => pow_mem (hp i) _)

theorem ex_succ {a : Fin g →₀ ℕ} (ha : a ≠ 0) : ∃ (k : Fin g) (b : Fin g →₀ ℕ), a = b + Finsupp.single k 1 := by
  obtain ⟨k, hk⟩ := Finsupp.ne_iff.1 ha
  exact ⟨k, a - Finsupp.single k 1, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hk))).symm⟩

section
variable {S : Subring R} {d : Fin g → Derivation ℤ R R} {ph : Fin g → R} (hS : ∀ k, ∀ x ∈ S, d k x = 0)
  (hp : ∀ k l, d k (ph l) = if k = l then -1 else 0)
include hS hp
theorem d_ev (k) (P : MvPolynomial (Fin g) S) : d k (ev S ph P) = -ev S ph (pderiv k P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [ev_C, hS k _ a.2, pderiv_C, map_zero, neg_zero]
  | add p p' h h' => simp only [map_add, h, h', neg_add]
  | mul_X p l h =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, h, ev_X, hp, pderiv_X, Pi.single_apply]
    by_cases e : k = l
    · subst e
      simp [ev_X]; ring
    · simp [ev_X, e, Ne.symm e]

theorem coef_mem (T : Ideal R) (h1 : ∀ k, ∀ x ∈ T, d k x ∈ T) (h2 : ∀ (N : ℕ) x, ((N : R) + 1) * x ∈ T → x ∈ T)
    (P : MvPolynomial (Fin g) S) (hP : ev S ph P ∈ T) (a) : ((P.coeff a : S) : R) ∈ T := by
  have h3 : ∀ (N : ℕ) (P : MvPolynomial (Fin g) S), (∀ a : Fin g →₀ ℕ, N ≤ a.degree → P.coeff a = 0) → ev S ph P ∈ T →
      ∀ a, ((P.coeff a : S) : R) ∈ T := by
    intro N
    induction N with
    | zero => intro P h _ a; rw [h a (Nat.zero_le _)]; exact T.zero_mem
    | succ N ih =>
      intro P h hP
      have h4 : ∀ a ≠ 0, ((P.coeff a : S) : R) ∈ T := by
        intro a ha
        obtain ⟨k, b, rfl⟩ := ex_succ ha
        have := ih (pderiv k P) (fun c hc => by
          rw [coeff_pderiv, h _ (by rw [map_add, Finsupp.degree_single]; omega), zero_mul])
          (by have := h1 k _ hP; rwa [d_ev hS hp, neg_mem_iff] at this) b
        rw [coeff_pderiv, mul_comm] at this
        exact h2 (b k) _ (by simpa using this)
      intro a
      by_cases ha : a = 0
      · subst ha
        have h5 : ev S ph P - (P.coeff 0 : S) ∈ T := ev_sub S ph T.toAddSubgroup P fun a ha => T.mul_mem_right _ (h4 a ha)
        simpa using T.sub_mem hP h5
      · exact h4 a ha
  exact h3 (P.totalDegree + 1) P (fun a ha => coeff_eq_zero_of_totalDegree_lt ha) hP a
end

def dst (d : Derivation ℤ R R) (S T : Subring R) (h : S ≤ T) : Subring R where
  carrier := {x | x ∈ S ∧ d x ∈ T}
  zero_mem' := ⟨zero_mem _, by simp⟩
  one_mem' := ⟨one_mem _, by simp⟩
  neg_mem' hx := ⟨neg_mem hx.1, by rw [map_neg]; exact neg_mem hx.2⟩
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, by rw [map_add]; exact add_mem hx.2 hy.2⟩
  mul_mem' hx hy := ⟨mul_mem hx.1 hy.1, by
    rw [Derivation.leibniz]; exact add_mem (mul_mem (h hx.1) hy.2) (mul_mem (h hy.1) hx.2)⟩
def derivationKernel₂ {ι : Type} (d : ι → Derivation ℤ R R) : Subring R where
  carrier := {x | ∀ k, d k x = 0}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' hx k := by rw [map_neg, hx k, neg_zero]
  add_mem' hx hy k := by rw [map_add, hx k, hy k, add_zero]
  mul_mem' hx hy k := by rw [Derivation.leibniz, hx k, hy k]; simp
theorem inv_mem_derivationKernel {ι : Type} (d : ι → Derivation ℤ R R) {v x : R} (h : v * x = 1) (hx : x ∈ derivationKernel₂ d) : v ∈ derivationKernel₂ d := fun k => by
  have := (d k).leibniz v x
  rw [h, Derivation.map_one_eq_zero, hx k, smul_zero, zero_add, smul_eq_mul] at this
  linear_combination -v * this - d k v * h

variable {κ : Type}
theorem L_le (L : Subring R) (u : κ → κ → R) (s) : L ≤ chB L u s := fun _ hx => Subring.subset_closure (.inl hx)
theorem u_mem (L : Subring R) (u : κ → κ → R) {s i} (hi : i ∈ s) (j) : u i j ∈ chB L u s := Subring.subset_closure (.inr ⟨i, hi, j, rfl⟩)
theorem chartSubring_le {L S : Subring R} {u : κ → κ → R} {s} (h : L ≤ S) (h' : ∀ i ∈ s, ∀ j, u i j ∈ S) : chB L u s ≤ S :=
  Subring.closure_le.2 (by rintro x (hx | ⟨i, hi, j, rfl⟩); exacts [h hx, h' i hi j])
theorem chB_mono (L : Subring R) (u : κ → κ → R) {s s' : Set κ} (h : s ⊆ s') : chB L u s ≤ chB L u s' :=
  chartSubring_le (L_le _ _ _) fun _ hi j => u_mem _ _ (h hi) j
theorem B_le (B : Subring R) (ph : κ → Fin g → R) (s) : B ≤ chG B ph s := fun _ hx => Subring.subset_closure (.inl hx)
theorem phi_mem_extendedChart (B : Subring R) (ph : κ → Fin g → R) {s i} (hi : i ∈ s) (k) : ph i k ∈ chG B ph s := Subring.subset_closure (.inr ⟨i, hi, k, rfl⟩)
theorem chG_le {B S : Subring R} {ph : κ → Fin g → R} {s} (h : B ≤ S) (h' : ∀ i ∈ s, ∀ k, ph i k ∈ S) : chG B ph s ≤ S :=
  Subring.closure_le.2 (by rintro x (hx | ⟨i, hi, j, rfl⟩); exacts [h hx, h' i hi j])
theorem chartExtension_le_closure_single {B : Subring R} {ph : κ → Fin g → R} {s} (i) (h : ∀ j ∈ s, ∀ k, ph j k - ph i k ∈ B) :
    chG B ph s ≤ Subring.closure ((B : Set R) ∪ Set.range (ph i)) :=
  chG_le (fun _ hx => Subring.subset_closure (.inl hx)) fun j hj k => by
    have := add_mem (Subring.subset_closure (s := (B : Set R) ∪ Set.range (ph i)) (.inl (h j hj k))) (Subring.subset_closure (.inr ⟨k, rfl⟩))
    rwa [sub_add_cancel] at this
theorem chB_map {R' : Type} [CommRing R'] (π : R →+* R') (L : Subring R) (L' : Subring R') (h : ∀ x ∈ L, π x ∈ L') (u : κ → κ → R) (s) :
    (chB L u s).map π ⊔ L' = chB L' (fun i j => π (u i j)) s :=
  le_antisymm (sup_le (Subring.map_le_iff_le_comap.2 (chartSubring_le (fun x hx => L_le L' _ s (h x hx)) fun _ hi j => u_mem L' (fun i j => π (u i j)) hi j)) (L_le _ _ _))
    (chartSubring_le le_sup_right fun _ hi j => (le_sup_left : (chB L u s).map π ≤ _) ⟨_, u_mem _ _ hi j, rfl⟩)

variable {n : ℕ} {X : Dat R n g κ}
theorem uu (hR : X.Rules) (i j) : X.u i j * X.u j i = 1 := by rw [hR.coc.2.2, hR.coc.2.1]
theorem zeta_mem (hR : X.Rules) {S : Subring R} {i j} (h1 : X.B {i} ≤ S) (h2 : X.u j i ∈ S) (k) : X.ph j k - X.ph i k ∈ S := by
  have := mul_mem h2 (h1 (hR.du i j k).2.2)
  rwa [(hR.du i j k).2.1, ← mul_assoc, uu hR, one_mul] at this
theorem chartRing_mono₂ (hG : X.Gen) {s s' : Set κ} (h : s ⊆ s') : X.B s ≤ X.B s' := by
  rw [(hG.1 s).1, (hG.1 s').1]; exact chB_mono _ _ h
theorem baseRing_le_chartRing_of_gen (hG : X.Gen) (s) : X.L ≤ X.B s := by rw [(hG.1 s).1]; exact L_le _ _ _
theorem transition_mem_chartRing (hG : X.Gen) {s i} (hi : i ∈ s) (j) : X.u i j ∈ X.B s := by rw [(hG.1 s).1]; exact u_mem _ _ hi j
theorem primitive_sub_mem_chartRing (hG : X.Gen) (hR : X.Rules) {s i j} (hi : i ∈ s) (hj : j ∈ s) (k) : X.ph j k - X.ph i k ∈ X.B s :=
  zeta_mem hR (chartRing_mono₂ hG (Set.singleton_subset_iff.2 hi)) (transition_mem_chartRing hG hj i) k
theorem gtop (hG : X.Gen) (hR : X.Rules) (i x) : x ∈ Subring.closure ((X.B Set.univ : Set R) ∪ Set.range (X.ph i)) :=
  chartExtension_le_closure_single (s := Set.univ) i (fun _ hj k => primitive_sub_mem_chartRing hG hR (Set.mem_univ _) hj k) (by rw [← (hG.1 _).2, hG.2]; trivial)
theorem gw (hG : X.Gen) (hR : X.Rules) (s) : X.B s ≤ derivationKernel₂ fun k => X.d (wi k) := by
  rw [(hG.1 s).1]; exact chartSubring_le (fun x hx k => hR.base.1 _ x hx) fun i _ j k => (hR.du i j k).1

end MumfordTateTateForms.LG.LevelRing.M
