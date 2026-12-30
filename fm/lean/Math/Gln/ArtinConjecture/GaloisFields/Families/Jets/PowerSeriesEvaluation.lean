import Mathlib

set_option autoImplicit false

open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.JetRing₂

variable {ι : Type} [Finite ι] {R S : Type} [CommRing R] [CommRing S]

def box (ι : Type) [Finite ι] (N : ℕ) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => N

lemma box_mono {M N : ℕ} (h : M ≤ N) : box ι M ≤ box ι N := fun _ => h

def psum (f : R →+* S) (a : ι → S) (N : ℕ) (h : MvPowerSeries ι R) : S :=
  MvPolynomial.eval₂ f a (MvPowerSeries.trunc' R (box ι N) h)

lemma eval₂_mem (f : R →+* S) (a : ι → S) (K : Ideal S) (ha : ∀ i, a i ∈ K) (N : ℕ) (q : MvPolynomial ι R)
    (hq : ∀ d, d ≤ box ι N → q.coeff d = 0) : MvPolynomial.eval₂ f a q ∈ K ^ (N + 1) := by
  rw [MvPolynomial.eval₂_eq]
  refine Ideal.sum_mem _ fun d hd => Ideal.mul_mem_left _ _ ?_
  have hn : ¬ d ≤ box ι N := fun h => MvPolynomial.mem_support_iff.1 hd (hq d h)
  obtain ⟨i, hi⟩ : ∃ i, N < d i := by
    by_contra h
    push Not at h
    exact hn fun i => h i
  exact Ideal.prod_mem (s := d.support) _ (i := i) (Finsupp.mem_support_iff.2 (by omega))
    (Ideal.pow_le_pow_right hi (Ideal.pow_mem_pow (ha i) (d i)))

lemma psum_sub_mem (f : R →+* S) (a : ι → S) (K : Ideal S) (ha : ∀ i, a i ∈ K) {M N : ℕ} (hMN : M ≤ N)
    (h : MvPowerSeries ι R) : psum f a N h - psum f a M h ∈ K ^ M := by
  refine Ideal.pow_le_pow_right (Nat.le_succ M) ?_
  rw [psum, psum, ← MvPolynomial.eval₂_sub]
  refine eval₂_mem f a K ha M _ fun d hd => ?_
  rw [MvPolynomial.coeff_sub, MvPowerSeries.coeff_trunc', MvPowerSeries.coeff_trunc', if_pos hd,
    if_pos (hd.trans (box_mono hMN)), sub_self]

lemma psum_zero (f : R →+* S) (a : ι → S) (h : MvPowerSeries ι R) :
    psum f a 0 h = f (MvPowerSeries.constantCoeff h) := by
  have h0 : box ι 0 = 0 := Finsupp.ext fun _ => rfl
  have h1 : MvPowerSeries.trunc' R (box ι 0) h = MvPolynomial.C (MvPowerSeries.constantCoeff h) := by
    ext d
    rw [MvPowerSeries.coeff_trunc', MvPolynomial.coeff_C, h0]
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    · rw [if_neg fun h' => hd (nonpos_iff_eq_zero.mp h'), if_neg (Ne.symm hd)]
  rw [psum, h1, MvPolynomial.eval₂_C]

structure IsEvaluable (f : R →+* S) (a : ι → S) (K : Ideal S) : Prop where
  mem : ∀ i, a i ∈ K
  sep : ∀ x : S, (∀ N, x ∈ K ^ N) → x = 0
  lim : ∀ h, ∃ L, ∀ N, L - psum f a N h ∈ K ^ N

variable {f : R →+* S} {a : ι → S} {K : Ideal S}

lemma IsEvaluable.of_nilp (hm : ∀ i, a i ∈ K) (m : ℕ) (hK : K ^ m = ⊥) : IsEvaluable f a K where
  mem := hm
  sep x hx := by simpa [hK] using hx m
  lim h := by
    refine ⟨psum f a m h, fun N => ?_⟩
    rcases le_total N m with hN | hN
    · exact psum_sub_mem f a K hm hN h
    · have h1 := psum_sub_mem f a K hm hN h
      rw [hK, Ideal.mem_bot, sub_eq_zero] at h1
      simp [h1]

def IsEvaluable.val (ok : IsEvaluable f a K) (h : MvPowerSeries ι R) : S := (ok.lim h).choose

lemma IsEvaluable.val_eq (ok : IsEvaluable f a K) (h : MvPowerSeries ι R) (L : S)
    (hL : ∀ N, L - psum f a N h ∈ K ^ N) : ok.val h = L := by
  refine sub_eq_zero.1 (ok.sep _ fun N => ?_)
  have := sub_mem ((ok.lim h).choose_spec N) (hL N)
  rwa [sub_sub_sub_cancel_right] at this

lemma IsEvaluable.val_coe (ok : IsEvaluable f a K) (q : MvPolynomial ι R) :
    ok.val (q : MvPowerSeries ι R) = MvPolynomial.eval₂ f a q := by
  refine ok.val_eq _ _ fun N => Ideal.pow_le_pow_right (Nat.le_succ N) ?_
  rw [psum, ← MvPolynomial.eval₂_sub]
  refine eval₂_mem f a K ok.mem N _ fun d hd => ?_
  rw [MvPolynomial.coeff_sub, MvPowerSeries.coeff_trunc', if_pos hd, MvPolynomial.coeff_coe, sub_self]

def IsEvaluable.hom (ok : IsEvaluable f a K) : MvPowerSeries ι R →+* S where
  toFun := ok.val
  map_one' := by simpa using ok.val_coe 1
  map_zero' := by simpa using ok.val_coe 0
  map_add' h₁ h₂ := by
    refine ok.val_eq _ _ fun N => ?_
    have e : psum f a N (h₁ + h₂) = psum f a N h₁ + psum f a N h₂ := by
      rw [psum, psum, psum, map_add, MvPolynomial.eval₂_add]
    rw [e, add_sub_add_comm]
    exact add_mem ((ok.lim h₁).choose_spec N) ((ok.lim h₂).choose_spec N)
  map_mul' h₁ h₂ := by
    refine ok.val_eq _ _ fun N => ?_
    have e : psum f a N h₁ * psum f a N h₂ - psum f a N (h₁ * h₂) ∈ K ^ N := by
      refine Ideal.pow_le_pow_right (Nat.le_succ N) ?_
      rw [psum, psum, psum, ← MvPolynomial.eval₂_mul, ← MvPolynomial.eval₂_sub]
      refine eval₂_mem f a K ok.mem N _ fun d hd => ?_
      rw [MvPolynomial.coeff_sub, MvPowerSeries.coeff_trunc'_mul_trunc'_eq_coeff_mul _ _ _ hd,
        MvPowerSeries.coeff_trunc', if_pos hd, sub_self]
    have : ok.val h₁ * ok.val h₂ - psum f a N (h₁ * h₂) = (ok.val h₁ - psum f a N h₁) * ok.val h₂ +
        psum f a N h₁ * (ok.val h₂ - psum f a N h₂) + (psum f a N h₁ * psum f a N h₂ - psum f a N (h₁ * h₂)) := by
      ring
    rw [this]
    exact add_mem (add_mem (Ideal.mul_mem_right _ _ ((ok.lim h₁).choose_spec N))
      (Ideal.mul_mem_left _ _ ((ok.lim h₂).choose_spec N))) e

lemma IsEvaluable.hom_C (ok : IsEvaluable f a K) (r : R) : ok.hom (MvPowerSeries.C r) = f r := by
  rw [← MvPolynomial.coe_C]
  exact (ok.val_coe _).trans (MvPolynomial.eval₂_C f a r)

lemma IsEvaluable.hom_X (ok : IsEvaluable f a K) (i : ι) : ok.hom (MvPowerSeries.X i) = a i := by
  rw [← MvPolynomial.coe_X]
  exact (ok.val_coe _).trans (MvPolynomial.eval₂_X f a i)

lemma IsEvaluable.hom_map {R' S' : Type} [CommRing R'] [CommRing S'] {f' : R' →+* S'} {a' : ι → S'} {K' : Ideal S'}
    (ok : IsEvaluable f a K) (ok' : IsEvaluable f' a' K') (ψ : S →+* S') (j : R →+* R') (hf : ∀ r, ψ (f r) = f' (j r))
    (ha : ∀ i, ψ (a i) = a' i) (hK : K.map ψ ≤ K') (h : MvPowerSeries ι R) :
    ok'.hom (MvPowerSeries.map j h) = ψ (ok.hom h) := by
  refine ok'.val_eq _ _ fun N => ?_
  have e : psum f' a' N (MvPowerSeries.map j h) = ψ (psum f a N h) := by
    rw [psum, psum, MvPowerSeries.trunc'_map, MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left ψ]
    congr 1
    · exact RingHom.ext fun r => (hf r).symm
    · exact funext fun i => (ha i).symm
  rw [e, ← map_sub]
  refine Ideal.pow_right_mono hK N ?_
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem ψ ((ok.lim h).choose_spec N)

lemma isEvaluable_complete [IsNoetherianRing S] [IsLocalRing S] (hS : IsAdicComplete (IsLocalRing.maximalIdeal S) S)
    (hne : K ≠ ⊤) (ha : ∀ i, a i ∈ K) : IsEvaluable f a K where
  mem := ha
  sep x hx := by
    have := Ideal.iInf_pow_eq_bot_of_isLocalRing K hne
    rw [← Ideal.mem_bot, ← this]
    exact Ideal.mem_iInf.2 hx
  lim h := by
    have hle : K ≤ IsLocalRing.maximalIdeal S := IsLocalRing.le_maximalIdeal hne
    obtain ⟨L, hL⟩ := IsPrecomplete.prec hS.toIsPrecomplete (f := fun N => psum f a N h) fun {m n} hmn => by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← neg_sub]
      exact neg_mem (Ideal.pow_right_mono hle _ (psum_sub_mem f a K ha hmn h))
    refine ⟨L, fun N => ?_⟩
    rcases eq_or_ne N 0 with rfl | hN0
    · simp
    have hnt : K ^ N ≠ ⊤ := fun e => hne (top_le_iff.1 (e ▸ Ideal.pow_le_self hN0))
    haveI : Nontrivial (S ⧸ K ^ N) := Ideal.Quotient.nontrivial_iff.2 hnt
    haveI : IsLocalRing (S ⧸ K ^ N) := IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_bot,
      ← Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal (S ⧸ K ^ N)) (IsLocalRing.maximalIdeal.isMaximal _).ne_top]
    refine Ideal.mem_iInf.2 fun k => ?_
    have h1 : L - psum f a (max N k) h ∈ IsLocalRing.maximalIdeal S ^ k := by
      have := hL (max N k)
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← neg_mem_iff, neg_sub] at this
      exact Ideal.pow_le_pow_right (le_max_right _ _) this
    have h2 : Ideal.Quotient.mk (K ^ N) (psum f a (max N k) h - psum f a N h) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (psum_sub_mem f a K ha (le_max_left _ _) h)
    have e : L - psum f a N h = (L - psum f a (max N k) h) + (psum f a (max N k) h - psum f a N h) := by ring
    rw [e, map_add, h2, add_zero]
    refine Ideal.pow_right_mono ?_ k (Ideal.map_pow (Ideal.Quotient.mk (K ^ N)) _ k ▸ Ideal.mem_map_of_mem _ h1)
    exact IsLocalRing.le_maximalIdeal (by
      intro e'
      have := Ideal.comap_map_of_surjective (Ideal.Quotient.mk (K ^ N)) Ideal.Quotient.mk_surjective (IsLocalRing.maximalIdeal S)
      rw [e', Ideal.comap_top, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
        sup_eq_left.2 ((Ideal.pow_le_self hN0).trans hle)] at this
      exact (IsLocalRing.maximalIdeal.isMaximal S).ne_top this.symm)

end ArtinGaloisProofs.JetRing₂
