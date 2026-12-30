import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.CohenCoefficientRings
import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.YSmooth

variable {p a : ℕ} [Fact p.Prime]

abbrev PS (p a : ℕ) [Fact p.Prime] : Type := MvPowerSeries (Fin a) ℤ_[p]

abbrev pd (i : Fin a) : Derivation ℤ_[p] (PS p a) (PS p a) := MvPowerSeries.pderiv i

abbrev red : PS p a →+* MvPowerSeries (Fin a) (ZMod p) := MvPowerSeries.map PadicInt.toZMod

theorem toZMod_eq_zero {c : ℤ_[p]} (h : PadicInt.toZMod c = 0) : ∃ u, c = (p : ℤ_[p]) * u := by
  have h' : c ∈ RingHom.ker (PadicInt.toZMod (p := p)) := h
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h'
  exact h'

theorem coeff_natMul (k : ℕ) (h : PS p a) (m : Fin a →₀ ℕ) :
    MvPowerSeries.coeff m ((k : PS p a) * h) = (k : ℤ_[p]) * MvPowerSeries.coeff m h := by
  rw [← map_natCast (MvPowerSeries.C (σ := Fin a) (R := ℤ_[p])), MvPowerSeries.coeff_C_mul]

theorem red_eq_zero {f : PS p a} (h : red f = 0) : ∃ g, f = (p : PS p a) * g := by
  have H : ∀ m, ∃ u, MvPowerSeries.coeff m f = (p : ℤ_[p]) * u := fun m => toZMod_eq_zero (by
    simpa using congrArg (MvPowerSeries.coeff m) h)
  choose u hu using H
  obtain ⟨g, hg⟩ : ∃ g : PS p a, ∀ m, MvPowerSeries.coeff m g = u m := ⟨u, fun _ => rfl⟩
  refine ⟨g, MvPowerSeries.ext fun m => ?_⟩
  rw [coeff_natMul, hu, hg]

theorem p_mul_cancel {h : PS p a} (e : (p : PS p a) * h = 0) : h = 0 := by
  refine MvPowerSeries.ext fun m => ?_
  have := congrArg (MvPowerSeries.coeff m) e
  rw [coeff_natMul, map_zero, mul_eq_zero] at this
  rw [map_zero]
  exact this.resolve_left (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

theorem red_surjective : Function.Surjective (red : PS p a → _) := by
  intro f
  obtain ⟨g, hg⟩ : ∃ g : PS p a, ∀ m, MvPowerSeries.coeff m g = ((MvPowerSeries.coeff m f).val : ℤ_[p]) :=
    ⟨fun m => ((MvPowerSeries.coeff m f).val : ℤ_[p]), fun _ => rfl⟩
  refine ⟨g, MvPowerSeries.ext fun m => ?_⟩
  simp [red, hg]

def ex (e : Fin a → Fin p) : Fin a →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)

@[simp] theorem ex_apply (e : Fin a → Fin p) (i : Fin a) : ex e i = (e i : ℕ) := rfl

theorem pow_eq_expand (g : MvPowerSeries (Fin a) (ZMod p)) :
    g ^ p = MvPowerSeries.expand p (Fact.out : p.Prime).ne_zero g := by
  rw [← MvPowerSeries.map_frobenius_expand p (Fact.out : p.Prime).ne_zero, ZMod.frobenius_zmod,
    MvPowerSeries.map_id, RingHom.id_apply]

theorem monomial_eq_prod {S : Type} [CommRing S] (u : Fin a →₀ ℕ) :
    MvPowerSeries.monomial u (1 : S) = ∏ i, (MvPowerSeries.X i : MvPowerSeries (Fin a) S) ^ u i := by
  rw [← MvPolynomial.coe_monomial, MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_prod]
  simp

theorem coeff_normal (c : (Fin a → Fin p) → MvPowerSeries (Fin a) (ZMod p)) (e : Fin a → Fin p) (q : Fin a →₀ ℕ) :
    MvPowerSeries.coeff (ex e + p • q) (∑ e', (∏ i, MvPowerSeries.X i ^ (e' i : ℕ)) * c e' ^ p)
      = MvPowerSeries.coeff q (c e) := by
  classical
  have hm : ∀ e' : Fin a → Fin p,
      (∏ i, (MvPowerSeries.X i : MvPowerSeries (Fin a) (ZMod p)) ^ (e' i : ℕ)) = MvPowerSeries.monomial (ex e') 1 :=
    fun e' => by rw [monomial_eq_prod]; rfl
  rw [map_sum, Finset.sum_eq_single e]
  · rw [hm, pow_eq_expand, MvPowerSeries.coeff_monomial_mul, if_pos le_self_add, one_mul, add_tsub_cancel_left,
      MvPowerSeries.coeff_expand_smul]
  · intro e' _ ne
    rw [hm, pow_eq_expand, MvPowerSeries.coeff_monomial_mul]
    split_ifs with le
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
      rw [one_mul, MvPowerSeries.coeff_expand_of_not_dvd (i := i)]
      intro hd
      apply hi
      have l : (e' i : ℕ) ≤ (e i : ℕ) + p * q i := by simpa using le i
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, ex_apply, smul_eq_mul] at hd
      have := (Nat.modEq_iff_dvd' l).2 hd
      have h2 : ((e' i : ℕ) : ℕ) % p = ((e i : ℕ) + p * q i) % p := this
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (e' i).2, Nat.mod_eq_of_lt (e i).2] at h2
      exact Fin.ext h2
    · rfl
  · exact fun h => absurd (Finset.mem_univ _) h

theorem decomp (f : PS p a) : ∃ (g : (Fin a → Fin p) → PS p a) (h : PS p a),
    f = ∑ e, (∏ i, MvPowerSeries.X i ^ (e i : ℕ)) * g e ^ p + (p : PS p a) * h := by
  let c : (Fin a → Fin p) → MvPowerSeries (Fin a) (ZMod p) := fun e q => MvPowerSeries.coeff (ex e + p • q) (red f)
  choose g hg using fun e => red_surjective (c e)
  have key : red (f - ∑ e, (∏ i, MvPowerSeries.X i ^ (e i : ℕ)) * g e ^ p) = 0 := by
    simp only [map_sub, map_sum, map_mul, map_prod, map_pow, red, MvPowerSeries.map_X]
    rw [sub_eq_zero]
    refine MvPowerSeries.ext fun m => ?_
    have pp := (Fact.out : p.Prime).pos
    obtain ⟨e, q, rfl⟩ : ∃ e q, m = ex (p := p) e + p • q := by
      refine ⟨fun i => ⟨m i % p, Nat.mod_lt _ pp⟩, Finsupp.equivFunOnFinite.symm fun i => m i / p, Finsupp.ext fun i => ?_⟩
      simp [Nat.mod_add_div]
    simp only [red] at hg
    simp only [hg, coeff_normal]
    rfl
  obtain ⟨h, hh⟩ := red_eq_zero key
  exact ⟨g, h, by rw [← hh]; abel⟩

theorem decomp_inj {g : (Fin a → Fin p) → PS p a} {h : PS p a}
    (e0 : ∑ e, (∏ i, MvPowerSeries.X i ^ (e i : ℕ)) * g e ^ p + (p : PS p a) * h = 0) (e : Fin a → Fin p) :
    ∃ g', g e = (p : PS p a) * g' := by
  refine red_eq_zero (MvPowerSeries.ext fun q => ?_)
  have p0 : (red (p : PS p a)) = 0 := by
    rw [map_natCast, ← map_natCast (MvPowerSeries.C (σ := Fin a) (R := ZMod p)), ZMod.natCast_self, map_zero]
  have e1 := congrArg red e0
  simp only [map_add, map_mul, map_sum, map_prod, map_pow, p0, zero_mul, add_zero, map_zero] at e1
  simp only [red, MvPowerSeries.map_X] at e1
  have := congrArg (MvPowerSeries.coeff (ex e + p • q)) e1
  rw [coeff_normal] at this
  simpa using this

section Sq
variable {B C : Type} [CommRing B] [CommRing C]

theorem sum_mem_of {E : Type} [AddCommMonoid E] {G : Set E} (h0 : (0 : E) ∈ G) (hadd : ∀ x ∈ G, ∀ y ∈ G, x + y ∈ G)
    {κ : Type} (s : Finset κ) (F : κ → E) (h : ∀ i ∈ s, F i ∈ G) : ∑ i ∈ s, F i ∈ G :=
  Finset.sum_induction F (· ∈ G) (fun x y hx hy => hadd x hx y hy) h0 h

theorem exists_section {E : Type} [CommRing E] (F : E →+* PS p a) (hF : Function.Surjective F)
    (sq0 : ∀ w, F w = 0 → w * w = 0) (pk : ∀ w, F w = 0 → (p : E) * w = 0) :
    ∃ s : PS p a →+* E, ∀ f, F (s f) = f := by
  classical
  have pp := (Fact.out : p.Prime)
  choose l hl using hF
  let X' : Fin a → E := fun i => l (MvPowerSeries.X i)
  let G : Set E := {x | ∃ (u : (Fin a → Fin p) → E) (v : E), x = ∑ e, (∏ i, X' i ^ (e i : ℕ)) * u e ^ p + (p : E) * v}
  have hadd : ∀ x ∈ G, ∀ y ∈ G, x + y ∈ G := by
    rintro _ ⟨u, v, rfl⟩ _ ⟨u', v', rfl⟩
    choose r hr using fun e => exists_add_pow_prime_eq pp (u e) (u' e)
    refine ⟨fun e => u e + u' e, v + v' - ∑ e, (∏ i, X' i ^ (e i : ℕ)) * (u e * u' e * r e), ?_⟩
    simp only [hr, mul_sub, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    have : ∀ e : Fin a → Fin p, (∏ i, X' i ^ (e i : ℕ)) * ((p : E) * u e * u' e * r e)
        = (p : E) * ((∏ i, X' i ^ (e i : ℕ)) * (u e * u' e * r e)) := fun e => by ring
    simp only [this]
    ring
  have hp_mem : ∀ v : E, (p : E) * v ∈ G := fun v => ⟨fun _ => 0, v, by simp [zero_pow pp.ne_zero]⟩
  have h0 : (0 : E) ∈ G := by simpa using hp_mem 0
  have hterm : ∀ (e : Fin a → ℕ) (u : E), (∏ i, X' i ^ e i) * u ^ p ∈ G := by
    intro e u
    refine ⟨Function.update (fun _ => 0) (fun i => ⟨e i % p, Nat.mod_lt _ pp.pos⟩) ((∏ i, X' i ^ (e i / p)) * u), 0, ?_⟩
    rw [mul_zero, add_zero, Finset.sum_eq_single fun i => (⟨e i % p, Nat.mod_lt _ pp.pos⟩ : Fin p)]
    · rw [Function.update_self, mul_pow, ← mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine congrArg (· * u ^ p) (Finset.prod_congr rfl fun i _ => ?_)
      rw [← pow_mul, ← pow_add, mul_comm _ p, Nat.mod_add_div]
    · intro e' _ ne
      rw [Function.update_of_ne ne, zero_pow pp.ne_zero, mul_zero]
    · simp
  have hmul : ∀ x ∈ G, ∀ y ∈ G, x * y ∈ G := by
    rintro _ ⟨u, v, rfl⟩ _ ⟨u', v', rfl⟩
    rw [add_mul, mul_add, mul_assoc (p : E), mul_left_comm _ (p : E) v', Finset.sum_mul_sum]
    refine hadd _ (hadd _ (sum_mem_of h0 hadd _ _ fun e _ => sum_mem_of h0 hadd _ _ fun e' _ => ?_) _ (hp_mem _)) _ (hp_mem _)
    convert hterm (fun i => (e i : ℕ) + (e' i : ℕ)) (u e * u' e') using 1
    simp only [pow_add, Finset.prod_mul_distrib]
    ring
  have hX : ∀ i, F (X' i) = MvPowerSeries.X i := fun i => hl _
  have ex1 : ∀ f : PS p a, ∃ x ∈ G, F x = f := by
    intro f
    obtain ⟨g, h, rfl⟩ := decomp f
    exact ⟨_, ⟨fun e => l (g e), l h, rfl⟩, by simp [map_prod, hl, hX]⟩
  have uniq : ∀ x ∈ G, F x = 0 → x = 0 := by
    rintro _ ⟨u, v, rfl⟩ hx
    have hx' := hx
    simp only [map_add, map_mul, map_sum, map_prod, map_pow, map_natCast, hX] at hx'
    choose g hg using fun e => decomp_inj hx' e
    have hu : ∀ e, ∃ t, u e ^ p = (p : E) * t := by
      intro e
      obtain ⟨w, hwd⟩ : ∃ w, w = u e - (p : E) * l (g e) := ⟨_, rfl⟩
      have hw : F w = 0 := by simp [hwd, hl, hg]
      obtain ⟨r, hr⟩ := exists_add_pow_prime_eq pp ((p : E) * l (g e)) w
      have wp : w ^ p = 0 := pow_eq_zero_of_le pp.two_le (by rw [sq, sq0 w hw])
      refine ⟨(p : E) ^ (p - 1) * l (g e) ^ p + (p : E) * l (g e) * w * r, ?_⟩
      rw [show u e = (p : E) * l (g e) + w by rw [hwd]; ring, hr, wp, mul_pow, ← mul_pow_sub_one pp.ne_zero (p : E)]
      ring
    choose t ht using hu
    obtain ⟨v', hv⟩ : ∃ v', ∑ e, (∏ i, X' i ^ (e i : ℕ)) * u e ^ p + (p : E) * v = (p : E) * v' :=
      ⟨∑ e, (∏ i, X' i ^ (e i : ℕ)) * t e + v, by simp only [ht, mul_add, Finset.mul_sum, mul_left_comm]⟩
    rw [hv] at hx ⊢
    rw [map_mul, map_natCast] at hx
    exact pk _ (p_mul_cancel hx)
  have heq : ∀ x ∈ G, ∀ y ∈ G, F x = F y → x = y := by
    intro x hx y hy h
    obtain ⟨m, hm, hm1⟩ := ex1 (-F y)
    have e1 := uniq _ (hadd _ hx _ hm) (by rw [map_add, hm1, h, add_neg_cancel])
    have e2 := uniq _ (hadd _ hy _ hm) (by rw [map_add, hm1, add_neg_cancel])
    exact add_right_cancel (e1.trans e2.symm)
  choose G' hG hG1 using ex1
  exact ⟨{  toFun := G'
            map_one' := heq _ (hG 1) _ (by simpa using hterm (fun _ => 0) 1) ((hG1 1).trans (map_one F).symm)
            map_zero' := heq _ (hG 0) _ h0 ((hG1 0).trans (map_zero F).symm)
            map_add' := fun x y => heq _ (hG _) _ (hadd _ (hG x) _ (hG y)) (by rw [map_add, hG1, hG1, hG1])
            map_mul' := fun x y => heq _ (hG _) _ (hmul _ (hG x) _ (hG y)) (by rw [map_mul, hG1, hG1, hG1]) }, hG1⟩

theorem lift_sq (π : B →+* C) (hπ : Function.Surjective π) (h2 : ∀ x y, π x = 0 → π y = 0 → x * y = 0)
    (hp : ∀ x, π x = 0 → (p : B) * x = 0) (φ : PS p a →+* C) : ∃ g : PS p a →+* B, π.comp g = φ := by
  let E : Subring (PS p a × B) := (φ.comp (RingHom.fst _ _)).eqLocus (π.comp (RingHom.snd _ _))
  let F : E →+* PS p a := (RingHom.fst _ _).comp E.subtype
  let S : E →+* B := (RingHom.snd _ _).comp E.subtype
  have ker0 : ∀ w : E, F w = 0 → π (S w) = 0 := fun w hw => by
    have e : φ (F w) = π (S w) := w.2
    rw [hw, map_zero] at e
    exact e.symm
  have ext0 : ∀ w : E, F w = 0 → S w = 0 → w = 0 := fun w h h' => Subtype.ext (Prod.ext h h')
  obtain ⟨s, hs⟩ := exists_section F (fun f => (hπ (φ f)).elim fun y hy => ⟨⟨(f, y), hy.symm⟩, rfl⟩)
    (fun w hw => ext0 _ (by rw [map_mul, hw, mul_zero]) (by rw [map_mul]; exact h2 _ _ (ker0 w hw) (ker0 w hw)))
    (fun w hw => ext0 _ (by rw [map_mul, hw, mul_zero]) (by rw [map_mul, map_natCast]; exact hp _ (ker0 w hw)))
  refine ⟨S.comp s, RingHom.ext fun f => ?_⟩
  have e : φ (F (s f)) = π (S (s f)) := (s f).2
  rw [hs] at e
  exact e.symm

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def jac (s : ι → PS p a) (σ : ι → Fin a) : Matrix ι ι (PS p a) := .of fun j l => pd (σ l) (s j)

theorem lift_sq_zero (π : B →+* C) (hπ : Function.Surjective π) (h2 : ∀ x y, π x = 0 → π y = 0 → x * y = 0)
    (hp : ∀ x, π x = 0 → (p : B) * x = 0) (s : ι → PS p a) (σ : ι → Fin a) (φ : PS p a →+* C)
    (hs : ∀ j, φ (s j) = 0) (hu : IsUnit (φ (jac s σ).det)) :
    ∃ g : PS p a →+* B, π.comp g = φ ∧ ∀ j, g (s j) = 0 := by
  obtain ⟨g0, rfl⟩ := lift_sq π hπ h2 hp φ
  obtain ⟨w, hw⟩ := hu.exists_left_inv
  obtain ⟨v, rfl⟩ := hπ w
  let M := (jac s σ).map g0
  have hdet : M.det = g0 (jac s σ).det := (RingHom.map_det g0 _).symm
  let y : ι → B := fun j => g0 (s j)
  let x : ι → B := fun l => -(v * Matrix.mulVec M.adjugate y l)
  have hy : ∀ j, π (y j) = 0 := hs
  have hx : ∀ l, π (x l) = 0 := fun l => by
    simp [x, Matrix.mulVec, dotProduct, hy]
  let Df : PS p a → B := fun f => ∑ l, x l * g0 (pd (σ l) f)
  have hD : ∀ f, π (Df f) = 0 := fun f => by simp [Df, hx]
  let g : PS p a →+* B :=
    { toFun := fun f => g0 f + Df f
      map_one' := by simp [Df]
      map_zero' := by simp [Df]
      map_add' := fun f h => by simp [Df, mul_add, Finset.sum_add_distrib]; abel
      map_mul' := fun f h => by
        have e : Df (f * h) = g0 f * Df h + g0 h * Df f := by
          simp only [Df, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun l _ => by ring
        rw [map_mul, e]
        linear_combination -(h2 _ _ (hD f) (hD h)) }
  refine ⟨g, RingHom.ext fun f => by simp [g, hD], fun j => ?_⟩
  have hv : (v * M.det) * y j = y j := by
    have : π (v * M.det - 1) = 0 := by
      rw [map_sub, map_mul, map_one, hdet]; simpa [sub_eq_zero] using hw
    linear_combination h2 _ _ this (hy j)
  have hM : Matrix.mulVec M (Matrix.mulVec M.adjugate y) j = M.det * y j := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl
  have hDj : Df (s j) = -(v * Matrix.mulVec M (Matrix.mulVec M.adjugate y) j) := by
    simp only [Df, x, Matrix.mulVec, dotProduct, M, jac, Matrix.map_apply, Matrix.of_apply, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  show g0 (s j) + Df (s j) = 0
  rw [hDj, hM]
  linear_combination -hv

end Sq

theorem lift_chain {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → PS p a) (σ : ι → Fin a) (k : ℕ) :
    ∀ (B C : Type) [CommRing B] [CommRing C] (π : B →+* C) (M : Ideal B),
      Function.Surjective π → IsNilpotent M → RingHom.ker π ≤ M → (p : B) ∈ M → RingHom.ker π * M ^ k = ⊥ →
      ∀ φ : PS p a →+* C, (∀ j, φ (s j) = 0) → IsUnit (φ (jac s σ).det) →
      ∃ g : PS p a →+* B, π.comp g = φ ∧ ∀ j, g (s j) = 0 := by
  induction k with
  | zero =>
    intro B C _ _ π M hπ _ _ _ h φ hs _
    rw [pow_zero, mul_one] at h
    have inj : Function.Injective π := (RingHom.injective_iff_ker_eq_bot π).2 h
    let e := RingEquiv.ofBijective π ⟨inj, hπ⟩
    exact ⟨e.symm.toRingHom.comp φ, RingHom.ext fun x => e.apply_symm_apply (φ x), fun j => by simp [hs]⟩
  | succ k ih =>
    intro B C _ _ π M hπ hM le pM h φ hs hu
    let K : Ideal B := RingHom.ker π * M ^ k
    let q : B →+* B ⧸ K := Ideal.Quotient.mk K
    have Kle : K ≤ RingHom.ker π := Ideal.mul_le_left
    let π1 : B ⧸ K →+* C := Ideal.Quotient.lift K π fun x hx => Kle hx
    have kerπ1 : RingHom.ker π1 = (RingHom.ker π).map q := Ideal.ker_quotient_lift π Kle
    obtain ⟨g, hg, hgs⟩ := ih (B ⧸ K) C π1 (M.map q) (fun c => (hπ c).elim fun b hb => ⟨q b, hb⟩)
      (by
        obtain ⟨n, hn⟩ := hM
        refine ⟨n, ?_⟩
        rw [← Ideal.map_pow, hn]
        exact Ideal.map_bot)
      (by rw [kerπ1]; exact Ideal.map_mono le)
      (by simpa using Ideal.mem_map_of_mem q pM)
      (by rw [kerπ1, ← Ideal.map_pow, ← Ideal.map_mul]; exact Ideal.map_quotient_self K) φ hs hu
    have unit : IsUnit (g (jac s σ).det) := by
      rw [← hg] at hu
      obtain ⟨c, hc⟩ := IsUnit.exists_left_inv hu
      obtain ⟨c, rfl⟩ := hπ c
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (g (jac s σ).det)
      rw [← hy]
      have e : π (c * y) = 1 := by
        rw [RingHom.comp_apply, ← hy] at hc
        rw [map_mul]; exact hc
      have : IsNilpotent (c * y - 1) := by
        obtain ⟨n, hn⟩ := hM
        refine ⟨n, ?_⟩
        have := Ideal.pow_mem_pow (le (show c * y - 1 ∈ RingHom.ker π by simp [RingHom.mem_ker, e])) n
        rwa [hn] at this
      have : IsUnit (c * y) := by simpa using this.isUnit_one_add
      exact (isUnit_of_mul_isUnit_right this).map q
    have mm : ∀ {x y : B}, x ∈ K → y ∈ M → x * y = 0 := fun {x y} hx hy => by
      have := Ideal.mul_mem_mul hx hy
      rw [show K * M = ⊥ from by rw [mul_assoc, ← pow_succ]; exact h] at this
      exact this
    obtain ⟨g', hg', hs'⟩ := lift_sq_zero q Ideal.Quotient.mk_surjective
      (fun x y hx hy => mm (Ideal.Quotient.eq_zero_iff_mem.1 hx) (le (Kle (Ideal.Quotient.eq_zero_iff_mem.1 hy))))
      (fun x hx => by rw [mul_comm]; exact mm (Ideal.Quotient.eq_zero_iff_mem.1 hx) pM) s σ g hgs unit
    exact ⟨g', by rw [← hg, ← hg']; rfl, hs'⟩

theorem lift {B : Type} [CommRing B] {ι : Type} [Fintype ι] [DecidableEq ι] (hB : IsNilpotent (p : B))
    {N : Ideal B} (hN : IsNilpotent N) (s : ι → PS p a) (σ : ι → Fin a) (φ : PS p a →+* B ⧸ N)
    (hs : ∀ j, φ (s j) = 0) (hu : IsUnit (φ (jac s σ).det)) :
    ∃ g : PS p a →+* B, (Ideal.Quotient.mk N).comp g = φ ∧ ∀ j, g (s j) = 0 := by
  let M : Ideal B := N ⊔ Ideal.span {(p : B)}
  obtain ⟨i, hi⟩ := hN
  obtain ⟨j, hj⟩ := hB
  have hM : M ^ (i + j) = ⊥ := le_bot_iff.1 (Ideal.sup_pow_add_le_pow_sup_pow.trans (by
    rw [hi, Ideal.span_singleton_pow, hj, Ideal.span_singleton_eq_bot.2 rfl]; simp))
  exact lift_chain s σ (i + j) B (B ⧸ N) (Ideal.Quotient.mk N) M Ideal.Quotient.mk_surjective ⟨_, hM⟩
    (by rw [Ideal.mk_ker]; exact le_sup_left) (le_sup_right (a := N) (Ideal.mem_span_singleton_self _))
    (by rw [hM, Ideal.mul_bot]) φ hs hu

section Deriv
variable {k : Type} [Field k] (φ : PS p a →+* k)

theorem deriv_eq (hp : (p : k) = 0) (D : PS p a → k) (hadd : ∀ x y, D (x + y) = D x + D y)
    (hmul : ∀ x y, D (x * y) = φ x * D y + φ y * D x) (f : PS p a) :
    D f = ∑ i, D (MvPowerSeries.X i) * φ (pd i f) := by
  classical
  let Δ : PS p a → k := fun f => D f - ∑ i, D (MvPowerSeries.X i) * φ (pd i f)
  have aadd : ∀ x y, Δ (x + y) = Δ x + Δ y := fun x y => by
    simp only [Δ, hadd, map_add, mul_add, Finset.sum_add_distrib]; ring
  have amul : ∀ x y, Δ (x * y) = φ x * Δ y + φ y * Δ x := fun x y => by
    simp only [Δ, hmul, Derivation.leibniz, smul_eq_mul, map_add, map_mul, mul_sub, Finset.mul_sum]
    have : ∀ i, D (MvPowerSeries.X i) * (φ x * φ (pd i y) + φ y * φ (pd i x))
        = φ x * (D (MvPowerSeries.X i) * φ (pd i y)) + φ y * (D (MvPowerSeries.X i) * φ (pd i x)) := fun i => by ring
    simp only [this, Finset.sum_add_distrib]
    ring
  have aX : ∀ j, Δ (MvPowerSeries.X j) = 0 := fun j => by
    have : ∀ i, φ (pd i (MvPowerSeries.X j : PS p a)) = if i = j then 1 else 0 := fun i => by
      split_ifs with h
      · subst h; simp [pd, MvPowerSeries.pderiv_X_self]
      · simp [pd, MvPowerSeries.pderiv_X_of_ne (Ne.symm h)]
    simp only [Δ, this]
    simp
  let H : AddMonoidHom (PS p a) k := AddMonoidHom.mk' Δ aadd
  have a1 : Δ 1 = 0 := by
    have := amul 1 1
    simp only [mul_one, map_one, one_mul] at this
    linear_combination -this
  have apow : ∀ (x : PS p a) (n : ℕ), Δ (x ^ n) = n * φ x ^ (n - 1) * Δ x := fun x (n : ℕ) => by
    induction n with
    | zero => simp [a1]
    | succ n ih =>
      rw [pow_succ, amul, ih, map_pow, Nat.add_sub_cancel]
      rcases n with _ | n
      · simp
      · simp only [Nat.add_sub_cancel, pow_succ]; push_cast; ring
  have ap : ∀ x, Δ ((p : PS p a) * x) = 0 := fun x => by
    rw [← nsmul_eq_mul]
    show H (p • x) = 0
    rw [map_nsmul, nsmul_eq_mul, hp, zero_mul]
  have aprod : ∀ e : Fin a → Fin p, Δ (∏ i, MvPowerSeries.X i ^ (e i : ℕ)) = 0 := fun e =>
    Finset.prod_induction _ (fun x => Δ x = 0) (fun x y hx hy => by rw [amul, hx, hy]; simp) a1
      fun i _ => by rw [apow, aX, mul_zero]
  obtain ⟨g, h, rfl⟩ := decomp f
  have : Δ (∑ e, (∏ i, MvPowerSeries.X i ^ (e i : ℕ)) * g e ^ p + (p : PS p a) * h) = 0 := by
    rw [aadd, ap, add_zero]
    show H _ = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun e _ => ?_
    show Δ _ = 0
    rw [amul, aprod, apow, hp]; simp
  exact sub_eq_zero.1 this

end Deriv

theorem exists_minor {k : Type} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι (Fin a) k)
    (r : A.rank = Fintype.card ι) : ∃ σ : ι → Fin a, (A.submatrix id σ).det ≠ 0 := by
  rw [Matrix.rank_eq_finrank_span_cols] at r
  obtain ⟨f, hf, -, li⟩ := Submodule.exists_fun_fin_finrank_span_eq k (Set.range A.col)
  choose c hc using hf
  let e : ι ≃ Fin (Module.finrank k (Submodule.span k (Set.range A.col))) :=
    (Fintype.equivFin ι).trans (finCongr r.symm)
  refine ⟨c ∘ e, fun hd => ?_⟩
  have : LinearIndependent k (A.submatrix id (c ∘ e)).col := by
    have e2 : (A.submatrix id (c ∘ e)).col = f ∘ e := funext fun j => (funext fun i => rfl : _ = A.col (c (e j))).trans (hc _)
    rw [e2]
    exact li.comp _ e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 this)).ne_zero hd

open IsLocalRing in
theorem exists_derivation {C : Type} [CommRing C] [IsLocalRing C] (hp : (p : C) = 0)
    (l : Module.Dual (ResidueField C) (CotangentSpace C)) :
    ∃ δ : C → ResidueField C, (∀ x y, δ (x + y) = δ x + δ y) ∧
      (∀ x y, δ (x * y) = residue C x * δ y + residue C y * δ x) ∧
      ∀ x : maximalIdeal C, δ x = l ((maximalIdeal C).toCotangent x) := by
  let f : C ⧸ maximalIdeal C ^ 2 →+* ResidueField C :=
    Ideal.Quotient.lift _ (residue C) fun x hx => (residue_eq_zero_iff x).2 (Ideal.pow_le_self two_ne_zero hx)
  obtain ⟨S, inj, su⟩ := ArtinSoluble.CA.CohenRing.exists_field p f
    (fun y => (residue_surjective y).elim fun x hx => ⟨Ideal.Quotient.mk _ x, hx⟩)
    (by rw [← map_natCast (Ideal.Quotient.mk (maximalIdeal C ^ 2)), hp, map_zero])
    (Ideal.Quotient.mk_surjective.forall.2 fun x hx => by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_le_pow_right (Fact.out : p.Prime).two_le (Ideal.pow_mem_pow ((residue_eq_zero_iff x).1 hx) p))
  have H : ∀ x : C, ∃ t : C, Ideal.Quotient.mk _ t ∈ S ∧ x - t ∈ maximalIdeal C := fun x => by
    obtain ⟨s, hs, e⟩ := su (Ideal.Quotient.mk _ x)
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective s
    exact ⟨t, hs, (residue_eq_zero_iff _).1 (by rw [map_sub, sub_eq_zero]; exact e.symm)⟩
  choose t tS tm using H
  let δ : C → ResidueField C := fun x => l ((maximalIdeal C).toCotangent ⟨x - t x, tm x⟩)
  have indep : ∀ (x t' : C) (h : Ideal.Quotient.mk _ t' ∈ S) (h' : x - t' ∈ maximalIdeal C),
      δ x = l ((maximalIdeal C).toCotangent ⟨x - t', h'⟩) := fun x t' h h' => by
    refine congrArg l ((Ideal.toCotangent_eq (maximalIdeal C)).2 ?_)
    have d := inj _ (sub_mem h (tS x)) (by
      show residue C t' - residue C (t x) = 0
      rw [← map_sub, residue_eq_zero_iff]
      simpa using sub_mem (tm x) h')
    rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem] at d
    convert d using 1
    simp
  refine ⟨δ, fun x y => ?_, fun x y => ?_, fun x => ?_⟩
  · rw [indep (x + y) (t x + t y) (by rw [map_add]; exact add_mem (tS x) (tS y))
      (by convert add_mem (tm x) (tm y) using 1; ring)]
    simp only [δ]
    rw [← map_add, ← map_add]
    exact congrArg l (congrArg _ (Subtype.ext (by simp; ring)))
  · have hm : x * y - t x * t y ∈ maximalIdeal C := by
      convert add_mem ((maximalIdeal C).mul_mem_left (t x) (tm y)) ((maximalIdeal C).mul_mem_left y (tm x)) using 1
      ring
    rw [indep (x * y) (t x * t y) (by rw [map_mul]; exact mul_mem (tS x) (tS y)) hm]
    have : (⟨x * y - t x * t y, hm⟩ : maximalIdeal C) = t x • ⟨y - t y, tm y⟩ + y • ⟨x - t x, tm x⟩ :=
      Subtype.ext (by simp; ring)
    rw [this, map_add, map_smul, map_smul, map_add, ← algebraMap_smul (ResidueField C) (t x),
      ← algebraMap_smul (ResidueField C) y, map_smul, map_smul]
    have rx : residue C x = residue C (t x) := by rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]; exact tm x
    rw [rx]
    rfl
  · rw [indep x 0 (by rw [map_zero]; exact zero_mem S) (by simp)]
    exact congrArg l (congrArg _ (Subtype.ext (sub_zero _)))

end ArtinAllFieldsProofs.YSmooth
