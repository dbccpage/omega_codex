import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open Finset
section
open Polynomial
variable {O J : Type} [CommRing O] [IsDomain O] {b : J → O} (inj : Function.Injective b) (n : J → ℕ)
def coprimeUpToConstant (P : O[X]) : Submonoid O[X] where
  carrier := {Q | ∃ D ≠ 0, ∃ r s, C D = r * P + s * Q}
  one_mem' := ⟨1, one_ne_zero, 0, 1, by simp⟩
  mul_mem' := fun {Q Q'} ⟨D, h, r, s, e⟩ ⟨D', h', r', s', e'⟩ => ⟨D * D', mul_ne_zero h h', r * r' * P + r * s' * Q' + s * Q * r', s * s', by rw [C_mul, e, e']; ring⟩
theorem coprimeUpToConstant_symm {P Q : O[X]} (h : Q ∈ coprimeUpToConstant P) : P ∈ coprimeUpToConstant Q := let ⟨D, h, r, s, e⟩ := h; ⟨D, h, s, r, e.trans (add_comm _ _)⟩
include inj
theorem prod_pow_X_sub_C_dvd_sub_C_mul (s : Finset J) : ∀ c ≠ 0, ∃ δ ≠ 0, ∀ G : O[X], (∀ j ∈ s, ∃ K, (X - C (b j)) ^ n j ∣ G - C δ * K) → ∃ K, ∏ j ∈ s, (X - C (b j)) ^ n j ∣ G - C c * K := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun c h => ⟨c, h, fun _ _ => ⟨0, by simp⟩⟩
  | insert i s hi ih =>
    intro c h
    obtain ⟨D, d, r, t, e⟩ : ∏ j ∈ s, (X - C (b j)) ^ n j ∈ coprimeUpToConstant ((X - C (b i)) ^ n i) := prod_mem fun j m => pow_mem (coprimeUpToConstant_symm (pow_mem
      (show _ ∈ coprimeUpToConstant _ from ⟨b i - b j, sub_ne_zero.2 fun o => hi (inj o ▸ m), 1, -1, by rw [C_sub]; ring⟩) _)) _
    obtain ⟨δ, o, k⟩ := ih (D * c) (mul_ne_zero d h)
    refine ⟨δ * (D * c), mul_ne_zero o (mul_ne_zero d h), fun G g => ?_⟩
    obtain ⟨K, q, u⟩ := g i (mem_insert_self _ _)
    obtain ⟨K', q', u'⟩ := k G fun j m => (g j (mem_insert_of_mem m)).elim fun K w => ⟨C (D * c) * K, by rwa [← mul_assoc, ← C_mul]⟩
    have mo : (∏ j ∈ insert i s, (X - C (b j)) ^ n j).Monic := monic_prod_of_monic _ _ fun j _ => (monic_X_sub_C _).pow _
    refine ⟨r * (X - C (b i)) ^ n i * K' + t * (∏ j ∈ s, (X - C (b j)) ^ n j) * C δ * K, (modByMonic_eq_zero_iff_dvd mo).1 ((smul_eq_zero_iff_right d).1 ?_)⟩
    rw [← smul_modByMonic, modByMonic_eq_zero_iff_dvd mo, prod_insert hi, smul_eq_C_mul]
    simp only [C_mul] at u u'
    exact ⟨r * q' + t * q, by linear_combination G * e + r * (X - C (b i)) ^ n i * u' + t * (∏ j ∈ s, (X - C (b j)) ^ n j) * u⟩
theorem exists_factorisation_truncated_sum [Fintype J] [DecidableEq J] {k A I : Type} [CommRing k] [CommRing A] [Fintype I] (e : k[X] →+* A) (ι : k →+* O) (E : J → A →+* PowerSeries O) (he : ∀ j P, E j (e P) = (taylor (b j) (P.map ι) : O[X]))
    (ap : ∀ f (M : ℕ), ∃ P g, f = e P + e X ^ M * g) (ar : ∀ δ ≠ 0, ∀ j, ∃ M : ℕ, δ ∣ b j ^ M) (l : I → O) (f : I → A) (z : ∀ j, ∀ r < n j, PowerSeries.coeff r (∑ a, PowerSeries.C (l a) * E j (f a)) = 0) (c : O) (c0 : c ≠ 0) (N : ℕ) :
    ∃ (P : I → k[X]) (g : I → A) (H K : O[X]), (∀ a, f a = e (P a) + e X ^ N * g a) ∧ ∑ a, C (l a) * (P a).map ι - C c * K = (∏ j, (X - C (b j)) ^ n j) * H ∧
      ∀ j, c ∣ PowerSeries.coeff (n j) (∑ a, PowerSeries.C (l a) * E j (f a)) - (∏ i ∈ univ.erase j, (b j - b i) ^ n i) * H.eval (b j) := by
  obtain ⟨δ, o, q⟩ := prod_pow_X_sub_C_dvd_sub_C_mul inj n univ c c0
  choose M hM using ar (δ * c) (mul_ne_zero o c0)
  choose P g hP using fun a => ap (f a) (N + ∑ j, (M j + (n j + 1)))
  have k : ∀ j, ∀ r ≤ n j, δ * c ∣ PowerSeries.coeff r (∑ a, PowerSeries.C (l a) * E j (f a)) - (taylor (b j) (∑ a, C (l a) * (P a).map ι)).coeff r := fun j r h => by
    obtain ⟨x, y, u⟩ := Ideal.mem_span_pair.1 (Ideal.add_pow_mem_of_pow_mem_of_le (Ideal.span {PowerSeries.X ^ (n j + 1), PowerSeries.C (b j) ^ M j}) (Ideal.subset_span (.inl rfl)) (Ideal.subset_span (.inr rfl))
      (k := N + ∑ j, (M j + (n j + 1))) (by have := single_le_sum (f := fun j => M j + (n j + 1)) (fun _ _ => Nat.zero_le _) (mem_univ j); omega))
    have : (∑ a, PowerSeries.C (l a) * E j (f a)) - ((taylor (b j) (∑ a, C (l a) * (P a).map ι) : O[X]) : PowerSeries O) = PowerSeries.X ^ (n j + 1) * (x * ∑ a, PowerSeries.C (l a) * E j (g a)) + PowerSeries.C (b j ^ M j) * (y * ∑ a, PowerSeries.C (l a) * E j (g a)) := by
      rw [← mul_assoc, ← mul_assoc, ← add_mul, map_pow, mul_comm _ x, mul_comm _ y, u, map_sum, ← coeToPowerSeries.ringHom_apply, map_sum, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [hP a, map_add, map_mul, map_pow, he, he]
      simp [taylor_mul]; ring
    rw [← coeff_coe, ← map_sub, this, map_add, PowerSeries.coeff_X_pow_mul', if_neg (by omega), zero_add, PowerSeries.coeff_C_mul]
    exact (hM j).mul_right _
  obtain ⟨K, H, u⟩ := q (∑ a, C (l a) * (P a).map ι) fun j _ => by
    choose! w hw using fun r (h : r < n j) => (dvd_mul_right δ c).trans (k j r h.le)
    have := map_dvd (taylorAlgHom (-b j)) (X_pow_dvd_iff.2 fun r h => (show (taylor (b j) (∑ a, C (l a) * (P a).map ι) - C δ * ∑ r ∈ range (n j), monomial r (-w r)).coeff r = 0 by
      have := hw r h
      rw [z j r h] at this
      rw [coeff_sub, coeff_C_mul, finsetSum_coeff, sum_eq_single r (fun _ _ o => by rw [coeff_monomial, if_neg o]) (by simp [h]), coeff_monomial, if_pos rfl]
      linear_combination -this))
    rw [map_sub, map_mul, map_pow] at this
    simp only [taylorAlgHom_apply, taylor_taylor, neg_add_cancel, taylor_zero, taylor_X, taylor_C, C_neg, ← sub_eq_add_neg] at this
    exact ⟨_, this⟩
  refine ⟨P, fun a => e X ^ (∑ j, (M j + (n j + 1))) * g a, H, K, fun a => by rw [← mul_assoc, ← pow_add, ← hP], u, fun j => ?_⟩
  have := congrArg (fun G => (taylor (b j) G).coeff (n j)) u
  simp only [← mul_prod_erase _ _ (mem_univ j), mul_assoc, map_sub, taylor_mul _ (_ ^ _), taylor_mul _ (C _), taylor_pow, taylor_X, taylor_C, add_sub_cancel_right, coeff_sub, coeff_C_mul, coeff_X_pow_mul', le_refl, if_true,
    Nat.sub_self, taylor_coeff_zero, eval_mul, eval_prod, eval_pow, eval_sub, eval_X, eval_C] at this
  rw [← this, ← sub_add]
  exact ((dvd_mul_left c δ).trans (k j _ le_rfl)).add (dvd_mul_right _ _)
end
open PowerSeries
theorem exists_ringHom_lift_of_injective {A R S : Type} [CommRing A] [CommRing R] [CommRing S] (φ : R →+* S) (i : Function.Injective φ) (B : A →+* S) (h : ∀ a, ∃ r, φ r = B a) : ∃ E : A →+* R, ∀ a, φ (E a) = B a := by
  choose E h using h
  exact ⟨⟨⟨⟨E, i (by simp [h])⟩, fun a b => i (by simp [h])⟩, i (by simp [h]), fun a b => i (by simp [h])⟩, h⟩
theorem exists_eq_X_pow_mul_change_coordinate {k F L I : Type} [Field k] [Field F] [Algebra k F] [Field L] [Algebra k L] [Fintype I] {x : F} {t t' : F →ₐ[k] F⟦X⟧} (ty : IsDiagonalExpansion x t) (ty' : ∀ a, constantCoeff (t' a) = a)
    (uq : ∀ A B : F →ₐ[k] L⟦X⟧, (∀ a, constantCoeff (A a) = constantCoeff (B a)) → A x = B x → A = B) (ψ : F →ₐ[k] L) (l : I → L) (v : I → F) (y : F) (n : ℕ) (z : ∀ r < n, CoefficientAlongGraph t ψ l v r = 0) :
    ∃ Z, ∑ a, C (l a) * mapAlgHom ψ (t' (v a * y)) = X ^ n * Z ∧ constantCoeff Z = CoefficientAlongGraph t ψ l v n * ψ (y * coeff 1 (t' x) ^ n) := by
  have c0 : ∀ w, constantCoeff (mapAlgHom ψ w) = ψ (constantCoeff w) := fun w => rfl
  have c1 : ∀ w r, coeff r (mapAlgHom ψ w) = ψ (coeff r w) := fun w r => rfl
  have s0 : constantCoeff (mapAlgHom ψ (t' x) - C (ψ x)) = 0 := by rw [map_sub, c0, ty', constantCoeff_C, sub_self]
  obtain ⟨σ, s1⟩ : ∃ σ : L⟦X⟧ →ₐ[L] L⟦X⟧, σ X = mapAlgHom ψ (t' x) - C (ψ x) := ⟨substAlgHom (HasSubst.of_constantCoeff_zero' s0), substAlgHom_X _⟩
  have s2 : ∀ c, σ (C c) = C c := σ.commutes
  have s3 : ∀ Z, constantCoeff (σ Z) = constantCoeff Z := fun Z => by
    conv_lhs => rw [eq_X_mul_shift_add_const Z, map_add, map_mul, s2, s1, map_add, map_mul, s0, zero_mul, zero_add, constantCoeff_C]
  have e : ∀ a, σ (mapAlgHom ψ (t a)) = mapAlgHom ψ (t' a) := DFunLike.congr_fun (uq ((σ.restrictScalars k).comp ((mapAlgHom ψ).comp t)) ((mapAlgHom ψ).comp t')
    (fun a => (s3 _).trans (((c0 _).trans (congrArg ψ ((ty.1 a).trans (ty' a).symm))).trans (c0 _).symm)) (by
      change σ (mapAlgHom ψ (t x)) = mapAlgHom ψ (t' x)
      rw [ty.2, mapAlgHom_apply ψ (_ + _), map_add, map_C, map_X, map_add, s2, s1]; exact add_sub_cancel _ _))
  have co : ∀ r, coeff r (∑ a, C (l a) * mapAlgHom ψ (t (v a))) = CoefficientAlongGraph t ψ l v r := fun r => by simp only [map_sum, coeff_C_mul, c1, CoefficientAlongGraph]
  obtain ⟨W, w⟩ := X_pow_dvd_iff.2 fun r h => (co r).trans (z r h)
  obtain ⟨s, hs⟩ := X_dvd_iff.2 s0
  have a1 := co n
  have a2 := congrArg (coeff 1) hs
  rw [w, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply] at a1
  rw [map_sub, c1, coeff_succ_X_mul, coeff_C, if_neg one_ne_zero, sub_zero, coeff_zero_eq_constantCoeff_apply] at a2
  refine ⟨s ^ n * σ W * mapAlgHom ψ (t' y), ?_, by rw [map_mul, map_mul, map_pow, s3, c0, ty', a1, ← a2, map_mul, map_pow]; ring⟩
  rw [← mul_assoc, ← mul_assoc, ← mul_pow, ← hs, ← s1, ← map_pow, ← map_mul, ← w, map_sum, sum_mul]
  exact sum_congr rfl fun a _ => by rw [map_mul σ, s2, e, map_mul, map_mul, mul_assoc]
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord)
section
variable {k : Type} [Field k] [IsAlgClosed k] {Y : Fn k} (V : Place k Y.F)
theorem ord_ge_mul_iff {y : Y.F} (h : y ≠ 0) (a : Y.F) {m n : ℤ} (e : m = ord V y + n) : OrderAtPlaceBound V m (y * a) ↔ OrderAtPlaceBound V n a := by
  by_cases a0 : a = 0
  · simp [OrderAtPlaceBound, a0]
  simp [OrderAtPlaceBound, a0, h, e, ord_mul V h a0]
theorem ord_prod_pow₂ {J : Type} (s : Finset J) (y : J → Y.F) (n : J → ℕ) (h : ∀ j ∈ s, y j ≠ 0) : ord V (∏ j ∈ s, y j ^ n j) = ∑ j ∈ s, n j * ord V (y j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ord_one]
  | insert i s hi ih =>
    rw [forall_mem_insert] at h
    rw [prod_insert hi, sum_insert hi, ord_mul V (pow_ne_zero _ h.1) (prod_ne_zero_iff.2 fun j m => pow_ne_zero _ (h.2 j m)), ord_pow, ih h.2]
theorem ord_ge_zero_iff_mem (a : Y.F) : OrderAtPlaceBound V 0 a ↔ a ∈ V.1 := by rw [mem_iff_ord]; exact or_iff_right_of_imp fun e => by rw [e, ord_zero]
theorem exists_powerSeries_expansion (hx : ExpansionAtPlace) {u : V.1} (h : IsUnif V u.1) : ∃ (κ : k →+* V.1) (θ : V.1 →+* k⟦X⟧), (∀ c, (κ c).1 = algebraMap k _ c) ∧ θ u = X ∧ (∀ c, θ (κ c) = C c) ∧ (∀ a (m : ℕ), X ^ m ∣ θ a ↔ OrderAtPlaceBound V m a.1) ∧
    (∀ a, constantCoeff (θ a) = 0 ↔ OrderAtPlaceBound V 1 a.1) ∧ ∀ a c, HasValueAtPlace₉ V a.1 c → constantCoeff (θ a) = c := by
  obtain ⟨θ, t1, t2, t3⟩ := hx k Y V u h
  have t4 : ∀ a, constantCoeff (θ a) = 0 ↔ OrderAtPlaceBound V 1 a.1 := fun a => by simpa [X_dvd_iff] using t3 a 1
  refine ⟨(algebraMap k Y.F).codRestrict V.1 V.2.1, θ, fun _ => rfl, t1, t2, t3, t4, fun a c e => ?_⟩
  have := (t4 (a - (⟨_, V.2.1 c⟩ : V.1))).2 ((val_lt_one_iff V _).1 e)
  rwa [map_sub, t2, map_sub, constantCoeff_C, sub_eq_zero] at this
end
theorem lf_of : HS → ExpansionAtPlace → CurvePullbackStatement → LF := by
  intro hs hx _ p _ k _ _ _ Y d x dx g t K _ ty kn T I J _ _ m n l l' v τ Q u b inj mq hu hl z
  classical
  have d0 := (kn Q u hu).1
  obtain ⟨⟨t', ty'⟩, -, -, -, h5⟩ := hs p k Y ((d u)⁻¹ • d) u (inv_mul_cancel₀ d0)
  obtain ⟨t1, t2⟩ := h5 t' ty'
  replace t1 : coeff 1 (t' x) = (d u)⁻¹ := by simpa [ty'.1, dx] using (t1 x 0).symm
  replace t2 := fun a o => (t2 Q 0 (by simpa using hu) a o).1
  have ov : ∀ j a, (m j).ψ a ∈ τ.1 ↔ a ∈ Q.1 := fun j a => mq j ▸ (m j).ov τ a
  lift u to Q.1 using (Q.1.valuation_le_one_iff _).1 hu.2.1.le
  obtain ⟨ϖ, hϖ⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.exists_isUnif_thm τ
  lift ϖ to τ.1 using (τ.1.valuation_le_one_iff _).1 hϖ.2.1.le
  obtain ⟨κ, θ, k1, k2, k3, k4, -, k6⟩ := exists_powerSeries_expansion Q hx hu
  obtain ⟨ι, θ', i1, i2, i3, -, i5, i6⟩ := exists_powerSeries_expansion τ hx hϖ
  obtain ⟨ρ, hρ⟩ : ∃ ρ : τ.1 →+* k, ∀ a, constantCoeff (θ' a) = ρ a := ⟨constantCoeff.comp θ', fun _ => rfl⟩
  simp only [hρ] at i5 i6
  have r1 : ρ ϖ = 0 := by rw [← hρ, i2, constantCoeff_X]
  have r2 : ρ.comp ι = .id k := RingHom.ext fun c => (hρ _).symm.trans (by rw [i3]; rfl)
  lift l to I → τ.1 using fun a => by simpa using add_mem ((τ.1.valuation_le_one_iff _).1 (hl a).1.le) (τ.2.1 (l' a))
  have u0 : u.1 ^ b ≠ 0 := zpow_ne_zero _ hu.1
  have ob : ord Q (u.1 ^ b) = b := by rw [ord_zpow, ord_unif Q hu, mul_one]
  obtain ⟨f, hf⟩ : ∃ f : I → Q.1, ∀ a, (f a).1 = v a * u.1 ^ b := ⟨fun a => ⟨_, mul_comm _ (v a) ▸ (ord_ge_zero_iff_mem Q _).1 ((ord_ge_mul_iff Q u0 _ (by omega)).2 (hl a).2)⟩, fun _ => rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : J → τ.1, ∀ j, (β j).1 = (m j).ψ u := ⟨fun j => ⟨_, (ov j _).2 u.2⟩, fun _ => rfl⟩
  have mi := PowerSeries.map_injective τ.1.subtype Subtype.val_injective
  choose E hE using fun j => exists_ringHom_lift_of_injective _ mi (((mapAlgHom (m j).ψ).comp t').toRingHom.comp Q.1.subtype) fun a => ⟨PowerSeries.mk fun r => ⟨_, (ov j _).2 (t2 a a.2 r)⟩, PowerSeries.ext fun r => by rw [coeff_map, coeff_mk]; rfl⟩
  replace hE : ∀ j a, PowerSeries.map τ.1.subtype (E j a) = mapAlgHom (m j).ψ (t' a.1) := hE
  let e := Polynomial.eval₂RingHom κ u
  have eu : e .X = u := Polynomial.eval₂_X _ _
  have he : ∀ j P, E j (e P) = (Polynomial.taylor (β j) (P.map ι) : Polynomial τ.1) := fun j => DFunLike.congr_fun (Polynomial.ringHom_ext (f := (E j).comp e)
    (g := Polynomial.coeToPowerSeries.ringHom.comp ((Polynomial.taylorAlgHom (β j)).toRingHom.comp (Polynomial.mapRingHom ι))) (fun c => mi (by
      simp [e, hE, k1, i1]; exact PowerSeries.algebraMap_apply)) (mi (by simp [eu, hE, ty'.2, hβ, mapAlgHom_apply, add_comm])))
  have te : ∀ P, θ (e P) = P := DFunLike.congr_fun (Polynomial.ringHom_ext (f := θ.comp e) (g := Polynomial.coeToPowerSeries.ringHom) (fun c => by simp [e, k3]) (by simp [eu, k2]))
  have ap : ∀ f (M : ℕ), ∃ P g, f = e P + e .X ^ M * g := fun f M => by
    have := (k4 (f - e (trunc M (θ f))) M).1 (X_pow_dvd_iff.2 fun r h => by simp [te, coeff_trunc, h])
    rw [← mul_div_cancel₀ (f - e _).1 (pow_ne_zero M hu.1), ord_ge_mul_iff Q (pow_ne_zero M hu.1) _ (n := 0) (by rw [ord_pow, ord_unif Q hu]; simp), ord_ge_zero_iff_mem] at this
    exact ⟨trunc M (θ f), ⟨_, this⟩, Subtype.ext (by simp [eu, mul_div_cancel₀ _ (pow_ne_zero M hu.1)])⟩
  have b0 : ∀ j, (β j).1 ≠ 0 := fun j => hβ j ▸ (map_ne_zero _).2 hu.1
  have b1 : ∀ j, 1 ≤ ord τ (β j).1 := fun j => by
    have := (ov j u.1⁻¹).not.2 (by rw [mem_iff_ord, ord_inv, ord_unif Q hu]; omega)
    rw [mem_iff_ord, map_inv₀, ord_inv, ← hβ] at this
    omega
  have b2 : ∀ j, ρ (β j) = 0 := fun j => (i5 _).2 (.inr (b1 j))
  have ar : ∀ δ ≠ 0, ∀ j, ∃ M : ℕ, δ ∣ β j ^ M := fun δ o j => by
    have o' : δ.1 ≠ 0 := fun e => o (Subtype.ext e)
    refine ⟨(ord τ δ.1).toNat, ⟨(β j).1 ^ (ord τ δ.1).toNat / δ, ?_⟩, Subtype.ext (mul_div_cancel₀ _ o').symm⟩
    rw [mem_iff_ord, ord_div τ (pow_ne_zero _ (b0 j)) o', ord_pow, Int.toNat_of_nonneg ((mem_iff_ord τ _).1 δ.2)]
    exact sub_nonneg.2 (le_mul_of_one_le_right ((mem_iff_ord τ _).1 δ.2) (b1 j))
  have bi : Function.Injective β := fun i j o => by
    have : ∀ a ∈ Q.1, (m i).ψ a = (m j).ψ a := fun a h => by
      have c : ∀ j, (constantCoeff (E j ⟨a, h⟩)).1 = (m j).ψ a := fun j => (congrArg constantCoeff (hE j ⟨a, h⟩)).trans (congrArg (m j).ψ (ty'.1 a))
      rw [← c, ← c, Subtype.val_inj, ← sub_eq_zero]
      by_contra n
      obtain ⟨M, w⟩ := ar _ (mul_ne_zero n fun e => b0 j (congrArg Subtype.val e)) j
      obtain ⟨P, y, q⟩ := ap ⟨a, h⟩ M
      have := map_dvd ρ ((mul_dvd_mul_iff_left n).1 (w.trans (c := _ * 1) ⟨constantCoeff (E i y) - constantCoeff (E j y), by simp [q, he, o]; ring⟩))
      simp [b2] at this
    exact inj (AlgHom.ext fun a => (Q.1.mem_or_inv_mem a).elim (this a) fun h => by simpa using this _ h)
  choose Z z1 z2 using fun j => exists_eq_X_pow_mul_change_coordinate ty ty'.1 ((hs p k Y d x dx).2.2.2.1 T.F).1 (m j).ψ _ v (u.1 ^ b) (n j) (z j)
  have z3 : ∀ j r, (coeff r (∑ a, C (l a) * E j (f a))).1 = coeff r (X ^ n j * Z j) := fun j r => by
    rw [← z1]
    refine (coeff_map τ.1.subtype r _).symm.trans (congrArg _ ?_)
    simp [hE, hf]
  have D0 : ∀ j, ∀ i ∈ univ.erase j, (β j).1 - (β i).1 ≠ 0 := fun j i o e => (mem_erase.1 o).1 (bi (Subtype.ext (sub_eq_zero.1 e))).symm
  have p0 : ∏ j, (β j).1 ^ n j ≠ 0 := prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (b0 j)
  have p1 : ∀ j, ∏ i ∈ univ.erase j, ((β j).1 - (β i).1) ^ n i ≠ 0 := fun j => prod_ne_zero_iff.2 fun i o => pow_ne_zero _ (D0 j i o)
  obtain ⟨P, y, H, L, c1, c2, c3⟩ := exists_factorisation_truncated_sum bi n e ι E he ap ar l f (fun j r h => Subtype.ext (by rw [z3, coeff_X_pow_mul', if_neg h.not_ge]; rfl))
    (ϖ * (∏ j, β j ^ n j) * ∏ j, ∏ i ∈ univ.erase j, (β j - β i) ^ n i) (fun o => mul_ne_zero (mul_ne_zero hϖ.1 p0) (prod_ne_zero_iff.2 fun j _ => p1 j) (by simpa only [map_mul, map_prod, map_pow, map_sub, map_zero, ValuationSubring.subtype_apply] using congrArg τ.1.subtype o)) (∑ j, n j + 1)
  clear h5 ar ap he hE mi z ov t2 kn ty ty' inj mq z1 hρ i2 i3 b1
  have c4 := congrArg Polynomial.coeToPowerSeries.ringHom (show ∑ a, .C (l' a) * P a = .X ^ (∑ j, n j) * H.map ρ by
    simpa [Polynomial.map_sum, Polynomial.map_prod, Polynomial.map_map, r1, r2, b2, prod_pow_eq_pow_sum, fun a => i6 _ _ (hl a).1] using congrArg (Polynomial.map ρ) c2)
  have c5 : θ (∑ a, κ (l' a) * f a) = X ^ (∑ j, n j) * (((H.map ρ : Polynomial k) : k⟦X⟧) + X * ∑ a, C (l' a) * θ (y a)) := by
    simp only [map_sum, map_mul, map_pow] at c4
    simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X] at c4
    rw [mul_add, ← c4, ← mul_assoc, ← pow_succ, map_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by rw [c1 a, map_mul, map_add, map_mul, map_pow, te, eu, k2, k3]; ring
  have c6 : ∀ r : ℕ, X ^ r ∣ ((H.map ρ : Polynomial k) : k⟦X⟧) + X * ∑ a, C (l' a) * θ (y a) ↔ OrderAtPlaceBound Q (∑ j, n j - b + r) (∑ a, l' a • v a) := fun r => by
    rw [← mul_dvd_mul_iff_left (pow_ne_zero (∑ j, n j) X_ne_zero), ← c5, ← pow_add, k4, ← ord_ge_mul_iff Q u0 (∑ a, l' a • v a) (m := (∑ j, n j + r : ℕ)) (by rw [ob]; push_cast; ring)]
    simp [k1, hf, Algebra.smul_def, mul_sum, mul_comm, mul_left_comm, mul_assoc]
  refine ⟨fun i j o => bi (Subtype.ext ((hβ i).trans (o.trans (hβ j).symm))), by simpa using c6 0, fun c h => ?_, fun j N w hN hw => ?_⟩
  · have a : ∀ a, (P a).coeff 0 = c a := fun a => by simpa [c1 a, te] using k6 (f a) _ (hf a ▸ h a)
    have := congrArg (τ.1.subtype.comp Polynomial.constantCoeff) c2
    simp only [map_sub, map_mul, map_prod, map_sum, map_pow] at this
    simp [a, i1, neg_pow (β _).1, prod_mul_distrib] at this
    simp only [← hβ, ← ord_prod_pow₂ τ _ _ n fun j _ => b0 j]
    rw [show ∑ a, c a • (l a).1 = (∏ j, (β j).1 ^ n j) * ((∏ j, (-1) ^ n j) * H.coeff 0 + ϖ * (∏ j, ∏ i ∈ univ.erase j, (β j - β i) ^ n i) * L.coeff 0 : τ.1).1 by
      simp [Algebra.smul_def, mul_comm (algebraMap k _ _)]; linear_combination this, ord_ge_mul_iff τ p0 _ (add_zero _).symm, ord_ge_zero_iff_mem]
    exact Subtype.prop _
  obtain ⟨s, q⟩ := (mul_dvd_mul (dvd_mul_right _ _) (dvd_prod_of_mem _ (mem_univ j))).trans (c3 j)
  have a : w = (∏ i ∈ univ.erase j, ((β j).1 - (β i).1) ^ n i) * (H.eval (β j) + ϖ * s).1 := by
    have := congrArg τ.1.subtype q
    have o := z3 j (n j)
    rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, z2, t1, inv_pow, ← div_eq_mul_inv, ← hw] at o
    simp only [map_sub, map_mul, map_prod, map_pow, ValuationSubring.subtype_apply, o] at this
    push_cast
    linear_combination this
  have o : N = ord τ (∏ i ∈ univ.erase j, ((β j).1 - (β i).1) ^ n i) := by
    rw [ord_prod_pow₂ τ _ _ n (D0 j), sum_erase _ (by simp [ord_zero]), hN]
    exact sum_congr rfl fun i _ => by rw [← ord_neg, neg_sub, hβ, hβ]
  rw [a, ord_ge_mul_iff τ (p1 j) _ (o.trans (add_zero _).symm), ord_ge_zero_iff_mem, ord_ge_mul_iff τ (p1 j) _ (congrArg (· + 1) o), ← i5, map_add, map_mul, r1, ← Polynomial.eval₂_at_apply, b2]
  exact ⟨Subtype.prop _, by simpa [X_dvd_iff, ← coeff_zero_eq_constantCoeff_apply, -coeff_zero_eq_constantCoeff, coeff_zero_X_mul] using c6 1⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
