import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Slices.Flows

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Polynomial Hurwitz Slices

variable {k : Type} [Field k]

namespace Slices
variable {A α β α' β' : Type} [CommRing A] [IsDomain A] [Fintype α] [Fintype β] [Fintype α'] [Fintype β'] {Δ : A[X]}
  {l : α → A} {a c : β → A} {l' : α' → A} {a' c' : β' → A}

theorem eq_of_factor_dvd (H : Factors Δ l a c) {i j} (h : factor l a c i ∣ factor l a c j) : i = j := by
  by_contra hne
  have := natDegree_eq_zero_of_isUnit ((H.isCoprime hne).isUnit_of_dvd h)
  obtain j | e := i
  · simp [Hurwitz.factor] at this
  · exact two_ne_zero ((isMonicOfDegree_node _ _).1.symm.trans this)

theorem exists_dvd_factor (H : Factors Δ l a c) (t : A →+* k) {f : A[X]} (hf : f.Monic) (h : f ∣ Δ) {z : k} {m : ℕ}
    (e : f.map t = (X - C z) ^ (m + 1)) : ∃ i, f ∣ factor l a c i := by
  classical
  rw [H.eq_prod] at h
  obtain ⟨i, -, hi⟩ := (prime_X_sub_C z).exists_mem_finset_dvd
    ((dvd_pow_self _ m.succ_ne_zero).trans (e ▸ Polynomial.map_prod t _ _ ▸ Polynomial.map_dvd t h))
  have hA := IsFractionRing.injective A (FractionRing A)
  rw [← map_dvd_map _ hA hf, Polynomial.map_prod, Fintype.prod_eq_mul_prod_compl i] at h
  refine ⟨i, (map_dvd_map _ hA hf).1 ((IsCoprime.prod_right fun j hj => ?_).dvd_of_dvd_mul_right h)⟩
  rw [isCoprime_map_iff hf, map_ne_zero_iff _ hA]
  refine ne_zero_of_map ((isCoprime_map_iff hf t).1 (e ▸ .pow_left ?_))
  exact ((H.isCoprime (show j ≠ i by simpa using hj)).symm.map (mapRingHom t)).of_isCoprime_of_dvd_left hi

theorem exists_node_eq [CharZero A] (H : Factors Δ l a c) (H' : Factors Δ l' a' c') (t : A →+* k) {e'} (h : t (c' e') = 0) :
    ∃ e, a e = a' e' ∧ c e = c' e' := by
  have hm := isMonicOfDegree_node (a' e') (c' e')
  obtain ⟨j | e, hd⟩ := exists_dvd_factor H t hm.2 (H'.dvd (.inr e')) (z := t (a' e')) (m := 1) (by simp [h])
  · have := natDegree_le_of_dvd hd (X_sub_C_ne_zero _)
    rw [hm.1] at this
    simp [Hurwitz.factor] at this
  have h := eq_of_monic_of_dvd_of_natDegree_le hm.2 (isMonicOfDegree_node (a e) (c e)).2 hd
    (by rw [hm.1, (isMonicOfDegree_node _ _).1])
  have ha : a e = a' e' := by simpa [derivative_pow, sub_eq_zero] using congr((derivative $h).eval (a e))
  exact ⟨e, ha, by simpa [ha] using h⟩

theorem exists_simple_eq [CharZero A] (H : Factors Δ l a c) (H' : Factors Δ l' a' c') (t : A →+* k) (h : ∀ e, t (c e) = 0) (j') :
    ∃ j, l j = l' j' := by
  obtain ⟨j | e, hd⟩ := exists_dvd_factor H t (monic_X_sub_C _) (H'.dvd (.inl j')) (z := t (l' j')) (m := 0) (by simp)
  · exact ⟨j, root_X_sub_C.1 (dvd_iff_isRoot.1 hd)⟩
  obtain ⟨e', ha, hc⟩ := exists_node_eq H' H t (h e)
  cases eq_of_factor_dvd H' (i := .inl j') (j := .inr e') (by simpa [Hurwitz.factor, ha, hc] using hd)

theorem exists_eq_pow [IsAlgClosed k] [CharZero k] [Algebra k A] [IsNoetherianRing A] {s z : A} {D : Derivation k A A}
    (hD : D s = 1) (hs : ¬IsUnit s) {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m') (h : z ^ m = s ^ m') :
    ∃ (r : ℕ) (ζ : k), ζ ^ m' = 1 ∧ m' = m * r ∧ z = (ζ • s) ^ r := by
  have hs₀ : s ≠ 0 := fun h => by simp [h] at hD
  have hz : z ≠ 0 := ne_zero_pow hm.ne' (h ▸ pow_ne_zero _ hs₀)
  have euler (y : A) (r : ℕ) : y * D (y ^ r) = r * y ^ r * D y := by
    cases r <;> simp; ring
  have h₁ : m * s * D z = m' * z := mul_left_cancel₀ (pow_ne_zero m' hs₀) (by
    have e := euler z m
    rw [h] at e
    linear_combination z * euler s m' - s * e + z * m' * s ^ m' * hD)
  obtain ⟨r, u, hu, rfl⟩ := WfDvdMonoid.max_power_factor' hz hs
  obtain rfl : m' = m * r := by_contra fun hne => hu <| by
    have : IsUnit (algebraMap k A (m' - m * r)) := (sub_ne_zero.2 (mod_cast hne)).isUnit.map _
    refine this.dvd_mul_left.1 ⟨m * D u, mul_left_cancel₀ (pow_ne_zero r hs₀) ?_⟩
    rw [D.leibniz, smul_eq_mul, smul_eq_mul] at h₁
    simp only [map_sub, map_mul, map_natCast]
    linear_combination m * u * euler s r - h₁ + m * u * r * s ^ r * hD
  rw [mul_pow, ← pow_mul', mul_eq_left₀ (pow_ne_zero _ hs₀)] at h
  obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one k u
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible (.of_pow hm (h ▸ isIntegral_one))))
  obtain ⟨ζ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.pos_of_mul_pos_left hm')
  exact ⟨r, ζ, (algebraMap k A).injective (by rw [pow_mul', map_pow, h, map_one]), rfl, by
    rw [_root_.smul_pow, Algebra.smul_def, mul_comm]⟩

end Slices

namespace Chart
variable {g n : ℕ} {G G' : Type} [Group G] [Fintype G] [Group G'] [Fintype G'] {U : Chart k g G n} {V : Chart k g G' n}

variable (V) in
abbrev rescale {ζ : Fin V.nodes → k} (h : ∀ e, ζ e ^ V.index e = 1) : Chart k g G' n where
  __ := V
  parameter e := ζ e • V.parameter e
  centre_parameter e := by simp [V.centre_parameter]
  etale := V.isCoordinates_coordinate.of_equiv (.refl _) <| by
    rintro (j | e | e)
    iterate 2 exact ⟨1, one_ne_zero, (one_smul ..).symm⟩
    exact ⟨ζ e, ne_zero_pow (V.index_pos e).ne' (h e ▸ one_ne_zero), rfl⟩
  isCoprime := by simpa only [_root_.smul_pow, h, one_smul] using V.isCoprime
  isStable := by simpa only [_root_.smul_pow, h, one_smul] using V.isStable

variable [CharZero k] {ψ : U.A →ₐ[k] V.A} {π : G' →* G} (h : (U.fibre ψ).IsQuotient π V.cover)
include h

theorem factors_of_isQuotient : Factors V.branchPolynomial (fun j => ψ (U.branchPoint j)) (fun e => ψ (U.nodePoint e))
    fun e => ψ (U.parameter e) ^ U.index e := by
  let := ratAlgebra k V.A
  rw [(h.isStable V.isStable_cover).toIsAdmissible.unique (U.isStable_fibre_map ψ).toIsAdmissible]
  simpa using U.factors_branchPolynomial.map (ψ : U.A →+* V.A)

theorem exists_equiv_simple (hψ : V.centre.comp ψ = U.centre) :
    ∃ σ : Fin U.simple ≃ Fin V.simple, ∀ j, V.branchPoint (σ j) = ψ (U.branchPoint j) := by
  have := charZero_of_injective_algebraMap (algebraMap k V.A).injective
  have H := factors_of_isQuotient h
  have H' := V.factors_branchPolynomial
  choose σ hσ using exists_simple_eq H' H (V.centre : V.A →+* k) fun e => by simp [V.centre_parameter, (V.index_pos e).ne']
  choose τ hτ using exists_simple_eq H H' (V.centre : V.A →+* k) fun e => by
    simp [← AlgHom.comp_apply V.centre, hψ, U.centre_parameter, (U.index_pos e).ne']
  exact ⟨⟨σ, τ, fun j => Sum.inl_injective (eq_of_factor_dvd H (by simp [Hurwitz.factor, hσ, hτ])),
    fun j => Sum.inl_injective (eq_of_factor_dvd H' (by simp [Hurwitz.factor, hσ, hτ]))⟩, hσ⟩

theorem exists_embedding_nodes [IsAlgClosed k] : ∃ (ι : Fin V.nodes ↪ Fin U.nodes) (r : Fin V.nodes → ℕ) (ζ : Fin V.nodes → k),
    (∀ e, ζ e ^ V.index e = 1) ∧ (∀ e, V.centre (ψ (U.parameter e)) = 0 → ∃ e', ι e' = e) ∧
      (∀ e, ψ (U.nodePoint (ι e)) = V.nodePoint e) ∧ (∀ e, V.index e = U.index (ι e) * r e) ∧
      ∀ e, ψ (U.parameter (ι e)) = (ζ e • V.parameter e) ^ r e := by
  have := charZero_of_injective_algebraMap (algebraMap k V.A).injective
  have := V.isCoordinates_coordinate.isNoetherianRing
  have H := factors_of_isQuotient h
  have H' := V.factors_branchPolynomial
  choose ι ha hc using fun e => exists_node_eq H H' (V.centre : V.A →+* k) (e' := e)
    (by simp [V.centre_parameter, (V.index_pos e).ne'])
  obtain ⟨D, hD⟩ := V.isCoordinates_coordinate.exists_derivation 1
  choose r ζ h₁ h₂ h₃ using fun e => exists_eq_pow (s := V.parameter e) (hD (.inr (.inr e)))
    (fun h => (h.map V.centre).ne_zero (V.centre_parameter e)) (U.index_pos _) (V.index_pos e) (hc e)
  refine ⟨⟨ι, fun e e' he => Sum.inr_injective (eq_of_factor_dvd H' ?_)⟩, r, ζ, h₁, fun e he => ?_, ha, h₂, h₃⟩
  · simp only [Hurwitz.factor, Sum.elim_inr, ← ha, ← hc, he, dvd_rfl]
  obtain ⟨e', ha', hc'⟩ := exists_node_eq H' H (V.centre : V.A →+* k) (e' := e) (by simp [he, (U.index_pos e).ne'])
  refine ⟨e', Sum.inr_injective (eq_of_factor_dvd H (i := .inr (ι e')) ?_)⟩
  simp only [Hurwitz.factor, Sum.elim_inr, ha, hc, ha', hc', dvd_rfl]

end Chart
end MainClauses.AnabelianReciprocity.Forms.Moduli
