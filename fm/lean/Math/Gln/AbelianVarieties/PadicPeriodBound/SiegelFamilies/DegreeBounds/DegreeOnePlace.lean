import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DegreeBounds.FilteredModel

open Polynomial
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.T
variable {K₀ : IntermediateField ℚ ℂ} {n g l M : ℕ} {Φ : Raw K₀ n g} {A : Subring (Tot Φ Φ.T → ℂ)} {X : Dat A n g Φ.ι} {a : Bool → A} {O : Set A}

theorem FilteredModelConditions.loc (h : FilteredModelConditions M X a O) {x} (hx : x ∈ X.L) : x.1 ∈ K.locS (pp Φ) (C (K.dK Φ)) := by
  have z : ∀ B, pp Φ B ∈ K.locS (pp Φ) (C (K.dK Φ)) := fun B => ⟨0, B, by simp⟩
  refine (Subring.closure_le (t := (K.locS (pp Φ) (C (K.dK Φ))).comap A.subtype)).2 ?_ (h.fx.L.le hx)
  rintro x (k | ⟨i | _ | _, rfl⟩)
  · obtain ⟨c, e, -⟩ := h.o1 x k
    exact ⟨0, _, by rw [pow_zero, one_mul, eval_C_C_eq_const]; exact e⟩
  · exact ⟨0, _, by rw [pow_zero, one_mul]; exact h.y i⟩
  · exact ⟨1, 1, by rw [pow_one, map_one]; exact h.f⟩
  · exact ⟨0, _, by rw [pow_zero, one_mul]; exact h.t⟩

def LeastEquationCondition (X : Dat A n g Φ.ι) (P : (MP (Fin n) K₀)[X]) : Prop := (∀ B, pp Φ B = 0 ↔ P ∣ B) ∧ ∀ x ∈ X.L, ∀ c, (x.1 = fun _ => c) → c ∈ K₀
theorem FilteredModelConditions.mn (h : FilteredModelConditions M X a O) (hH : MinimalPolynomialRootsAreSheets) {Z c} (hS : Std Φ Z c) (hF : Φ.Fam l) (hP : Pre Φ) : ∃ P, LeastEquationCondition X P := by
  obtain ⟨P, m, h1, -⟩ := hH K₀ n g Φ Z c hS hP
  have inj := MvPolynomial.map_injective (σ := Fin n) _ (algebraMap K₀ ℂ).injective
  have e1 : ∀ (B : (MP (Fin n) K₀)[X]) (w : Tot Φ Φ.T),
      (B.map (MvPolynomial.map (algebraMap K₀ ℂ))).eval₂ (MvPolynomial.eval (Φ.y w.1.1)) (Φ.a w.1.1) = pp Φ B w := fun B w => by
    rw [eval₂_map, K.map_ev]; rfl
  have h2 : ∀ B : (MP (Fin n) ℂ)[X], (∀ w : Tot Φ Φ.T, B.eval₂ (MvPolynomial.eval (Φ.y w.1.1)) (Φ.a w.1.1) = 0) ↔
      P.map (MvPolynomial.map (algebraMap K₀ ℂ)) ∣ B := fun B => Iff.trans ⟨fun k τ hτ => by
    obtain ⟨x, hx⟩ := K.tot_onto hS hF ⟨τ, hτ⟩
    exact k ⟨(τ, x), hτ, hx⟩, fun k w => k _ w.2.1⟩ (h1 B)
  have h3 : ∀ B, pp Φ B = 0 ↔ P ∣ B := fun B => by
    rw [← map_dvd_map _ inj m, ← h2, funext_iff]
    simp only [e1, Pi.zero_apply]
  refine ⟨P, h3, fun x hx c e => ?_⟩
  obtain ⟨k, B, hB⟩ := h.loc hx
  obtain ⟨τ, hτ⟩ := hF.dom.2.1.nonempty
  obtain ⟨z, hz⟩ := K.tot_onto hS hF ⟨τ, hτ⟩
  have h4 : ¬P ∣ C (K.dK Φ) ^ k := fun d => by
    have := congrFun ((h3 _).2 d) ⟨(τ, z), hτ, hz⟩
    rw [map_pow] at this
    exact pow_ne_zero k (fun z => hF.dom.2.2 τ hτ ((K.ev_d _ _).symm.trans z)) this
  have h5 := (h2 (B.map (MvPolynomial.map (algebraMap K₀ ℂ)) -
      (MvPolynomial.C c : MP (Fin n) ℂ) • (C (K.dK Φ) ^ k).map (MvPolynomial.map (algebraMap K₀ ℂ)))).1 fun w => by
    rw [eval₂_sub, eval₂_smul, e1, e1, ← hB, map_pow, e, MvPolynomial.eval_C, Pi.mul_apply, mul_comm, sub_self]
  rw [← modByMonic_eq_zero_iff_dvd (m.map _), sub_modByMonic, smul_modByMonic, ← map_modByMonic _ m, ← map_modByMonic _ m, sub_eq_zero] at h5
  rw [← modByMonic_eq_zero_iff_dvd m, Polynomial.ext_iff] at h4
  obtain ⟨i, hi⟩ := not_forall.1 h4
  obtain ⟨μ, hμ⟩ := MvPolynomial.ne_zero_iff.1 hi
  have h6 := congrArg (fun p : (MP (Fin n) ℂ)[X] => (p.coeff i).coeff μ) h5
  simp only [coeff_map, coeff_smul, smul_eq_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] at h6
  rw [eq_div_of_mul_eq ((map_ne_zero (algebraMap K₀ ℂ)).2 hμ) h6.symm]
  exact div_mem (Subtype.property _) (Subtype.property _)

variable {q : ℕ} [Fact q.Prime] {j : ℂ →+* ℂ_[q]} {Λ : Type} [CommRing Λ] {ρ : X.L →+* Λ} {Y : Amb q n g Φ.ι} {π : A →+* Y.A} {e : Λ ≃+* Y.X.L}
theorem padic_norm_le_one_of_mem_localizedIntegers (j : ℂ →+* ℂ_[q]) {b} (h : ¬q ∣ b) {c} (hc : c ∈ IntegersAwayFrom₂ K₀ b) : ‖j c‖ ≤ 1 :=
  (Subring.closure_le (t := (ub norm_one).comap j)).2 (by
    rintro x (rfl | k)
    · show ‖j _‖ ≤ 1
      rw [map_inv₀, map_natCast, norm_inv, S.norm_natCast_eq_one_of_not_dvd₇ h, inv_one]
    · exact S.int_le j k.2) hc

structure Pl (M : ℕ) (a : Bool → A) (O : Set A) (j : ℂ →+* ℂ_[q]) (ρ : X.L →+* Λ) (π : A →+* Y.A) (e : Λ ≃+* Y.X.L) (k : K₀ →+* Y.A) : Prop where
  md : FilteredModelConditions M X a O
  nd : ¬q ∣ M ∧ ¬q ∣ Φ.b
  hat : Y.Hat X 1 ρ π e
  I : ∀ N : ℕ, (∀ x, ∃ x', (q : Λ) ^ N ∣ x - ρ x') ∧
    ∀ x, (q : Λ) ^ N ∣ ρ x ↔ x ∈ Ideal.span {x' : X.L | ∃ c, ‖j c‖ ≤ ((q : ℝ) ^ N)⁻¹ ∧ x'.1.1 = fun _ => c}
  nk : ∀ c, ‖k c‖ = ‖j c‖
  ap : ∀ c : K₀, ‖j c‖ ≤ 1 → ∀ N, ∃ r : ℤ, ‖k c - r‖ ≤ qi q ^ N

theorem ex_k (h : Y.Ok) (hj : ∀ c ∈ K₀, j c ∈ Set.range (algebraMap ℚ_[q] ℂ_[q])) :
    ∃ k : K₀ →+* Y.A, (∀ c, ‖k c‖ = ‖j c‖) ∧ ∀ c : K₀, ‖j c‖ ≤ 1 → ∀ N, ∃ r : ℤ, ‖k c - r‖ ≤ qi q ^ N := by
  choose f hf using fun c : K₀ => hj c c.2
  have i := (algebraMap ℚ_[q] ℂ_[q]).injective
  have h1 : ∀ c, ‖f c‖ = ‖j c‖ := fun c => by rw [← hf, norm_algebraMap']
  exact ⟨(algebraMap ℚ_[q] Y.A).comp ⟨⟨⟨f, i (by simp [hf])⟩, fun a b => i (by simp [hf])⟩, i (by simp [hf]), fun a b => i (by simp [hf])⟩,
    fun c => (norm_algebraMap _ _).trans (by rw [h.odd.2.1, mul_one]; exact h1 c), fun c b => exists_int_norm_algebraMap_sub_le h.odd.2.1 ((h1 c).trans_le b)⟩

namespace Pl
variable {k : K₀ →+* Y.A} (h : Pl M a O j ρ π e k)
include h
theorem pc {x} (hx : x ∈ X.L) {c : K₀} (hc : x.1 = fun _ => c.1) (hn : ‖j c‖ ≤ 1) : π x = k c := by
  refine sub_eq_zero.1 (zero_of (q := q) fun N => ?_)
  obtain ⟨r, hr⟩ := h.ap c hn N
  have h1 := (dvd_iff h.hat.ok e N _).1 (((h.I N).2 (⟨x, hx⟩ - r)).2 (Ideal.subset_span ⟨(c - r : K₀), by
    rw [← h.nk, ← inv_pow]; simpa using hr, funext fun w => by simp [hc]⟩))
  rw [← h.hat.map.1] at h1
  exact ntr (y := (r : Y.A)) (by simpa using h1) (by rwa [norm_sub_rev])
theorem po {x} (hx : x ∈ O) : ∃ c : K₀, x.1 = (fun _ => c.1) ∧ ‖j c‖ ≤ 1 ∧ π x = k c := by
  obtain ⟨c, c1, c2⟩ := h.md.o1 x hx
  have := c2.elim (padic_norm_le_one_of_mem_localizedIntegers j h.nd.1) (padic_norm_le_one_of_mem_localizedIntegers j h.nd.2)
  exact ⟨c, c1, this, h.pc (h.md.fx.mem_base_of_mem_constants hx) c1 this⟩
theorem vr : CompletionMapConditions X (Sum.elim X.y a) O Y π := ⟨h.md.fx, h.hat.ok, fun x hx => h.hat.map.1 ⟨x, hx⟩ ▸ (e _).2, h.hat.map.2.1, h.hat.map.2.2.1,
  h.hat.map.2.2.2.1, fun x hx N => by
    obtain ⟨c, -, c2, c3⟩ := h.po hx
    exact c3 ▸ h.ap c c2 N⟩
theorem py (i) : π (X.y i) = Y.X.y i := (h.hat.map.2.2.2.2.2 i).2.2
theorem ge : Sum.elim Y.X.y (π ∘ a) = π ∘ Sum.elim X.y a := funext (Sum.forall.2 ⟨fun i => (h.py i).symm, fun _ => rfl⟩)
theorem ker [FiniteDimensional ℚ K₀] {R} (hP : LeastEquationCondition X R) : Ker X O Y π := by
  refine ker_of h.vr h.hat (fun N => (h.I N).1) fun m x hx => Ideal.span_le.2 ?_ (((h.I m).2 x).1 hx)
  rintro x ⟨c, c1, c2⟩
  have q0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : q.Prime).ne_zero
  obtain ⟨t, t0, t1, t2⟩ := S.exists_unit_denominator_at_place K₀ j (x := c / q ^ m) (div_mem (hP.2 _ x.2 c c2) (pow_mem (natCast_mem K₀ q) m)) (by
    rw [map_div₀, norm_div, map_pow, map_natCast, norm_pow, S.nq, inv_pow]; exact div_le_one_of_le₀ c1 (by positivity))
  obtain ⟨s, s1, s2⟩ := h.md.o2 _ (P.integerRing_one_le _ t0)
  obtain ⟨b, b1, b2⟩ := h.md.o2 _ (P.integerRing_one_le _ t2)
  refine ⟨s, s1, ⟨h.vr.nπ _, ?_⟩, b, h.md.fx.cO b1, Subtype.ext (funext fun w => ?_)⟩
  · obtain ⟨r, hr⟩ := h.ap (⟨t, K.localisedIntegers_le_toSubring t0⟩ : K₀)⁻¹ (by simp [t1]) m
    refine ⟨r, ?_⟩
    rw [norm_sub_rev]
    convert norm_mul_le_of_right_le_one hr (h.vr.nπ s) using 2
    rw [h.pc (h.md.fx.cO s1) (c := ⟨t, K.localisedIntegers_le_toSubring t0⟩) s2 t1.le, sub_mul, ← map_mul, inv_mul_cancel₀, map_one]
    exact fun z => by simp [show t = 0 from congrArg Subtype.val z] at t1
  · change s.1 w * x.1.1 w = q ^ m • b.1 w
    rw [s2, c2, b2, nsmul_eq_mul, Nat.cast_pow]
    field_simp
end Pl

end MumfordTateTateForms.LG.LevelRing.T
