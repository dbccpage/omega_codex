import Gln.AnabelianGeometry.SectionConjecture.Jacobians.Places
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RiemannRoch.CanonicalDivisorGenus

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.Jac
open ProPGrothendieck.FW
open AlgebraicCurve hiding Pic

section
variable {κ F : Type} [Field κ] [Field F] [Algebra κ F]

variable (κ F) in
def degHom : Div κ F →+ ℤ := Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ

theorem degHom_apply (D : Div κ F) : degHom κ F D = deg D := rfl
theorem deg_zero : deg (0 : Div κ F) = 0 := (degHom κ F).map_zero
theorem deg_add (D E : Div κ F) : deg (D + E) = deg D + deg E := (degHom κ F).map_add D E
theorem deg_sub (D E : Div κ F) : deg (D - E) = deg D - deg E := (degHom κ F).map_sub D E
theorem deg_single (V : Pl κ F) (n : ℤ) : deg (Finsupp.single V n) = n := Finsupp.sum_single_index rfl

theorem effective (n : ℕ) (E : Div κ F) (h0 : ∀ V, 0 ≤ E V) (hn : deg E = n) : ∃ Q : Fin n → Pl κ F, E = ∑ i, Finsupp.single (Q i) 1 := by
  classical
  induction n generalizing E with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    ext V
    by_contra hV
    exact hV ((Finset.sum_eq_zero_iff_of_nonneg fun W _ => h0 W).1 hn V (Finsupp.mem_support_iff.2 hV))
  | succ n ih =>
    obtain ⟨V, hV⟩ : ∃ V, E V ≠ 0 := by
      by_contra! hc
      rw [show E = 0 from Finsupp.ext hc, deg_zero] at hn
      omega
    obtain ⟨Q, hQ⟩ := ih (E - Finsupp.single V 1) (fun W => by
      have := h0 W
      rw [Finsupp.sub_apply, Finsupp.single_apply]
      split_ifs with e
      · subst e; omega
      · omega) (by rw [deg_sub, deg_single]; omega)
    exact ⟨Fin.cons V Q, by simp [Fin.sum_univ_succ, ← hQ]⟩

variable [CharZero κ]

theorem valuation_ne_zero_of_uniformizer (h : Fn κ F) {V : Pl κ F} {t : F} (ht : Un V t) : V.1.valuation t ≠ 0 := by
  simpa using ne_zero_of_ord _ ((uniformizer_iff_ord_eq_one h V t).1 ht)

theorem infinite_places (h : Fn κ F) : Infinite (Pl κ F) := by
  obtain ⟨x, hx⟩ := fn_transcendental h
  have H (c : κ) : ∃ V : Pl κ F, V.1.valuation (x - algebraMap κ F c) < 1 := by
    obtain ⟨V, hV⟩ := exists_pole (κ := κ) (x := (x - algebraMap κ F c)⁻¹) fun ha => hx (by
      simpa using (IsAlgebraic.inv_iff.1 ha).add (isAlgebraic_algebraMap c))
    refine ⟨V, not_le.1 fun h1 => hV ((V.1.valuation_le_one_iff _).1 ?_)⟩
    rw [map_inv₀]; exact inv_le_one_of_one_le₀ h1
  choose V hV using H
  refine Infinite.of_injective V fun c d e => by_contra fun hcd => ?_
  have := (V d).1.valuation.map_sub_lt (hV d) (e ▸ hV c)
  rw [sub_sub_sub_cancel_left, ← map_sub, valuation_const _ (sub_ne_zero.2 hcd)] at this
  exact this.false

theorem pic_eq_zero (h : Fn κ F) (D : Div κ F) : (D : Pic κ F) = 0 ↔ ∃ f, IsDiv f D := by
  rw [QuotientAddGroup.eq_zero_iff]
  refine ⟨fun H => ?_, fun H => AddSubgroup.subset_closure H⟩
  induction H using AddSubgroup.closure_induction with
  | mem D H => exact H
  | zero => exact ⟨1, one_ne_zero, fun V t _ => by simp⟩
  | add D E _ _ hD hE =>
    obtain ⟨f, f0, hf⟩ := hD
    obtain ⟨g, g0, hg⟩ := hE
    exact ⟨f * g, mul_ne_zero f0 g0, fun V t ht => by rw [map_mul, hf V t ht, hg V t ht, Finsupp.add_apply, zpow_add₀ (valuation_ne_zero_of_uniformizer h ht)]⟩
  | neg D _ hD =>
    obtain ⟨f, f0, hf⟩ := hD
    exact ⟨f⁻¹, inv_ne_zero f0, fun V t ht => by rw [map_inv₀, hf V t ht, Finsupp.neg_apply, zpow_neg]⟩

theorem IsDiv.unique (h : Fn κ F) {f : F} {D E : Div κ F} (hD : IsDiv f D) (hE : IsDiv f E) : D = E :=
  Finsupp.ext fun V => (((isDiv_iff h f D).1 hD).2 V).trans (((isDiv_iff h f E).1 hE).2 V).symm

variable [IsAlgClosed κ]

theorem exists_isDiv (h : Fn κ F) {f : F} (hf : f ≠ 0) : ∃ D : Div κ F, IsDiv f D ∧ deg D = 0 := by
  have := fn_curve h
  obtain ⟨P, hP, hd⟩ := HasPrincipalDivisors.exists_divisor (K := κ) f hf
  obtain ⟨D, rfl⟩ := (divisorEquiv h).surjective P
  exact ⟨D, (isDiv_iff h f D).2 ⟨hf, fun V => by rw [← divisorEquiv_apply h, hP]⟩, by rw [← degree_divisorEquiv h, hd]⟩

theorem IsDiv.deg_eq (h : Fn κ F) {f : F} {D : Div κ F} (hD : IsDiv f D) : deg D = 0 :=
  have ⟨_, hE, hd⟩ := exists_isDiv h hD.1
  hD.unique h hE ▸ hd
end

theorem divisor_discrete : AllFn fun κ F => Infinite (Pl κ F) ∧ ∀ V : Pl κ F, IsDiscreteValuationRing V.1 ∧ ∃ t ≠ 0, Un V t := by
  intro κ F _ _ _ _ _ h
  refine ⟨infinite_places h, fun V => ?_⟩
  obtain ⟨v, rfl⟩ := (ofPlace_bijective h).2 V
  obtain ⟨t, ht⟩ := v.exists_ord_eq_one
  exact ⟨inferInstanceAs (IsDiscreteValuationRing v.toValuationSubring), t, ne_zero_of_ord v ht, (uniformizer_ofPlace_iff_ord_eq_one v t).2 ht⟩

theorem divisor_div : AllFn fun κ F => ∀ f : F, f ≠ 0 → ∃! D : Div κ F, IsDiv f D := by
  intro κ F _ _ _ _ _ h f hf
  obtain ⟨D, hD, -⟩ := exists_isDiv h hf
  exact ⟨D, hD, fun E hE => hE.unique h hD⟩

theorem divisor_principal : AllFn fun κ F => ∀ D : Div κ F, ((D : Pic κ F) = 0 ↔ ∃ f, IsDiv f D) ∧ (IsOfFinAddOrder (D : Pic κ F) → deg D = 0) := by
  intro κ F _ _ _ _ _ h D
  refine ⟨pic_eq_zero h D, fun H => ?_⟩
  obtain ⟨n, hn, H⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 H
  obtain ⟨f, hf⟩ := (pic_eq_zero h (n • D)).1 (by rw [← H]; exact QuotientAddGroup.mk_nsmul _ _ _)
  have := hf.deg_eq h
  rw [← degHom_apply, map_nsmul, degHom_apply] at this
  simpa [hn.ne'] using this

theorem divisor_riemann : AllFn fun κ F => ∃ g : ℕ, ∀ (D : Div κ F), deg D = g →
    ∃ Q : Fin g → Pl κ F, (D : Pic κ F) = (∑ i, Finsupp.single (Q i) 1 : Div κ F) := by
  intro κ F _ _ _ _ _ h
  have := fn_curve h
  have := fn_ess h
  obtain ⟨C, g, H⟩ := exists_canonicalDivisor_genus_riemannRoch κ F
  refine ⟨g, fun D hD => ?_⟩
  have h1 := H (divisorEquiv h D)
  rw [degree_divisorEquiv, hD] at h1
  obtain ⟨f, hf, f0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := LSpace (divisorEquiv h D)) fun e => by
    have : ell (divisorEquiv h D) = 0 := by rw [ell, e, finrank_bot]
    omega
  obtain ⟨P, hP, hd⟩ := exists_isDiv h f0
  obtain ⟨Q, hQ⟩ := effective g (D + P) (fun V => by
    have h2 := (mem_lSpace_iff_ord.1 hf).resolve_left f0 (place h V)
    rw [divisorEquiv_apply, ← ((isDiv_iff h f P).1 hP).2] at h2
    rw [Finsupp.add_apply]; omega) (by rw [deg_add, hd, hD, add_zero])
  exact ⟨Q, by rw [← hQ, QuotientAddGroup.mk_add, (pic_eq_zero h P).2 ⟨f, hP⟩, add_zero]⟩

theorem divisor (h : AllFn fun κ F => ∀ (f : F) (D : Div κ F) (L : Type) [Field L] [Algebra κ L] (u : L) (W : Pl κ L) (I : Type) [Fintype I] (e : I → F →ₐ[κ] L)
    (r : I → Pl κ F), Fn κ L → IsDiv f D → Transcendental κ f → Function.Injective e → (∀ i, e i f = u) →
      Fintype.card I = Module.finrank (IntermediateField.adjoin κ {f}) F → W.1.valuation u < 1 → (∀ i, (r i).1 = W.1.comap (e i : F →+* L)) →
      ∑ i, Finsupp.single (r i) 1 = D.filter fun V => 0 < D V) : StDivisor :=
  ⟨divisor_discrete, divisor_div, divisor_principal, divisor_riemann, h⟩

end SectionsAndComplements.Jac
