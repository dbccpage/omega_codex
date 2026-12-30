import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.FiniteOverLine
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
namespace ZeroSetFiniteness
section M
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)
theorem scale (S : Finset Ω) : ∃ la : Ω, la ≠ 0 ∧ la ∈ b.O ∧ ∀ a ∈ S, la * a ∈ b.O := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, b.O.one_mem, by simp⟩
  | insert a S _ ih =>
    obtain ⟨la, h0, hO, hS⟩ := ih
    by_cases ha : a ∈ b.O
    · refine ⟨la, h0, hO, fun a' ha' => ?_⟩
      rcases Finset.mem_insert.1 ha' with rfl | h
      · exact mul_mem hO ha
      · exact hS a' h
    · have hinv : a⁻¹ ∈ b.O := (b.O.mem_or_inv_mem a).resolve_left ha
      have ha0 : a ≠ 0 := fun h => ha (h ▸ b.O.zero_mem)
      refine ⟨la * a⁻¹, mul_ne_zero h0 (inv_ne_zero ha0), mul_mem hO hinv, fun a' ha' => ?_⟩
      rcases Finset.mem_insert.1 ha' with rfl | h
      · rw [mul_assoc, inv_mul_cancel₀ ha0, mul_one]; exact hO
      · rw [mul_right_comm]; exact mul_mem (hS a' h) hinv
abbrev ps (u : F) : Polynomial b.O →+* F := Polynomial.eval₂RingHom (ArtinSchreierPicard.up b.O) u
theorem ps_mem (u : F) (q : Polynomial b.O) : ps u q ∈ Ω⟮u⟯ := by
  show q.eval₂ (ArtinSchreierPicard.up b.O) u ∈ Ω⟮u⟯
  rw [Polynomial.eval₂_eq_sum_range]
  exact sum_mem fun n _ => mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem (mem_adjoin_simple_self Ω u) n)
theorem ps_eq (u : F) (q : Polynomial b.O) : ps u q = aeval u (q.map b.O.subtype) := by
  show q.eval₂ (ArtinSchreierPicard.up b.O) u = _
  rw [aeval_def, Polynomial.eval₂_map]; rfl
theorem ps_inj {u : F} (hu : Transcendental Ω u) : Function.Injective (ps (b := b) u) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  rw [ps_eq] at hq
  have h1 : q.map b.O.subtype = 0 := by
    by_contra hne; exact hu ⟨_, hne, hq⟩
  exact Polynomial.map_injective _ Subtype.val_injective (by rw [h1, Polynomial.map_zero])
theorem ps_C (u : F) (c : b.O) : ps u (Polynomial.C c) = algebraMap Ω F c.1 := by
  show (Polynomial.C c).eval₂ (ArtinSchreierPicard.up b.O) u = _
  rw [Polynomial.eval₂_C]; rfl
theorem exists_integral_polynomial_eq_const_mul_aeval (u : F) (P : Polynomial Ω) : ∃ la : Ω, la ≠ 0 ∧ la ∈ b.O ∧ ∃ q : Polynomial b.O, ps u q = algebraMap Ω F la * aeval u P := by
  obtain ⟨la, h0, hO, hS⟩ := scale (b := b) ((Finset.range (P.natDegree + 1)).image P.coeff)
  have hc : ∀ n, la * P.coeff n ∈ b.O := by
    intro n
    by_cases hn : n < P.natDegree + 1
    · exact hS _ (Finset.mem_image.2 ⟨n, Finset.mem_range.2 hn, rfl⟩)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]; exact b.O.zero_mem
  refine ⟨la, h0, hO, ∑ n ∈ Finset.range (P.natDegree + 1), Polynomial.monomial n ⟨la * P.coeff n, hc n⟩, ?_⟩
  rw [map_sum, aeval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  show (Polynomial.monomial n _).eval₂ (ArtinSchreierPicard.up b.O) u = _
  rw [Polynomial.eval₂_monomial, Algebra.smul_def]
  simp only [ArtinSchreierPicard.up, RingHom.coe_comp, Function.comp_apply, ValuationSubring.coe_subtype, map_mul]
  ring
theorem frac {u : F} (a : F) (ha : a ∈ Ω⟮u⟯) :
    ∃ α β : Polynomial b.O, ps u β ≠ 0 ∧ a = ps u α / ps u β := by
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff Ω a).1 ha
  by_cases hQ : aeval u Q = 0
  · exact ⟨0, 1, by simp, by simp [hQ]⟩
  obtain ⟨la, h0, hO, qP, hqP⟩ := exists_integral_polynomial_eq_const_mul_aeval (b := b) u P
  obtain ⟨mu, h0', hO', qQ, hqQ⟩ := exists_integral_polynomial_eq_const_mul_aeval (b := b) u Q
  refine ⟨Polynomial.C ⟨mu, hO'⟩ * qP, Polynomial.C ⟨la, hO⟩ * qQ, ?_, ?_⟩
  · rw [map_mul, hqQ, ps_C]
    exact mul_ne_zero ((_root_.map_ne_zero _).2 h0) (mul_ne_zero ((_root_.map_ne_zero _).2 h0') hQ)
  · rw [map_mul, map_mul, hqP, hqQ, ps_C, ps_C]
    have h1 : algebraMap Ω F la ≠ 0 := (_root_.map_ne_zero _).2 h0
    have h2 : algebraMap Ω F mu ≠ 0 := (_root_.map_ne_zero _).2 h0'
    field_simp
theorem mult (hFF : IsFunField Ω F) {u : F} (hu : Transcendental Ω u) (y : F) : ∃ c : Polynomial b.O, ps u c ≠ 0 ∧ ps u c * y ∈ IntegralOverChart b u := by
  have halg : IsAlgebraic Ω⟮u⟯ y := (PadicSections.G.HR.of_transc hFF hu).1.isAlgebraic y
  let ψK : Polynomial b.O →+* Ω⟮u⟯ := (ps (b := b) u).codRestrict Ω⟮u⟯ (ps_mem u)
  let _ : Algebra (Polynomial b.O) Ω⟮u⟯ := ψK.toAlgebra
  let _ : Algebra (Polynomial b.O) F := (ps (b := b) u).toAlgebra
  have _ : IsScalarTower (Polynomial b.O) Ω⟮u⟯ F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : FaithfulSMul (Polynomial b.O) Ω⟮u⟯ := (faithfulSMul_iff_algebraMap_injective _ _).2 fun x y h =>
    ps_inj hu (congrArg Subtype.val h)
  have _ : IsFractionRing (Polynomial b.O) Ω⟮u⟯ := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨α, β, hβ, hz⟩ := frac (b := b) z.1 z.2
    exact ⟨α, β, Subtype.ext (by rw [IntermediateField.coe_div]; exact hz)⟩
  have halg' : IsAlgebraic (Polynomial b.O) y := (IsFractionRing.isAlgebraic_iff (Polynomial b.O) Ω⟮u⟯ F).2 halg
  obtain ⟨c, hc0, hci⟩ := halg'.exists_integral_multiple
  refine ⟨c, fun h => hc0 (ps_inj hu (by rw [h, map_zero])), ?_⟩
  set S := Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω)))
  have hS : ∀ q : Polynomial b.O, ps (b := b) u q ∈ S := by
    intro q
    show q.eval₂ (ArtinSchreierPicard.up b.O) u ∈ S
    rw [Polynomial.eval₂_eq_sum_range]
    refine sum_mem fun n _ => mul_mem (Subring.subset_closure (Set.mem_insert_of_mem _ (Set.mem_image_of_mem (algebraMap Ω F) (q.coeff n).2)))
      (pow_mem (Subring.subset_closure (Set.mem_insert _ _)) n)
  let _ : Algebra (Polynomial b.O) S := ((ps (b := b) u).codRestrict S hS).toAlgebra
  have _ : IsScalarTower (Polynomial b.O) S F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h2 : IsIntegral S (c • y) := hci.tower_top
  rw [Algebra.smul_def] at h2
  exact h2
theorem trans_u {u : F} (hu : u = M.t ∨ u = M.t⁻¹) : Transcendental Ω u := by
  rcases hu with rfl | rfl
  · exact M.ff.2.1
  · intro h; exact M.ff.2.1 (by simpa using h.inv)
theorem rank_le (hM1 : M1) {u : F} (hu : u = M.t ∨ u = M.t⁻¹) :
    ∃ (N : ℕ) (e : Fin N → F), (∀ s, e s ∈ IntegralOverChart b u) ∧
    (∀ a ∈ IntegralOverChart b u, ∃ (p : Fin N → Polynomial b.O) (d : Polynomial b.O), d.map b.r = 1 ∧
      d.eval₂ (ArtinSchreierPicard.up b.O) u * a = ∑ s, (p s).eval₂ (ArtinSchreierPicard.up b.O) u * e s) ∧
    (∀ p : Fin N → Polynomial κ, (∀ i, ∑ s, Polynomial.aeval (M.red i u) (p s) * M.red i (e s) = 0) → p = 0) ∧
    Module.finrank Ω⟮u⟯ F ≤ N := by
  obtain ⟨-, -, N, e, he, hsp, hind⟩ := hM1 l Ω κ F b M u hu
  refine ⟨N, e, he, hsp, hind, ?_⟩
  have hut := trans_u M hu
  have htop : Submodule.span Ω⟮u⟯ (Set.range e) = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨c, hc0, hcy⟩ := mult (b := b) M.ff.1 hut y
    obtain ⟨p, d, hd1, heq⟩ := hsp _ hcy
    have hd0 : ps (b := b) u d ≠ 0 := by
      intro h
      have : d = 0 := ps_inj hut (by rw [h, map_zero])
      rw [this, Polynomial.map_zero] at hd1; exact zero_ne_one hd1
    have hy : y = (ps u d * ps u c)⁻¹ * ∑ s, ps u (p s) * e s := by
      have heq' : ps u d * (ps u c * y) = ∑ s, ps u (p s) * e s := heq
      rw [← heq']; field_simp
    rw [hy, Finset.mul_sum]
    refine Submodule.sum_mem _ fun s _ => ?_
    have hk : (ps (b := b) u d * ps u c)⁻¹ * ps u (p s) ∈ Ω⟮u⟯ :=
      mul_mem (inv_mem (mul_mem (ps_mem u d) (ps_mem u c))) (ps_mem u (p s))
    have e2 : (ps (b := b) u d * ps u c)⁻¹ * (ps u (p s) * e s) = (⟨_, hk⟩ : Ω⟮u⟯) • e s := by
      rw [Algebra.smul_def, ← mul_assoc]; rfl
    rw [e2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  have := finrank_range_le_card (R := Ω⟮u⟯) e
  rwa [Set.finrank, htop, finrank_top, Fintype.card_fin] at this
end M
end ZeroSetFiniteness
end PadicSections.G.LocalCurveModels
