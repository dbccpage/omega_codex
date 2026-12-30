import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibre.PlaceOverPoint
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
namespace ValuationChartEvaluation
open ZeroSetFiniteness
section M
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)
theorem npos (hM1 : M1) : 0 < M.n := by
  by_contra h0
  have hn : M.n = 0 := Nat.eq_zero_of_not_pos h0
  obtain ⟨N, e, -, hsp, hli⟩ := (hM1 l Ω κ F b M M.t (Or.inl rfl)).2.2
  have hN : IsEmpty (Fin N) := by
    rw [isEmpty_iff]; intro s
    have := hli (fun _ => 1) (fun i => absurd i.isLt (by omega))
    exact one_ne_zero (congrFun this s)
  obtain ⟨p, d, hd, hdu⟩ := hsp 1 (IntegralClosureSubalgebra.mem_integralOverChart_of_mem_closure (Subring.one_mem _))
  rw [mul_one, Finset.univ_eq_empty, Finset.sum_empty] at hdu
  have hd0 : d.map b.O.subtype = 0 := by
    by_contra hne
    apply M.ff.2.1
    refine ⟨d.map b.O.subtype, hne, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact hdu
  have : d = 0 := Polynomial.map_injective _ Subtype.val_injective (by rw [hd0, Polynomial.map_zero])
  rw [this, Polynomial.map_zero] at hd
  exact zero_ne_one hd
abbrev cQ (Q : HPlace Ω F) : ValuationSubring F := @cmp Ω F _ _ _ b.ok.1.1 M.ff.1 b.O Q
theorem mem_cQ_of_mem_It {u : F} (Q : HPlace Ω F) (hQ : u ∈ cQ M Q) {a : F} (ha : a ∈ IntegralOverChart b u) : a ∈ cQ M Q := by
  refine int_mem (cQ M Q) (Subring.closure_le.2 ?_) ha
  intro y hy
  rcases hy with rfl | ⟨c, hc, rfl⟩
  · exact hQ
  · exact ⟨Q.2.1 c, c, hc, val_alg c⟩
def rho {u : F} (Q : HPlace Ω F) (hQ : u ∈ cQ M Q) : IntegralClosureSubalgebra.I b u →+* b.O :=
  haveI := b.ok.1.1
  let j : IntegralClosureSubalgebra.I b u →+* F := (IntegralClosureSubalgebra.I b u).val.toRingHom
  let h : ∀ x, ∃ c, Val Q (j x) c := fun x => val_ex M.ff.1 Q (mem_cQ_of_mem_It M Q hQ x.2).1
  have hm : ∀ x, resHom Q j h x ∈ b.O := fun x => by
    obtain ⟨-, e, he, hxe⟩ := mem_cQ_of_mem_It M Q hQ x.2
    rw [val_uniq (resHom_spec Q j h x) hxe]; exact he
  { toFun := fun x => ⟨resHom Q j h x, hm x⟩
    map_one' := Subtype.ext (map_one _)
    map_mul' := fun x y => Subtype.ext (map_mul _ x y)
    map_zero' := Subtype.ext (map_zero _)
    map_add' := fun x y => Subtype.ext (map_add _ x y) }
theorem rho_spec {u : F} (Q : HPlace Ω F) (hQ : u ∈ cQ M Q) (x : IntegralClosureSubalgebra.I b u) : Val Q x.1 (rho M Q hQ x).1 := by
  have := b.ok.1.1
  exact resHom_spec Q (IntegralClosureSubalgebra.I b u).val.toRingHom (fun x => val_ex M.ff.1 Q (mem_cQ_of_mem_It M Q hQ x.2).1) x
theorem rho_cst {u : F} (Q : HPlace Ω F) (hQ : u ∈ cQ M Q) (c : b.O) : rho M Q hQ (cst u c) = c :=
  Subtype.ext (val_uniq (rho_spec M Q hQ (cst u c)) (val_alg c.1))
theorem r_zero {d : Ω} (hd : d ∉ b.O) (hd' : d⁻¹ ∈ b.O) : b.r ⟨d⁻¹, hd'⟩ = 0 := by
  by_contra h
  have hu : IsUnit (b.r ⟨d⁻¹, hd'⟩) := isUnit_iff_ne_zero.2 h
  have := b.ok.1.2.2
  obtain ⟨v, hv⟩ := isUnit_of_map_unit b.r _ hu
  apply hd
  have hd0 : d ≠ 0 := by rintro rfl; exact hd (zero_mem _)
  have : ((v⁻¹ : b.Oˣ) : b.O).1 = d := by
    have h1 : ((v : b.O) * ((v⁻¹ : b.Oˣ) : b.O)).1 = 1 := by rw [Units.mul_inv]; rfl
    rw [hv] at h1
    change d⁻¹ * _ = 1 at h1
    field_simp at h1
    rw [← h1]
  rw [← this]; exact ((v⁻¹ : b.Oˣ) : b.O).2
theorem hkQ (hM1 : M1) {u : F} (hu : u = M.t ∨ u = M.t⁻¹) (Q : HPlace Ω F) (hQ : u ∈ cQ M Q) (x : IntegralClosureSubalgebra.I b u)
    (hx : ∀ i, rh M hM1 hu i x = 0) : b.r (rho M Q hQ x) = 0 := by
  by_cases hx0 : x.1 = 0
  · have : x = 0 := Subtype.ext hx0
    rw [this, map_zero, map_zero]
  have hmax : ∀ i, (M.V i).valuation x.1 < 1 := fun i => by
    have hxV := itV M hM1 hu x.2 i
    have h0 : M.R i ⟨x.1, hxV⟩ = 0 := by rw [← IntegralClosureSubalgebra.red_of hxV]; exact hx i
    have := (M.rd i).2.1
    have hnu : ¬ IsUnit (⟨x.1, hxV⟩ : M.V i) := fun hu' => by
      have := hu'.map (M.R i); rw [h0] at this; exact not_isUnit_zero this
    exact ((M.V i).valuation_lt_one_iff ⟨x.1, hxV⟩).1 ((IsLocalRing.mem_maximalIdeal _).2 hnu)
  have hM := hM1 l Ω κ F b M u hu
  choose c hc using fun i => hM.2.1 i x.1 hx0
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ (fun i => b.O.valuation (c i))
    ⟨⟨0, npos M hM1⟩, Finset.mem_univ _⟩
  have hc0 : ∀ i, c i ≠ 0 := fun i h => by
    have := hc i; rw [h, map_zero, zero_mul, map_zero] at this; exact zero_ne_one this
  set d := c j
  have hdO : d ∉ b.O := by
    intro hd
    have h1 : (M.V j).valuation (algebraMap Ω F d) ≤ 1 :=
      ((M.V j).valuation_le_one_iff _).2 (((IntegralClosureSubalgebra.gs M j).1 d).2 hd)
    have h2 := hc j
    rw [map_mul] at h2
    have : (M.V j).valuation (algebraMap Ω F d) * (M.V j).valuation x.1 < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' h1) (hmax j)
    rw [h2] at this; exact lt_irrefl _ this
  have hdi : d⁻¹ ∈ b.O := (b.O.mem_or_inv_mem d).resolve_left hdO
  have hdV : ∀ i, algebraMap Ω F d * x.1 ∈ M.V i := fun i => by
    have hq : d / c i ∈ b.O := by
      rw [← b.O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hj i (Finset.mem_univ _)) zero_le'
    have e1 : algebraMap Ω F d * x.1 = algebraMap Ω F (d / c i) * (algebraMap Ω F (c i) * x.1) := by
      rw [← mul_assoc, ← map_mul, div_mul_cancel₀ _ (hc0 i)]
    rw [e1]
    exact mul_mem (((IntegralClosureSubalgebra.gs M i).1 _).2 hq) (((M.V i).valuation_le_one_iff _).1 (le_of_eq (hc i)))
  have hdx : algebraMap Ω F d * x.1 ∈ IntegralOverChart b u := by
    refine (hM.1 _).2 ⟨hdV, fun P hP => mul_mem (P.2.1 d) (((hM.1 x.1).1 x.2).2 P hP)⟩
  have hx' : x = cst u ⟨d⁻¹, hdi⟩ * ⟨algebraMap Ω F d * x.1, hdx⟩ := by
    apply Subtype.ext
    change x.1 = algebraMap Ω F d⁻¹ * (algebraMap Ω F d * x.1)
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (by rintro h; exact hdO (by rw [h]; exact zero_mem _)), map_one, one_mul]
  rw [hx', map_mul, rho_cst, map_mul, r_zero hdO hdi, zero_mul]
end M
end ValuationChartEvaluation
end PadicSections.G.LocalCurveModels
