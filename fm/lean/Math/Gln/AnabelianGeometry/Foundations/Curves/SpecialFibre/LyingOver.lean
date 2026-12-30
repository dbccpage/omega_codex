import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibre.GoingDown
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
namespace ValuationChartEvaluation
open ZeroSetFiniteness
section M
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)
theorem one_val : ((1 : b.O) : Ω) = 1 := rfl
def Lc (b : ConstantFieldWithResidueMap l Ω κ) (u : F) : Subring F where
  carrier := {y | ∃ c : b.O, c ≠ 0 ∧ algebraMap Ω F c * y ∈ IntegralClosureSubalgebra.I b u}
  one_mem' := ⟨1, one_ne_zero, by rw [mul_one]; exact IntegralClosureSubalgebra.mem_It_iff_mem_I.1 (IntegralClosureSubalgebra.mem_c u 1)⟩
  zero_mem' := ⟨1, one_ne_zero, by rw [mul_zero]; exact zero_mem _⟩
  mul_mem' := by
    rintro y z ⟨c, hc, hy⟩ ⟨d, hd, hz⟩
    refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
    have : algebraMap Ω F ((c * d : b.O) : Ω) * (y * z) = (algebraMap Ω F c * y) * (algebraMap Ω F d * z) := by
      rw [show ((c * d : b.O) : Ω) = c.1 * d.1 from rfl, map_mul]; ring
    rw [this]; exact mul_mem hy hz
  add_mem' := by
    rintro y z ⟨c, hc, hy⟩ ⟨d, hd, hz⟩
    refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
    have : algebraMap Ω F ((c * d : b.O) : Ω) * (y + z) =
        algebraMap Ω F d * (algebraMap Ω F c * y) + algebraMap Ω F c * (algebraMap Ω F d * z) := by
      rw [show ((c * d : b.O) : Ω) = c.1 * d.1 from rfl, map_mul]; ring
    rw [this]
    exact add_mem (mul_mem (IntegralClosureSubalgebra.mem_It_iff_mem_I.1 (IntegralClosureSubalgebra.mem_c u d)) hy) (mul_mem (IntegralClosureSubalgebra.mem_It_iff_mem_I.1 (IntegralClosureSubalgebra.mem_c u c)) hz)
  neg_mem' := by
    rintro y ⟨c, hc, hy⟩
    exact ⟨c, hc, by rw [mul_neg]; exact neg_mem hy⟩
theorem mk_mem {u : F} (q : Ideal (IntegralClosureSubalgebra.I b u)) {y : F} (X : IntegralClosureSubalgebra.I b u) (hX : X ∈ q) (he : y = X.1) :
    ∃ h : y ∈ IntegralClosureSubalgebra.I b u, (⟨y, h⟩ : IntegralClosureSubalgebra.I b u) ∈ q := ⟨he ▸ X.2, by subst he; exact hX⟩
def LocalizedIdeal₂ {u : F} (q : Ideal (IntegralClosureSubalgebra.I b u)) : Ideal (Lc b u) where
  carrier := {z | ∃ c : b.O, c ≠ 0 ∧ ∃ h : algebraMap Ω F c * z.1 ∈ IntegralClosureSubalgebra.I b u, (⟨_, h⟩ : IntegralClosureSubalgebra.I b u) ∈ q}
  zero_mem' := ⟨1, one_ne_zero, mk_mem q 0 q.zero_mem (by show algebraMap Ω F 1 * 0 = 0; rw [mul_zero])⟩
  add_mem' := by
    rintro y z ⟨c, hc, h1, hq1⟩ ⟨d, hd, h2, hq2⟩
    refine ⟨c * d, mul_ne_zero hc hd, mk_mem q (cst u d * ⟨_, h1⟩ + cst u c * ⟨_, h2⟩)
      (add_mem (q.mul_mem_left _ hq1) (q.mul_mem_left _ hq2)) ?_⟩
    show algebraMap Ω F (c.1 * d.1) * (y.1 + z.1) =
      algebraMap Ω F d.1 * (algebraMap Ω F c.1 * y.1) + algebraMap Ω F c.1 * (algebraMap Ω F d.1 * z.1)
    rw [map_mul]; ring
  smul_mem' := by
    rintro a z ⟨d, hd, h2, hq2⟩
    obtain ⟨c, hc, h1⟩ := a.2
    refine ⟨c * d, mul_ne_zero hc hd, mk_mem q ((⟨_, h1⟩ : IntegralClosureSubalgebra.I b u) * ⟨_, h2⟩) (q.mul_mem_left _ hq2) ?_⟩
    show algebraMap Ω F (c.1 * d.1) * (a.1 * z.1) = (algebraMap Ω F c.1 * a.1) * (algebraMap Ω F d.1 * z.1)
    rw [map_mul]; ring
theorem mem_localizedIdeal_iff {u : F} (q : Ideal (IntegralClosureSubalgebra.I b u)) (z : Lc b u) :
    z ∈ LocalizedIdeal₂ q ↔ ∃ c : b.O, c ≠ 0 ∧ ∃ h : algebraMap Ω F c * z.1 ∈ IntegralClosureSubalgebra.I b u, (⟨_, h⟩ : IntegralClosureSubalgebra.I b u) ∈ q := Iff.rfl
theorem lo {u : F} (hu : u = M.t ∨ u = M.t⁻¹) (ψ : IntegralClosureSubalgebra.I b u →+* κ)
    (hψ : ∀ c, ψ (cst u c) = b.r c) : ∃ (Q : HPlace Ω F) (hQ : u ∈ cQ M Q), ∀ x, b.r (rho M Q hQ x) = ψ x := by
  have := b.ok.1.1
  have := gdR M hu
  obtain ⟨c0, hc0⟩ := b.ok.2.1 (ψ ⟨u, IntegralClosureSubalgebra.mem_u u⟩)
  set e := eR M hu
  let p0 : Ideal (Rg b u) := RingHom.ker ((Polynomial.evalRingHom c0).comp e.symm.toRingHom)
  have hp0 : p0.IsPrime := RingHom.ker_isPrime _
  let P : Ideal (IntegralClosureSubalgebra.I b u) := RingHom.ker ψ
  have hP : P.IsPrime := RingHom.ker_isPrime _
  have hx0 : algebraMap (Rg b u) (IntegralClosureSubalgebra.I b u) (e (X - C c0)) = ⟨u, IntegralClosureSubalgebra.mem_u u⟩ - cst u c0 := by
    apply Subtype.ext
    show (e (X - C c0)).1 = u - algebraMap Ω F c0.1
    rw [chartEvalEquiv_apply]; simp [ArtinSchreierPicard.up]
  have hxu : algebraMap (Rg b u) (IntegralClosureSubalgebra.I b u) (e X) = ⟨u, IntegralClosureSubalgebra.mem_u u⟩ := by
    apply Subtype.ext
    show (e X).1 = u
    rw [chartEvalEquiv_apply]; simp
  have hcst : ∀ c, algebraMap (Rg b u) (IntegralClosureSubalgebra.I b u) (e (C c)) = cst u c := fun c => by
    apply Subtype.ext
    show (e (C c)).1 = algebraMap Ω F c.1
    rw [chartEvalEquiv_apply]; simp [ArtinSchreierPicard.up]
  have hψ0 : ψ (⟨u, IntegralClosureSubalgebra.mem_u u⟩ - cst u c0) = 0 := by rw [map_sub, hψ, hc0, sub_self]
  have hp0X : e (X - C c0) ∈ p0 := by
    rw [RingHom.mem_ker]; simp
  have hle : p0 ≤ P.under (Rg b u) := by
    intro y hy
    rw [RingHom.mem_ker, RingHom.comp_apply] at hy
    show ψ (algebraMap (Rg b u) (IntegralClosureSubalgebra.I b u) y) = 0
    have hroot : (e.symm y).IsRoot c0 := hy
    have hy' : y = e (X - C c0) * e ((e.symm y) /ₘ (X - C c0)) := by
      rw [← map_mul, Polynomial.mul_divByMonic_eq_iff_isRoot.2 hroot, RingEquiv.apply_symm_apply]
    rw [hy', map_mul, map_mul, hx0, hψ0, zero_mul]
  have : P.LiesOver (P.under (Rg b u)) := ⟨rfl⟩
  obtain ⟨q, hqP, hq, hqo⟩ := Ideal.exists_ideal_le_liesOver_of_le P hle
  have hqu : q.under (Rg b u) = p0 := hqo.over.symm
  have hcq : ∀ c : b.O, c ≠ 0 → cst u c ∉ q := fun c hc hcq => by
    have h1 : e (C c) ∈ q.under (Rg b u) := by
      show algebraMap (Rg b u) (IntegralClosureSubalgebra.I b u) (e (C c)) ∈ q
      rw [hcst]; exact hcq
    rw [hqu, RingHom.mem_ker] at h1
    simp at h1; exact hc h1
  have hJ : LocalizedIdeal₂ q ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, mem_localizedIdeal_iff]
    rintro ⟨c, hc, h, hq1⟩
    apply hcq c hc
    have : (⟨_, h⟩ : IntegralClosureSubalgebra.I b u) = cst u c :=
      Subtype.ext (by show algebraMap Ω F c.1 * 1 = algebraMap Ω F c.1; rw [mul_one])
    rw [← this]; exact hq1
  obtain ⟨V, hLV, hJV⟩ := Ideal.image_subset_nonunits_valuationSubring (LocalizedIdeal₂ q) hJ
  have hAL : ∀ x : IntegralClosureSubalgebra.I b u, x.1 ∈ Lc b u := fun x =>
    ⟨1, one_ne_zero, by rw [one_val, map_one, one_mul]; exact x.2⟩
  have hΩ : ∀ c : Ω, algebraMap Ω F c ∈ V := fun c => by
    apply hLV
    by_cases hc : c ∈ b.O
    · exact ⟨1, one_ne_zero, by rw [one_val, map_one, one_mul]; exact IntegralClosureSubalgebra.mem_It_iff_mem_I.1 (IntegralClosureSubalgebra.mem_c u ⟨c, hc⟩)⟩
    · have hci : c⁻¹ ∈ b.O := (b.O.mem_or_inv_mem c).resolve_left hc
      have hc0 : c ≠ 0 := fun h => hc (by rw [h]; exact zero_mem _)
      refine ⟨⟨c⁻¹, hci⟩, fun h => inv_ne_zero hc0 (congrArg Subtype.val h), ?_⟩
      show algebraMap Ω F c⁻¹ * algebraMap Ω F c ∈ IntegralClosureSubalgebra.I b u
      rw [← map_mul, inv_mul_cancel₀ hc0, map_one]; exact one_mem _
  have hqV : ∀ x ∈ q, x.1 ∈ V.nonunits := fun x hx => by
    have hm : (⟨x.1, hAL x⟩ : Lc b u) ∈ LocalizedIdeal₂ q :=
      ⟨1, one_ne_zero, mk_mem q x hx (by show algebraMap Ω F 1 * x.1 = x.1; rw [map_one, one_mul])⟩
    exact hJV ⟨⟨x.1, hAL x⟩, hm, rfl⟩
  have hx0q : (⟨u, IntegralClosureSubalgebra.mem_u u⟩ - cst u c0 : IntegralClosureSubalgebra.I b u) ∈ q := by
    rw [← hx0]
    have h1 : e (X - C c0) ∈ q.under (Rg b u) := by rw [hqu]; exact hp0X
    exact h1
  have hne : u - algebraMap Ω F c0.1 ≠ 0 := by
    intro h; apply u_tr M hu; rw [sub_eq_zero.1 h]; exact isAlgebraic_algebraMap _
  have hnu : u - algebraMap Ω F c0.1 ∈ V.nonunits := hqV _ hx0q
  have hVt : V ≠ ⊤ := by
    intro h
    rcases (V.mem_nonunits_iff_or).1 hnu with h0 | h1
    · exact hne h0
    · exact h1 (by rw [h]; exact ValuationSubring.mem_top _)
  let Q : HPlace Ω F := ⟨V, hΩ, hVt⟩
  have hvu : Val Q u c0.1 := (V.mem_nonunits_iff).1 hnu
  have hQ : u ∈ cQ M Q := ⟨hLV (hAL ⟨u, IntegralClosureSubalgebra.mem_u u⟩), c0.1, c0.2, hvu⟩
  refine ⟨Q, hQ, ?_⟩
  set ρ := rho M Q hQ
  have hqJ : ∀ x ∈ q, ρ x = 0 := fun x hx =>
    Subtype.ext (val_uniq (rho_spec M Q hQ x) (val_zero_of_lt ((V.mem_nonunits_iff).1 (hqV x hx))))
  have hcomp : (ρ.comp (algebraMap (Rg b u) (IntegralClosureSubalgebra.I b u))).comp e.toRingHom = Polynomial.evalRingHom c0 := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, coe_evalRingHom, eval_C]
      rw [hcst, rho_cst]
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, coe_evalRingHom, eval_X]
      rw [hxu]
      exact Subtype.ext (val_uniq (rho_spec M Q hQ _) hvu)
  let J : Ideal (IntegralClosureSubalgebra.I b u) := RingHom.ker ρ
  have hJp : J.IsPrime := RingHom.ker_isPrime _
  have hqJle : q ≤ J := fun x hx => hqJ x hx
  have hJu : J.under (Rg b u) = p0 := by
    ext y
    show ρ (algebraMap (Rg b u) (IntegralClosureSubalgebra.I b u) y) = 0 ↔ (Polynomial.evalRingHom c0).comp e.symm.toRingHom y = 0
    have h1 := congrArg (fun f => f (e.symm y)) hcomp
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply] at h1
    rw [h1]; rfl
  have hqeq : q = J := by
    by_contra hne'
    have hlt := lt_of_le_of_ne hqJle hne'
    have h2 := Ideal.IsIntegral.comap_lt_comap (R := Rg b u) hlt
    change q.under (Rg b u) < J.under (Rg b u) at h2
    rw [hqu, hJu] at h2; exact lt_irrefl _ h2
  intro x
  have hy : x - cst u (ρ x) ∈ q := by
    rw [hqeq]; show ρ (x - cst u (ρ x)) = 0; rw [map_sub, rho_cst, sub_self]
  have h3 := hqP hy
  rw [RingHom.mem_ker, map_sub, hψ, sub_eq_zero] at h3
  exact h3.symm
end M
end ValuationChartEvaluation
end PadicSections.G.LocalCurveModels
