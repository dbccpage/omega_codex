import Gln.AnabelianGeometry.Foundations.Adeles.RayClassFiniteness.IdeleQuotient
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldStatements.Statement
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldStatements.DivisorInverseFiniteness


noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots
namespace IdeleDivisorFiniteness

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

end IdeleDivisorFiniteness
end FunctionFieldLFunctionRoots
end G
end PadicSections
namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots
namespace IdeleDivisorFiniteness
theorem ideleClassQuotient_finite : RayClassQuotientFinite := by
  intro l _ ka K _ _ _ d hok M _
  obtain ⟨-, -, -, hka, -, -, -, -, hpi, hx0, -, -, hFin, hB⟩ := hok
  obtain ⟨hu, -, -, -, hdivex, -, hres, -, hidv⟩ := hB
  obtain ⟨-, hcls, -⟩ := hFin
  obtain ⟨S0, hS0⟩ := hcls 0
  let f := M.support
  have : ∀ w : f, Finite (PlaceResidueField ka K w.1) := fun w =>
    Nat.finite_of_card_ne_zero (by rw [(hres w.1).2]; exact pow_ne_zero _ Nat.card_pos.ne')
  let N := principalMulCongruenceIdeles ka K M ⊔ Subgroup.zpowers (basePointIdele d)
  let Φ : (S0 × (∀ w : f, (PlaceResidueField ka K w.1)ˣ)) → Ide ka K ⧸ N := fun p =>
    QuotientGroup.mk (piE d.pi (p.1 : B.HDiv ka K) * residueLiftIdele f p.2)
  apply Finite.of_surjective Φ
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨Dx, hx⟩ := hidv x
  set n := Dx.deg with hn
  have htn : IsIdDiv (basePointIdele d ^ n) (Finsupp.single d.x0 n) := by
    have := isIdDiv_zpow (ideleDivisor₂_isPiE hpi (Finsupp.single d.x0 1)) n
    rwa [Finsupp.smul_single, smul_eq_mul, mul_one] at this
  have hD0 : (Dx - Finsupp.single d.x0 n).deg = 0 := by
    have := PadicSections.K.RiemannRochDimensionChain.deg_add (Dx - Finsupp.single d.x0 n) (Finsupp.single d.x0 n)
    rw [sub_add_cancel, PadicSections.K.RiemannRochDimensionChain.deg_single _ hx0] at this
    linarith
  obtain ⟨D', hD'S, hprin⟩ := hS0 _ hD0
  obtain ⟨a, ha0, haD⟩ := hprin
  let cst := principalIdeleOfFunction hu (Units.mk0 a ha0) _ haD
  have hcst : IsIdDiv cst (Dx - Finsupp.single d.x0 n - D') := by
    intro V t ht; exact haD V t ht
  let w := (basePointIdele d ^ n * cst * piE d.pi D')⁻¹ * x
  have hw : IsIdDiv w 0 := by
    have := ideleDivisor₂_isMul (ideleDivisor₂_isInv (ideleDivisor₂_isMul (ideleDivisor₂_isMul htn hcst) (ideleDivisor₂_isPiE hpi D'))) hx
    convert this using 1
    abel
  have hw1 : ∀ v : B.HPlace ka K, v.1.valuation ((w : B.HPlace ka K → Kˣ) v : K) = 1 := by
    intro v; obtain ⟨t, ht⟩ := hu v; rw [hw v t ht]; simp
  let r : ∀ w' : f, (PlaceResidueField ka K w'.1)ˣ := fun w' => (exists_resLift_valuation_mul_inv_sub_one_lt w'.1 _ (hw1 w'.1)).choose
  let u := (residueLiftIdele f r)⁻¹ * w
  have hu1 : u ∈ principalMulCongruenceIdeles ka K M := by
    apply Subgroup.subset_closure
    right
    have hval : ∀ v : B.HPlace ka K, ((u : B.HPlace ka K → Kˣ) v : K) =
        ((w : B.HPlace ka K → Kˣ) v : K) * (((residueLiftIdele f r : Ide ka K) : B.HPlace ka K → Kˣ) v : K)⁻¹ := by
      intro v
      simp only [u, Subgroup.coe_mul, Subgroup.coe_inv, Pi.mul_apply, Pi.inv_apply, Units.val_mul,
        Units.val_inv_eq_inv_val]
      ring
    have huv : ∀ (v : B.HPlace ka K) (hv : v ∈ f), (((residueLiftIdele f r : Ide ka K) : B.HPlace ka K → Kˣ) v : K) =
        resLift v ((r ⟨v, hv⟩ : (PlaceResidueField ka K v)ˣ) : PlaceResidueField ka K v) := by
      intro v hv
      simp only [residueLiftIdele, dif_pos hv, Units.val_mk0]
    refine ⟨fun v => ?_, fun v hv => ?_⟩
    · rw [hval]
      by_cases hv : v ∈ f
      · rw [huv v hv, map_mul, map_inv₀, hw1 v,
          ((exists_resLift_valuation_mul_inv_sub_one_lt v _ (hw1 v)).choose_spec).2, inv_one, mul_one]
      · simp only [residueLiftIdele, dif_neg hv, Units.val_one, inv_one, mul_one]
        exact hw1 v
    · have hvf : v ∈ f := Finsupp.mem_support_iff.2 hv.ne'
      rw [hval, huv v hvf]
      exact ((exists_resLift_valuation_mul_inv_sub_one_lt v _ (hw1 v)).choose_spec).1
  refine ⟨(⟨D', hD'S⟩, r), ?_⟩
  have hx' : x = basePointIdele d ^ n * cst * piE d.pi D' * (residueLiftIdele f r * u) := by
    simp only [u, mul_inv_cancel_left, w]
  have h1 : (QuotientGroup.mk (basePointIdele d ^ n) : Ide ka K ⧸ N) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers _ _))
  have h2 : (QuotientGroup.mk cst : Ide ka K ⧸ N) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_left (Subgroup.subset_closure
      (Or.inl ⟨Units.mk0 a ha0, fun _ => rfl⟩)))
  have h3 : (QuotientGroup.mk u : Ide ka K ⧸ N) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_left hu1)
  show QuotientGroup.mk _ = QuotientGroup.mk x
  rw [hx']
  simp only [QuotientGroup.mk_mul, h1, h2, h3, one_mul, mul_one]

end IdeleDivisorFiniteness
end FunctionFieldLFunctionRoots
end G
end PadicSections
