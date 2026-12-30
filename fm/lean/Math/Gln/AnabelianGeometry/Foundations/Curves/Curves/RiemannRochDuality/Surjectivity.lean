import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRochDuality.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRochDuality.Membership

universe u

namespace PadicSections
namespace K

open B

section Lemmas

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

private theorem isUnif_valuation_zpow_anti {V : HPlace k F} {t : F} (ht : IsUnif V t) {m n : ℤ}
    (h : m ≤ n) : V.1.valuation t ^ n ≤ V.1.valuation t ^ m :=
  zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1.le h

private theorem inL_of_divisor_le {D D' : HDiv k F} (h : D ≤ D') {f : F} (hf : InL D f) :
    InL D' f :=
  fun V t ht => (hf V t ht).trans (isUnif_valuation_zpow_anti ht (neg_le_neg (h V)))

private theorem dualMulLeft_apply (f : F) (ω : Module.Dual k F) (x : F) :
    DualMulLeft f ω x = ω (f * x) := rfl

private theorem mul_mem_vanishing_forms (P0 : HPlace k F) {X E : HDiv k F} {f : F} (hf : f ∈ LSp E)
    {ω : Module.Dual k F} (hω : ω ∈ OrderBoundedSumAnnihilator P0 X) (Y : HDiv k F) (hY : Y + E = X) :
    DualMulLeft f ω ∈ OrderBoundedSumAnnihilator P0 Y := by
  rw [OrderBoundedSumAnnihilator, Submodule.mem_dualAnnihilator] at *
  intro x hx
  rw [dualMulLeft_apply]
  apply hω
  have := mulMapsOrderBoundedSum_holds k F P0 Y E f x hf hx
  rwa [hY] at this

private theorem eq_zero_of_dualMulLeft_eq_zero {f : F} (hf : f ≠ 0) {ω : Module.Dual k F}
    (h : DualMulLeft f ω = 0) : ω = 0 := by
  ext x
  have := LinearMap.congr_fun h (f⁻¹ * x)
  rw [dualMulLeft_apply, ← mul_assoc, mul_inv_cancel₀ hf, one_mul] at this
  simpa using this

private theorem dualMulLeft_zero_left (ω : Module.Dual k F) : DualMulLeft (0 : F) ω = 0 := by
  ext x; simp [dualMulLeft_apply]

end Lemmas

theorem annihilatorEqRiemannRochSmul_of_codimEqIndex (hD : CodimEqIndexOfSpeciality.{u}) : AnnihilatorEqRiemannRochSmul.{u} := by
  intro hB hRRs k F _ _ _ _ hF P0 K ω hω0 hωK hmax D ω' hω'
  by_cases h0 : ω' = 0
  · exact ⟨0, Submodule.zero_mem _, by rw [h0, dualMulLeft_zero_left]⟩
  obtain ⟨⟨g, hg⟩, -, hdiv, hL0, -, hdeg1, -⟩ := hB k F hF
  have hdeg : ∀ m : ℤ, HDiv.deg (Finsupp.single P0 m) = m := fun m => by
    rw [V.CPMove_deg_single, hdeg1 P0]; simp
  set a := HDiv.deg K with ha
  set b := HDiv.deg D with hb
  set n : ℤ := |a| + |b| + 3 * g + 3 with hn
  have h1 := le_abs_self a
  have h2 := neg_abs_le a
  have h3 := le_abs_self b
  have h4 := neg_abs_le b
  set E : HDiv k F := Finsupp.single P0 n with hE
  have hEdeg : HDiv.deg E = n := hdeg n
  have hnE : HDiv.deg (-E) = -n := by
    have := V.CPMove_deg_add (-E) E
    rw [neg_add_cancel, V.CPMove_deg_zero, hEdeg] at this
    linarith
  have hKE : HDiv.deg (K + E) = a + n := by rw [V.CPMove_deg_add, hEdeg]
  have hDE : HDiv.deg (D + E) = b + n := by rw [V.CPMove_deg_add, hEdeg]
  have hlKE := hRRs k F hF g hg (K + E) (by rw [hKE]; linarith)
  have hlDE := hRRs k F hF g hg (D + E) (by rw [hDE]; linarith)
  have := (hg.1 (K + E)).1
  have := (hg.1 (D + E)).1
  have := (hg.1 0).1
  have hle0 : LSp (-E) ≤ LSp (0 : HDiv k F) := by
    intro f hf
    rw [V.CPMove_mem] at hf ⊢
    refine inL_of_divisor_le ?_ hf
    intro V
    simp only [hE, Finsupp.coe_neg, Pi.neg_apply, Finsupp.coe_zero, Pi.zero_apply]
    classical
    rw [Finsupp.single_apply]
    split_ifs <;> linarith
  have hlE : Module.finrank k (LSp (-E)) ≤ 1 := hL0 ▸ Submodule.finrank_mono hle0
  obtain ⟨hfdq, hq⟩ := hD hB hRRs k F hF g hg P0 (-E)
  have hOm : Module.finrank k (OrderBoundedSumAnnihilator P0 (-E)) = Module.finrank k (F ⧸ OrderBoundedSumSubmodule P0 (-E)) := by
    show Module.finrank k ((OrderBoundedSumSubmodule P0 (-E)).dualAnnihilator) = _
    rw [← (Submodule.dualQuotEquivDualAnnihilator (OrderBoundedSumSubmodule P0 (-E))).finrank_eq]
    exact Subspace.dual_finrank_eq
  have : FiniteDimensional k (OrderBoundedSumAnnihilator P0 (-E)) :=
    LinearEquiv.finiteDimensional (Submodule.dualQuotEquivDualAnnihilator (OrderBoundedSumSubmodule P0 (-E)))
  let Φ0 : LSp (K + E) × LSp (D + E) →ₗ[k] Module.Dual k F :=
    { toFun := fun p => DualMulLeft (p.1 : F) ω + DualMulLeft (p.2 : F) ω'
      map_add' := fun p q => by
        ext x
        simp only [dualMulLeft_apply, LinearMap.add_apply, Prod.fst_add, Prod.snd_add,
          Submodule.coe_add, add_mul, map_add]
        abel
      map_smul' := fun c p => by
        ext x
        simp only [dualMulLeft_apply, LinearMap.add_apply, Prod.smul_fst, Prod.smul_snd,
          Submodule.coe_smul, smul_mul_assoc, map_smul, LinearMap.smul_apply,
          RingHom.id_apply, smul_add] }
  have hΦ : ∀ p, Φ0 p ∈ OrderBoundedSumAnnihilator P0 (-E) := fun p =>
    Submodule.add_mem _ (mul_mem_vanishing_forms P0 p.1.2 hωK (-E) (by abel))
      (mul_mem_vanishing_forms P0 p.2.2 hω' (-E) (by abel))
  let Φ := Φ0.codRestrict (OrderBoundedSumAnnihilator P0 (-E)) hΦ
  have hlt : Module.finrank k (OrderBoundedSumAnnihilator P0 (-E)) <
      Module.finrank k (LSp (K + E) × LSp (D + E)) := by
    rw [Module.finrank_prod, hOm]
    unfold IndexOfSpeciality at hq
    rw [hnE] at hq
    omega
  obtain ⟨p, hpk, hp0⟩ := Submodule.ne_bot_iff _ |>.1 (LinearMap.ker_ne_bot_of_finrank_lt hlt)
  have heq : DualMulLeft (p.1 : F) ω + DualMulLeft (p.2 : F) ω' = 0 :=
    congrArg Subtype.val ((LinearMap.mem_ker (f := Φ)).1 hpk)
  have hf2 : (p.2 : F) ≠ 0 := by
    intro h2
    rw [h2, dualMulLeft_zero_left, add_zero] at heq
    have h1 : (p.1 : F) ≠ 0 := by
      intro h1
      exact hp0 (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
    exact hω0 (eq_zero_of_dualMulLeft_eq_zero h1 heq)
  set f : F := -(p.1 : F) * (p.2 : F)⁻¹ with hf
  have hω'f : ω' = DualMulLeft f ω := by
    ext x
    have hx := LinearMap.congr_fun heq ((p.2 : F)⁻¹ * x)
    rw [LinearMap.add_apply, dualMulLeft_apply, dualMulLeft_apply, ← mul_assoc (p.2 : F),
      mul_inv_cancel₀ hf2, one_mul, LinearMap.zero_apply] at hx
    rw [dualMulLeft_apply, hf, neg_mul, neg_mul, map_neg, mul_assoc]
    linear_combination hx
  have hf0 : f ≠ 0 := by
    intro h
    rw [h, dualMulLeft_zero_left] at hω'f
    exact h0 hω'f
  obtain ⟨E', hE'⟩ := hdiv f hf0
  have hinv : f⁻¹ ∈ LSp E' := by
    rw [V.CPMove_mem]
    intro V t ht
    rw [map_inv₀, hE' V t ht, zpow_neg]
  have hωf : ω = DualMulLeft f⁻¹ ω' := by
    ext x
    rw [dualMulLeft_apply, hω'f, dualMulLeft_apply, ← mul_assoc, mul_inv_cancel₀ hf0, one_mul]
  have hle : D - E' ≤ K := hmax _ (hωf ▸ mul_mem_vanishing_forms P0 hinv hω' (D - E') (sub_add_cancel D E'))
  refine ⟨f, ?_, hω'f⟩
  rw [V.CPMove_mem]
  intro V t ht
  rw [hE' V t ht]
  refine isUnif_valuation_zpow_anti ht ?_
  have := hle V
  simp only [Finsupp.coe_sub, Pi.sub_apply] at this ⊢
  linarith

end K
end PadicSections
