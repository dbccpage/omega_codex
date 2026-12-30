import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.ExteriorPowerPeriods.ResidueDegreesAndPeriods
noncomputable section
open scoped Matrix Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
attribute [-simp] Algebra.TensorProduct.algebraMap_apply
namespace ArtinAllFieldsProofs.CrystallinePeriodCharacters
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem mkDat (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (E : PField p) [FiniteDimensional ℚ_[p] E]
    (w₀ : ℕ) (V : PadicHodge.LRep p C.N) (χ : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ) (u : Fin C.N → PadicHodge.Γ p → (PadicHodge.Qp p)ˣ)
    (h𝒦 : Big C 𝒦) (hE : UnramifiedQuadraticBase C ≤ E) (hV : BaseRep C 𝒦 w₀ V)
    (coef : ∀ g ∈ ArtinAllFieldsProofs.CrystallinePath.H0 p, ∀ a b, (V g).val a b ∈ ArtinAllFieldsProofs.CrystallinePath.K0 p) (hχ : IsChi χ)
    (hu : ∀ j : Fin C.N, IsUnr (u j) ((1 + (p : PadicAlgCl p)) ^ 2 ^ (j.val + 1)))
    (σ : Equiv.Perm (Fin C.N)) (i : ℕ) (hi : i ≤ C.N)
    (R : PadicHodge.Γ p → Matrix (Fin C.N) (Fin C.N) (PadicHodge.OE E)) (η : PadicHodge.Γ p → (PadicHodge.OE E)ˣ)
    (hR : ∀ g, (∃ Y : GL (Fin C.N) (PadicHodge.OE E), Y.val.map Subtype.val = (V g).val) →
      (R g).map Subtype.val = (V g).val)
    (hη : ∀ g, (∃ y : (PadicHodge.OE E)ˣ, ((y : PadicHodge.OE E) : PadicHodge.Qp p) =
        ((∏ l : Fin C.N, if l.val < i then twistedOrdinaryCharacter C χ u w₀ (σ l) g else 1 : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p)) →
      ((η g : PadicHodge.OE E) : PadicHodge.Qp p) =
        ((∏ l : Fin C.N, if l.val < i then twistedOrdinaryCharacter C χ u w₀ (σ l) g else 1 : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p)) :
    Nonempty (Dat 𝒦 R η i (resDeg 𝒦)) := by
  have hp := (Fact.out : p.Prime)
  have hp7 := C.B.seven_le
  have hp2 : p ≠ 2 := by omega
  have hp0 : (p : PadicHodge.Qp p) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hr : (C.B.j C.B.root) ^ 2 = -(C.B.d₀ : PadicAlgCl p) := by
    rw [← map_pow, C.B.root_sq, map_neg, map_natCast]
  have hK0 : ArtinAllFieldsProofs.CrystallinePath.K0 p ≤ UnramifiedQuadraticBase C := K0_le hp2 C.B.inert hr
  have hK : ArtinAllFieldsProofs.CrystallinePath.K0 p ≤ 𝒦 := hK0.trans h𝒦.1
  have hKE : ArtinAllFieldsProofs.CrystallinePath.K0 p ≤ E := hK0.trans hE
  have hH : 𝒦.fixingSubgroup ≤ ArtinAllFieldsProofs.CrystallinePath.H0 p := IntermediateField.fixingSubgroup_le hK
  obtain ⟨hrd, m, hm⟩ := resDeg_spec 𝒦 hK
  have hm0 : 0 < m := by have := hrd.1; omega
  let e : Fin C.N → ℤ := fun j =>
    -((resDeg 𝒦 : ℤ) * (C.h j + if j = Fin.last (2 * C.b) then ((w₀ / 2 : ℕ) : ℤ) else 0))
  let ρ : Fin C.N → PadicHodge.Qp p := fun j => (p : PadicHodge.Qp p) ^ e j * ((1 + (p : PadicHodge.Qp p)) ^ 2 ^ (j.val + 1)) ^ m
  have hw : w₀ = 2 * (w₀ / 2) := by
    have h2 : 2 ∣ p ^ 2 - 1 := by
      have ho : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
      have : p ^ 2 % 2 = 1 := by rw [Nat.pow_mod, ho]
      omega
    exact (Nat.mul_div_cancel' (h2.trans hV.wt.1)).symm
  have hψ : ∀ j, HasCrystallineCharacterPeriod 𝒦.fixingSubgroup (resDeg 𝒦) (fun g => ((twistedOrdinaryCharacter C χ u w₀ j g : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p)) (ρ j) := by
    intro j
    have he := (hasCrystallineCharacterPeriod_cyclotomic (E := E) 𝒦.fixingSubgroup (resDeg 𝒦)).zpow (fun g _ => Units.ne_zero _)
      (inv_ne_zero (pow_ne_zero _ hp0)) (C.h j)
    have hu' := (hasCrystallineCharacterPeriod_of_unramified (hu j)).mono hH m
    rw [← hm] at hu'
    have hc' := ((hasCrystallineCharacterPeriod_of_isChi hχ).pow w₀).mono hH m
    rw [← hm] at hc'
    by_cases hj : j = Fin.last (2 * C.b)
    · refine ((he.mul hu').mul hc').congr (fun g _ => by
        simp only [twistedOrdinaryCharacter, if_pos hj, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val]) ?_
      simp only [ρ, e, if_pos hj]
      rw [← zpow_natCast _ (resDeg 𝒦), ← zpow_neg, ← zpow_mul, ← pow_mul (p : PadicHodge.Qp p)⁻¹ w₀ m, inv_pow, ← zpow_natCast _ (w₀ * m),
        ← zpow_neg, mul_right_comm, ← zpow_add₀ hp0]
      congr 2
      rw [hm]
      generalize hq : w₀ / 2 = q at *
      subst hw
      push_cast
      ring
    · refine (he.mul hu').congr (fun g _ => by
        simp only [twistedOrdinaryCharacter, if_neg hj, mul_one, Units.val_mul, Units.val_zpow_eq_zpow_val]) ?_
      simp only [ρ, e, if_neg hj]
      rw [← zpow_natCast _ (resDeg 𝒦), ← zpow_neg, ← zpow_mul]
      congr 2
      ring
  have hn : ∀ g ∈ 𝒦.fixingSubgroup, ∀ j, ((twistedOrdinaryCharacter C χ u w₀ j g : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) ∈ E ∧
      ‖((twistedOrdinaryCharacter C χ u w₀ j g : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p)‖ = 1 := by
    intro g hg j
    have g0 := hH hg
    have e1 : ((DworkFamily.St.localCyclotomicCharacter g : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) ∈ E := by
      change algebraMap ℤ_[p] (PadicHodge.Qp p) (PadicHodge.chi g : ℤ_[p]) ∈ E
      rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (PadicHodge.Qp p)]
      exact E.algebraMap_mem _
    have e2 := hKE ((hu j).val g g0)
    have e3 := hKE (hχ.val g g0)
    have n2 := norm_char (hu j).rep g0
    have n3 := norm_char hχ.crys.1 g0
    rw [twistedOrdinaryCharacter]
    split
    · refine ⟨?_, ?_⟩
      · rw [Units.val_mul, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val]
        exact mul_mem (mul_mem (zpow_mem e1 _) e2) (pow_mem e3 _)
      · rw [Units.val_mul, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, norm_mul, norm_mul,
          norm_zpow, norm_pow, norm_eps, n2, n3, one_zpow, one_pow, one_mul, one_mul]
    · refine ⟨?_, ?_⟩
      · rw [mul_one, Units.val_mul, Units.val_zpow_eq_zpow_val]
        exact mul_mem (zpow_mem e1 _) e2
      · rw [mul_one, Units.val_mul, Units.val_zpow_eq_zpow_val, norm_mul, norm_zpow, norm_eps, n2, one_zpow, one_mul]
  have hRe : ∀ g ∈ 𝒦.fixingSubgroup, (R g).map Subtype.val = (V g).val := fun g hg =>
    hR g (gl_ex E _ (fun a b => hKE (coef g (hH hg) a b)) (hV.one g hg))
  have hP : ∀ g, ((∏ l : Fin C.N, if l.val < i then twistedOrdinaryCharacter C χ u w₀ (σ l) g else 1 : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) =
      ∏ j ∈ (Finset.univ.filter fun l : Fin C.N => l.val < i).map σ.toEmbedding,
        ((twistedOrdinaryCharacter C χ u w₀ j g : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) := fun g => by
    rw [Units.coe_prod, Finset.prod_map, Finset.prod_filter]
    exact Finset.prod_congr rfl fun l _ => by split <;> rfl
  set S : Finset (Fin C.N) := (Finset.univ.filter fun l : Fin C.N => l.val < i).map σ.toEmbedding with hS
  have hηe : ∀ g ∈ 𝒦.fixingSubgroup, ((η g : PadicHodge.OE E) : PadicHodge.Qp p) = ∏ j ∈ S,
      ((twistedOrdinaryCharacter C χ u w₀ j g : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) := fun g hg => by
    rw [hη g (unit_ex E _ ?_ ?_), hP]
    · rw [hP]; exact prod_mem fun j _ => (hn g hg j).1
    · rw [hP, norm_prod]; exact Finset.prod_eq_one fun j _ => (hn g hg j).2
  obtain ⟨A, hA, hA'⟩ := hV.roots
  let π : Fin C.N → Fin C.N := fun a => if a.val = 0 then Fin.last (2 * C.b) else ⟨a.val - 1, by omega⟩
  have hπ : Function.Injective π := by
    intro a b hab
    simp only [π] at hab
    have := a.isLt
    have := b.isLt
    have hN : C.N = 2 * C.b + 1 := rfl
    split at hab <;> split at hab <;> simp only [Fin.ext_iff, Fin.val_last] at hab ⊢ <;> omega
  have hα : psiRoots C 𝒦 w₀ (basePointMarks C 𝒦) = ρ ∘ π := by
    funext a
    have hz : ∀ j : Fin C.N, basePointMarks C 𝒦 j = ((1 + (p : PadicHodge.Qp p)) ^ 2 ^ (j.val + 1)) ^ m := fun j => by
      rw [basePointMarks, zs, show resDeg 𝒦 / 2 = m by omega]
    simp only [psiRoots, Function.comp_apply, ρ, e, π, hz]
    by_cases ha : a.val = 0
    · rw [if_pos ha, if_pos ha, if_pos rfl]
    · rw [if_neg ha, if_neg ha, if_neg, add_zero]
      have := a.isLt
      have hN : C.N = 2 * C.b + 1 := rfl
      simp only [Fin.ext_iff, Fin.val_last]
      omega
  have hsep : ∀ S T : Finset (Fin C.N), ∏ j ∈ S, ρ j = ∏ j ∈ T, ρ j → S = T := fun S T h => sep_roots m hm0 e S T h
  have hρ : Function.Injective ρ := fun a b h => by
    have := hsep {a} {b} (by simpa using h)
    simpa using this
  rw [hα] at hA'
  obtain ⟨P, hP1, hP2⟩ := exists_diagonal_frobenius_of_frobeniusMatrix hA (hρ.comp hπ) hA'
  refine ⟨⟨hrd.1, hrd, P, fun g hg => ?_, ρ ∘ π, hP2, ∏ j ∈ S, ρ j, ?_, (HasCrystallineCharacterPeriod.prod S fun j _ => hψ j).congr hηe rfl,
    fun s t hs ht => ?_⟩⟩
  · have e1 : ((R g).map fun a : PadicHodge.OE E => aQ (a : PadicHodge.Qp p)) = ((R g).map Subtype.val).map aQ := rfl
    rw [e1, hRe g hg]
    have := hP1 g hg
    have hdet : IsUnit (V g).val.det := (Matrix.isUnit_iff_isUnit_det _).1 (V g).isUnit
    simp only [toL, dif_pos hg, dif_pos hdet] at this
    exact this
  · refine Finset.prod_ne_zero_iff.2 fun j _ => mul_ne_zero (zpow_ne_zero _ hp0) (pow_ne_zero _ (pow_ne_zero _ ?_))
    exact_mod_cast (show 1 + p ≠ 0 by omega)
  · have r : ∀ U : Finset (Fin C.N), ∏ a ∈ U, (ρ ∘ π) a = ∏ j ∈ U.map ⟨π, hπ⟩, ρ j := fun U => by
      rw [Finset.prod_map]; rfl
    rw [r] at hs ht
    exact Subtype.ext (Finset.map_injective _ (hsep _ _ (hs.trans ht.symm)))

end ArtinAllFieldsProofs.CrystallinePeriodCharacters
