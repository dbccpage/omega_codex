import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.TriangularPeriodLine.Line
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsProofs.TriangularPeriodLine
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime]

theorem line_main : ArtinAllFieldsProofs.CrystallinePath.ST.ordinaryPointPeriodLine (p := p) := by
  intro C 𝒦 _ h𝒦 E' hE norms_le_uniformBound V hV i δ hδ g x x' hx hx'
  have hH : IsOpen (𝒦.fixingSubgroup : Set (PadicHodge.Γ p)) := IntermediateField.fixingSubgroup_isOpen 𝒦
  have hB : PeriodModule.Big 𝒦.fixingSubgroup E' := norms_le_uniformBound
  obtain ⟨f, hf⟩ := PeriodModule.ResidueDegreeRestriction.exists_least_residueDegree hH
  have vmul : ∀ a b, V (a * b) = V a * V b := fun a b => by
    apply Matrix.map_injective (f := ((PadicHodge.OE E').val : PadicHodge.OE E' → PadicAlgCl p)) Subtype.val_injective
    simp only [Matrix.map_mul]; exact hV.mul a b
  have vtri : ∀ s (j k : Fin (2 * C.b + 1)), k < j → V s j k = 0 := fun s j k h =>
    Subtype.ext (hV.tri s j k h)
  have dmul : ∀ a b (l : Fin (2 * C.b + 1)), V (a * b) l l = V a l l * V b l l := fun a b l => by
    rw [vmul, Matrix.mul_apply]
    refine Finset.sum_eq_single l (fun k _ hk => ?_) (fun c => absurd (Finset.mem_univ l) c)
    rcases lt_or_gt_of_ne hk with c | c
    · rw [vtri a l k c, zero_mul]
    · rw [vtri b k l c, mul_zero]
  have done1 : ∀ l, V 1 l l = 1 := fun l => by
    apply Subtype.ext
    have e := congrArg Subtype.val (dmul 1 1 l)
    rw [one_mul] at e
    have hne : ((V 1 l l : PadicHodge.OE E') : PadicAlgCl p) ≠ 0 := fun h0 => by
      have := hV.res 1 l l
      simp [Matrix.map_apply, h0] at this
    exact (mul_eq_left₀ hne).1 e.symm
  let d : Fin (2 * C.b + 1) → 𝒦.fixingSubgroup →* (PadicHodge.OE E')ˣ := fun l =>
    MonoidHom.toHomUnits { toFun := fun s => V s l l, map_one' := done1 l, map_mul' := fun a b => dmul a b l }
  have dc : ∀ l, Continuous fun s => uh (d l s) := fun l => hV.cont.matrix_elem l l
  have dw : ∀ l (s : 𝒦.fixingSubgroup), HasDeg s.1 0 → uh (d l s) = toQ (ArtinAllFields.EF.EveryFieldAutomorphy.epsL s.1) ^ C.h l :=
    fun l s hs => hV.wt s hs l
  let e : Fin (2 * C.b + 1) → 𝒦.fixingSubgroup →* (PadicHodge.OE E')ˣ := fun l => d i / d l
  have ec : ∀ l, Continuous fun s => uh (e l s) := fun l => by
    have : (fun s => uh (e l s)) = fun s => uh (d i s) / uh (d l s) := funext fun s => map_div uh _ _
    rw [this]
    exact (dc i).div₀ (dc l) fun s => norm_ne_zero_iff.1 (by rw [norm_uh_eq_one]; exact one_ne_zero)
  have ew : ∀ l (s : 𝒦.fixingSubgroup), HasDeg s.1 0 →
      uh (e l s) = toQ (ArtinAllFields.EF.EveryFieldAutomorphy.epsL s.1) ^ (C.h i - C.h l) := fun l s hs => by
    rw [show uh (e l s) = uh (d i s) / uh (d l s) from map_div uh _ _, dw i s hs, dw l s hs, zpow_sub₀]
    rw [← cyclotomicCharacter_image_eq (E := E')]; exact norm_ne_zero_iff.1 (by rw [norm_uh_eq_one]; exact one_ne_zero)
  refine tri_line (ArtinAllFieldsProofs.CrystallinePath.trTw V δ) (fun l => ext (e l)) g i (fun h hh l k hlk => ?_) (fun h hh l => ?_) (fun l hl => ?_) ?_
    x x' hx hx'
  · simp only [ArtinAllFieldsProofs.CrystallinePath.trTw, dif_pos hh, Matrix.smul_apply, Matrix.transpose_apply]
    rw [vtri _ k l hlk, smul_zero]
  · simp only [ArtinAllFieldsProofs.CrystallinePath.trTw, dif_pos hh, Matrix.smul_apply, Matrix.transpose_apply, ext_mem (e l) hh, hδ,
      smul_eq_mul]
    show _ = ((d i ⟨h, hh⟩ / d l ⟨h, hh⟩ : (PadicHodge.OE E')ˣ) : PadicHodge.OE E')
    rw [div_eq_mul_inv, Units.val_mul, ← map_inv]
    rfl
  · obtain ⟨β, w, hcr, hβ⟩ := crys_chr hH hf hE (e l) (ec l) _ (ew l)
    refine (PeriodModule.perChrM p E' _ f g _ β w hB hH hf hcr.2.1 hcr.2.2.1 hcr.2.2.2).1 fun h1 => ?_
    rw [h1, norm_one] at hβ
    have hp : (1 : ℝ) < (p : ℝ) ^ f :=
      one_lt_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt) hf.1.1.ne'
    rcases lt_trichotomy (C.h i - C.h l) 0 with c | c | c
    · exact (zpow_lt_one_of_neg₀ hp c).ne hβ.symm
    · have hκ : ((C.κ : ℤ)) ≠ 0 := by exact_mod_cast C.κ_pos.ne'
      have c' := sub_eq_zero.1 c
      simp only [Const.h, mul_right_inj' hκ, sub_right_inj, Nat.cast_inj] at c'
      exact hl (Fin.ext c'.symm)
    · exact (one_lt_zpow₀ hp c).ne hβ
  · obtain ⟨β, w, hcr, -⟩ := crys_chr hH hf hE (e i) (ec i) _ (ew i)
    exact (PeriodModule.perChrM p E' _ f g _ β w hB hH hf hcr.2.1 hcr.2.2.1 hcr.2.2.2).2.2.1

end ArtinAllFieldsProofs.TriangularPeriodLine
