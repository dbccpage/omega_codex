import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.ResidueDegreeElements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.Main
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.TorsionLimits
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.BlockCompoundMatrix
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsProofs.TriangularPeriodLine
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {E : PadicHodge.PadicCoeffField p}

def uh : (PadicHodge.OE E)ˣ →* PadicHodge.Qp p := (PadicHodge.OE E).val.toMonoidHom.comp (Units.coeHom _)

theorem uh_eq_uval (u : (PadicHodge.OE E)ˣ) : uh u = PeriodModule.UnitValueMap.unitValue u := rfl

theorem norm_uh_eq_one (u : (PadicHodge.OE E)ˣ) : ‖uh u‖ = 1 := PeriodModule.UnitValueMap.norm_uval_eq_one u

theorem cyclotomicCharacter_image_eq (h : PadicHodge.Γ p) : uh (PeriodModule.DiagonalSubsetCharacters.integralCyclotomicCharacter E h) = toQ (ArtinAllFields.EF.EveryFieldAutomorphy.epsL h) := by
  rfl

def ext {H : Subgroup (PadicHodge.Γ p)} (d : H →* (PadicHodge.OE E)ˣ) : PadicHodge.Γ p → (PadicHodge.OE E)ˣ :=
  fun h => if hh : h ∈ H then d ⟨h, hh⟩ else 1

theorem ext_mem {H : Subgroup (PadicHodge.Γ p)} (d : H →* (PadicHodge.OE E)ˣ) {h : PadicHodge.Γ p} (hh : h ∈ H) :
    ext d h = d ⟨h, hh⟩ := dif_pos hh

theorem padicRep_ext {H : Subgroup (PadicHodge.Γ p)} (hH : IsOpen (H : Set (PadicHodge.Γ p))) (d : H →* (PadicHodge.OE E)ˣ)
    (hc : Continuous fun s => uh (d s)) :
    PeriodModule.Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => ((ext d h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E)) := by
  refine PeriodModule.UnitValueMap.isContinuousRep_of_norm_sub_one_le hH ?_ (fun a ha b hb => ?_) fun k => ?_
  · rw [ext_mem d H.one_mem, ← uh_eq_uval]
    exact (congrArg uh (map_one d)).trans (map_one uh)
  · rw [ext_mem d (H.mul_mem ha hb), ext_mem d ha, ext_mem d hb, ← uh_eq_uval, ← uh_eq_uval, ← uh_eq_uval, ← map_mul,
      ← map_mul]
    rfl
  · have hp : (p : PadicHodge.Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    have hr : 0 < ‖(p : PadicHodge.Qp p)‖ ^ k := pow_pos (norm_pos_iff.2 hp) k
    have h1 : (fun s => uh (d s)) ⁻¹' Metric.ball 1 (‖(p : PadicHodge.Qp p)‖ ^ k) ∈ nhds (1 : H) :=
      hc.continuousAt.preimage_mem_nhds (by
        simp only [map_one]
        exact Metric.ball_mem_nhds _ hr)
    obtain ⟨W, hW, hsub⟩ := mem_nhds_subtype _ _ _ |>.1 h1
    obtain ⟨L, hL, hLW⟩ := (krullTopology_mem_nhds_one_iff _ _ W).1 hW
    refine ⟨L.fixingSubgroup, IntermediateField.fixingSubgroup_isOpen L, fun g hg gH => ?_⟩
    have h2 : ‖uh (d ⟨g, gH⟩) - 1‖ < ‖(p : PadicHodge.Qp p)‖ ^ k := by
      have := hsub (show (⟨g, gH⟩ : H) ∈ Subtype.val ⁻¹' W from hLW hg)
      simpa [dist_eq_norm] using this
    rw [ext_mem d gH]
    exact h2.le

theorem crys_chr {H : Subgroup (PadicHodge.Γ p)} (hH : IsOpen (H : Set (PadicHodge.Γ p))) {f : ℕ}
    (hf : PeriodModule.RDx H f) (hE : FiniteDimensional ℚ_[p] E) (d : H →* (PadicHodge.OE E)ˣ) (hc : Continuous fun s => uh (d s)) (n : ℤ)
    (hw : ∀ s : H, HasDeg s.1 0 → uh (d s) = toQ (ArtinAllFields.EF.EveryFieldAutomorphy.epsL s.1) ^ n) :
    ∃ (β : PadicHodge.Qp p) (w : PadicHodge.Γ p → ℤ), Classicality.IsCrystallineCharacter H f (ext d) β w ∧ ‖β‖ = ((p : ℝ) ^ f) ^ n := by
  have rc : PeriodModule.Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => ((PeriodModule.DiagonalSubsetCharacters.integralCyclotomicCharacter E h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E)) := by
    refine ⟨hH, ?_, fun a _ b _ => ?_, fun k => ?_⟩
    · simp [PeriodModule.DiagonalSubsetCharacters.integralCyclotomicCharacter, PeriodModule.FirstBlockPeriod.cyclotomicCharacterUnit_one]
    · simp [PeriodModule.DiagonalSubsetCharacters.integralCyclotomicCharacter, PeriodModule.FirstBlockPeriod.cyclotomicCharacterUnit_mul₂, Matrix.diagonal_mul_diagonal]
    · obtain ⟨U, hU, h⟩ := PeriodModule.FirstBlockPeriod.exists_open_p_pow_dvd_cyclotomicCharacter_zpow_sub_one (p := p) 1 k
      refine ⟨U, hU, fun g hg _ i j => ?_⟩
      have := map_dvd (algebraMap ℤ_[p] (PadicHodge.OE E)) (h g hg)
      fin_cases i; fin_cases j
      simpa [PeriodModule.DiagonalSubsetCharacters.integralCyclotomicCharacter] using this
  have cc : Classicality.IsCrystallineCharacter H f (PeriodModule.DiagonalSubsetCharacters.integralCyclotomicCharacter E) ((p : PadicHodge.Qp p) ^ f)⁻¹ (fun _ => -1) :=
    ⟨rc, PeriodModule.CyclotomicCharacterFrobenius.cyc_chr (PhiModuleTheory.T.deRhamBasis_laws p) E H f hH (PeriodModule.cycFAll p H f)⟩
  have cn := (PeriodModule.chrLw p).zpow E H f _ _ _ n cc
  have ru : PeriodModule.Rp H (fun h => Matrix.diagonal fun _ : Fin 1 =>
      (((ext d * PeriodModule.DiagonalSubsetCharacters.integralCyclotomicCharacter E ^ (-n)) h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E)) :=
    PeriodModule.UnitValueMap.isContinuousRep_char_mul hH (padicRep_ext hH d hc) (PeriodModule.UnitValueMap.isContinuousRep_char_zpow hH rc (-n))
  set u := ext d * PeriodModule.DiagonalSubsetCharacters.integralCyclotomicCharacter E ^ (-n) with hu
  have u0 : ∀ h ∈ H, PadicHodge.Deg h 0 0 → u h = 1 := fun h hh hd => by
    have hz : HasDeg (h : PadicAbsoluteGaloisGroup₂ p) 0 := fun x hx => by simpa using hd x hx
    apply Units.ext; apply Subtype.ext
    show uh (u h) = 1
    have hne : toQ (ArtinAllFields.EF.EveryFieldAutomorphy.epsL h) ≠ 0 := by
      rw [← cyclotomicCharacter_image_eq (E := E)]; exact norm_ne_zero_iff.1 (by rw [norm_uh_eq_one]; exact one_ne_zero)
    rw [hu, Pi.mul_apply, Pi.pow_apply, map_mul, map_zpow, cyclotomicCharacter_image_eq, ext_mem d hh, hw ⟨h, hh⟩ hz, ← zpow_add₀ hne,
      add_neg_cancel, zpow_zero]
  obtain ⟨F, hF, hdF⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex hH hf
  have hzF : ∀ h ∈ H, PadicHodge.Deg h 0 f → uh (u h) = uh (u F) := fun h hh hd => by
    have e := ru.mul F hF (F⁻¹ * h) (H.mul_mem (H.inv_mem hF) hh)
    have e0 := congrFun (congrFun e 0) 0
    simp only [mul_inv_cancel_left, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at e0
    rw [u0 _ (H.mul_mem (H.inv_mem hF) hh) (SemistableCompatibility.SemistableTwistWeilDeligne.deg_comp hdF hd), Units.val_one, mul_one] at e0
    exact congrArg Subtype.val e0
  have cu := (PeriodModule.chrLw p).unr E H f u (uh (u F)) hE hf ⟨ru, u0, hzF⟩
  have cm := (PeriodModule.chrLw p).mul E H f _ _ _ _ _ _ cu cn
  have e : u * PeriodModule.DiagonalSubsetCharacters.integralCyclotomicCharacter E ^ n = ext d := by rw [hu, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
  rw [e] at cm
  refine ⟨_, _, cm, ?_⟩
  have hnp : ‖(p : PadicHodge.Qp p)‖ = (p : ℝ)⁻¹ := by
    have h : (p : PadicHodge.Qp p) = algebraMap ℚ_[p] (PadicHodge.Qp p) (p : ℚ_[p]) := (map_natCast _ _).symm
    rw [h, norm_algebraMap', Padic.norm_p]
  rw [norm_mul, norm_uh_eq_one, one_mul, norm_zpow, norm_inv, norm_pow, hnp, inv_pow, inv_inv]

theorem tri_line {H : Subgroup (PadicHodge.Γ p)} [FiniteDimensional ℚ_[p] E] {m : ℕ} (M : PadicHodge.Γ p → Matrix (Fin m) (Fin m) (PadicHodge.OE E))
    (ψ : Fin m → PadicHodge.Γ p → (PadicHodge.OE E)ˣ) (g : ℕ) (i : Fin m)
    (htri : ∀ h ∈ H, ∀ l k, l < k → M h l k = 0) (hdia : ∀ h ∈ H, ∀ l, M h l l = ((ψ l h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E))
    (hvan : ∀ l, l ≠ i → ∀ z, PeriodModule.IsTwistedInvariantPeriod p H (ψ l) g z → BreuilKisin.fB _ z = (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ g * z → z = 0)
    (hline : ∀ z z', PeriodModule.IsTwistedInvariantPeriod p H (ψ i) g z → PeriodModule.IsTwistedInvariantPeriod p H (ψ i) g z' → BreuilKisin.fB _ z = (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ g * z →
      BreuilKisin.fB _ z' = (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ g * z' →
      ∃ a b : PadicHodge.OE E, (a ≠ 0 ∨ b ≠ 0) ∧ BreuilKisin.aB _ a * z = BreuilKisin.aB _ b * z')
    (x x' : Fin m → PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) (hx : PeriodModule.Per H M (AlgHom.id ℤ_[p] (PadicHodge.OE E)) g (fun _ => 0) x)
    (hx' : PeriodModule.Per H M (AlgHom.id ℤ_[p] (PadicHodge.OE E)) g (fun _ => 0) x') :
    ∃ a b : PadicHodge.OE E, (a ≠ 0 ∨ b ≠ 0) ∧ (fun l => BreuilKisin.aB _ a * x l) = fun l => BreuilKisin.aB _ b * x' l := by
  have rel : ∀ (y : Fin m → PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)), PeriodModule.Per H M (AlgHom.id ℤ_[p] (PadicHodge.OE E)) g (fun _ => 0) y →
      ∀ h ∈ H, ∀ l, ∑ k, BreuilKisin.aB _ (M h l k) * BreuilKisin.gB _ h (y k) = PadicHodge.W.zB p _ (PadicHodge.chi h) ^ g * y l := fun y hy h hh l => by
    have := congrFun (hy.2.1 h hh) l
    simpa [Matrix.mulVec, dotProduct] using this
  have inv : ∀ (y : Fin m → PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) (l : Fin m),
      (∀ h ∈ H, ∑ k, BreuilKisin.aB _ (M h l k) * BreuilKisin.gB _ h (y k) = PadicHodge.W.zB p _ (PadicHodge.chi h) ^ g * y l) →
      (∀ k, k < l → y k = 0) → PeriodModule.IsTwistedInvariantPeriod p H (ψ l) g (y l) := fun y l hy h0 h hh => by
    have := hy h hh
    rw [Finset.sum_eq_single l (fun k _ hk => by
        rcases lt_or_gt_of_ne hk with c | c
        · rw [h0 k c, map_zero, mul_zero]
        · rw [htri h hh l k c, map_zero, zero_mul]) (fun c => absurd (Finset.mem_univ l) c), hdia h hh] at this
    exact this
  have low : ∀ (y : Fin m → PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)), PeriodModule.Per H M (AlgHom.id ℤ_[p] (PadicHodge.OE E)) g (fun _ => 0) y →
      ∀ k, k < i → y k = 0 := fun y hy k => by
    induction k using WellFoundedLT.induction with
    | ind k ih => exact fun hk => hvan k hk.ne _ (inv y k (fun h hh => rel y hy h hh k)
        fun j hj => ih j hj (hj.trans hk)) (hy.1 k)
  have ga : ∀ (h : PadicHodge.Γ p) (a : PadicHodge.OE E), BreuilKisin.gB (PadicHodge.OE E) h (BreuilKisin.aB _ a) = BreuilKisin.aB (p := p) _ a := fun h a =>
    BreuilKisin.GaloisInvariantsOfPeriods.B_a (PadicHodge.mσ (PadicHodge.OE E) h) a
  have fa : ∀ (a : PadicHodge.OE E), BreuilKisin.fB (PadicHodge.OE E) (BreuilKisin.aB _ a) = BreuilKisin.aB (p := p) _ a := fun a =>
    BreuilKisin.GaloisInvariantsOfPeriods.B_a (PadicHodge.mφ p (PadicHodge.OE E)) a
  obtain ⟨a, b, hab, e⟩ := hline _ _ (inv x i (fun h hh => rel x hx h hh i) (low x hx))
    (inv x' i (fun h hh => rel x' hx' h hh i) (low x' hx')) (hx.1 i) (hx'.1 i)
  refine ⟨a, b, hab, funext fun l => ?_⟩
  set y := fun l => BreuilKisin.aB _ a * x l - BreuilKisin.aB _ b * x' l with hy
  have hz : ∀ h ∈ H, ∀ l, ∑ k, BreuilKisin.aB _ (M h l k) * BreuilKisin.gB _ h (y k) = PadicHodge.W.zB p _ (PadicHodge.chi h) ^ g * y l := fun h hh l => by
    simp only [hy, map_sub, map_mul, ga, mul_sub, mul_left_comm (BreuilKisin.aB _ (M h l _)), Finset.sum_sub_distrib,
      ← Finset.mul_sum, rel x hx h hh l, rel x' hx' h hh l]
    ring
  have hf : ∀ l, BreuilKisin.fB _ (y l) = (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ g * y l := fun l => by
    simp only [hy, map_sub, map_mul, fa, hx.1 l, hx'.1 l]
    ring
  apply sub_eq_zero.1
  change y l = 0
  induction l using WellFoundedLT.induction with
  | ind l ih =>
    by_cases hl : l = i
    · subst hl; exact sub_eq_zero.2 e
    · exact hvan l hl _ (inv y l (fun h hh => hz h hh l) ih) (hf l)

end ArtinAllFieldsProofs.TriangularPeriodLine
