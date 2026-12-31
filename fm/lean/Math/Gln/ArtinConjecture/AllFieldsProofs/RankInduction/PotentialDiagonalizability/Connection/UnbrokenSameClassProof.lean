import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Connection.Twist
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.RationalData.Main
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.PointData.DatumOfPoint
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Connection.ConnectedPointsRelated
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.PointData.Lifting
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.DiagonalEnds.ConnectionToDiagonal
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.DiagonalEnds.Main
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Unbroken.Connection
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Unbroken.Point
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.CrystallinePoints.PointOfMatrix
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.PointData.StepExistence
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.CoefficientField
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.FiniteFieldOfEntries
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Unbroken.FiniteExtension
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.CyclotomicTwistSteps.CyclotomicCharacterNorm
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.CyclotomicTwistSteps.TwistCrystalline
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.CyclotomicTwistSteps.WeightSteps
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.CyclotomicTwistSteps.ComponentFibres
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.AuxiliaryFieldChoice
variable {p : ℕ} [Fact p.Prime]

theorem coreJoin (C : Const p) (w : ℕ) (𝒦 : PField p) (π : PadicAlgCl p) (x : PadicHodge.Fl p) (M : PField p)
    (hK : Plain 𝒦) (hπ : IsUnifL 𝒦 π) (h5 : CompatibleRootsHypotheses 𝒦 π x) (hM : IsPlainTowerUnion 𝒦 π x M)
    (hU : ∀ m : ℕ, 0 < m → ¬ p ∣ m → ∀ ζ : PadicAlgCl p, ζ ^ m = 1 → ζ ∈ M) (hD : Dense5 x M)
    (V V' : PadicHodge.LRep p C.N) (hV : Unbroken C w 𝒦 V) (hV' : Unbroken C w 𝒦 V')
    (lV : IsLiftQ (fun s : 𝒦.fixingSubgroup => (V s).val)) (lV' : IsLiftQ (fun s : 𝒦.fixingSubgroup => (V' s).val)) :
    ConnectsWithin M V V' := by
  classical
  have : FiniteDimensional ℚ_[p] 𝒦 := hK.fd
  let B : Base p := ⟨𝒦, M, π, x, hK, hπ, h5, hM, hD, hU⟩
  have mV : ∀ a ∈ 𝒦.fixingSubgroup, ∀ b ∈ 𝒦.fixingSubgroup, V (a * b) = V a * V b :=
    fun a ha b hb => Units.ext (lV.mul ⟨a, ha⟩ ⟨b, hb⟩)
  have mV' : ∀ a ∈ 𝒦.fixingSubgroup, ∀ b ∈ 𝒦.fixingSubgroup, V' (a * b) = V' a * V' b :=
    fun a ha b hb => Units.ext (lV'.mul ⟨a, ha⟩ ⟨b, hb⟩)
  have rV : ResLiftQ 𝒦 V := ⟨lV.cont, fun g hg i j => lV.res ⟨g, hg⟩ i j⟩
  have rV' : ResLiftQ 𝒦 V' := ⟨lV'.cont, fun g hg i j => lV'.res ⟨g, hg⟩ i j⟩
  let k : ℕ := C.κ * C.b + w
  obtain ⟨χ, hχ⟩ : ∃ χ : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ, χ = fun g => (epsPow k g)⁻¹ := ⟨_, rfl⟩
  have hO : IsFiniteSubextensionGroup M 𝒦.fixingSubgroup :=
    ⟨IntermediateField.fixingSubgroup_isOpen 𝒦, IntermediateField.fixingSubgroup_le hM.le⟩
  have hχc : PadicHodge.Crys 𝒦.fixingSubgroup
      (fun g => (Units.map (Matrix.scalar (Fin 1)).toMonoidHom (χ g)) : PadicHodge.LRep p 1) := by
    rw [hχ]; exact ArtinAllFieldsProofs.CyclotomicTwistNorm.char_crys _ (IntermediateField.fixingSubgroup_isOpen 𝒦) k
  have hχr : ∀ g ∈ 𝒦.fixingSubgroup, ‖(χ g : PadicHodge.Qp p) - 1‖ < 1 :=
    fun g hg => by rw [hχ]; exact ArtinAllFieldsProofs.CyclotomicTwistNorm.epsPow_inv_near g k (hK.mu g hg)
  suffices hT : ConnectsWithin M (twistL χ V) (twistL χ V') from (twist_rel M _ χ hO hχc hχr V V').2 hT
  have mχ : ∀ a b : PadicHodge.Γ p, χ (a * b) = χ a * χ b := by
    intro a b
    simp only [hχ, epsPow, map_mul, mul_pow, mul_inv]
  have mT : ∀ (U : PadicHodge.LRep p C.N), (∀ a ∈ 𝒦.fixingSubgroup, ∀ b ∈ 𝒦.fixingSubgroup, U (a * b) = U a * U b) →
      ∀ a ∈ 𝒦.fixingSubgroup, ∀ b ∈ 𝒦.fixingSubgroup, twistL χ U (a * b) = twistL χ U a * twistL χ U b := by
    intro U hU a ha b hb
    have hc : Commute (Units.map (Matrix.scalar (Fin C.N)).toMonoidHom (χ b)) (U a) :=
      Units.ext (Matrix.scalar_commute _ (fun r => Commute.all _ r) _)
    simp only [twistL, mχ, map_mul, hU a ha b hb]
    rw [mul_assoc, ← mul_assoc _ (U a), hc.eq]
    simp only [mul_assoc]
  have cT₀ : ∀ U : PadicHodge.LRep p C.N, Unbroken C w 𝒦 U → PadicHodge.Crys 𝒦.fixingSubgroup (twistL χ U) := by
    intro U hU; rw [hχ]; exact ArtinAllFieldsProofs.CyclotomicTwistNorm.twist_crys _ U k hU.crys.1
  have rT : ∀ (U : PadicHodge.LRep p C.N), Unbroken C w 𝒦 U → ResLiftQ 𝒦 U → ResLiftQ 𝒦 (twistL χ U) := fun U hU rU =>
    ⟨ArtinAllFieldsProofs.CyclotomicTwistNorm.cont_of_crys (cT₀ U hU),
      fun g hg i j => ArtinAllFieldsProofs.CyclotomicTwistNorm.scalar_mul_res _ (hχr g hg) _ (rU.2 g hg) i j⟩
  obtain ⟨E₀, fd₀, hE₀⟩ := entriesFin 𝒦 (twistL χ V) (rT V hV rV) (mT V mV)
  obtain ⟨E₁, fd₁, hE₁⟩ := entriesFin 𝒦 (twistL χ V') (rT V' hV' rV') (mT V' mV')
  have := fd₀
  have := fd₁
  obtain ⟨B', hBM, -, -, hBK, -, E, hE01, fdE, ϖ, hE⟩ := coefEx B (E₀ ⊔ E₁)
  have := fdE
  have hsub : B'.𝒦.fixingSubgroup ≤ 𝒦.fixingSubgroup := IntermediateField.fixingSubgroup_le hBK
  have unbr' : ∀ U : PadicHodge.LRep p C.N, Unbroken C w 𝒦 U → Unbroken C w B'.𝒦 U := fun U hU =>
    unbroken_mono C w 𝒦 B'.𝒦 hBK inferInstance U hU
  have cT : ∀ U : PadicHodge.LRep p C.N, Unbroken C w 𝒦 U → PadicHodge.Crys B'.𝒦.fixingSubgroup (twistL χ U) := fun U hU =>
    ArtinAllFieldsProofs.CyclotomicTwistNorm.crys_restr (IntermediateField.fixingSubgroup_isOpen B'.𝒦) hsub _ (cT₀ U hU)
  have rT' : ∀ U : PadicHodge.LRep p C.N, Unbroken C w 𝒦 U → ResLiftQ 𝒦 U → ResLiftQ B'.𝒦 (twistL χ U) := fun U hU rU =>
    ⟨ArtinAllFieldsProofs.CyclotomicTwistNorm.cont_of_crys (cT U hU), fun g hg => (rT U hU rU).2 g (hsub hg)⟩
  have eV : ∀ g ∈ B'.𝒦.fixingSubgroup, ∀ i j, ((twistL χ V) g : Matrix (Fin C.N) (Fin C.N) (PadicHodge.Qp p)) i j ∈ E :=
    fun g hg i j => hE01 (le_sup_left (a := E₀) (hE₀ g (hsub hg) i j))
  have eV' : ∀ g ∈ B'.𝒦.fixingSubgroup, ∀ i j, ((twistL χ V') g : Matrix (Fin C.N) (Fin C.N) (PadicHodge.Qp p)) i j ∈ E :=
    fun g hg i j => hE01 (le_sup_right (b := E₁) (hE₁ g (hsub hg) i j))
  obtain ⟨X, hX, hcl⟩ := stepKEx B' ϖ hE
  obtain ⟨N, st, hwt, hmono, hanti⟩ : ∃ (N : ℕ) (st : Fin N → SgK B'.𝒦 E × ℕ),
      (∀ (γ : PadicHodge.Γ p) (τ : SgK B'.𝒦 E), (∀ b : B'.𝒦, γ (b : PadicHodge.Qp p) = (τ b : PadicHodge.Qp p)) →
        (Finset.univ.val.map (hodge C w γ)).map (· + (k : ℤ)) =
          Finset.univ.val.map fun l => ((lamOfK C.N st τ l : ℕ) : ℤ)) ∧
      (∀ i j, i < j → (st i).1 = (st j).1 → (st j).2 ≤ (st i).2) ∧
      (∀ τ, StrictAnti fun l : Fin C.N => lamOfK C.N st τ l) := by
    have hr : C.B.j C.B.root ∈ B'.𝒦 := hBK hV.root
    let wt : SgK B'.𝒦 E → Fin C.N → ℕ := fun τ i =>
      if i.val = 0 then (if ((τ ⟨_, hr⟩ : E) : PadicHodge.Qp p) = C.B.j C.B.root then 0 else w) else C.κ * i.val + w
    have wmono : ∀ τ, Monotone (wt τ) := by
      intro τ i i' h
      rw [Fin.le_def] at h
      simp only [wt]
      split_ifs <;> first | omega | (have := Nat.mul_le_mul_left C.κ h; omega)
    obtain ⟨N, st, hcnt, hmono⟩ := ArtinAllFieldsProofs.CyclotomicTwistNorm.steps_exist C.N (C.κ * (C.N - 1) + w)
      (fun τ l => wt τ (Fin.rev l)) (fun τ l l' h => wmono τ (Fin.rev_le_rev.2 h)) (fun τ l => by
        simp only [wt]
        have h1 := (Fin.rev l).isLt
        have := Nat.mul_le_mul_left C.κ (Nat.le_sub_one_of_lt h1)
        split_ifs <;> omega)
    have hl : ∀ τ l, lamOfK C.N st τ l = wt τ (Fin.rev l) := fun τ l => hcnt τ l
    have wstrict : ∀ τ, StrictMono (wt τ) := by
      intro τ i i' h
      rw [Fin.lt_def] at h
      have hκ := C.κ_pos
      simp only [wt]
      split_ifs <;> first | omega | (have := Nat.mul_lt_mul_of_pos_left h hκ; omega)
    refine ⟨N, st, fun γ τ hγ => ?_, hmono, fun τ l l' h => ?_⟩
    swap
    · show lamOfK C.N st τ l' < lamOfK C.N st τ l
      rw [hl, hl]
      exact wstrict τ (Fin.rev_lt_rev.2 h)
    simp only [hl τ]
    rw [ArtinAllFieldsProofs.CyclotomicTwistNorm.map_rev (fun i => ((wt τ i : ℕ) : ℤ)), Multiset.map_map]
    congr 1
    funext i
    have hfix : γ (C.B.j C.B.root) = C.B.j C.B.root ↔ ((τ ⟨_, hr⟩ : E) : PadicHodge.Qp p) = C.B.j C.B.root := by
      rw [← hγ ⟨_, hr⟩]
    by_cases hi : (i : ℕ) = 0
    · simp only [Function.comp, hodge, ArtinAllFields.EF.Const.h, wt, k, hfix, Fin.ext_iff, Fin.val_zero, hi, if_true, true_and]
      split_ifs <;> push_cast <;> ring
    · simp only [Function.comp, hodge, ArtinAllFields.EF.Const.h, wt, k, hfix, Fin.ext_iff, Fin.val_zero, hi, if_false,
        false_and]
      push_cast
      ring
  have exists_place_above₆ : ∀ ψ : PadicHodge.SpecialFibreComponents E, ∃ τ, X.j τ = ψ := fun ψ => ArtinAllFieldsProofs.CyclotomicTwistNorm.fib_nonempty X ψ
  have hreg : ∀ ψ : PadicHodge.SpecialFibreComponents E, StrictAnti fun l : Fin C.N =>
      ∑ τ ∈ Finset.univ.filter (fun τ => X.j τ = ψ), lamOfK C.N st τ l := by
    intro ψ l l' h
    obtain ⟨τ, hτ⟩ := exists_place_above₆ ψ
    exact Finset.sum_lt_sum_of_nonempty ⟨τ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hτ⟩⟩
      fun τ _ => hanti τ h
  have hS : ∀ U : PadicHodge.LRep p C.N, Unbroken C w 𝒦 U → HasSteps B' (twistL χ U) st := by
    intro U hU γ τ hγ
    rw [← hwt γ τ hγ, hχ]
    exact ArtinAllFieldsProofs.CyclotomicTwistNorm.ht_restr_twist (IntermediateField.fixingSubgroup_isOpen B'.𝒦) hsub U hU.crys.1 k γ _
      (hU.crys.2 γ)
  have pt : ∀ U : PadicHodge.LRep p C.N, Unbroken C w 𝒦 U → ResLiftQ 𝒦 U → HasSteps B' (twistL χ U) st →
      (∀ g ∈ B'.𝒦.fixingSubgroup, ∀ i j, ((twistL χ U) g : Matrix (Fin C.N) (Fin C.N) (PadicHodge.Qp p)) i j ∈ E) →
      ∃ h : Fin (N + 1) → GL (Fin C.N) (PadicHodge.IntegersTensorAinf E), X.ExactPositionPoint st h ∧ IsAttachedToBreuilKisinPoint B'.M ϖ X st h (twistL χ U) ∧
        X.IsUnbrokenTuple st (X.red st h) := by
    intro U hU rU sU eU
    obtain ⟨𝒜, δ, H, hS, hd, hx, hDat, hRat, hAtt, ρV, hρV, hinv, Y, hY, hYg⟩ :=
      lemma8a B' (twistL χ U) (cT U hU) (rT' U hU rU) E ϖ hE eU X hX st sU
    obtain ⟨h, hP, hm⟩ := lemma8b B' ϖ hE X hX hcl st 𝒜 hmono hS hd hx Y hY (twistL χ U) ρV hρV hYg (rT' U hU rU)
    refine ⟨h, hP, ⟨E, fdE, le_refl E, δ, H, by rw [hm]; exact hDat, hRat, hAtt⟩, ?_⟩
    refine unbroken_red_of_point C w B' ϖ hE X hX st h hP U (unbr' U hU) k δ (by rw [hm]; exact hDat) ρV
      (fun g hg => (hρV g hg).trans ?_) hinv
    subst hχ
    rfl
  obtain ⟨h, hP, hA, hu⟩ := pt V hV rV (hS V hV) eV
  obtain ⟨h', hP', hA', hu'⟩ := pt V' hV' rV' (hS V' hV') eV'
  have dg : ∀ (h : Fin (N + 1) → GL (Fin C.N) (PadicHodge.IntegersTensorAinf E)), X.ExactPositionPoint st h → X.IsUnbrokenTuple st (X.red st h) →
      ∃ (wd : PadicHodge.SpecialFibreComponents E → Fin N → Equiv.Perm (Fin C.N)) (h₁ : Fin (N + 1) → GL (Fin C.N) (PadicHodge.IntegersTensorAinf E)) (ρ₁ : PadicHodge.LRep p C.N),
        X.ExactPositionPoint st h₁ ∧ (X.sf C.N st).IsDiagonalChain wd (X.red st h₁) ∧ (X.sf C.N st).Conn (X.red st h) (X.red st h₁) ∧
        X.IsUnbrokenTuple st (X.red st h₁) ∧ IsAttachedToBreuilKisinPoint B'.M ϖ X st h₁ ρ₁ := by
    intro h hP hu
    obtain ⟨wd, h₁, hP₁, hd₁, hc₁⟩ := exists_diagonal_point_connected B' ϖ hE X hX st h hP
    obtain ⟨δ, H, hDat, hRat⟩ := ptDat B' ϖ hE X hX st h₁ hP₁
    obtain ⟨⟨ρ₁, hρ₁⟩, -⟩ := exists_isAttachedWithin_and_connectsWithin B' ϖ hE (le_refl E) (lamOfK C.N st) δ H hRat
    exact ⟨wd, h₁, ρ₁, hP₁, hd₁, hc₁, unbroken_of_conn X st _ _ hP.2.1 hc₁ hu, E, fdE, le_refl E, δ, H, hDat, hRat, hρ₁⟩
  obtain ⟨wd, h₁, ρ₁, hP₁, hd₁, hc₁, hu₁, hA₁⟩ := dg h hP hu
  obtain ⟨wd', h₁', ρ₁', hP₁', hd₁', hc₁', hu₁', hA₁'⟩ := dg h' hP' hu'
  have r1 := connCls B' ϖ hE X hX st h h₁ hP hP₁ hc₁ _ _ hA hA₁
  have r2 := diagEnd B' ϖ hE X hX st h₁ h₁' hP₁ hP₁' wd wd' hd₁ hd₁' hreg hu₁ hu₁' ρ₁ ρ₁' hA₁ hA₁'
  have r3 := connCls B' ϖ hE X hX st h' h₁' hP' hP₁' hc₁' _ _ hA' hA₁'
  rw [hBM] at r1 r2 r3
  exact (r1.trans r2).trans (connectsWithin_symm M r3)

end ArtinAllFieldsProofs.PotentialDiagonalisability
