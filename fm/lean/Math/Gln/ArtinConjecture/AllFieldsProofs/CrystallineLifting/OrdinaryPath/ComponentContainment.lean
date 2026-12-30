import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.OrdinaryPath.LargerFields
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.AuxiliaryFields.TameExtension
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.TamePoints.PowerOfTwo
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.TamePoints.PointField
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.TamePoints.PointLift
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ResiduallyTrivialTowers
open ArtinAllFieldsProofs.CrystallinePath ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
open Polynomial
variable {p : ℕ} [Fact p.Prime]

theorem coefOK_of_resDeg_eq {C : Const p} {E : PField p} (hfd : FiniteDimensional ℚ_[p] E) (hK : UnramifiedQuadraticBase C ≤ E)
    (hr : resDeg E = resDeg (UnramifiedQuadraticBase C)) : ThetaMeasures.CrystallinePath.IsTotallyRamifiedCoefficientField₂ E := by
  refine ⟨hfd, (k0_le_iff C E).2 hK, fun x hx hn => ?_⟩
  have hne : {f | 0 < f ∧ ∃ s ∈ E.fixingSubgroup, HasDeg s f}.Nonempty := exists_hasDeg E
  obtain ⟨-, s, hs, hd⟩ := Nat.sInf_mem hne
  have hd' : HasDeg s (resDeg E) := hd
  rw [hr, resDeg_quadraticField_of_inert C] at hd'
  have := hd' x hn
  rwa [(IntermediateField.mem_fixingSubgroup_iff _ _).1 hs x hx] at this

theorem conj_conj {N : ℕ} {G : Type} (V : G → GL (Fin (N + 1)) (PadicAlgCl p)) (A B : GL (Fin (N + 1)) (PadicAlgCl p)) :
    Conj (fun g => (B⁻¹ * V g * B).val) (fun g => (A⁻¹ * V g * A).val) := by
  refine ⟨(B⁻¹ * A).val, Units.isUnit _, fun g => ?_⟩
  rw [← Units.val_mul, ← Units.val_mul]
  congr 1
  group

theorem conj_on_comp {C : Const p} {w : ℕ} {𝒦 : PField p} [FiniteDimensional ℚ_[p] 𝒦]
    {E : PField p} [FiniteDimensional ℚ_[p] E] {X : Dom E} {ρ : 𝒦.fixingSubgroup → Mat (2 * C.b) X}
    (hX : IsComp 𝒦 (hodge C w) X ρ) {U : PadicHodge.LRep p C.N} (hc : IsCrys 𝒦 (hodge C w) U)
    (hl : IsLiftQ (fun s : 𝒦.fixingSubgroup => (U s.1).val)) (hU : ∃ x : X.Pt, pt ρ x = fun s => (U s.1).val)
    (W : 𝒦.fixingSubgroup → Mat (2 * C.b) (PadicAlgCl p)) (hW : IsLiftQ W)
    (hWc : Conj W (fun s : 𝒦.fixingSubgroup => (U s.1).val)) : ∃ x : X.Pt, pt ρ x = W := by
  obtain ⟨E₁, hE₁, hcomp⟩ := comp_exists (p := p) C w 𝒦 U hc hl
  have hfd : FiniteDimensional ℚ_[p] (E ⊔ E₁ : PField p) := IntermediateField.finiteDimensional_sup E E₁
  obtain ⟨Y, ρY, hY, hconj⟩ := hcomp (E ⊔ E₁) le_sup_right hfd
  obtain ⟨y, hy⟩ := hconj _ hl ⟨1, isUnit_one, fun g => by simp⟩
  obtain ⟨x₀, hx₀⟩ := hU
  have hmax := hX.max (E ⊔ E₁) le_sup_left Y ρY hY.lift hY.crys ⟨y, x₀, by rw [hy, hx₀]⟩
  obtain ⟨yW, hyW⟩ := hconj W hW hWc
  obtain ⟨x, hx⟩ := hmax yW
  exact ⟨x, hx.symm.trans hyW⟩

theorem frobPoly_eq (C : Const p) (w : ℕ) (a : Fin C.N → PadicAlgCl p) :
    ThetaMeasures.CrystallinePath.frobPoly p C.h w a = X ^ C.N - ∑ i : Fin C.N, Polynomial.C (a i * (p : PadicAlgCl p) ^ (-Hsum C w (i.val + 1))) *
      X ^ (C.N - (i.val + 1)) := by
  unfold ThetaMeasures.CrystallinePath.frobPoly
  congr 1

theorem roots_eq_frobenius_roots_pow {C : Const p} {w : ℕ} {𝒦 Ka E'' : PField p} [FiniteDimensional ℚ_[p] 𝒦] (le : Ka ≤ 𝒦)
    {a : Fin C.N → PadicAlgCl p} {V : PadicHodge.LRep p C.N} (hV : ThetaMeasures.CrystallinePath.IsCompanionCrystallineRep Ka E'' C.h w a V)
    (Z : GL (Fin C.N) (PadicAlgCl p)) (β : Fin C.N → PadicAlgCl p)
    (hβ : ∏ i, (X - Polynomial.C (β i)) = X ^ C.N - ∑ i : Fin C.N,
      Polynomial.C (a i * (p : PadicAlgCl p) ^ (-Hsum C w (i.val + 1))) * X ^ (C.N - (i.val + 1)))
    (W : 𝒦.fixingSubgroup → Mat (2 * C.b) (PadicAlgCl p)) (hW : W = fun s => (Z⁻¹ * V s.1 * Z).val) :
    Roots 𝒦 W (fun i => β i ^ (resDeg 𝒦 / 2)) := by
  have hle : 𝒦.fixingSubgroup ≤ Ka.fixingSubgroup := IntermediateField.fixingSubgroup_antitone le
  obtain ⟨-, -, ⟨A₀, -, hA₀, hFm⟩, -⟩ := hV
  refine ⟨A₀ ^ (resDeg 𝒦 / 2), ?_, ?_⟩
  · have h1 := frobeniusMatrix_conj₂ Z (frobeniusMatrix_restrict₂ hle (hFm (resDeg 𝒦) (residueDegreeDvd_of_le hle (residueDegreeDvd_resDeg 𝒦))))
    refine PeriodModule.CrystallineRepresentationCongr.frobeniusMatrix_congr₃ (fun g hg => ?_) h1
    have hu : IsUnit (W ⟨g, hg⟩).det := by
      rw [hW]; exact (Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)
    unfold toL
    rw [dif_pos hg, dif_pos hu]
    apply Units.ext
    simp [hW]
  · have hc : A₀.charpoly = ((Finset.univ.val.map β).map fun r => X - Polynomial.C r).prod := by
      rw [hA₀, frobPoly_eq, ← hβ, Multiset.map_map, Finset.prod_eq_multiset_prod]
      rfl
    rw [charpoly_pow_of_roots A₀ _ hc, Multiset.map_map, Finset.prod_eq_multiset_prod]
    rfl

theorem mul_entries_mem {N : ℕ} (F : PField p) {A B : Matrix (Fin N) (Fin N) (PadicAlgCl p)}
    (hA : ∀ i j, A i j ∈ F) (hB : ∀ i j, B i j ∈ F) (i j : Fin N) : (A * B) i j ∈ F := by
  rw [Matrix.mul_apply]
  exact F.sum_mem fun k _ => F.mul_mem (hA i k) (hB k j)

theorem field_fd {C : Const p} {w : ℕ} {𝒦 Ka E'' : PField p} [FiniteDimensional ℚ_[p] 𝒦]
    {a : Fin C.N → PadicAlgCl p} {V : PadicHodge.LRep p C.N} (hV : ThetaMeasures.CrystallinePath.IsCompanionCrystallineRep Ka E'' C.h w a V)
    (hE : ThetaMeasures.CrystallinePath.IsTotallyRamifiedCoefficientField₂ E'') {Kc Kd : PField p} [FiniteDimensional ℚ_[p] Kc] (hak : Ka ≤ 𝒦)
    (hac : Ka ≤ Kc) (hd : Kd ≤ 𝒦)
    (htame : TameOver (2 * C.b) Kc Kd) {E : PField p} [FiniteDimensional ℚ_[p] E] {X : Dom E}
    {ρ : 𝒦.fixingSubgroup → Mat (2 * C.b) X} (hX : IsComp 𝒦 (hodge C w) X ρ) (Y : GL (Fin C.N) (PadicAlgCl p))
    (hY : ∃ x : X.Pt, pt ρ x = fun s => (Y⁻¹ * V s.1 * Y).val) :
    ∃ x : X.Pt, (∃ L : PField p, TwoPow (E ⊔ E'') L ∧ ∀ c, x.f c ∈ L) ∧
      ∃ Z : GL (Fin C.N) (PadicAlgCl p), pt ρ x = fun s => (Z⁻¹ * V s.1 * Z).val := by
  have hle : Kc.fixingSubgroup ≤ Ka.fixingSubgroup := IntermediateField.fixingSubgroup_antitone hac
  have hle𝒦 : 𝒦.fixingSubgroup ≤ Ka.fixingSubgroup := IntermediateField.fixingSubgroup_antitone hak
  obtain ⟨hent, ⟨⟨⟨-, hmul, hcont⟩, -⟩, -⟩, -, -⟩ := hV
  have hrep : PadicHodge.IsRepL Kc.fixingSubgroup V :=
    ⟨IntermediateField.fixingSubgroup_isOpen Kc, fun a ha b hb => hmul a (hle ha) b (hle hb),
      hcont.mono fun g hg => hle hg⟩
  obtain ⟨t, k, Z, ht, hZ, hlift⟩ := htame E'' V hE.1 hE.2.2 hrep (fun g hg => hent g (hle hg))
  have hW : IsLiftQ (fun s : 𝒦.fixingSubgroup => (Z⁻¹ * V s.1 * Z).val) :=
    isLiftQ_mono (V := fun g => Z⁻¹ * V g * Z) hlift hd
  obtain ⟨x₀, hx₀⟩ := hY
  have hval : ∀ s : 𝒦.fixingSubgroup, (toL (pt ρ x₀) s.1).val = pt ρ x₀ s :=
    fun s => ArtinAllFieldsProofs.CrystallinePath.val_pt_eq_map 𝒦 ρ hX.lift x₀ s
  have hUY : (fun s : 𝒦.fixingSubgroup => (toL (pt ρ x₀) s.1).val) = fun s => (Y⁻¹ * V s.1 * Y).val := by
    funext s
    rw [hval, hx₀]
  obtain ⟨x, hx⟩ := conj_on_comp hX (U := toL (pt ρ x₀)) (hX.crys x₀) (ArtinAllFieldsProofs.CrystallinePath.pt_liftQ 𝒦 ρ hX.lift x₀)
    ⟨x₀, funext fun s => (hval s).symm⟩ _ hW (by
      rw [hUY]
      exact conj_conj (fun s : 𝒦.fixingSubgroup => V s.1) Y Z)
  have hEE : FiniteDimensional ℚ_[p] (E ⊔ E'' : PField p) :=
    @IntermediateField.finiteDimensional_sup _ _ _ _ _ E E'' inferInstance hE.1
  have htw : TwoPow (E ⊔ E'') ((E ⊔ E'') ⊔ IntermediateField.adjoin ℚ_[p] {t}) :=
    ArtinAllFieldsProofs.CrystallinePath.twoPowerDegreeOfRoot (E ⊔ E'') t k hEE (le_sup_right (a := E) ht)
  have hF : E'' ⊔ IntermediateField.adjoin ℚ_[p] {t} ≤ (E ⊔ E'') ⊔ IntermediateField.adjoin ℚ_[p] {t} :=
    sup_le_sup_right le_sup_right _
  refine ⟨x, ⟨_, htw, ?_⟩, Z, hx⟩
  refine ArtinAllFieldsProofs.CrystallinePath.pt_field 𝒦 (hodge C w) X ρ hX x _ htw.2.1 (le_sup_left.trans htw.1) ?_
  intro s i j
  rw [hx]
  simp only [Units.val_mul]
  refine mul_entries_mem _ (mul_entries_mem _ (fun i j => hF (hZ i j).2) (fun i j => ?_)) (fun i j => hF (hZ i j).1) i j
  exact hF (le_sup_left (b := IntermediateField.adjoin ℚ_[p] {t}) (hent s.1 (hle𝒦 s.2) i j))

theorem exists_point_eq_conj_on_component {C : Const p} {w : ℕ} {𝒦 Ka E'' : PField p} [FiniteDimensional ℚ_[p] 𝒦]
    {a : Fin C.N → PadicAlgCl p} {V : PadicHodge.LRep p C.N} (hV : ThetaMeasures.CrystallinePath.IsCompanionCrystallineRep Ka E'' C.h w a V)
    (hE : ThetaMeasures.CrystallinePath.IsTotallyRamifiedCoefficientField₂ E'') {Kc Kd : PField p} (hac : Ka ≤ Kc) (hcd : Kc ≤ Kd) (hd : Kd ≤ 𝒦)
    (htame : TameOver (2 * C.b) Kc Kd) {E : PField p} [FiniteDimensional ℚ_[p] E] {X : Dom E}
    {ρ : 𝒦.fixingSubgroup → Mat (2 * C.b) X} (hX : IsComp 𝒦 (hodge C w) X ρ) (Y : GL (Fin C.N) (PadicAlgCl p))
    (hY : ∃ x : X.Pt, pt ρ x = fun s => (Y⁻¹ * V s.1 * Y).val) :
    ∃ x : X.Pt, (∃ L : PField p, TwoPow (E ⊔ E'') L ∧ ∀ c, x.f c ∈ L) ∧
      ∃ Z : GL (Fin C.N) (PadicAlgCl p), pt ρ x = fun s => (Z⁻¹ * V s.1 * Z).val := by
  have : FiniteDimensional ℚ_[p] Kc :=
    Module.Finite.of_injective (IntermediateField.inclusion (hcd.trans hd)).toLinearMap
      (IntermediateField.inclusion (hcd.trans hd)).injective
  exact field_fd hV hE (hac.trans (hcd.trans hd)) hac hd htame hX Y hY

theorem containsCompanionCrystallineReps_main {C : Const p} {w : ℕ} {𝒦 Ka Kb : PField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] Kb]
    (hab : Ka ≤ Kb) (hb : Kb ≤ 𝒦) {Kc : PField p} (hac : Ka ≤ Kc) (hcb : Kc ≤ Kb) (htame : TameOver (2 * C.b) Kc Kb)
    (Va : PField p → (Fin (2 * C.b + 1) → PadicAlgCl p) → PadicHodge.LRep p (2 * C.b + 1))
    (hVa : ∀ E a, ThetaMeasures.CrystallinePath.IsTotallyRamifiedCoefficientField₂ E → ThetaMeasures.CrystallinePath.IsDistinguishedParameter E a → ThetaMeasures.CrystallinePath.IsCompanionCrystallineRep Ka E C.h w a (Va E a))
    {k : ℕ} (E' : Fin k → PField p) (a' : Fin k → Fin (2 * C.b + 1) → PadicAlgCl p)
    (hconn : ∀ E a, ThetaMeasures.CrystallinePath.IsTotallyRamifiedCoefficientField₂ E → ThetaMeasures.CrystallinePath.IsDistinguishedParameter E a →
      ∃ (j : Fin k) (X X' : GL (Fin (2 * C.b + 1)) (PadicAlgCl p)),
      Connects Kb (hodge C w) (fun g => X⁻¹ * Va E a g * X) (fun g => X'⁻¹ * Va (E' j) (a' j) g * X'))
    (XX : Fin k → GL (Fin (2 * C.b + 1)) (PadicAlgCl p))
    {E : PField p} [FiniteDimensional ℚ_[p] E] {X : Dom E} {ρ : 𝒦.fixingSubgroup → Mat (2 * C.b) X}
    (hX : IsComp 𝒦 (hodge C w) X ρ)
    (hQX : ∀ j, ∃ x : X.Pt, pt ρ x = fun s => ((XX j)⁻¹ * Va (E' j) (a' j) s.1 * XX j).val)
    (hQc : ∀ j, IsCrys 𝒦 (hodge C w) (fun g => (XX j)⁻¹ * Va (E' j) (a' j) g * XX j) ∧
      IsLiftQ (fun s : 𝒦.fixingSubgroup => ((XX j)⁻¹ * Va (E' j) (a' j) s.1 * XX j).val)) :
    ContainsCompanionCrystallineReps C 𝒦 w ρ := by
  intro E'' a hfd hK0 hres hai hlast hlt β hβ
  have hE : ThetaMeasures.CrystallinePath.IsTotallyRamifiedCoefficientField₂ E'' := coefOK_of_resDeg_eq hfd hK0 hres
  have ha : ThetaMeasures.CrystallinePath.IsDistinguishedParameter E'' a := by
    refine ⟨hai, fun i hi => hlt i fun h => ?_, hlast⟩
    rw [h, Fin.val_last] at hi
    exact lt_irrefl _ hi
  obtain ⟨j, Y, Y', hc⟩ := hconn E'' a hE ha
  have hc𝒦 := connects_mono (p := p) C w Kb 𝒦 _ _ inferInstance inferInstance hb hc
  have hPX : ∃ x : X.Pt, pt ρ x = fun s => (Y'⁻¹ * Va (E' j) (a' j) s.1 * Y').val :=
    conj_on_comp hX (hQc j).1 (hQc j).2 (hQX j) _ (connects_right hc𝒦).2 (conj_conj _ _ _)
  have hVX : ∃ x : X.Pt, pt ρ x = fun s => (Y⁻¹ * Va E'' a s.1 * Y).val :=
    comp_connects (p := p) hX (connects_symm hc𝒦) hPX
  obtain ⟨x, hxf, Z, hZ⟩ := exists_point_eq_conj_on_component (hVa E'' a hE ha) hE hac hcb hb htame hX Y hVX
  exact ⟨x, hxf, roots_eq_frobenius_roots_pow (hab.trans hb) (hVa E'' a hE ha) Z β hβ _ hZ⟩

end ArtinAllFieldsProofs.ResiduallyTrivialTowers
