import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Specialise
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Traces
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Inertia
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.Countable
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Discs.FrameCocycle
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Isogenies.IsogenyGerm
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Isogenies.SecondOrderJets

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Varieties
open Matrix MumfordTateTateForms.LG ProP.Count

namespace Frames
variable {K₀ : IntermediateField ℚ ℂ} {n g l p : ℕ} [Fact l.Prime] [Fact p.Prime] {Φ : Raw K₀ n g}
  {Z : LevelRing.Lin n g} {c : Fin g → ℕ} {z w : Fin n → ℂ} {S : Set ℂ}

omit [Fact l.Prime] in
theorem fld_subset (hS : LevelRing.Std Φ Z c) (hF : Φ.Fam l) (hw : w ∈ Φ.T)
    (h : Set.range (Φ.y w) ⊆ algebraicOver S) : ↑(Φ.fld w) ⊆ algebraicOver S := by
  have := hS.fin
  let F := algebraicClosure (IntermediateField.adjoin ℚ S) ℂ
  have mem {x} : x ∈ F.restrictScalars ℚ ↔ x ∈ algebraicOver S := mem_algebraicClosure_iff
  have base : K₀ ≤ F.restrictScalars ℚ := fun x hx =>
    mem.2 (((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (⟨x, hx⟩ : K₀)).algHom K₀.val).tower_top _)
  obtain ⟨A, -, -, monic, -, root⟩ := hF.etale
  let f := (MvPolynomial.aeval (R := IntegersAwayFrom₂ K₀ Φ.b) (Φ.y w)).toRingHom.codRestrict F
    (LevelRing.Z.aeval_mem (F.restrictScalars ℚ) (fun r => base (mem_field_of_mem_localizedIntegers₂ r.2)) fun i => mem.2 (h ⟨i, rfl⟩))
  have ha : IsIntegral F (Φ.a w) := ⟨A.map f, monic.map f, (A.eval₂_map _ _ _).trans (root w hw)⟩
  have le : Φ.fld w ≤ F.restrictScalars ℚ := sup_le base <| IntermediateField.adjoin_le_iff.2 <|
    Set.insert_subset (mem.2 (isIntegral_trans (A := F) _ ha).isAlgebraic) fun _ hx => mem.2 (h hx)
  exact fun _ hx => mem.1 (le hx)

theorem deRham_mem (hS : LevelRing.Std Φ Z c) (hF : Φ.Fam l) (hw : w ∈ Φ.T)
    (h : Set.range (Φ.y w) ⊆ algebraicOver S) {φ} (hφ : LevelRing.Hom Φ w w φ) (i j) :
    LevelRing.dRm Φ w φ i j ∈ algebraicOver S := by
  have := Motives.countable_adjoin (Set.countable_range (Φ.y w))
  have : Countable (Mx g ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  obtain ⟨F, spec⟩ := endomorphismsSpecialise _ _ _ Φ Z c l hS hF w hw φ hφ
  refine Motives.isAlgebraic_of_countable_conjugates (T := Φ.fld w)
    ((Algebraic.countable _ ℂ).mono (fld_subset (S := Set.range (Φ.y w)) hS hF hw fun x hx =>
      isAlgebraic_algebraMap (⟨x, IntermediateField.subset_adjoin ℚ _ hx⟩ : IntermediateField.adjoin ℚ _)))
    (Set.countable_range fun φ => LevelRing.dRm Φ w φ i j) (fld_subset hS hF hw h) fun σ hσ => ?_
  obtain ⟨φ', -, k, -⟩ := spec ⊤ (σ.toRingHom.comp (Subring.subtype ⊤)) w hw (fun _ _ => trivial)
    (fun _ => trivial) fun G hG => ⟨trivial, hσ _ (LevelRing.Z.reg_fld Φ w hG)⟩
  exact ⟨φ', (k i j).2.symm⟩

theorem isUnit_frame (ι : ℂ ≃+* ℂ_[p]) (hS : LevelRing.Std Φ Z c) (hF : Φ.Fam l) (hz : z ∈ Φ.T)
    (good : Φ.Good (ι : ℂ →+* ℂ_[p]) z) (hw : InDisc Φ (ι : ℂ →+* ℂ_[p]) z w) :
    IsUnit (Comparison.frame Φ ι z z w) := by
  have pre := (LevelRing.preRow _ _ _ Φ Z c l hS hF).1
  have unit {x} (hx : Φ.Near (ι : ℂ →+* ℂ_[p]) z x) :=
    (LevelRing.C.frameMatrix_isSymplectic hF (fun y hy => (pre.dom.2.2 y hy).2) hz good hx).isUnit
  obtain ⟨γ, tr⟩ := (inDisc_iff_tr hS hF (isIntegralPoint_of_good hz good) hw.1).1 hw
  exact (((unit tr.2.1).mul (isUnit_nonsing_inv_iff.2 (unit LevelRing.C.near_self))).map
    ι.symm.toRingHom.mapMatrix).mul ((isUnit_iff_isUnit_det _).2 (LevelRing.P.per_unit pre hz))

theorem firstKind_mul (f M : Mx g ℂ) : firstKind (f * M) = firstKind f * M := rfl

theorem exists_firstKind_deRham (hS : LevelRing.Std Φ Z c) (hF : Φ.Fam l) (hw : w ∈ Φ.T) {φ : Mx g ℤ}
    {L : Mat g ℂ} (hL : periods (Z w) * φ.map (Int.cast : ℤ → ℂ) = L * periods (Z w)) :
    ∃ L' : Mat g ℂ, (∀ f, firstKind (LevelRing.dRm Φ w φ * f) = L' * firstKind f) ∧ L'.trace = L.trace := by
  obtain ⟨A, A0, hA⟩ := LevelRing.W.P_eq hF hS hw
  have top : firstKind (Φ.per w) = (2 * Real.pi * Complex.I : ℂ)⁻¹ • Φ.P w := by
    ext i j
    exact congrArg (_ * ·) (congrFun (Fin.addCases_left (motive := fun _ => Fin (g + g) → ℂ) i) j)
  have k : firstKind (Φ.per w) * φ.map (Int.cast : ℤ → ℂ) = A * L * A⁻¹ * firstKind (Φ.per w) := by
    simp only [top, hA, normalizedPeriods_eq_periods, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hL,
      nonsing_inv_mul_cancel_left _ _ A0.isUnit]
  refine ⟨A * L * A⁻¹, fun f => ?_, trace_conj ((isUnit_iff_isUnit_det _).2 A0.isUnit) L⟩
  rw [LevelRing.dRm, mul_assoc _ _ f, firstKind_mul, firstKind_mul, k, Matrix.mul_assoc, ← firstKind_mul,
    mul_nonsing_inv_cancel_left _ _ (LevelRing.P.per_unit (LevelRing.preRow _ _ _ Φ Z c l hS hF).1 hw)]

end Frames

theorem deRhamIsAlgebraic : DeRhamIsAlgebraic := fun _ _ _ _ _ _ _ _ hS hF _ hw _ hφ =>
  Frames.deRham_mem hS hF hw (fun x hx => isAlgebraic_algebraMap
    (⟨x, IntermediateField.subset_adjoin ℚ _ hx⟩ : IntermediateField.adjoin ℚ _)) hφ

theorem transportsAreFrames {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p])
    (berthelotOgus : Comparison.BerthelotOgus p) : TransportsAreFrames ι := by
  intro K₀ n g Φ r z Z τ e w S fibre slow alg hτ hw hV i hi
  obtain ⟨l, hl, hF⟩ := fibre.fam
  have := Fact.mk hl
  have hS := fibre.std
  have hz := fibre.integral
  obtain ⟨disc, k⟩ := hw i hi
  have h := isPeriodMatrix_fibre hS hz.mem
  have h' := isPeriodMatrix_fibre hS disc.1
  have odd : p ≠ 2 := fun p2 => hz.not_dvd (p2 ▸ dvd_of_mul_right_dvd hF.b_dvd.2.2)
  have unit := Frames.isUnit_frame ι hS hF hz.mem ⟨hz.not_dvd, hz.norm_y, hz.norm_d, slow⟩ disc
  refine ⟨unit, fun φ L hL => ?_⟩
  obtain ⟨φ', hφ⟩ := exists_isConjugateHom h h' h h' k k ⟨L, hL⟩
  obtain ⟨γ, hγ⟩ := exists_isTateMatrix p h h' k
  have comm := berthelotOgus K₀ n g Φ ι r z Z (τ ^ i) z (w i) γ φ φ' fibre slow ⟨hz.mem, by simp⟩ disc
    alg (isInertial_pow hτ i) hγ ⟨L, hL⟩ hφ.1 (hφ.tate odd h h' hγ hγ).symm
  obtain ⟨L₁, hL₁⟩ := hφ.1
  obtain ⟨L', hL', trace⟩ := Frames.exists_firstKind_deRham hS hF disc.1 hL₁
  beta_reduce
  rw [← Frames.firstKind_mul, comm, mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 unit)]
  exact ⟨Frames.deRham_mem hS hF disc.1 ((isVarietyOver_fibre_iff hS hF disc.1).1 (hV i hi))
    ((hom_iff_isHom hS hF disc.1 disc.1).2 hφ.1), L', hL' _,
    trace.trans (trace_conjugate hS hF hz.mem h' k hφ hL hL₁)⟩

end MainClauses.AnabelianReciprocity.ProP.Family.Varieties
