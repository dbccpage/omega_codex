import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Dictionary
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Inertia
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Isogenies.AlgebraicPoints
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.ClassicalPropertiesProofs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Varieties
open Matrix MumfordTateTateForms.LG ProP.Count

variable {K₀ : IntermediateField ℚ ℂ} {n g l p : ℕ} [Fact l.Prime] [Fact p.Prime] {Φ : Raw K₀ n g}
  {Z : LevelRing.Lin n g} {c : Fin g → ℕ} {z w : Fin n → ℂ} {γ : Mx g ℤ_[l]}

theorem isPeriodMatrix_fibre (hS : LevelRing.Std Φ Z c) (hz : z ∈ Φ.T) : IsPeriodMatrix (Z z) :=
  (hS.sieg z hz).1

omit [Fact l.Prime] in
theorem hom_iff_isHom (hS : LevelRing.Std Φ Z c) (hF : Φ.Fam l) (hz : z ∈ Φ.T) (hw : w ∈ Φ.T) {φ : Mx g ℤ} :
    LevelRing.Hom Φ z w φ ↔ IsHom (Z z) (Z w) φ := by
  obtain ⟨A, hA, eA⟩ := LevelRing.W.P_eq hF hS hz
  obtain ⟨B, hB, eB⟩ := LevelRing.W.P_eq hF hS hw
  rw [LevelRing.W.hom_iff, eA, eB, normalizedPeriods_eq_periods, normalizedPeriods_eq_periods]
  constructor
  · rintro ⟨L, h⟩
    refine ⟨B⁻¹ * L * A, ?_⟩
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← h, Matrix.mul_assoc B,
      nonsing_inv_mul_cancel_left _ _ hB.isUnit]
  · rintro ⟨L, h⟩
    refine ⟨B * L * A⁻¹, ?_⟩
    rw [Matrix.mul_assoc, h, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hA.isUnit,
      Matrix.mul_assoc]

theorem exists_torsion_eq (hS : LevelRing.Std Φ Z c) : ∃ β : Φ.ι ≃ Quarter g, ∀ z ∈ Φ.T, ∃ ν ≠ (0 : ℂ),
    ∀ N m i, Φ.Y N m i z = ν * torsionPoint (Z z) N m (β i) := by
  obtain ⟨β, h⟩ := hS.th
  refine ⟨β, fun z hz => (h z hz).imp fun ν k => ⟨k.1, fun N m i => ?_⟩⟩
  rw [torsionPoint, ← x0_eq_coord, ← k.2, Raw.Y]
  congr 1
  ext s
  simp [MumfordTateTateForms.rq, MumfordTateTateForms.rc]

theorem sends_iff_isTateMatrix (hS : LevelRing.Std Φ Z c) (hz : z ∈ Φ.T) (hw : w ∈ Φ.T) {σ : ℂ ≃+* ℂ} :
    Φ.Sends (fun F => σ (F z)) (· w) γ ↔ IsTateMatrix σ (Z z) (Z w) γ := by
  obtain ⟨β, h⟩ := exists_torsion_eq hS
  obtain ⟨ν, hν, e⟩ := h z hz
  obtain ⟨μ, hμ, e'⟩ := h w hw
  have hσ : σ ν ≠ 0 := (map_ne_zero σ).2 hν
  refine forall₄_congr fun a m m' _ => ?_
  simp only [e, e', map_mul, funext_iff, β.surjective.forall, Function.comp_apply, Pi.smul_apply,
    smul_eq_mul]
  constructor
  · rintro ⟨d, k⟩
    exact ⟨d * μ / σ ν, fun i => by field_simp; linear_combination k i⟩
  · rintro ⟨d, k⟩
    exact ⟨d * σ ν / μ, fun i => by rw [k]; field_simp⟩

def closedField (S : Set ℂ) : IntermediateField ℚ ℂ :=
  (algebraicClosure (IntermediateField.adjoin ℚ S) ℂ).restrictScalars ℚ

theorem mem_closedField {S : Set ℂ} {x : ℂ} : x ∈ closedField S ↔ x ∈ algebraicOver S :=
  mem_algebraicClosure_iff

theorem constants_le_closedField (hS : LevelRing.Std Φ Z c) (S : Set ℂ) : K₀ ≤ closedField S := fun u hu =>
  have := hS.fin
  mem_closedField.2
    (((Algebra.IsIntegral.isIntegral (R := ℚ) (⟨u, hu⟩ : K₀)).map K₀.val).isAlgebraic.tower_top _)

omit [Fact l.Prime] in
theorem fld_le_iff (hS : LevelRing.Std Φ Z c) (hF : Φ.Fam l) (hz : z ∈ Φ.T) {S : Set ℂ} :
    Φ.fld z ≤ closedField S ↔ Set.range (Φ.y z) ⊆ algebraicOver S := by
  rw [Raw.fld, sup_le_iff, IntermediateField.adjoin_le_iff, Set.insert_subset_iff]
  refine ⟨fun h x hx => mem_closedField.1 (h.2.2 hx), fun h =>
    ⟨constants_le_closedField hS S, ?_, fun x hx => mem_closedField.2 (h hx)⟩⟩
  obtain ⟨A, -, -, hA, -, e⟩ := hF.etale
  let E := algebraicClosure (IntermediateField.adjoin ℚ S) ℂ
  have hE (Q : MvPolynomial (Fin n) (IntegersAwayFrom₂ K₀ Φ.b)) : MvPolynomial.aeval (Φ.y z) Q ∈ E :=
    LevelRing.Z.aeval_mem (closedField S) (fun r => constants_le_closedField hS S (mem_field_of_mem_localizedIntegers₂ r.2))
      (fun i => mem_closedField.2 (h ⟨i, rfl⟩)) Q
  have ha : IsIntegral E (Φ.a z) := ⟨A.map ((MvPolynomial.aeval (Φ.y z)).toRingHom.codRestrict E hE),
    hA.map _, by rw [Polynomial.eval₂_map]; exact e z hz⟩
  exact mem_closedField.2 (isIntegral_trans (A := E) _ ha).isAlgebraic

theorem isVarietyOver_fibre_iff (hS : LevelRing.Std Φ Z c) (hF : Φ.Fam l) (hz : z ∈ Φ.T) {S : Set ℂ} :
    IsVarietyOver S (Z z) ↔ Set.range (Φ.y z) ⊆ algebraicOver S := by
  rw [← fld_le_iff hS hF hz, LevelRing.mem_of LevelRing.stk _ _ _ Φ Z c l hS hF z hz, sup_le_iff,
    IntermediateField.adjoin_le_iff, LevelRing.rat, thetaNull_eq_null]
  refine ⟨fun h => ⟨constants_le_closedField hS S, ?_⟩, fun h =>
    ⟨isPeriodMatrix_fibre hS hz, fun β β' => mem_closedField.1 (h.2 ⟨β, β', rfl⟩)⟩⟩
  rintro _ ⟨β, β', rfl⟩
  exact mem_closedField.2 (h.2 β β')

section disc
variable {ι : ℂ →+* ℂ_[p]}

theorem isIntegralPoint_of_good (hz : z ∈ Φ.T) (h : Φ.Good ι z) : IsIntegralPoint Φ ι z :=
  ⟨hz, h.1, h.2.1, h.2.2.1⟩

theorem isIntegralPoint_iff : IsIntegralPoint Φ ι z ↔ LevelRing.C.G0 Φ ι z :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

theorem inDisc_symm (hz : z ∈ Φ.T) (h : InDisc Φ ι z w) : InDisc Φ ι w z :=
  ⟨hz, fun f hf => by simpa only [map_sub, norm_sub_rev] using h.2 f hf⟩

theorem inDisc_iff_cl (hz : IsIntegralPoint Φ ι z) : InDisc Φ ι z w ↔ LevelRing.C.MemDiscOf Φ K₀ ι w z := by
  have hb := LevelRing.brgRow _ _ _ Φ fun h => hz.not_dvd (h ▸ dvd_zero p)
  refine and_congr_right fun hw => ⟨fun h G hG => ?_, fun h f hf => ?_⟩
  · obtain ⟨f, hf, e⟩ := (hb _).1 hG
    rw [e ⟨w, hw⟩, e ⟨z, hz.mem⟩, ← map_sub]
    exact h f hf
  · rw [map_sub]
    exact h f ((hb _).2 ⟨f, hf, fun _ => rfl⟩)

theorem isIntegralPoint_of_inDisc (hz : IsIntegralPoint Φ ι z) (h : InDisc Φ ι z w) :
    IsIntegralPoint Φ ι w :=
  isIntegralPoint_iff.2 (((inDisc_iff_cl hz).1 h).g0 (isIntegralPoint_iff.1 hz))

theorem inDisc_iff_tr (hS : LevelRing.Std Φ Z c) (hF : Φ.Fam l) (hz : IsIntegralPoint Φ ι z)
    (hw : w ∈ Φ.T) : InDisc Φ ι z w ↔ ∃ γ : Mx g ℤ_[l], LevelRing.Tr Φ ι z w γ := by
  have std : MumfordTateTateForms.LG.Std Φ K₀ l := ⟨hF, le_rfl, hS.fin⟩
  have h0 := isIntegralPoint_iff.1 hz
  rw [inDisc_iff_cl hz]
  refine ⟨fun h => LevelRing.C.tr_of_cl std (h.g0 h0) (h.symm hz.mem), fun ⟨γ, t⟩ => ?_⟩
  exact (LevelRing.C.cl_of_tr std (h0.near hw fun i => (norm_sub_rev _ _).trans_lt (t.2.1 i)) t).symm hw

theorem val_of_inDisc (hS : LevelRing.Std Φ Z c) (hF : Φ.Fam l) (hz : IsIntegralPoint Φ ι z)
    (h : InDisc Φ ι z w) {f : Fn n} (hf : f ∈ Φ.Reg) : Φ.val ι z (ι ∘ Φ.y w) f = ι (f w) := by
  have std : MumfordTateTateForms.LG.Std Φ K₀ l := ⟨hF, le_rfl, hS.fin⟩
  have k := (inDisc_iff_cl hz).1 h
  rw [LevelRing.C.same_val std (k.g0 (isIntegralPoint_iff.1 hz)) (k.symm hz.mem) LevelRing.C.near_self f
    ((LevelRing.brgRow _ _ _ Φ hF.b_dvd.2.1 _).2 ⟨f, hf, fun _ => rfl⟩), LevelRing.C.val_self std h.1]

variable (p) in
theorem exists_residueMap :
    ∃ (F : Type) (_ : Field F) (ρ : LevelRing.C.ball p →+* F), ∀ x, ρ x = 0 ↔ ‖x.1‖ < 1 := by
  let I : Ideal (LevelRing.C.ball p) :=
    { carrier := {x | ‖x.1‖ < 1}
      add_mem' a b := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a b)
      zero_mem' := by simp
      smul_mem' a x h := (norm_mul_le a.1 x.1).trans_lt
        ((mul_le_of_le_one_left (norm_nonneg _) a.2).trans_lt h) }
  have hI (x) : x ∈ I ↔ ‖x.1‖ < 1 := Iff.rfl
  have : I.IsPrime := ⟨I.ne_top_iff_one.2 (by simp [hI]), fun {x y} h => by
    simp only [hI, Subring.coe_mul, norm_mul] at h ⊢
    contrapose! h
    exact one_le_mul_of_one_le_of_one_le h.1 h.2⟩
  exact ⟨I.ResidueField, inferInstance, algebraMap _ _, fun x => I.algebraMap_residueField_eq_zero⟩

theorem torsion_apart (hS : LevelRing.Std Φ Z c) (hF : Φ.Fam l) (hz : IsIntegralPoint Φ ι z) (a : ℕ) :
    (∀ m, (∀ i, ‖ι (Φ.Y (l ^ a) m i z)‖ ≤ 1) ∧ ∃ i, ‖ι (Φ.Y (l ^ a) m i z)‖ = 1) ∧
      ∀ m m' d, (∀ i, ‖ι (Φ.Y (l ^ a) m i z) - d * ι (Φ.Y (l ^ a) m' i z)‖ < 1) →
        ∀ s, (m s : ZMod (l ^ a)) = m' s := by
  have std : MumfordTateTateForms.LG.Std Φ K₀ l := ⟨hF, le_rfl, hS.fin⟩
  obtain ⟨X, -⟩ := tow_gen std a
  obtain ⟨F, _, ρ, hρ⟩ := exists_residueMap p
  let ψ : X.S →+* LevelRing.C.ball p :=
    ((ι.comp (Pi.evalRingHom (fun _ : Φ.T => ℂ) ⟨z, hz.mem⟩)).comp X.S.subtype).codRestrict _
      fun f => (isIntegralPoint_iff.1 hz).int std (X.int _ f.2)
  have e (m i) : ι (Φ.Y (l ^ a) m i z) = (ψ ⟨_, X.fibreDerivative_mem m i 0⟩).1 :=
    congrArg ι (congrFun (thetaJet_zero m i) ⟨z, hz.mem⟩).symm
  have sep := (X.sep F (ρ.comp ψ)).2.2
  have unit (m) : ∃ i, ‖(ψ ⟨_, X.fibreDerivative_mem m i 0⟩).1‖ = 1 :=
    (sep m).1.imp fun i h => le_antisymm (ψ _).2 (not_lt.1 ((hρ _).not.1 h))
  simp only [e]
  refine ⟨fun m => ⟨fun i => (ψ _).2, unit m⟩, fun m m' d h => ?_⟩
  obtain ⟨i, hi⟩ := unit m'
  have hd := LevelRing.C.le_of_near ((norm_sub_rev _ _).trans_lt (h i)) (ψ _).2
  rw [norm_mul, hi, mul_one] at hd
  let d' : LevelRing.C.ball p := ⟨d, hd⟩
  refine (sep m).2 m' (ρ d') fun i => ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, ← map_mul, ← sub_eq_zero, ← map_sub, hρ]
  exact h i

theorem sameReduction_torsionPoint_iff (hS : LevelRing.Std Φ Z c) (hF : Φ.Fam l) (hz : IsIntegralPoint Φ ι z)
    (hw : w ∈ Φ.T) {a : ℕ} {m m'} :
    SameReduction ι (torsionPoint (Z z) (l ^ a) m) (torsionPoint (Z w) (l ^ a) m') ↔
      ∃ d, ∀ i, ‖ι (Φ.Y (l ^ a) m i z) - ι d * ι (Φ.Y (l ^ a) m' i w)‖ < 1 := by
  obtain ⟨β, h⟩ := exists_torsion_eq hS
  obtain ⟨ν, hν, e⟩ := h z hz.mem
  obtain ⟨μ, hμ, e'⟩ := h w hw
  obtain ⟨le, i, hi⟩ := (torsion_apart hS hF hz a).1 m
  simp only [e] at le hi
  have one : ‖ι ∘ (ν • torsionPoint (Z z) (l ^ a) m)‖ = 1 :=
    le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 (β.surjective.forall.2 le))
      (hi.ge.trans (norm_le_pi_norm (ι ∘ (ν • torsionPoint (Z z) (l ^ a) m)) (β i)))
  rw [← sameReduction_smul_iff hν hμ, SameReduction, one]
  simp only [pi_norm_lt_iff one_pos, β.surjective.forall, e, e', Function.comp_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, map_sub, map_mul]

theorem tr_iff_isSpecialisationMatrix (hS : LevelRing.Std Φ Z c) (hF : Φ.Fam l)
    (hz : IsIntegralPoint Φ ι z) (h : InDisc Φ ι z w) :
    LevelRing.Tr Φ ι z w γ ↔ IsSpecialisationMatrix ι (Z z) (Z w) γ := by
  have std : MumfordTateTateForms.LG.Std Φ K₀ l := ⟨hF, le_rfl, hS.fin⟩
  have hw := isIntegralPoint_of_inDisc hz h
  have key {δ : Mx g ℤ_[l]} (t : LevelRing.Tr Φ ι z w δ) : IsSpecialisationMatrix ι (Z z) (Z w) δ := by
    intro a m m' hm
    obtain ⟨k, hk⟩ := (LevelRing.C.towerPointData_of_transition std (isIntegralPoint_iff.1 hw) t LevelRing.C.near_self).root a m m' hm
    rw [LevelRing.C.val_self std h.1] at hk
    obtain ⟨X, -⟩ := tow_gen std a
    obtain ⟨ψ, hψ⟩ := LevelRing.C.exists_evalHom_tower std X (isIntegralPoint_iff.1 hz) t.2.1
    refine (sameReduction_torsionPoint_iff hS hF hz h.1).2 ⟨LevelRing.C.zt n (l ^ a) w ^ k, fun i => ?_⟩
    obtain ⟨e, near, -⟩ := hψ ⟨_, X.fibreDerivative_mem m i 0⟩
    rw [e, val_Y hF ι hz.mem, hk, norm_sub_rev] at near
    simpa only [thetaJet_zero, map_pow] using near
  refine ⟨key, fun k => ?_⟩
  obtain ⟨δ, t⟩ := (inDisc_iff_tr hS hF hz h.1).1 h
  refine (LevelRing.C.padicMatrix_ext_of_mod fun a m m' hm => ?_ : δ = γ) ▸ t
  obtain ⟨m'', hm'⟩ := LevelRing.C.exists_isMulVecModPow a γ m
  obtain ⟨d, hd⟩ := (sameReduction_torsionPoint_iff hS hF hw h.1).1
    (sameReduction_trans (sameReduction_symm (key t a m m' hm)) (k a m m'' hm'))
  exact (funext ((torsion_apart hS hF hw a).2 _ _ _ hd)).trans hm'

end disc

theorem exists_inDisc (ι : ℂ ≃+* ℂ_[p]) (hS : LevelRing.Std Φ Z c) (hF : Φ.Fam l)
    (hz : IsIntegralPoint Φ ι.toRingHom z) {x} (hx : Φ.Near ι.toRingHom z x) :
    ∃ w, InDisc Φ ι.toRingHom z w ∧ ι ∘ Φ.y w = x :=
  (LevelRing.W.point ⟨hF, le_rfl, hS.fin⟩ hS ι (isIntegralPoint_iff.1 hz) hx).imp fun _ h =>
    ⟨(inDisc_iff_cl hz).2 h.1, h.2.symm⟩

end MainClauses.AnabelianReciprocity.ProP.Family.Varieties
