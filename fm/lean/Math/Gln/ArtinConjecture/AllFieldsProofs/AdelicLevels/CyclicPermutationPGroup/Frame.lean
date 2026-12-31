import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroups.IntegralForms
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.AscentDescent
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.CoreHypotheses
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.CyclicPermutationPGroup.CommonEigenvectors
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CyclicPermutationEigenvector
open NumberField IsDedekindDomain
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open UnitaryBaseChange
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

section
variable {k : Type} [Field k] [NumberField k] [IsCMField k] {n : ℕ}

def ofM (M : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) k) : MatrixAlgebraWithInvolution₂ n k := M

def RationalPointLocalMatrix (w : Pl k) : UnitarySubgroupOfUnits (MatrixAlgebraWithInvolution₂ n k) →* AutomorphicComparison.GLv (Fin (2 * n + 1)) w :=
  (MatrixAlgebraFrames.localUnitsEquivGL n w).toMulEquiv.toMonoidHom.comp ((prW w).comp ((UnitarySubgroupOfUnits (FiniteAdelicAlgebra k (MatrixAlgebraWithInvolution₂ n k))).subtype.comp rationalUnitaryInclusion))

theorem Rw_val (w : Pl k) (γ : UnitarySubgroupOfUnits (MatrixAlgebraWithInvolution₂ n k)) :
    (RationalPointLocalMatrix w γ).val = Matrix.reindex (UnitaryLift.ixE n) (UnitaryLift.ixE n) (γ.1.1.m.map (algebraMap k (Fv k w))) := by
  show (MatrixAlgebraFrames.localUnitsEquivGL n w (prW w (rationalUnitaryInclusion γ).1)).val = _
  rw [MatrixAlgebraFrames.localUnitsEquivGL_prW_val]
  congr 1
  show ((MatrixAlgebraFrames.TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ k)) ((1 : AutomorphicRepresentationsGL.FiniteAdeles₄ k) ⊗ₜ[k] γ.1.1)).map (AutomorphicRepresentationsGL.ev w) = _
  rw [MatrixAlgebraFrames.tensorMatrixAlgEquiv_tmul₂, one_smul, Matrix.map_map]
  rfl

def tau (n : ℕ) : UnitaryLift.OddUnitaryIndex n ≃ UnitaryLift.OddUnitaryIndex n := Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)

theorem formPermutationMatrix_apply (A : Type) [CommRing A] (i j : UnitaryLift.OddUnitaryIndex n) : UnitaryLift.OddFormMatrix n A i j = if j = tau n i then 1 else 0 := by
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
    simp [UnitaryLift.OddFormMatrix, UnitaryLift.EvenFormMatrix, tau, Matrix.one_apply, eq_comm]

theorem SG_mul_mul_SG_apply (A : Type) [CommRing A] (Y : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) A) (i j : UnitaryLift.OddUnitaryIndex n) :
    (UnitaryLift.OddFormMatrix n A * Y * UnitaryLift.OddFormMatrix n A) i j = Y (tau n i) (tau n j) := by
  have h : ∀ x, (j = tau n x) ↔ x = tau n j := by
    intro x
    have : ∀ y, tau n (tau n y) = y := by rintro ((y | y) | y) <;> rfl
    constructor <;> rintro rfl <;> rw [this]
  simp [Matrix.mul_apply, formPermutationMatrix_apply, h]

variable (unr : UnitaryLift.Unr k) (so : SimpleTraceFormula.Soft k (2 * n + 1))

theorem gl_conj (w : Pl k) (hw : w ∉ (DefiniteFrameBoxes.conjTransposeFrame n unr so).SB) (y : (LocalisedAlgebra (MatrixAlgebraWithInvolution₂ n k) w)ˣ) :
    (DefiniteFrameBoxes.conjTransposeFrame n unr so).gl hw y = DefiniteFrameBoxes.gw n unr w * MatrixAlgebraFrames.localUnitsEquivGL n w y * (DefiniteFrameBoxes.gw n unr w)⁻¹ :=
  DefiniteFrameBoxes.gl_eq unr w y

theorem gl_conjPlace_apply (w : Pl k) (hw : w ∉ (DefiniteFrameBoxes.conjTransposeFrame n unr so).SB) (hu : cP w ∉ (DefiniteFrameBoxes.conjTransposeFrame n unr so).SB)
    (h : FiniteAdelicUnitaryGroup₃ k (MatrixAlgebraWithInvolution₂ n k)) (i j : Fin (2 * n + 1)) :
    ((DefiniteFrameBoxes.conjTransposeFrame n unr so).gl hu (prW (cP w) (h⁻¹).1)).val i j =
      UnitaryLift.cL rfl (((DefiniteFrameBoxes.conjTransposeFrame n unr so).gl hw (prW w h.1)).val
        (UnitaryLift.ixE n (tau n ((UnitaryLift.ixE n).symm j))) (UnitaryLift.ixE n (tau n ((UnitaryLift.ixE n).symm i)))) := by
  let v : UnitaryLift.V k := ⟨{w, AutomorphyLiftingStatement.conjPlace k w}, w, rfl⟩
  let wv : UnitaryLift.Ov v := ⟨w, by simp [v]⟩
  let uv : UnitaryLift.Ov v := ⟨cP w, by simp [v]⟩
  have hi : (h⁻¹).1 = star h.1 := by
    rw [Subgroup.coe_inv]
    exact inv_eq_of_mul_eq_one_left h.2
  have e1 := DefiniteFrameBoxes.reindex_changeOfBasisProjection_map unr v uv (h⁻¹).1
  have e2 := DefiniteFrameBoxes.reindex_changeOfBasisProjection_map unr v wv h.1
  have e3 : ((DefiniteFrameBoxes.prD n unr v) (h⁻¹).1).val.m =
      UnitaryLift.OddFormMatrix n (UnitaryLift.SemilocalCompletion v) * ((DefiniteFrameBoxes.prD n unr v) h.1).val.m.conjTranspose * UnitaryLift.OddFormMatrix n (UnitaryLift.SemilocalCompletion v) := by
    rw [hi, DefiniteFrameBoxes.changeOfBasisProjection_val, DefiniteFrameBoxes.localProjection_star, DefiniteFrameBoxes.changeOfBasisProjection_val, DefiniteFrameBoxes.conj_star]
  show (DefiniteFrameBoxes.ψD n unr (cP w)) (prW (cP w) (h⁻¹).1).val i j = UnitaryLift.cL rfl ((DefiniteFrameBoxes.ψD n unr w) (prW w h.1).val _ _)
  rw [← e1, ← e2, e3]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply, Equiv.symm_apply_apply, SG_mul_mul_SG_apply,
    Matrix.conjTranspose_apply]
  exact UnitaryLift.semilocalEval_star_of_conjPlace_eq (w := wv) (u := uv) rfl _

omit [IsCMField k] in
theorem finite_over {p : ℕ} (hp : (p : 𝓞 k) ≠ 0) : {w : Pl k | (p : 𝓞 k) ∈ w.asIdeal}.Finite := by
  refine (Ideal.finite_factors (I := Ideal.span {(p : 𝓞 k)}) (by simpa using hp)).subset fun w hw => ?_
  exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hw)

theorem natCast_mem_conjPlace_asIdeal_iff {p : ℕ} (w : Pl k) : (p : 𝓞 k) ∈ (cP w).asIdeal ↔ (p : 𝓞 k) ∈ w.asIdeal := by
  simp [AutomorphyLiftingStatement.conjPlace, HeightOneSpectrum.comap]

include unr so in
theorem exists_g0 {p : ℕ} (hp : (p : 𝓞 k) ≠ 0) (hsp : ∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → cP w ≠ w)
    (X : ∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → (LocalisedAlgebra (MatrixAlgebraWithInvolution₂ n k) w)ˣ) :
    ∃ g : FiniteAdelicUnitaryGroup₃ k (MatrixAlgebraWithInvolution₂ n k), (∀ w : Pl k, (p : 𝓞 k) ∉ w.asIdeal → prW w g.1 = 1) ∧
      ∀ (w : Pl k) (hw : (p : 𝓞 k) ∈ w.asIdeal), WellOrderingRel w (cP w) → prW w g.1 = X w hw := by
  let Z := DefiniteFrameBoxes.conjTransposeFrame n unr so
  let y : ∀ w : Pl k, (LocalisedAlgebra (MatrixAlgebraWithInvolution₂ n k) w)ˣ := fun w =>
    if hw : (p : 𝓞 k) ∈ w.asIdeal ∧ WellOrderingRel w (cP w) then X w hw.1 else 1
  have hy : ∀ᶠ w in Filter.cofinite, y w ∈ Z.K w := by
    rw [Filter.eventually_cofinite]
    refine (finite_over hp).subset fun w hw => ?_
    by_contra h
    apply hw
    show y w ∈ Z.K w
    rw [show y w = 1 from dif_neg fun e => h e.1]
    exact one_mem _
  obtain ⟨x, hx⟩ := Z.glue y hy
  have hs : ∀ u, y u = 1 → prW (cP u) (star x) = 1 := by
    intro u hu
    rw [Z.star_loc u x 1 (by rw [hx, hu, map_one]), star_one, map_one]
  have hor : ∀ u, y u = 1 ∨ prW u (star x) = 1 := by
    intro u
    by_cases hu : (p : 𝓞 k) ∈ u.asIdeal ∧ WellOrderingRel u (cP u)
    · refine Or.inr ?_
      have h1 : y (cP u) = 1 := dif_neg fun e => by
        have := e.2
        rw [UnitaryLift.conjPlace_conjPlace₆] at this
        exact asymm hu.2 this
      have := hs (cP u) h1
      rwa [UnitaryLift.conjPlace_conjPlace₆] at this
    · exact Or.inl (dif_neg hu)
  have hc : x * star x = star x * x := by
    refine Z.ext _ _ fun u => ?_
    rw [map_mul, map_mul]
    rcases hor u with h | h
    · rw [hx, h, one_mul, mul_one]
    · rw [h, one_mul, mul_one]
  refine ⟨⟨x * (star x)⁻¹, ?_⟩, ?_, ?_⟩
  · show star (x * (star x)⁻¹) * (x * (star x)⁻¹) = 1
    rw [star_mul, star_inv, star_star, mul_assoc, ← mul_assoc (star x) x, ← hc, mul_assoc, mul_inv_cancel, mul_one,
      inv_mul_cancel]
  · intro w hw
    have h1 : y w = 1 := dif_neg fun e => hw e.1
    have h2 : y (cP w) = 1 := dif_neg fun e => hw ((natCast_mem_conjPlace_asIdeal_iff w).1 e.1)
    have := hs (cP w) h2
    rw [UnitaryLift.conjPlace_conjPlace₆] at this
    rw [map_mul, map_inv, hx, h1, this, inv_one, mul_one]
  · intro w hw hr
    have h1 : y (cP w) = 1 := dif_neg fun e => by
      have := e.2
      rw [UnitaryLift.conjPlace_conjPlace₆] at this
      exact asymm hr this
    have h2 := hs (cP w) h1
    rw [UnitaryLift.conjPlace_conjPlace₆] at h2
    rw [map_mul, map_inv, hx, h2, inv_one, mul_one]
    exact dif_pos ⟨hw, hr⟩

variable {p m : ℕ} [Fact p.Prime]

def TranslationUnitaryPoint (b : k) (hb : star b * b * (p : k) = 1) (e : CyclicBlockIndex p m ≃ UnitaryLift.OddUnitaryIndex n) :
    Multiplicative (Fin m → ZMod p) →* UnitarySubgroupOfUnits (MatrixAlgebraWithInvolution₂ n k) :=
  let f : Multiplicative (Fin m → ZMod p) →* MatrixAlgebraWithInvolution₂ n k :=
    { toFun := fun t => ofM (Matrix.reindex e e (CyclicShiftBlockMatrix b t.toAdd))
      map_one' := by
        show Matrix.reindex e e (CyclicShiftBlockMatrix b (0 : Fin m → ZMod p)) = (1 : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) k)
        rw [translationMatrix_zero]; simp
      map_mul' := fun s t => by
        show Matrix.reindex e e (CyclicShiftBlockMatrix b (s.toAdd + t.toAdd)) =
          (Matrix.reindex e e (CyclicShiftBlockMatrix b s.toAdd) * Matrix.reindex e e (CyclicShiftBlockMatrix b t.toAdd) : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) k)
        rw [← translationMatrix_mul₂ b hb, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
          Matrix.submatrix_mul_equiv] }
  f.toHomUnits.codRestrict (UnitarySubgroupOfUnits (MatrixAlgebraWithInvolution₂ n k)) fun t => by
    show star (f.toHomUnits t) * f.toHomUnits t = 1
    apply Units.ext
    show star (f t) * f t = 1
    have : star (f t) = f t⁻¹ := by
      rw [DefiniteFrameBoxes.star_m]
      show (Matrix.reindex e e (CyclicShiftBlockMatrix b t.toAdd)).conjTranspose = Matrix.reindex e e (CyclicShiftBlockMatrix b (-t.toAdd))
      rw [Matrix.conjTranspose_reindex, Dm_conjTranspose]
    rw [this, ← map_mul, inv_mul_cancel, map_one]

theorem localMatrix_translationUnitaryPoint (b : k) (hb : star b * b * (p : k) = 1) (e : CyclicBlockIndex p m ≃ UnitaryLift.OddUnitaryIndex n) (w : Pl k)
    (t : Multiplicative (Fin m → ZMod p)) :
    (RationalPointLocalMatrix w (TranslationUnitaryPoint b hb e t)).val = Matrix.reindex (e.trans (UnitaryLift.ixE n)) (e.trans (UnitaryLift.ixE n))
      ((CyclicShiftBlockMatrix b t.toAdd).map (algebraMap k (Fv k w))) := by
  rw [Rw_val]; ext i j; rfl

theorem integralMatrix_sum₂ {w : Pl k} {ι κ α : Type} [Fintype α] (M : α → Matrix ι κ (Fv k w)) (h : ∀ a, SymplecticTransfer.IsIntegralMatrix₃ w (M a)) :
    SymplecticTransfer.IsIntegralMatrix₃ w (∑ a, M a) :=
  Finset.sum_induction M (fun A => SymplecticTransfer.IsIntegralMatrix₃ w A) (fun _ _ => SymplecticTransfer.IsIntegralMatrix₃.add) (fun i j => by simp) fun a _ => h a

theorem norm_of_v {w : Pl k} {x : Fv k w} (h : Valued.v x = 1) : ‖x‖ = 1 := by
  simp [NumberField.FinitePlace.norm_def, h]

theorem integralMatrix_translationMatrix (b : k) (w : Pl k) (h1 : ‖algebraMap k (Fv k w) b‖ = 1) (h2 : ‖algebraMap k (Fv k w) (star b)‖ = 1)
    (t : Fin m → ZMod p) : SymplecticTransfer.IsIntegralMatrix₃ w ((CyclicShiftBlockMatrix b t).map (algebraMap k (Fv k w))) := by
  let φ := algebraMap k (Fv k w)
  have hV : ∀ l : Fin m, SymplecticTransfer.IsIntegralMatrix₃ w ((CyclicBlockBasisMatrix (p := p) b l).map φ) ∧ SymplecticTransfer.IsIntegralMatrix₃ w ((CyclicBlockBasisMatrix (p := p) b l).conjTranspose.map φ) := by
    intro l
    have h : ∀ r i, ‖φ (CyclicBlockBasisMatrix (p := p) b l r i)‖ ≤ 1 ∧ ‖φ (star (CyclicBlockBasisMatrix (p := p) b l r i))‖ ≤ 1 := by
      intro r i
      by_cases hi : i = 0
      · subst hi
        rw [Vm_apply_zero]
        rcases r with _ | ⟨l', _⟩
        · simp [fv, φ, norm_pow, h1, h2]
        · simp only [fv]; split_ifs <;> simp [φ, norm_pow, h1, h2]
      · rw [Vm_apply_of_ne_zero _ _ _ hi]; split_ifs <;> simp [φ]
    exact ⟨fun r i => (h r i).1, fun i r => (h r i).2⟩
  have hP : ∀ s : ZMod p, SymplecticTransfer.IsIntegralMatrix₃ w (CyclicShiftMatrix₅ (Fv k w) s - 1) := by
    intro s
    rw [sub_eq_add_neg]
    refine SymplecticTransfer.IsIntegralMatrix₃.add (fun a c => ?_) (SymplecticTransfer.IsIntegralMatrix₃.neg SymplecticTransfer.IsIntegralMatrix₃.one)
    simp only [CyclicShiftMatrix₅, Matrix.of_apply]; split_ifs <;> simp
  have : (CyclicShiftBlockMatrix b t).map φ = 1 + ∑ l, (CyclicBlockBasisMatrix (p := p) b l).map φ * (CyclicShiftMatrix₅ (Fv k w) (t l) - 1) * (CyclicBlockBasisMatrix (p := p) b l).conjTranspose.map φ := by
    rw [CyclicShiftBlockMatrix, ← RingHom.mapMatrix_apply, map_add, map_one, map_sum]
    simp only [RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_sub φ (map_sub φ), cyclicShiftMatrix_map,
      Matrix.map_one φ (map_zero φ) (map_one φ)]
  rw [this]
  exact SymplecticTransfer.IsIntegralMatrix₃.add SymplecticTransfer.IsIntegralMatrix₃.one (integralMatrix_sum₂ _ fun l => SymplecticTransfer.IsIntegralMatrix₃.mul (SymplecticTransfer.IsIntegralMatrix₃.mul (hV l).1 (hP _)) (hV l).2)

end

theorem exists_pgroup (k : Type) [Field k] [NumberField k] [IsCMField k] (n : ℕ) (unr : UnitaryLift.Unr k)
    (so : SimpleTraceFormula.Soft k (2 * n + 1)) (p : ℕ) [Fact p.Prime] (hdvd : p - 1 ∣ 2 * n)
    (hw : ∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → cP w ≠ w ∧ ∃ ζ : Fv k w, IsPrimitiveRoot ζ p)
    (ha : ∃ a : k, a * IsCMField.complexConj k a = p ∧ ∀ w : Pl k, (p : 𝓞 k) ∉ w.asIdeal → Valued.v (a : Fv k w) = 1) :
    ∃ (Δ : Subgroup (UnitarySubgroupOfUnits (MatrixAlgebraWithInvolution₂ n k))) (g₀ : FiniteAdelicUnitaryGroup₃ k (MatrixAlgebraWithInvolution₂ n k)),
      Finite Δ ∧ IsPGroup p Δ ∧ (∀ x ∈ Δ, ∀ y ∈ Δ, x * y = y * x) ∧
      (∀ δ ∈ Δ, ∀ w : Pl k, (p : 𝓞 k) ∉ w.asIdeal → prW w (rationalUnitaryInclusion δ).1 ∈ (DefiniteFrameBoxes.conjTransposeFrame n unr so).K w) ∧
      (∀ w : Pl k, (p : 𝓞 k) ∉ w.asIdeal → prW w g₀.1 = 1) ∧
      (∀ γ : UnitarySubgroupOfUnits (MatrixAlgebraWithInvolution₂ n k), (∀ δ ∈ Δ, γ * δ = δ * γ) → ∀ w (hw : w ∉ (DefiniteFrameBoxes.conjTransposeFrame n unr so).SB), (p : 𝓞 k) ∈ w.asIdeal →
        ∀ i j, i ≠ j → ((DefiniteFrameBoxes.conjTransposeFrame n unr so).gl hw (prW w (g₀⁻¹ * rationalUnitaryInclusion γ * g₀).1)).val i j = 0) ∧
      (∀ w (hw : w ∉ (DefiniteFrameBoxes.conjTransposeFrame n unr so).SB), (p : 𝓞 k) ∈ w.asIdeal → ∀ i j, i ≠ j → ∃ δ ∈ Δ,
        ((DefiniteFrameBoxes.conjTransposeFrame n unr so).gl hw (prW w (g₀⁻¹ * rationalUnitaryInclusion δ * g₀).1)).val i i ≠
          ((DefiniteFrameBoxes.conjTransposeFrame n unr so).gl hw (prW w (g₀⁻¹ * rationalUnitaryInclusion δ * g₀).1)).val j j) := by
  have hp : p.Prime := Fact.out
  obtain ⟨a, ha, hva⟩ := ha
  have hp0 : (p : k) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hpO : (p : 𝓞 k) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hstar : star a = IsCMField.complexConj k a := rfl
  rw [← hstar] at ha
  have hb : star a⁻¹ * a⁻¹ * (p : k) = 1 := by
    rw [star_inv₀, ← mul_inv, mul_comm (star a) a, ha, inv_mul_cancel₀ hp0]
  obtain ⟨m, hm⟩ := hdvd
  have hc : Fintype.card (CyclicBlockIndex p m) = Fintype.card (UnitaryLift.OddUnitaryIndex n) := by
    rw [card_cyclicBlockIndex, MatrixAlgebraFrames.card_index_eq_two_mul_add_one, hm, mul_comm]
  let e : CyclicBlockIndex p m ≃ UnitaryLift.OddUnitaryIndex n := Fintype.equivOfCardEq hc
  let e' := e.trans (UnitaryLift.ixE n)
  let D := TranslationUnitaryPoint (n := n) a⁻¹ hb e
  have hP : ∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → ∃ P : AutomorphicComparison.GLv (Fin (2 * n + 1)) w,
      (∀ t, ∃ d : Fin (2 * n + 1) → Fv k w, (P⁻¹ * RationalPointLocalMatrix w (D t) * P).val = Matrix.diagonal d) ∧
      ∀ i j, i ≠ j → ∃ t, (P⁻¹ * RationalPointLocalMatrix w (D t) * P).val i i ≠ (P⁻¹ * RationalPointLocalMatrix w (D t) * P).val j j := by
    intro w hwp
    obtain ⟨ζ, hζ⟩ := (hw w hwp).2
    let ψ : AddChar (ZMod p) (Fv k w) := AddChar.zmodChar p hζ.pow_eq_one
    have hψ : Function.Injective ψ := by
      intro x y h
      simp only [ψ, AddChar.zmodChar_apply] at h
      exact ZMod.val_injective p (hζ.pow_inj (ZMod.val_lt x) (ZMod.val_lt y) h)
    obtain ⟨P, hP⟩ := exists_diag (p := p) (m := m) a⁻¹ hb (algebraMap k (Fv k w)) ψ hψ
    let Φ := Matrix.reindexAlgEquiv (Fv k w) (Fv k w) e'
    refine ⟨Units.map Φ.toRingEquiv.toRingHom.toMonoidHom P, ?_⟩
    have key : ∀ t, ((Units.map Φ.toRingEquiv.toRingHom.toMonoidHom P)⁻¹ * RationalPointLocalMatrix w (D t) *
        Units.map Φ.toRingEquiv.toRingHom.toMonoidHom P).val =
        Matrix.diagonal fun i => chi ψ (e'.symm i) t.toAdd := by
      intro t
      rw [← map_inv, Units.val_mul, Units.val_mul, localMatrix_translationUnitaryPoint]
      show Φ P⁻¹.val * Φ _ * Φ P.val = _
      rw [← map_mul, ← map_mul, Matrix.mul_assoc, hP, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      simp [Φ, Matrix.reindexAlgEquiv_apply, Matrix.submatrix_diagonal_equiv, Function.comp_def]
    refine ⟨fun t => ⟨_, key t⟩, fun i j hij => ?_⟩
    obtain ⟨t, ht⟩ := Function.ne_iff.1 ((chi_inj (m := m) ψ hψ).ne (e'.symm.injective.ne hij))
    exact ⟨Multiplicative.ofAdd t, by rw [key, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]; exact ht⟩
  choose P hPd hPs using hP
  obtain ⟨g₀, hg1, hgX⟩ := exists_g0 unr so hpO (fun w h => (hw w h).1)
    fun w h => (MatrixAlgebraFrames.localUnitsEquivGL n w).toMulEquiv.symm (P w h * DefiniteFrameBoxes.gw n unr w)
  have conjEq : ∀ w (hsb : w ∉ (DefiniteFrameBoxes.conjTransposeFrame n unr so).SB) (hwp : (p : 𝓞 k) ∈ w.asIdeal),
      WellOrderingRel w (cP w) → ∀ γ : UnitarySubgroupOfUnits (MatrixAlgebraWithInvolution₂ n k),
      (DefiniteFrameBoxes.conjTransposeFrame n unr so).gl hsb (prW w (g₀⁻¹ * rationalUnitaryInclusion γ * g₀).1) = (P w hwp)⁻¹ * RationalPointLocalMatrix w γ * P w hwp := by
    intro w hsb hwp hr γ
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
    simp only [map_mul, map_inv]
    rw [hgX w hwp hr, gl_conj, gl_conj]
    have hX : MatrixAlgebraFrames.localUnitsEquivGL n w ((MatrixAlgebraFrames.localUnitsEquivGL n w).toMulEquiv.symm (P w hwp * DefiniteFrameBoxes.gw n unr w)) = P w hwp * DefiniteFrameBoxes.gw n unr w :=
      (MatrixAlgebraFrames.localUnitsEquivGL n w).toMulEquiv.apply_symm_apply _
    rw [hX]
    rw [show MatrixAlgebraFrames.localUnitsEquivGL n w (prW w (rationalUnitaryInclusion γ).1) = RationalPointLocalMatrix w γ from rfl]
    group
  have diagW : ∀ w (hsb : w ∉ (DefiniteFrameBoxes.conjTransposeFrame n unr so).SB) (hwp : (p : 𝓞 k) ∈ w.asIdeal),
      WellOrderingRel w (cP w) → ∀ γ : UnitarySubgroupOfUnits (MatrixAlgebraWithInvolution₂ n k), (∀ δ ∈ D.range, γ * δ = δ * γ) → ∀ i j, i ≠ j →
      ((DefiniteFrameBoxes.conjTransposeFrame n unr so).gl hsb (prW w (g₀⁻¹ * rationalUnitaryInclusion γ * g₀).1)).val i j = 0 := by
    intro w hsb hwp hr γ hγ i j hij
    rw [conjEq w hsb hwp hr γ]
    obtain ⟨t, ht⟩ := hPs w hwp i j hij
    obtain ⟨d, hd⟩ := hPd w hwp t
    have hc : ((P w hwp)⁻¹ * RationalPointLocalMatrix w γ * P w hwp) * ((P w hwp)⁻¹ * RationalPointLocalMatrix w (D t) * P w hwp) =
        ((P w hwp)⁻¹ * RationalPointLocalMatrix w (D t) * P w hwp) * ((P w hwp)⁻¹ * RationalPointLocalMatrix w γ * P w hwp) := by
      have := congrArg (RationalPointLocalMatrix w) (hγ (D t) ⟨t, rfl⟩)
      rw [map_mul, map_mul] at this
      simp only [mul_assoc, mul_inv_cancel_left]
      rw [← mul_assoc (RationalPointLocalMatrix w γ), this, mul_assoc]
    have hc' := congrArg (fun A : AutomorphicComparison.GLv (Fin (2 * n + 1)) w => A.val i j) hc
    simp only [Units.val_mul ((P w hwp)⁻¹ * RationalPointLocalMatrix w γ * P w hwp), Units.val_mul ((P w hwp)⁻¹ * RationalPointLocalMatrix w (D t) * P w hwp),
      hd, Matrix.mul_diagonal, Matrix.diagonal_mul] at hc'
    rw [hd, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at ht
    rw [mul_comm (d i)] at hc'
    by_contra hne
    exact ht (mul_left_cancel₀ hne hc').symm
  have other : ∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → ¬ WellOrderingRel w (cP w) →
      WellOrderingRel (cP w) (cP (cP w)) := by
    intro w hwp hr
    rw [UnitaryLift.conjPlace_conjPlace₆]
    rcases trichotomous_of WellOrderingRel w (cP w) with h | h | h
    · exact absurd h hr
    · exact absurd h.symm (hw w hwp).1
    · exact h
  have flip : ∀ w (hsb : w ∉ (DefiniteFrameBoxes.conjTransposeFrame n unr so).SB) (hs' : cP w ∉ (DefiniteFrameBoxes.conjTransposeFrame n unr so).SB) (γ : UnitarySubgroupOfUnits (MatrixAlgebraWithInvolution₂ n k)) i j,
      ((DefiniteFrameBoxes.conjTransposeFrame n unr so).gl hsb (prW w (g₀⁻¹ * rationalUnitaryInclusion γ * g₀).1)).val i j =
      UnitaryLift.cL (UnitaryLift.conjPlace_conjPlace₆ w) (((DefiniteFrameBoxes.conjTransposeFrame n unr so).gl hs' (prW (cP w) (g₀⁻¹ * rationalUnitaryInclusion γ⁻¹ * g₀).1)).val
        (UnitaryLift.ixE n (tau n ((UnitaryLift.ixE n).symm j))) (UnitaryLift.ixE n (tau n ((UnitaryLift.ixE n).symm i)))) := by
    intro w hsb hs' γ i j
    have gen : ∀ (u : Pl k) (hu : u ∉ (DefiniteFrameBoxes.conjTransposeFrame n unr so).SB) (w' : Pl k) (hw' : w' ∉ (DefiniteFrameBoxes.conjTransposeFrame n unr so).SB)
        (e : cP u = w') (h : FiniteAdelicUnitaryGroup₃ k (MatrixAlgebraWithInvolution₂ n k)), ((DefiniteFrameBoxes.conjTransposeFrame n unr so).gl hw' (prW w' (h⁻¹).1)).val i j =
        UnitaryLift.cL e (((DefiniteFrameBoxes.conjTransposeFrame n unr so).gl hu (prW u h.1)).val
          (UnitaryLift.ixE n (tau n ((UnitaryLift.ixE n).symm j))) (UnitaryLift.ixE n (tau n ((UnitaryLift.ixE n).symm i)))) := by
      intro u hu w' hw' e h
      subst e
      exact gl_conjPlace_apply unr so u hu hw' h i j
    have := gen (cP w) hs' w hsb (UnitaryLift.conjPlace_conjPlace₆ w) (g₀⁻¹ * rationalUnitaryInclusion γ⁻¹ * g₀)
    rwa [show (g₀⁻¹ * rationalUnitaryInclusion γ⁻¹ * g₀)⁻¹ = g₀⁻¹ * rationalUnitaryInclusion γ * g₀ by rw [map_inv]; group] at this
  have hsb0 : ∀ w : Pl k, w ∉ (DefiniteFrameBoxes.conjTransposeFrame n unr so).SB := fun w => Finset.notMem_empty w
  refine ⟨D.range, g₀, ?_, ?_, ?_, ?_, hg1, ?_, ?_⟩
  · exact Finite.of_surjective D.rangeRestrict D.rangeRestrict_surjective
  · have hP0 : IsPGroup p (Multiplicative (Fin m → ZMod p)) :=
      IsPGroup.of_card (n := m) (by simp)
    exact hP0.of_surjective D.rangeRestrict D.rangeRestrict_surjective
  · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]
  · rintro _ ⟨t, rfl⟩ w hwp
    have vp : Valued.v ((p : k) : Fv k w) = 1 := by
      have e1 : (p : k) = algebraMap (𝓞 k) k (p : 𝓞 k) := by simp
      rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', e1, HeightOneSpectrum.valuation_of_algebraMap]
      exact HeightOneSpectrum.intValuation_eq_one_iff.2 hwp
    have na : ‖algebraMap k (Fv k w) a‖ = 1 := norm_of_v (hva w hwp)
    have np : ‖algebraMap k (Fv k w) (p : k)‖ = 1 := norm_of_v vp
    have n1 : ‖algebraMap k (Fv k w) a⁻¹‖ = 1 := by rw [map_inv₀, norm_inv, na, inv_one]
    have n2 : ‖algebraMap k (Fv k w) (star a⁻¹)‖ = 1 := by
      rw [star_inv₀, map_inv₀, norm_inv]
      rw [← ha, map_mul, norm_mul, na, one_mul] at np
      rw [np, inv_one]
    have hI : ∀ s, SymplecticTransfer.IsIntegralMatrix₃ w (RationalPointLocalMatrix w (D s)).val := by
      intro s
      rw [localMatrix_translationUnitaryPoint]
      exact fun i j => integralMatrix_translationMatrix a⁻¹ w n1 n2 _ _ _
    refine (MatrixAlgebraFrames.mem_Kw_iff_mem_integralGL _).2 ?_
    show RationalPointLocalMatrix w (D t) ∈ SymplecticTransfer.IntegralGLSubgroup w _
    exact SymplecticTransfer.mem_integralGLSubgroup.2 ⟨hI t, by rw [← map_inv, ← map_inv]; exact hI t⁻¹⟩
  · intro γ hγ w hsb hwp i j hij
    by_cases hr : WellOrderingRel w (cP w)
    · exact diagW w hsb hwp hr γ hγ i j hij
    · rw [flip w hsb (hsb0 _) γ i j]
      rw [diagW (cP w) (hsb0 _) ((natCast_mem_conjPlace_asIdeal_iff w).2 hwp) (other w hwp hr) γ⁻¹
        (fun δ hδ => (Commute.inv_left (hγ δ hδ : Commute γ δ)).eq) _ _ ?_, map_zero]
      intro e1
      exact hij (((UnitaryLift.ixE n).symm.injective ((tau n).injective ((UnitaryLift.ixE n).injective e1))).symm)
  · intro w hsb hwp i j hij
    by_cases hr : WellOrderingRel w (cP w)
    · obtain ⟨t, ht⟩ := hPs w hwp i j hij
      refine ⟨D t, ⟨t, rfl⟩, ?_⟩
      rwa [conjEq w hsb hwp hr]
    · let τ : Fin (2 * n + 1) ≃ Fin (2 * n + 1) := ((UnitaryLift.ixE n).symm.trans (tau n)).trans (UnitaryLift.ixE n)
      obtain ⟨t, ht⟩ := hPs (cP w) ((natCast_mem_conjPlace_asIdeal_iff w).2 hwp) (τ i) (τ j) (τ.injective.ne hij)
      refine ⟨(D t)⁻¹, ⟨t⁻¹, map_inv D t⟩, ?_⟩
      rw [flip w hsb (hsb0 _), flip w hsb (hsb0 _), inv_inv, conjEq (cP w) (hsb0 _) ((natCast_mem_conjPlace_asIdeal_iff w).2 hwp) (other w hwp hr)]
      exact fun h => ht ((UnitaryLift.cL (UnitaryLift.conjPlace_conjPlace₆ w)).injective h)

end ArtinAllFieldsProofs.CyclicPermutationEigenvector
