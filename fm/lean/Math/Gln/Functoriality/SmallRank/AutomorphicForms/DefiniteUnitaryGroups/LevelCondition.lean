import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain
open scoped UnitaryBaseChange
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Mat)
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ prG act Datum)
open AutomorphicRepresentationsGL (Cusp)

namespace TameTaylorWilesSystems
noncomputable section
namespace UnitaryDatumConstruction₂
def ConstituentContainingType : Prop := UnitaryBaseChange.ForAllDivisionAlgebraData fun E _ _ _ B _ _ _ _ _ N C S A =>
  ∀ (l : UnitaryBaseChange.HighestWeightDatum A) (π' : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)), UnitaryBaseChange.ConstA (C := C) l π' → ∀ w ∈ S,
  ∀ σ : Rp (GLv (Fin N) w), AutomorphicRepresentationsGL.SC σ → ∀ (d : ℕ) (r : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ →* Mat d ℂ), SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r →
    SimpleTraceFormula.JLs (v := w) (fun g => (r g).trace) σ →
  ∀ j' : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ), j' ≠ 0 → (∀ y, j' y ∈ π') →
    (∀ g ∈ DefiniteUnitaryGroup.LocalReducedNormUnitSet B N C w, ∀ y, j' (r (prG C w g) *ᵥ y) = act UnitaryBaseChange.t1 g (j' y)) →
  ∃ σ' : Rp (GLv (Fin N) w), UnitaryBaseChange.LocalJacquetLanglandsComponent π' w σ' ∧ DefiniteUnitaryGroup.IsUnramifiedTwist σ' σ
end UnitaryDatumConstruction₂

namespace UnitaryDatumConstruction₂
def FieldConditionImpliesCM : Prop := ∀ (K : Fld) [NumberField K], PolarisedDeformation.Fd K → Nonempty (IsCMField K)
def PlacePrimeDictionary : Prop := ∀ (K : Fld) [NumberField K] [IsCMField K], PolarisedDeformation.Fd K → UnitaryLift.Unr K ∧
  (∀ (w : Pl K) (P : Ideal Zb), Ov w P ↔ ∃ hP : P.IsMaximal, (PolarisedDeformation.pt K P hP).v = w) ∧
  (∀ w : Pl K, ∃ P, Ov w P) ∧
  (∀ (w w' : Pl K) P P', Ov w P → Ov w' P' → (AutomorphyLiftingStatement.Same (PolarisedDeformation.kp K) P P' ↔ w' = w ∨ w' = AutomorphyLiftingStatement.conjPlace K w)) ∧
  (∀ (w : Pl K) P, Ov w P → (PolarisedDeformation.Spl K P ↔ AutomorphyLiftingStatement.conjPlace K w ≠ w)) ∧
  (∀ (p : ℕ) (w : Pl K) P, Ov w P → ((p : Zb) ∈ P ↔ (p : 𝓞 K) ∈ w.asIdeal)) ∧
  (∀ n (π π' : Cusp K (Fin n)) P (hP : P.IsMaximal),
    PolarisedDeformation.IsUnramifiedTwistAt π π' P ↔ DefiniteUnitaryGroup.IsUnramifiedTwist (π.loc (PolarisedDeformation.pt K P hP).v) (π'.loc (PolarisedDeformation.pt K P hP).v)) ∧
  ∀ n (π : Cusp K (Fin n)) P (hP : P.IsMaximal), PolarisedDeformation.IsSupercuspidalAt₂ π P ↔ AutomorphicRepresentationsGL.SC (π.loc (PolarisedDeformation.pt K P hP).v)
def UTc : Prop := ∀ (K : Fld) [NumberField K] (n : ℕ) (π π' : Cusp K (Fin n)) (P : Ideal Zb), PolarisedDeformation.Fd K →
  PolarisedDeformation.IsUnitaryConjSelfDual π → PolarisedDeformation.IsUnitaryConjSelfDual π' → PolarisedDeformation.IsUnramifiedTwistAt π π' P → ∀ g ∈ Gal (PolarisedDeformation.kp K), PolarisedDeformation.IsUnramifiedTwistAt π π' (g • P)
def LocalComponentsExistUnique : Prop := ∀ (K : Fld) [NumberField K] (n : ℕ), DefiniteUnitaryGroup.Loc K n
def Tors : Prop := ∀ (K : Fld) [NumberField K] [IsCMField K] (B : Type) [DivisionRing B] [Algebra K B] [StarRing B]
  [StarModule K B] [FiniteDimensional K B] (N : ℕ) (C : AutomorphyLiftingStatement.AdConj K) (S : Finset (Pl K)),
  Datum B N C S → ∀ δ ∈ DefiniteUnitaryGroup.RationalPoints B C, ∀ p : ℕ, p.Prime → orderOf δ = p →
    (Gal (cyc p)).relIndex (Gal K) ≤ N
def Lat : Prop := ∀ (l : ℕ) [Fact l.Prime] (d : ℕ) (H : Set (Matrix (Fin d) (Fin d) (Ql l))),
  1 ∈ H → (∀ x ∈ H, ∀ y ∈ H, x * y ∈ H) →
  (H.Finite → ∃ E : Cf l, FiniteDimensional ℚ_[l] E ∧ ∀ x ∈ H, ∀ i j, x i j ∈ E) ∧
  ∀ E : Cf l, FiniteDimensional ℚ_[l] E → (∀ x ∈ H, ∀ i j, x i j ∈ E) → (∃ M : ℝ, ∀ x ∈ H, ∀ i j, ‖x i j‖ ≤ M) →
    ∃ X : GL (Fin d) (Ql l), ∀ x ∈ H, ∀ i j, (X.val * x * X⁻¹.val) i j ∈ OE E
def TypeOf : Prop := UnitaryBaseChange.ForAllDivisionAlgebraData fun E _ _ _ B _ _ _ _ _ N C S A =>
  ∀ (l : UnitaryBaseChange.HighestWeightDatum A) (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)), UnitaryBaseChange.ConstA (C := C) l π → ∀ w ∈ S,
  ∀ σ σ' : Rp (GLv (Fin N) w), AutomorphicRepresentationsGL.SC σ → UnitaryBaseChange.LocalJacquetLanglandsComponent π w σ' → DefiniteUnitaryGroup.IsUnramifiedTwist σ' σ →
  ∀ (d : ℕ) (r : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ →* Mat d ℂ), SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r → SimpleTraceFormula.JLs (v := w) (fun g => (r g).trace) σ →
  ∃ j : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ), Function.Injective j ∧ (∀ y, j y ∈ π) ∧
    ∀ g ∈ DefiniteUnitaryGroup.LocalReducedNormUnitSet B N C w, ∀ y, j (r (prG C w g) *ᵥ y) = act UnitaryBaseChange.t1 g (j y)
end UnitaryDatumConstruction₂

namespace UnitaryDatumConstruction₂
def Coef : Prop := ∀ (l : ℕ) [Fact l.Prime], UnitaryBaseChange.ForAllDivisionAlgebraData fun E _ _ _ B _ _ _ _ _ N C S A =>
  ∀ (F : DefiniteUnitaryGroup.Frame N B C S), DefiniteUnitaryGroup.FrameFacts F → ∀ (ι : Ql l ≃+* ℂ) (lw : UnitaryBaseChange.HighestWeightDatum A),
  (lw.a = 0 ∨ ∀ w : AdelicSymplecticBasics.Pl E, (l : 𝓞 E) ∈ w.asIdeal → AutomorphyLiftingStatement.conjPlace E w ≠ w ∧ w ∉ S) →
  ∃ (d : ℕ) (ξ : FiniteAdelicUnitaryGroup₄ B C →* Matrix (Fin d) (Fin d) (Ql l)) (e : Fin d ≃ lw.κ) (Y : GL lw.κ ℂ),
    0 < d ∧ (lw.a = 0 → d = 1 ∧ ξ = 1) ∧
    (∀ g, (∀ w : AdelicSymplecticBasics.Pl E, (l : 𝓞 E) ∈ w.asIdeal → prG C w g = 1) → ξ g = 1) ∧
    (∃ E' : Cf l, FiniteDimensional ℚ_[l] E' ∧ ∀ u ∈ F.K, ∀ i j, ξ u i j ∈ OE E') ∧
    (∃ m, ∀ u ∈ F.K, (∀ w (hw : w ∉ S), (l : 𝓞 E) ∈ w.asIdeal → DefiniteUnitaryGroup.splitPlaceProjection C (F.ψ w hw) u ∈ PrincipalCongruenceSubgroup₅ w N m) →
      ∀ i j, ‖(ξ u - 1) i j‖ < 1) ∧
    ∀ γ : unitary B, Y.val * Matrix.reindex e e ((ξ (DefiniteUnitaryGroup.jG B C γ)).map ι) = lw.ρ γ * Y.val
def GlobalVectorOfLocalTypes : Prop := UnitaryBaseChange.ForAllDivisionAlgebraData fun E _ _ _ B _ _ _ _ _ N C S A =>
  ∀ (F : DefiniteUnitaryGroup.Frame N B C S), DefiniteUnitaryGroup.FrameFacts F → ∀ (l : UnitaryBaseChange.HighestWeightDatum A) (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)),
  UnitaryBaseChange.ConstA (C := C) l π → ∀ (Q : Finset (AdelicSymplecticBasics.Pl E)), (∀ w ∈ Q, ∀ w' ∈ Q, w' = AutomorphyLiftingStatement.conjPlace E w → w' = w) →
  ∀ (J : AdelicSymplecticBasics.Pl E → Subgroup (FiniteAdelicUnitaryGroup₄ B C)) (d : AdelicSymplecticBasics.Pl E → ℕ) (τ : ∀ w, FiniteAdelicUnitaryGroup₄ B C →* Mat (d w) ℂ),
  (∀ w ∈ Q, J w ≤ F.K ⊓ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w ∧ IsCompact (J w : Set (FiniteAdelicUnitaryGroup₄ B C)) ∧ IsOpen {k : J w | τ w k = 1}) →
  (∀ w ∈ Q, ∃ j : (Fin (d w) → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ), j ≠ 0 ∧ (∀ y, j y ∈ π) ∧
    ∀ k ∈ J w, ∀ y, j (τ w k *ᵥ y) = act UnitaryBaseChange.t1 k (j y)) →
  (∀ w, w ∉ Q → AutomorphyLiftingStatement.conjPlace E w ∉ Q → DefiniteUnitaryGroup.HasNonzeroFixedVector UnitaryBaseChange.t1 π (F.K ⊓ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w : Subgroup (FiniteAdelicUnitaryGroup₄ B C))) →
  ∃ j : ((∀ w : Q, Fin (d w)) → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ), j ≠ 0 ∧ (∀ y, j y ∈ π) ∧
    ∀ u ∈ F.K, (∀ w ∈ Q, ∃ k ∈ J w, prG C w k = prG C w u) → ∀ y,
      j (DefiniteUnitaryGroup.piHom (fun w : Q => τ w.1) u *ᵥ y) = act UnitaryBaseChange.t1 u (j y)
end UnitaryDatumConstruction₂
end
end TameTaylorWilesSystems
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Matrix

namespace TameTaylorWilesSystems.UnitaryDatumConstruction₂
theorem locU : LocalComponentsExistUnique := fun K _ n π w => ⟨(LocalCoefficients.locF_holds K n π w).1, (LocalCoefficients.locF_holds K n π w).2.2.1⟩

variable {l : ℕ} [Fact l.Prime]
theorem isPrincipalIdealRing_integers₂ (E : Cf l) (fd : FiniteDimensional ℚ_[l] E) : IsPrincipalIdealRing (OE E) := by
  have := noethO fd
  have : ValuationRing (OE E) := by
    refine ValuationRing.iff_dvd_total.2 ⟨fun a b => ?_⟩
    by_cases ha : (a : Ql l) = 0
    · exact .inr (by rw [show a = 0 from Subtype.ext ha]; exact dvd_zero _)
    by_cases hb : (b : Ql l) = 0
    · exact .inl (by rw [show b = 0 from Subtype.ext hb]; exact dvd_zero _)
    exact (le_total _ _).imp (dvd_of_norm ha) (dvd_of_norm hb)
  exact IsPrincipalIdealRing.of_isNoetherianRing_of_isBezout

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem lat : Lat := fun l _ d H h1 hm => by
  classical
  refine ⟨fun hf => ?_, fun E fd hE ⟨M, hM⟩ => ?_⟩
  · let S : Set (Ql l) := ⋃ x ∈ H, Set.range fun ij : Fin d × Fin d => x ij.1 ij.2
    have : Finite S := hf.biUnion fun _ _ => Set.finite_range _
    exact ⟨IntermediateField.adjoin _ S, IntermediateField.finiteDimensional_adjoin
      fun x _ => Algebra.IsIntegral.isIntegral x, fun x hx i j =>
      IntermediateField.subset_adjoin _ _ (Set.mem_biUnion hx ⟨(i, j), rfl⟩)⟩
  have := isPrincipalIdealRing_integers₂ E fd
  let L : Submodule (OE E) (Fin d → Ql l) := Submodule.span _ {v | ∃ x ∈ H, ∃ j, v = x.col j}
  obtain ⟨k, hk⟩ : ∃ k : ℕ, M * ‖(l : Ql l)‖ ^ k ≤ 1 := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < (max M 1)⁻¹ by positivity) (norm_l (l := l))
    refine ⟨k, ?_⟩
    calc _ ≤ max M 1 * (max M 1)⁻¹ := by gcongr; exact le_max_left _ _
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have l0 : (l : Ql l) ^ k ≠ 0 := pow_ne_zero _ l_ne
  have hfg : L.FG := by
    refine Submodule.FG.of_le (T := Submodule.span (OE E) (Set.range fun i : Fin d =>
      (Pi.single i (((l : Ql l) ^ k)⁻¹) : Fin d → Ql l))) (Submodule.fg_span (Set.finite_range _))
      (Submodule.span_le.2 ?_)
    rintro _ ⟨x, hx, j, rfl⟩
    have : x.col j = ∑ i, (⟨x i j * l ^ k, mem_coefficientRing_iff.2 ⟨mul_mem (hE x hx i j) (pow_mem (natCast_mem E l) k), by
        rw [norm_mul, norm_pow]; exact le_trans (by gcongr; exact hM x hx i j) hk⟩⟩ : OE E) •
        (Pi.single i (((l : Ql l) ^ k)⁻¹) : Fin d → Ql l) := by
      ext a
      simp [Finset.sum_apply, Pi.single_apply, Subring.smul_def, l0]
    rw [SetLike.mem_coe, this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have : Module.Finite (OE E) L := Module.Finite.iff_fg.2 hfg
  have : Module.IsTorsionFree (OE E) L := .of_smul_eq_zero fun o v h => by
    have h' : (o : Ql l) • (v : Fin d → Ql l) = 0 := congrArg Subtype.val h
    exact (smul_eq_zero.1 h').imp Subtype.ext Subtype.ext
  have : Module.Free (OE E) L := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasis (OE E) L
  have memE : ∀ v ∈ L, ∀ i, v i ∈ E := fun v hv i => by
    induction hv using Submodule.span_induction with
    | mem v h => obtain ⟨x, hx, j, rfl⟩ := h; exact hE x hx i j
    | zero => exact zero_mem _
    | add a c _ _ h h' => exact add_mem h h'
    | smul o a _ h => exact mul_mem o.2.1 h
  have stab : ∀ x ∈ H, ∀ v ∈ L, x *ᵥ v ∈ L := fun x hx v hv => by
    induction hv using Submodule.span_induction with
    | mem v h =>
      obtain ⟨y, hy, j, rfl⟩ := h
      exact Submodule.subset_span ⟨x * y, hm x hx y hy, j, by ext a; simp [mulVec, dotProduct, mul_apply]⟩
    | zero => simp
    | add a c _ _ h h' => rw [mulVec_add]; exact add_mem h h'
    | smul o a _ h =>
      rw [Subring.smul_def, mulVec_smul]; exact L.smul_mem o h
  let B : Matrix (Fin d) (Fin (Module.finrank (OE E) L)) (Ql l) := of fun i j => (b j : Fin d → Ql l) i
  have co : ∀ v : L, B *ᵥ (fun j => (b.repr v j : Ql l)) = v := fun v => by
    ext i
    have := congrFun (congrArg Subtype.val (b.sum_repr v)) i
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Subring.smul_def, Pi.smul_apply,
      smul_eq_mul] at this
    rw [← this]
    simp [B, mulVec, dotProduct, mul_comm]
  have e1 : ∀ j, (1 : Matrix (Fin d) (Fin d) (Ql l)).col j ∈ L := fun j => Submodule.subset_span ⟨1, h1, j, rfl⟩
  let C : Matrix (Fin (Module.finrank (OE E) L)) (Fin d) (Ql l) := of fun i j => (b.repr ⟨_, e1 j⟩ i : Ql l)
  have BC : B * C = 1 := by
    ext i j
    exact congrFun (co ⟨_, e1 j⟩) i
  have CB : C * B = 1 := by
    ext i j
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ a, ‖(l : Ql l) ^ N * B a j‖ ≤ 1 := by
      have : ∀ a, ∀ᶠ N : ℕ in Filter.atTop, ‖(l : Ql l) ^ N * B a j‖ ≤ 1 := fun a => by
        have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_l (l := l))).mul_const (B a j)).norm
        simp only [zero_mul, norm_zero] at this
        exact this.eventually (ge_mem_nhds one_pos)
      exact (Filter.eventually_all.2 this).exists
    let c : Fin d → OE E := fun a => ⟨l ^ N * B a j, mem_coefficientRing_iff.2
      ⟨mul_mem (pow_mem (natCast_mem E l) N) (memE _ (b j).2 a), hN a⟩⟩
    have : ((l : OE E) ^ N) • b j = ∑ a, c a • (⟨_, e1 a⟩ : L) := by
      ext a
      simp [c, B, Finset.sum_apply, Subring.smul_def, one_apply]
    have h2 := congrArg (fun v => (b.repr v i : Ql l)) this
    simp only [map_smul, map_sum, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.coe_finset_sum,
      Finset.sum_apply, Module.Basis.repr_self] at h2
    push_cast at h2
    refine mul_left_cancel₀ (pow_ne_zero N (l_ne (l := l))) ?_
    rw [mul_apply, Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (h2.symm.trans ?_)
    · simp only [c, C, of_apply]; ring
    · by_cases h : i = j <;> simp [one_apply, Finsupp.single_apply, h, eq_comm]
  have hd : Module.finrank (OE E) L = d := by
    have := trace_mul_comm B C
    rw [BC, CB] at this
    simpa using this.symm
  let e := finCongr hd
  refine ⟨⟨C.submatrix e.symm id, B.submatrix id e.symm, by
    rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, CB]; simp, by
    rw [← submatrix_mul _ _ _ _ _ e.symm.bijective, BC]; simp⟩, fun x hx i j => ?_⟩
  have h3 := congrArg (C *ᵥ ·) (co ⟨_, stab x hx _ (b (e.symm j)).2⟩)
  simp only [mulVec_mulVec, CB, one_mulVec] at h3
  have h4 := congrFun h3 (e.symm i)
  have : (C.submatrix e.symm id * x * B.submatrix id e.symm) i j =
      ((C * x) *ᵥ (b (e.symm j) : Fin d → Ql l)) (e.symm i) := by
    simp [mul_apply, mulVec, dotProduct, B]
  change (C.submatrix e.symm id * x * B.submatrix id e.symm) i j ∈ _
  rw [this, ← h4]
  exact Subtype.prop _
end TameTaylorWilesSystems.UnitaryDatumConstruction₂
end
section

open scoped Matrix Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems
noncomputable section
namespace UnitaryDatumConstruction₂
variable {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) {I κ : Type} [Fintype I] [DecidableEq I] [Fintype κ]
  [DecidableEq κ] {n d : ℕ} (A : Matrix I (Fin n) ℂ) (A' : Matrix (Fin n) I ℂ) (M : Matrix κ (Fin d) ℂ)
  (M' : Matrix (Fin d) κ ℂ)

def Lm (v : Fin n × Fin d → Ql l) : I × κ → ℂ := (A ⊗ₖ M) *ᵥ (fun p => ι (v p))
def KroneckerTransport (w : I × κ → ℂ) : Fin n × Fin d → Ql l := fun p => ι.symm (((A' ⊗ₖ M') *ᵥ w) p)

theorem map_mulVec' {m o : Type} [Fintype o] (N : Matrix m o (Ql l)) (v : o → Ql l) :
    (fun p => ι ((N *ᵥ v) p)) = N.map ι *ᵥ fun p => ι (v p) := by
  ext p; simp [Matrix.mulVec, dotProduct, map_sum]

theorem Li_Lm_cancel (hA : A' * A = 1) (hM : M' * M = 1) (v : Fin n × Fin d → Ql l) :
    KroneckerTransport ι A' M' (Lm ι A M v) = v := by
  ext p; simp only [KroneckerTransport, Lm, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, hA, hM,
    Matrix.one_kronecker_one, Matrix.one_mulVec, RingEquiv.symm_apply_apply]

theorem apply_kroneckerTransport_cancel (hA : A * A' = 1) (hM : M * M' = 1) (w : I × κ → ℂ) : Lm ι A M (KroneckerTransport ι A' M' w) = w := by
  simp only [KroneckerTransport, Lm, RingEquiv.apply_symm_apply, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, hA, hM,
    Matrix.one_kronecker_one, Matrix.one_mulVec]

theorem Lm_inj (hA : A' * A = 1) (hM : M' * M = 1) {v v' : Fin n × Fin d → Ql l}
    (h : Lm ι A M v = Lm ι A M v') : v = v' := by
  rw [← Li_Lm_cancel ι A A' M M' hA hM v, h, Li_Lm_cancel ι A A' M M' hA hM]

theorem Lm_add (v v' : Fin n × Fin d → Ql l) : Lm ι A M (v + v') = Lm ι A M v + Lm ι A M v' := by
  simp only [Lm, Pi.add_apply, map_add, ← Matrix.mulVec_add]; rfl

theorem Lm_smul (c : Ql l) (v : Fin n × Fin d → Ql l) : Lm ι A M (c • v) = ι c • Lm ι A M v := by
  simp only [Lm, Pi.smul_apply, smul_eq_mul, map_mul, ← Matrix.mulVec_smul]; rfl

theorem Li_map_add (w w' : I × κ → ℂ) : KroneckerTransport ι A' M' (w + w') = KroneckerTransport ι A' M' w + KroneckerTransport ι A' M' w' := by
  ext p; simp [KroneckerTransport, Matrix.mulVec_add]

theorem Li_map_smul (c : ℂ) (w : I × κ → ℂ) : KroneckerTransport ι A' M' (c • w) = ι.symm c • KroneckerTransport ι A' M' w := by
  ext p; simp [KroneckerTransport, Matrix.mulVec_smul]

variable {Γ : Type} [Group Γ] (ξ : Γ →* Matrix (Fin d) (Fin d) (Ql l))
def Φ (f : Γ → Fin n × Fin d → Ql l) (g : Γ) : I × κ → ℂ :=
  Lm ι A M (((1 : Matrix (Fin n) (Fin n) (Ql l)) ⊗ₖ ξ g) *ᵥ f g)
def Ψ (F : Γ → I × κ → ℂ) (g : Γ) : Fin n × Fin d → Ql l :=
  ((1 : Matrix (Fin n) (Fin n) (Ql l)) ⊗ₖ ξ g⁻¹) *ᵥ KroneckerTransport ι A' M' (F g)

theorem kron_ξ (g h : Γ) : ((1 : Matrix (Fin n) (Fin n) (Ql l)) ⊗ₖ ξ g) * (1 ⊗ₖ ξ h) = 1 ⊗ₖ ξ (g * h) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, map_mul]

theorem Ψ_Φ (hA : A' * A = 1) (hM : M' * M = 1) (f : Γ → Fin n × Fin d → Ql l) :
    Ψ ι A' M' ξ (Φ ι A M ξ f) = f := by
  ext g p
  simp only [Ψ, Φ, Li_Lm_cancel ι A A' M M' hA hM, Matrix.mulVec_mulVec, kron_ξ, inv_mul_cancel, map_one,
    Matrix.one_kronecker_one, Matrix.one_mulVec]

theorem Φ_Ψ (hA : A * A' = 1) (hM : M * M' = 1) (F : Γ → I × κ → ℂ) : Φ ι A M ξ (Ψ ι A' M' ξ F) = F := by
  ext g p
  simp only [Ψ, Φ, Matrix.mulVec_mulVec, kron_ξ, mul_inv_cancel, map_one, Matrix.one_kronecker_one,
    Matrix.one_mulVec, apply_kroneckerTransport_cancel ι A A' M M' hA hM]

theorem Φ_add (f f' : Γ → Fin n × Fin d → Ql l) : Φ ι A M ξ (f + f') = Φ ι A M ξ f + Φ ι A M ξ f' := by
  ext g p; simp only [Φ, Pi.add_apply, Matrix.mulVec_add, Lm_add]

theorem Φ_smul (c : Ql l) (f : Γ → Fin n × Fin d → Ql l) : Φ ι A M ξ (c • f) = ι c • Φ ι A M ξ f := by
  ext g p; simp only [Φ, Pi.smul_apply, Matrix.mulVec_smul, Lm_smul]

theorem Ψ_add (F F' : Γ → I × κ → ℂ) : Ψ ι A' M' ξ (F + F') = Ψ ι A' M' ξ F + Ψ ι A' M' ξ F' := by
  ext g p; simp only [Ψ, Pi.add_apply, Li_map_add, Matrix.mulVec_add]

theorem Ψ_smul (c : ℂ) (F : Γ → I × κ → ℂ) : Ψ ι A' M' ξ (c • F) = ι.symm c • Ψ ι A' M' ξ F := by
  ext g p; simp only [Ψ, Pi.smul_apply, Li_map_smul, Matrix.mulVec_smul]

theorem Φ_act (f : Γ → Fin n × Fin d → Ql l) (h g : Γ) :
    Φ ι A M ξ (fun x => ((1 : Matrix (Fin n) (Fin n) (Ql l)) ⊗ₖ ξ h) *ᵥ f (x * h)) g = Φ ι A M ξ f (g * h) := by
  simp only [Φ, Matrix.mulVec_mulVec, kron_ξ]
theorem kron_map {m o m' o' : Type} (N1 : Matrix m o (Ql l)) (N2 : Matrix m' o' (Ql l)) :
    (N1 ⊗ₖ N2).map ι = N1.map ι ⊗ₖ N2.map ι := by
  ext ⟨a, b⟩ ⟨c, e⟩; simp [Matrix.kroneckerMap_apply, map_mul]

theorem Lm_mul (N1 : Matrix (Fin n) (Fin n) (Ql l)) (N2 : Matrix (Fin d) (Fin d) (Ql l)) (Q : Matrix I I ℂ)
    (R : Matrix κ κ ℂ) (h1 : A * N1.map ι = Q * A) (h2 : M * N2.map ι = R * M) (v : Fin n × Fin d → Ql l) :
    Lm ι A M ((N1 ⊗ₖ N2) *ᵥ v) = (Q ⊗ₖ R) *ᵥ Lm ι A M v := by
  simp only [Lm]
  rw [map_mulVec' ι, kron_map, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, h1, h2]

theorem Φ_left (γ : Γ) (R : Matrix κ κ ℂ) (hR : M * (ξ γ).map ι = R * M) (f : Γ → Fin n × Fin d → Ql l)
    (x : Γ) (hf : f (γ * x) = f x) :
    Φ ι A M ξ f (γ * x) = ((1 : Matrix I I ℂ) ⊗ₖ R) *ᵥ Φ ι A M ξ f x := by
  simp only [Φ, hf, ← kron_ξ, ← Matrix.mulVec_mulVec]
  exact Lm_mul ι A M 1 (ξ γ) 1 R (by simp) hR _

theorem Φ_left' (hA : A' * A = 1) (hM : M' * M = 1) (γ : Γ) (R : Matrix κ κ ℂ) (hR : M * (ξ γ).map ι = R * M)
    (f : Γ → Fin n × Fin d → Ql l) (x : Γ)
    (hf : Φ ι A M ξ f (γ * x) = ((1 : Matrix I I ℂ) ⊗ₖ R) *ᵥ Φ ι A M ξ f x) : f (γ * x) = f x := by
  have e : Lm ι A M (((1 : Matrix (Fin n) (Fin n) (Ql l)) ⊗ₖ ξ (γ * x)) *ᵥ f (γ * x)) =
      Lm ι A M (((1 : Matrix (Fin n) (Fin n) (Ql l)) ⊗ₖ ξ (γ * x)) *ᵥ f x) := by
    rw [show Lm ι A M (((1 : Matrix (Fin n) (Fin n) (Ql l)) ⊗ₖ ξ (γ * x)) *ᵥ f (γ * x)) = Φ ι A M ξ f (γ * x)
      from rfl, hf]
    simp only [Φ, ← kron_ξ, ← Matrix.mulVec_mulVec]
    exact (Lm_mul ι A M 1 (ξ γ) 1 R (by simp) hR _).symm
  have := Lm_inj ι A A' M M' hA hM e
  have h2 := congrArg (fun v => ((1 : Matrix (Fin n) (Fin n) (Ql l)) ⊗ₖ ξ (γ * x)⁻¹) *ᵥ v) this
  simpa only [Matrix.mulVec_mulVec, kron_ξ, inv_mul_cancel, map_one, Matrix.one_kronecker_one,
    Matrix.one_mulVec] using h2

theorem Φ_level (hA : A' * A = 1) (hM : M' * M = 1) (u : Γ) (P : Matrix (Fin n) (Fin n) (Ql l))
    (Q : Matrix I I ℂ) (hQ : A * P.map ι = Q * A) (f : Γ → Fin n × Fin d → Ql l) (x : Γ) :
    (P ⊗ₖ ξ u) *ᵥ f (x * u) = f x ↔
      Φ ι A M ξ f x = (Q ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ Φ ι A M ξ f (x * u) := by
  have key : Lm ι A M (((1 : Matrix (Fin n) (Fin n) (Ql l)) ⊗ₖ ξ x) *ᵥ ((P ⊗ₖ ξ u) *ᵥ f (x * u))) =
      (Q ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ Φ ι A M ξ f (x * u) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      show P ⊗ₖ (ξ x * ξ u) = (P ⊗ₖ (1 : Matrix (Fin d) (Fin d) (Ql l))) * (1 ⊗ₖ ξ (x * u)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, map_mul],
      ← Matrix.mulVec_mulVec]
    exact Lm_mul ι A M P 1 Q 1 hQ (by simp) _
  constructor
  · intro h; rw [← key, h]; rfl
  · intro h
    have e : Lm ι A M (((1 : Matrix (Fin n) (Fin n) (Ql l)) ⊗ₖ ξ x) *ᵥ ((P ⊗ₖ ξ u) *ᵥ f (x * u))) =
        Lm ι A M (((1 : Matrix (Fin n) (Fin n) (Ql l)) ⊗ₖ ξ x) *ᵥ f x) := by rw [key, ← h]; rfl
    have := Lm_inj ι A A' M M' hA hM e
    have h2 := congrArg (fun v => ((1 : Matrix (Fin n) (Fin n) (Ql l)) ⊗ₖ ξ x⁻¹) *ᵥ v) this
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, kron_ξ, inv_mul_cancel, map_one,
      Matrix.one_kronecker_one, Matrix.one_mul, Matrix.one_mulVec] at h2
    exact h2

end UnitaryDatumConstruction₂
end
end TameTaylorWilesSystems
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain
open scoped UnitaryBaseChange
open WeilDeligneTheory (Mat)
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ prG act)

namespace TameTaylorWilesSystems
noncomputable section
namespace UnitaryDatumConstruction₂
def GlobT2 : Prop := UnitaryBaseChange.ForAllDivisionAlgebraData fun E _ _ _ B _ _ _ _ _ N C S A =>
  ∀ (F : DefiniteUnitaryGroup.Frame N B C S), DefiniteUnitaryGroup.FrameFacts F → ∀ (l : UnitaryBaseChange.HighestWeightDatum A) (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)),
  UnitaryBaseChange.ConstA (C := C) l π → ∀ (Q : Finset (AdelicSymplecticBasics.Pl E)), (∀ w ∈ Q, ∀ w' ∈ Q, w' = AutomorphyLiftingStatement.conjPlace E w → w' = w) →
  ∀ (J : AdelicSymplecticBasics.Pl E → Subgroup (FiniteAdelicUnitaryGroup₄ B C)) (d : AdelicSymplecticBasics.Pl E → ℕ) (τ : ∀ w, J w →* Mat (d w) ℂ),
  (∀ w ∈ Q, J w ≤ F.K ⊓ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w ∧ IsCompact (J w : Set (FiniteAdelicUnitaryGroup₄ B C)) ∧ IsOpen {k : J w | τ w k = 1}) →
  (∀ w ∈ Q, ∃ j : (Fin (d w) → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ), j ≠ 0 ∧ (∀ y, j y ∈ π) ∧
    ∀ k : J w, ∀ y, j (τ w k *ᵥ y) = act UnitaryBaseChange.t1 (k : FiniteAdelicUnitaryGroup₄ B C) (j y)) →
  (∀ w, w ∉ Q → AutomorphyLiftingStatement.conjPlace E w ∉ Q → DefiniteUnitaryGroup.HasNonzeroFixedVector UnitaryBaseChange.t1 π (F.K ⊓ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w : Subgroup (FiniteAdelicUnitaryGroup₄ B C))) →
  ∃ j : ((∀ w : Q, Fin (d w)) → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ), j ≠ 0 ∧ (∀ y, j y ∈ π) ∧
    ∀ u ∈ F.K, ∀ k : ∀ w : Q, J w, (∀ w : Q, prG C w (k w : FiniteAdelicUnitaryGroup₄ B C) = prG C w u) → ∀ y,
      j ((Matrix.of fun a b => ∏ w : Q, τ w (k w) (a w) (b w)) *ᵥ y) = act UnitaryBaseChange.t1 u (j y)
end UnitaryDatumConstruction₂
end
end TameTaylorWilesSystems
end
