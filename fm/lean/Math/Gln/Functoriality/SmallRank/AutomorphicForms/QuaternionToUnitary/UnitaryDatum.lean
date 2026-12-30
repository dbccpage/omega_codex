import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.DefiniteUnitaryForms
import Gln.Functoriality.SmallRank.Statements.JacquetLanglands.Correspondence
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.AdmissibleSemisimple
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.StrongApproximation
import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.AbstractFlath
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.PlaceRepresentatives
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
section
open scoped NumberField Classical
open NumberField Matrix Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld Gal)
open AutomorphyLiftingStatement (conjPlace AdConj)
open AutomorphicRepresentationsGL (FiniteAdeles₄ Cusp Hecke)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands
section
variable {F L : Fld} [NumberField F] [NumberField L] [IsCMField L] [Algebra F L] (Q : Quat F) (C : AdConj L)
variable (L) in
abbrev ConstituentCharacterPairs : Type := {p : Submodule ℂ (FiniteAdelicGL2 F → ℂ) × Hecke L // Const Q.Γ p.1 ∧ Pair p.1 p.2}
structure UnitaryGroupTwoDatum where
  D : TameTaylorWilesSystems.Fac (PolarisedDeformation.kp L) L ∅ 2 (U2 C) (IntegralUnitaryLevel C)
  hp : ∀ w, D.p w = pw C w
  hi : ∀ w, conjPlace L w ≠ w → IsSplitPlaceEmbedding C w (D.i w)
  gd : ∀ w, TameTaylorWilesSystems.Gd (PolarisedDeformation.kp L) ∅ w ↔ conjPlace L w ≠ w
  ap : ∀ w w' : Pl L, TameTaylorWilesSystems.Apart (PolarisedDeformation.kp L) w w' ↔ w' ≠ w ∧ w' ≠ conjPlace L w
  cls : ∃ X : Finset (U2 C), ∀ x, ∃ δ ∈ Q.ΔU C, ∃ y ∈ X, ∃ u ∈ IntegralUnitaryLevel C, x = δ * y * u
  fin : ∀ x, Finite ↥(IntegralUnitaryLevel C ⊓ (Q.ΔU C).map (MulAut.conj x).toMonoidHom)
  tors : ∀ δ ∈ Q.ΔU C, ∀ p : ℕ, p.Prime → orderOf δ = p → (Gal (AutomorphyLiftingStatement.cyc p)).relIndex (Gal L) ≤ 2
  stab : ∀ (x : ConstituentCharacterPairs L Q) w, TameTaylorWilesSystems.Gd (PolarisedDeformation.kp L) ∅ w → ∀ h, ∀ f ∈ Res C x.1.1 x.1.2, RankTwoModularityLifting.tr D w h f ∈ Res C x.1.1 x.1.2
  span : ∀ S b (χ : ∀ w : TameTaylorWilesSystems.Pl L, Fin 2 → TameTaylorWilesSystems.Fv w → ℂ), TameTaylorWilesSystems.Adm (PolarisedDeformation.kp L) ∅ S b χ →
    RankTwoModularityLifting.ParahoricCharacterForms D (Q.ΔU C) S b χ ≤ ⨆ x : ConstituentCharacterPairs L Q, Res C x.1.1 x.1.2 ⊓ RankTwoModularityLifting.ParahoricCharacterForms D (Q.ΔU C) S b χ
variable {Q C}
def UnitaryGroupTwoDatum.toUnitaryDatum (d : UnitaryGroupTwoDatum Q C) : RankTwoModularityLifting.DefiniteUnitaryDatum₂ 2 L where
  Γ := U2 C
  Δ := Q.ΔU C
  U := IntegralUnitaryLevel C
  D := d.D
  cls := d.cls
  fin := d.fin
  tors := d.tors
  X := ConstituentCharacterPairs L Q
  V x := Res C x.1.1 x.1.2
  stab := d.stab
  span := d.span
end
def UnitaryGroupTwoDatumExists : Prop := ForAllCMExtensions fun _ _ _ _ _ _ C Q => Nonempty (UnitaryGroupTwoDatum Q C)
def Proj : Prop := ForAllTotallyRealQuaternion fun F _ _ Q => ∀ f ∈ FormsOfOpenLevel Q.Γ ℂ, f ≠ 0 → ∃ (σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ))
  (p : (FiniteAdelicGL2 F → ℂ) →ₗ[ℂ] (FiniteAdelicGL2 F → ℂ)), Const Q.Γ σ ∧ (∀ x ∈ FormsOfOpenLevel Q.Γ ℂ, p x ∈ σ ∧ ∀ g, p (SymplecticTransfer.rt g x) = SymplecticTransfer.rt g (p x)) ∧
    (∀ x ∈ σ, p x = x) ∧ p f ≠ 0
def QuaternionFixedVectorGlobalization : Prop := ForAllTotallyRealQuaternion fun F _ _ Q => ∀ σ, Const Q.Γ σ →
  (∃ ρ : ∀ v : Pl F, Rp (GLv (Fin 2) v), (∀ v, Loc σ v (ρ v)) ∧ ∀ᶠ v in cofinite, (ρ v).Sph) ∧
  (∀ v ρ, Loc σ v ρ → IsIsotypic₂ (localToFiniteAdelicGL2 v) σ ρ ∧ SymplecticTransfer.Admis ρ.π ∧ LocalHarmonicAnalysis.IsUnitarizableSmooth ρ.π ∧ (∀ ρ', Loc σ v ρ' ↔ ρ'.Good ∧ AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') ∧
    ∀ J : Subgroup (GLv (Fin 2) v), IsCompact (J : Set (GLv (Fin 2) v)) →
      (AutomorphicRepresentationsGL.Fixes ρ J ↔ ∃ f ∈ σ, f ≠ 0 ∧ ∀ k ∈ J, SymplecticTransfer.rt (localToFiniteAdelicGL2 v k) f = f)) ∧
  ∀ (K : ∀ v : Pl F, Subgroup (GLv (Fin 2) v)) (ρ : ∀ v : Pl F, Rp (GLv (Fin 2) v)), Lev K → (∀ v, Loc σ v (ρ v)) →
    (σ ⊓ FormsOfLevel₃ Q.Γ ℂ (productLevelSubgroup K) ≠ ⊥ ↔ ∀ v, AutomorphicRepresentationsGL.Fixes (ρ v) (K v))
end QuaternionJacquetLanglands
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.QuaternionGlobalVectors
open QuaternionJacquetLanglands.QuaternionInnerProduct
variable {Γ : Type} [Group Γ] {V : Submodule ℂ (Γ → ℂ)}
theorem rightTranslate_add₂ (g : Γ) (a b : Γ → ℂ) : SymplecticTransfer.rt g (a + b) = SymplecticTransfer.rt g a + SymplecticTransfer.rt g b := rfl
theorem rightTranslate_smul₂ (g : Γ) (c : ℂ) (a : Γ → ℂ) : SymplecticTransfer.rt g (c • a) = c • SymplecticTransfer.rt g a := rfl
theorem rightTranslate_rightTranslate₄ (g h : Γ) (a : Γ → ℂ) : SymplecticTransfer.rt g (SymplecticTransfer.rt h a) = SymplecticTransfer.rt (g * h) a := by
  funext x; simp [SymplecticTransfer.rt, mul_assoc]
theorem rightTranslate_one₅ (a : Γ → ℂ) : SymplecticTransfer.rt 1 a = a := by
  funext x; simp [SymplecticTransfer.rt]
def gen (f : Γ → ℂ) : Submodule ℂ (Γ → ℂ) := Submodule.span ℂ (Set.range fun g : Γ => SymplecticTransfer.rt g f)
theorem gen_st (f : Γ → ℂ) (g : Γ) : ∀ x ∈ gen f, SymplecticTransfer.rt g x ∈ gen f := fun x hx => by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨h, rfl⟩ := h
    exact Submodule.subset_span ⟨g * h, (rightTranslate_rightTranslate₄ g h f).symm⟩
  | zero => exact (show SymplecticTransfer.rt g (0 : Γ → ℂ) = 0 from rfl) ▸ Submodule.zero_mem _
  | add a b _ _ ha hb => rw [rightTranslate_add₂]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [rightTranslate_smul₂]; exact Submodule.smul_mem _ _ ha
theorem gen_le {f : Γ → ℂ} {W : Submodule ℂ (Γ → ℂ)} (hs : ∀ g, ∀ x ∈ W, SymplecticTransfer.rt g x ∈ W) (hf : f ∈ W) : gen f ≤ W :=
  Submodule.span_le.2 (Set.range_subset_iff.2 fun g => hs g f hf)
theorem self_gen (f : Γ → ℂ) : f ∈ gen f := Submodule.subset_span ⟨1, rightTranslate_one₅ f⟩
theorem proj_ext {A σ W' : Submodule ℂ (Γ → ℂ)} (hd : Disjoint σ W') (hA : σ ⊔ W' = A)
    (hσ : ∀ g, ∀ f ∈ σ, SymplecticTransfer.rt g f ∈ σ) (hW : ∀ g, ∀ f ∈ W', SymplecticTransfer.rt g f ∈ W') :
    ∃ p : (Γ → ℂ) →ₗ[ℂ] (Γ → ℂ), (∀ x ∈ A, p x ∈ σ ∧ ∀ g, p (SymplecticTransfer.rt g x) = SymplecticTransfer.rt g (p x)) ∧
      (∀ x ∈ σ, p x = x) ∧ ∀ x ∈ W', p x = 0 := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl A
  have hc : IsCompl σ (W' ⊔ C) := by
    refine ⟨Submodule.disjoint_def.2 fun x hx h => ?_, codisjoint_iff.2 ?_⟩
    · obtain ⟨w, hw, c, hc, rfl⟩ := Submodule.mem_sup.1 h
      have hcA : c ∈ A := by
        have : c = (w + c) - w := by abel
        rw [this, ← hA]
        exact Submodule.sub_mem _ (Submodule.mem_sup_left hx) (Submodule.mem_sup_right hw)
      have c0 : c = 0 := Submodule.disjoint_def.1 hC.disjoint c hcA hc
      subst c0
      rw [add_zero] at hx ⊢
      exact Submodule.disjoint_def.1 hd w hx hw
    · rw [← sup_assoc, hA]; exact hC.sup_eq_top
  let p : (Γ → ℂ) →ₗ[ℂ] (Γ → ℂ) := σ.subtype ∘ₗ σ.projectionOnto _ hc
  have p1 : ∀ x ∈ σ, p x = x := fun x hx => by
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hc ⟨x, hx⟩)
  have p0 : ∀ x ∈ W', p x = 0 := fun x hx => by
    have : x ∈ W' ⊔ C := Submodule.mem_sup_left hx
    exact congrArg Subtype.val ((Submodule.projectionOnto_apply_eq_zero_iff hc).2 this)
  refine ⟨p, fun x hx => ?_, p1, p0⟩
  subst hA
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  refine ⟨by rw [map_add, p1 a ha, p0 b hb, add_zero]; exact ha, fun g => ?_⟩
  rw [rightTranslate_add₂, map_add, map_add, p1 _ (hσ g a ha), p0 _ (hW g b hb), p1 a ha, p0 b hb, add_zero, add_zero]
end QuaternionJacquetLanglands.QuaternionGlobalVectors
namespace QuaternionJacquetLanglands
open QuaternionJacquetLanglands.QuaternionInnerProduct QuaternionJacquetLanglands.QuaternionGlobalVectors
theorem proj : FormsAdmissibleSemisimple → Proj := fun hS F _ _ _ Q f hf f0 => by
  obtain ⟨-, -, h3, -⟩ := hS F Q
  have st : ∀ g, ∀ x ∈ FormsOfOpenLevel Q.Γ ℂ, SymplecticTransfer.rt g x ∈ FormsOfOpenLevel Q.Γ ℂ := fun g _ hx => rt_mem_SF_complex Q.Γ hx g
  have hU : gen f ≤ FormsOfOpenLevel Q.Γ ℂ := gen_le st hf
  obtain ⟨σ, ⟨hσ, hσU⟩⟩ : ∃ σ, Const Q.Γ σ ∧ σ ≤ gen f := by
    by_contra hno
    have e : {σ | Const Q.Γ σ ∧ σ ≤ gen f} = ∅ := Set.eq_empty_of_forall_notMem fun σ h => hno ⟨σ, h⟩
    have := (h3 (gen f) hU (fun g => gen_st f g)).1
    rw [e, sSup_empty] at this
    exact f0 (by simpa using this (self_gen f))
  obtain ⟨W', -, hW, hd, hsup⟩ := (h3 σ hσ.1 hσ.2.2.1).2
  obtain ⟨p, a, b, c⟩ := proj_ext hd hsup hσ.2.2.1 hW
  refine ⟨σ, p, hσ, a, b, fun h => hσ.2.1 ?_⟩
  rw [← hsup] at hf
  obtain ⟨x, hx, w, hw, e⟩ := Submodule.mem_sup.1 hf
  have hx0 : x = 0 := by
    have := congrArg p e
    rwa [map_add, b x hx, c w hw, add_zero, h] at this
  have hfW : f ∈ W' := by rw [← e, hx0, zero_add]; exact hw
  exact eq_bot_iff.2 fun y hy => (Submodule.mem_bot ℂ).2 (Submodule.disjoint_def.1 hd y hy (gen_le hW hfW (hσU hy)))
end QuaternionJacquetLanglands
end
end
section
open scoped NumberField Classical Topology
open NumberField Matrix Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphyLiftingStatement (conjPlace AdConj)
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke ev)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.UnitaryRestriction
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
  (C : AdConj L) (Q : Quat F)
def AdelicConjugationConditions : Prop := Continuous C.c ∧ Continuous (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L) ∧
  Function.Injective (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L) ∧ (∀ x, C.c x = x ↔ x ∈ (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L).range) ∧
  (∀ V ∈ 𝓝 (1 : (FiniteAdeles₄ L)ˣ), ∃ V' ∈ 𝓝 (1 : (FiniteAdeles₄ F)ˣ), ∀ t ∈ V', (∃ z, bcI F L t = z * C.u z) → ∃ z ∈ V, bcI F L t = z * C.u z) ∧
  IsOpen (NormDeterminantSubgroup F C : Set (FiniteAdelicGL2 F)) ∧
  (∀ (d : FiniteAdelicGL2 F) (z : (FiniteAdeles₄ L)ˣ), bc F L d * GeneralLinearGroup.scalar _ z ∈ U2 C ↔
    bcI F L (GeneralLinearGroup.det d) * (z * C.u z) = 1) ∧
  (∀ g : U2 C, ∃ (d : FiniteAdelicGL2 F) (z : (FiniteAdeles₄ L)ˣ), g.1 = bc F L d * GeneralLinearGroup.scalar _ z ∧
    ∀ v : Pl F, (∀ w, WeilDeligneTheory.F.PlaceLiesOverAlong₂ (algebraMap F L) v w → pw C w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) ∧
      (conjPlace L w = w → ∃ b : 𝓞 L, w.valuation L (star (b : L) - b) = 1)) →
      SimpleTraceFormula.cp v d ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2) ∧ ∀ w, WeilDeligneTheory.F.PlaceLiesOverAlong₂ (algebraMap F L) v w → Valued.v (ev w z.val) = 1) ∧
  (∀ g : U2 C, g ∈ Q.ΔU C ↔ ∃ (d : Q.Dˣ) (a : (L : Type)ˣ),
    g.1 = bc F L (Q.u d) * GeneralLinearGroup.scalar _ (Units.map (algebraMap L (FiniteAdeles₄ L)).toMonoidHom a)) ∧
  ∀ d : Q.Dˣ, Q.u d ∈ NormDeterminantSubgroup F C → ∃ a : L, algebraMap F L (Q.reducedNorm₂ d) = a * star a
abbrev sc {R : Type} [CommRing R] : Rˣ →* GL (Fin 2) R := GeneralLinearGroup.scalar (Fin 2)
theorem sc_comm {R : Type} [CommRing R] (z : Rˣ) (x : GL (Fin 2) R) : x * sc z = sc z * x :=
  Units.ext (Matrix.scalar_commute (z : R) (fun _ => Commute.all _ _) x.val).symm.eq
variable {C Q}
def cz (C : AdConj L) (χ : Hecke L) : (FiniteAdeles₄ L)ˣ →* ℂˣ := (χ.χ.comp (MonoidHom.inr _ _)).comp C.u
theorem hecke_conj_unit_eq_cz (χ : Hecke L) (z) : χ.χ (1, C.u z) = cz C χ z := rfl
theorem baseChange_scalar₂ (t : (FiniteAdeles₄ F)ˣ) : bc F L (sc t) = sc (bcI F L t) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  show UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L ((sc t).val i j) = (sc (bcI F L t)).val i j
  by_cases h : i = j
  · subst h; simp [GeneralLinearGroup.scalar, bcI]
  · simp [GeneralLinearGroup.scalar, h]
theorem baseChange_val_apply (d : FiniteAdelicGL2 F) (i j) : (bc F L d).val i j = UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L (d.val i j) := rfl
theorem sc_apply {R : Type} [CommRing R] (z : Rˣ) (i j) : (sc z).val i j = if i = j then z.val else 0 := by
  by_cases h : i = j
  · subst h; simp [GeneralLinearGroup.scalar]
  · simp [GeneralLinearGroup.scalar, h]
theorem exists_scalar_of_bc_eq_sc (hi : Function.Injective (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L)) {x : FiniteAdelicGL2 F} {y : (FiniteAdeles₄ L)ˣ} (h : bc F L x = sc y) :
    ∃ t : (FiniteAdeles₄ F)ˣ, x = sc t ∧ bcI F L t = y := by
  have hm : ∀ (x : FiniteAdelicGL2 F) (y : (FiniteAdeles₄ L)ˣ), bc F L x = sc y → x.val 0 1 = 0 ∧ x.val 1 0 = 0 ∧ x.val 1 1 = x.val 0 0 ∧
      UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L (x.val 0 0) = y.val := fun x y h => by
    have e : ∀ i j, UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L (x.val i j) = if i = j then y.val else 0 := fun i j => by
      rw [← baseChange_val_apply, h, sc_apply]
    refine ⟨hi ?_, hi ?_, hi ?_, ?_⟩
    · rw [e, map_zero]; simp
    · rw [e, map_zero]; simp
    · rw [e, e]; simp
    · rw [e]; simp
  obtain ⟨a1, a2, a3, a4⟩ := hm x y h
  obtain ⟨b1, b2, b3, b4⟩ := hm x⁻¹ y⁻¹ (by rw [map_inv, h, map_inv])
  have hab : x.val 0 0 * (x⁻¹).val 0 0 = 1 := hi (by
    rw [map_mul, a4, b4, map_one]; simp)
  let t : (FiniteAdeles₄ F)ˣ := ⟨x.val 0 0, (x⁻¹).val 0 0, hab, by rw [mul_comm]; exact hab⟩
  refine ⟨t, Units.ext (Matrix.ext fun i j => ?_), Units.ext a4⟩
  rw [sc_apply]
  fin_cases i <;> fin_cases j <;> simp [a1, a2, a3, t]
theorem dec_diff (hi : Function.Injective (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L)) {d d' : FiniteAdelicGL2 F} {z z' : (FiniteAdeles₄ L)ˣ}
    (h : bc F L d * sc z = bc F L d' * sc z') : ∃ t : (FiniteAdeles₄ F)ˣ, d' = d * sc t ∧ z = bcI F L t * z' := by
  have e : bc F L (d⁻¹ * d') = sc (z * z'⁻¹) := by
    rw [map_mul, map_inv, map_mul, map_inv]
    have : bc F L d' = bc F L d * sc z * (sc z')⁻¹ := by rw [h]; simp
    rw [this]
    simp only [mul_assoc, inv_mul_cancel_left]
  obtain ⟨t, h1, h2⟩ := exists_scalar_of_bc_eq_sc hi e
  exact ⟨t, by rw [← h1]; simp, by rw [h2]; simp⟩
variable (χ : Hecke L)
theorem extension_rightTranslate {f : FiniteAdelicGL2 F → ℂ} {Φ : U2 C → ℂ} {g : U2 C} {d : FiniteAdelicGL2 F} {z : (FiniteAdeles₄ L)ˣ} (hE : Ext F C χ f Φ)
    (hg : g.1 = bc F L d * sc z) : Ext F C χ ((χ.χ (1, C.u z) : ℂ)⁻¹ • SymplecticTransfer.rt d f) (SymplecticTransfer.rt g Φ) := by
  intro x d' z' hx
  have e : (x * g).1 = bc F L (d' * d) * sc (z' * z) := by
    show x.1 * g.1 = _
    rw [hx, hg, map_mul, map_mul, mul_assoc, mul_assoc, ← mul_assoc (sc z'), ← sc_comm]
    simp only [mul_assoc]
  have h1 := hE (x * g) _ _ e
  show Φ (x * g) * _ = (χ.χ (1, C.u z) : ℂ)⁻¹ * f (d' * d)
  rw [← h1, hecke_conj_unit_eq_cz, hecke_conj_unit_eq_cz, hecke_conj_unit_eq_cz, map_mul, Units.val_mul]
  have : (cz C χ z : ℂ) ≠ 0 := Units.ne_zero _
  field_simp
theorem ext_uniq {f : FiniteAdelicGL2 F → ℂ} {Φ Φ' : U2 C → ℂ} (hd : ∀ g : U2 C, ∃ (d : FiniteAdelicGL2 F) (z : (FiniteAdeles₄ L)ˣ), g.1 = bc F L d * sc z)
    (h : Ext F C χ f Φ) (h' : Ext F C χ f Φ') : Φ = Φ' := funext fun g => by
  obtain ⟨d, z, e⟩ := hd g
  have := (h g d z e).trans (h' g d z e).symm
  exact mul_right_cancel₀ (Units.ne_zero _) this
theorem ext_add {f f' : FiniteAdelicGL2 F → ℂ} {Φ Φ' : U2 C → ℂ} (h : Ext F C χ f Φ) (h' : Ext F C χ f' Φ') :
    Ext F C χ (f + f') (Φ + Φ') := fun g d z e => by
  show (Φ g + Φ' g) * _ = f d + f' d
  rw [add_mul, h g d z e, h' g d z e]
theorem ext_smul (c : ℂ) {f : FiniteAdelicGL2 F → ℂ} {Φ : U2 C → ℂ} (h : Ext F C χ f Φ) : Ext F C χ (c • f) (c • Φ) :=
  fun g d z e => by
  show (c * Φ g) * _ = c * f d
  rw [mul_assoc, h g d z e]
theorem ext_zero : Ext F C χ (0 : FiniteAdelicGL2 F → ℂ) (0 : U2 C → ℂ) := fun g d z e => by simp
def Psi (dd : U2 C → FiniteAdelicGL2 F) (zz : U2 C → (FiniteAdeles₄ L)ˣ) : (FiniteAdelicGL2 F → ℂ) →ₗ[ℂ] (U2 C → ℂ) where
  toFun f g := f (dd g) * (cz C χ (zz g) : ℂ)⁻¹
  map_add' f f' := funext fun g => by simp [add_mul]
  map_smul' c f := funext fun g => by simp [mul_assoc]
theorem cz_bcI_eq (hc : ∀ x, C.c x = x ↔ x ∈ (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L).range) (t : (FiniteAdeles₄ F)ˣ) :
    cz C χ (bcI F L t) = χ.χ (1, bcI F L t) := by
  have : C.u (bcI F L t) = bcI F L t := Units.ext ((hc _).2 ⟨t.val, rfl⟩)
  rw [← hecke_conj_unit_eq_cz, this]
theorem ext_Psi (hi : Function.Injective (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L)) (hc : ∀ x, C.c x = x ↔ x ∈ (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L).range)
    {dd : U2 C → FiniteAdelicGL2 F} {zz : U2 C → (FiniteAdeles₄ L)ˣ} (hd : ∀ g : U2 C, g.1 = bc F L (dd g) * sc (zz g)) {f : FiniteAdelicGL2 F → ℂ}
    (hf : ∀ (t : (FiniteAdeles₄ F)ˣ) x, (χ.χ (1, bcI F L t) : ℂ) * f (x * sc t) = f x) : Ext F C χ f (Psi χ dd zz f) := by
  intro g d z e
  obtain ⟨t, h1, h2⟩ := dec_diff hi ((hd g).symm.trans e)
  show f (dd g) * (cz C χ (zz g) : ℂ)⁻¹ * (χ.χ (1, C.u z) : ℂ) = f d
  have h3 := hf t (dd g)
  rw [h1, h2, map_mul, cz_bcI_eq χ hc, hecke_conj_unit_eq_cz, Units.val_mul, ← h3]
  have a : (χ.χ (1, bcI F L t) : ℂ) ≠ 0 := Units.ne_zero _
  have b : (cz C χ z : ℂ) ≠ 0 := Units.ne_zero _
  field_simp
end QuaternionJacquetLanglands.UnitaryRestriction
end
end
section
open scoped Classical
open Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.QuaternionGlobalVectors
open QuaternionJacquetLanglands.QuaternionInnerProduct QuaternionJacquetLanglands.QuaternionStrongApproximation
section abs
variable {G U Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Y] [Module ℂ Y] {ρ : Representation ℂ G U} {τ : Representation ℂ G Y}
theorem mem_coinvariants_of_no_fixed_vector (hρ : SymplecticTransfer.Smooth ρ) {J : Subgroup G} (hJ : IsCompact (J : Set G))
    (hno : ∀ y, (∀ k ∈ J, ρ k y = y) → y = 0) (y : U) : y ∈ SymplecticTransfer.LB.cv ρ J := by
  obtain ⟨e, he, h⟩ := LocalHarmonicAnalysis.exists_fixed_average_mem_invariant hρ hJ (W := ⊤) (fun _ _ _ => trivial) (w := y) trivial
  have e0 : e = 0 := hno e he.2
  rw [← Submodule.Quotient.mk_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_
  have := h (φ ∘ₗ (SymplecticTransfer.LB.cv ρ J).mkQ) fun k hk x =>
    congrArg φ ((Submodule.Quotient.eq _).2 (SymplecticTransfer.LB.action_sub_mem_coinvariantsKer hk x))
  rw [e0, map_zero] at this
  exact this.symm
theorem fix_of_span (hρ : SymplecticTransfer.Smooth ρ) (hτ : SymplecticTransfer.Smooth τ) {J : Subgroup G} (hJ : IsCompact (J : Set G))
    (hs : Submodule.span ℂ {x | ∃ i : U →ₗ[ℂ] Y, (∀ g y, i (ρ g y) = τ g (i y)) ∧ ∃ y, x = i y} = ⊤)
    {x : Y} (hx : ∀ k ∈ J, τ k x = x) (x0 : x ≠ 0) : ∃ y, y ≠ 0 ∧ ∀ k ∈ J, ρ k y = y := by
  by_contra hno
  have hno' : ∀ y, (∀ k ∈ J, ρ k y = y) → y = 0 := fun y h => by
    by_contra y0
    exact hno ⟨y, y0, h⟩
  have hle : (⊤ : Submodule ℂ Y) ≤ SymplecticTransfer.LB.cv τ J := by
    rw [← hs]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, hi, y, rfl⟩
    have : SymplecticTransfer.LB.cv ρ J ≤ (SymplecticTransfer.LB.cv τ J).comap i := SymplecticTransfer.LB.coinvariantsKer_le₂ fun a ha ξ => by
      show i (ρ a ξ - ξ) ∈ SymplecticTransfer.LB.cv τ J
      rw [map_sub, hi]
      exact SymplecticTransfer.LB.action_sub_mem_coinvariantsKer ha _
    exact this (mem_coinvariants_of_no_fixed_vector hρ hJ hno' y)
  exact x0 (SymplecticTransfer.LB.eq_zero_of_fixed_of_mem_coinvariantsKer hτ hJ hx (hle trivial))
end abs
variable {F : Type} [Field F] [NumberField F]
theorem isot_of_span_eq_top {σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} {τ : Rp (FiniteAdelicGL2 F)} {j} (hM : Model σ τ j) {v : Pl F} {ρ : Rp (GLv (Fin 2) v)}
    (hs : Submodule.span ℂ {x | ∃ i : ρ.Y →ₗ[ℂ] τ.Y, (∀ g y, i (ρ.π g y) = τ.π (localToFiniteAdelicGL2 v g) (i y)) ∧ ∃ y, x = i y} = ⊤) :
    IsIsotypic₂ (localToFiniteAdelicGL2 v) σ ρ := by
  intro f hf
  rw [← hM.2.1] at hf
  obtain ⟨y, rfl⟩ := hf
  have h1 := Submodule.mem_map_of_mem (f := j) (hs ▸ Submodule.mem_top : y ∈ Submodule.span ℂ _)
  rw [Submodule.map_span] at h1
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨_, ⟨i, hi, y, rfl⟩, rfl⟩
  exact ⟨j ∘ₗ i, fun y => hM.2.1 ▸ LinearMap.mem_range_self _ _, fun g y => by
    simp only [LinearMap.comp_apply, hi, hM.2.2], y, rfl⟩
theorem injective_of_local_intertwiner_ne_zero {τ : Rp (FiniteAdelicGL2 F)} {v : Pl F} {ρ : Rp (GLv (Fin 2) v)} (hg : ρ.Good) {i : ρ.Y →ₗ[ℂ] τ.Y} (i0 : i ≠ 0)
    (hi : ∀ g y, i (ρ.π g y) = τ.π (localToFiniteAdelicGL2 v g) (i y)) : Function.Injective i := by
  rcases hg.2.2 (LinearMap.ker i) fun h ξ hξ => by
    rw [LinearMap.mem_ker] at hξ ⊢
    rw [hi, hξ, map_zero] with z | z
  · exact LinearMap.ker_eq_bot.1 z
  · exact absurd (LinearMap.ker_eq_top.1 z) i0
theorem fixes_iff {σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} {τ : Rp (FiniteAdelicGL2 F)} {j} (hM : Model σ τ j) (hG : τ.Good) {v : Pl F}
    {ρ : Rp (GLv (Fin 2) v)} (hL : IsLocalComponentOfRep τ v ρ)
    (hs : Submodule.span ℂ {x | ∃ i : ρ.Y →ₗ[ℂ] τ.Y, (∀ g y, i (ρ.π g y) = τ.π (localToFiniteAdelicGL2 v g) (i y)) ∧ ∃ y, x = i y} = ⊤)
    {J : Subgroup (GLv (Fin 2) v)} (hJ : IsCompact (J : Set (GLv (Fin 2) v))) :
    AutomorphicRepresentationsGL.Fixes ρ J ↔ ∃ f ∈ σ, f ≠ 0 ∧ ∀ k ∈ J, SymplecticTransfer.rt (localToFiniteAdelicGL2 v k) f = f := by
  constructor
  · rintro ⟨y, y0, hy⟩
    obtain ⟨hg, i, i0, hi⟩ := hL
    have inj := injective_of_local_intertwiner_ne_zero hg i0 hi
    refine ⟨j (i y), hM.2.1 ▸ LinearMap.mem_range_self _ _, fun h => y0 (inj (hM.1 ?_)), fun k hk => ?_⟩
    · rw [h, map_zero, map_zero]
    · rw [← hM.2.2, ← hi, hy k hk]
  · rintro ⟨f, hf, f0, hk⟩
    rw [← hM.2.1] at hf
    obtain ⟨x, rfl⟩ := hf
    exact fix_of_span (τ := (τ.π.comp (localToFiniteAdelicGL2 v) : Representation ℂ _ τ.Y)) hL.1.1 (LocalHarmonicAnalysis.smooth_comp_continuous_hom hG.1 (continuous_localEmbedding v)) hJ hs
      (fun k h => hM.1 (by
        show j (τ.π (localToFiniteAdelicGL2 v k) x) = j x
        rw [hM.2.2, hk k h])) (fun h => f0 (by rw [h, map_zero]))
end QuaternionJacquetLanglands.QuaternionGlobalVectors
end
end
section
open scoped Classical
open Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.QuaternionGlobalVectors
open QuaternionJacquetLanglands.QuaternionInnerProduct QuaternionJacquetLanglands.QuaternionStrongApproximation
variable {F : Type} [Field F] [NumberField F]
theorem mem_productLevel_iff₂ {K : ∀ v : Pl F, Subgroup (GLv (Fin 2) v)} {g : FiniteAdelicGL2 F} :
    g ∈ productLevelSubgroup K ↔ ∀ v, SimpleTraceFormula.cp v g ∈ K v ∧ SimpleTraceFormula.cp v g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2) := by
  simp [productLevelSubgroup, Subgroup.mem_iInf, Subgroup.mem_inf]
theorem localEmbedding_mem_productLevel {K : ∀ v : Pl F, Subgroup (GLv (Fin 2) v)} (hK : ∀ v, K v ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) {v : Pl F}
    {k : GLv (Fin 2) v} (hk : k ∈ K v) : localToFiniteAdelicGL2 v k ∈ productLevelSubgroup K := mem_productLevel_iff₂.2 fun u => by
  by_cases e : u = v
  · subst e
    rw [localComponent_localEmbedding_self₂]
    exact ⟨hk, hK _ hk⟩
  · rw [localComponent_localEmbedding_eq_one e]
    exact ⟨one_mem _, one_mem _⟩
theorem productLevel_le_of_factors_le {K : ∀ v : Pl F, Subgroup (GLv (Fin 2) v)} {S : Finset (Pl F)} {H : Subgroup (FiniteAdelicGL2 F)} (h1 : IntegralLevelAwayFrom S ≤ H)
    (h2 : ∀ v ∈ S, ∀ k ∈ K v, localToFiniteAdelicGL2 v k ∈ H) : productLevelSubgroup K ≤ H := by
  have key : ∀ A : Finset (Pl F), A ⊆ S → ∀ g : FiniteAdelicGL2 F, (∀ v ∈ A, SimpleTraceFormula.cp v g ∈ K v) → (∀ v ∈ S, v ∉ A → SimpleTraceFormula.cp v g = 1) →
      (∀ v ∉ S, SimpleTraceFormula.cp v g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) → g ∈ H := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro _ g _ b c
      refine h1 (mem_productLevel_iff₂.2 fun v => ?_)
      by_cases hv : v ∈ S
      · rw [b v hv (by simp)]
        exact ⟨one_mem _, one_mem _⟩
      · simpa [hv] using c v hv
    | insert a A ha ih =>
      intro hA g x b c
      have haS : a ∈ S := hA (Finset.mem_insert_self _ _)
      have e : ∀ u, u ≠ a → SimpleTraceFormula.cp u (g * (localToFiniteAdelicGL2 a (SimpleTraceFormula.cp a g))⁻¹) = SimpleTraceFormula.cp u g := fun u hu => by
        rw [map_mul, map_inv, localComponent_localEmbedding_eq_one hu, inv_one, mul_one]
      have e' : SimpleTraceFormula.cp a (g * (localToFiniteAdelicGL2 a (SimpleTraceFormula.cp a g))⁻¹) = 1 := by
        rw [map_mul, map_inv, localComponent_localEmbedding_self₂, mul_inv_cancel]
      have h3 : g * (localToFiniteAdelicGL2 a (SimpleTraceFormula.cp a g))⁻¹ ∈ H := by
        refine ih (fun u hu => hA (Finset.mem_insert_of_mem hu)) _ (fun v hv => ?_) (fun v hv hn => ?_) (fun v hv => ?_)
        · rw [e v (fun h => ha (h ▸ hv))]
          exact x v (Finset.mem_insert_of_mem hv)
        · by_cases hva : v = a
          · subst hva; exact e'
          · rw [e v hva]
            exact b v hv (by simp [hva, hn])
        · rw [e v (fun h => hv (h ▸ haS))]
          exact c v hv
      have : g = g * (localToFiniteAdelicGL2 a (SimpleTraceFormula.cp a g))⁻¹ * localToFiniteAdelicGL2 a (SimpleTraceFormula.cp a g) := by group
      rw [this]
      exact mul_mem h3 (h2 a haS _ (x a (Finset.mem_insert_self _ _)))
  intro g hg
  have := mem_productLevel_iff₂.1 hg
  exact key S subset_rfl g (fun v _ => (this v).1) (fun v h h' => absurd h h') fun v _ => (this v).2
end QuaternionJacquetLanglands.QuaternionGlobalVectors
namespace QuaternionJacquetLanglands
open QuaternionJacquetLanglands.QuaternionInnerProduct QuaternionJacquetLanglands.QuaternionStrongApproximation QuaternionJacquetLanglands.QuaternionGlobalVectors
theorem fixed_vector_globalization_of_semisimple : FormsAdmissibleSemisimple → FlG → QuaternionFixedVectorGlobalization := fun hS hF F _ _ _ Q σ hσ => by
  obtain ⟨-, -, -, h4⟩ := hS F Q
  obtain ⟨⟨τ, j, hM, hG, hA, hU, hL⟩, -⟩ := h4 σ hσ
  obtain ⟨f1, f2, f3⟩ := hF F τ hG hA
  have c2 : ∀ v ρ, Loc σ v ρ → IsIsotypic₂ (localToFiniteAdelicGL2 v) σ ρ ∧ SymplecticTransfer.Admis ρ.π ∧ LocalHarmonicAnalysis.IsUnitarizableSmooth ρ.π ∧ (∀ ρ', Loc σ v ρ' ↔ ρ'.Good ∧ AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') ∧
      ∀ J : Subgroup (GLv (Fin 2) v), IsCompact (J : Set (GLv (Fin 2) v)) →
        (AutomorphicRepresentationsGL.Fixes ρ J ↔ ∃ f ∈ σ, f ≠ 0 ∧ ∀ k ∈ J, SymplecticTransfer.rt (localToFiniteAdelicGL2 v k) f = f) := fun v ρ hl => by
    have hr := (hL v ρ).1 hl
    obtain ⟨a, b, c, d⟩ := f2 v ρ hr
    refine ⟨isot_of_span_eq_top hM d, a, b hU, fun ρ' => ⟨fun h => ⟨h.1, c ρ' ((hL v ρ').1 h)⟩, ?_⟩, fun J hJ => fixes_iff hM hG hr d hJ⟩
    rintro ⟨g, e, he⟩
    obtain ⟨-, i, i0, hi, hi'⟩ := hl
    refine ⟨g, i ∘ₗ e.symm.toLinearMap, fun h => i0 (LinearMap.ext fun y => ?_), fun y => hi _, fun k y => ?_⟩
    · simpa using LinearMap.congr_fun h (e y)
    · have : e.symm (ρ'.π k y) = ρ.π k (e.symm y) := e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, this, hi']
  refine ⟨f1.imp fun ρ h => ⟨fun v => (hL v _).2 (h.1 v), h.2⟩, c2, fun K ρ hK hρ => ⟨fun hne v => ?_, fun hfx => ?_⟩⟩
  · obtain ⟨f, hf, f0⟩ := Submodule.ne_bot_iff _ |>.1 hne
    have hc : IsCompact (K v : Set (GLv (Fin 2) v)) := SymplecticTransfer.integralGLSubgroup_compact.of_isClosed_subset
      (Subgroup.isClosed_of_isOpen _ (hK.1 v).1) (hK.1 v).2
    refine ((c2 v _ (hρ v)).2.2.2.2 _ hc).2 ⟨f, hf.1, f0, fun k hk => funext fun x => ?_⟩
    exact hf.2.2 _ (localEmbedding_mem_productLevel (fun v => (hK.1 v).2) hk) x
  · have hr : ∀ v, IsLocalComponentOfRep τ v (ρ v) := fun v => (hL v _).1 (hρ v)
    obtain ⟨ρ0, h0, h0s⟩ := f1
    have fin : {v | K v ≠ SymplecticTransfer.IntegralGLSubgroup v (Fin 2) ∨ ¬ (ρ v).Sph}.Finite := by
      have h1 := eventually_cofinite.1 hK.2
      have h2 : {v | ¬ (ρ v).Sph}.Finite := eventually_cofinite.1 (h0s.mono fun v ⟨y, y0, hy⟩ => by
        obtain ⟨e, he⟩ := (f2 v _ (h0 v)).2.2.1 _ (hr v)
        exact ⟨e y, fun h => y0 (e.injective (by rw [h, map_zero])), fun k hk => by rw [← he, hy k hk]⟩)
      exact (h1.union h2).subset fun v h => h
    obtain ⟨T, -, T0, Tr, Te⟩ := (f3 ρ hr).1 fin.toFinset fun v hv => by
      by_contra hn
      exact hv (fin.mem_toFinset.2 (.inr hn))
    choose y y0 hy using hfx
    let y' : ∀ v : fin.toFinset, (ρ v.1).Y := fun v => y v.1
    have x0 : T y' ≠ 0 := T0 _ fun v => y0 v.1
    have fxK := (Tr (T y')).1 ⟨PiTensorProduct.tprod ℂ y', PiTensorProduct.lift.tprod _⟩
    let H : Subgroup (FiniteAdelicGL2 F) :=
      { carrier := {g | τ.π g (T y') = T y'}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by
          show τ.π (a * b) _ = _
          rw [map_mul, Module.End.mul_apply, show τ.π b (T y') = T y' from hb, show τ.π a (T y') = T y' from ha]
        inv_mem' := fun {a} ha => by
          show τ.π a⁻¹ _ = _
          conv_lhs => rw [← show τ.π a (T y') = T y' from ha]
          rw [← Module.End.mul_apply, ← map_mul]; simp }
    have hH : productLevelSubgroup K ≤ H := productLevel_le_of_factors_le (S := fin.toFinset) fxK fun v hv k hk => by
      have := Te y' ⟨v, hv⟩ k
      rw [show (ρ v).π k (y' ⟨v, hv⟩) = y' ⟨v, hv⟩ from hy v k hk, Function.update_eq_self] at this
      exact this.symm
    refine (Submodule.ne_bot_iff _).2 ⟨j (T y'), ⟨hM.2.1 ▸ LinearMap.mem_range_self _ _, ?_, fun k hk x => ?_⟩, fun h => x0 (hM.1 (by rw [h, map_zero]))⟩
    · exact left_invariant_of_mem_formsOfOpenLevel Q.Γ (hσ.1 (hM.2.1 ▸ LinearMap.mem_range_self _ _))
    · have := hM.2.2 k (T y')
      rw [show τ.π k (T y') = T y' from hH hk] at this
      exact (congrFun this x).symm
end QuaternionJacquetLanglands
end
end
section
open scoped NumberField Classical Pointwise
open NumberField Matrix CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace QuaternionJacquetLanglands.UnitaryDatumLevels
section places
variable {L : Fld} [NumberField L] [IsCMField L]
theorem base_subfield_le : PolarisedDeformation.kp L ≤ L := inf_le_left
theorem same_iff {w w' : TameTaylorWilesSystems.Pl L} {P P' : Ideal Zb} (o : TameTaylorWilesSystems.Ov w P) (o' : TameTaylorWilesSystems.Ov w' P') :
    Same (PolarisedDeformation.kp L) P P' ↔ w' = w ∨ w' = conjPlace L w := by
  obtain ⟨s, hs, hk⟩ := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.exists_s L
  rw [PolarisedDeformation.kb.maximalReal_eq_maximalReal L] at hs
  refine ⟨?_, ?_⟩
  · rintro ⟨g, hg, rfl⟩
    by_cases h' : g ∈ Gal L
    · exact .inl (IsDedekindDomain.HeightOneSpectrum.ext (by rw [← o.2, ← o'.2]; exact (Same.under ⟨g, h', rfl⟩).symm))
    · exact .inr (by
        rw [← UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply]; exact IsDedekindDomain.HeightOneSpectrum.ext (o'.2.symm.trans (TameTaylorWilesSystems.UnitaryDatumConstruction₂.liesOver_conjPlace_smul o hg h').2))
  · have := o.1; have := o'.1
    rintro (rfl | rfl)
    · obtain ⟨g, hg, e⟩ := trans_primes L P P' (o.2.trans o'.2.symm)
      exact ⟨g, Gal_anti base_subfield_le hg, e⟩
    · have o2 := TameTaylorWilesSystems.UnitaryDatumConstruction₂.liesOver_conjPlace_smul o hs hk
      have := o2.1
      obtain ⟨g, hg, e⟩ := trans_primes L (s • P) P' (by rw [o2.2, o'.2, UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply])
      exact ⟨g * s, mul_mem (Gal_anti base_subfield_le hg) hs, by rw [mul_smul, e]⟩
theorem exists_prime_over_place₃ (w : TameTaylorWilesSystems.Pl L) : ∃ P, TameTaylorWilesSystems.Ov w P :=
  let ⟨P, a, b⟩ := WeilDeligneTheory.exists_over L w; ⟨P, a, b⟩
theorem spl_iff {w : TameTaylorWilesSystems.Pl L} {P : Ideal Zb} (o : TameTaylorWilesSystems.Ov w P) : PolarisedDeformation.Spl L P ↔ conjPlace L w ≠ w := by
  obtain ⟨hP, rfl⟩ := (TameTaylorWilesSystems.UnitaryDatumConstruction₂.liesOver_iff_exists w P).1 o
  rw [PolarisedDeformation.ke.spl_iff L P hP, ← UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply]; rfl
theorem goodPlace_iff_conjPlace_ne (w : TameTaylorWilesSystems.Pl L) : TameTaylorWilesSystems.Gd (PolarisedDeformation.kp L) ∅ w ↔ conjPlace L w ≠ w := by
  obtain ⟨P, o⟩ := exists_prime_over_place₃ w
  refine ⟨fun h => (spl_iff o).1 (h P o).2, fun h P' o' => ⟨fun _ h' => by simp at h', (spl_iff o').2 h⟩⟩
theorem apart_iff (w w' : TameTaylorWilesSystems.Pl L) : TameTaylorWilesSystems.Apart (PolarisedDeformation.kp L) w w' ↔ w' ≠ w ∧ w' ≠ conjPlace L w := by
  obtain ⟨P, o⟩ := exists_prime_over_place₃ w
  obtain ⟨P', o'⟩ := exists_prime_over_place₃ w'
  refine ⟨fun h => ?_, fun h Q Q' q q' s => ?_⟩
  · refine ⟨fun e => h P P' o o' ((same_iff o o').2 (.inl e)), fun e => h P P' o o' ((same_iff o o').2 (.inr e))⟩
  · rcases (same_iff q q').1 s with e | e
    exacts [h.1 e, h.2 e]
end places
section tors
variable {L : Fld}
theorem relIndex_le (q : L[X]) (q0 : q ≠ 0) (hd : q.natDegree ≤ 2) {p : ℕ} (hp : p.Prime) {ζ : Qb}
    (hζ : aeval ζ q = 0) (z1 : ζ ^ p = 1) (z2 : ζ ≠ 1) : (Gal (cyc p)).relIndex (Gal L) ≤ 2 := by
  have := Fact.mk hp
  have pr : IsPrimitiveRoot ζ p := (orderOf_eq_prime z1 z2) ▸ IsPrimitiveRoot.orderOf ζ
  have fix : ∀ g : G, g ζ = ζ → g ∈ Gal (cyc p) := fun g hg => by
    have : cyc p ≤ IntermediateField.fixedField (Subgroup.zpowers g) := IntermediateField.adjoin_le_iff.2
      fun z hz => by
        have := NeZero.mk hp.ne_zero
        obtain ⟨i, -, rfl⟩ := pr.eq_pow_of_pow_eq_one hz
        refine pow_mem ((IntermediateField.mem_fixedField_iff _ _).2 fun f hf => ?_) i
        exact (Subgroup.zpowers_le (H := MulAction.stabilizer G ζ)).2 hg hf
    exact fun x => (IntermediateField.mem_fixedField_iff _ _).1 (this x.2) g (Subgroup.mem_zpowers g)
  have rt : ∀ g : Gal L, g.1 ζ ∈ (q.aroots Qb).toFinset := fun g => by
    rw [Multiset.mem_toFinset, mem_aroots]
    refine ⟨q0, ?_⟩
    let f : Qb →ₐ[L] Qb := { g.1.toRingEquiv.toRingHom with commutes' := fun x => g.2 x }
    exact (aeval_algHom_apply f ζ q).trans (by rw [hζ, map_zero])
  let F : Gal L ⧸ (Gal (cyc p)).subgroupOf (Gal L) → (q.aroots Qb).toFinset := fun c => ⟨_, rt c.out⟩
  have Fi : Function.Injective F := fun c c' h => by
    rw [← c.out_eq, ← c'.out_eq]
    refine Quotient.sound (QuotientGroup.leftRel_apply.2 (Subgroup.mem_subgroupOf.2 (fix _ ?_)))
    have h' : (c.out : G) ζ = (c'.out : G) ζ := congrArg Subtype.val h
    simp [← h']
  calc _ ≤ Nat.card (q.aroots Qb).toFinset := Nat.card_le_card_of_injective F Fi
    _ ≤ 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans hd))
def qp (t n : L) : L[X] := X ^ 2 - C t * X + C n
theorem quadraticPoly_monic₂ (t n : L) : (qp t n).Monic := by
  have : (qp t n) = X ^ 2 + (C (-t) * X + C n) := by simp only [qp, C_neg]; ring
  rw [this]
  exact monic_X_pow_add (degree_linear_le.trans_lt (by norm_num))
theorem quadraticPoly_natDegree_le_two (t n : L) : (qp t n).natDegree ≤ 2 := by
  simp only [qp]; compute_degree
theorem exists_root {E : Type} [Field E] [Algebra L E] (t n : L) (A : Matrix (Fin 2) (Fin 2) E)
    (ht : A.trace = algebraMap L E t) (hn : A.det = algebraMap L E n) {p : ℕ} (hp : p.Prime)
    (h1 : A ^ p = 1) (h2 : A ≠ 1) : ∃ ζ : Qb, aeval ζ (qp t n) = 0 ∧ ζ ^ p = 1 ∧ ζ ≠ 1 := by
  by_contra hc
  push Not at hc
  set Φ : L[X] := ∑ i ∈ Finset.range p, X ^ i with hΦ
  have ev : ∀ a : Qb, aeval a Φ = ∑ i ∈ Finset.range p, a ^ i := fun a => by simp [hΦ]
  have co : IsCoprime (qp t n) Φ := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed L Qb _ _).2 fun a => by
    by_cases h : aeval a (qp t n) = 0
    · refine .inr fun e => ?_
      rw [ev] at e
      have e1 : a ^ p = 1 := by
        have := geom_sum_mul a p
        rw [e, zero_mul] at this
        exact (sub_eq_zero.1 this.symm)
      have := hc a h e1
      rw [this] at e
      simp at e
      exact hp.ne_zero e
    · exact .inl h
  obtain ⟨u, v, e⟩ := co
  have q0 : aeval A (qp t n) = 0 := by
    have e1 : (qp t n).map (algebraMap L E) = A.charpoly := by
      rw [Matrix.charpoly_fin_two, ht, hn]; simp [qp]
    rw [← aeval_map_algebraMap E, e1]
    exact Matrix.aeval_self_charpoly A
  have hB : aeval A Φ * (A - 1) = 0 := by
    have : aeval A Φ = ∑ i ∈ Finset.range p, A ^ i := by simp [hΦ]
    rw [this, geom_sum_mul, h1, sub_self]
  have := congrArg (aeval A) e
  rw [map_add, map_mul, map_mul, q0, mul_zero, zero_add, map_one] at this
  refine h2 (sub_eq_zero.1 ?_)
  calc A - 1 = (aeval A v * aeval A Φ) * (A - 1) := by rw [this, one_mul]
    _ = 0 := by rw [mul_assoc, hB, mul_zero]
end tors
end QuaternionJacquetLanglands.UnitaryDatumLevels
end
end
section
open scoped NumberField Classical
open NumberField Matrix CharactersWithLocalConditions AutomorphyLiftingStatement
open AutomorphicComparison (GLv)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace QuaternionJacquetLanglands
namespace UnitaryDatumLevels
section
variable {F L : Fld} [NumberField F] [NumberField L] [IsCMField L] [Algebra F L] {C : AdConj L} {Q : Quat F}
def iM (hI : ∀ w : AdelicSymplecticBasics.Pl L, conjPlace L w ≠ w → ∃ i, IsSplitPlaceEmbedding C w i) (w : TameTaylorWilesSystems.Pl L) : TameTaylorWilesSystems.Gv w 2 →* U2 C :=
  if h : conjPlace L w ≠ w then Classical.choose (hI w h) else 1
theorem iM_spec (hI : ∀ w : AdelicSymplecticBasics.Pl L, conjPlace L w ≠ w → ∃ i, IsSplitPlaceEmbedding C w i) {w : TameTaylorWilesSystems.Pl L} (h : conjPlace L w ≠ w) :
    IsSplitPlaceEmbedding C w (iM hI w) := by
  rw [iM, dif_pos h]; exact Classical.choose_spec (hI w h)
def fac (hI : ∀ w : AdelicSymplecticBasics.Pl L, conjPlace L w ≠ w → ∃ i, IsSplitPlaceEmbedding C w i)
    (hK : ∀ g, g ∈ IntegralUnitaryLevel C ↔ ∀ w, pw C w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2))
    (hA : ∀ w : AdelicSymplecticBasics.Pl L, conjPlace L w ≠ w → ∀ i, IsSplitPlaceEmbedding C w i → (∀ g h, pw C w g = 1 → Commute g (i h)) ∧
      ∀ h ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2), i h ∈ IntegralUnitaryLevel C) : TameTaylorWilesSystems.Fac (PolarisedDeformation.kp L) L ∅ 2 (U2 C) (IntegralUnitaryLevel C) where
  i := iM hI
  p := pw C
  pi w h x := (iM_spec hI ((goodPlace_iff_conjPlace_ne w).1 h) x).1
  po w w' h _ a x := (iM_spec hI ((goodPlace_iff_conjPlace_ne w).1 h) x).2 w' ((apart_iff w w').1 a).1 ((apart_iff w w').1 a).2
  cm w h g x e := (hA w ((goodPlace_iff_conjPlace_ne w).1 h) _ (iM_spec hI ((goodPlace_iff_conjPlace_ne w).1 h))).1 g x e
  pU w _ u hu := by rw [TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃]; exact (hK u).1 hu w
  iU w h x hx := (hA w ((goodPlace_iff_conjPlace_ne w).1 h) _ (iM_spec hI ((goodPlace_iff_conjPlace_ne w).1 h))).2 x (by rwa [TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃] at hx)
theorem continuous_unitaryComponent₂ (w : AdelicSymplecticBasics.Pl L) : Continuous (pw C w) :=
  (AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ (ι := Fin 2) w).comp continuous_subtype_val
theorem fin_of (c : IsCompact (IntegralUnitaryLevel C : Set (U2 C))) (hf : ∀ A : Set (U2 C), IsCompact A → (A ∩ Q.ΔU C).Finite) (x : U2 C) :
    Finite ↥(IntegralUnitaryLevel C ⊓ (Q.ΔU C).map (MulAut.conj x).toMonoidHom) := by
  have hc : IsCompact ((fun y => x⁻¹ * y * x) '' (IntegralUnitaryLevel C : Set (U2 C))) := c.image (by fun_prop)
  refine Set.finite_coe_iff.2 (((hf _ hc).image fun d => x * d * x⁻¹).subset ?_)
  rintro _ ⟨h1, d, hd, rfl⟩
  exact ⟨d, ⟨⟨_, h1, by simp [mul_assoc]⟩, hd⟩, by simp⟩
theorem tors_of (h : ∀ δ ∈ Q.ΔU C, (∀ w, pw C w δ = 1 → δ = 1) ∧ ∃ t n : L, δ.1.val.trace = algebraMap L _ t ∧
    δ.1.val.det = algebraMap L _ n) (δ : U2 C) (hδ : δ ∈ Q.ΔU C) (p : ℕ) (hp : p.Prime) (ho : orderOf δ = p) :
    (Gal (cyc p)).relIndex (Gal L) ≤ 2 := by
  obtain ⟨h1, t, n, ht, hn⟩ := h δ hδ
  obtain ⟨w⟩ : Nonempty (AdelicSymplecticBasics.Pl L) := by
    obtain ⟨M, hM⟩ := Ideal.exists_maximal (𝓞 L)
    exact ⟨⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField L)⟩⟩
  have e : (pw C w δ).val = δ.1.val.map (AutomorphicRepresentationsGL.ev w) := rfl
  have a1 : (pw C w δ).val ^ p = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, ← ho, pow_orderOf_eq_one, map_one]; rfl
  have a2 : (pw C w δ).val ≠ 1 := fun e1 => by
    have := h1 w (Units.ext e1)
    rw [this, orderOf_one] at ho
    exact hp.one_lt.ne ho
  have a3 : (pw C w δ).val.trace = algebraMap L (AdelicSymplecticBasics.Fv L w) t := by
    have e3 : (δ.1.val.map (AutomorphicRepresentationsGL.ev w)).trace = AutomorphicRepresentationsGL.ev w δ.1.val.trace := by
      simp [Matrix.trace, Fin.sum_univ_two]
    rw [e, e3, ht]; rfl
  have a4 : (pw C w δ).val.det = algebraMap L (AdelicSymplecticBasics.Fv L w) n := by
    have e4 := (RingHom.map_det (AutomorphicRepresentationsGL.ev w) δ.1.val).symm
    simp only [RingHom.mapMatrix_apply] at e4
    rw [e, e4, hn]; rfl
  obtain ⟨ζ, z0, z1, z2⟩ := exists_root t n _ a3 a4 hp a1 a2
  exact relIndex_le _ (quadraticPoly_monic₂ t n).ne_zero (quadraticPoly_natDegree_le_two t n) hp z0 z1 z2
theorem formsOfOpenLevel_le_formsOfLevel_bot : FormsOfOpenLevel (Q.ΔU C) ℂ ≤ FormsOfLevel₃ (Q.ΔU C) ℂ ⊥ :=
  iSup₂_le fun K _ f hf => ⟨hf.1, fun k hk x => by rw [Subgroup.mem_bot.1 hk, mul_one]⟩
theorem lev_open {D : TameTaylorWilesSystems.Fac (PolarisedDeformation.kp L) L ∅ 2 (U2 C) (IntegralUnitaryLevel C)} (hp : ∀ w, D.p w = pw C w) (o : IsOpen (IntegralUnitaryLevel C : Set (U2 C)))
    {S : Finset (TameTaylorWilesSystems.Pl L)} {b : TameTaylorWilesSystems.Pl L → Fin 2 → ℕ} {χ : ∀ w : TameTaylorWilesSystems.Pl L, Fin 2 → TameTaylorWilesSystems.Fv w → ℂ}
    (h : TameTaylorWilesSystems.Adm (PolarisedDeformation.kp L) ∅ S b χ) : ∃ K' : Subgroup (U2 C), IsOpen (K' : Set (U2 C)) ∧ K' ≤ D.lev S b ∧
      ∀ k ∈ K', ∏ w ∈ S, TameTaylorWilesSystems.chB w (b w) (χ w) (D.p w k) = 1 := by
  have kp := fun w (hw : w ∈ S) => TameTaylorWilesSystems.S1.principalCongruence_le_parahoric_and_char_eq_one TameTaylorWilesSystems.ParahoricHeckeTheory.finIdx (b w) (χ w) (h.1 w hw).2.2.2
  refine ⟨IntegralUnitaryLevel C ⊓ ⨅ w ∈ S, (SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin 2) 1).comap (pw C w), ?_, ?_, ?_⟩
  · have e : ((IntegralUnitaryLevel C ⊓ ⨅ w ∈ S, (SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin 2) 1).comap (pw C w) : Subgroup (U2 C)) : Set (U2 C)) =
        (IntegralUnitaryLevel C : Set (U2 C)) ∩ ⋂ w ∈ S, pw C w ⁻¹' (SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin 2) 1 : Set _) := by
      ext x; simp [Subgroup.mem_iInf]
    rw [e]
    exact o.inter (S.finite_toSet.isOpen_biInter fun w _ => TameTaylorWilesSystems.S1.isOpen_principalCongruenceGL_one.preimage (continuous_unitaryComponent₂ w))
  · refine inf_le_inf_left _ (le_iInf₂ fun w hw => iInf₂_le_of_le w hw ?_)
    rw [hp]
    exact Subgroup.comap_mono (TameTaylorWilesSystems.S1.principalCongruenceGL_one_le.trans (kp w hw).1)
  · intro k hk
    refine Finset.prod_eq_one fun w hw => (kp w hw).2 _ (TameTaylorWilesSystems.S1.principalCongruenceGL_one_le ?_)
    rw [hp]
    exact (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hk.2 w) hw)
theorem span_of {D : TameTaylorWilesSystems.Fac (PolarisedDeformation.kp L) L ∅ 2 (U2 C) (IntegralUnitaryLevel C)} (hp : ∀ w, D.p w = pw C w) (o : IsOpen (IntegralUnitaryLevel C : Set (U2 C)))
    (c : IsCompact (IntegralUnitaryLevel C : Set (U2 C)))
    (hs : ∀ (K : Subgroup (U2 C)) (η : U2 C → ℂ) (W : Submodule ℂ (U2 C → ℂ)), IsCompact (K : Set (U2 C)) →
      (∀ Φ, Φ ∈ W ↔ Φ ∈ FormsOfOpenLevel (Q.ΔU C) ℂ ∧ ∀ k ∈ K, ∀ x, Φ (x * k) = η k * Φ x) →
      W ≤ ⨆ x : ConstituentCharacterPairs L Q, Res C x.1.1 x.1.2 ⊓ W)
    (S : Finset (TameTaylorWilesSystems.Pl L)) (b : TameTaylorWilesSystems.Pl L → Fin 2 → ℕ) (χ : ∀ w : TameTaylorWilesSystems.Pl L, Fin 2 → TameTaylorWilesSystems.Fv w → ℂ)
    (h : TameTaylorWilesSystems.Adm (PolarisedDeformation.kp L) ∅ S b χ) :
    RankTwoModularityLifting.ParahoricCharacterForms D (Q.ΔU C) S b χ ≤ ⨆ x : ConstituentCharacterPairs L Q, Res C x.1.1 x.1.2 ⊓ RankTwoModularityLifting.ParahoricCharacterForms D (Q.ΔU C) S b χ := by
  obtain ⟨K', h1, h2, h3⟩ := lev_open hp o h
  have ol : IsOpen (D.lev S b : Set (U2 C)) := Subgroup.isOpen_mono h2 h1
  refine hs (D.lev S b) (fun k => ∏ w ∈ S, TameTaylorWilesSystems.chB w (b w) (χ w) (D.p w k)) _
    (c.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ ol) fun x hx => hx.1) fun Φ => ⟨fun hΦ => ⟨?_, hΦ.2⟩,
      fun hΦ => ⟨(formsOfOpenLevel_le_formsOfLevel_bot hΦ.1).1, hΦ.2⟩⟩
  refine Submodule.mem_iSup_of_mem K' (Submodule.mem_iSup_of_mem h1 ⟨hΦ.1, fun k hk x => ?_⟩)
  rw [hΦ.2 k (h2 hk) x, h3 k hk, one_mul]
end
end UnitaryDatumLevels
theorem uDat : UnitaryGroupLatticeProperties → RestrictionToUnitaryGroup → UnitaryFormsSpannedByQuaternionic → UnitaryGroupTwoDatumExists := fun hS hR hP F L _ _ _ _ _ C Q ha hf => by
  obtain ⟨o, c, hK, -, -, -, hcl, hfin, hδ, -, hI⟩ := hS F L C Q ha hf
  have hA := fun w h => (hI w h).2
  have hI' : ∀ w : AdelicSymplecticBasics.Pl L, conjPlace L w ≠ w → ∃ i, IsSplitPlaceEmbedding C w i := fun w h => (hI w h).1
  let D := UnitaryDatumLevels.fac hI' hK fun w h i hi =>
    ⟨(hA w h i hi).2.2.1, (hA w h i hi).2.2.2⟩
  refine ⟨{ D := D, hp := fun _ => rfl, hi := fun w h => UnitaryDatumLevels.iM_spec hI' h, gd := UnitaryDatumLevels.goodPlace_iff_conjPlace_ne, ap := UnitaryDatumLevels.apart_iff,
            cls := hcl _ o, fin := UnitaryDatumLevels.fin_of c hfin, tors := UnitaryDatumLevels.tors_of hδ, stab := ?_,
            span := UnitaryDatumLevels.span_of (fun _ => rfl) o c (hP F L C Q ha hf).2 }⟩
  intro x w _ h f hf'
  exact (hR F L C Q ha hf x.1.1 x.1.2 x.2.1 x.2.2).2.2.2.2.2.2.1 (D.i w h) f hf'
end QuaternionJacquetLanglands
end
end
