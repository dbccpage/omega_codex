import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.MainTheoremsReduction
import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.DeligneLocalConstants
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.EL
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction
open LocalCorrespondence (lf WD)
section
variable {x : LocalCorrespondence.LF} {n m : ℕ}
def Hom (V : WD x n) (U : WD x m) : Submodule ℂ (Matrix (Fin n) (Fin m) ℂ) where
  carrier := {M | ∀ w, V.ρ w * M = M * U.ρ w}
  zero_mem' := by intro w; simp
  add_mem' := by intro a b ha hb w; rw [Matrix.mul_add, Matrix.add_mul, ha w, hb w]
  smul_mem' := by intro c a ha w; rw [Matrix.mul_smul, Matrix.smul_mul, ha w]
def hom (V : WD x n) (U : WD x m) : ℕ := Module.finrank ℂ (Hom V U)
end
def WDa : Prop := ∀ x : LocalCorrespondence.LF,
  (∀ (n m : ℕ) (V : WD x n) (U : WD x m), V.tr = U.tr →
    ∃ h : m = n, ∃ g : GL (Fin n) ℂ, ∀ w, V.ρ w * g.val = g.val * (h ▸ U : WD x n).ρ w) ∧
  (∀ (n : ℕ) (V : WD x n), ∃ (k : ℕ) (d : Fin k → ℕ) (U : ∀ i, WD x (d i)), (∀ i, (U i).Irr ∧ (U i).N = 0) ∧ V.tr = ∑ i, (U i).tr) ∧
  (∀ (n m : ℕ) (V : WD x n) (U : WD x m), hom V U = hom U V ∧ (V.Irr → U.Irr → hom V U = if V.tr = U.tr then 1 else 0)) ∧
  (∀ (k l m : ℕ) (d : Fin k → ℕ) (d' : Fin l → ℕ) (V : ∀ i, WD x (d i)) (V' : ∀ j, WD x (d' j)) (U : WD x m),
    ∑ i, (V i).tr = ∑ j, (V' j).tr → ∑ i, hom (V i) U = ∑ j, hom (V' j) U) ∧
  ∀ (n m : ℕ) (V : WD x n) (V' : WD x m), (∀ (l : ℕ) (U : WD x l), U.Irr → hom V U = hom V' U) → V.tr = V'.tr
def WDb : Prop := ∀ x : LocalCorrespondence.LF,
  (∀ μ : x.W →* ℂˣ, IsOpen {w | μ w = 1 ∨ LocalCorrespondence.LF.deg w ≠ 0} → ∃ c : WD x 1, c.N = 0 ∧ c.tr = fun w => (μ w : ℂ)) ∧
  (∀ (n : ℕ) (V : WD x n) (c : WD x 1) (μ : x.W →* ℂˣ), (c.tr = fun w => (μ w : ℂ)) → mult V μ = hom V c) ∧
  (∀ (n m l : ℕ) (V : WD x n) (U U' : WD x m) (T : WD x l), U.IsDual U' → V.IsTensorProductWD U' T → mult T 1 = hom V U) ∧
  (∀ (n : ℕ) (V : WD x n), Abel V ↔ ∃ μ : Fin n → x.W →* ℂˣ, (∀ i, IsOpen {w | μ i w = 1 ∨ LocalCorrespondence.LF.deg w ≠ 0}) ∧
    V.tr = fun w => ∑ i, (μ i w : ℂ)) ∧
  (∀ (n : ℕ) (V : WD x n), V.Irr → V.N = 0 ∧ ∃ V₀ : WD x n, V₀.Irr ∧ (Set.range V₀.ρ).Finite ∧ UTw V₀ V) ∧
  (∀ (n : ℕ) (V : WD x n), SmallF V → (V.Irr → Bdd V) ∧ (Bdd V ↔ ∀ (t : ℝ) (U : WD x n), t ≠ 0 →
    WD.IsSum (fun _ : Unit => V) (fun _ => (t : ℂ)) U → hom V U = 0)) ∧
  ∀ (k n : ℕ) (d : Fin k → ℕ) (U : ∀ i, WD x (d i)) (V : WD x n), WD.IsSum U 0 V → (Bdd V ↔ ∀ i, Bdd (U i))
def WDc : Prop := ∀ (x : LocalCorrespondence.LF) (k n : ℕ) (y : Fin k → LocalCorrespondence.LF) (e : ∀ i, LocalCorrespondence.Ext x (y i)) (d : ℕ) (U : ∀ i, WD (y i) d) (V : WD x n),
  WD.IsInd e U V → (∀ (m : ℕ) (X : WD x m) (Y : ∀ i, WD (y i) m), (∀ i, WD.IsRes (e i) X (Y i)) → hom V X = ∑ i, hom (U i) (Y i)) ∧
    (V.inv = ⊥ ↔ ∀ i, (U i).inv = ⊥) ∧
    ∀ Φ (Ψ : ∀ i, (y i).W) s, LocalCorrespondence.LF.deg Φ = -1 → (∀ i, LocalCorrespondence.LF.deg (Ψ i) = -1) → V.WeilDeligneLFactorInv Φ s = ∏ i, (U i).WeilDeligneLFactorInv (Ψ i) s
def WDd : Prop := AllL fun _ ε _ => ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n m : ℕ) (U U' : WD x n) (V V' : WD x m) Φ,
  SmallF U → SmallF V → U.IsDual U' → V.IsDual V' → LocalCorrespondence.LF.deg Φ = -1 →
  (∀ s, U.eps ε Φ D.ψ s * U.WeilDeligneLFactorInv Φ s * V'.WeilDeligneLFactorInv Φ (1 - s) = V.eps ε Φ D.ψ s * V.WeilDeligneLFactorInv Φ s * U'.WeilDeligneLFactorInv Φ (1 - s)) →
  ∀ s, U.WeilDeligneLFactorInv Φ s = V.WeilDeligneLFactorInv Φ s ∧ U'.WeilDeligneLFactorInv Φ s = V'.WeilDeligneLFactorInv Φ s ∧ U.eps ε Φ D.ψ s = V.eps ε Φ D.ψ s
def loc {F : Type} [Field F] [NumberField F] (χ : RamanujanSelberg.Form F) (v : RamanujanSelberg.Pl F) (y : (lf v).Kˣ) : ℂ :=
  χ.φ (RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal χ.n y)) / χ.φ 1
def R1 : Prop := AllExt fun F K _ _ _ _ _ =>
  (∀ (χ : RamanujanSelberg.Form F) v, χ.n = 1 → (Unr v χ.φ ↔ ∀ u : (lf v).Kˣ, ‖(u : (lf v).K)‖ = 1 → loc χ v u = 1) ∧
    (∀ y y', loc χ v (y * y') = loc χ v y * loc χ v y') ∧ (∀ y, ‖loc χ v y‖ = 1) ∧ Continuous (loc χ v)) ∧
  (∀ (χ χ' ξ : RamanujanSelberg.Form F), χ.n = 1 → χ'.n = 1 → ξ.n = 1 → EqAtAlmostAllPlaces (cuspFormDatum ξ) (cuspFormDatum χ * cuspFormDatum χ') → ∀ v y, loc ξ v y = loc χ v y * loc χ' v y) ∧
  (∀ (χ : RamanujanSelberg.Form F) (χ' : RamanujanSelberg.Form K), χ.n = 1 → χ'.n = 1 → EqAtAlmostAllPlaces (cuspFormDatum χ') (res K (cuspFormDatum χ)) →
    ∀ (v : RamanujanSelberg.Pl F) (w : RamanujanSelberg.Pl K) (e : LocalCorrespondence.Ext (lf v) (lf w)), e.Over → ∀ (y : (lf w).Kˣ) (z : (lf v).Kˣ),
      (letI := e.f.toAlgebra; (z : (lf v).K) = Algebra.norm (lf v).K (y : (lf w).K)) → loc χ' w y = loc χ v z) ∧
  ∀ (f g χ : RamanujanSelberg.Form F) v, Sph f.φ → Sph g.φ → χ.n = 1 → EqAtAlmostAllPlaces (cuspFormDatum g) (cuspFormDatum f * cuspFormDatum χ) → Unr v f.φ → (Unr v g.φ ↔ Unr v χ.φ)
def PrescribedLocalFields : Prop := (∀ (l : RamanujanSelberg.Pl ℚ) (f : ℕ), 0 < f → ∃ (C : DworkFamily.St.Fld) (_ : NumberField C), IsTotallyReal C ∧ IsAbelianGalois ℚ C ∧
    ∀ u : RamanujanSelberg.Pl C, u.under (𝓞 ℚ) = l → u.asIdeal.ramificationIdx (𝓞 ℚ) = 1 ∧ u.asIdeal.inertiaDeg (𝓞 ℚ) = f) ∧
  ∀ (L : DworkFamily.St.Fld) [NumberField L], {l : ℕ | l.Prime ∧ FieldTowers.SplitsCompletely l L}.Infinite
def NWDa : Prop := LocalCorrespondence.LLC → WDa
def NWDb : Prop := LocalCorrespondence.LLC → WDa → WDb
def NWDc : Prop := LocalCorrespondence.LLC → WDa → WDc
def WeilRepFourthReduction : Prop := DeligneLocalConstants.Loc → SmallParameterNoCommonPole → WDd
def RankOneReduction₂ : Prop := Main → NearPar → HeckeCharacterRankOneForm → InducedDatumApproximation.Tw → R1
end ArtinGalois.EL
