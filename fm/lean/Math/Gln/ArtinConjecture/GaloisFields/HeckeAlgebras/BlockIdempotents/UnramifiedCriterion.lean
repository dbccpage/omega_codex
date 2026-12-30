import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BlockIdempotents.MaximalCompactSquare
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisReductions
import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.SimpleUnobstructed
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory Matrix ArtinGalois.Fam ArtinGaloisProofs.CochainHomotopyLifting
open DworkFamily.St (Ql)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BernsteinMaximalCompactElement

def UnramifiedHeckeAction : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.Neat → D.LevelSupportedAwayFromP →
  ∀ (w : RamanujanSelberg.Pl D.K), D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ∀ (h : RamifiedHeckeFunction D c W0) (u : c.O), u ≠ 0 →
    (∀ g, ((atW D w g ∈ IntegralGeneralLinear₃ D w ∧ ∀ v, v ≠ w → (D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) v → atW D v g ∈ Ucg (D := D) v) ∧
      (¬ D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) v → atW D v g = 1)) → h.h g = u) ∧
      (¬ (atW D w g ∈ IntegralGeneralLinear₃ D w ∧ ∀ v, v ≠ w → (D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) v → atW D v g ∈ Ucg (D := D) v) ∧
      (¬ D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) v → atW D v g = 1)) → h.h g = 0)) →
  ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (φ : RamanujanSelberg.G D.K D.N → ℂ),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → IsForm n χ φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f →
    ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
    ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ (o : LevelOperatorChoice W0 f cc πU)
      (ψ : RamifiedHeckeFunction D c W0 → (FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc))),
      (∀ h, IsTwistedHeckeOperator W0 f cc h (ψ h)) → ((∃ z ∈ UnitPartEigenspace o D.β, cohomologyEndomorphism D.β (cochainMapOfHom D (ψ h)) z ≠ 0) ↔ UnrAt w φ)

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {w0 : RamanujanSelberg.Pl D.K} (hw0 : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w0)

theorem chainHomotopic_opH_mul_self (hI : LiftIn) (C : Cx D c (RamifiedHeckeFunction D c W0)) (hD : D.Neat) (hC : C.Spec2 W0) {k : ℕ} {u : c.O} (hu : u ≠ 0)
    (hk : (idx hw0 : c.O) * u = (B.p : c.O) ^ k) (n : ℕ) :
    ChainHomotopic (C.d n) (fun i => C.opH n (hK hw0 u) i * C.opH n (hK hw0 u) i)
      (fun i => ((B.p : LevelWeightDiamondAlgebra D c n) ^ k) • C.opH n (hK hw0 u) i) := by
  obtain ⟨m, hm⟩ := C.bnd
  have hc : IwasawaCompleteForOpenIdeals := hI.2.2.1
  have := finite_sigma (b := C.rk n) (m := m) (hm n) (fun i => C.rk n (i + 1))
  let e : ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n) :=
    fun i => C.opH n (hK hw0 u) i * C.opH n (hK hw0 u) i - ((B.p : LevelWeightDiamondAlgebra D c n) ^ k) • C.opH n (hK hw0 u) i
  let d : ∀ 𝔞 : OpenIdealIndex D c n, MatrixDifferentials (C.rk n) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞.1) := fun 𝔞 i => (C.d n i).map (Ideal.Quotient.mk 𝔞.1)
  let t : ∀ 𝔞 : OpenIdealIndex D c n, GradedMatrixMaps (C.rk n) (C.rk n) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞.1) := fun 𝔞 i => (e i).map (Ideal.Quotient.mk 𝔞.1)
  let Ok : ∀ 𝔞 : OpenIdealIndex D c n, (∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n (i + 1))) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞.1)) → Prop :=
    fun 𝔞 h => (t 𝔞 0 = h 0 * d 𝔞 0) ∧ ∀ i, t 𝔞 (i + 1) = d 𝔞 i * h i + h (i + 1) * d 𝔞 (i + 1)
  obtain ⟨s, hs⟩ := limit hc hI.2.2.2 (κ := (i : ℕ) × Fin (C.rk n i) × Fin (C.rk n (i + 1)))
    (fun 𝔞 x => Ok 𝔞 (fun i => Matrix.of fun p q => x ⟨i, p, q⟩))
    (by
      rintro 𝔞 𝔟 h x ⟨h1, h2⟩
      let f := Ideal.Quotient.factor h
      refine ⟨?_, fun i => ?_⟩
      · have := congrArg (fun M => Matrix.map M f) h1
        simp only [Matrix.map_mul, d, t, map_factor, f] at this
        exact this
      · have := congrArg (fun M => Matrix.map M f) (h2 i)
        simp only [Matrix.map_mul, Matrix.map_add f (map_add f), d, t, map_factor, f] at this
        exact this)
    (by
      intro 𝔞
      let q := Ideal.Quotient.mk 𝔞.1
      have hsm : ∀ (r : LevelWeightDiamondAlgebra D c n ⧸ 𝔞.1) (a : C.base n q ⟶ C.base n q) (i : ℕ), mx (r • a) i = r • mx a i := fun r a i =>
        Matrix.ext_of_mulVec_single fun j => (matrixOfChainMap_mulVec _ i _).trans
          (((Matrix.smul_mulVec r (mx a i) (Pi.single j 1)).trans (congrArg (r • ·) (matrixOfChainMap_mulVec a i (Pi.single j 1)))).trans rfl).symm
      obtain ⟨l, l0, ls⟩ : MatrixHomotopic (d 𝔞) (d 𝔞) (fun i => (C.opH n (hK hw0 u) i * C.opH n (hK hw0 u) i).map q)
          (fun i => (((B.p : LevelWeightDiamondAlgebra D c n) ^ k) • C.opH n (hK hw0 u) i).map q) := by
        refine matrixHomotopic_congr (mh_mx_of_hq (level2 hw0 hI C hD hC hu hk n 𝔞.1 𝔞.2)) (fun i => ?_) (fun i => ?_)
        · refine (matrixOfChainMap_comp _ _ i).trans ?_
          refine (congrArg₂ (· * ·) (mx_opB_eq_map_opM C n 𝔞.1 _ i) (mx_opB_eq_map_opM C n 𝔞.1 _ i)).trans ?_
          exact (Matrix.map_mul).symm
        · refine (hsm _ _ i).trans ?_
          refine (congrArg (_ • ·) (mx_opB_eq_map_opM C n 𝔞.1 _ i)).trans ?_
          rw [Matrix.map_smul' _ _ _ (map_mul q), map_pow, map_natCast]
          rfl
      refine ⟨fun x => l x.1 x.2.1 x.2.2, ?_, fun i => ?_⟩
      · exact (Matrix.map_sub q (map_sub q) _ _).trans l0
      · exact (Matrix.map_sub q (map_sub q) _ _).trans (ls i))
  refine ⟨fun i => Matrix.of fun p q => s ⟨i, p, q⟩, ?_, fun i => ?_⟩
  · refine sep_mat hc _ _ fun 𝔞 => ?_
    rw [Matrix.map_mul]
    exact (hs 𝔞).1
  · refine sep_mat hc _ _ fun 𝔞 => ?_
    rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul]
    exact (hs 𝔞).2 i

theorem X_of (hI : LiftIn) (hM : MuZero) (hCmp : CmpHIn) (hU : UnramifiedHeckeAction) : ComplexBernsteinProperty := by
  intro B D c W0 C hOK hC w hw
  obtain ⟨k, u, hu, hk⟩ := exists_unit c (idx_ne hw)
  refine ⟨hK hw u, k, chainHomotopic_opH_mul_self hw hI C hOK.2 hC hu hk, fun n χ φ f y hμ hF hS hE hy => ?_⟩
  subst hy
  have hm := hM B D χ hμ
  obtain ⟨πU, hπ, c1, hc1⟩ := hCmp B D c W0 C hOK.2 hOK.1 hC n χ f φ hμ hm hF.2.1 hF.1 hS hE
  obtain ⟨c2, hc2⟩ := hU B D c W0 hOK.2 hOK.1 w hw (hK hw u) u hu
    (fun g => ⟨fun h => if_pos h, fun h => if_neg h⟩) n χ f φ hμ hm hF hS hE πU hπ
  obtain ⟨o, ψ, hψ, ι, hι1, hι2, hι3, hι4⟩ := hc1 (max c1 c2) (le_max_left _ _)
  rw [← hc2 _ (le_max_right _ _) o ψ hψ]
  have h0 : (0 : Fin (rankAtPoint (f.comp (evN n)) fun m => C.rk m D.β) → Ql B.p) ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (evN n)) D.β :=
    (ArtinGaloisProofs.f7_71.mem_genEigenspace_iff C n f _).1 (Submodule.zero_mem _)
  have hge : ∀ x ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (evN n)) D.β, C.hY (f.comp (evN n)) (hK hw u) D.β *ᵥ x ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (evN n)) D.β :=
    fun x hx => (ArtinGaloisProofs.f7_71.mem_genEigenspace_iff C n f _).1 (ArtinGaloisProofs.f7_71.hY_mulVec_mem_GEs C n f _ ((ArtinGaloisProofs.f7_71.mem_genEigenspace_iff C n f x).2 hx))
  have key : ∀ x ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (evN n)) D.β, (C.hY (f.comp (evN n)) (hK hw u) D.β *ᵥ x ∈ C.Bc (f.comp (evN n)) D.β ↔
      cohomologyEndomorphism D.β (cochainMapOfHom D (ψ (hK hw u))) (ι x) = 0) := fun x hx => by
    have := hι3 _ (hge x hx) 0 h0
    rw [map_zero, sub_zero, hι4 _ x hx] at this
    exact this.symm
  constructor
  · rintro ⟨x, hx, hx'⟩
    exact ⟨ι x, hι1 x hx, fun h => hx' ((key x hx).2 h)⟩
  · rintro ⟨z, hz, hz'⟩
    obtain ⟨x, hx, rfl⟩ := hι2 z hz
    exact ⟨x, hx, fun h => hz' ((key x hx).1 h)⟩

end ArtinGaloisProofs.BernsteinMaximalCompactElement
