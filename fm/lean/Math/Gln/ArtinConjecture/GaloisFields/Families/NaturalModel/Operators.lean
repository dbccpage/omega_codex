import Gln.ArtinConjecture.GaloisFields.Families.NaturalModel.CoefficientChange
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ModelOperatorsCoeffChange
open ArtinGalois.Fam.FiniteModelHeckeGalois (pw uOperatorChainMaps nOperatorChainMaps FiniteModelNaturality OperatorsCoefficientChange₂)
open ArtinGalois.Fam
open DworkFamily.St (Ql)

section conj
variable {A : Type} [CommRing A] {rkZ : ℕ → ℕ} {dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) A}
  {hdd : ∀ i, dZ (i + 1) * dZ i = 0} {P : CochainComplex (ModuleCat A) ℕ}
  (a : BaseChangedMatrixComplex dZ hdd (RingHom.id A) ⟶ P) (b : P ⟶ BaseChangedMatrixComplex dZ hdd (RingHom.id A))

def cm (X : P ⟶ P) : ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) A := mat (a ≫ X ≫ b)

theorem cm_cm (X : P ⟶ P) : IsCM dZ dZ (cm a b X) := mat_cm _

variable (h1 : Homotopy (a ≫ b) (𝟙 _)) (h2 : Homotopy (b ≫ a) (𝟙 P))
include h2

theorem cm_comm {X Y : P ⟶ P} (h : X ≫ Y = Y ≫ X) :
    ChainHomotopic dZ (fun i => cm a b X i * cm a b Y i) (fun i => cm a b Y i * cm a b X i) := by
  obtain ⟨k1⟩ := comp_conj a b h2 Y X
  obtain ⟨k2⟩ := comp_conj a b h2 X Y
  exact chainHomotopic_congr (chainHomotopic_mat_of_homotopy ((k1.symm.trans (Homotopy.ofEq (by rw [h]))).trans k2))
    (fun i => mat_comp _ _ i) (fun i => mat_comp _ _ i)

theorem cm_conj {X Y g : P ⟶ P} (h : X ≫ g = g ≫ Y) :
    ChainHomotopic dZ (fun i => cm a b g i * cm a b X i) (fun i => cm a b Y i * cm a b g i) := by
  obtain ⟨k1⟩ := comp_conj a b h2 X g
  obtain ⟨k2⟩ := comp_conj a b h2 g Y
  exact chainHomotopic_congr (chainHomotopic_mat_of_homotopy ((k1.symm.trans (Homotopy.ofEq (by rw [h]))).trans k2))
    (fun i => mat_comp _ _ i) (fun i => mat_comp _ _ i)

include h1

theorem chainHomotopic_smul_compPow {X Y g : P ⟶ P} {r r' : A} {e e' : ℕ} (h : (r • pw X e) ≫ g = g ≫ (r' • pw Y e')) :
    ChainHomotopic dZ (fun i => cm a b g i * (r • cm a b X i ^ e)) (fun i => (r' • cm a b Y i ^ e') * cm a b g i) := by
  obtain ⟨pX⟩ := homotopy_conj_compPow a b h1 h2 X e
  obtain ⟨pY⟩ := homotopy_conj_compPow a b h1 h2 Y e'
  obtain ⟨k1⟩ := comp_conj a b h2 (r • pw X e) g
  obtain ⟨k2⟩ := comp_conj a b h2 g (r' • pw Y e')
  have qX : Homotopy (a ≫ (r • pw X e) ≫ b) (r • pw (a ≫ X ≫ b) e) :=
    (Homotopy.ofEq (by simp)).trans (pX.smul r)
  have qY : Homotopy (a ≫ (r' • pw Y e') ≫ b) (r' • pw (a ≫ Y ≫ b) e') :=
    (Homotopy.ofEq (by simp)).trans (pY.smul r')
  exact chainHomotopic_congr (chainHomotopic_mat_of_homotopy ((((qX.symm.compRight (a ≫ g ≫ b)).trans k1.symm).trans (Homotopy.ofEq (by rw [h]))).trans
      (k2.trans (qY.compLeft (a ≫ g ≫ b)))))
    (fun i => (mat_comp _ _ i).trans (congrArg (mat _ i * ·) ((mat_smul r _ i).trans (congrArg (r • ·) (mat_compPow _ e i)))))
    (fun i => (mat_comp _ _ i).trans (congrArg (· * mat _ i) ((mat_smul r' _ i).trans (congrArg (r' • ·) (mat_compPow _ e' i)))))

end conj

section transfer
variable {A R : Type} [CommRing A] [CommRing R] {rkZ : ℕ → ℕ} {dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) A}
  {hdd : ∀ i, dZ (i + 1) * dZ i = 0} {P : CochainComplex (ModuleCat A) ℕ} {Q : CochainComplex (ModuleCat R) ℕ}
  (φ : A →+* R) (aA : BaseChangedMatrixComplex dZ hdd (RingHom.id A) ⟶ P) (bA : P ⟶ BaseChangedMatrixComplex dZ hdd (RingHom.id A))
  (a : BaseChangedMatrixComplex dZ hdd φ ⟶ Q) (b : Q ⟶ BaseChangedMatrixComplex dZ hdd φ) (h2 : Homotopy (b ≫ a) (𝟙 Q))
include h2

theorem transfer (XA : P ⟶ P) (XR : Q ⟶ Q)
    (h : ∀ (q : ℕ) (v : Fin (rkZ q) → A), ((a ≫ XR ≫ b).f q).hom (fun k => φ (v k)) =
      fun k => φ (((aA ≫ XA ≫ bA).f q).hom v k)) :
    Nonempty (Homotopy (XR ≫ b) (b ≫ BaseChangedMatrixComplexHom dZ hdd φ (cm aA bA XA) (cm_cm aA bA XA))) := by
  obtain ⟨k⟩ := to_conj a b h2 XR
  exact ⟨k.trans (Homotopy.ofEq (congrArg (b ≫ ·) (eq_baseChangedChainMap φ (aA ≫ XA ≫ bA) (a ≫ XR ≫ b) h)))⟩

end transfer

set_option maxHeartbeats 800000 in
theorem finiteModelOperatorsGalois_of (hN : FiniteModelNaturality) (hO : OperatorsCoefficientChange₂) : FiniteModelHeckeGalois.FiniteModelOperatorsGalois := by
  unfold FiniteModelHeckeGalois.FiniteModelOperatorsGalois
  intro hops hG hc hOF hA hP B D c W0 hyp226 hS n χ f hμ hm hL hev hn1 hn2 I hI hfin hcomp hopen πU hπU
  obtain ⟨c1, hc1⟩ := hN hops hG hc hOF B D c W0 hyp226 hS n χ f hμ hm hL hev hn1 hn2
  obtain ⟨c2, hc2⟩ := hO hops hG hc hOF hA hP B D c W0 hyp226 hS n χ f hμ hm hL hev hn1 hn2 I hI hfin hcomp hopen
    πU hπU
  refine ⟨max c1 c2, fun cc hcc => ?_⟩
  obtain ⟨rkZ, dZ, hdd, hb, aA, bA, ⟨h1⟩, ⟨h2⟩, hR⟩ := hc1 cc (le_trans (le_max_left _ _) hcc)
  obtain ⟨hu, opA, hopA, galA, hcx, hch, ⟨s, e, he, hγ⟩, hbc⟩ := hc2 cc (le_trans (le_max_right _ _) hcc)
  letI := imageRingAlgebra f
  let tC : Tix D c W0 n → (LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) ⟶
      LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)))
    | Sum.inl (Sum.inl (w, j)) => cochainMapOfHom D (opA (Sum.inl (w, j)))
    | Sum.inl (Sum.inr hh) => cochainMapOfHom D (hopA hh)
    | Sum.inr γ => groupCohomology.cochainsMap (gK D γ.1⁻¹ γ.2.2) (galA γ)
  refine ⟨rkZ, dZ, hdd, fun j => cm aA bA (uOperatorChainMaps opA j), fun k => cm aA bA (nOperatorChainMaps opA k), fun t => cm aA bA (tC t),
    fun j => cm_cm aA bA _, fun k => cm_cm aA bA _, fun t => cm_cm aA bA _, hb, ?_, ?_, ?_⟩
  · let Comm : (LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) ⟶
      LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f))) →
      (LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) ⟶
      LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f))) → Prop := fun X Y => X ≫ Y = Y ≫ X
    have hmap : ∀ {u v : TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f) ⟶ TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f)},
        u ≫ v = v ≫ u → Comm (cochainMapOfHom D u) (cochainMapOfHom D v) := fun {u v} h => by
      show cochainMapOfHom D u ≫ cochainMapOfHom D v = cochainMapOfHom D v ≫ cochainMapOfHom D u
      exact ((groupCohomology.cochainsFunctor _ _).map_comp u v).symm.trans
        ((congrArg (groupCohomology.cochainsFunctor _ _).map h).trans ((groupCohomology.cochainsFunctor _ _).map_comp v u))
    have hsub : ∀ {X Y Z}, Comm X Z → Comm Y Z → Comm (X - Y) Z := fun {X Y Z} h h' => by
      show (X - Y) ≫ Z = Z ≫ (X - Y)
      rw [Preadditive.sub_comp, Preadditive.comp_sub, h, h']
    have hsmul : ∀ {X Z} (r : (chS f).range), Comm X Z → Comm (r • X) Z := fun {X Z} r h => by
      show (r • X) ≫ Z = Z ≫ (r • X)
      rw [Linear.smul_comp, Linear.comp_smul, h]
    have hid : ∀ {Z}, Comm (𝟙 _) Z := fun {Z} => (Category.id_comp Z).trans (Category.comp_id Z).symm
    have hb' : B.b + 1 < B.b + 2 := by omega
    have key : ∀ Z, (∀ x, Comm (cochainMapOfHom D (opA (Sum.inr x))) Z) →
        ∀ x : InvertibleOperatorIndex D n ⊕ NilpotentOperatorIndex D n, Comm (Sum.elim (fun j => uOperatorChainMaps opA j) (fun k => nOperatorChainMaps opA k) x) Z := by
      intro Z hZ
      rintro ((w | w) | (⟨w, i⟩ | ⟨w, i⟩))
      · exact hZ (Sum.inl w)
      · simp only [Sum.elim_inl, uOperatorChainMaps, UOperatorOverRing, dif_pos hb']
        exact hZ _
      · simp only [Sum.elim_inr, nOperatorChainMaps, NOperatorOverRing, dif_pos i.2, Fin.eta]
        exact hsub (hsmul _ (hZ _)) (hsmul _ hid)
      · simp only [Sum.elim_inr, nOperatorChainMaps, NOperatorOverRing, dif_pos i.2, dif_pos hb', Fin.eta]
        exact hsub (hsmul _ (hZ _)) (hsmul _ (hZ _))
    intro x y
    have hxy : Comm (Sum.elim (fun j => uOperatorChainMaps opA j) (fun k => nOperatorChainMaps opA k) x)
        (Sum.elim (Sum.elim (fun j => uOperatorChainMaps opA j) (fun k => nOperatorChainMaps opA k)) (fun t => tC (Sum.inl t)) y) := by
      rcases y with y | (⟨w, j⟩ | hh)
      · exact key _ (fun x' => Eq.symm (key _ (fun x'' => hmap (hcx x'' (Sum.inr x'))) y)) x
      · exact key _ (fun x' => hmap (hcx x' _)) x
      · exact key _ (fun x' => hmap (hch x' hh)) x
    have hd := cm_comm aA bA h2 hxy
    rcases x with x | x <;> rcases y with (y | y) | y <;> exact hd
  · refine ⟨s, e, he, fun γ => ?_⟩
    obtain ⟨σ, τ, hσ, hτ⟩ := hγ γ
    exact ⟨σ, τ, fun j => chainHomotopic_smul_compPow aA bA h1 h2 (hσ j), fun k => cm_conj aA bA h2 (hτ k)⟩
  · intro R _ _ φR hφ ε hε mact hmact
    obtain ⟨a, b, ⟨g1⟩, ⟨g2⟩, hnat⟩ := hR R φR hφ ε hε
    obtain ⟨hop, hhop, hgal⟩ := hbc R φR hφ ε hε mact hmact
    have T : ∀ {XR XA}, Compat φR hφ ε XR XA →
        Nonempty (Homotopy (XR ≫ b) (b ≫ BaseChangedMatrixComplexHom dZ hdd φR (cm aA bA XA) (cm_cm aA bA XA))) := fun {XR XA} h =>
      transfer φR aA bA a b g2 XA XR (hnat XA XR h)
    refine ⟨b, fun i => ?_, ?_, ?_, ?_⟩
    · exact (ConcreteCategory.isIso_iff_bijective _).mp
        (inferInstanceAs (IsIso ((HomotopyEquiv.mk b a g2 g1).toHomologyIso i).hom))
    · intro ψT ψU ψP ψM hψ
      obtain ⟨hU, hN'⟩ := compat_uOperator φR hφ ε (hop ψT ψU ψP ψM hψ)
      refine ⟨fun j i => ?_, fun k i => ?_, fun w j => ?_⟩
      · obtain ⟨k⟩ := T (hU j)
        exact k.homologyMap_eq i
      · obtain ⟨k'⟩ := T (hN' hu k)
        exact k'.homologyMap_eq i
      · exact T (coefficientChange_compatible_cochainMap φR hφ ε (hop ψT ψU ψP ψM hψ (Sum.inl (w, j))))
    · exact fun hh ψ hψ => T (coefficientChange_compatible_cochainMap φR hφ ε (hhop hh ψ hψ))
    · exact fun γ hγ0 hγ' φ hφ' => T (coefficientChange_compatible_galois φR hφ ε γ hγ' (hgal γ hγ0 hγ' φ hφ'))

end ArtinGaloisProofs.ModelOperatorsCoeffChange

set_option maxHeartbeats 800000 in
theorem ArtinGalois.Fam.FiniteModelHeckeGalois.modelOperatorsOfBaseChange_holds : ArtinGalois.Fam.FiniteModelHeckeGalois.ModelOperatorsOfBaseChange := by
  unfold ArtinGalois.Fam.FiniteModelHeckeGalois.ModelOperatorsOfBaseChange
  exact ArtinGaloisProofs.ModelOperatorsCoeffChange.finiteModelOperatorsGalois_of
