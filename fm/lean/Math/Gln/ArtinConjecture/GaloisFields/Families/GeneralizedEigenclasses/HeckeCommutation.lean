import Gln.ArtinConjecture.GaloisFields.Families.GeneralizedEigenclasses.MatrixReduction
set_option autoImplicit false
open NumberField Matrix Filter Topology ArtinSoluble ArtinSoluble.Z CategoryTheory
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.GeneralizedEigenclassMatrices
open ArtinGalois.Z ArtinGalois.ZZ

def PlaceOutsideStableSet : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] (S : Set QPlace),
  (∀ g ∈ K.fixingSubgroup, ∀ v ∈ S, g • v ∈ S) → ∀ (v : QPlace) (w : RamanujanSelberg.Pl K), v ∉ S → Under K v w → w ∉ auxiliaryObject₂ K S

def HeckeComm : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Base p) (star : Bool) (Mx : Set QPlace) (G : Geo B star Mx)
  (D : Lev G) (w w' : RamanujanSelberg.Pl G.K) (j j' : ℕ), w ∉ auxiliaryObject₂ G.K G.S → w' ∉ auxiliaryObject₂ G.K G.S → j ≤ G.N → j' ≤ G.N →
  ∀ (i : ℕ) (A : Type) [Field A] (y : D.R →+* A) (u : Fin (G.rk i) → A), (D.C.d i).map y *ᵥ u = 0 →
    (D.Tm w j i * D.Tm w' j' i - D.Tm w' j' i * D.Tm w j i).map y *ᵥ u ∈ D.C.Bd y i

theorem d_mul_Tm_eq_Tm_mul_d {p : ℕ} [Fact p.Prime] {B : Base p} {star : Bool} {Mx : Set QPlace} {G : Geo B star Mx}
    (D : Lev G) (w : RamanujanSelberg.Pl G.K) (j : ℕ) (hw : w ∉ auxiliaryObject₂ G.K G.S) (hj : j ≤ G.N) (i : ℕ) :
    D.C.d i * D.Tm w j i = D.Tm w j (i + 1) * D.C.d i := by
  obtain ⟨_, _, _, h⟩ := D.summ
  obtain ⟨_, t', _, ht', _⟩ := h w hw j hj
  apply Matrix.ext_of_mulVec_single
  intro b
  have hc := congrArg (fun φ => φ.hom (Pi.single b 1)) (t'.comm i (i + 1))
  simp only [MatrixComplex₂.cc, CochainComplex.of_d, ModuleCat.hom_comp, ModuleCat.hom_ofHom] at hc
  have hc2 : D.C.d i *ᵥ (t'.f i).hom (Pi.single b 1) = (t'.f (i + 1)).hom (D.C.d i *ᵥ Pi.single b 1) := hc
  have e1 := ht' i (show ↑(D.C.cc.X i) from Pi.single b 1)
  have e2 := ht' (i + 1) (show ↑(D.C.cc.X (i + 1)) from D.C.d i *ᵥ Pi.single b 1)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact ((congrArg (fun z => D.C.d i *ᵥ z) e1).symm.trans hc2).trans e2

theorem heckeLev_of (hP : PlaceOutsideStableSet) (hH : HeckeComm) : HeckeLev := by
  intro p _ B star Mx G D v v' w w' j j' hv hv' hw hw' hj hj'
  have hs := G.mod.finS.stable
  have h1 := hP G.K G.S hs v w hv hw
  have h2 := hP G.K G.S hs v' w' hv' hw'
  exact ⟨d_mul_Tm_eq_Tm_mul_d D w j h1 hj, hH p B star Mx G D w w' j j' h1 h2 hj hj'⟩

theorem generalizedEigenclasses_of_place_of_heckeComm_of_core (hP : PlaceOutsideStableSet) (hH : HeckeComm) (hC : Core) : ScalarTowerHidaElementExists := generalizedEigenclasses_of_heckeLev_of_core (heckeLev_of hP hH) hC
end ArtinGalois.GeneralizedEigenclassMatrices
