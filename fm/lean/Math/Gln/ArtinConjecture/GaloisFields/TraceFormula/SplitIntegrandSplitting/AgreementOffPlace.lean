import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitIntegrandSplitting.ConjugateCompletions
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology Matrix IsDedekindDomain
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitIntegrandFactorisation
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace

section gen
variable {R : Type} [CommRing R]

def bM (N r : ℕ) (a : Matrix (Fin r) (Fin r) R) : Matrix (Fin N) (Fin N) R :=
  of fun i j => if h : i.val < r ∧ j.val < r then a ⟨i, h.1⟩ ⟨j, h.2⟩ else if i = j then 1 else 0

theorem blockEmbed_mul {N r : ℕ} (h : r ≤ N) (a b : Matrix (Fin r) (Fin r) R) :
    bM N r (a * b) = bM N r a * bM N r b := by
  ext i c
  rw [Matrix.mul_apply]
  by_cases hi : i.val < r
  · rw [← Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _ (fun l hl => ?_) (fun l => rfl)]
    · by_cases hc : c.val < r
      · simp [bM, hi, hc, Matrix.mul_apply]
      · have hne : ∀ l : Fin r, (Fin.castLE h l) ≠ c := fun l e => hc (e ▸ l.isLt)
        have hic : i ≠ c := fun e => hc (e ▸ hi)
        simp [bM, hi, hc, hne, hic]
    · have hl' : ¬ l.val < r := fun cc => hl ⟨⟨l, cc⟩, rfl⟩
      have hne : i ≠ l := fun e => hl' (e ▸ hi)
      simp [bM, hl', hne]
  · rw [Finset.sum_eq_single i]
    · simp [bM, hi]
    · intro l _ hl; simp [bM, hi, Ne.symm hl]
    · simp

theorem blockEmbed_one {N r : ℕ} : bM N r (1 : Matrix (Fin r) (Fin r) R) = 1 := by
  ext i c
  by_cases h : i.val < r ∧ c.val < r
  · simp [bM, Matrix.one_apply, Fin.ext_iff]
  · simp only [bM, Matrix.of_apply, dif_neg h, Matrix.one_apply]

theorem isUnit_bM {N r : ℕ} (h : r ≤ N) (a : GL (Fin r) R) : IsUnit (bM N r a.val) :=
  ⟨⟨bM N r a.val, bM N r (a⁻¹).val, by rw [← blockEmbed_mul h, ← Units.val_mul, mul_inv_cancel, Units.val_one, blockEmbed_one],
    by rw [← blockEmbed_mul h, ← Units.val_mul, inv_mul_cancel, Units.val_one, blockEmbed_one]⟩, rfl⟩

theorem map_bM_eq_bM_map {S : Type} [CommRing S] (φ : R →+* S) {N r : ℕ} (a : Matrix (Fin r) (Fin r) R) :
    (bM N r a).map φ = bM N r (a.map φ) := by
  ext i j
  simp only [bM, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

end gen

section
variable {k : Fld} [NumberField k] [IsCMField k]

def pw (w : RamanujanSelberg.Pl k) : RamanujanSelberg.Ad k →+* w.adicCompletion k where
  toFun a := a.2 w
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def pf : RamanujanSelberg.Ad k →+* InfiniteAdeleRing k := RingHom.fst _ _

theorem cpt_eq {N : ℕ} (w : RamanujanSelberg.Pl k) (X : RamanujanSelberg.G k N) : cpt w X = GeneralLinearGroup.map (pw w) X := rfl

theorem unit_val_of_isUnit {N : ℕ} (M : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) (hM : IsUnit M) : (GlobalChoices.un M : RamanujanSelberg.G k N).val = M := by
  unfold GlobalChoices.un; rw [dif_pos hM]; rfl

theorem map_unit_val_of_isUnit {N : ℕ} {S : Type} [CommRing S] (φ : RamanujanSelberg.Ad k →+* S) (M : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) (hM : IsUnit M) :
    (GeneralLinearGroup.map φ (GlobalChoices.un M : RamanujanSelberg.G k N)).val = M.map φ := by
  show φ.mapMatrix (GlobalChoices.un M : RamanujanSelberg.G k N).val = _
  rw [unit_val_of_isUnit M hM]; rfl

theorem adelicCorner_eq_unit_blockEmbed (N r : ℕ) (a : RamanujanSelberg.G k r) : aH N r a = GlobalChoices.un (bM N r a.val) := rfl

def uM (g : GlobalChoices k) (N r : ℕ) (b : KernelCoordinateDomain g N r) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k) :=
  of fun i j => if i = j then 1 else if h : i < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ i.val then
    (if h' : r ≤ i.val ∧ j.val < N - r then (b.1 ⟨(i, j), h.1, h'.1, h'.2⟩).1 else b.2 ⟨(i, j), h.1, h.2.1, h.2.2, h'⟩)
    else 0

theorem adelicUnipotent_eq_unit_matrix (g : GlobalChoices k) (N r : ℕ) (b : KernelCoordinateDomain g N r) : uH g N r b = GlobalChoices.un (uM g N r b) := rfl

theorem isUnit_unipotentMatrix₂ (g : GlobalChoices k) (N r : ℕ) (b : KernelCoordinateDomain g N r) : IsUnit (uM g N r b) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hT : (uM g N r b).BlockTriangular id := by
    intro i j hij
    have h1 : i ≠ j := fun e => (lt_irrefl j) (e ▸ hij)
    have h2 : ¬ i < j := fun e => (lt_asymm hij) e
    simp [uM, h1, h2]
  rw [Matrix.det_of_upperTriangular hT]
  simp [uM]

def AgreeOffPlacesAbove (g : GlobalChoices k) (v : (places k).V) {N : ℕ} (X X' : RamanujanSelberg.G k N) : Prop :=
  GeneralLinearGroup.map pf X = GeneralLinearGroup.map pf X' ∧ ∀ w ∉ ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v, cpt w X = cpt w X'

theorem AgreeOffPlacesAbove.mul {g : GlobalChoices k} {v : (places k).V} {N : ℕ} {X X' Y Y' : RamanujanSelberg.G k N} (h1 : AgreeOffPlacesAbove g v X X') (h2 : AgreeOffPlacesAbove g v Y Y') :
    AgreeOffPlacesAbove g v (X * Y) (X' * Y') :=
  ⟨by rw [map_mul, map_mul, h1.1, h2.1], fun w hw => by rw [map_mul, map_mul, h1.2 w hw, h2.2 w hw]⟩

theorem AgreeOffPlacesAbove.inv {g : GlobalChoices k} {v : (places k).V} {N : ℕ} {X X' : RamanujanSelberg.G k N} (h1 : AgreeOffPlacesAbove g v X X') : AgreeOffPlacesAbove g v X⁻¹ X'⁻¹ :=
  ⟨by rw [map_inv, map_inv, h1.1], fun w hw => by rw [map_inv, map_inv, h1.2 w hw]⟩

theorem AgreeOffPlacesAbove.rfl' {g : GlobalChoices k} {v : (places k).V} {N : ℕ} (X : RamanujanSelberg.G k N) : AgreeOffPlacesAbove g v X X := ⟨rfl, fun _ _ => rfl⟩

theorem conjOf_notMem_placesAbove (g : GlobalChoices k) (v : (places k).V) {w : RamanujanSelberg.Pl k} (hw : w ∉ ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) :
    conjOf w ∉ ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ at *
  split_ifs at * with h
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at *
    refine ⟨fun e => hw.2 ?_, fun e => hw.1 ?_⟩
    · rw [← e, conjOf_conjOf₂]
    · rw [← conjOf_conjOf₂ w, e, conjOf_conjOf₂]
  · simp only [Finset.mem_singleton] at *
    have hv : conjOf v.1 = v.1 := by
      by_contra hc; exact h hc
    have hq := (g.hi v h).1
    intro e; apply hw
    rw [← conjOf_conjOf₂ w, e, hq, hv]

theorem AgreeOffPlacesAbove.bar {g : GlobalChoices k} {v : (places k).V} {N : ℕ} {X X' : RamanujanSelberg.G k N} (h1 : AgreeOffPlacesAbove g v X X') :
    AgreeOffPlacesAbove g v (g.bar X) (g.bar X') := by
  refine ⟨Units.ext (Matrix.ext fun i j => ?_), fun w hw => Units.ext (Matrix.ext fun i j => ?_)⟩
  · have e := congrArg (fun M : GL (Fin N) (InfiniteAdeleRing k) => M.val i j) h1.1
    exact c_inf g e
  · have e := congrArg (fun M : GL (Fin N) ((conjOf w).adicCompletion k) => M.val i j) (h1.2 _ (conjOf_notMem_placesAbove g v hw))
    exact c_loc g e

theorem AgreeOffPlacesAbove.act {g : GlobalChoices k} {v : (places k).V} {N : ℕ} (s : RamanujanSelberg.G k N) {X X' : RamanujanSelberg.G k N} (h1 : AgreeOffPlacesAbove g v X X') :
    AgreeOffPlacesAbove g v (g.act s X) (g.act s X') :=
  (h1.inv.mul (AgreeOffPlacesAbove.rfl' s)).mul h1.bar

end
end ArtinGaloisProofs.SplitIntegrandFactorisation
