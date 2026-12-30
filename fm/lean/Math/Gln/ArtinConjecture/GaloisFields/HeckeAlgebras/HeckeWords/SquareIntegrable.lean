import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.HeckeOperatorsL2
set_option autoImplicit false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SquareIntegrable
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.S3

section
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

def inverseWord (l : LocalElementWord k r) : LocalElementWord k r := l.map fun p => ⟨p.1, p.2⁻¹⟩

theorem invWord_not_mem {Sg : Finset (RamanujanSelberg.Pl k)} {l : LocalElementWord k r} (h : ∀ p ∈ l, p.1 ∉ Sg) : ∀ p ∈ inverseWord l, p.1 ∉ Sg := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact h q hq

theorem evalWord_append₂ (l l' : LocalElementWord k r) (x : Dat k) : evW (l ++ l') x = evW l x * evW l' x := by
  simp [evW, List.map_append, List.prod_append]

theorem star_evalWord_eq_invWord (Sg : Finset (RamanujanSelberg.Pl k)) (x : Dat k)
    (hc : ∀ v ∉ Sg, ∀ g : GL (Fin r) (v.adicCompletion k), star (evX x v g) = evX x v g⁻¹) :
    ∀ l : LocalElementWord k r, (∀ p ∈ l, p.1 ∉ Sg) → star (evW l x) = evW (inverseWord l) x := by
  intro l
  induction l with
  | nil => intro _; simp [evW, inverseWord]
  | cons p l ih =>
    intro h
    have h1 : star (evX x p.1 p.2⁻¹) = evX x p.1 (p.2⁻¹)⁻¹ := hc p.1 (h p (by simp)) _
    have h2 := ih (fun q hq => h q (by simp [hq]))
    simp only [evW, inverseWord, List.map_cons, List.prod_cons] at h2 ⊢
    rw [star_mul', h1, h2]

theorem heckeWord_cons₂ (p : Σ v : RamanujanSelberg.Pl k, GL (Fin r) (v.adicCompletion k)) (l : LocalElementWord k r) (w : RamanujanSelberg.G k r → ℂ) :
    hkW (p :: l) w = RamanujanSelberg.hecke p.1 p.2 (hkW l w) := rfl

theorem heckeWord_append (l l' : LocalElementWord k r) (w : RamanujanSelberg.G k r → ℂ) : hkW (l ++ l') w = hkW l (hkW l' w) := by
  simp [hkW, List.foldr_append]
end

section
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem heckeWord_L2 (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (hL : ∀ (u : RamanujanSelberg.G k r → ℂ) (p : RamanujanSelberg.Pl k)
    (y : GL (Fin r) (p.adicCompletion k)), Z.L2 Sg u → p ∉ Sg → Z.L2 Sg (RamanujanSelberg.hecke p y u)) : ∀ (l : LocalElementWord k r) (w : RamanujanSelberg.G k r → ℂ), (∀ p ∈ l, p.1 ∉ Sg) → Z.L2 Sg w → Z.L2 Sg (hkW l w) := by
  intro l
  induction l with
  | nil => intro w _ hw; exact hw
  | cons p l ih =>
    intro w h hw
    rw [heckeWord_cons₂]
    exact hL _ p.1 p.2 (ih w (fun q hq => h q (by simp [hq])) hw) (h p (by simp))
end
end ArtinGaloisProofs.SquareIntegrable
