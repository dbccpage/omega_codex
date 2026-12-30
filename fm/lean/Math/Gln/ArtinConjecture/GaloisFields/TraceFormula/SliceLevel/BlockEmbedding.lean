import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.LevelAndConductorCount
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceLevelBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St

theorem lev_P {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : Fix k r) (h : RamanujanSelberg.G k r → ℂ) (L : ℕ)
    (hh : ∀ u : RamanujanSelberg.G k r, (∀ i j, (u.val i j).1 = if i = j then 1 else 0) →
      (∀ v, cpt v u ∈ RamanujanSelberg.KO v r ∧ ∀ i j, Valued.v (((cpt v u).val - 1) i j) ≤ Valued.v (L : v.adicCompletion k)) →
      ∀ x, h (x * u) = h x) : Lev L (Z.P h) := by
  intro u h1 h2 g
  unfold Fix.P
  congr 1
  funext y
  congr 1
  congr 1
  funext a
  rw [← mul_assoc, hh u h1 h2]

variable {k : Fld} [NumberField k] [IsCMField k]

def emb (N r : ℕ) (a : RamanujanSelberg.G k r) : RamanujanSelberg.G k N :=
  GlobalChoices.un (of fun i j => if h : i.val < r ∧ j.val < r then a.val ⟨i, h.1⟩ ⟨j, h.2⟩ else if i = j then 1 else 0)

def uB (g : GlobalChoices k) (N r : ℕ) (b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) : RamanujanSelberg.G k N :=
  GlobalChoices.un (of fun i j => if i = j then 1 else if h : i < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ i.val then
      (if h' : r ≤ i.val ∧ j.val < N - r then (b.1 ⟨(i, j), h.1, h'.1, h'.2⟩).1 else b.2 ⟨(i, j), h.1, h.2.1, h.2.2, h'⟩) else 0)

def muH (g : GlobalChoices k) (N r : ℕ) : Measure ((QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) :=
  (Measure.pi fun _ => g.μm).prod (Measure.pi fun _ => g.μ)

theorem index_cond_of_pair {N r : ℕ} (hr : 2 * r ≤ N) (q : QL.OffBlockIndex N r) (m : Fin r) :
    (⟨m.val, by omega⟩ : Fin N) < q.1.2 ∧ ¬ q.1.2.val < r ∧ ¬ N - r ≤ m.val ∧ ¬ (r ≤ m.val ∧ q.1.2.val < N - r) := by
  obtain ⟨h1, h2, h3, h4⟩ := q.2
  refine ⟨?_, h2, ?_, ?_⟩
  · rw [Fin.lt_def]; simp only; omega
  · omega
  · omega

def sig (g : GlobalChoices k) (N r : ℕ) (hr : 2 * r ≤ N) (p : RamanujanSelberg.G k r) (b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) :
    (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k) :=
  (b.1, fun q => if h : q.1.1.val < r then
    ∑ m : Fin r, p.val ⟨q.1.1.val, h⟩ m * b.2 ⟨(⟨m.val, by omega⟩, q.1.2), index_cond_of_pair hr q m⟩ else b.2 q)

theorem H_eq (g : GlobalChoices k) (N r : ℕ) (Φ : RamanujanSelberg.G k N → ℂ) (f : RamanujanSelberg.G k r → ℝ) (a : RamanujanSelberg.G k r) :
    g.H N r Φ f a = (f a : ℂ) ^ (((N : ℂ) - r - 1) / 2) *
      ∫ b, Φ (g.act (GlobalChoices.un ((blockSwapMatrix N r).map (algebraMap k _))) (emb N r a * uB g N r b)) * ((g.Z N).χ (uB g N r b))⁻¹
        ∂(muH g N r) := rfl

end ArtinGaloisProofs.SliceLevelBound
