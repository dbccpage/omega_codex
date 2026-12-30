import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.HeckeWords.SquareIntegrable
set_option autoImplicit false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SquareIntegrable
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.S3

section
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k))
  (hL : ∀ (u : RamanujanSelberg.G k r → ℂ) (p : RamanujanSelberg.Pl k) (y : GL (Fin r) (p.adicCompletion k)), Z.L2 Sg u → p ∉ Sg →
    Z.L2 Sg (RamanujanSelberg.hecke p y u))
  (hC : ∀ (u : RamanujanSelberg.G k r → ℂ) (p p' : RamanujanSelberg.Pl k) (y : GL (Fin r) (p.adicCompletion k))
    (y' : GL (Fin r) (p'.adicCompletion k)), Z.L2 Sg u → p ∉ Sg → p' ∉ Sg →
    RamanujanSelberg.hecke p y (RamanujanSelberg.hecke p' y' u) = RamanujanSelberg.hecke p' y' (RamanujanSelberg.hecke p y u))
include hL hC

theorem comm1 (q : Σ v : RamanujanSelberg.Pl k, GL (Fin r) (v.adicCompletion k)) (hq : q.1 ∉ Sg) :
    ∀ (m : LocalElementWord k r) (w : RamanujanSelberg.G k r → ℂ), (∀ p ∈ m, p.1 ∉ Sg) → Z.L2 Sg w →
      hkW m (RamanujanSelberg.hecke q.1 q.2 w) = RamanujanSelberg.hecke q.1 q.2 (hkW m w) := by
  intro m
  induction m with
  | nil => intro w _ _; rfl
  | cons p m ih =>
    intro w h hw
    have hm : ∀ p ∈ m, p.1 ∉ Sg := fun q hq => h q (by simp [hq])
    rw [heckeWord_cons₂, heckeWord_cons₂, ih w hm hw]
    exact hC _ p.1 q.1 p.2 q.2 (heckeWord_L2 Z Sg hL m w hm hw) (h p (by simp)) hq

theorem heckeWord_comm : ∀ (l m : LocalElementWord k r) (w : RamanujanSelberg.G k r → ℂ), (∀ p ∈ l, p.1 ∉ Sg) → (∀ p ∈ m, p.1 ∉ Sg) → Z.L2 Sg w →
    hkW l (hkW m w) = hkW m (hkW l w) := by
  intro l
  induction l with
  | nil => intro m w _ _ _; rfl
  | cons p l ih =>
    intro m w hl hm hw
    have hl' : ∀ p ∈ l, p.1 ∉ Sg := fun q hq => hl q (by simp [hq])
    rw [heckeWord_cons₂, heckeWord_cons₂, ih m w hl' hm hw]
    exact (comm1 Z Sg hL hC p (hl p (by simp)) m _ hm (heckeWord_L2 Z Sg hL l w hl' hw)).symm
end

section
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k))
  (hL : ∀ (u : RamanujanSelberg.G k r → ℂ) (p : RamanujanSelberg.Pl k) (y : GL (Fin r) (p.adicCompletion k)), Z.L2 Sg u → p ∉ Sg →
    Z.L2 Sg (RamanujanSelberg.hecke p y u))
  (hC : ∀ (u : RamanujanSelberg.G k r → ℂ) (p p' : RamanujanSelberg.Pl k) (y : GL (Fin r) (p.adicCompletion k))
    (y' : GL (Fin r) (p'.adicCompletion k)), Z.L2 Sg u → p ∉ Sg → p' ∉ Sg →
    RamanujanSelberg.hecke p y (RamanujanSelberg.hecke p' y' u) = RamanujanSelberg.hecke p' y' (RamanujanSelberg.hecke p y u))
  (hA : ∀ (u u' : RamanujanSelberg.G k r → ℂ) (p : RamanujanSelberg.Pl k) (y : GL (Fin r) (p.adicCompletion k)), Z.L2 Sg u → Z.L2 Sg u' →
    p ∉ Sg → ∫ g in Z.D, RamanujanSelberg.hecke p y u g * star (u' g) ∂Z.μ = ∫ g in Z.D, u g * star (RamanujanSelberg.hecke p y⁻¹ u' g) ∂Z.μ)
include hL hC hA

theorem adj : ∀ (m : LocalElementWord k r) (f h : RamanujanSelberg.G k r → ℂ), (∀ p ∈ m, p.1 ∉ Sg) → Z.L2 Sg f → Z.L2 Sg h →
    ∫ g in Z.D, hkW (inverseWord m) f g * star (h g) ∂Z.μ = ∫ g in Z.D, f g * star (hkW m h g) ∂Z.μ := by
  intro m
  induction m with
  | nil => intro f h _ _ _; rfl
  | cons q m ih =>
    intro f h hm hf hh
    have hq : q.1 ∉ Sg := hm q (by simp)
    have hm' : ∀ p ∈ m, p.1 ∉ Sg := fun p hp => hm p (by simp [hp])
    have e : hkW (inverseWord (q :: m)) f = RamanujanSelberg.hecke q.1 q.2⁻¹ (hkW (inverseWord m) f) := rfl
    rw [e, hA _ h q.1 q.2⁻¹ (heckeWord_L2 Z Sg hL _ f (invWord_not_mem hm') hf) hh hq, inv_inv,
      ih f _ hm' hf (hL h q.1 q.2 hh hq), comm1 Z Sg hL hC q hq m h hm' hh, heckeWord_cons₂]
end
theorem rcomm {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k))
    (hL : ∀ (u : RamanujanSelberg.G k r → ℂ) (p : RamanujanSelberg.Pl k) (y : GL (Fin r) (p.adicCompletion k)), Z.L2 Sg u → p ∉ Sg →
      Z.L2 Sg (RamanujanSelberg.hecke p y u)) (α : RamanujanSelberg.G k r → ℂ)
    (hR : ∀ (w : RamanujanSelberg.G k r → ℂ) (p : RamanujanSelberg.Pl k) (y : GL (Fin r) (p.adicCompletion k)), Z.L2 Sg w → p ∉ Sg →
      Z.R α (RamanujanSelberg.hecke p y w) = RamanujanSelberg.hecke p y (Z.R α w)) :
    ∀ (l : LocalElementWord k r) (w : RamanujanSelberg.G k r → ℂ), (∀ p ∈ l, p.1 ∉ Sg) → Z.L2 Sg w → hkW l (Z.R α w) = Z.R α (hkW l w) := by
  intro l
  induction l with
  | nil => intro w _ _; rfl
  | cons p l ih =>
    intro w h hw
    have hl : ∀ p ∈ l, p.1 ∉ Sg := fun q hq => h q (by simp [hq])
    rw [heckeWord_cons₂, heckeWord_cons₂, ih w hl hw, hR _ p.1 p.2 (heckeWord_L2 Z Sg hL l w hl hw) (h p (by simp))]

end ArtinGaloisProofs.SquareIntegrable
