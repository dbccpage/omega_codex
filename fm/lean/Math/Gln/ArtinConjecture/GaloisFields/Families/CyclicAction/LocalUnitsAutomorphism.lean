import Gln.ArtinConjecture.GaloisFields.Families.CyclicAction.CompletionMaps
set_option autoImplicit false
open IsDedekindDomain NumberField UniformSpace
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.rk_cyc
variable {K : Type} [Field K] [NumberField K]

abbrev LocalUnitsProduct₃ (P : Set (HeightOneSpectrum (𝓞 K))) : Type := ∀ v : P, (v.1.adicCompletionIntegers K)ˣ

theorem hcs (P : Set (HeightOneSpectrum (𝓞 K))) (g : K ≃+* K) (e : P ≃ P)
    (hc : ∀ (v : P) (x : K), (e v).1.valuation K (g x) = v.1.valuation K x)
    (w : P) (x : K) : w.1.valuation K (g x) = (e.symm w).1.valuation K x := by
  have := hc (e.symm w) x
  rwa [Equiv.apply_symm_apply] at this

def pmap (P : Set (HeightOneSpectrum (𝓞 K))) (g : K ≃+* K) (e : P ≃ P)
    (hc : ∀ (v : P) (x : K), (e v).1.valuation K (g x) = v.1.valuation K x) : LocalUnitsProduct₃ P →* LocalUnitsProduct₃ P where
  toFun y w := umap g (e.symm w).1 w.1 (hcs P g e hc w) (y (e.symm w))
  map_one' := by funext _; simp
  map_mul' _ _ := by funext _; simp

variable (P : Set (HeightOneSpectrum (𝓞 K))) (g : K ≃+* K) (e : P ≃ P)
  (hc : ∀ (v : P) (x : K), (e v).1.valuation K (g x) = v.1.valuation K x)

theorem pmap_cont : Continuous (pmap P g e hc) :=
  continuous_pi fun w => (continuous_umap g _ _ _).comp (continuous_apply _)

theorem umap_apply_congr (y : LocalUnitsProduct₃ P) (w : HeightOneSpectrum (𝓞 K)) (a b : P) (h : a = b)
    (pa : ∀ x, w.valuation K (g x) = a.1.valuation K x) (pb : ∀ x, w.valuation K (g x) = b.1.valuation K x) :
    umap g a.1 w pa (y a) = umap g b.1 w pb (y b) := by
  subst h; rfl

theorem pmap_single (v : P) (u : (v.1.adicCompletionIntegers K)ˣ) :
    pmap P g e hc (Pi.mulSingle (M := fun w : P => (w.1.adicCompletionIntegers K)ˣ) v u) =
      Pi.mulSingle (M := fun w : P => (w.1.adicCompletionIntegers K)ˣ) (e v) (umap g v.1 (e v).1 (hc v) u) := by
  funext w
  obtain ⟨w0, rfl⟩ := e.surjective w
  show umap g (e.symm (e w0)).1 (e w0).1 _ (Pi.mulSingle (M := fun w : P => (w.1.adicCompletionIntegers K)ˣ) v u
    (e.symm (e w0))) = _
  rw [umap_apply_congr P g (Pi.mulSingle (M := fun w : P => (w.1.adicCompletionIntegers K)ˣ) v u) (e w0).1
    (e.symm (e w0)) w0 (e.symm_apply_apply w0) _ (hc w0)]
  by_cases h : w0 = v
  · subst h
    simp
  · have h' : e w0 ≠ e v := fun h2 => h (e.injective h2)
    rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h', map_one]

theorem torsion_le : CommGroup.torsion (LocalUnitsProduct₃ P) ≤ (CommGroup.torsion (LocalUnitsProduct₃ P)).comap (pmap P g e hc) := by
  intro y hy
  rw [Subgroup.mem_comap]
  rw [CommGroup.mem_torsion] at hy ⊢
  exact MonoidHom.isOfFinOrder (pmap P g e hc) hy

def torsionQuotientMap : LocalUnitsProduct₃ P ⧸ CommGroup.torsion (LocalUnitsProduct₃ P) →* LocalUnitsProduct₃ P ⧸ CommGroup.torsion (LocalUnitsProduct₃ P) :=
  QuotientGroup.map _ _ (pmap P g e hc) (torsion_le P g e hc)

theorem continuous_qmap : Continuous (torsionQuotientMap P g e hc) := by
  rw [(QuotientGroup.isQuotientMap_mk (CommGroup.torsion (LocalUnitsProduct₃ P))).continuous_iff]
  exact continuous_quot_mk.comp (pmap_cont P g e hc)

theorem torsionQuotientMap_mk (y : LocalUnitsProduct₃ P) :
    torsionQuotientMap P g e hc (QuotientGroup.mk y) =
      (QuotientGroup.mk (pmap P g e hc y) : LocalUnitsProduct₃ P ⧸ CommGroup.torsion (LocalUnitsProduct₃ P)) := rfl

end ArtinGaloisProofs.rk_cyc
