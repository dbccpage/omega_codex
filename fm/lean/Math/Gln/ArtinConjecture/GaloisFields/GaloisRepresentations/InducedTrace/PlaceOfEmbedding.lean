import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.DedekindDomain.CompletionBaseChange
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.InducedTraceFormula
open LocalCorrespondence (lf)

theorem eq_on {F : Type} [Field F] [NumberField F] {v : RamanujanSelberg.Pl F} {M : Type} [TopologicalSpace M] [T2Space M]
    {f g : v.adicCompletion F → M} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ a : F, f (algebraMap F _ a) = g (algebraMap F _ a)) : f = g :=
  (HeightOneSpectrum.denseRange_algebraMap F v).equalizer hf hg (funext h)

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem f_eq {v : RamanujanSelberg.Pl F} (u : v.Extension (𝓞 K)) (e : LocalCorrespondence.Ext (lf v) (lf u.1)) (he : e.Over) :
    (e.f : v.adicCompletion F → u.1.adicCompletion K) = Extension.adicCompletionSemialgHom F K u := by
  have hc : Continuous (Extension.adicCompletionSemialgHom F K u) :=
    Extension.adicCompletionSemialgHom_continuous F K u
  exact eq_on e.cont hc fun a => by
    rw [he a]
    exact ((Extension.adicCompletionSemialgHom F K u).commutes a).symm

theorem adicCompletion_baseChange_tmul {v : RamanujanSelberg.Pl F} (u : v.Extension (𝓞 K)) (y : K) (a : v.adicCompletion F) :
    adicCompletion.baseChange F K (𝓞 K) v (y ⊗ₜ a) u =
      algebraMap K (u.1.adicCompletion K) y * Extension.adicCompletionSemialgHom F K u a :=
  adicCompletion.baseChange_tmul_apply F K (𝓞 K) v y a u

theorem adicCompletion_baseChange_surjective (v : RamanujanSelberg.Pl F) (z : ∀ u : v.Extension (𝓞 K), u.1.adicCompletion K) :
    ∃ t, adicCompletion.baseChange F K (𝓞 K) v t = z := by
  obtain ⟨t, ht⟩ := adicCompletion.baseChangeRight_surjective F K (𝓞 K) v z
  exact ⟨t, by rw [← ht]; exact (congrFun (SemialgHom.baseChangeRightOfAlgebraMap_coe _) t).symm⟩

theorem gen_ext {v : RamanujanSelberg.Pl F} (u : v.Extension (𝓞 K)) (e : LocalCorrespondence.Ext (lf v) (lf u.1)) (he : e.Over)
    {R : Type} [CommRing R] (φ₁ φ₂ : u.1.adicCompletion K →+* R)
    (h1 : ∀ y : K, φ₁ (algebraMap K _ y) = φ₂ (algebraMap K _ y))
    (h2 : ∀ a, φ₁ (e.f a) = φ₂ (e.f a)) : φ₁ = φ₂ := by
  have hf := f_eq u e he
  ext z
  have key : ∀ t, φ₁ (adicCompletion.baseChange F K (𝓞 K) v t u) =
      φ₂ (adicCompletion.baseChange F K (𝓞 K) v t u) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [adicCompletion_baseChange_tmul, map_mul, map_mul, h1 x, ← hf, h2 y]
    | add s t hs ht' =>
      rw [map_add, Pi.add_apply, map_add, map_add, hs, ht']
  obtain ⟨t, ht⟩ := adicCompletion_baseChange_surjective v (Pi.single u z)
  have hz : z = adicCompletion.baseChange F K (𝓞 K) v t u := by rw [ht, Pi.single_eq_same]
  rw [hz]
  exact key t

def tau {v : RamanujanSelberg.Pl F} {u : RamanujanSelberg.Pl K} (e : LocalCorrespondence.Ext (lf v) (lf u)) : u.adicCompletion K →+* (lf v).Kb :=
  e.b.symm.toRingHom.comp (algebraMap (lf u).K (lf u).Kb)

theorem tau_f {v : RamanujanSelberg.Pl F} {u : RamanujanSelberg.Pl K} (e : LocalCorrespondence.Ext (lf v) (lf u)) (a : (lf v).K) :
    tau e (e.f a) = algebraMap (lf v).K (lf v).Kb a := by
  unfold tau
  rw [RingHom.comp_apply, ← e.comm]
  exact e.b.symm_apply_apply _

theorem tau_y {v : RamanujanSelberg.Pl F} {u : RamanujanSelberg.Pl K} (e : LocalCorrespondence.Ext (lf v) (lf u)) (σ : K →+* (lf v).Kb)
    (hd : ∀ y : K, e.b (σ y) = algebraMap (lf u).K (lf u).Kb (algebraMap K (lf u).K y)) (y : K) :
    tau e (algebraMap K _ y) = σ y := by
  unfold tau
  rw [RingHom.comp_apply, ← hd y]
  exact e.b.symm_apply_apply _

theorem place_unique {v : RamanujanSelberg.Pl F} (u₁ u₂ : v.Extension (𝓞 K)) (e₁ : LocalCorrespondence.Ext (lf v) (lf u₁.1))
    (e₂ : LocalCorrespondence.Ext (lf v) (lf u₂.1)) (he₁ : e₁.Over) (he₂ : e₂.Over) (σ : K →+* (lf v).Kb)
    (hd₁ : ∀ y : K, e₁.b (σ y) = algebraMap (lf u₁.1).K (lf u₁.1).Kb (algebraMap K (lf u₁.1).K y))
    (hd₂ : ∀ y : K, e₂.b (σ y) = algebraMap (lf u₂.1).K (lf u₂.1).Kb (algebraMap K (lf u₂.1).K y)) :
    u₁ = u₂ := by
  by_contra hne
  have hf₁ := f_eq u₁ e₁ he₁
  have hf₂ := f_eq u₂ e₂ he₂
  have key : ∀ t, tau e₁ (adicCompletion.baseChange F K (𝓞 K) v t u₁) =
      tau e₂ (adicCompletion.baseChange F K (𝓞 K) v t u₂) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [adicCompletion_baseChange_tmul, adicCompletion_baseChange_tmul, map_mul, map_mul, tau_y e₁ σ hd₁, tau_y e₂ σ hd₂, ← hf₁, ← hf₂, tau_f, tau_f]
    | add s t hs ht' =>
      rw [map_add, Pi.add_apply, Pi.add_apply, map_add, map_add, hs, ht']
  obtain ⟨t, ht⟩ := adicCompletion_baseChange_surjective v (Pi.single u₁ 1)
  have := key t
  rw [ht, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne), map_one, map_zero] at this
  exact one_ne_zero this

end ArtinGaloisProofs.InducedTraceFormula
