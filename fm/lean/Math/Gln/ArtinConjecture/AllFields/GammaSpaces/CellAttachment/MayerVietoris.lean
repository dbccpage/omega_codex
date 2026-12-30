import Gln.ArtinConjecture.AllFields.GammaSpaces.Simplicial.DiagonalLemma
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology HomologicalComplex
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Cell

variable {R : Type} [CommRing R] {K L : ChainComplex (ModuleCat.{0} R) ℕ} {i : ℕ}

lemma d_map (f : K ⟶ L) (i j : ℕ) (z) : L.d i j (f.f i z) = f.f j (K.d i j z) := congrArg (·.hom z) (f.comm i j)
@[simp] lemma d_d (i j k : ℕ) (z) : K.d j k (K.d i j z) = 0 := congrArg (·.hom z) (K.d_comp_d i j k)

def Cls (K : ChainComplex (ModuleCat.{0} R) ℕ) (z : K.X i) (h : K.homology i) : Prop := ∃ c, K.iCycles i c = z ∧ K.homologyπ i c = h

variable {z z' : K.X i} {h h' : K.homology i}

lemma exists_cycle (h : K.homology i) : ∃ z, Cls K z h :=
  let ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ i)).1 inferInstance h; ⟨_, c, rfl, hc⟩

lemma exists_cls (hz : ∀ j, j + 1 = i → K.d i j z = 0) : ∃ h, Cls K z h := by
  have hz : ∀ j, K.d i j z = 0 := fun j => by
    by_cases h : j + 1 = i
    exacts [hz j h, congrArg (·.hom z) (K.shape i j h)]
  obtain ⟨c, hc⟩ := (ShortComplex.moduleCat_exact_iff _).1
    ((ShortComplex.mk _ _ (K.iCycles_d i _)).exact_of_f_is_kernel (K.cyclesIsKernel i _ rfl)) z (hz _)
  exact ⟨_, c, hc, rfl⟩

namespace Cls
lemma d (j : ℕ) : Cls K z h → K.d i j z = 0 := by rintro ⟨c, rfl, -⟩; exact congrArg (·.hom c) (K.iCycles_d i j)
lemma sub : Cls K z h → Cls K z' h' → Cls K (z - z') (h - h') := by
  rintro ⟨c, rfl, rfl⟩ ⟨c', rfl, rfl⟩; exact ⟨c - c', map_sub _ _ _, map_sub _ _ _⟩
lemma map (f : K ⟶ L) : Cls K z h → Cls L (f.f i z) (homologyMap f i h) := by
  rintro ⟨c, rfl, rfl⟩
  exact ⟨cyclesMap f i c, congrArg (·.hom c) (cyclesMap_i f i), (congrArg (·.hom c) (homologyπ_naturality f i)).symm⟩
lemma zero_iff : Cls K z h → (h = 0 ↔ ∃ w, K.d (i + 1) i w = z) := by
  rintro ⟨c, rfl, rfl⟩
  have := (ShortComplex.mk _ _ (K.toCycles_comp_homologyπ (i + 1) i)).exact_of_g_is_cokernel (K.homologyIsCokernel (i + 1) i (by simp))
  refine (SetLike.ext_iff.1 this.moduleCat_range_eq_ker c).symm.trans (exists_congr fun w => ?_)
  rw [← K.toCycles_i (i + 1) i]
  exact ((ModuleCat.mono_iff_injective (K.iCycles i)).1 inferInstance).eq_iff.symm
lemma zero (c : Cls K z h) (hz : z = 0) : h = 0 := c.zero_iff.2 ⟨0, by simp [hz]⟩
lemma unique (c : Cls K z h) (c' : Cls K z h') : h = h' := sub_eq_zero.1 ((c.sub c').zero (sub_self _))
end Cls

lemma quasiIso_iff_bij (f : K ⟶ L) : QuasiIso f ↔ ∀ i, Function.Bijective (homologyMap f i) := by
  simp only [quasiIso_iff, quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]

variable {U V V' W U₁ V₁ V₁' W₁ : ChainComplex (ModuleCat.{0} R) ℕ} {f : U ⟶ V} {g : U ⟶ V'} {u : V ⟶ W} {v : V' ⟶ W} [Mono f]

lemma mvExact (s : IsPushout f g u v) : s.shortComplex.ShortExact :=
  { exact := s.exact_shortComplex, epi_g := s.epi_shortComplex_g, mono_f := by have := mono_of_mono_fac (biprod.lift_fst f (-g)); exact this }

def mvδ (s : IsPushout f g u v) (i : ℕ) : W.homology (i + 1) ⟶ U.homology i := (mvExact s).δ (i + 1) i rfl

lemma mvδ_natural (s : IsPushout f g u v) {f₁ : U₁ ⟶ V₁} {g₁ : U₁ ⟶ V₁'} {u₁ : V₁ ⟶ W₁} {v₁ : V₁' ⟶ W₁} [Mono f₁] (s₁ : IsPushout f₁ g₁ u₁ v₁)
    (a : U ⟶ U₁) (b : V ⟶ V₁) (c : V' ⟶ V₁') (d : W ⟶ W₁) (h₁ : a ≫ f₁ = f ≫ b) (h₂ : a ≫ g₁ = g ≫ c) (h₃ : b ≫ u₁ = u ≫ d)
    (h₄ : c ≫ v₁ = v ≫ d) (i : ℕ) : mvδ s i ≫ homologyMap a i = homologyMap d (i + 1) ≫ mvδ s₁ i :=
  HomologySequence.δ_naturality (S₁ := s.shortComplex) (S₂ := s₁.shortComplex) ⟨a, biprod.map b c, d,
    show a ≫ biprod.lift f₁ (-g₁) = biprod.lift f (-g) ≫ biprod.map b c by apply biprod.hom_ext <;> simp [h₁, h₂],
    show biprod.map b c ≫ biprod.desc u₁ v₁ = biprod.desc u v ≫ d by apply biprod.hom_ext' <;> simp [h₃, h₄]⟩ _ _ _ _ _

lemma mv_kernel (s : IsPushout f g u v) (hV : ∀ i, IsZero (V.homology i)) (hg : ∀ i, Function.Surjective (homologyMap g i)) :
    IsZero (W.homology 0) ∧ ∀ i, Function.Injective (mvδ s i) ∧ Function.Exact (mvδ s i) (homologyMap g i) := by
  have h₁ := (quasiIso_iff_bij (biprod.snd : V ⊞ V' ⟶ V')).1 ((quasiIso_g_iff (ShortComplex.Splitting.ofHasBinaryBiproduct V V').shortExact).2 hV)
  have h₂ : ∀ i x, homologyMap (biprod.snd : V ⊞ V' ⟶ V') i (homologyMap (biprod.lift f (-g)) i x) = -homologyMap g i x := fun i x => by
    rw [← ModuleCat.comp_apply, ← homologyMap_comp, biprod.lift_snd, homologyMap_neg]; rfl
  have h₃ : ∀ i, homologyMap s.shortComplex.g i = 0 := fun i => ((mvExact s).homology_exact₂ i).epi_f_iff.1
    ((ModuleCat.epi_iff_surjective (homologyMap (biprod.lift f (-g)) i)).2 fun y =>
      (hg i (-homologyMap (biprod.snd : V ⊞ V' ⟶ V') i y)).imp fun x hx => (h₁ i).1 (by rw [h₂, hx, neg_neg]))
  have := epi_homologyMap_zero (mvExact s)
  have h₀ := IsZero.of_epi_eq_zero _ (h₃ 0)
  refine ⟨h₀, fun i =>
    ⟨(ModuleCat.mono_iff_injective _).1 (((mvExact s).homology_exact₃ (i + 1) i rfl).mono_g (h₃ _)), fun x => ?_⟩⟩
  rw [← neg_eq_zero, ← h₂, map_eq_zero_iff _ (h₁ i).1]
  exact (SetLike.ext_iff.1 ((mvExact s).homology_exact₁ (i + 1) i rfl).moduleCat_range_eq_ker x).symm

lemma mv_quasiIso (s : IsPushout f g u v) (hf : QuasiIso f) : QuasiIso v := by
  have key {K L : ChainComplex (ModuleCat.{0} R) ℕ} (f : K ⟶ L) (_ : Mono f) : QuasiIso f ↔ ∀ i, IsZero ((cokernel f).homology i) :=
    quasiIso_f_iff (S := .mk f _ (cokernel.condition f)) { exact := ShortComplex.exact_cokernel f }
  have := isIso_cokernel_map_of_isPushout s
  exact (key v (Abelian.mono_inr_of_isColimit _ _ s.isColimit)).2 fun i =>
    ((key f ‹_›).1 hf i).of_iso (homologyMapIso (asIso (cokernel.map _ _ _ _ s.w)).symm i)

end ArtinAllFields.GammaSpaceModel.Cell
