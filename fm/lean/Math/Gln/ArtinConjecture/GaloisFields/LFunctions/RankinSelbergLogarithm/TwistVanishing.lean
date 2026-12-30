import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergLogarithm.NormCharacterForm
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.PowerSumData
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.Main
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.i1
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.LocalGlobalCompatibilityInputs

theorem infC_eq_of_inf {F : Type} [Field F] [NumberField F] (f : RamanujanSelberg.Form F) (hS : Sph f.φ)
    (hu : ∀ τ, ∃! l, HasFormInfinitesimalCharacter f τ l) (τ : F →+* ℂ) (l : Multiset ℂ) (hl : RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l) : formInfinitesimalCharacter f τ = l := by
  have h1 : HasFormInfinitesimalCharacter f τ l :=
    ⟨f.φ, Submodule.subset_span ⟨hS, f.cusp, Filter.Eventually.of_forall fun _ _ h => h⟩, f.cusp.ne, hl⟩
  have hex : ∃ l, HasFormInfinitesimalCharacter f τ l := ⟨l, h1⟩
  unfold formInfinitesimalCharacter
  rw [dif_pos hex]
  exact (hu τ).unique hex.choose_spec h1

theorem sum_map_tenC (h : ℤ × ℂ → ℂ) (hh : ∀ a b, h (a + b) = h a + h b) (P Q : ComplexParameter₅) :
    ((tensorComplex P Q).map h).sum = Q.card * (P.map h).sum + P.card * (Q.map h).sum := by
  induction P using Multiset.induction_on with
  | empty => simp [tensorComplex]
  | cons a P ih =>
    have e : tensorComplex (a ::ₘ P) Q = (Q.map fun d => a + d) + tensorComplex P Q := by
      simp only [tensorComplex, Multiset.cons_bind]; rfl
    rw [e, Multiset.map_add, Multiset.sum_add, ih, Multiset.map_map]
    have e2 : ((Q.map (h ∘ fun d => a + d))).sum = Q.card * h a + (Q.map h).sum := by
      simp only [Function.comp_def, hh, Multiset.sum_map_add, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
    rw [e2]
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    push_cast
    ring

theorem datF_normCharacterForm {F : Type} [Field F] [NumberField F] (t : ℝ) (v : RamanujanSelberg.Pl F) (m : ℕ) :
    cuspFormDatum (chF (F := F) (-t)) v m = ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-(t * I * m)) := by
  simp only [cuspFormDatum]
  rw [ArtinGaloisProofs.e_tw.sat_eq (chF (F := F) (-t)).cusp.ne (normCharacterForm_satake (-t) v)]
  simp only [ps, Multiset.map_singleton, Multiset.sum_singleton]
  rw [← Complex.cpow_nat_mul]
  congr 1
  push_cast
  ring

theorem twist_zero (hT : Tree) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hr : LocalCorrespondence.IsLocalLanglandsData a ε r) {k : Type} [Field k]
    [NumberField k] [IsTotallyComplex k] {f g : RamanujanSelberg.Form k} (hf : IsNormalizedForm f) (hg : IsNormalizedForm g) {t : ℝ} (ht : Tw f g t) :
    t = 0 := by
  have hOps := ArtinGalois.EN.nOpsEx_holds hT.llc
  have fam : ∀ h : RamanujanSelberg.Form k, Sph h.φ → ∃ φ, OfForm r h φ := fun h hh =>
    ⟨_, ((hOps a ε r hr k k).2.2.2.2.2 h _).1 (hT.comp a ε r hr k (single h) fun _ => hh).1.choose_spec⟩
  set χ := chF (F := k) (-t) with hχdef
  have hχs : Sph χ.φ := normCharacterForm_spherical _
  obtain ⟨φ, hφ⟩ := fam f hf.1
  obtain ⟨c, hc⟩ := fam χ hχs
  obtain ⟨η, hη⟩ := ArtinGaloisProofs.LocalParameterResInd.exists_tensor_family₃ φ c
  have hAE : EqAtAlmostAllPlaces (cuspFormDatum g) (cuspFormDatum f * cuspFormDatum χ) := ht.mono fun v hv m hm => by
    rw [hv m hm, Pi.mul_apply, Pi.mul_apply, hχdef, datF_normCharacterForm]
  have hg' : OfForm r g η := (hT.compTw a ε r hr k f g φ η hφ hg.1).2 χ c rfl hc hη hAE
  have key : ∀ τ : k →+* ℂ, (formInfinitesimalCharacter g τ).sum = (formInfinitesimalCharacter f τ).sum + f.n * (formInfinitesimalCharacter χ τ).sum := by
    intro τ
    have hw : (InfinitePlace.mk τ).IsComplex := IsTotallyComplex.isComplex _
    have hcard1 : (c.co _ hw).card = 1 := by rw [c.dimC]; exact hc.1.symm
    have hcardn : (φ.co _ hw).card = f.n := by rw [φ.dimC]; exact hφ.1.symm
    have hco : η.co _ hw = tensorComplex (φ.co _ hw) (c.co _ hw) := hη.2.2 _ hw
    obtain ⟨gf1, gf2⟩ := (hT.conductorInfCharCompat₂ k g hg.1).2.2 a ε r hr η hg' _ hw
    obtain ⟨ff1, ff2⟩ := (hT.conductorInfCharCompat₂ k f hf.1).2.2 a ε r hr φ hφ _ hw
    obtain ⟨cf1, cf2⟩ := (hT.conductorInfCharCompat₂ k χ hχs).2.2 a ε r hr c hc _ hw
    rcases InfinitePlace.embedding_mk_eq τ with hτ | hτ
    · rw [hτ] at gf1 ff1 cf1
      rw [gf1, ff1, cf1, hco, sum_map_tenC _ (fun a b => by simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring), hcard1, hcardn]
      push_cast; ring
    · have hτ' : ComplexEmbedding.conjugate (InfinitePlace.mk τ).embedding = τ := by
        rw [hτ]; ext x; simp
      rw [hτ'] at gf2 ff2 cf2
      rw [gf2, ff2, cf2, hco, sum_map_tenC _ (fun a b => by simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring), hcard1, hcardn]
      push_cast; ring
  have hχinf : ∀ τ : k →+* ℂ, (formInfinitesimalCharacter χ τ).sum = t * I := fun τ => by
    rw [infC_eq_of_inf χ hχs (hT.conductorInfCharCompat₂ k χ hχs).2.1 τ _ (normCharacterForm_infinity_type (-t) τ (IsTotallyComplex.isComplex _))]
    simp
  have hsum := Finset.sum_congr rfl fun τ (_ : τ ∈ Finset.univ) => key τ
  rw [hg.2, Finset.sum_add_distrib, hf.2, ← Finset.mul_sum] at hsum
  simp only [hχinf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, zero_add] at hsum
  have hn : (f.n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 f.pos.ne'
  have hN : (Fintype.card (k →+* ℂ) : ℂ) ≠ 0 := by
    rw [NumberField.Embeddings.card]
    exact Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have h3 := hsum.symm
  rw [mul_eq_zero, mul_eq_zero, mul_eq_zero] at h3
  rcases h3 with h3 | (h3 | (h3 | h3))
  · exact absurd h3 hn
  · exact absurd h3 hN
  · exact_mod_cast h3
  · exact absurd h3 I_ne_zero

end ArtinGaloisProofs.i1
