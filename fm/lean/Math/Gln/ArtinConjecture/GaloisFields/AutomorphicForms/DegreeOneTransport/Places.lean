import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.Part05
import Gln.ArtinConjecture.GaloisFields.LFunctions.InductionAdjunction.ProjectionFormula
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.e_one

theorem incl_refl (k : CharactersWithLocalConditions.Fld) : AutomorphicRepresentationsGL.incl (le_refl k) = RingHom.id k := by
  ext x; rfl

theorem mapRingHom_refl (k : CharactersWithLocalConditions.Fld) [NumberField k] (a : 𝓞 k) :
    RingOfIntegers.mapRingHom (AutomorphicRepresentationsGL.incl (le_refl k)) a = a := by
  rw [incl_refl]; rfl

theorem eq_of_over_refl (k : CharactersWithLocalConditions.Fld) [NumberField k] {u u' : AdelicSymplecticBasics.Pl k} (h : AutomorphicRepresentationsGL.PlaceLiesOver₆ (le_refl k) u u') : u' = u := by
  apply HeightOneSpectrum.ext
  rw [← h]
  ext a
  simp only [Ideal.mem_comap, mapRingHom_refl]

theorem point_over_self (x : WeilDeligneTheory.Pt) : WeilDeligneTheory.Ov x x (WeilDeligneTheory.mv x x) := by
  have h1 : WeilDeligneTheory.Ov x x 1 := ⟨le_rfl, one_mem _, by simp⟩
  have h : ∃ s, s ∈ CharactersWithLocalConditions.Gal x.k ∧ x.P = s • x.P := ⟨1, h1.mem, h1.eq⟩
  have := Classical.epsilon_spec h
  exact ⟨le_rfl, this.1, this.2⟩

theorem restrict_parameter_self (x : WeilDeligneTheory.Pt) (φ : WeilDeligneTheory.Par x) : AutomorphicRepresentationsGL.resP x x (WeilDeligneTheory.mv x x) φ = φ := by
  have h1 : WeilDeligneTheory.Ov x x 1 := ⟨le_rfl, one_mem _, by simp⟩
  rw [(WeilDeligneDictionary.indep.2.1 x x _ _ (point_over_self x) h1).1]
  exact WeilDeligneDictionary.indep.2.2 x φ

theorem resInf_refl (k : CharactersWithLocalConditions.Fld) [NumberField k] (φ : TotallyRealAndCMFunctoriality.Fam k) : AdmissibleField.In.ResInf (le_refl k) φ φ := by
  refine ⟨fun v w h => ?_, fun w => ?_⟩
  · have : w = v := by
      apply Subtype.ext
      rw [← h, incl_refl]
      ext x; rfl
    rw [this]
  · obtain ⟨w, hw⟩ := w
    rw [incl_refl, RingHom.comp_id]
    have hr : ¬ (InfinitePlace.mk w.embedding).IsReal := by
      rw [InfinitePlace.mk_embedding]; exact InfinitePlace.not_isReal_iff_isComplex.2 hw
    have he : w.embedding = (InfinitePlace.mk w.embedding).embedding := by rw [InfinitePlace.mk_embedding]
    unfold AdmissibleField.In.atEm
    rw [dif_neg hr, if_pos he]
    congr 1
    exact Subtype.ext (InfinitePlace.mk_embedding w).symm

section two
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem place_transport_eq_under {k : CharactersWithLocalConditions.Fld} [NumberField k] (σ0 : k ≃+* F) (σ1 : k ≃+* K)
    (hc : ∀ a, σ1 a = algebraMap F K (σ0 a)) (w : RamanujanSelberg.Pl K) :
    AutomorphicRepresentationsGL.plE σ1 w = AutomorphicRepresentationsGL.plE σ0 (w.under (𝓞 F)) := by
  refine (AutomorphicRepresentationsGL.Over.eq fun a => ?_).symm
  rw [AutomorphicRepresentationsGL.over_placeTransport σ0 (w.under (𝓞 F)) a]
  have e : RingOfIntegers.mapRingHom σ1.toRingHom a =
      algebraMap (𝓞 F) (𝓞 K) (RingOfIntegers.mapRingHom σ0.toRingHom a) := Subtype.ext (hc a.1)
  rw [e]
  rfl

omit [NumberField F] [NumberField K] in
theorem surj (h : Module.finrank F K = 1) : Function.Surjective (algebraMap F K) := fun y => by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : K) one_ne_zero).1 h y
  exact ⟨c, by rw [← hc, Algebra.smul_def, mul_one]⟩

def eqv (h : Module.finrank F K = 1) : F ≃+* K :=
  RingEquiv.ofBijective (algebraMap F K) ⟨(algebraMap F K).injective, surj h⟩

theorem eqv_apply (h : Module.finrank F K = 1) (x : F) : eqv h x = algebraMap F K x := rfl

theorem inertia_one (h : Module.finrank F K = 1) (w : RamanujanSelberg.Pl K) : w.asIdeal.inertiaDeg (𝓞 F) = 1 := by
  have e := ArtinGaloisProofs.e_adj.sum_ramificationIdx_mul_inertiaDeg_over (F := F) (K := K) (w.under (𝓞 F))
  rw [h] at e
  have hm : w ∈ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) (w.under (𝓞 F))).toFinset := by simp
  have hle := Finset.single_le_sum
    (f := fun w : RamanujanSelberg.Pl K => w.asIdeal.ramificationIdx (𝓞 F) * ArtinGaloisProofs.e_adj.fd F w) (fun _ _ => Nat.zero_le _) hm
  rw [e] at hle
  have h1 := ArtinGaloisProofs.e_adj.fd_pos (F := F) w
  have h2 : ArtinGaloisProofs.e_adj.fd F w ≤ w.asIdeal.ramificationIdx (𝓞 F) * ArtinGaloisProofs.e_adj.fd F w :=
    Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos _ _)
  have h3 : w.asIdeal.ramificationIdx (𝓞 F) * ArtinGaloisProofs.e_adj.fd F w ≤ 1 := hle
  have : ArtinGaloisProofs.e_adj.fd F w = 1 := by omega
  exact this

theorem ae_under {P : RamanujanSelberg.Pl F → Prop} (hP : ∀ᶠ v in cofinite, P v) :
    ∀ᶠ w in cofinite, P ((w : RamanujanSelberg.Pl K).under (𝓞 F)) := by
  rw [Filter.eventually_cofinite] at hP ⊢
  exact hP.preimage' fun v _ => RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v

end two
end ArtinGaloisProofs.e_one
