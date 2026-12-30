import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.GaloisStability
import Gln.ArtinConjecture.GaloisFields.Adeles.GaloisAction.InfiniteAdeleMap
import Gln.ArtinConjecture.GaloisFields.RealGroups.AlgebraicExtension.Existence
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
namespace ArtinGaloisProofs.ArchimedeanAutomorphism
variable {B : Base} (D : Datum B)

theorem phi_comp (j : DworkFamily.St.Qb →+* ℂ) (g : DworkFamily.St.AbsGaloisRat) (gK : D.K →+* D.K)
    (hgK : ∀ x : D.K, ((gK x : D.K) : DworkFamily.St.Qb) = g (x : DworkFamily.St.Qb)) (ι : D.K →+* ℂ) :
    Phi D j (ι.comp gK) ↔ (Phi D j ι ↔ g ∈ DworkFamily.St.Gal B.E) := by
  let inc : B.E →+* D.K := (IntermediateField.inclusion D.hEK).toRingHom
  have hphi : ∀ κ : D.K →+* ℂ, Phi D j κ ↔ κ.comp inc = j.comp (algebraMap B.E DworkFamily.St.Qb) := fun κ =>
    ⟨fun h => RingHom.ext fun x => h (inc x) x.2, fun h x hx => RingHom.congr_fun h ⟨x, hx⟩⟩
  rw [hphi, hphi]
  have hiff : (ι.comp gK).comp inc = ι.comp inc ↔ g ∈ DworkFamily.St.Gal B.E := by
    constructor
    · intro h
      rw [DworkFamily.St.Gal, IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have e : gK (inc ⟨x, hx⟩) = inc ⟨x, hx⟩ := ι.injective (RingHom.congr_fun h ⟨x, hx⟩)
      exact (hgK _).symm.trans (congrArg Subtype.val e)
    · intro h
      rw [DworkFamily.St.Gal, IntermediateField.mem_fixingSubgroup_iff] at h
      refine RingHom.ext fun x => congrArg ι (Subtype.ext ?_)
      exact (hgK _).trans (h _ x.2)
  rw [← hiff]
  have h2 : Fintype.card (B.E →+* ℂ) = 2 := (NumberField.Embeddings.card B.E ℂ).trans B.dE
  generalize (ι.comp gK).comp inc = a
  generalize ι.comp inc = b
  generalize j.comp (algebraMap B.E DworkFamily.St.Qb) = c
  constructor
  · rintro rfl
    exact eq_comm
  · intro h
    by_contra hac
    by_cases hbc : b = c
    · exact hac ((h.1 hbc).trans hbc)
    · have hab : a ≠ b := fun e => hbc (h.2 e)
      have : ({a, b, c} : Finset (B.E →+* ℂ)).card ≤ 2 := h2 ▸ Finset.card_le_univ _
      simp [hab, hac, hbc] at this

theorem ext_alg (ι : D.K →+* ℂ) (x : D.K) :
    ext D ι (algebraMap D.K (InfiniteAdeleRing D.K) x (InfinitePlace.mk ι)) = ι x := by
  have e : InfinitePlace.Completion.extensionEmbedding (InfinitePlace.mk ι)
      (algebraMap D.K (InfiniteAdeleRing D.K) x (InfinitePlace.mk ι)) = (InfinitePlace.mk ι).embedding x :=
    InfinitePlace.Completion.extensionEmbedding_coe _ _
  unfold ArtinGalois.HarmonicFormComparison.ext
  split_ifs with h
  · rw [e, h]
  · have h' : ComplexEmbedding.conjugate (InfinitePlace.mk ι).embedding = ι :=
      (InfinitePlace.mk_eq_iff.1 (InfinitePlace.mk_embedding (InfinitePlace.mk ι))).resolve_left h
    show starRingEnd ℂ _ = _
    rw [e]
    exact RingHom.congr_fun h' x

theorem ext_cont (ι : D.K →+* ℂ) : Continuous (ext D ι) := by
  unfold ArtinGalois.HarmonicFormComparison.ext
  split_ifs
  · exact (InfinitePlace.Completion.isometry_extensionEmbedding (InfinitePlace.mk ι)).continuous
  · exact Complex.continuous_conj.comp (InfinitePlace.Completion.isometry_extensionEmbedding (InfinitePlace.mk ι)).continuous

abbrev co (ι : D.K →+* ℂ) : AdeleRing (𝓞 D.K) D.K →+* ℂ :=
  (ext D ι).comp ((Pi.evalRingHom _ (InfinitePlace.mk ι)).comp (RingHom.fst _ _))

theorem co_cont (ι : D.K →+* ℂ) : Continuous (co D ι) :=
  (ext_cont D ι).comp ((continuous_apply (InfinitePlace.mk ι)).comp continuous_fst)

def e0 : AdeleRing (𝓞 D.K) D.K := ((1 : InfiniteAdeleRing D.K), (0 : FiniteAdeleRing (𝓞 D.K) D.K))

theorem co_trans (gK : D.K →+* D.K) (a : AdeleRing (𝓞 D.K) D.K ≃+* AdeleRing (𝓞 D.K) D.K) (hc : Continuous a)
    (halg : ∀ x : D.K, a (algebraMap D.K _ x) = algebraMap D.K _ (gK x)) (he : a (e0 D) = e0 D)
    (ι : D.K →+* ℂ) (z : AdeleRing (𝓞 D.K) D.K) : co D ι (a z) = co D (ι.comp gK) z := by
  let F : InfiniteAdeleRing D.K → ℂ := fun y => co D ι (a (y, 0))
  have hF : Continuous F := (co_cont D ι).comp (hc.comp (continuous_id.prodMk continuous_const))
  let G : InfiniteAdeleRing D.K → ℂ := fun y => ext D (ι.comp gK) (y (InfinitePlace.mk (ι.comp gK)))
  have hG : Continuous G := (ext_cont D _).comp (continuous_apply _)
  have hz : ∀ z : AdeleRing (𝓞 D.K) D.K, co D ι (a z) = F z.1 := by
    intro z
    have e : ((z.1, 0) : AdeleRing (𝓞 D.K) D.K) = z * e0 D :=
      Prod.ext (mul_one z.1).symm (mul_zero z.2).symm
    show _ = co D ι (a (z.1, 0))
    rw [e, map_mul, map_mul, he]
    show _ = _ * ext D ι 1
    rw [map_one, mul_one]
  have key : F = G := (InfiniteAdeleRing.denseRange_algebraMap D.K).equalizer hF hG (funext fun x => by
    show F (algebraMap D.K (AdeleRing (𝓞 D.K) D.K) x).1 = G _
    rw [← hz, halg]
    exact (ext_alg D ι (gK x)).trans (ext_alg D (ι.comp gK) x).symm)
  rw [hz, key]
  rfl

end ArtinGaloisProofs.ArchimedeanAutomorphism
