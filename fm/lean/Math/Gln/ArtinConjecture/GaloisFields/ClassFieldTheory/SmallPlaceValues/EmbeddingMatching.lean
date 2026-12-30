import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.EmbeddingCount
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeWeightsAtInfinity
open DworkFamily.St (Fld Qb Ql)
open ArtinGalois.Fam
open ArtinGaloisProofs.PlaceEmbeddingCount (CompletionContinuousEmbedding restrictCompletionEmbedding cres_injective cres_induces_place exists_cres_eq_of_induces_place)

variable {p : ℕ} [Fact p.Prime]

theorem exists_ext {L : Fld} (τ : L →+* Ql p) : ∃ σ : Qb →+* Ql p, σ.comp (algebraMap L Qb) = τ := by
  letI := τ.toAlgebra
  haveI : Algebra.IsAlgebraic L Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) L
  let s : Qb →ₐ[L] Ql p := IsAlgClosed.lift
  exact ⟨s.toRingHom, RingHom.ext fun x => s.commutes x⟩

def contEmbeddingEquiv (A : Fld) [NumberField A] (v : RamanujanSelberg.Pl A) : CompletionContinuousEmbedding A v p ≃ {ι : A →+* Ql p // Ind ι v} :=
  Equiv.ofBijective (fun σ => ⟨restrictCompletionEmbedding σ, cres_induces_place σ⟩)
    ⟨fun a b hab => cres_injective v (congrArg Subtype.val hab), fun τ => by
      obtain ⟨σ, hσ⟩ := exists_cres_eq_of_induces_place τ.2
      exact ⟨σ, Subtype.ext hσ⟩⟩

theorem contEmbeddingEquiv_apply (A : Fld) [NumberField A] (v : RamanujanSelberg.Pl A) (σ : CompletionContinuousEmbedding A v p) :
    (contEmbeddingEquiv A v σ).1 = restrictCompletionEmbedding σ := rfl

theorem comp_bij {X Y : Type} [NontriviallyNormedField X] [CompleteSpace X] [Field Y] [TopologicalSpace Y]
    [IsTopologicalRing Y] [T2Space Y] (f : X →+* Y) (hf : Continuous f)
    (h1 : letI := f.toAlgebra; Module.finrank X Y = 1) :
    Function.Bijective (fun τ : {τ : Y →+* Ql p // Continuous τ} =>
      (⟨τ.1.comp f, τ.2.comp hf⟩ : {σ : X →+* Ql p // Continuous σ})) := by
  letI := f.toAlgebra
  have hfd : FiniteDimensional X Y := Module.finite_of_finrank_pos (by rw [h1]; exact one_pos)
  have hbt : (⊥ : Subalgebra X Y) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one h1
  have hs : Function.Surjective f := fun y => by
    have hy : y ∈ (⊥ : Subalgebra X Y) := hbt ▸ Algebra.mem_top
    obtain ⟨x, hx⟩ := Algebra.mem_bot.1 hy
    exact ⟨x, hx⟩
  refine ⟨fun a b hab => ?_, fun σ => ?_⟩
  · have h := congrArg Subtype.val hab
    refine Subtype.ext (RingHom.ext fun y => ?_)
    obtain ⟨x, rfl⟩ := hs y
    exact DFunLike.congr_fun h x
  · let fe : X ≃+* Y := RingEquiv.ofBijective f ⟨f.injective, hs⟩
    let g : Y →+* Ql p := σ.1.comp fe.symm.toRingHom
    have hg : g.comp f = σ.1 := RingHom.ext fun x => by
      show σ.1 (fe.symm (f x)) = σ.1 x
      rw [show f x = fe x from rfl, RingEquiv.symm_apply_apply]
    exact ⟨⟨g, ArtinGaloisProofs.PlaceEmbeddingCount.alg_cont f hf σ.1 σ.2 hfd g hg⟩, Subtype.ext hg⟩

end ArtinGaloisProofs.HeckeWeightsAtInfinity
