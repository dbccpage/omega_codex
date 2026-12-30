import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.RankOne.FarTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.RankOne.TrivialFormValues
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.RankOne.CoefficientExtension
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Scalars.Sharpness
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Overconvergence.Values
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.CriticalPoints
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.TypesAndFrames
noncomputable section
namespace ArtinSoluble.L.Fam
open Filter
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {K : LimitField p} [B.Over K.toSubgroup] {S : Set (Place p)}
  [Fact (IsLevel K.toSubgroup S)] {𝒞 𝒞' : Coef p} {ν : Ch K} {V : Values B .one} {π : ℕ → Z.Form}

local instance FamilyRankOne.cnl : CA.IsCNL 𝒞.WW := {}

namespace FamilyRankOne
open CharacterCase
variable {a : B.PrimesAboveP K → ℕ} {s : ∀ v, Bool → Fin (a v) → PadicAbsoluteGaloisGroup₂ p} (hs : ∀ v : B.PrimesAboveP K, IsList v.K (s v)) [DecidableEq (B.PrimesAboveP K)]

abbrev places : Places B K where
  V := B.PrimesAboveP K
  g v := v.emb
  mem v := v.emb_mem
  reps := B.isReps K
  F v := v.K
  fld v s := SetLike.ext_iff.1 (B.fixingSubgroup_fld K v.emb) s
  a := a
  s := s
  list := hs

theorem exists_hom {E : PField p} [FiniteDimensional ℚ_[p] E] (h : Big E 𝒞.WW) :
    ∃ w : C.Rec.CompletedUnramifiedIntegers p E →+* 𝒞.WW, IsLocalHom w ∧ 𝒞.WW.subtype.comp w = (algebraMap ℂ_[p] _).comp (Subring.subtype _) := by
  refine ⟨((algebraMap ℂ_[p] _).comp (Subring.subtype _)).codRestrict 𝒞.WW fun x => ?_, ⟨fun x u => C.Rec.IwasawaFamilies.isUnit_iff.2 ?_⟩, rfl⟩
  · obtain ⟨b, l⟩ := h fun _ => x
    exact Set.mem_of_eq_of_mem ((Ultra.HasLim.const _).unique l) b.2
  · simpa using 𝒞.ultralimitRing_dvd_iff.1 (u.dvd (a := 1))

theorem univ_eq (W : Type) [CommRing W] [Algebra ℤ_[p] W] {ω : K.toSubgroup →ₜ* ℤ_[p]ˣ} {e : K.toSubgroup →* ℤˣ} (h : ∀ g, (ω g : ℤ_[p]) = (e g : ℤ)) :
    CharacterCase.univ W S ω = .ofChar ((Units.map (Int.castRingHom _).toMonoidHom).comp e * C.universalChar W K.toSubgroup S) :=
  MonoidHom.ext fun g => Matrix.ext fun _ _ => by simp [CharacterCase.univ, h]

variable [Algebra ℤ_[p] 𝒞.WW] [C.Mix.Coef p 𝒞.WW]

theorem exists_xi (X : Xi₁ B K S 𝒞 ν) (t : Bool) : ∃ Δ : (places hs).Form 𝒞.WW S, (places hs).IsStrictGaloisForm X.ω Δ ∧ Has 𝒞.WW.subtype (X.val t) fun χ =>
    C.Gal.app (𝒞.isPoint_ultralimitRing.evHom χ ∘ Δ) ((places hs).glue fun v i => chainAt 𝒞.WW.subtype ((X.H v).c (resEmb _ (s v (!t) i))) χ) := by
  let e : (places hs).EmbeddingIndex ≃ Σ v : B.PrimesAboveP K, cmType v.K (!t) := .sigmaCongrRight fun v => (hs v).equiv _
  let ε := (X.e (!t)).trans e.symm
  refine ⟨fun g => X.Δ (g ∘ ε), X.isGal.imp fun w => And.imp_right fun h => ?_, ?_⟩
  · rw [show CharacterCase.univ 𝒞.WW S X.ω = .ofChar ((Units.map (Int.castRingHom _).toMonoidHom).comp X.sgn * C.universalChar 𝒞.WW K.toSubgroup S) from
      univ_eq _ X.ω_eq]
    have := WedgeDagger.reindex h ε
    exact this
  let c (y : Σ v : B.PrimesAboveP K, cmType v.K (!t)) := ((X.H y.1).c y.2.1).mapDomain fun s => B.dec y.1.emb s.1
  rw [Xi₁.val, show X.cond t = (c ∘ e) ∘ ε from funext fun i => congrArg c (e.apply_symm_apply _).symm, ← WedgeDagger.app_reindex]
  have := HasBoundaryChainValues.app 𝒞.isPoint_ultralimitRing (fun i : (places hs).EmbeddingIndex => (hasC 𝒞.WW.subtype ((X.H i.1).over_c (resEmb _ (s i.1 (!t) i.2)))).mapDomain
    fun s => B.dec (Base.PrimesAboveP.emb i.1) s.1) fun g => has_ev (edge B K S) 𝒞.isPoint_ultralimitRing (X.Δ (g ∘ ε))
  exact this

theorem cancel {I F : Type} [Fintype I] [Field F] {U b x e : I → F} {θ c ξ : F} (ne : ∀ i, U i ≠ 0) (h : ∀ i, b i * x i = U i * e i)
    (k : (∏ i, U i) * θ = c * ((∏ i, x i) * ξ)) : (∏ i, b i) * θ = c * (∏ i, e i) * ξ := by
  have : (∏ i, b i) * ∏ i, x i = (∏ i, U i) * ∏ i, e i := by simp only [← Finset.prod_mul_distrib, h]
  refine mul_left_cancel₀ (Finset.univ.prod_ne_zero_iff.2 fun i _ => ne i) ?_
  linear_combination (∏ i, b i) * k + c * ξ * this

end FamilyRankOne

end ArtinSoluble.L.Fam
