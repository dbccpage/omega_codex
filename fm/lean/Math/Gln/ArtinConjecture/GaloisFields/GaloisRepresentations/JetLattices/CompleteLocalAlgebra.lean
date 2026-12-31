import Gln.ArtinConjecture.GaloisFields.Statements.Germs.LatticeBound
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InitialLift.CoefficientRing
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.LatticeReductionWeights
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
open scoped Classical NumberField
open Polynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.B8 ArtinGalois.JG ArtinGalois.InertiaProjectorUpToConjugation ArtinGalois.JetResidueLattice IsLocalRing
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.jllat

section
variable {p : ℕ} [Fact p.Prime] {E : Cf p} {A : Type} [CommRing A] [IsLocalRing A] [Algebra E A]
  [Algebra (OE E) A] (hA : ∀ o, algebraMap (OE E) A o = algebraMap E A (toE E o))

theorem nil_of_max (hf : FiniteDimensional E A) {x : A} (hx : x ∈ maximalIdeal A) : IsNilpotent x := by
  haveI : IsArtinianRing A := IsArtinianRing.of_finite E A
  obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
  rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at hk
  refine ⟨k, ?_⟩
  have := Ideal.pow_mem_pow hx k
  rw [hk] at this
  simpa using this

include hA in
theorem eq_zero_of_max {o : OE E} (h : algebraMap (OE E) A o ∈ maximalIdeal A) : o = 0 := by
  by_contra h0
  have h1 : toE E o ≠ 0 := fun e => h0 (Subtype.ext (by have := congrArg Subtype.val e; exact this))
  have h2 : IsUnit (algebraMap E A (toE E o)) := (IsUnit.mk0 _ h1).map _
  rw [← hA] at h2
  exact (mem_maximalIdeal _).1 h h2

variable (B : Subalgebra (OE E) A)

theorem isUnit_of_res (hf : FiniteDimensional E A) (b : B) (o : OE E) (ho : IsUnit o)
    (hb : (b : A) - algebraMap (OE E) A o ∈ maximalIdeal A) : IsUnit b := by
  have hn : IsNilpotent (b - algebraMap (OE E) B o) := by
    obtain ⟨k, hk⟩ := nil_of_max hf hb
    exact ⟨k, Subtype.ext (by simpa using hk)⟩
  have := hn.isUnit_add_left_of_commute (ho.map (algebraMap (OE E) B)) (Commute.all _ _)
  simpa using this

variable (hres : ∀ b ∈ B, ∃ o : OE E, b - algebraMap (OE E) A o ∈ maximalIdeal A)

include hA hres in
theorem isLocal (hf : FiniteDimensional E A) : IsLocalRing B := by
  haveI : Nontrivial B := ⟨⟨0, 1, fun e => zero_ne_one (congrArg Subtype.val e)⟩⟩
  refine .of_isUnit_or_isUnit_one_sub_self fun b => ?_
  obtain ⟨o, ho⟩ := hres b b.2
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self o with h | h
  · exact Or.inl (isUnit_of_res B hf b o h ho)
  · refine Or.inr (isUnit_of_res B hf (1 - b) (1 - o) h ?_)
    have : ((1 - b : B) : A) - algebraMap (OE E) A (1 - o) = -((b : A) - algebraMap (OE E) A o) := by
      simp only [Subalgebra.coe_sub, Subalgebra.coe_one, map_sub, map_one]; ring
    rw [this]; exact neg_mem ho

include hA hres in
theorem mem_max_iff (hf : FiniteDimensional E A) (b : B) :
    letI := isLocal hA B hres hf
    b ∈ maximalIdeal B ↔ ∃ o ∈ maximalIdeal (OE E), (b : A) - algebraMap (OE E) A o ∈ maximalIdeal A := by
  letI := isLocal hA B hres hf
  constructor
  · intro hb
    obtain ⟨o, ho⟩ := hres b b.2
    refine ⟨o, (mem_maximalIdeal _).2 fun hu => (mem_maximalIdeal _).1 hb (isUnit_of_res B hf b o hu ho), ho⟩
  · rintro ⟨o, ho, hb⟩
    refine (mem_maximalIdeal _).2 fun ⟨u, hu⟩ => ?_
    obtain ⟨o', ho'⟩ := hres _ (u⁻¹ : Bˣ).1.2
    have hm : algebraMap (OE E) A (1 - o * o') ∈ maximalIdeal A := by
      have e : algebraMap (OE E) A (1 - o * o') = ((((u : B) * ((u⁻¹ : Bˣ) : B)) : B) : A) - algebraMap (OE E) A o * algebraMap (OE E) A o' := by
        rw [Units.mul_inv]; simp
      have e2 : ((((u : B) * ((u⁻¹ : Bˣ) : B)) : B) : A) - algebraMap (OE E) A o * algebraMap (OE E) A o' =
          ((u : B) : A) * ((((u⁻¹ : Bˣ) : B) : A) - algebraMap (OE E) A o') +
            (((u : B) : A) - algebraMap (OE E) A o) * algebraMap (OE E) A o' := by
        simp only [Subalgebra.coe_mul]; ring
      rw [e, e2]
      exact add_mem (Ideal.mul_mem_left _ _ ho') (hu ▸ Ideal.mul_mem_right _ _ hb)
    have h1 := eq_zero_of_max hA hm
    have h2 : IsUnit o := IsUnit.of_mul_eq_one (b := o') (by rw [sub_eq_zero] at h1; exact h1.symm)
    exact (mem_maximalIdeal _).1 ho h2

end


section
variable {p : ℕ} [Fact p.Prime] {E : Cf p} {A : Type} [CommRing A] [IsLocalRing A] [Algebra E A]
  [Algebra (OE E) A] (hA : ∀ o, algebraMap (OE E) A o = algebraMap E A (toE E o))
  (B : Subalgebra (OE E) A) (hres : ∀ b ∈ B, ∃ o : OE E, b - algebraMap (OE E) A o ∈ maximalIdeal A)

omit [IsLocalRing A] [Algebra E A] in
theorem noeth (fd : FiniteDimensional ℚ_[p] E) [Module.Finite (OE E) B] : IsNoetherianRing B := by
  haveI : IsNoetherianRing (OE E) := (ArtinGaloisProofs.InitialLiftForm.isComplete_coefficientRing E fd).noeth
  haveI : IsNoetherian (OE E) B := isNoetherian_of_isNoetherianRing_of_finite _ _
  exact isNoetherian_of_tower (OE E) this

include hA hres in
theorem complete (hf : FiniteDimensional E A) (fd : FiniteDimensional ℚ_[p] E) [Module.Finite (OE E) B] :
    letI := isLocal hA B hres hf
    IsAdicComplete (maximalIdeal B) B := by
  letI := isLocal hA B hres hf
  have hc := ArtinGaloisProofs.InitialLiftForm.isComplete_coefficientRing E fd
  haveI : IsNoetherianRing (OE E) := hc.noeth
  have hj : Ring.jacobson (OE E) = maximalIdeal (OE E) := by
    rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  haveI : IsAdicComplete (maximalIdeal (OE E)) (OE E) := hj ▸ hc.isAdicComplete₂
  have h1 : IsAdicComplete (maximalIdeal (OE E)) B := ArtinSoluble.CA.isAdicComplete_of_finite _
  haveI h2 : IsAdicComplete ((maximalIdeal (OE E)).map (algebraMap (OE E) B)) B :=
    (IsAdicComplete.map_algebraMap_iff ..).2 h1
  haveI : IsNoetherianRing B := noeth B fd
  let N : Ideal B := Ideal.comap (B.val : B →+* A) (maximalIdeal A)
  have hN : N ≤ (⊥ : Ideal B).radical := fun n hn => by
    obtain ⟨k, hk⟩ := nil_of_max hf hn
    exact ⟨k, Ideal.mem_bot.2 (Subtype.ext (by simpa using hk))⟩
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hN (IsNoetherian.noetherian N)
  refine ArtinSoluble.CA.isAdicComplete_of_pow_le (I := (maximalIdeal (OE E)).map (algebraMap (OE E) B)) (a := 1)
    (b := 1 + k) ?_ ?_
  · rw [pow_one, Ideal.map_le_iff_le_comap]
    intro o ho
    exact (mem_max_iff hA B hres hf _).2 ⟨o, ho, by simp⟩
  · have hle : maximalIdeal B ≤ (maximalIdeal (OE E)).map (algebraMap (OE E) B) ⊔ N := fun b hb => by
      obtain ⟨o, ho, hb'⟩ := (mem_max_iff hA B hres hf b).1 hb
      have e : b = algebraMap (OE E) B o + (b - algebraMap (OE E) B o) := by ring
      rw [e]
      exact Submodule.add_mem_sup (Ideal.mem_map_of_mem _ ho) (by simpa [N] using hb')
    calc maximalIdeal B ^ (1 + k) ≤ ((maximalIdeal (OE E)).map (algebraMap (OE E) B) ⊔ N) ^ (1 + k) :=
          Ideal.pow_right_mono hle _
      _ ≤ ((maximalIdeal (OE E)).map (algebraMap (OE E) B)) ^ 1 ⊔ N ^ k := Ideal.sup_pow_add_le_pow_sup_pow
      _ ≤ _ := by rw [pow_one]; exact sup_le le_rfl (hk.trans bot_le)

def completeNoetherianLocalAlgebra₂ (hf : FiniteDimensional E A) (fd : FiniteDimensional ℚ_[p] E) [Module.Finite (OE E) B] : CompleteNoetherianLocalAlgebra E :=
  letI := isLocal hA B hres hf
  haveI := noeth B fd
  { R := B
    complete := complete hA B hres hf fd
    lam := fun o ho => (mem_max_iff hA B hres hf _).2 ⟨o, TameTaylorWilesSystems.FontaineLaffailleLifts.mem_maximalIdeal_iff_norm_lt_one₂.2 ho, by simp⟩
    res := fun b => by
      obtain ⟨o, ho⟩ := hres b b.2
      exact ⟨o, (mem_max_iff hA B hres hf _).2 ⟨0, zero_mem _, by simpa using ho⟩⟩ }

end

end ArtinGaloisProofs.jllat
