import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Summands.InertiaConjugateFrames

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Summands

open Filter Matrix PadicInt Family Family.Varieties ProP.Count Index.Package Two Two.Count Two.Count.Periods
open ProP.Count.Periods (isVarietyOver_conjugate_iff)
open Eigenforms.Summands (ComparesEndomorphisms)

variable (ι : ℂ ≃+* ℂ_[2]) {g n : ℕ} {Ω : Mat g ℂ}

def HasCrystallineColumns (M : Monodromy 3 Ω n) (f : ℕ → Mat (g + g) ℂ) (m : ℕ) : Prop :=
  IsSymplectic M ∧ ∀ (E : Type) [Finite E] (source target : E → Fin (n + 1)), Nat.card E ≤ m →
    ∃ P b : E → Mat (g + g) ℂ, (∀ e, IsPartnerEntry Ω (P e) ∧ CommutesWithEnd Ω (b e) ∧ AgreeOnParts ι Ω (b e) 1) ∧
      BoundsColumns M f 1 source target P fun e => f (target e) * b e

variable {ι}

theorem exists_frames (sen : AnabelianReciprocityLaw.DeRham.AxSenTate 2) (hilbert : Hilbert.HilbertIrreducibility) (discs : SmallDiscFacts ι)
    (n m : ℕ) (hg : 0 < g) (hΩ : IsVarietyOver ∅ Ω) (good : GoodReduction (ι : ℂ →+* ℂ_[2]) Ω) {τ : ℂ ≃+* ℂ}
    (hτ : IsInertial ι τ) (roots : ∀ ζ : ℂ, ζ ^ 32 = 1 → τ ζ = ζ) :
    ∃ (f : ℕ → Mat (g + g) ℂ) (M : Monodromy 3 Ω n), AreFrames ∅ Ω τ n f ∧ ComparesEndomorphisms ι Ω τ n f ∧
      HasCrystallineColumns ι M f m ∧ M.IsConstantOn τ Ω 1 := by
  have hl : 3 ≠ 2 := by decide
  have H : Two.Count.Periods.Inputs ι :=
    { discs with
      partners := nearbyPartnersExist_of_hilbertApproximates (hilbert.approximates ι)
      products := productFacts ι
      bound := smallDiscBound_of discs.regular discs.bound }
  have isGood {A : Mat g ℂ} (h : IsVarietyOver ∅ A) (k : GoodReduction (ι : ℂ →+* ℂ_[2]) A) : IsGoodVariety ι A :=
    ⟨h.1, fun _ hc => isAlgebraic_apply ι.toRingHom (fun _ => False.elim) (moduli_subset h hc), k⟩
  choose B period conj using fun i : ℕ => exists_isConjugate (σ := τ ^ i) hΩ.1 fun ζ hζ =>
    (MulAction.stabilizer (ℂ ≃+* ℂ) ζ).pow_mem (roots ζ hζ) i
  choose t ht using fun i => exists_isTateMatrix 3 hΩ.1 (period i) (conj i)
  choose F hF using fun i => discs.frames g _ hg (period i)
  choose w hw using fun i => exists_isCrystallineIdentification sen (isGood hΩ good) discs hg (isInertial_pow hτ i)
    ⟨hl, hΩ.1, period i, conj i, ht i⟩
  have hB (i) : IsVarietyOver ∅ (B i) :=
    (isVarietyOver_conjugate_iff hΩ.1 (period i) (conj i)).2 (image_subset_of_fixes (moduli_subset hΩ) (by simp))
  have goodB (i) := (goodReductionOfConjugate (ι : ℂ →+* ℂ_[2]) norm_three_eq_one g Ω _ _ hΩ.1 (period i)
    (isInertial_pow hτ i).1 (conj i)).1 good
  have frames := Two.Count.Conjugates.areFrames (fun i => (hw i).toIsIdentification) hF discs.homs discs.chart hg hB n
  have translates (i j) (ε : ℝ) (hε : 0 < ε) :=
    exists_rotationColumn sen (isGood hΩ good) discs hg (isGood (hB i) (goodB i)) (hw i) (hw j) hε
  have unit (i) := isUnit_of_isTateMatrix hl hΩ.1 (hB i).1 (ht i)
  have intertwines (i σ) := tate_mul_isTateMatrix (σ := σ) hl hΩ.1 (hB i).1 (conj i) (ht i)
  have over_iff (i) {X} := isVarietyOver_conjugate_iff (S := X) hΩ.1 (hB i).1 (conj i)
  let J := (Fin (n + 1) × Fin (n + 1)) × Fin (m + (n + 1) * (g + g) ^ 2)
  obtain ⟨ε, ⟨bound, regular⟩, hε⟩ := (H.eventually_hasColumnBound (J := J) hg hl hΩ.1 good (0 : Fin (n + 1))
    (fun i => (hB i).1) (goodB ·) (unit ·) (intertwines ·) (w := (w ·)) (hF ·) (fun i => (frames i i.is_le).1)
    (·.1.1) (·.1.2) |>.and (eventually_all.2 fun i : Fin (n + 1) => eventually_isRegular H.regular hg (hB i).1)
    |>.and eventually_mem_nhdsWithin).exists
  obtain ⟨Z₀, c₀, ⟨z₀⟩, hc₀, hZ₀, moves, -⟩ := H.exists_transport_not_isVarietyOver_empty (S := ∅) hg hε (Ω := Ω) (by simpa using hΩ)
  obtain ⟨Z, hZ, ⟨z⟩⟩ := H.exists_partners hg hl hε fun e : J => (hB e.1.1).1
  choose F' hF' using fun e => H.frames g _ hg (hZ.1 e).1
  choose Y y c s P b hc hs hP hb hom using fun e : J => translates e.1.1 e.1.2 ε hε
  obtain ⟨S₀, Ψ, G, hG, defined, rational, partner, -, bound⟩ := bound z₀ z (Finset.card_insert_le c₀ ∅)
    ((Finset.forall_mem_insert _ _ _).2 ⟨hc₀, by simp⟩) hZ₀ moves
    (fun i => isVarietyOver_mono (hB i) (by simp)) hZ.1 y P (fun e => w e.1.2 * b e) F'
    (fun e => ⟨c e, s e, hc e, hs e, by simpa only [Matrix.mul_assoc] using hom e⟩) hF'
  obtain ⟨M, filter, scale, image, constant, -⟩ := Tate.monodromyExists ι S₀ Ψ G g n 3 Ω τ roots hl hG hΩ.1
    hτ fun i hi => (over_iff i).1 (defined ⟨i, by omega⟩)
  have fixes (σ h) : FixesConjugates Ω τ n σ := fun i => isConjugate_conj hΩ.1 (conj i) ((rational i).2 σ h)
  refine ⟨F * w, M, frames, comparesEndomorphisms sen (isGood hΩ good) hw hF hτ n,
    ⟨?_, fun E _ source target few => ?_⟩, constant g _ 1 hΩ (isHom_one _)⟩
  · rw [IsSymplectic, filter]
    filter_upwards [image] with j image γ hγ i
    obtain ⟨σ, hσ, e⟩ := image γ hγ
    rw [e]
    exact ⟨_, hasMultiplier_tate_cyclotomicCharacter hl hΩ.1 (fixes σ hσ.choose_spec.1 i)⟩
  · obtain ⟨bad, Θ, small, independent⟩ := partnersAreIndependent ι 3 g S₀ Ψ G J _ Z _ hl hg hG hZ defined
    obtain ⟨copy, avoids⟩ := exists_distinct_copies_notMem bad (by simpa using small) few
    let x (e : E) : J := ((source e, target e), copy e)
    have injective : x.Injective := .of_comp (f := Prod.snd) copy.injective
    refine ⟨fun e => F' (x e) * (z (x e)).deRham * P (x e), fun e => b (x e), fun e =>
      ⟨isPartnerEntry_mul (.mul (hF' _).legendre (hasMultiplier_deRham _)) (by simp) (hP _), hb _⟩, ?_⟩
    simp only [Pi.mul_apply, Matrix.mul_assoc (F _)]
    refine HasColumnBound.boundsColumns hl hΩ.1 (Θ' := Θ) (L := fun e => (z (x e)).tate 3 * t (source e))
      ?_ fixes (partner <| x ·) (fun e => ?_) filter scale image fun K finite => ?_
    · exact bound.comp x
    · have := (hasMultiplier_transport_tate hl (regular _ _ (z (x e)))).mul
        (multiplier_of_isTateMatrix hl hΩ.1 (hB _).1 (conj _) (ht (source e)))
      rwa [cyclotomicCharacter_eq_one hl (isInertial_pow hτ _), mul_one] at this
    refine (independent K finite).mono fun j ⟨c, hc, h⟩ => ⟨c, hc, fun v a N => ?_⟩
    obtain ⟨σ, hσ, hK, trivial, near⟩ := h (x.extend v 0) (x.extend a 0) N
    refine ⟨σ, hσ, hK, fun i => ?_, fun e => by simpa only [injective.extend_apply] using near (x e) (avoids _ e)⟩
    have := congrArg (Matrix.map · (toZModPow N)) (intertwines i σ ((rational i).2 σ hσ.choose_spec.1))
    simp only [Matrix.map_mul, trivial, one_mul] at this
    exact ((unit i).map (toZModPow N).mapMatrix).mul_eq_left.1 this.symm

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Summands
