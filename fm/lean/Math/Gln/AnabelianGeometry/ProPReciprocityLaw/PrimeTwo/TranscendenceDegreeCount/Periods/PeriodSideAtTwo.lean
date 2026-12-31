import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.Periods.Discs
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.Periods.Monodromy
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TateModule.MonodromyGroups

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Count
open Filter Matrix PadicInt ProP.Family ProP.Family.Varieties ProP.Count ProP.Index.Package
open ProP.Count.Periods (isVarietyOver_conjugate_iff)

theorem Periods.exists_distinct_copies_notMem {V E : Type} [Finite E] {m k : ℕ} (bad : Finset (V × Fin (m + k))) (small : bad.card ≤ k)
    (few : Nat.card E ≤ m) : ∃ x : E ↪ Fin (m + k), ∀ v e, (v, x e) ∉ bad := by
  have := Fintype.ofFinite E
  obtain ⟨x, hx⟩ := Function.Embedding.exists_of_card_le_finset (α := E) (s := (bad.image Prod.snd)ᶜ) <| by
    have := bad.card_image_le (f := Prod.snd)
    rw [Finset.card_compl, Fintype.card_fin, Fintype.card_eq_nat_card]
    omega
  exact ⟨x, fun v e h => Finset.mem_compl.1 (hx ⟨e, rfl⟩) (Finset.mem_image_of_mem _ h)⟩

open Two.Count.Periods in
theorem periodSide_of {ι : ℂ ≃+* ℂ_[2]} {l : ℕ} [Fact l.Prime] (hl : l ≠ 2) (columns : ConjugatesHaveColumns ι l)
    (H : Two.Count.Periods.Inputs ι) : PeriodSide ι := by
  intro g n m Ω S τ hg hΩ good hτ
  obtain ⟨B, t, F, w, conjugates, frames, compares, translates⟩ := columns g n Ω S τ hg hΩ good hτ
  choose hB goodB conj ht hF using conjugates
  have unit (i) := isUnit_of_isTateMatrix hl hΩ.1 (hB i).1 (ht i)
  have intertwines (i σ) := tate_mul_isTateMatrix (σ := σ) hl hΩ.1 (hB i).1 (conj i) (ht i)
  have over_iff (i) {X} := isVarietyOver_conjugate_iff (S := X) hΩ.1 (hB i).1 (conj i)
  let J := (Fin (n + 1) × Fin (n + 1)) × Fin (m + (n + 1) * (g + g) ^ 2)
  obtain ⟨ε, ⟨bound, regular⟩, hε⟩ := (H.eventually_hasColumnBound (J := J) hg hl hΩ.1 good (0 : Fin (n + 1))
    (fun i => (hB i).1) (goodB ·) (unit ·) (intertwines ·) (w := (w ·)) (hF ·) (fun i => (frames i i.is_le).1)
    (·.1.1) (·.1.2) |>.and (eventually_all.2 fun i : Fin (n + 1) => eventually_isRegular H.regular hg (hB i).1)
    |>.and eventually_mem_nhdsWithin).exists
  obtain ⟨Z₀, c₀, ⟨z₀⟩, hc₀, hZ₀, moves, idle⟩ := H.exists_transport_not_isVarietyOver_empty hg hε hΩ
  obtain ⟨Z, hZ, ⟨z⟩⟩ := H.exists_partners hg hl hε fun e : J => (hB e.1.1).1
  choose F' hF' using fun e => H.frames g _ hg (hZ.1 e).1
  choose Y y c s P b hc hs hP hb hom using fun e : J => translates e.1.1 e.1.2 ε hε
  obtain ⟨S₀, Ψ, G, hG, defined, rational, partner, least, bound⟩ := bound z₀ z (S.card_insert_le c₀)
    ((Finset.forall_mem_insert _ _ _).2 ⟨hc₀, fun s hs => (hτ.fixes s hs).1⟩) hZ₀ moves
    (fun i => isVarietyOver_mono (hB i) (by simp)) hZ.1 y P (fun e => w e.1.2 * b e) F'
    (fun e => ⟨c e, s e, hc e, hs e, by simpa only [Matrix.mul_assoc] using hom e⟩) hF'
  obtain ⟨M, filter, scale, image, constant, large⟩ := Tate.monodromyExists ι S₀ Ψ G g n l Ω τ hτ.fixes_root hl hG hΩ.1
    hτ.isInertial fun i hi => (over_iff i).1 (defined ⟨i, by omega⟩)
  have fixes (σ h) : FixesConjugates Ω τ n σ := fun i => isConjugate_conj hΩ.1 (conj i) ((rational i).2 σ h)
  refine ⟨l, ‹_›, F * w, M, hl, frames, compares, ⟨?_, fun E _ source target few => ?_⟩, constant,
    fun a b r e A B P R κ moves hr he hA hB => large a b r e A B P R κ S hr he hA hB hτ.fixes (least _ ?_ fun i => ?_)⟩
  · rw [IsSymplectic, filter]
    filter_upwards [image] with j image γ hγ i
    obtain ⟨σ, hσ, e⟩ := image γ hγ
    rw [e]
    exact ⟨_, hasMultiplier_tate_cyclotomicCharacter hl hΩ.1 (fixes σ hσ.choose_spec.1 i)⟩
  · obtain ⟨bad, Θ, small, independent⟩ := partnersAreIndependent ι l g S₀ Ψ G J _ Z _ hl hg hG hZ defined
    obtain ⟨copy, avoids⟩ := exists_distinct_copies_notMem bad (by simpa using small) few
    let x (e : E) : J := ((source e, target e), copy e)
    have injective : x.Injective := .of_comp (f := Prod.snd) copy.injective
    refine ⟨fun e => F' (x e) * (z (x e)).deRham * P (x e), fun e => b (x e), fun e =>
      ⟨isPartnerEntry_mul (.mul (hF' _).legendre (hasMultiplier_deRham _)) (by simp) (hP _), hb _⟩, ?_⟩
    simp only [Pi.mul_apply, Matrix.mul_assoc (F _)]
    refine HasColumnBound.boundsColumns hl hΩ.1 (Θ' := Θ) (L := fun e => (z (x e)).tate l * t (source e))
      ?_ fixes (partner <| x ·) (fun e => ?_) filter scale image fun K finite => ?_
    · exact bound.comp x
    · have := (hasMultiplier_transport_tate hl (regular _ _ (z (x e)))).mul
        (multiplier_of_isTateMatrix hl hΩ.1 (hB _).1 (conj _) (ht (source e)))
      rwa [cyclotomicCharacter_eq_one hl (isInertial_pow hτ.isInertial _), mul_one] at this
    refine (independent K finite).mono fun j ⟨c, hc, h⟩ => ⟨c, hc, fun v a N => ?_⟩
    obtain ⟨σ, hσ, hK, trivial, near⟩ := h (x.extend v 0) (x.extend a 0) N
    refine ⟨σ, hσ, hK, fun i => ?_, fun e => by simpa only [injective.extend_apply] using near (x e) (avoids _ e)⟩
    have := congrArg (Matrix.map · (toZModPow N)) (intertwines i σ ((rational i).2 σ hσ.choose_spec.1))
    simp only [Matrix.map_mul, trivial, one_mul] at this
    exact ((unit i).map (toZModPow N).mapMatrix).mul_eq_left.1 this.symm
  · rw [idle moves]
    exact isVarietyOver_mono (isVarietyOver_moduli hΩ.1) (Set.subset_iUnion₂_of_subset 0 n.zero_le (by simp))
  · exact (over_iff i).2 fun c hc => subset_algebraicOver (Set.mem_iUnion₂.2 ⟨i, i.is_le, hc⟩)

end MainClauses.AnabelianReciprocity.ProP.Two.Count
