import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Data.Groups
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.LargeMonodromyPartners.PartnerVarieties
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.Periods.Columns
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.Periods.GaussManinTransports

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Count.Periods
open Filter Matrix Topology ProP.Family ProP.Family.Varieties ProP.Count ProP.Index.Package
open ProP.Index (Specialisations moduli)

structure Inputs (ι : ℂ ≃+* ℂ_[2]) : Prop where
  partners : NearbyPartnersExist ι
  products : ProductFacts ι
  bound : SmallDiscBound ι
  transports : TransportsExist ι
  regular : TransportsAreRegular ι
  transcendental : TranscendentalPointsExist ι
  frames : FramesExist

variable {ι : ℂ ≃+* ℂ_[2]} {g l : ℕ} [Fact l.Prime] {V J : Type} [Finite V] [Finite J] {Ω : Mat g ℂ} {ε : ℝ}

theorem isVarietyOver_mono {S T : Set ℂ} (h : IsVarietyOver S Ω) (le : S ⊆ T) : IsVarietyOver T Ω :=
  ⟨h.1, fun β β' => algebraicOver_mono le (h.2 β β')⟩

namespace Inputs
variable (H : Inputs ι) (hg : 0 < g)
include H hg

theorem exists_partners (hl : l ≠ 2) (hε : 0 < ε) {A : J → Mat g ℂ} (hA : ∀ e, IsPeriodMatrix (A e)) :
    ∃ Z, ArePartners l Z ∧ Nonempty (∀ e, Transport ι ε (A e) (Z e)) := by
  choose δ pos transport using fun e => H.transports g _ hg (hA e) ε hε
  obtain ⟨η, hη, le⟩ := (eventually_all.2 fun e => eventually_le_nhds (pos e)).exists_gt
  obtain ⟨Z, hZ, near⟩ := H.partners l g J A hl hg hA η hη
  choose c near using near
  exact ⟨Z, hZ, ⟨fun e => (transport e _ (c e) (hZ.1 e).1 fun β => (near e β).trans (le e)).some⟩⟩

theorem exists_transport_not_isVarietyOver_empty (hε : 0 < ε) {S : Finset ℂ} (hΩ : IsVarietyOver S Ω) :
    ∃ (Z : Mat g ℂ) (c : ℂ), Nonempty (Transport ι ε Ω Z) ∧ IsAlgebraic ℚ_[2] (ι c) ∧
      IsVarietyOver (insert c S : Finset ℂ) Z ∧ ¬IsVarietyOver ∅ Z ∧ (¬IsVarietyOver ∅ Ω → Z = Ω) := by
  by_cases h : IsVarietyOver ∅ Ω
  · obtain ⟨Z, c, z, hc, hZ, moves⟩ := H.transcendental g Ω hg hΩ.1 ε hε
    exact ⟨Z, c, z, hc, isVarietyOver_mono hZ (by simp), moves, absurd h⟩
  exact ⟨Ω, 0, ⟨identity ι hε hΩ.1⟩, by simp [isAlgebraic_zero], isVarietyOver_mono hΩ (by simp), h, fun _ => rfl⟩

theorem eventually_hasColumnBound (hl : l ≠ 2) (hΩ : IsPeriodMatrix Ω) (good : GoodReduction (ι : ℂ →+* ℂ_[2]) Ω)
    {B : V → Mat g ℂ} (i₀ : V) (hB : ∀ i, IsPeriodMatrix (B i)) (goodB : ∀ i, GoodReduction (ι : ℂ →+* ℂ_[2]) (B i))
    {t : V → Mat (g + g) ℤ_[l]} {γ : V → (ℂ ≃+* ℂ) → Mat (g + g) ℤ_[l]} (ht : ∀ i, IsUnit (t i))
    (hγ : ∀ i σ, IsConjugate σ (B i) (B i) → tate l (B i) σ * t i = t i * γ i σ) {F w : V → Mat (g + g) ℂ}
    (hF : ∀ i, IsDeRhamFrame (B i) (F i)) (hw : ∀ i, IsUnit (F i * w i)) (source target : J → V) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ {Z₀ : Mat g ℂ} {Z : J → Mat g ℂ} (_ : Transport ι ε Ω Z₀)
      (z : ∀ e, Transport ι ε (B (source e)) (Z e)) {T : Finset ℂ} {d : ℕ}, T.card ≤ d →
      (∀ c ∈ T, IsAlgebraic ℚ_[2] (ι c)) → IsVarietyOver T Z₀ → ¬IsVarietyOver ∅ Z₀ → (∀ i, IsVarietyOver T (B i)) →
      (∀ e, IsVarietyOver ∅ (Z e)) → ∀ {Y : J → Mat (g + g) ℂ}
      (y : ∀ e, Transport ι ε (prod (B (source e)) (B (target e))) (Y e)) (P Q F' : J → Mat (g + g) ℂ),
      (∀ e, IsTranslate ι Ω (y e) (t (source e)) (t (target e)) (w (source e)) (P e) (Q e)) →
      (∀ e, IsDeRhamFrame (Z e) (F' e)) → ∃ (S : Set ℂ) (Ψ : Specialisations ι S) (G : Finset ℂ),
        ↑G ⊆ algebraicOver S ∧ (∀ i, IsVarietyOver S (B i)) ∧ (∀ i, IsRational G (B i)) ∧ (∀ e, IsRational G (Z e)) ∧
        (∀ X, IsVarietyOver X Z₀ → (∀ i, IsVarietyOver X (B i)) → S ⊆ algebraicOver X) ∧
        HasColumnBound Ψ G Ω (fun e σ => fromRows (tate l (Z e) σ * ((z e).tate l * t (source e))) (γ (target e) σ))
          (fun e => γ (source e)) (fun e => fromRows (F' e * (z e).deRham * P e) (F (target e) * Q e))
          (fun e => F (source e) * w (source e)) d := by
  let A : V ⊕ J → Mat g ℂ := Sum.elim (fun _ => Ω) (B ∘ source)
  let k : V ⊕ J → V := Sum.elim id target
  have hA : ∀ i, IsPeriodMatrix (A i) ∧ GoodReduction (ι : ℂ →+* ℂ_[2]) (A i) :=
    Sum.rec (fun _ => ⟨hΩ, good⟩) fun _ => ⟨hB _, goodB _⟩
  have centre (i) := isPeriodMatrix_prod (hA i).1 (hB (k i))
  obtain ⟨ε₀, pos, bound⟩ := H.bound l (g + g) _ (fun i => prod (A i) (B (k i))) hl (by omega)
    fun i => ⟨centre i, H.products.good (hA i).1 (hB _) (hA i).2 (goodB _)⟩
  filter_upwards [Ioc_mem_nhdsGT pos, eventually_all.2 fun i => eventually_isRegular H.regular hg (hA i).1,
    eventually_all.2 fun i => eventually_isRegular H.regular (by omega) (centre i)] with ε ⟨hε, le⟩ regular regular'
  intro Z₀ Z z₀ z T d card hT hZ₀ moves overT hZ Y y P Q F' translate hF'
  let X : V ⊕ J → Mat g ℂ := Sum.elim (fun _ => Z₀) Z
  let z' : ∀ i, Transport ι ε (A i) (X i) := Sum.rec (fun _ => z₀) z
  have over_iff (i) {S} := isVarietyOver_prod_iff (S := S) (z' i).isPeriodMatrix (hB (k i))
  have least {S} (h₀ : IsVarietyOver S Z₀) (h : ∀ i, IsVarietyOver S (B i)) (i) :=
    (over_iff i).2 ⟨by cases i; exacts [h₀, isVarietyOver_mono (hZ _) S.empty_subset], h _⟩
  choose x deRham adic using fun i =>
    exists_transport_prod H.products hl hε (hA i).1 (hB (k i)) (regular i _ (z' i))
  obtain ⟨Ψ, G₀, hG₀, bound⟩ := bound _ (fun i => (x i).mono le) T hT (least hZ₀ overT)
    ⟨.inl i₀, fun h => moves ((over_iff _).1 h).1⟩
  have defined (i) := (over_iff i).1 (isVarietyOver_mono (isVarietyOver_moduli (x i).isPeriodMatrix)
    (Set.subset_iUnion (fun i => moduli (prod (X i) (B (k i)))) i))
  obtain ⟨G, sub, hG, fixes⟩ := exists_superset (eventually_all.2 fun i =>
    (eventually_isConjugate (defined i).1).and (eventually_isConjugate (defined i).2)) hG₀
  have first (i) : IsRational G (X i) := ⟨(z' i).isPeriodMatrix, fun σ h => (fixes σ h i).1⟩
  have second (i) : IsRational G (B i) := ⟨hB i, fun σ h => (fixes σ h (.inl i)).2⟩
  refine ⟨_, Ψ, G, hG, fun i => (defined (.inl i)).2, second, fun e => first (.inr e),
    fun _ h₀ h => Set.iUnion_subset fun i => moduli_subset (least h₀ h i), ?_⟩
  obtain ⟨F₀, hF₀⟩ := H.frames g Z₀ hg hZ₀.1
  have frame : ∀ i, IsDeRhamFrame (X i) (Sum.elim (fun _ => F₀) F' i) := Sum.rec (fun _ => hF₀) hF'
  refine hasColumnBound_of_hasHomBound (bound G sub (Sum.elim (fun i => prod Z₀ (B i)) Y)
    (Sum.rec (fun i => (x (.inl i)).mono le) fun e => (y e).mono le) _
    fun i => H.products.frame (first i).1 (hB _) (frame i) (hF _)) card (.inl <| source ·) .inr fun e => ?_
  have units (i) {Y} (y : Transport ι ε (prod (A i) (B (k i))) Y) : IsUnit (y.tate l) ∧ IsUnit y.deRham :=
    ⟨(hasMultiplier_transport_tate hl (regular' i _ y)).isUnit isUnit_one, (hasMultiplier_deRham y).isUnit isUnit_one⟩
  have := (translate e).givesColumn hl (z := (z' (.inr e)).tate l) (z' := (z' (.inr e)).deRham) (F₁ := F' e)
    (F₂ := F (target e)) (second _) (second _) (first (.inl i₀)) (first (.inr e)) (units _ (x (.inl (source e))))
    (units (.inr e) (y e)) (ht _) (ht _)
    (HasMultiplier.isUnit hF₀.legendre (inv_ne_zero Complex.two_pi_I_ne_zero).isUnit) (hw _)
    (fun σ h => hγ _ σ ((second _).2 σ h)) fun σ h => hγ _ σ ((second _).2 σ h)
  rw [← deRham (.inr e), ← adic (.inr e)] at this
  exact this

end Inputs
end MainClauses.AnabelianReciprocity.ProP.Two.Count.Periods
