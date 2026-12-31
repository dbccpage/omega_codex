import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.OneDisc.GaloisGroupsConjugate
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.OneDisc.LefschetzClasses
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Disc
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Data.Groups
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Taylor.Sequence

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.OneDisc

open Matrix Filter MumfordTateTateForms.LG Two.Dyadic ProP.Family ProP.Family.Varieties ProP.Index.Package
open ProP.Count (algebraicOver IsVarietyOver)
open ProP.Index (Specialisations decompositionSet moduli)

variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} [Fact l.Prime] {ι : ℂ ≃+* ℂ_[2]} {Φ : Raw K₀ n g}
  {Z : LevelRing.Lin n g} {s v w : Fin n → ℂ} {U : Set (Fin n → ℂ)}

def rebase {S S' : Set ℂ} (Ψ : Specialisations ι S) (e : algebraicOver S = algebraicOver S') :
    Specialisations ι S' :=
  { Ψ with
    isSpecialisation := e ▸ Ψ.isSpecialisation
    free_mem := e ▸ Ψ.free_mem
    isSmall := e ▸ Ψ.isSmall
    commute := e ▸ Ψ.commute }

theorem algebraicOver_coordinates (hS : LevelRing.Std Φ Z 0) (hF : Φ.Fam l) (hv : v ∈ Φ.T) :
    algebraicOver (Set.range (Φ.y v)) = algebraicOver (moduli (Z v)) :=
  (algebraicOver_subset ((isVarietyOver_fibre_iff hS hF hv).1
    (isVarietyOver_moduli (isPeriodMatrix_fibre hS hv)))).antisymm
    (algebraicOver_subset (moduli_subset ((isVarietyOver_fibre_iff hS hF hv).2 subset_algebraicOver)))

variable (ι Φ l U) in
structure IsGoodDisc : Prop extends IsGroupoid l ι (invertTwo Φ) U where
  good : ∀ v ∈ U, Φ.Good ι.toRingHom v
  sheet : ∀ v ∈ U, ‖ι (Φ.a v)‖ < 1
  near : ∀ u ∈ U, ∀ v ∈ U, Φ.Near ι.toRingHom u (ι ∘ Φ.y v)

theorem exists_isGoodDisc (h : MumfordTateTateForms.LG.Std (invertTwo Φ) K₀ l) (D : HasSmallDisc ι (invertTwo Φ) l w)
    (sheet : ‖ι (Φ.a w)‖ < 1)
    (good : ∀ v ∈ Φ.T, Φ.Near ι.toRingHom w (ι ∘ Φ.y v) → Φ.Good ι.toRingHom v) :
    ∃ U ∈ nearby ι (invertTwo Φ) w, IsGoodDisc l ι Φ U := by
  obtain ⟨U, hU, le, groupoid⟩ := exists_isGroupoid h D (Disc.eventually_mem.and
    ((Disc.eventually_norm_lt one_pos).and (Disc.tendsto_primitive_nearby.norm.eventually_lt_const sheet)))
  have near (v) (hv : v ∈ U) : Φ.Near ι.toRingHom w (ι ∘ Φ.y v) := (pi_norm_lt_iff one_pos).1 (le hv).2.1
  exact ⟨U, hU, groupoid, fun v hv => good v (le hv).1 (near v hv), fun v hv => (le hv).2.2,
    fun u hu v hv i => near_trans (near v hv i) ((norm_sub_rev _ _).trans_lt (near u hu i))⟩

theorem exists_specialisations (specialise : DyadicSpecialisations) (hS : LevelRing.Std (invertTwo Φ) Z 0)
    (hΦ : IsDyadicFamily Φ l) (hl : l ≠ 2) (D : IsGoodDisc l ι Φ U) (hs : s ∈ U)
    (algebraic : LevelRing.Alg (invertTwo Φ) s) (hv : v ∈ Φ.T) (hU : U ∈ nearby ι (invertTwo Φ) v)
    (disc : HasSmallDisc ι (invertTwo Φ) l v) (finite : ∀ i, IsAlgebraic ℚ_[2] (ι (Φ.y v i)))
    (A : ProP.Bound.Approximation (ι ∘ Φ.y v)) :
    ∃ (Ψ : Specialisations ι (moduli (Z v))) (G : Finset ℂ), Ψ.filter = A.filter ∧ Ψ.scale = A.scale ∧
      ↑G ⊆ algebraicOver (moduli (Z v)) ∧ ∀ᶠ j in A.filter, ∀ σ ∈ decompositionSet G (Ψ.map j),
        IsSimilitude (ProP.Count.tate l (Z v) σ) ∧ ∀ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K →
          (∀ c ∈ K, σ c = c) → ∀ s' ∈ U, ∀ Γ T, Carries ι (invertTwo Φ) s' v Γ T →
            Γ⁻¹ * ProP.Count.tate l (Z v) σ * Γ ∈ Φ.Gal ι.toRingHom K s' (A.point j) := by
  have h : MumfordTateTateForms.LG.Std (invertTwo Φ) K₀ l := ⟨hΦ.fam, le_rfl, hS.fin⟩
  have mem := Disc.mem_of_mem_nearby (Φ := invertTwo Φ) hv hU
  have hΩ := isPeriodMatrix_fibre hS hv
  have e : algebraicOver (Set.range (ι.symm ∘ ι ∘ Φ.y v)) = algebraicOver (moduli (Z v)) := by
    simpa only [Function.comp_def, ι.symm_apply_apply] using algebraicOver_coordinates hS hΦ.fam hv
  obtain ⟨Ψ, G₀, filter, scale, hG₀, galois⟩ := specialise _ _ _ l Φ hΦ ι s _ A algebraic.1 algebraic.2
    (D.good s hs) (D.sheet s hs) (D.near s hs v mem) finite
  obtain ⟨G, le, hG, fixes⟩ := exists_superset (eventually_isConjugate (isVarietyOver_moduli hΩ)) (e ▸ hG₀)
  refine ⟨rebase Ψ e, G, filter, scale, hG, ?_⟩
  filter_upwards [galois, (tendsto_pi_nhds.2 (ProP.Index.Taylor.tendsto_point A)).eventually_mem
    (disc.onto (image_mem_map hU))] with j galois ⟨u, hu, point⟩ σ hσ
  have conjugate := fixes σ hσ.choose_spec.1
  have matrix := isTateMatrix_tate l hΩ conjugate
  refine ⟨⟨_, Units.isUnit _, multiplier_of_isTateMatrix hl hΩ hΩ conjugate matrix⟩,
    fun K fin hK s' hs' Γ T c' => ?_⟩
  obtain ⟨_, _, c⟩ := D.carries s hs v mem
  have := galois σ (decompositionSet_anti le hσ) K fin hK _
    (sends_val h c ((sends_iff_isTateMatrix hS hv hv).2 matrix))
  rw [show A.point j = ι ∘ Φ.y u from point.symm] at this ⊢
  exact D.mem_gal h hs hs' mem hu c c' this

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.OneDisc
