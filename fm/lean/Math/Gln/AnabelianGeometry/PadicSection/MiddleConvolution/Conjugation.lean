import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Characters
import Gln.AnabelianGeometry.PadicSection.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Convolution
open Filter Topology
variable {G : Type} [Group G] [TopologicalSpace G] {N Λ : Subgroup G} {I : Set G}

theorem IsCharacterOn.eq_zero_of_isProElement {p l : ℕ} {θ : G → ZMod p} (hθ : IsCharacterOn N θ)
    (hl : l ≡ 1 [MOD p]) {g : G} (hg : g ∈ N) (h : IsProElement l g) : θ g = 0 := by
  have := (hθ.continuousOn 1 N.one_mem).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨h, .of_forall fun _ => N.pow_mem hg _⟩)
  refine (tendsto_const_nhds_iff.1 (this.congr fun n => ?_)).trans hθ.map_one
  simp [hθ.map_pow hg, (ZMod.natCast_eq_natCast_iff _ _ _).2 hl]

theorem IsCharacterOn.relIndex_ker_ne_zero {p : ℕ} [NeZero p] {θ : G → ZMod p}
    (hθ : IsCharacterOn N θ) : hθ.ker.relIndex N ≠ 0 := by
  let f : N →* Multiplicative (ZMod p) := .mk' (fun g => .ofAdd (θ g)) fun a b => hθ.map_mul a.2 b.2
  have : hθ.ker.subgroupOf N = f.ker := Subgroup.ext fun g => and_iff_right g.2
  rw [Subgroup.relIndex, this]
  exact Subgroup.FiniteIndex.index_ne_zero

theorem exists_conjugation [IsTopologicalGroup G] (l : ℕ) [Fact l.Prime]
    [FiniteDimensional ℚ_[l] (characters l Λ I)] (hΛ : ∀ g ∈ N, ∀ x ∈ Λ, g * x * g⁻¹ ∈ Λ)
    (hI : ∀ g, ∀ x ∈ I, g * x * g⁻¹ ∈ I) : ∃ ρ : N →* Module.End ℚ_[l] (characters l Λ I),
      (∀ g c x, (ρ g c).1 x = c.1 (g.1⁻¹ * x * g)) ∧ (∀ g, g.1 ∈ Λ → ρ g = 1) ∧
      ∀ c (f : Module.Dual ℚ_[l] (characters l Λ I)), Continuous fun g => f (ρ g c) := by
  have mem (g : N) {x : G} (hx : x ∈ Λ) : g.1⁻¹ * x * g ∈ Λ := by simpa using hΛ _ g⁻¹.2 x hx
  have zero (g : N) (c : characters l Λ I) (x : G) (hx : x ∉ Λ) : c.1 (g.1⁻¹ * x * g) = 0 :=
    c.2.2.1 _ fun h => hx (by simpa [mul_assoc] using hΛ g g.2 _ h)
  let T (g : N) : Module.End ℚ_[l] (characters l Λ I) :=
    (LinearMap.funLeft ℚ_[l] ℚ_[l] fun x => g.1⁻¹ * x * g).restrict fun c hc =>
      ⟨⟨hc.1.continuousOn.comp (by fun_prop) fun _ => mem g, fun ha hb => by
        simpa [mul_assoc] using hc.1.map_mul (mem g ha) (mem g hb)⟩, zero g ⟨c, hc⟩,
        fun x hx => hc.2.2 _ (by simpa using hI g.1⁻¹ x hx)⟩
  have hT (g c x) : (T g c).1 x = c.1 (g.1⁻¹ * x * g) := rfl
  refine ⟨⟨⟨T, by ext; simp [hT]⟩, fun a b => by ext; simp [hT, mul_assoc]⟩, hT, fun g hg => ?_,
    fun c f => f.continuous_of_finiteDimensional.comp (.subtype_mk (continuous_pi fun x => ?_) _)⟩
  · ext c x
    by_cases hx : x ∈ Λ
    · simpa [hT] using c.2.1.map_conj (inv_mem hg) hx
    · exact (zero g c x hx).trans (c.2.2.1 x hx).symm
  · by_cases hx : x ∈ Λ
    · exact c.2.1.continuousOn.comp_continuous (by fun_prop) fun g => mem g hx
    · exact continuous_const.congr fun g => (zero g c x hx).symm

end MainClauses.AnabelianReciprocity.PadicSection.Convolution
