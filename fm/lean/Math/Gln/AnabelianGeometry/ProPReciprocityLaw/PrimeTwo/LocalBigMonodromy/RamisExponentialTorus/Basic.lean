import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.LeafMonodromyStatements
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.HodgeTateImage
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.LaplaceTransform

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Torus
open Filter Topology PowerSeries Laplace Descent Density
open scoped PowerSeries.WithPiTopology Matrix

variable {p r : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] {Y : Curve p (PadicAlgCl p) P}
  (L : Leaf Y r) {ψ θ : Character p P}

theorem ω_mul (x y : P) : L.ω (x * y) = L.ω x + L.ω y := by
  simp only [Leaf.ω, L.weight₀.1.2 x trivial y trivial, L.weight₁.1.2 x trivial y trivial, map_add]
  ring

theorem ω_one : L.ω 1 = 0 := by simpa using ω_mul L 1 1

theorem continuous_ω : Continuous L.ω :=
  ((continuous_algebraMap _ _).comp (continuousOn_univ.1 L.weight₁.1.1)).sub
    (continuous_const.mul ((continuous_algebraMap _ _).comp (continuousOn_univ.1 L.weight₀.1.1)))

theorem α₀_eq_zero {y : P} (h : L.ω y = 0) : L.α₀ y = 0 := by_contra fun ne =>
  L.t_ne (L.α₁ y / L.α₀ y) (by rw [map_div₀, sub_eq_zero.1 h, mul_div_cancel_right₀ _ ((map_ne_zero _).2 ne)])

variable (ψ) in
def universalCharacterHom : P →* L.K⟦X⟧ where
  toFun := L.character ψ
  map_one' := by simp [Leaf.character, ω_one, expSeries_zero_eq_one₂]
  map_mul' x y := by simp only [Leaf.character, ω_mul, expSeries_add_eq_mul, map_mul, Units.val_mul]; ring

theorem constantCoeff_character (y : P) : constantCoeff (L.character ψ y) = L.const (ψ y) := by
  simp [Leaf.character, constantCoeff_expSeries_eq_one]

theorem character_mem (y : P) : L.character ψ y ∈ L.rational ψ :=
  subset_closure (Subring.subset_closure ⟨y, rfl⟩)

theorem contains_one : L.Contains 1 := ⟨1, one_pos, fun _ _ => rfl⟩

section
variable [IsTopologicalGroup P]

theorem continuous_character (hψ : IsOpen (ψ.ker : Set P)) : Continuous (L.character ψ) :=
  ((Character.isLocallyConstant hψ).comp fun u => C (L.const u.val)).continuous.mul (continuous_expSeries.comp (continuous_ω L))

theorem isOpen_ker_mul (hψ : IsOpen (ψ.ker : Set P)) (hθ : L.Contains θ) : IsOpen ((ψ * θ).ker : Set P) := by
  obtain ⟨ε, hε, h⟩ := hθ
  refine Subgroup.isOpen_of_mem_nhds (g := 1) _ ?_
  filter_upwards [hψ.mem_nhds ψ.ker.one_mem, ((continuous_ω L).norm.tendsto' 1 0 (by simp [ω_one])).eventually_le_const hε]
    with y (one : ψ y = 1) le
  simp [one, h y le]

end

def analytic : Subring L.K⟦X⟧ := (amiceRing (ω_mul L)).toSubring

theorem C_mem (a : L.K) : C a ∈ analytic L := isAnalytic_C (ω_mul L) a

theorem X_mem : X ∈ analytic L := isAnalytic_X (ω_mul L)

variable {L}

def valueHom (hθ : L.Contains θ) : analytic L →+* L.K :=
  AlgHom.toRingHom (A := amiceRing (ω_mul L)) <| integralHom (ω_mul L) (L.const.toMonoidHom.comp ((Units.coeHom _).comp θ)) <|
    hθ.imp fun _ ⟨hε, h⟩ => ⟨hε, fun x y le => by
      rw [← div_mul_cancel x y, ω_mul, add_sub_cancel_right] at le
      simp [eq_of_div_eq_one ((map_div θ x y).symm.trans (h _ le))]⟩

theorem value_one {f : L.K⟦X⟧} (hf : f ∈ analytic L) : L.value 1 f = constantCoeff f := by
  simpa [Leaf.value] using IsAnalytic.integral_one_left (ω := L.ω) hf

theorem mem_range [CompactSpace P] {f : L.K⟦X⟧} {b : L.K} (hf : f ∈ analytic L) (ne : f ≠ 0)
    (h : expSeries b * f ∈ analytic L) : b ∈ Set.range L.ω := mem_range_of_isAnalytic (ω_mul L) (continuous_ω L) ne hf h

end MainClauses.AnabelianReciprocity.ProP.Two.Torus
