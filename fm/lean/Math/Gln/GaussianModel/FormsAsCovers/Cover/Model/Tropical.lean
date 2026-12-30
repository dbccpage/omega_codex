import Gln.GaussianModel.FormsAsCovers.Cover.Model.Places
import Gln.GaussianModel.FormsAsCovers.Cover.Model.TropicalPlaces.AlmostTropical
import Gln.GaussianModel.FormsAsCovers.Period.Divisors.Variety
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Main
import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.SpecialFibreTests

namespace FormsAsCovers.Cover.Model
open GaussianFoundations FormsAsCovers.Graph FormsAsCovers.Period Grand Grand.Place Grand.Limit Filter NumberField
open Over (Wide val extra Total IsSteady)
open scoped Grand.Volume
noncomputable section
variable {n : ℕ} [HasField n] {S S' : Set (Pair n × (ℕ → ℝ))}

def IsBounded (S : Set (Pair n × (ℕ → ℝ))) : Prop := ∀ i, ∃ φ : Wide n, ∀ q ∈ S, IsFinite q.1.det → |q.2 i| ≤ val q φ

theorem IsBounded.mono (h : IsBounded S) (l : S' ⊆ S) : IsBounded S' := fun i => (h i).imp fun _ k q m => k q (l m)

theorem IsBounded.extra (h : IsBounded S) (χ : ℕ →₀ ℝ) : ∃ φ : Wide n, ∀ q ∈ S, IsFinite q.1.det → |extra q.2 χ| ≤ val q φ := by
  choose φ le using h
  refine ⟨∑ i ∈ χ.support, |χ i| • φ i, fun q m f => (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun i _ => ?_).trans_eq (map_sum ..).symm)⟩
  grw [Over.val_smul, ← le i q m f]
  exact (abs_mul ..).le

variable {L : Lin} [World L] [Arith L] [NeZero n] {𝓖 : Setting L n} {𝓗 : Setting L (base n)} {𝓒 : Powers.Factor} {f : (ℕ →₀ ℝ) →+ 𝓒.E}
  {J : Total 𝓖 𝓗 𝓒 f} {P : Type} [Meets (2 * frank n - 1) P] {x : P → Pair n × (ℕ → ℝ)}

abbrev Carries.coverPlaces (h : Carries x J.numbers J.Q S) (b : IsBounded S) : Covered.CoverPlaces n P where
  pair p := (x p).1
  chains := h.chains
  dets := h.dets
  exists_flat m := by
    obtain ⟨φ, rfl⟩ := (h.mem_units _).1 m
    obtain ⟨ψ, le⟩ := b.extra φ.2
    exact ⟨φ.1, _, .of_unit ((h.mem_units _).2 ⟨ψ, rfl⟩), fun p f => le_trans (by simp [val]) (le _ (h.mem p) f)⟩
  size c := by
    obtain ⟨M, _, below⟩ := J.exists_below J.holds_right 𝓗.isUnits
    obtain ⟨⟨C, _, s⟩, K, le⟩ := And.intro (JointVariety.exists_size 𝓗) (h.size c)
    refine ⟨M * C * K, fun φ => ?_⟩
    have := φ.val.chebNorm_nonneg
    convert le (below (χ := ((0, φ), 0)) (fun a => by simpa using J.mono_right a) (by positivity) (s φ)) (by positivity) using 1
    exacts [by simp [val, Pair.val], by ring]

variable [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)]

variable (J S x) in
structure ArePlaces : Prop extends Carries x J.numbers J.Q {q ∈ S | q.1 ∈ tropical n} where
  stages : Tests.Stage.Exist (Laurent.Op J.k.lin) P
  hecke : Tests.Hecke.Places {p | (x p).1.chain.z = 0} (fun p => (x p).1.chain) fun p => graph (x p).1.det
  big : ∃ U : P → ℝ, IsConvex U ∧ 0 < Tests.volume (U ⊔ 0)

variable (J) (steady : IsSteady 𝓒 f) (two : 2 ≤ frank n) (lives : LivesOn J.numbers (val '' S)) (bounded : IsBounded S)
include steady two lives bounded

theorem livesOn_tropical : LivesOn J.numbers (val '' {q ∈ S | q.1 ∈ tropical n}) := by
  obtain ⟨P, _, x, h⟩ := exists_carries (J.sized steady) lives
  exact h.lives ((@Covered.almost_tropical n _ _ P (h.coverPlaces bounded) _ two).mono fun p t => ⟨h.mem p, t⟩)

theorem exists_places : ∃ (P : Type) (_ : Meets (2 * frank n - 1) P) (x : P → _), ArePlaces S J x := by
  have s := J.sized steady
  obtain ⟨P, _, x, h⟩ := exists_carries s (livesOn_tropical J steady two lives bounded)
  refine ⟨P, _, x, h, Tests.Stage.exist h.computes s.dim h.mem_units J.variety,
    ⟨⟨h.chains.unit, h.chains.bound⟩, two, fun _ => h.chains.fixed _, (·.2), fun _ => (h.mem _).2⟩, J.Q ∘ fun p => val (x p), ?_, ?_⟩
  · obtain ⟨s, ne, e⟩ := J.polytope
    rw [e]; exact .sup' ne fun φ _ => .of_unit ((h.mem_units _).2 ⟨φ, rfl⟩)
  · rw [sup_of_le_left fun _ => J.nonneg _, Tests.Stage.volume_eq h.computes s.dim J.polytope]; exact div_pos J.big (by positivity)

end
end FormsAsCovers.Cover.Model
