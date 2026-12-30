import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ExactTest.ClosedFormTest
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.CuspFormDecay
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.Main
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.GaussianPlanarChains

noncomputable section

namespace FormsAsCovers.Infinity.Exact
open Filter Topology
open FormsAsCovers.Infinity.Norm (Atlas Setup Line Fibre)
open Grand.Limit (Divisors IsConvex)
open Polar (large Labels congruence)

variable {P : Type} [Divisors P] {Y : Tests.Space P} {n m : ℕ}

section
open Grand.Limit hiding Tame

theorem eventually_tame (hY : ∀ u, u ∈ Y.Convex ↔ IsConvex u) {a b : P → ℝ} (h : IsConvex a) (k : IsConvex b) :
    ∀ᶠ H in large P, ∀ F : Fibre Y, F.H = H → ∀ u : P → ℝ, (∀ p, u p = a p - b p) → u ∈ F.Tame := by
  filter_upwards [Polar.eventually_above (h.add k)] with H c F e u d
  exact ⟨1, zero_le_one, (hY _).2 ((c.add (h.add h)).congr fun p => by simp [e, d]; ring),
    (hY _).2 ((c.add (k.add k)).congr fun p => by simp [e, d]; ring)⟩

theorem eventually_line (L : Labels n P) (hY : ∀ u, u ∈ Y.Convex ↔ IsConvex u) {u : P → ℝ} (unit : u ∈ units P) :
    ∀ᶠ H in large P, ∀ F : Setup Y, F.z = L.z → F.H = H → ∃ l : Line F, ∀ p, F.z p * l.g.1 p = max 0 (min (u p) (F.z p)) := by
  obtain ⟨g, hg⟩ : ∃ g : P → ℝ, ∀ p, g p = max 0 (min (u p / L.z p) 1) := ⟨_, fun _ => rfl⟩
  have pos (p) : 0 ≤ g p := by simp [hg]
  have le (p) : g p ≤ 1 := by simp [hg]
  have e (p) : L.z p * g p = max 0 (min (u p) (L.z p)) := by
    obtain z | z := (L.z_nonneg p).eq_or_lt
    · simp [← z]
    rw [hg, mul_max_of_nonneg _ _ z.le, mul_min_of_nonneg _ _ z.le, mul_div_cancel₀ _ z.ne', mul_zero, mul_one]
  have c : IsConvex u := .of_unit unit
  have one : ∀ᶠ H in large P, ∀ F : Fibre Y, F.H = H → L.z * g ∈ F.Tame :=
    (eventually_tame hY ((c.max (.of_unit (zero_mem _))).add L.convex_z) (c.max L.convex_z)).mono fun H t F h => t F h _ fun p => by
      have := L.z_nonneg p
      simp only [Pi.mul_apply, e, Pi.zero_apply]; grind
  obtain ⟨H₀, t, z⟩ := (one.and (Polar.eventually_above L.convex_z)).exists
  have bd (p) : |g p| ≤ 1 := (abs_of_nonneg (pos p)).trans_le (le p)
  obtain ⟨K, k, s⟩ := Fibre.exists_sq (F := L.fibre hY z) zero_le_one bd (t _ rfl)
  have sq := (hY _).1 (Norm.mem_of_on (Norm.on_mono (s 1 zero_le_one) fun p _ => bd p))
  filter_upwards [one, eventually_tame hY sq (((hY _).1 (L.fibre hY z).convex).const_mul k)] with H one two F ez eH
  have flat (p) (h : 0 < g p ∧ g p < 1) (z : 0 < F.z p) : F.z p * g p = u p := by
    rw [show g p = u p / L.z p by have := hg p; generalize u p / L.z p = t at *; grind, ez, mul_div_cancel₀ _ (ez ▸ z).ne']
  exact ⟨⟨⟨g, (⟨⟨1, zero_le_one, bd⟩, ez ▸ one _ eH, two _ eH _ fun p => by simp [ez, Labels.fibre]⟩ : F.Coord g)⟩, pos, le,
    ⟨u, (hY _).2 c, fun p h => flat p h.2 h.1⟩, -u, (hY _).2 (.of_unit (neg_mem unit)), fun p h => congrArg (-·) (flat p h.2 h.1)⟩,
    fun p => by simpa only [ez] using e p⟩

end

def HasGraphTests {F : Setup Y} (A : Atlas (m + 2) F.toFibre) (y₀ : ℝ) (μ : Bool → Fin (m + 2) → ℂ) (f : Capelli.Weights (m + 2)) : Prop :=
  ∀ᶠ k in atTop, ∀ b ≠ 0, ∀ (l : Line F) D, F.Concave D → Thom.Inside A y₀ D →
    IsGreen A l D m (farPart (Newton.seed μ k b (Thom.W f))) → GivesTest A l D m (closedForm (Newton.seed μ k b (Thom.W f)))

structure Cuspidal (N : ℕ) (μ : Bool → Fin n → ℂ) (f : Capelli.Weights n) : Prop where
  character : Capelli.HasCharacter μ f
  fixes : ∀ γ ∈ congruence n N, Newton.Fixes γ f
  decays (a) : ∃ d ht, Newton.IsModerate d ht ∧ (∀ g, 0 < ht g) ∧ Newton.BoundedBy ht f ∧ Thom.Reduces (congruence n N) ht a

section
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Cusp.Spectrum RamanujanBound.Change Automorphic.Tate
open mixedEmbedding (mixedSpace)
open scoped Classical

theorem exists_cuspidal [NeZero n] {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {ι : GL (Fin n) ℂ ≃ₜ* GL (Fin n) (mixedSpace E)}
    (e : ∀ w g i k, (ι g i k).2 w = g i k) (j : GaussianInt →+* 𝓞 E) (c : ∀ w z, (mixedEmbedding E (j z)).2 w = z) {x : GA n E}
    {φ : GA n E → ℂ} {N : ℕ} {f μ} (z : N ≠ 0) (left : ∀ δ g, φ (global δ * g) = φ g) (level : ∀ k ∈ principal n N E, ∀ g, φ (g * k) = φ g)
    (decays : ∀ D ∈ Capelli.envelope n, ∃ ψ, Capelli.Takes ι D φ ψ ∧ Grand.Cusp.Decays ψ) (fin : compArch x = 1)
    (o : Capelli.IsOrbit ι φ x f) (ch : Capelli.HasCharacter μ f) : ∃ M ≠ 0, ∀ L ≠ 0, M ∣ L → Cuspidal L μ f := by
  obtain ⟨M, ne, fix⟩ := Thom.exists_fixes e j c z left level fin o
  exact ⟨M, ne, fun L z d => ⟨ch, fix L d, fun a => (Newton.isModerate_height e (n * a)).imp fun _ h =>
    ⟨_, h x, fun g => pow_pos (inv_pos.2 (zero_lt_one.trans_le (Newton.one_le_heightOn ι x g))) _, Newton.boundedBy_height decays o _,
      Thom.reduces_height e j c z fin a⟩⟩⟩

end

def UniformPolarisationTests (L : Labels (m + 2) P) : Prop := ∃ y₀ > 0, ∀ᶠ H in large P, ∀ {Y : Tests.Space P} (F : Setup Y), (∀ u, u ∈ Y.Convex ↔ IsConvex u) →
  F.z = L.z → F.H = H → ∀ N ≥ 3, ∀ κ, ∃ A : Atlas (m + 2) F.toFibre, L.IsAtlas A N κ y₀ ∧ ∀ μ f, Cuspidal N μ f → HasGraphTests A y₀ μ f

theorem uniformPolarisationTests_holds (L : Labels (m + 2) P) : UniformPolarisationTests L := by
  obtain ⟨y₀, p, h⟩ := L.exists_atlas
  refine ⟨y₀, p, h.mono fun H h Y F hY ez eH N le κ => (h F.toFibre hY ez eH N le κ).imp fun A i => ⟨i, fun μ f c => ?_⟩⟩
  obtain ⟨a, t⟩ := (givesTest i.crude).exists
  obtain ⟨d, ht, mod, pos, bd, red⟩ := c.decays a
  exact (t d).mono fun k t b ne l D z ins => t mod pos c.character bd (i.group ▸ red) ins (i.group ▸ c.fixes) ne z l

open Grand NumberField Patch in
theorem exists_uniformPolarisationTests [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {i : 𝓞 (Fld n)} (hi : i * i = -1) (e : n = m + 2 + (m + 2)) :
    ∃ K : Complexify n (m + 2), ∀ {P : Type} [Divisors P] (c : P → Chain n), (HasUnits fun p => FormsAsCovers.Tube.view (c p) 1) →
      (∀ p, (c p).IsFixed ∧ (c p).IsPlanar) → ∃ L : Polar.Labels (m + 2) P, (∀ p, L.z p = (c p).z) ∧
        (∀ p x, detAt x ≠ 0 → ((∃ κ, L.At κ p x) ↔ ∃ κ, Polar.HasLabel K (FormsAsCovers.Tube.view (c p) 1) κ x)) ∧ UniformPolarisationTests L :=
  (Polar.exists_labels hi e).imp fun _ h _ _ c u f => (h c u f).imp fun L l => ⟨l.1, l.2, uniformPolarisationTests_holds L⟩

end FormsAsCovers.Infinity.Exact
