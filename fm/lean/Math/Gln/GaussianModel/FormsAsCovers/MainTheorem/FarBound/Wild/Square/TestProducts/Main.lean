import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.TestProducts.MixedFractions

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves.Kept

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Set Filter Topology Diagonal Robustness.Compare
open Grand.Variety (emb ev od late tens)
open FormsAsCovers.Blur.ModuleRanks (Setup)
open Diagonal.True (tensAll)
open Robustness.Polytopes (Absorbs)
open scoped ENNReal NNReal Pointwise

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {P ι I : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d}

theorem Shape.clears {𝓖 : Setting L n} (G : Shape ι X 𝓖) {𝔅 : Set X.self.Fn} {𝔉 : ι → Set X.self.Fn} (base : ∀ ε > 0, ∀ B ⊆ G.base, B.Finite → Left ε 𝔅 B) {l : List ι}
    (each : ∀ i ∈ l, ∀ ε > 0, ∃ δ > 0, ∀ s : Finset G.E, ∀ᶠ j in late, ∀ R ∈ G.𝓡, Variety.Cover.Tiny 𝓖.factor.H δ R → Left ε (𝔉 i) (thin 𝓖 (G.f i) (G.x i) j s R)) :
    G.Clears l (tens 𝔅 (tensAll 𝔉 l)) := by
  suffices h : ∀ ε > 0, ∃ δ > 0, ∀ s : Finset G.E, ∀ᶠ j in late, ∀ R : ι → _, (∀ i, R i ∈ G.𝓡 ∧ Variety.Cover.Tiny 𝓖.factor.H δ (R i)) →
      Left ε (tensAll 𝔉 l) (tensAll (fun i => thin 𝓖 (G.f i) (G.x i) j s (R i)) l) from fun ε p => (h _ (half_pos p)).imp fun _ => .imp_right fun h s =>
    (h s).mono fun _ h B sub f R k => add_halves ε ▸ (base _ (half_pos p) B sub f).tens (h R k)
  induction l with
  | nil => exact fun ε p => ⟨1, one_pos, fun _ => .of_forall fun _ _ _ => ⟨1, 0, isUnit_one, by simpa using p.le, by simp [tensAll]⟩⟩
  | cons i l ih =>
    intro ε p
    obtain ⟨⟨a, x, first⟩, b, y, second⟩ := And.intro (ih (each · <| .tail _ ·) _ (half_pos p)) (each i (.head _) _ (half_pos p))
    exact ⟨_, lt_min x y, fun s => ((first s).and (second s)).mono fun j h R k =>
      add_halves ε ▸ (h.1 R fun i => (k i).imp_right (.weaken (min_le_left ..))).tens (h.2 _ (k i).1 ((k i).2.weaken (min_le_right ..)))⟩

variable [NeZero (2 * frank n - 2)] (c : Setup L n) (f : Op (Sht (matrices L) n) →ₒ X.F) (l : Filter I) (A : I → Native X) (δ : ℝ≥0∞)

def Follows (D : ℚ) (U W : ∀ i, (A i).Sub) (o₀ := c.γ 0) : Prop := ∀ ε > 0, ∀ᶠ η : ℚ in 𝓝[>] 0, ∀ S, IsJoint c η D S o₀ → Tames l A ε δ U W (f '' S)

def Passes (D : ℚ) (𝔅 : Set X.self.Fn) (U W : ∀ i, (A i).Sub) (o₀ := c.γ 0) : Prop :=
  ∃ S T : Bool → ∀ i, (A i).Sub, S false = U ∧ T true = W ∧ Steps l A 𝔅 S ∧ Steps l A 𝔅 T ∧ ∀ b, Follows c f l A δ D (S b) (T b) o₀

variable {c l A δ}

theorem Shape.Bounds.within [NeZero d] {G : Shape ι X c.𝓖} {κ : Type} {𝓗 : Filter κ} {sub o H D 𝓜 𝓜₀ o₀} (h : G.Bounds sub o 𝓗 H D 𝓜 𝓜₀ o₀) (absorbs : Absorbs c G.𝓡) {t 𝔅} (once : (o :: t).Nodup)
    (all : ∀ i, i ∈ o :: t) (clears : G.Clears t 𝔅) {U W W' : ∀ i, (A i).Sub} {m : ℝ≥0} (pos : δ ≠ 0) (fin : δ ≠ ∞)
    (num : Passes c (G.f o) l A δ D (X.self.embed '' (𝓜 * 𝓜₀) * 𝔅) U W' o₀) (den : Passes c (G.f o) l A δ 0 (X.self.embed '' 𝓜₀ * 𝔅) W W' o₀)
    (near : ∀ᶠ i in l, 𝔤 (W i) ⊥ ≤ m ∧ 𝔤 (W' i) (W i) ≤ δ) {ε : ℝ} (z : 0 < ε) : ∀ᶠ k in 𝓗, ∀ᶠ a in (X.self.nearby (H k)).comap X.self.embed, a ∈ G.rest o →
      ∀ᶠ i in l, Within (A i) ε (9 * δ) ((U i).map ((A i).y (X.self.embed a))) (W i) := by
  obtain ⟨⟨S, T, rfl, rfl, s, t, num⟩, S', T', rfl, same, s', t', den⟩ := And.intro num den
  have lim : Tendsto (fun ξ : ℝ => ξ + ξ + (ξ + ξ) + (ξ + ξ + (ξ + ξ))) (𝓝[>] 0) (𝓝 0) := (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨ξ, ⟨small, cheap⟩, p : 0 < ξ⟩ := (((lim.eventually_le_const z).and ((ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal lim) (b := m) (by simp)).eventually_le_const (u := δ)
    (by simpa using pos.bot_lt))).and self_mem_nhdsWithin).exists
  obtain ⟨η, ⟨num, den⟩, q⟩ := (((eventually_all.2 (num · ξ p)).and (eventually_all.2 (den · ξ p))).and self_mem_nhdsWithin).exists
  refine (h.eventually_mixed absorbs once all clears p q).mono fun _ k => k.mono fun a k mem => ?_
  obtain ⟨σ, β, ⟨large, eq⟩, ⟨_, j₁, m₁⟩, _, j₂, m₂⟩ := k mem
  filter_upwards [Tames.within (den · _ j₁) pos fin s' t' m₁, Tames.within (num · _ j₂) pos fin s t m₂, near] with i den num near
  obtain ⟨g, e⟩ := QuaternionForms.exists_move_eq (TestsBoundedBy.even.trans TestsBoundedBy.even) a
  rw [show ev (ev a) = _ from (Variety.move_move' ..).trans e, map_smul] at eq
  exact (within_copy (s.full _ i) (s'.full _ i) (within_fraction (s'.full _ i) near.1 near.2 large eq (same ▸ den) num)).imp fun _ =>
    .imp (·.trans small) (·.trans (by grw [cheap]; exact le_of_eq (by ring)))

end FormsAsCovers.Summit.Far.Halves.Kept
