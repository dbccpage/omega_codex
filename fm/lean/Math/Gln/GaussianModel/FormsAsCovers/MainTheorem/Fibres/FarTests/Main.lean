import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.BoundedDensity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.FiniteNorm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.TameSheaves

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Period FormsAsCovers.Close Filter NumberField MeasureTheory
open Real (exp exp_pos)
open Grand (HasField Fld frank)
open Grand.Limit (Divisors IsConvex majorant)
open FormsAsCovers.Graph (Pair IsGauss)
open FormsAsCovers.Summit.Transport (IsAmple Slopes IsSpare value)

variable {n N : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N] {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} [IsGauss (Fld n)] {Q : Type} [Divisors Q]
  {pr : Q → Pair n}

def IsModest {Z : GaussianFoundations.Flow} (Good : (Z → ℝ) → Prop) (y : ℝ) (Ψ : Z → ℝ) : Prop := ∀ ⦃g a⦄, Good g → (∀ σ, |Z.pos σ| ≤ y → |g σ| ≤ a) → |∫ z, Ψ z * g z| ≤ a

set_option maxHeartbeats 800000 in
theorem exists_onTame (fam : Infinity.True.IsFamily pr) (rank : 2 ≤ frank n) (tame : FormsAsCovers.Tests.Cusp.IsTame N φ) :
    ∃ G : Q → ℝ, IsConvex G ∧ ∀ (d m : ℕ) [NeZero d] (y : ℝ), ∀ R ≥ (1 : ℝ), ∃ C > 0, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {r f U} {s : Fin r → P → ℝ} {i}
      (e : Extras X f s i) (big : X.IsBig U), IsSpare X → X.IsGrid f s → majorant ∈ Deg ⟨U, big.convex⟩ → ∃ K₀ ≥ (1 : ℝ), ∀ K ≥ K₀,
      ∀ {ι Z} {B : Boxes (Fld n) Z ι} {𝒯 : AddSubmonoid (Z → ℝ)} [Countable 𝒯] {D : Base B (total P) 𝒯} {S J Good} {l : List ((P → Q) × ℂ)} {lines : List (P → ℝ)}
        {t : ℕ → PolarisedTester P} {Ψ : ℕ → Z → ℝ} {j}, (∃ v ≥ (1 : ℝ), f = v • D.fast) → HasDegrees D (s i) →
        B.prime J ∉ S → l.length ≤ m → lines.length ≤ m →
        (∀ π ∈ l, Exact.Pulls π.1 ∧ IsFactor N D S (pr ∘ π.1) ∧ ‖π.2‖ ≤ 1) → (∀ π ∈ l, IsConvex (R • U - G ∘ π.1)) → (∀ υ ∈ lines, ∃ j ≠ i, s j = υ ⊔ 0) →
        HasDensities N d φ D (l.map (.map (pr ∘ ·) id)) Good → e.Bounds lines.length U j t →
        (∀ L, (t L, Ψ L) ∈ integrals N d φ D (l.map (.map (pr ∘ ·) id)) lines ∧ t L ∈ finites P d ∧ IsModest Good y (Ψ L)) →
        ∀ a ≥ K₀, ∀ κ > 0, ∀ ε > 0, ∀ᶠ L : ℕ in atTop, ∀ᶠ H in polars P, X.IsBig H.1 →
          ∀ᶠ x in above H fun N => least f U s i (e.W L) (e.E L) L (a * exp (L / 9)) K N + (N * exp (-(L / 4))) • f,
            OnTame X ((a * exp (L / 9) * x.1 * (K * x.1) ^ lines.length) • t L H) x.2 κ C ε := by
  obtain ⟨G, cG, fibres⟩ := exists_fibres fam rank tame
  refine ⟨G, cG, fun d m _ y R one => ?_⟩
  obtain ⟨⟨C, pC, fibres⟩, C', pC', transport⟩ := And.intro (fibres d m y R one) (exists_tame d)
  refine ⟨C' * (C + 1), by positivity, ?_⟩
  intro P _ X r f U s i e big spare grid maj
  refine (transport e big spare grid maj).imp fun K₀ ⟨p₀, transport⟩ => ⟨p₀, ?_⟩
  intro K long ι Z B 𝒯 _ D S J Good l lines t Ψ j ⟨v, pv, fast⟩ deg good len few factors large
    coords dens bounds each a wide κ pκ ε pε
  have pK := p₀.trans long; have pa := p₀.trans wide
  filter_upwards [transport K long bounds a wide (a * K ^ lines.length) (C + 1) (by positivity) κ pκ ε pε, e.eventually_convex] with L transport wall
  filter_upwards [transport, (each L).2.1, fibres deg good len few factors dens (Set.countable_singleton _) (Set.singleton_subset_iff.2 (each L).1)] with H transport finite fibres bigH
  have scale (N : ℝ) : (a * K ^ lines.length) • (exp (L / 9) * N ^ (lines.length + 1)) • t L H = (a * exp (L / 9) * N * (K * N) ^ lines.length) • t L H := by
    rw [smul_smul]; congr 1; ring
  simp only [scale] at transport
  refine transport bigH (eventually_above.2 fun c pc => ((eventually_gt_atTop 0).mono fun N pN h more F x px eq => ?_))
  set w := Function.update (fun _ : Fin r => K) i (a * exp (L / 9)) with hw
  have pw (j) : 0 ≤ w j := by rw [hw, Function.update_apply]; split_ifs <;> positivity
  have part {v : Fin r → ℝ} (le : ∀ j, v j ≤ w j) : IsConvex (h.1 - c • H.1 - U - N • ∑ j, v j • s j) :=
    ((((more.add ((grid.convex_box le_rfl fun j => sub_nonneg.2 (le j)).const_mul pN.le)).add (wall.const_mul pN.le)).add (e.convex L)).add
      (grid.first.convex.const_mul (mul_pos pN (exp_pos (-(L / 2)))).le)).congr fun _ => by simp [least, ← hw, sub_mul, Finset.sum_sub_distrib]; ring
  have dom (j) : (convex P).Dominates h ((w j * N) • s j) := by
    have k : IsConvex (h.1 - (w j * N) • s j) := (((part (v := Pi.single j (w j)) fun k => by by_cases e : k = j <;> simp [e, pw]).add big.convex).add
      (bigH.convex.const_mul pc.le)).congr fun _ => by simp [Pi.single_apply]; ring
    exact ⟨(k.add ((grid.segment j).convex.const_mul (c := 2 * (w j * N)) (by have := pw j; positivity))).congr fun _ => by dsimp; ring, k⟩
  have ample (Y : X.Over) : IsAmple (Y.all.rich H) h := ⟨c, pc, show IsConvex (h.1 - c • H.1) from ((part pw).add big.convex).congr (by simp)⟩
  have pos : 0 < a * exp (L / 9) * N * (K * N) ^ lines.length := by positivity
  refine ⟨fun Y _ _ => ?_, fun {Y} line p E pp degree thick => ?_⟩
  · obtain ⟨Λ, z, le⟩ := finite Y (ample Y)
    exact ⟨_, mul_nonneg (abs_nonneg _) z, fun E thick _ => (abs_mul ..).trans_le ((mul_le_mul_of_nonneg_left (le E thick) (abs_nonneg _)).trans (mul_assoc ..).ge)⟩
  obtain ⟨g, sol, values, le⟩ := fibres (ample Y) (fun π m => ((((part pw).add (bigH.convex.const_mul pc.le)).const_mul (zero_le_one.trans one)).add (large π m)).congr
    fun _ => by simp; ring) thick line (p * x * v) (by positivity) (by rw [degree, mul_smul, mul_smul, ← fast, ← eq, Nat.cast_smul_eq_nsmul]; rfl)
  have modest := (each L).2.2 sol fun σ near => (le_div_iff₀' (by positivity)).2 <| le (a * exp (L / 9) * N) (by positivity) (K * N) (by positivity)
    (by simpa [hw] using dom i) (fun υ m => let ⟨j, ne, e⟩ := coords υ m; by simpa [hw, ne, e] using dom j) σ near
  have := Transport.size_nonneg h (RamanujanBound.Descent.cone (Shear.sec line.x line.deg E))
  change |_ * value (t L H) _| ≤ (C + 1) * Transport.size h _
  grw [values _ rfl, abs_mul, abs_of_pos pos, abs_mul, abs_of_pos (by positivity), modest]
  field_simp; linarith

end FormsAsCovers.Summit.Fibres
