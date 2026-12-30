import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.LatticeThickening
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.CoveringLattices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.QuotientComparison

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Diagonal Seeds PartialClassEmbedding Pairing
open GaussianFoundations.TestsBoundedBy (odd)
open scoped ENNReal NNReal

variable {P I J : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {B : Diagonal.Base X} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)}
  {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {H : P → ℝ} {l : Filter I} {t : ℝ}
local notation "𝔤" => ParametrisedFamilies.gauge _

variable (B H) in
def IsAnnihilatorBelowPolarisation (v u : P → ℝ) : Prop := 0 ≤ u ∧ IsConvex (H - u) ∧ ∃ F : B.cone, 0 ≤ F.1 ∧ v ≤ u + F

def ScaledKernel.Ripens {J' : Type} [Fintype J'] (f : ScaledKernel κ t) (S : Diagonal.Scales J B H l) {A : I → Native X} (L : ∀ i, (A i).Limit) (W : Bool → ∀ i, (P → ℝ) → (L i).host.Sub)
    (z : ∀ i, J' → Deg (S.h i)) (N o K : ℕ) (c θ ζ ν σ : ℝ) (μ₀ η m : ℝ≥0) (y : I → ℝ) : Prop := ∀ {ι : Type} [Fintype ι] (x : ι → Spot (S.limit L) K o θ), (∀ k i, 0 ≤ (x k).c i) →
  ∃ (O : Set Site) (r : I → κ.S.Rule), O.Countable ∧ O ⊆ .range odd ∧ (∀ i, (r i).RuleLiesOnSites O ∧ κ.C.Slight ζ (r i).B) ∧ ∀ᶠ i in l, ∀ ⦃q : κ.S.Rule⦄, q.RuleLiesOnSites (.range odd \ O) →
    κ.C.Slight ν q.B → ∃ μ ≥ μ₀, letI e : ℝ≥0 := Fintype.card (Option ι × Option J') * (μ * η)
      ∃ M R v, ContainsRowsAtPoints f (q * r i) x i (W · i) M e ∧ IsNearlyRegularOnWindow M.mod (z i) K e R (fun _ => μ * m) ∧ HasApproximateTest M.mod (S.T i) o N c e v ∧ |v - μ * y i| ≤ μ * σ

set_option maxHeartbeats 800000 in
variable (d) in
theorem exists_ripens (least : ℕ := 0) (lag : ℕ → ℕ := fun _ => 0) : ∃ (N o : ℕ) (c : ℝ), (0 ≤ c ∧ least ≤ o) ∧ ∀ K ≥ N, ∃ (N' : ℕ) (C C' : ℝ≥0), 1 ≤ N' ∧
    ∀ {P : Type} (J : Type) [Divisors P] [Nonempty P] [Fintype J] {X : Summit.Model P d} {H},
    IsConvex H → IsLarge H → ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ m, ∀ η > 0, ∀ᶠ θ in 𝓝[>] 0, ∃ ε > 0, ∀ {I : Type} [Countable I] {B : Diagonal.Base X} {l : Filter I} {𝔅 wide β s a}
    (S : Diagonal.Scales J B H l), B.Spans 𝔅 wide → S.IsSmall N' → (∀ i j, 0 ≤ (S.g i j).1 ∧ (S.g i j).1 ≤ S.E i ∧ (S.E i).1 - S.g i j ∈ B.cone) → S.IsSteady β ε s a (lag K) → 1 ≤ s →
    a ∈ Set.Ioc 0 1 → ∃ U, IsConvex U ∧ (2 * d : ℝ) • H ≤ U ∧ ∀ {A : I → Native X} (L : ∀ i, (A i).Limit) {Γ Z : ∀ i, Deg (S.h i) → _} {y : I → ℝ} {size},
    (∀ i, (A i).Quotient (S.T i) (S.g i) N' δ m η size (Γ i) (Z i) (y i) ∧ ∀ D, (L i).Keeps (Γ i D)) → letI h (i) := (convex P).polar (S.h i)
    letI W (k i) := (L i).lattice (S.g i · |>.1) (U + (2 * d : ℝ) • (S.E i).1) (Γ i (d • h i)) (cond k (Γ i) (Z i) (d • h i))
    (∀ τ R : ℝ, ∃ M : ℝ≥0, ∀ k (F : I → P → ℝ), (∀ᶠ i in l, IsConvex (F i) ∧ F i ∈ Set.Icc 0 (R • (S.E i).1)) →
      (S.limit L).Rows wide τ M (2 * d * M * ·) (family (S.limit L) (W k) F)) ∧
    ∀ v, IsConvex (H - v) → ∃ 𝓣 : Finset ((P → ℝ) × ℝ), (∀ a ∈ 𝓣, IsConvex a.1 ∧ 0 < a.2) ∧
      ∀ {F₀} (κ : Diagonal.Kernel B wide β F₀), IsCell F₀ β → (∀ a ∈ 𝓣, κ.C.EventuallyExchanges a.1 a.2) → ∃ μ₀ > 0, ∀ ζ > 0, ∃ ν > 0, ∀ᶠ t in atTop,
        ∀ (f : ScaledKernel κ t) {J' : Type} [Fintype J'] (z : ∀ i, J' → Deg (S.h i)),
          (∀ k, (∃ j, ∀ i, z i k = S.g i j) ∨ ∃ u, IsAnnihilatorBelowPolarisation B H v u ∧ ∀ i, (z i k).1 = u ∧ ∀ D, IsConvex (D - (2 * d : ℝ) • H) → W true i (D - v) ≤ W false i D) →
          f.Ripens S L W z N o K c θ ζ ν (s * C * (η + a * size)) μ₀ (C' * η) size y := by
  obtain ⟨N, o, c, c0, ripe⟩ := exists_ripe_thickening d least
  refine ⟨N, o, c, c0, fun K long => ?_⟩
  obtain ⟨R, C', far, ripe⟩ := ripe K long
  obtain ⟨N', C, big, range, lattices⟩ := Diagonal.exists_lattices d R (lag K)
  refine ⟨N', C, C' * C, by omega, fun {P} J _ _ _ {X H} cv large δ pδ m η pη => ?_⟩
  have pos : 0 < C * η := mul_pos (four_pos.trans_le big) pη
  filter_upwards [lattices J (X := X) cv large δ pδ m η pη, self_mem_nhdsWithin, nhdsWithin_le_nhds (Hall.Angles.Ordinary.small_mul (6 * d) one_pos),
    nhdsWithin_le_nhds (Hall.Angles.Ordinary.small_mul m (NNReal.coe_pos.2 pos))] with θ ⟨ε, pε, lattices⟩ (pθ : 0 < θ) (small : _ < _) (thin : _ < _)
  lift θ to ℝ≥0 using pθ.le
  refine ⟨ε, pε, fun {I _ B l 𝔅 wide β s a} S spans tiny killers steady one deep => (lattices S spans tiny steady one deep).imp fun U => .imp_right <| .imp_right
    fun lattices A L Γ Z y size quotient => ?_⟩
  obtain ⟨rows, calm⟩ := lattices L (.of_forall quotient)
  obtain ⟨M, each⟩ := rows R (o + K)
  refine ⟨rows, fun killer drop => ?_⟩
  obtain ⟨𝓣, valid, ripe⟩ := ripe (I := I) (B := B) (δ := θ) (ω := (2 * d * M * ·)) cv large M.2 ((continuous_const_mul _).tendsto' _ _ (mul_zero _)) pθ (mod_cast small.le) pos killer drop
  refine ⟨𝓣, valid, fun κ cell trades => (ripe κ cell trades).imp fun μ₀ => .imp_right fun ripe ζ pζ =>
    (ripe ζ pζ).imp fun ν => .imp_right (·.mono fun t ripe f J' _ z sort ι _ x up => ?_)⟩
  have sub (j : Bool) (i O a D) : (L i).lattice (S.g i · |>.1) O (Γ i a) (Z i a) D ≤ (L i).lattice (S.g i · |>.1) O (Γ i a) (cond j (Γ i) (Z i) a) D :=
    by cases j; exacts [le_rfl, iSup_mono fun j => iSup₂_mono fun _ _ => Submodule.map_mono (by cases j; exacts [(L i).mono ((quotient i).1.le a), le_rfl])]
  refine (ripe f (S.limit L) (fun k i => (L i).lattice (S.g i · |>.1) (U + (2 * d : ℝ) • (S.E i).1) (Γ i (d • (convex P).polar _)) (cond k (Γ i) (Z i) (d • (convex P).polar _)))
    x z S.up (fun i D => sub true i _ _ D)
    (fun k => (sort k).imp (fun ⟨j, e⟩ i => by
        simp only [e]; exact ⟨(killers i j).2.2, (killers i j).2.1, fun b D => ((L i).lattice_kills (killers i · |>.1) j).trans (sub b i _ _ D)⟩)
      fun ⟨u, ⟨_, _, F, pos, le⟩, e⟩ => ⟨F, pos, fun i => ⟨le.trans_eq (congrArg (· + F.1) (e i).1.symm), fun b D late => ((e i).2 D late).trans (sub b i _ _ D)⟩⟩)
    (fun k i => by
      obtain ⟨j, e⟩ | ⟨u, slow, e⟩ := sort k
      · rw [e]; exact ⟨(killers i j).1, (cv.add (B.convex (killers i j).2.2)).congr fun _ => by simp [S.eq, add_sub]⟩
      rw [(e i).1]; exact ⟨slow.1, (slow.2.1.add (B.convex (S.E i).2)).congr fun _ => by simp [S.eq, sub_add_eq_add_sub]⟩) (fun j i _ _ _ m => (L i).lattice_raise m)
    fun j F mem => each j F (.of_forall fun i => ?_)).imp fun O => .imp fun r => .imp_right <| .imp_right <| .imp_right fun ripe => ?_
  · obtain rfl | ⟨k, rfl⟩ := mem
    · exact ⟨convex_zero, le_rfl, smul_nonneg (by positivity) (S.up i)⟩
    exact ⟨B.convex (add_mem (B.cone.smul_mem o.cast_nonneg (S.E i).2) ((x k).base i).1), add_nonneg (smul_nonneg o.cast_nonneg (S.up i)) (up k i),
      (add_le_add le_rfl ((x k).base i).2.2).trans (add_smul ..).ge⟩
  filter_upwards [ripe, calm] with i ripe ⟨sizes, b, near, calm⟩ q aside slight
  obtain ⟨μ, least, -, E, R, v, spots, ripe, rest⟩ := ripe aside slight (a := b) (S.plain i).1 ((S.plain i).1.suits
    (large.imp fun c k => ⟨k.1, k.2.trans (smul_le_smul_of_nonneg_left (S.eq i ▸ le_add_of_nonneg_right (S.up i)) k.1.le)⟩) (S.plain i).2 ..)
    (fun j => ⟨calm j, fun n l => ((sizes n l).1 j).imp_right fun k => by grw [k, mul_comm]; exact_mod_cast thin.le⟩) near
  rw [show C' * (Fintype.card (Option ι × Option J') * (μ * (C * η))) = Fintype.card (Option ι × Option J') * (μ * (C' * C * η)) by ring] at spots ripe rest
  refine ⟨μ, least.1, E, R, v, spots, { ripe with ray := fun n l => (ripe.ray n l).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ μ.2) le_rfl) }, rest⟩
  have short := (quotient i).1.size (n + o + 3 * d) (Finset.mem_Icc.2 (by have := NeZero.pos d; omega))
  rw [Nat.cast_add (n + o), Nat.cast_mul, Nat.cast_ofNat] at short
  have := ENNReal.toReal_le_add' ((Gauge.triangle _ _ _ ⊥).trans (add_le_add short le_rfl)) (by simp) fun e => top_unique (e.ge.trans (Gauge.mono_left _ ((quotient i).1.le _)))
  exact sub_le_iff_le_add.2 this

end FormsAsCovers.Summit.Far.Subquotient₃
