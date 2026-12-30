import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.IteratedAveraging.FiltrationSteps
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.IteratedAveraging.SecondCoverEstimates
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SheafSequences.SecondAveraging
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SheafSequences.PairedDoubledCovers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SheafSequences.KernelAdmissibility
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SheafSequences.StripReduction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.SecondHullLinearGaps
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MonomialFiltrations.TorusHypotheses

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Slow
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Diagonal
open Diagonal.LatticeTranslates (spanned_mono)
open Boxes (isConvex_add₂ isConvex_smul isConvex_congr)
open Wide (acting IsLadder worse)
open scoped NNReal ENNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _
local notation "𝐩" => Tests.Space.polar

theorem tendsto_faster {α β γ δ : Type} {F : Filter α} {G : Filter β} {K : Filter δ} (f : α → γ) {g} (k : Tendsto g G K) : Tendsto (Prod.map f g) (F.curry G) (.curry ⊤ K) :=
  fun s m => (eventually_curry_iff (p := (Prod.map f g · ∈ s))).2 (.of_forall fun a => k.eventually (eventually_top.1 (mem_curry_iff.1 m) (f a)))

theorem exists_index {α : Type} [Countable α] {F : Filter α} {p : α → Prop} (k : ∃ᶠ a in F, p a) :
    ∃ (I : Type) (_ : Countable I) (l : Filter I) (_ : l.NeBot) (φ : I → α), Tendsto φ l F ∧ ∀ i, p (φ i) :=
  ⟨Subtype p, inferInstance, _, comap_neBot_iff_frequently.2 (k.mono fun a h => ⟨⟨a, h⟩, rfl⟩), Subtype.val, tendsto_comap, Subtype.prop⟩

section

variable {P I J : Type} [Divisors P] {d n K N r p s : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {B : Diagonal.Base X} {l : Filter I} {S : Diagonal.Scales J B H.1 l} {Q : LatticeQuotientFamily S}
  {m e w : ℝ≥0} {i : I} {x t θ : ℝ} {D γ G g : Deg (S.h i)}

theorem LatticeQuotientFamily.Free.size_le (F : Q.Free n m) (pos : 0 ≤ x) (le : D.1 ≤ x • (S.h i).1) : 𝔤 (Q.Γ i D) ⊥ ≤ ((x + n) ^ d * m).toNNReal := by
  rw [F.eq]; refine (Gauge.mono_left _ ((F.free i).mono ((add_le_add le le_rfl).trans (add_smul x n (S.h i).1).ge))).trans (((F.free i).size (isConvex_smul (S.h i).2 _)).trans_le (ENNReal.ofReal_le_ofReal ?_))
  rw [X.vol_smul (S.h i).2 (by positivity), mul_left_comm]; exact mul_le_mul_of_nonneg_left (F.size i).2 (by positivity)

theorem LatticeQuotientFamily.Free.hull_size (F : Q.Free n m) (large : Diagonal.IsLarge H.1) (lattice : (Q.A i).Lattice (Q.Γ i)) (le : D.1 ≤ N • (S.h i).1) (a : ℝ) :
    𝔤 ((Q.L i).hull (Q.Γ i D) (a • (S.h i).1)) ⊥ ≤ ((|a| + N + 1 + n) ^ d * m).toNNReal :=
  have big := Second.AreFree.polar (S := S) large i
  (Gauge.mono_left _ ((Q.L i).hull_le (big.isBig (S.h i).2 le_rfl) lattice D (a • 𝐩 _) one_pos)).trans ((Gauge.closure_left ..).trans_le (((Q.L i).gauge_bot _).trans (F.size_le (by positivity)
    ((add_le_add (add_le_add (smul_le_smul_of_nonneg_right (le_abs_self a) big.nonneg) le) (le_refl ((1 : ℝ) • (S.h i).1))).trans_eq (by module)))))

theorem foot_mem (nonneg : ∀ E ∈ B.cone, 0 ≤ E) (large : Diagonal.IsLarge H.1) (mem : γ ∈ based K S i) (o : ℕ) (narrow : θ ∈ Set.Ioc 0 1) (le : o + K + 3 * d ≤ N) :
    behind o γ + (3 * d : ℝ) • 𝐩 (S.h i) - θ • 𝐩 (S.h i) ∈ window S N i := by
  have k := behind_mem nonneg large.nonneg mem o; have one : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (NeZero.pos d); rify at le
  rw [add_sub_assoc, ← sub_smul (3 * d : ℝ) θ (𝐩 (S.h i))]
  exact ⟨by simpa using ahead_more (x := 0) (y := 3 * d - θ) (N := N) k.1 le_rfl (by linarith [narrow.2]) (by push_cast; linarith [narrow.1]),
    (add_le_add k.2 (le_refl ((3 * d - θ) • (S.h i).1))).trans (le_of_eq_of_le (b := (o + K + 3 * d - θ) • (S.h i).1) (by module)
      (((smul_le_smul_of_nonneg_right (by linarith [narrow.1]) (Second.AreFree.polar (S := S) large i).nonneg)).trans (Nat.cast_smul_eq_nsmul ..).le))⟩

variable {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)} {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {f : Subquotient₃.ScaledKernel κ t}

set_option maxHeartbeats 800000 in
theorem First.exists_always (F : First i Q f) [Boxes.Faithful (Q.L i)] {T} {Φ N : ℕ → (Q.A i).Sub} (scalars : Wide.AreScalars T g) (short : (r • g).1 ≤ G.1)
    (lies : ∀ x ∈ Subring.closure T, First.Agreed i Q f x) (ladder : IsLadder (acting _) T ((p + 1) * r) Φ N) (up : Wide.Raises (acting _) T N) (inside : ∀ j, Φ j ≤ Q.Γ i (F.foot θ s γ))
    (low : Q.Z i (F.foot θ s γ) ≤ Φ 0 ⊓ N 0) (last : N ((p + 1) * r) ≤ Q.Z i (F.foot θ s γ + G)) (large : 𝔤 (Q.Γ i (F.foot θ s γ)) (Φ 0) ≤ ↑(F.y / 2)) {M : ℝ≥0}
    (size : 𝔤 ((Q.L i).hull (Q.Γ i (F.foot θ s γ)) (θ • (S.h i).1)) ⊥ ≤ M) (K c m e w) : ∃ j ≤ p * r, ∃ Z, letI Y (a) := F.rung θ s (Φ (j + a)); letI R (a) := F.rung θ s (N (j + a))
      Z ≤ Y ∧ (∀ V ∈ [Y, Z], IsLadder (acting _) T r V R) ∧ Wide.Raises (acting _) T R ∧ (F.Serves s K c m e w → F.IsCorner θ s K c m e γ G → M + m < (p + 1 : ℕ) * w →
        𝔤 ((Q.L i).hull (Φ (j + r)) (θ • (S.h i).1)) ((Q.L i).hull (Φ j) (θ • (S.h i).1)) ≤ ↑(M + m) * ((p + 1 : ℕ) : ℝ≥0∞)⁻¹ ∧
          F.AreHullFiltrations θ s K c m e w γ r Y Z fun _ => F.rung θ s (Q.Z i (F.foot θ s γ + G))) := by
  by_cases k : F.Serves s K c m e w ∧ F.IsCorner θ s K c m e γ G ∧ M + m < (p + 1 : ℕ) * w
  · obtain ⟨j, le, flat, Z, a, b, raises, main⟩ := First.exists_ladders k.1 k.2.1 scalars short lies ladder up ((add_le_add size le_rfl).trans_lt (mod_cast k.2.2)) inside low last large
    exact ⟨j, by rwa [Nat.succ_mul, add_le_add_iff_right] at le, Z, main.le.1, List.forall_mem_cons.2 ⟨a, List.forall_mem_singleton.2 b⟩, raises, fun _ _ _ =>
      ⟨(ENNReal.le_div_iff_mul_le (by simp) (by simp)).2 ((mul_comm ..).trans_le (flat.trans (add_le_add size le_rfl))), main⟩⟩
  have step {U V W x} (o : x ∈ T) := First.filtration_level_map_le_sup (F := F) (θ := θ) (s := s) (U := U) (V := V) (W := W) (scalars.le o).1 (lies x (Subring.subset_closure o))
  have first : IsLadder (acting _) T r (fun a => F.rung θ s (Φ (0 + a))) fun a => F.rung θ s (N (0 + a)) :=
    ⟨fun _ _ l => First.monotone_filtration_level (ladder.mono (by omega)), fun a _ l o => step o (ladder.step (k := 0 + a) (by rw [Nat.succ_mul]; omega) o)⟩
  exact ⟨0, bot_le, _, le_rfl, List.forall_mem_cons.2 ⟨first, List.forall_mem_singleton.2 first⟩, fun a x o => (step o ((up (0 + a) x o).trans (sup_idem _).ge)).trans (sup_idem _).le,
    fun a b c => (k ⟨a, b, c⟩).elim⟩

end

variable {G : Main.Given} {C : Main.Choices G} {P P₀ α ι : Type} [Divisors P] [Divisors P₀] [Nonempty P₀] [Fintype α] [Fintype ι] [DecidableEq ι] {d d₀ : ℕ} [NeZero d] [NeZero d₀]
  {X : Summit.Model P d} (X₀ : Summit.Model P₀ d₀) (turn : (α → Cover.Model.Special G.n) → P → P) (w : Fibres.FactorWithLines C.pr C.total X)

variable {X₀ turn} in
omit [Nonempty P₀] [DecidableEq ι] [NeZero d₀] in
theorem agreed {c V t x} {R : Seeded C.o ι C.𝓖 X X₀ turn c} (T : R.Thin V) (p : 0 < t) {A : Diagonal.Native X} (L : A.Limit) (m : x ∈ Double.smallRing R.ready.B.toFibration) :
    Wide.Over ((T.flowed p).scene L.host) (L.w (mk₃ fun _ => X.self.fn x)) (acting (Second.native (T.flowed p) L.host) x) := by
  have eq : termwise X (X.self.fn x) = mk₃ fun _ => X.self.fn x := RingHom.eqOn_set_closure (f := (termwise X).toRingHom.comp X.self.fn)
    (g := mk₃.comp ((Pi.constRingHom _ _).comp X.self.fn)) (Set.forall_mem_image.2 fun a _ => Double.termwise_fixed a) m
  exact eq ▸ Double.over_limit T p L m

set_option maxHeartbeats 1600000 in
theorem exists_twice (U : Far.Line.Widths ι d₀ d) {k₂} (short : 3 * Wide.radius U.z + d₀ + 6 ≤ U.N ∧ k₂ ≤ U.N) : ∃ (N₀ o : ℕ) (c₀ : ℝ), 0 ≤ c₀ ∧ ∀ K₁, ∀ᶠ K in atTop,
    ∃ (N t : ℕ) (C₀ m : ℝ≥0), (0 < N ∧ 1 ≤ C₀ ∧ 0 < m) ∧ ∀ᶠ K₀ : ℝ in atTop, ∀ {J κ : Type} [Fintype J] [Fintype κ] {R : Seeded C.o ι C.𝓖 X X₀ turn fun p => (C.pr (w.σ p)).det} {H₀ H}
    {L : Far.Line.Levels R.along.lines H₀ H} {Z W β k M} {g : J → _} {h : Short.IsApt R.toFooted H.1 Z W ∅ N β g} {E : Short.Sequence X H.1 Z W ∅ K₀} {T₀ plain}
    (x : Angles (Long.scalesAt h E tendsto_id T₀ plain) R.along.toLined H₀ κ (U.N + d₀ + 1) U.N K₁) (q : ∀ i, R.along.lines.Fits H₀ (E.h i))
    {L₀ : ℕ → Far.Line.Levels R.along.lines H₀ H} {v : ℕ → (Deg H → ℝ) → ℝ} {n : ℕ} {a A : ℝ}, IsEighthOfPolarisation R.map.base H R.along.toLined (L.fits.mid L.h) → Diagonal.IsLarge (L.fits.mid L.h).1 →
    H.1 ∘ R.along.lines.zero ∘ R.along.fst ≤ H → (∀ i, Transport.AreSmall X.self (insert ((4 ^ E.n i : ℝ) • W) ∅) (𝐩 (E.h i))) → 1 ≤ M → 0 ≤ a → 0 ≤ A →
    (∀ a₀ > 0, ∃ a ∈ Set.Ioc 0 a₀, ∃ j, ∀ {I : Type} {l} {φ : I → ℕ} (lim : Tendsto φ l atTop), (∀ i, j ≤ φ i) → Nonempty (Long.ApproximateTestSequence h E lim k M a)) →
    (∀ i, L.fits.mid (L₀ i).h = L.fits.mid L.h + x.A i) → (∀ i, 0 ≤ (x.A i).1) →
    (∀ θ ∈ Set.Ioc (0 : ℝ) 1, ∀ c : ℕ, ∃ stepSystem : Long.StepParameters E,
      stepSystem.AdmitLadders R (fun i => {u | ∃ j ≤ U.N, u = (j : ℝ) • (x.A i).1 ∘ R.along.fst ∨ u = (x.b i).1 ∘ R.along.fst - (j : ℝ) • (x.A i).1 ∘ R.along.fst}) ∧
      ∀ g ⦃I : Type⦄ [Countable I] ⦃l⦄ ⦃ψ : I → ℕ × ℕ⦄ (F : Long.Feet R stepSystem l ψ (x.γ g)) (y : F.Rungs), F.θ = θ →
      (∀ i, (F.foot i).1 + (F.u + 1 : ℝ) • (E.h (ψ i).2).1 ≤ (c : ℝ) • (E.h (ψ i).2).1) → HasCornerTestBound R U k₂ L n l y.M (fun i => F.rung i (F.Φ i 0)) (y.sub · 0)
      (fun i => y.kernel ((x.b (ψ i).2).1 ∘ R.along.fst) i) (fun i => L₀ (ψ i).2) (fun i => v (ψ i).2) a A) →
    ∀ e > (0 : ℝ≥0), ∃ᶠ i in atTop, ∃ (T : _) (𝒱 : FormsAsCovers.Bound.Flat.Values) (B : Line.SecMod 𝒱.R X (E.h i)) (s u : ℝ), ∃ μ > (0 : ℝ≥0), Long.IsTrue E k M e T ∧
      Subquotient₃.IsNearlyRegularOnWindow B (h.killer E i) (K + d + 1) (μ * e : ℝ≥0) s (fun _ => μ * m) ∧ Subquotient₃.HasApproximateTest B T o N₀ c₀ (μ * e : ℝ≥0) u ∧ |u - μ * Long.Covers.value E T t| ≤ μ * e ∧
      ∀ g {𝒰 : Ultrafilter (X.self.flat.Fn → X.self.Fn)} (F : Line.Power 𝒱.R 𝒰) ⦃Q y⦄ ⦃z : ℝ≥0⦄, (L₀ i).IsRounded U.z n (((B.rows (q i) (x.off g i)).free (L₀ i).fits (U.z.period n)).map F.J) y z Q →
        v i Q.obj.chi ≤ a * (C₀ * (μ * m) : ℝ≥0) + A * (μ * e + C₀ * (μ * m) / 2 ^ n + U.z.L * z : ℝ≥0) := by
  classical
  have := Divisors.nonempty P
  obtain ⟨⟨N₀, o₂, c₀, c0, second⟩, o, first⟩ := And.intro (exists_secondBlur X₀ turn w U short) (exists_corners d (d₀ + d + 2))
  obtain ⟨k₁, first⟩ := first.exists; obtain ⟨k₃, ⟨first, second⟩, high⟩ := ((first.and second).and (eventually_ge_atTop d₀)).exists
  refine ⟨N₀, o₂, c₀, c0, fun K₁ => (second K₁).mono ?_⟩; rintro K ⟨wide, N₂, N₁, C₀, pN, one, second⟩
  obtain ⟨K', N, C₁, far, first⟩ := first N₂ (o₂ + (K + d + 1)) N₁
  obtain ⟨size, -, covers⟩ := Long.exists_covers (X := X) (N := PartialClassEmbedding.more d (Diagonal.PartialClassEmbedding.Test.next d N) + N) (d + 3 + k₁)
  obtain ⟨m, em⟩ : ∃ m, 2 * (1 + size) + 4 = m := ⟨_, rfl⟩
  refine ⟨N + N₂, d + 3 + k₁ + (3 * d + (d + 2 + k₃) + o), C₀, m, ⟨by omega, one, em ▸ by positivity⟩, covers.mono ?_⟩
  intro K₀ covers J κ _ _ R H₀ H L Z W β k M g h E T₀ plain x q L₀ v n a A div_eight_mem_Icc broad least small M1 a0 A0 tested ray effective paid e pe
  obtain ⟨⟨C₂, second⟩, A₁, pA, first⟩ := And.intro (second J κ) (first J (κ × Option (Fin (U.N + 1))) (X := X) h.large)
  have nonneg (D) (m : D ∈ R.map.base.cone) := (R.mem_cone.1 m).2
  obtain ⟨z, pz, tiny⟩ := exists_pos_mul_lt (lt_min pe one_pos) (C₂ * (1 + m) + (1 + C₁ * (1 + size)))
  obtain ⟨total, unit⟩ := le_min_iff.1 tiny.le; have z1 : z ≤ 1 := (le_mul_of_one_le_left' (le_add_left le_self_add)).trans unit
  obtain ⟨η, pη, less⟩ := exists_pos_mul_lt pz ((A₁ + 1) * (Double.cost d N 2 + 3))
  obtain ⟨η', eη⟩ : ∃ η', Double.cost d N 2 * η + 3 * η = η' := ⟨_, rfl⟩
  replace less : A₁ * η' + η' < z := lt_of_eq_of_lt (by rw [← eη]; ring) less
  have pη' : 0 < η' := eη ▸ by positivity
  obtain ⟨m₀, δ, pδ, ε, pε, ⟨c⟩⟩ := covers E (fun i => ⟨Second.AreFree.polar (S := Long.scalesAt h E tendsto_id T₀ plain) h.large i, small i⟩) η pη
  obtain ⟨θ', ⟨θ, pθ, ε₁, p₁, first⟩, narrow⟩ := ((first δ pδ ((2 : ℕ) * m₀) η' pη' ((le_self_add.trans_lt less).trans_le z1)).and (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨b, pb, j₀, tested⟩ := tested z pz
  have fine : b / M ≤ z := (div_le_self pb.1.le M1).trans pb.2; have deep : b / M ∈ Set.Ioc 0 1 := ⟨div_pos pb.1 (one_pos.trans_le M1), fine.trans z1⟩
  obtain ⟨stepSystem, borne, paid⟩ := paid θ' narrow (N + (d + 3 + k₁) + 1)
  obtain ⟨reach, borne'⟩ := (borne.mono fun n k => k (3 * (n + 1))).choice
  let top (p : ℕ × ℕ) : Deg (E.h p.2) := ((p.1 + 1) * stepSystem.r p) • stepSystem.g p
  let long (p : ℕ × ℕ) : Deg (E.h p.2) := stepSystem.long p + (top p + top p)
  let twist (r : Option (Fin (U.N + 1))) (i) : Deg (E.h i) := (q i).up (r.elim (x.b i) fun j => (j.1 : ℝ) • x.A i)
  obtain ⟨I, _, l, _, ψ, late, good⟩ := exists_index (F := atTop.curry atTop) (p := fun p => j₀ + stepSystem.least p.1 ≤ p.2 ∧ Wide.AreScalars (stepSystem.T p) (stepSystem.g p) ∧ stepSystem.T p ⊆ Double.smallRing R.ready.B.toFibration ∧
      (0 ≤ (stepSystem.long p).1 ∧ (long p).1 ≤ (reach p.1 : ℝ) • (E.h p.2).1) ∧ Long.Bears ε E p.2 (top p) ∧ Long.Bears ε E p.2 (long p + top p) ∧
      ∀ j : Fin (U.N + 1), ∀ u ∈ [twist j p.2, twist none p.2 - twist j p.2], Long.Bears ε E p.2 (u + top p)) <| (frequently_curry_iff _).2 <| (borne.and borne').frequently.mono fun n ⟨one, three⟩ =>
    ((((one (n + 1)).choose_spec ε pε).and (three ε pε)).and (eventually_ge_atTop (j₀ + stepSystem.least n))).frequently.mono fun i ⟨⟨one, _, _, le, three⟩, late⟩ => by
      have bears : Long.Bears ε E i (top (n, i)) := zero_add (top (n, i)) ▸ one.2.2.2 0 (.inl rfl)
      have eq : stepSystem.long (n, i) + (3 * (n + 1) * stepSystem.r (n, i)) • stepSystem.g (n, i) = long (n, i) + top (n, i) := by simp only [long, top]; module
      exact ⟨late, one.1, one.2.1, ⟨le.1, (le_add_of_nonneg_right bears.nonneg).trans ((congrArg Subtype.val eq).ge.trans (le_sub_iff_add_le.1 le.2))⟩, bears, eq ▸ three _ (.inr (.inl rfl)),
        fun j u m => one.2.2.2 u (.inr (.inr ⟨j, j.is_le, (List.mem_pair.1 m).imp (congrArg Subtype.val) (congrArg Subtype.val)⟩))⟩
  choose after scalars ring range bears bears' bears'' using good
  have lim : Tendsto (fun i => (ψ i).2) l atTop := tendsto_atTop.2 fun k => late.eventually (p := (k ≤ ·.2)) (eventually_curry_iff.2 (.of_forall fun _ => eventually_ge_atTop k))
  have levels : Tendsto (fun i => (ψ i).1 + 1) l atTop := tendsto_atTop.2 fun k => late.eventually (p := (k ≤ ·.1 + 1))
    (eventually_curry_iff.2 ((eventually_ge_atTop k).mono fun _ l => .of_forall fun _ => le_add_right l))
  obtain ⟨T⟩ := tested lim (le_self_add.trans <| after ·)
  let s := d + 2 + k₃; let S := T.scales.forwardShiftedScales (3 * d + s + o)
  let off (g i) : Deg (S.h i) := x.off g (ψ i).2
  let γ (p : κ × Option (Fin (U.N + 1))) (i) : Deg (S.h i) := behind o₂ (off p.1 i - (8 * x.u p.1 : ℝ) • fibre S i + show Deg (S.h i) from twist p.2 (ψ i).2)
  have base (g i) : (off g i - (8 * x.u g : ℝ) • fibre S i).1 = x.γ g (ψ i).2 := show (x.off g (ψ i).2).1 - (8 * x.u g : ℝ) • (8⁻¹ : ℝ) • H.1 = _ by rw [x.eq]; module
  have val (g r i) : (γ (g, r) i).1 = (o₂ : ℝ) • (S.E i).1 + (x.γ g (ψ i).2 + (twist r (ψ i).2).1) := (val_behind ..).trans
    (congrArg (fun D => (o₂ : ℝ) • (S.E i).1 + (D + (twist r (ψ i).2).1)) (base g i))
  have inside (p i) : γ p i ∈ based (o₂ + (K + d + 1)) S i := behind_based (K := K₁) ((congrArg (fun D => D + (twist p.2 (ψ i).2).1 ∈ _ ∧ _ - (D + (twist p.2 (ψ i).2).1) ∈ _) (base p.1 i)).mpr
    (x.mem p.1 (ψ i).2 _ (p.2.rec (.inl rfl) fun j => .inr ⟨j, j.is_le, rfl⟩))) o₂.cast_nonneg (by norm_cast; omega)
  have feet (i g) := foot_mem (N := N) nonneg h.large (behind_based (x := 3 * d + s) (N := K') (inside (g, some 0) i) (by positivity) (by norm_cast; omega)) o narrow (by omega)
  have shift : d + 3 + k₁ ∈ Set.Icc 2 (d + 3 + k₁) := ⟨by omega, le_rfl⟩
  choose ξ scalar Φ ladder raises full low last large using fun i => c.exists_first shift (scalars i) (bears i) pη.ne' (feet i · |>.1) le_add_self
  let Q := c.doubledCoverFamily T (3 * d + s + o) (d + 3 + k₁) (top <| ψ ·) ξ
  have free : Q.Free _ _ := c.free T _ _ _ _ shift.1; have faithful := free.faithful; have up (i) := (Second.AreFree.polar (S := S) h.large i).nonneg
  have hosts : Q.AreVeryRegular _ N _ _ _ _ := c.doubledCoverFamily_estimate T _ ⟨le_add_left (by simp), le_rfl⟩ bears scalar pδ le_self_add
  have lattice (i) : (Q.A i).Lattice (Q.Γ i) ∧ (Q.A i).Lattice (Q.Z i) := let ⟨_, a, b⟩ := (hosts.1 i).tame; ⟨a.1, b.1⟩
  have positive (i) : 0 ≤ (long (ψ i)).1 := add_nonneg (range i).1 (add_nonneg (bears i).nonneg (bears i).nonneg)
  obtain ⟨cell, near, -, suited⟩ := T.exists_suited deep p₁
  obtain ⟨𝓣, valid, first⟩ := first T.scales ((suited K' (by omega) _ (by omega)).mono (by omega) le_self_add le_rfl) nonneg Q (size := 1 + size)
    ⟨fun i => quotient_worse (hosts.1 i) (up i) le_rfl le_rfl (le_self_add.trans eη.le) (add_le_add ((le_mul_of_one_le_left' (by simp)).trans
      ((le_add_self.trans eη.le).trans (le_add_self.trans (less.le.trans z1)))) le_rfl), hosts.2,
      fun j i => (hosts.3 j i).imp fun _ => .imp fun _ => .imp_right (tame_worse · (up i) le_rfl le_rfl (le_self_add.trans eη.le))⟩ free le_self_add
    fun i => ⟨(exists_lifting _).choose_spec.2, isTwice_along⟩
  obtain ⟨thin, trades⟩ := R.exists_thin near 𝓣 valid
  obtain ⟨t, t0, first⟩ := ((eventually_gt_atTop (0 : ℚ)).and ((tendsto_ratCast_atTop_iff.2 tendsto_id).eventually (first thin.kernel (R.ready.isCell cell) trades))).exists
  have sound {H : (convex P).Convex} (a : IsLarge H.1) (b : H.1 ∘ R.along.lines.zero ∘ R.along.fst ≤ H) : Second.IsSound (d₀ + d + 2 : ℕ) (thin.flowed t0) H := by
    push_cast; exact thin.isSound (H := H) _ (Rat.cast_pos.2 t0) a b
  obtain ⟨μ, pμ, ω, pω, m₂, δ₂, p₂, first⟩ := first (thin.flowed t0) (sound h.large least) (sound (Second.large_smul (by simp) h.large) (smul_le_smul_of_nonneg_left least (by simp : (0 : ℝ) ≤ 8⁻¹)))
    γ (long <| ψ ·) (fun i => ((N + reach (ψ i).1 + (d + 3 + k₁ : ℕ) : ℝ) ^ d * ((2 : ℕ) * m₀ : ℝ≥0)).toNNReal) inside
    ((tendsto_faster (fun n => ((N + reach n + (d + 3 + k₁ : ℕ) : ℝ) ^ d * ((2 : ℕ) * m₀ : ℝ≥0)).toNNReal) (h.deep E)).comp late)
    (.of_forall fun i => ⟨positive i, free.size_le (by positivity) ((add_le_add le_rfl (range i).2).trans (add_smul ..).ge),
      fun b k => worse (c.lasts_repeated shift (scalar i) (bears i) (bears' i) (positive i) k le_add_self) (le_add_self.trans eη.le)⟩)
  obtain ⟨I₂, _, l₂, _, φ, lim₂, good⟩ := exists_index first
  choose F fields feeds μ' mass y isLate value using good
  obtain ⟨ε₂, p₃, second⟩ := second div_eight_mem_Icc broad δ₂ p₂ m₂ (μ * (A₁ * η')) (by positivity)
  obtain ⟨cell₂, near₂, suited₂, -⟩ := (T.comp lim₂).exists_suited deep p₃
  have error : A₁ * η' ≤ z := le_self_add.trans less.le
  have part : C₂ * z ≤ (C₂ * (1 + m) + (1 + C₁ * (1 + size))) * z := mul_le_mul_left (le_add_right (le_mul_of_one_le_right' le_self_add)) z
  refine (lim.comp lim₂).frequently ((second (size := μ * (2 * (1 + size) + 4)) (n := n) (a := a) (A := A) (L₀ := fun i => L₀ (ψ (φ i)).2) (v := fun i => v (ψ (φ i)).2)
    (again lim₂ F s y)
    ⟨x.u, fun g i => x.γ g (ψ (φ i)).2, fun i => x.A (ψ (φ i)).2, fun i => x.b (ψ (φ i)).2, fun g i => x.off g (ψ (φ i)).2, x.range, fun g _ => x.eq g _, fun _ => x.le _, fun g _ => x.mem g _⟩
    (fun _ => q _) near₂ (suited₂.mono pN le_add_self le_rfl) (iterated_family_estimates lim₂ isLate) (by grw [mul_left_comm, error, part, unit]; exact mul_le_mul_right (le_add_left (by simp)) μ)
    (fun _ => ray _) fun c₂ O y₂ eN eb margin bound cost allow stand g => ?_).frequently.mono ?_)
  swap
  · rintro i ⟨𝒱, B, l, u, ν, pν, ripe, scores, score, pays⟩
    have a₁ : ν * (C₂ * (μ * (A₁ * η'))) ≤ ν * μ' i * e := by grw [mul_left_comm C₂, error, part, total, (mass i).1, mul_assoc]
    have a₂ : ν * (μ * (2 * (1 + size) + 4)) ≤ ν * μ' i * m := by grw [em, (mass i).1, mul_assoc]
    refine ⟨T.T (φ i), 𝒱, B, l, u, ν * μ' i, mul_pos pν (pμ.trans_le (mass i).1), ⟨T.plain _, fun k => (T.near _ k).trans (mul_le_mul_of_nonneg_right
      (pb.2.trans (NNReal.coe_le_coe.2 ((le_mul_of_one_le_left' (le_add_left le_self_add)).trans total))) (Transport.size_nonneg ..))⟩,
      { ripe.mono (NNReal.coe_le_coe.2 a₁) with ray := fun n k => (ripe.ray n k).trans (add_le_add (NNReal.coe_le_coe.2 a₂) (NNReal.coe_le_coe.2 a₁)) },
      fun _ _ a b thick y k => scores a b thick y ((NNReal.coe_le_coe.2 a₁).trans k), ?_, fun g _ F _ _ _ round => (pays g F round).trans (by gcongr)⟩
    rw [← c.mul_doubledCoverFamily_eq_value T _ _ (top <| ψ ·) ξ]; have m0 := (mass i).1
    grw [abs_sub_le _ (ν * y i), score, NNReal.coe_mul ν, mul_assoc (ν : ℝ), ← mul_sub, abs_mul, NNReal.abs_eq, value i, fine, error, show (A₁ * η' : ℝ) ≤ z from error, em, m0, ← total]
    push_cast; exact le_of_eq (by ring)
  subst eN
  have foot (i) : (F i).foot θ' s (γ (g, some 0) (φ i)) = behind o (behind (3 * d + s) (γ (g, some 0) (φ i))) + (3 * d : ℝ) • 𝐩 _ - θ' • 𝐩 _ := congrArg (fun o : ℕ => behind o _ + _ - _) (fields i).1
  have rest (i) : 0 ≤ (stepSystem.long (ψ i)).1 + (2 * θ') • (S.h i).1 := add_nonneg (range i).1 (smul_nonneg (mul_pos two_pos narrow.1).le (up i))
  choose j early Y sub both rises ladders using fun i => (F i).exists_always (θ := θ') (s := s) (γ := γ (g, some 0) (φ i)) (G := long (ψ (φ i)) + (2 * θ') • 𝐩 _) (scalars (φ i))
    ((nsmul_le_nsmul_left (scalars (φ i)).nonneg (Nat.le_mul_of_pos_left _ (ψ (φ i)).1.succ_pos)).trans ((le_add_of_nonneg_right (add_nonneg (bears (φ i)).nonneg (rest (φ i)))).trans_eq
      (show (top (ψ (φ i))).1 + _ = _ + ((top (ψ (φ i))).1 + (top (ψ (φ i))).1) + (2 * θ') • (S.h (φ i)).1 by abel)))
    (fun z m => agreed thin t0 (Q.L (φ i)) (Subring.closure_le.2 (ring (φ i)) m)) (ladder (φ i) g) (raises (φ i) g) (by rw [foot]; exact (full (φ i) g · |>.2)) (by rw [foot]; exact low (φ i) g)
    (by rw [foot]; exact (last (φ i) g).trans ((lattice (φ i)).2.mono (add_le_add le_rfl ((le_add_of_nonneg_left (rest (φ i))).trans_eq (add_right_comm ..)))))
    (by rw [foot]; exact worse (large (φ i) g) (by grw [← (fields i).2.2.2.1, ← eη, ← le_add_self (a := 3 * η), le_div_iff₀' two_pos]; gcongr; norm_num))
    (by rw [foot]; exact free.hull_size h.large (lattice (φ i)).1 (feet (φ i) g).2 θ' : _ ≤ ENNReal.ofNNReal ((|θ'| + N + 1 + (d + 3 + k₁ : ℕ)) ^ d * ((2 : ℕ) * m₀ : ℝ≥0)).toNNReal)
    (o₂ + (K + d + 1) + c₂.N + 1) c₂ m₂ (C₀ * (μ * (A₁ * η'))) ω
  have more : μ * (A₁ * η') ≤ C₀ * (μ * (A₁ * η')) := le_mul_of_one_le_left' one
  have liftingCondition {i} (k : c₂.Allow X (eighth H) (S.h (φ i)) y₂) := (feeds i (g, some 0)).2 rfl (le_add_self.trans k.far) margin.2 ⟨more, (le_mul_of_one_le_left' (le_add_left (by simp))).trans cost⟩ bound
  replace ladders := ((allow.and stand).and (((tendsto_natCast_atTop_atTop.comp (levels.comp lim₂)).atTop_mul_const pω).eventually_gt_atTop _)).mono fun i k =>
    have mem := window_of (lim := lim₂) nonneg h.large.nonneg (inside (g, some 0) (φ i))
    ladders i (liftingCondition k.1.1).1 ((liftingCondition k.1.1).2 fun j => j.rec (k.1.2 false mem.1 mem.2).1 (k.1.2 true mem.1 mem.2).1) k.2
  let a₁ : ℝ := o + θ + (3 * d + lead d s : ℕ) / 8
  have deg (i) : (F i).deg (3 * d + lead d s) = (t : ℝ) • a₁ • H.1 := by rw [First.deg, (fields i).1, (fields i).2.2.1]; rfl
  replace high : d₀ + d + 2 ≤ a₁ := le_add_of_nonneg_of_le (add_nonneg o.cast_nonneg pθ.le) ((le_div_iff₀ (by simp)).2 (by norm_cast; dsimp only [lead, s]; omega))
  have zero (i) : (twist (some 0) i).1 = 0 := by simp [twist]
  simp only [First.rung, deg, foot] at sub both rises ladders
  have window := feet
  let feet : Long.Feet R stepSystem l₂ (ψ <| φ ·) (x.γ g) := {
    late := late.comp lim₂, scalars := (scalars <| φ ·), b := o + (3 * d + s) + o₂, c, shift, L := (Q.L <| φ ·), faithful := (faithful <| φ ·), θ := θ', narrow, A i := top (ψ (φ i)), x := (ξ <| φ ·), j
    least i := le_add_self.trans (after (φ i)), base i := by simpa using (x.mem g i _ (.inr ⟨0, Nat.zero_le _, rfl⟩)).1
    relations i := ⟨(lattice (φ i)).2, (hosts.1 (φ i)).le, ⟨(4 ^ E.n (ψ (φ i)).2 : ℝ) • W, 1,
      (Short.dominates_smul h.thin.2 (by positivity)).mono (h.nef.congr fun _ => by simp [E.eq])⟩, rfl, c.kills_repeated shift (scalar (φ i)) (bears (φ i)).nonneg rfl⟩
    foot i := behind o (behind (3 * d + s) (γ (g, some 0) (φ i))) + (3 * d : ℝ) • 𝐩 _ - θ' • 𝐩 _
    val i := by
      change (behind (S := S) o _).1 + (3 * d : ℝ) • (S.h (φ i)).1 - θ' • (S.h (φ i)).1 = ((o + (3 * d + s) + o₂ : ℕ) : ℝ) • (S.E (φ i)).1 + _ + (3 * d - θ') • (S.h (φ i)).1
      rw [val_behind, val_behind, val, zero]; module
    twist i := ⟨rfl, scalar _, early i⟩, Φ i r := Φ (φ i) g (j i + r), mono i _ _ l := (ladder (φ i) g).mono (add_le_add le_rfl l), inside i _ := full (φ i) g _
    bounded r := ⟨_, fun i => free.hull_size h.large (lattice (φ i)).1 (feet (φ i) g).2 r⟩
    flat := (Second.TendsToZero.mul (ENNReal.tendsto_inv_nat_nhds_zero.comp (levels.comp lim₂)) _ ENNReal.coe_ne_top).of_le (ladders.mono fun _ => And.left)
    T := thin, pos := t0, a := a₁, high }
  let rungs : feet.Rungs := ⟨(again lim₂ F s y).L, fun i => .of (Second.exists_limit (feet.native i)).choose_spec.2.1, fun i => (Second.exists_limit (feet.native i)).choose_spec.1,
    Y, fun i r => sub i r, both, rises, c₂.δ / 2, half_pos margin.1⟩
  replace paid := paid g feet rungs rfl fun i => (add_le_add (window (φ i) g).2 (le_refl (((d + 3 + k₁ : ℕ) + 1 : ℝ) • (S.h (φ i)).1))).trans_eq
    (show N • (S.h (φ i)).1 + _ = ((N + (d + 3 + k₁) + 1 : ℕ) : ℝ) • (S.h (φ i)).1 by module)
  have roots : Wide.Roots (l := l₂) (V := (feet.Φ · 0)) feet.L (thin.flowed t0) H.1 fun i => (S.E (φ i)).1 := ⟨Supply.exchange_hypotheses thin t0, H.2, h.large, fun i => (S.E (φ i)).2,
    fun D m _ p => (S.deep.comp lim₂).eventually (R.map.base.eventually_le ⟨D, m⟩ p), fun r => (feet.bounded r).imp fun _ k => .of_forall fun i =>
      (Gauge.mono_left _ (((feet.L i).hull_mono (feet.inside i 0).2).trans (spanned_mono (congrArg (r • ·) (S.eq (φ i))).ge))).trans (k i)⟩
  have rows := roots.exists_rows (α := a₁) rungs.M (along T.scales lim₂) rfl ((le_add_of_nonneg_left (add_nonneg d₀.cast_nonneg d.cast_nonneg)).trans high) narrow
  rw [show Wide.Roots.hull (α := a₁) (θ := θ') (V := (feet.Φ · 0)) (H := H.1) (E := fun i => (S.E (φ i)).1) (M := feet.L) (f := thin.flowed t0) rungs.M =
    fun i => (rungs.M i).hull (feet.rung i (feet.Φ i 0)) from funext fun i => congrArg (fun D => (rungs.M i).hull
      (Second.cover (thin.flowed t0) (feet.L i).host ((t : ℝ) • a₁ • H.1) ((feet.L i).hull (feet.Φ i 0) (θ' • D)))) (S.eq (φ i)).symm] at rows
  refine ⟨fun i => feet.rung i (feet.Φ i 0), (Y · 0), fun i => rungs.kernel ((x.b (ψ (φ i)).2).1 ∘ R.along.fst) i,
    fun i => cornerTop θ' lim₂ F s y i c₂ O (γ (g, some 0) (φ i)) (γ (g, none) (φ i)), ?_, ?_, ?_⟩
  · exact paid
  · exact rows
  filter_upwards [allow, stand, ladders] with i allow stand ladders
  have minor : ω ≤ C₀ * (μ * (A₁ * η')) := (le_mul_of_one_le_left' (by simp)).trans (le_self_add.trans (liftingCondition allow).1.error.1)
  refine ⟨isTop_dom_along nonneg h.large.nonneg stand allow (inside _ _) ladders.2 cost minor, ?_⟩
  rintro _ _ _ τ ϑ z _ f p gauges loss τ0 between _ ⟨r, le, rfl⟩ n few V full large K₂ under
  obtain ⟨r, rfl⟩ : ∃ j : Fin (U.N + 1), j = r := ⟨⟨r, Nat.lt_succ_of_le le⟩, rfl⟩
  refine (congrArg₂ (fun a b => Estimated H ϑ f p z ((again lim₂ F s y).W O · i) a b n (((again lim₂ F s y).L i).hull (feet.rung i (feet.Φ i 0)) 0) V K₂)
    (val g r (φ i)) (val g none (φ i))).mp fun D mem D' => ?_
  have gap (a b) : γ (g, a) (φ i) - γ (g, b) (φ i) = twist a (ψ (φ i)).2 - twist b (ψ (φ i)).2 := Subtype.ext (by simp only [Submodule.coe_sub, val]; abel)
  have start (a) : γ (g, a) (φ i) - γ (g, some 0) (φ i) = twist a (ψ (φ i)).2 := (gap ..).trans (sub_eq_self.2 (Subtype.ext (zero _)))
  have order : ∀ u ∈ [twist r (ψ (φ i)).2, twist none (ψ (φ i)).2 - twist r (ψ (φ i)).2], 0 ≤ u.1 := List.forall_mem_cons.2
    ⟨fun _ => mul_nonneg r.1.cast_nonneg (effective _ _), List.forall_mem_singleton.2 fun _ => sub_nonneg.2 (x.le _ r r.is_le _)⟩
  have later : (γ (g, some 0) (φ i)).1 ≤ γ (g, some r) (φ i) ∧ (γ (g, some r) (φ i)).1 ≤ γ (g, none) (φ i) :=
    ⟨sub_nonneg.1 (by rw [← Submodule.coe_sub, start]; exact order _ (.head _)), sub_nonneg.1 (by rw [← Submodule.coe_sub, gap]; exact order _ (.tail _ (.head _)))⟩
  have degree : D ∈ Set.Icc ((τ * (n + 2 * c₂.θ)) • (eighth H).1) ((τ * (n + c₂.δ / 16)) • (eighth H).1) :=
    ⟨(smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_left (show _ ≤ n + ϑ / 2 by linarith only [between.1]) τ0) allow.large.nonneg).trans mem.1,
      mem.2.trans (smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl between.2) τ0) allow.large.nonneg)⟩
  have main := estimates (lim := lim₂) (F := F) (s := s) (x := y) (i := i) (γ := γ (g, some 0) (φ i)) (a := γ (g, some r) (φ i)) (b := γ (g, none) (φ i)) (r := 0) (E := 0) (D := D) (D' := D')
    (K₁ := K₂) (W := V) (j := n) (z := z) nonneg h.large.nonneg stand (inside (g, none) (φ i)) ladders.2 cost minor gauges bound ⟨inside (g, some 0) (φ i), inside (g, some r) (φ i)⟩ later
  replace main := main (List.forall_mem_cons.2 ⟨(feeds i (g, some 0)).1, List.forall_mem_cons.2 ⟨(feeds i (g, some r)).1, List.forall_mem_singleton.2 (feeds i (g, none)).1⟩⟩)
    (by rw [eb, (fields i).2.1]; dsimp only [lead, s]; omega) ((fields i).2.2.2.2.trans more)
  have twists (u) (m : u ∈ [γ (g, some r) (φ i) - γ (g, some 0) (φ i), γ (g, none) (φ i) - γ (g, some r) (φ i)]) :
      u ∈ [twist r (ψ (φ i)).2, twist none (ψ (φ i)).2 - twist r (ψ (φ i)).2] := List.mem_pair.2 ((List.mem_pair.1 m).imp (·.trans (start r)) (·.trans (gap none r)))
  have range : 2 * ((F i).o + (F i).K) + 3 * d ≤ PartialClassEmbedding.more d (PartialClassEmbedding.Test.next d N) + N := by rw [(fields i).1, (fields i).2.1]; omega
  have least : 3 * η ≤ (F i).y := (le_add_self.trans eη.le).trans ((le_mul_of_one_le_left' (by simp)).trans (fields i).2.2.2.1)
  specialize main fun u m b k => worse (c.lasts_repeated shift (scalar (φ i)) (bears (φ i)) (bears'' (φ i) r u (twists u m)) (order u (twists u m)) k range) least
  specialize main (both i _ (.head _)).mono (Nat.zero_le _) ⟨le_rfl, smul_nonneg (half_pos margin.1).le (up (φ i))⟩ full large few degree loss
  have eq : (x.b (ψ (φ i)).2).1 ∘ R.along.fst = (γ (g, none) (φ i)).1 - (γ (g, some 0) (φ i)).1 := congrArg Subtype.val (start none).symm
  specialize main (under.trans_eq (congrArg (rungs.kernel · i) eq))
  exact main

end FormsAsCovers.Summit.Far.Slow
