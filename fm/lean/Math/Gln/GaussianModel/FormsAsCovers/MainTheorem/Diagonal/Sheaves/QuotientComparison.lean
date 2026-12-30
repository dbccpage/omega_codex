import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.ThickRelations

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Seeds PartialClassEmbedding
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

theorem PartialClassEmbedding.Test.Related.mono {r N} {l : Robustness.Ranks.Stage r} {T : Test l.𝔸} {m m' η η' ζ ζ' x G G'} (a : m ≤ m') (b : η ≤ η') (c : ζ ≤ ζ') (g : G ≤ G') :
    T.Related N m η ζ x G → T.Related N m' η' ζ' x G'
  | ⟨V, ρ, Φ, W, y, fin, e, h⟩ => ⟨V, ρ, Φ, W, y, fin, e, fun k => let ⟨Γ, Z, f, z, p, u, v, w⟩ := h k
    ⟨Γ, Z, f, z, { p with
      bounded D k := (p.bounded D k).trans a
      top := p.top.mono le_rfl b
      bot := p.bot.imp fun _ k => ⟨k.1, fun n o => (k.2.1 n o).trans (by gcongr), k.2.2.mono le_rfl b⟩ }, u.imp_right (g _ _ _), v, fun n o => (w n o).trans (by gcongr)⟩⟩

variable {P I κ : Type} [Divisors P] {d : ℕ} {X : Model P d} {H : P → ℝ} {β : Set (X.self.Fn →ₒ X.self.Fn)} {K K' : ℕ} {δ σ : ℝ} {m m' η ζ : ℝ≥0}

section
variable {h : (convex P).Convex} {T : Test (X.self.all.axes h)} {A : MatrixSequenceModule X}

theorem PartialClassEmbedding.Test.IsPlain.suits (plain : T.IsPlain) (large : IsLarge h.1) [Nonempty P] (γ : T.γ = (convex P).polar h) (𝒦) (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] :
    Test.Suits (stage X h 𝒦 R) T := by
  refine ⟨rfl, rfl, γ, fun δ p => ⟨_, _, Tests.Filtration.value_mem (T.ξ δ).mem, plain.2 δ p ▸ isUnit_one, Tests.Filtration.of_value (T.ξ δ).mem⟩, fun δ θ p m => ?_⟩
  have e := DirectSum.degree_eq_of_mem_mem (X.self.all.deg h) (T.ξ δ).mem m fun z => by simpa [z] using congrArg X.self.fn (plain.2 δ p)
  obtain ⟨⟨c, -, le⟩, ⟨p⟩⟩ := And.intro large ‹Nonempty P›
  rw [T.powers.deg, γ] at e
  exact mul_right_cancel₀ (right_ne_zero_of_mul ((majorant_pos p).trans_le (le p)).ne') congr($(e).1 p)

variable (A T H β K K' δ σ m m' η ζ) in
structure MatrixSequenceModule.Joins (Φ Γ Z : ℝ × ℝ → A.Sub) (W O : A.Sub) (ℓ ℓ' ℓ'' : ℕ → ℝ≥0) (x : ℝ) : Prop where
  full : A.Full W
  finite : 𝔤 (Γ 0) ⊥ ≠ ∞
  le : W ≤ Γ 0 ⊓ Φ 0 ⊓ Z 0
  maps : ∃ π : Module.End A.R A.N, (∀ s, Commute π (A.y s)) ∧ (Φ 0).map π ≤ Γ 0 ∧ W.map π = W ∧ O.map π = ⊥ ∧ 𝔤 (Γ 0) ((Φ 0).map π) ≤ ζ
  calm : ∃ a a', A.TranslatesApproximateTest T H β K' δ m' η (Γ 0) ℓ a ∧ A.TranslatesApproximateTest T H β K' δ m' η W ℓ' a' ∧ ∀ g ∈ β, |a g - a' g - x| ≤ σ
  size : ∀ n ≤ K, letI t := n + δ
    ℓ n + η ≤ m ∧ 𝔤 (Γ (t, t)) ⊥ ≤ ℓ n + ↑(η / 2) ∧ 𝔤 (Z (t, t)) ⊥ ≤ ℓ' n + ↑(η / 2) ∧ 𝔤 (Φ (t, t)) ⊥ ≤ ℓ n + ℓ'' n + ζ

theorem MatrixSequenceModule.Full.map {Z} (k : A.Full Z) {π : Module.End A.R A.N} (comm : ∀ s, Commute π (A.y s)) : A.Full (Z.map π) :=
  fun c _ ⟨v, m, e⟩ => ⟨_, k c m, e ▸ LinearMap.congr_fun (comm _).eq v⟩

set_option maxHeartbeats 400000 in
theorem MatrixSequenceModule.SubspaceToLatticeMap.exists_related (L : A.SubspaceToLatticeMap h) {𝒦 : Set (Deg h)} {N Φ} {Γ Z : Bool → _} {W : Bool → _} {ℓ ℓ' : Bool → _} {x : Bool → ℝ}
    (j : ∀ k, A.Joins H β K K' δ σ m m' η ζ T Φ (Γ k) (Z k) (W k) (W !k) (ℓ k) (ℓ' k) (ℓ' !k) (x k)) (large : IsLarge h.1) (effective : ∀ g ∈ 𝒦, 0 ≤ g.1) (far : d + N ≤ K) (pos : 0 < η)
    (label : ∀ n, L.label n ∈ β) (full : A.Full (Φ 0)) (keeps : ∀ k, ∀ U ∈ [Γ k 0, W k], ∀ ⦃ℓ a⦄, A.TranslatesApproximateTest T H β K' δ m' η U ℓ a → L.Keeps T N K K' δ η U ℓ a)
    (first : ∀ k, 𝔤 (L.of (Γ k 0) 0) ⊥ ≤ L.μ * (𝔤 (Γ k 0) ⊥ + ↑(η / 2)))
    (short : ∀ k, ∀ n ≤ K, letI t := n + δ; letI D := t • (convex P).polar h
      (∀ U ∈ [Φ, Γ k], 𝔤 (L.of (U 0) D) ⊥ ≤ L.μ * (𝔤 (U (t, t)) ⊥ + ↑(η / 2))) ∧
        𝔤 (L.of (Z k 0) D ⊔ ⨆ (_ : 1 ≤ n) (g ∈ 𝒦), L.of (Γ k 0) (D - g)) ⊥ ≤ L.μ * (𝔤 (Z k (t, t)) ⊥ + ↑(η / 2)))
    {G : ∀ (V : ModuleCat.{0} A.R) (ρ : _ →+* Module.End A.R V), Robustness.Sub (X.self.all.deg h) ρ → Prop} (good : ∀ k, G (.of _ L.V) _ (L.sub N δ (Γ k 0))) :
    ∃ y, |y - L.μ * (x true - x false)| ≤ L.μ * (2 * σ) ∧
      Test.Related (l := stage X h 𝒦 A.R) T N (L.μ * m) ((K + K' + 1) * (L.μ * η)) ((5 * K' + 4) * (L.μ * (ζ + η))) y G := by
  choose b b' calm calm' near using fun k => (j k).calm
  have halves (y : ℝ≥0∞) : L.μ * (y + ↑(η / 2) + ↑(η / 2)) = L.μ * y + ↑(L.μ * η) := by rw [add_assoc, ← ENNReal.coe_add, add_halves, mul_add]; rfl
  have deg (n : ℕ) : n • (convex P).polar h + δ • (convex P).polar h = (n + δ) • (convex P).polar h := by module
  have joint (k n l) := (short k n l).2.trans ((mul_le_mul_right (add_le_add_left ((j k).size n l).2.2.1 _) _).trans_eq (halves _))
  have sub (k) := L.mono ((j k).le.trans inf_le_right)
  refine ⟨_, ?_, L.related (Φ := Φ 0) (Γ := (Γ · 0)) (Z := W) (ℓ := ℓ) (ℓ' := ℓ') (a := b) (a' := b') (δ := δ) large effective far pos le_add_self
    (fun k => ((j k).size N (le_of_add_le_right far)).1) (fun k => (j k).le.trans inf_le_left) (fun k => keeps k _ (by simp) (calm k)) (fun k => keeps k _ (by simp) (calm' k))
    (fun k => ?_) (fun k n l => ?_) (fun k n o => ?_) good⟩
  · simp only [← L.sum, NNReal.coe_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← mul_sub]
    refine (Finset.abs_sum_le_sum_abs (G := ℝ) ..).trans (Finset.sum_le_sum fun n _ => ?_)
    have u := abs_le.1 (near true _ (label n)); have v := abs_le.1 (near false _ (label n))
    rw [abs_mul, NNReal.abs_eq]; gcongr; dsimp; exact abs_le.2 ⟨by linarith only [u, v], by linarith only [u, v]⟩
  · obtain ⟨π, comm, le, same, null, onto⟩ := (j k).maps
    refine ⟨π, comm, le, same, null, (gauge_sub (x := L.μ * (ζ + η)) (y := 0) (L.mono le 0) ?_ (le_add_right (L.first (full.map comm)))
      (ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top (j k).finite (Gauge.mono_left _ le)))).trans_eq (congrArg _ (add_zero _))⟩
    grw [first, Gauge.triangle _ (Γ k 0) ((Φ 0).map π) ⊥, onto, NNReal.half_le_self]; exact le_of_eq (by push_cast; ring)
  · obtain ⟨-, u, -, w⟩ := (j k).size n l
    rw [deg]
    exact ⟨((short k n l).1 (Γ k) (by simp)).trans (by grw [u, halves]), (Gauge.mono_left _ (le_sup_of_le_left (sub k _))).trans (joint k n l),
      ((short k n l).1 Φ (by simp)).trans (by grw [w, NNReal.half_le_self, add_assoc _ (ζ : ℝ≥0∞)]; rfl)⟩
  rw [Finset.mem_Icc] at o
  refine (Gauge.mono_left _ ?_).trans (joint k n (o.2.trans (le_of_add_le_right far)))
  rw [← deg]
  exact sup_le_sup (inf_le_left.trans (sub k _)) (le_iSup_of_le o.1 (iSup₂_mono fun g _ => inf_le_left.trans (congrArg (L.of _) (sub_add_eq_add_sub ..)).le))

end

variable [NeZero d]

variable (X) in
def HasDeepNorm (l : Filter I) {h : I → (convex P).Convex} (T : ∀ i, Test (X.self.all.axes (h i))) (g : ∀ i, κ → Deg (h i)) (a : ℝ) : Prop :=
  ∀ 𝒰 : Ultrafilter I, 𝒰 ≤ l → ∀ (R : I → Type) [∀ i, Ring (R i)] [∀ i, Algebra ℚ (R i)] [∀ i, BigLength (R i)], DeepNorm (L := fun i => stage X (h i) (.range (g i)) (R i)) 𝒰 T a

def MatrixSequenceModule.Covered (A : MatrixSequenceModule X) {h : (convex P).Convex} (wide : ℕ → Set (UltraPower X.F tripleUltrafilter)) (N : ℕ) (δ : ℝ) (ν η : ℝ≥0) (U : Bool → A.Sub) (V : ModuleCat.{0} A.R)
    (ρ : _ →+* Module.End A.R V) (M : Robustness.Sub (X.self.all.deg h) ρ) : Prop := letI g := (convex P).polar h
  ∃ (k : _) (F : A.Cover h) (p : _), Commutes ((IsAction.of F.u).exact h 1).hom ρ p ∧ F.IsFinite wide ∧ 𝔤 (F.of (U k) ((N + δ) • g)) ⊥ ≤ ν ∧
    ∀ n ≤ N, letI I := (F.of (U k) (n • g + δ • g)).map p; I ≤ M.row (n • g) ∧ 𝔤 (M.row (n • g)) I ≤ η

omit [NeZero d] in
theorem MatrixSequenceModule.Covered.mono {A : MatrixSequenceModule X} {h wide N ν U} (l : η ≤ ζ) : A.Covered (h := h) wide N δ ν η U ≤ A.Covered wide N δ ν ζ U :=
  fun _ _ _ ⟨k, F, p, a, b, c, e⟩ => ⟨k, F, p, a, b, c, fun n o => (e n o).imp_right (·.trans (ENNReal.coe_le_coe.2 l))⟩

omit [NeZero d] in
theorem MatrixSequenceModule.SubspaceToLatticeMap.Keeps.fills {A : MatrixSequenceModule X} {h T N ℓ a Γ U n} {L : A.SubspaceToLatticeMap h} (keeps : L.Keeps T N K K' δ η Γ ℓ a) (pos : 0 < η) (near : A.Full U ∧ U ≤ Γ ∧ 𝔤 Γ U ≤ η)
    (fin : 𝔤 Γ ⊥ ≠ ∞) (first : 𝔤 (L.of Γ 0) ⊥ ≤ L.μ * (𝔤 Γ ⊥ + η)) (l : n ≤ K) : letI D (n : ℕ) := n • (convex P).polar h + δ • (convex P).polar h
    (∀ n ≤ K, 𝔤 (L.of Γ (D n)) ⊥ ≤ L.μ * ℓ n + ↑(L.μ * η)) → 𝔤 (L.of Γ (D n)) (L.of U (D n)) ≤ ↑((2 * K' + 1) * (L.μ * η)) := fun short => by
  have z := L.pos
  refine (gauge_sub (a := L.μ * ℓ n) (L.mono near.2.1 _) (short n l) ((keeps (f := 2 * (L.μ * η)) (L.lattice U) (L.mono le_top) (by positivity)
    (le_mul_of_one_le_left' one_le_two) ?_ fun n l => (Gauge.mono_left _ (L.mono near.2.1 _)).trans ((short n l).trans
      (add_le_add le_rfl (ENNReal.coe_le_coe.2 (le_mul_of_one_le_left' one_le_two))))).1 n l)).trans_eq (congrArg _ (by ring))
  refine (gauge_sub (y := 0) (L.mono near.2.1 0) ?_ (le_add_right (L.first near.1))
    (ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top fin (Gauge.mono_left _ near.2.1)))).trans_eq (congrArg _ (add_zero _))
  grw [first, Gauge.triangle _ Γ U ⊥, near.2.2]; exact le_of_eq (by push_cast; ring)

def Deep.Compares {B : Base X} {l : Filter I} (S : Deep B H l) (wide : ℕ → Set (UltraPower X.F tripleUltrafilter)) (T : ∀ i, Test (X.self.all.axes (S.h i))) (g : ∀ i, κ → Deg (S.h i)) (N : ℕ)
    (C : ℝ≥0) (a : ℝ) (U : ∀ i, Bool → (S.A i).Sub) : Prop := letI L i := stage X (S.h i) (.range (g i)) (S.A i).R
  ∀ 𝒰 : Ultrafilter I, 𝒰 ≤ l → ∀ {δ m ν} {η ζ : ℝ≥0} {x : I → ℝ}, δ ∈ Set.Ioc 0 1 → (∀ i, Test.Suits (L i) (T i)) → (∀ᶠ i in 𝒰, (L i).κ.Small (L i).A ((N : ℝ)⁻¹ • (L i).h)) →
    a ∈ Set.Ioc 0 1 → 0 < η → (∀ᶠ i in 𝒰, Test.Related (l := L i) (T i) N m η ζ (x i) ((S.A i).Covered wide N δ ν η (U i))) → ∀ᶠ i in 𝒰, |x i| ≤ C * (η + a * ζ)

omit [NeZero d] in
set_option maxHeartbeats 600000 in
theorem joined {N} {C : ℝ≥0} (far : d + N ≤ K) : ∀ {P I κ : Type} [Divisors P] [Nonempty P] [Fintype κ] {X : Model P d} {B : Base X} {wide H β} {l : Filter I} {S : Deep B H l}
    {T : ∀ i, Test (X.self.all.axes (S.h i))} {g : ∀ i, κ → Deg (S.h i)} {δ σ a : ℝ} {m m' η ζ : ℝ≥0} {ω} {Φ : ℝ × ℝ → ∀ i, (S.A i).Sub} {U : ∀ i, Bool → (S.A i).Sub}
    {Γ Z : Bool → ℝ × ℝ → ∀ i, (S.A i).Sub} {x : I → Bool → ℝ},
    HasSmoothings B wide β N K K' → IsConvex H → IsLarge H → (∀ i, 0 ≤ (S.E i).1 ∧ (T i).IsPlain ∧ (T i).γ = (convex P).polar (S.h i)) → 
    S.Compares wide T g N C a U → (∀ᶠ i in l, ∀ k, (S.A i).Full (U i k) ∧ U i k ≤ Γ k 0 i ∧ 𝔤 (Γ k 0 i) (U i k) ≤ η) → a ∈ Set.Ioc 0 1 →
    δ ∈ Set.Ioc 0 1 → 0 < η → Tendsto ω (𝓝 0) (𝓝 0) → S.Rows wide (K + 2) m ω Φ → (∀ k, S.Rows wide (K + 2) m ω (Γ k)) → (∀ k, S.Rows wide (K + 2) m ω (Z k)) →
    (∀ᶠ i in l, ∀ j, 0 ≤ (g i j).1 ∧ Transport.Dom (X.self.all.rich (S.h i)) ((N : ℝ)⁻¹ • (convex P).polar (S.h i)) (g i j) ∧ (S.E i).1 - g i j ∈ B.cone ∧
      ∀ k, ∀ t ≥ (0 : ℝ), ∀ s ∈ secs X (t • (S.E i).1 - g i j), Γ k 0 i ≤ (Z k (0, t) i).comap ((S.A i).y (raise s))) →
    (∀ᶠ i in l, ∃ (W : Bool → _) (ℓ ℓ' : Bool → _), ∀ k, (S.A i).Joins H β K K' δ σ m m' η ζ (T i) (Φ · i) (Γ k · i) (Z k · i) (W k) (W !k) (ℓ k) (ℓ' k) (ℓ' !k) (x i k)) →
      ∀ᶠ i in l, |x i true - x i false| ≤ (4 * C * (K + 5 * K' + 4) : ℝ≥0) * (η + a * (ζ + η)) + 2 * σ := by
  classical
  intro P I κ _ _ _ X B wide H β l S T g δ σ a m m' η ζ ω Φ' U Γ' Z' x blurs cv large tests norm inside mem ⟨pδ, narrow⟩ pos modulus rΦ rΓ rZ kills joins
  have big (i) : IsLarge (S.h i).1 := large.imp fun c k => ⟨k.1, k.2.trans (smul_le_smul_of_nonneg_left (S.eq i ▸ le_add_of_nonneg_right (tests i).1) k.1.le)⟩
  obtain ⟨G, eG⟩ : ∃ G : κ → ℝ → I → B.cone, ∀ᶠ i in l, ∀ j, ∀ t ≥ 1, (G j t i).1 = t • (S.E i).1 - g i j :=
    ⟨fun j t i => if k : t • (S.E i).1 - g i j ∈ B.cone then ⟨_, k⟩ else 0, kills.mono fun i k j t one => congrArg Subtype.val (dite_eq_left
      (by convert add_mem (B.cone.smul_mem (sub_nonneg.2 one) (S.E i).2) (k j).2.2.1 using 1; module))⟩
  have feeds (k j) {t} (one : 1 ≤ t) : S.Feeds (Z' k) t (Γ' k 0) (G j t) := fun e ⟨p, _⟩ => by
    filter_upwards [eG, kills] with i eq kill s mem
    exact (kill j).2.2.2 k (t + 2 * e) (by linarith) s (sections_mono₂ (by
      rw [eq j t one, sub_add_eq_add_sub, ← add_smul]; have := (tests i).1; gcongr; linarith) (B.le _ mem))
  let 𝓩 := insert Φ' (Finset.univ.image Γ' ∪ Finset.univ.image Z')
  obtain ⟨mΦ, mΓ, mZ⟩ : Φ' ∈ 𝓩 ∧ (∀ k, Γ' k ∈ 𝓩) ∧ ∀ k, Z' k ∈ 𝓩 := by simp [𝓩]
  obtain ⟨μ₀, pμ, ν, blur⟩ := blurs cv large S T (tests · |>.2.1) (τ := K + 2) (𝓩 := 𝓩) (J := insert 0 ((Finset.Iic K).image fun n : ℕ => n + δ)) m.coe_nonneg
    modulus (by simp only [𝓩, Finset.forall_mem_insert, Finset.forall_mem_union, Finset.forall_mem_image]; exact ⟨rΦ, fun k _ => rΓ k, fun k _ => rZ k⟩)
    (Finset.forall_mem_insert .. |>.2 ⟨⟨le_rfl, by norm_cast; lia⟩, Finset.forall_mem_image.2 fun n o =>
      have := Nat.cast_le (α := ℝ) |>.2 (Finset.mem_Iic.1 o); ⟨by positivity, by linarith⟩⟩) (by positivity) δ pδ (η / 2) (by positivity) m'
    ((Finset.univ ×ˢ Finset.Iic K).image fun p : (Bool × κ) × ℕ => (Γ' p.1.1 0, G p.1.2 (p.2 + δ))) (Finset.forall_mem_image.2 fun p _ => .of_forall fun i =>
      ⟨(rΓ _).full i ⟨le_rfl, Prod.mk_le_mk.2 ⟨by positivity, by positivity⟩⟩, le_iSup₂_of_le _ (mΓ p.1.1) le_rfl⟩)
  have key : ∀ᶠ i in l, ∃ p : ℝ≥0 × ℝ, p.1 ∈ Set.Icc μ₀ ν ∧ |p.2 - p.1 * (x i true - x i false)| ≤ p.1 * (2 * σ) ∧
      Test.Related (l := stage X (S.h i) (.range (g i)) (S.A i).R) (T i) N (p.1 * m) ((K + K' + 1) * (p.1 * η)) ((5 * K' + 4) * (p.1 * (ζ + η))) p.2
        ((S.A i).Covered wide N δ ν ((2 * K' + 1) * (p.1 * η)) (U i)) := by
    filter_upwards [blur, joins, eG, kills, inside] with i ⟨L, weight, label, covers, good⟩ ⟨W, ℓ, ℓ', j⟩ eG kills inside
    have zero : 0 ∈ Set.Icc (0 : ℝ × ℝ) (K + 2, K + 2) := ⟨le_rfl, Prod.mk_le_mk.2 ⟨by positivity, by positivity⟩⟩
    have short {V} (mem : V ∈ 𝓩) {n} (l : n ≤ K) := (good V mem).1 (n + δ) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_Iic.2 l)))
    have covered (k) : (S.A i).Covered wide N δ ν ((2 * K' + 1) * (L.μ * η)) (U i) (.of _ L.V) _ (L.sub N δ (Γ' k 0 i)) := by
      refine ⟨k, L.free, L.p, IsAction.commutes _ _ fun _ _ m => L.comm (fn_mem m), covers.1, (Gauge.mono_left _ (L.free.mono (inside k).2.1 _)).trans
        (covers.2 _ (mΓ k) _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_Iic.2 (le_of_add_le_right far))))), fun n o => ?_⟩
      obtain ⟨⟨_, -, calm, -⟩, first⟩ := And.intro (j k).calm ((Gauge.mono_left _ le_sup_left).trans ((good _ (mΓ k)).1 0 (Finset.mem_insert_self ..)))
      grw [zero_smul, NNReal.half_le_self] at first
      rw [L.image, L.row_sub (big i).nonneg _ o]
      refine ⟨L.mono (inside k).2.1 _, ((good _ (mΓ k)).2 _ le_rfl ((rΓ k).full i zero) calm).fills pos (inside k) (j k).finite first (by lia) fun n l => ?_⟩
      beta_reduce; grw [← Nat.cast_smul_eq_nsmul ℝ, ← add_smul, (Gauge.mono_left _ le_sup_left).trans (short (mΓ k) l), ((j k).size n l).2.1]
      rw [add_assoc, ← ENNReal.coe_add, add_halves, mul_add]; rfl
    refine (L.exists_related (𝒦 := .range (g i)) (Γ := (Γ' · · i)) (Z := (Z' · · i)) j (big i) (Set.forall_mem_range.2 (kills · |>.1)) far pos label (rΦ.full i zero)
      (fun k => List.forall_mem_cons.2 ⟨fun _ _ c => (good _ (mΓ k)).2 _ le_rfl ((rΓ k).full i zero) c,
        List.forall_mem_singleton.2 fun _ _ c => (good _ (mZ k)).2 _ ((j k).le.trans inf_le_right) (j k).full c⟩) (fun k => ?_)
      (fun k n l => ⟨List.forall_mem_cons.2 ⟨(Gauge.mono_left _ le_sup_left).trans (short mΦ l), List.forall_mem_singleton.2 ((Gauge.mono_left _ le_sup_left).trans (short (mΓ k) l))⟩,
        (Gauge.mono_left _ (sup_le_sup_left (iSup_le fun one => iSup₂_le ?_) _)).trans (short (mZ k) l)⟩)
      (G := (S.A i).Covered wide N δ ν ((2 * K' + 1) * (L.μ * η)) (U i)) covered).elim fun y k => ⟨(L.μ, y), weight, k⟩
    · have first := (Gauge.mono_left _ le_sup_left).trans ((good _ (mΓ k)).1 0 (Finset.mem_insert_self ..))
      rwa [zero_smul] at first
    rintro _ ⟨c, rfl⟩
    replace one : 1 ≤ n + δ := le_add_of_le_of_nonneg (Nat.one_le_cast.2 one) pδ.le
    refine le_iSup₂_of_le (Γ' k 0, G c (n + δ)) (Finset.mem_image.2 ⟨((k, c), n), Finset.mk_mem_product (Finset.mem_univ _) (Finset.mem_Iic.2 l), rfl⟩)
      (le_iSup_of_le (feeds k c one) (le_iSup₂_of_le ((n + δ) • (convex P).polar (S.h i) - g i c) (le_of_eq ?_) le_rfl))
    change (n + δ) • (S.h i).1 - g i c = _ + (G c _ i).1
    rw [eG c _ one, show (n + δ) • (S.h i).1 = _ from congrArg _ (S.eq i), smul_add, add_sub_assoc]
  refine Filter.mem_iff_ultrafilter.2 fun 𝒰 le => ?_
  obtain ⟨p, key⟩ := (key.filter_mono le).choice
  obtain ⟨μ, ⟨low, -⟩, lim⟩ := isCompact_Icc.ultrafilter_le_nhds' (𝒰.map (p · |>.1)) (key.mono fun _ => And.left)
  replace pμ := pμ.trans_le low
  have near : ∀ᶠ i in 𝒰, (p i).1 ∈ Set.Icc (μ / 2) (2 * μ) := lim (Icc_mem_nhds (NNReal.half_lt_self pμ.ne') (lt_two_mul_self pμ))
  filter_upwards [key, near, norm 𝒰 le (ν := ν) (x := (p · |>.2)) (m := (2 * μ : ℝ≥0) * m)
    (η := (K + 5 * K' + 4) * (2 * μ * η)) (ζ := (K + 5 * K' + 4) * (2 * μ * (ζ + η))) ⟨pδ, narrow⟩ (fun i => (tests i).2.1.suits (big i) (tests i).2.2 _ _)
    (le (kills.mono fun i k => ⟨Set.forall_mem_image.2 (Set.forall_mem_range.2 (k · |>.2.1)), nofun⟩)) mem (by positivity) ((near.and key).mono fun i k =>
      have := k.1.2; k.2.2.2.mono (by gcongr) (by gcongr ?_ * (?_ * _); norm_cast; omega) (by gcongr ?_ * (?_ * _); norm_cast; omega)
        (MatrixSequenceModule.Covered.mono (by gcongr ?_ * (?_ * _); norm_cast; omega)))] with i ⟨_, u, _⟩ ⟨v, _⟩ w
  replace v : (μ : ℝ) ≤ 2 * (p i).1 := by have := NNReal.coe_le_coe.2 v; push_cast at this; linarith only [this]
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < (p i).1 by linarith only [v, NNReal.coe_pos.2 pμ])
  have k := abs_sub_abs_le_abs_sub ((p i).1 * (x i true - x i false)) (p i).2
  rw [abs_sub_comm _ (p i).2, abs_mul, NNReal.abs_eq] at k
  have := mem.1
  push_cast at w ⊢; grw [v] at w; linarith only [k, u, w]

variable (d) in
theorem exists_joined : ∃ N > 0, ∀ K K', d + N ≤ K → ∃ C : ℝ≥0, ∀ {P I κ : Type} [Divisors P] [Nonempty P] [Fintype κ] {X : Model P d} {B : Base X} {wide H β} {l : Filter I} {S : Deep B H l}
    {T : ∀ i, Test (X.self.all.axes (S.h i))} {g : ∀ i, κ → Deg (S.h i)} {δ σ a : ℝ} {m m' η ζ : ℝ≥0} {ω Φ} {Γ Z : Bool → _} {x : I → Bool → ℝ},
    HasSmoothings B wide β N K K' → IsConvex H → IsLarge H → (∀ i, 0 ≤ (S.E i).1 ∧ (T i).IsPlain ∧ (T i).γ = (convex P).polar (S.h i)) → HasDeepNorm X l T g a → a ∈ Set.Ioc 0 1 →
    δ ∈ Set.Ioc 0 1 → 0 < η → Tendsto ω (𝓝 0) (𝓝 0) → S.Rows wide (K + 2) m ω Φ → (∀ k, S.Rows wide (K + 2) m ω (Γ k)) → (∀ k, S.Rows wide (K + 2) m ω (Z k)) →
    (∀ᶠ i in l, ∀ j, 0 ≤ (g i j).1 ∧ Transport.Dom (X.self.all.rich (S.h i)) ((N : ℝ)⁻¹ • (convex P).polar (S.h i)) (g i j) ∧ (S.E i).1 - g i j ∈ B.cone ∧
      ∀ k, ∀ t ≥ (0 : ℝ), ∀ s ∈ secs X (t • (S.E i).1 - g i j), Γ k 0 i ≤ (Z k (0, t) i).comap ((S.A i).y (raise s))) →
    (∀ᶠ i in l, ∃ (W : Bool → _) (ℓ ℓ' : Bool → _), ∀ k, (S.A i).Joins H β K K' δ σ m m' η ζ (T i) (Φ · i) (Γ k · i) (Z k · i) (W k) (W !k) (ℓ k) (ℓ' k) (ℓ' !k) (x i k)) →
      ∀ᶠ i in l, |x i true - x i false| ≤ C * (η + a * (ζ + η)) + 2 * σ := by
  obtain ⟨N, C, pN, compare⟩ := exists_related d
  refine ⟨N, pN, fun K K' far => ⟨4 * C * (K + 5 * K' + 4), fun blurs cv large tests norm mem narrow pos modulus rΦ rΓ => ?_⟩⟩
  exact joined far blurs cv large tests (fun 𝒰 le _ _ _ _ _ _ _ suits small a z h => compare suits small (norm 𝒰 le _) a z (h.mono fun _ => .mono le_rfl le_rfl le_rfl le_top))
    (.of_forall fun i k => ⟨(rΓ k).full (a := 0) i ⟨le_rfl, Prod.mk_le_mk.2 ⟨by positivity, by positivity⟩⟩, le_rfl, by simp⟩) mem narrow pos modulus rΦ rΓ

end FormsAsCovers.Summit.Diagonal
