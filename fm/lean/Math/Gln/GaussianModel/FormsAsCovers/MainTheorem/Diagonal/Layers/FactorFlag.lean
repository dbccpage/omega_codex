import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.FactorApproximateGenerators
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.CountableWords
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.FactorSections
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.FibredFactors
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.TightMatricesCertificate

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Layers

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set
open Grand.Variety hiding Term
open QuaternionForms hiding red ulim
open FormsAsCovers.Blur.Dense (SquareField)
open FormsAsCovers.Blur.Diagonal (Label translate)
open FormsAsCovers.Summit.Diagonal.True (Fibred Amalgam sqX Legs tensAll)
open Submodule (span subset_span span_le span_mono)
open scoped Pointwise Grand.Volume FormsAsCovers.Summit.Diagonal.True

variable {L : Lin} [World L] [Arith L] {n d : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} {P ι : Type} [Divisors P] {X : Model P d} [Fintype ι]
  {β 𝔻 : Set (Label n)} {F₀ : Set (Op (Sht (matrices L) n))} {D D' : P → ℝ} {ε δ C r : ℝ}

local notation "𝔽" => Op (Sht (matrices L) n)
local notation "𝔼" => Op (SquareField L n)

variable (𝓖 X β 𝔻 F₀) in
def Carries (f : 𝔽 →ₒ X.F) : Prop := ∃ R Q, (IsConvex R ∧ 0 ≤ R) ∧ (IsConvex Q ∧ 0 ≤ Q) ∧ ∃ U : Widths 𝓖,
  (∀ H, ∀ a ∈ U.sec H, Tendsto (fun m => {f (a m)}) late (X.systems (|H| • Q))) ∧ ∀ ν > (0 : ℚ), ∃ W 𝒯, U.HasLayers β 𝔻 F₀ W 𝒯 ∧
    Tendsto (fun m => f '' W m) late (X.systems ((ν : ℝ) • R)) ∧ ∀ V ∈ X.systems 0, ∃ δ > 0, ∀ T ∈ 𝒯, Variety.Cover.Tiny 𝓖.factor.H δ T → f '' T ∈ V

structure Core (B : Fibred 𝓖 X ι) where
  (k K : Type)
  [ground : OpField k]
  [field : OpField K]
  [consts : Consts k K]
  [serves : Serves k K]
  j : K →ₒ X.F
  f : ι → 𝔽 →ₒ K
  eq (i : ι) (a : 𝔽) : j (f i a) = B.T.f i a
  base (c : k) : j (emb k K c) ∈ range (emb B.L X.F)
  legs (i : ι) (c : Legs 𝓖) : f i (emb _ 𝔽 c) ∈ range (emb k K)
  generates : Powers.Generates k (⋃ i, range (f i))

attribute [instance] Core.ground Core.field Core.consts Core.serves

theorem exists_factor_hom {k F G : Type} [OpField k] [OpField F] [OpField G] (φ : F →ₒ G) (ψ : k →ₒ G) (h : ∀ a, φ a ∈ range ψ) : ∃ χ : F →ₒ k, ∀ a, φ a = ψ (χ a) := by
  choose χ e using h
  exact ⟨⟨.mk' ⟨⟨χ, ψ.injective (by simp [e])⟩, fun _ _ => ψ.injective (by simp [e])⟩ fun _ _ => ψ.injective (by simp [e]), fun _ _ => ψ.injective (by simp [RingHom.mk', e]), norm_hom _⟩,
    (e · |>.symm)⟩

theorem exists_retraction {α : Type} {l : Filter α} [l.NeBot] {p : α → Prop} (h : ∀ᶠ a in l, p a) : ∃ f : α → α, (∀ a, p (f a)) ∧ ∀ᶠ a in l, f a = a := by
  classical
  obtain ⟨b, k⟩ := h.exists
  exact ⟨fun a => if p a then a else b, by grind, h.mono (by grind)⟩

namespace Core

variable {B : Fibred 𝓖 X ι} (𝕂 : Core B) (S : Amalgam B.L X.F) (R : True.Rep B.L X.F)

instance : Consts 𝕂.K S.G := ⟨S.y.comp 𝕂.j⟩

abbrev x : 𝕂.K →ₒ S.G := S.x.comp 𝕂.j

theorem same (c) : 𝕂.x S (emb 𝕂.k 𝕂.K c) = emb 𝕂.K S.G (emb 𝕂.k 𝕂.K c) := (𝕂.base c).elim fun a e => show S.x (𝕂.j _) = S.y (𝕂.j _) from e ▸ S.agree a

def slights : GradedSmallSetSystem (𝕂.x S) where
  Is := S.Slight R
  empty := (Fibred.slight S R).empty
  mono l h := h.mono l le_rfl
  union := .union
  copy γ _ _ h := h.copy γ
  mul _ _ _ h := h.mul _
  small a := (Amalgam.slight_left (𝕂.j a) subset_span).mono (𝕂.j.rank_map a).le (singleton_subset_iff.2 ⟨_, ⟨1, rfl⟩, by simp⟩)
  times _ row h := h.times.mono le_rfl <| tens_mono le_rfl fun _ m =>
    span_mono (range_comp_subset_range 𝕂.j S.x) (Seeds.span_tower (range_comp_subset_range 𝕂.j S.y) (row.2 m))

def sums (D : P → ℝ) : AddSubgroup (ℕ → S.G) :=
  letI Z := {a : ℕ → 𝕂.K | Tendsto (fun m => {𝕂.j (a m)}) late (X.systems D)}
  .closure (image2 (fun a b m => 𝕂.x S (a m) * emb 𝕂.K S.G (b m)) Z Z)

variable {𝕂 S R}

theorem sums_mul {a b} (h : a ∈ 𝕂.sums S D) (k : b ∈ 𝕂.sums S D') : (fun m => ev (a m) * od (b m)) ∈ 𝕂.sums S (D + D') := by
  have mul {a b : ℕ → 𝕂.K} (h : Tendsto (fun m => {𝕂.j (a m)}) late (X.systems D)) (k : Tendsto (fun m => {𝕂.j (b m)}) late (X.systems D')) :
      Tendsto (fun m => {𝕂.j (ev (a m) * od (b m))}) late (X.systems (D + D')) := by simpa [tens_eq] using Model.systems_tens h k
  refine (AddSubgroup.closure_le ((𝕂.sums S _).comap ((AddMonoidHom.mulRight (od <| b ·)).comp (ev.compLeft ℕ).toAddMonoidHom))).2 (image2_subset_iff.2 fun u i v j => ?_) h
  refine (AddSubgroup.closure_le ((𝕂.sums S _).comap ((AddMonoidHom.mulLeft fun m => ev (𝕂.x S (u m) * emb 𝕂.K S.G (v m))).comp (od.compLeft ℕ).toAddMonoidHom))).2
    (image2_subset_iff.2 fun u' i' v' j' => AddSubgroup.subset_closure ⟨_, mul i i', _, mul j j', funext fun m => ?_⟩) k
  change _ = ev (𝕂.x S (u m) * emb 𝕂.K S.G (v m)) * od (𝕂.x S (u' m) * emb 𝕂.K S.G (v' m))
  simp only [map_mul, map_ev, map_oddEmbedding]; exact (commute_evenEmbedding_oddEmbedding (F := S.G) _ _).symm.mul_mul_mul_comm ..

theorem eventually_clears {g : Set (ℕ → S.G)} (f : g.Finite) (h : g ⊆ 𝕂.sums S D) (c : IsConvex D) (pos : 0 < δ) :
    ∀ᶠ p in late, (Fibred.slight S R).Clears δ (D + X.first) ((· p) '' g) := by
  let Good (η p) (σ : X.self.Fn) (a : ℕ → X.F) := Commute σ (X.self.embed (a p)) ∧ ∃ b ∈ secs X (D + X.first), ‖σ * X.self.embed (a p) - b‖ ≤ η
  have one (z) (m : z ∈ g) : ∃ (Z : Set (ℕ → X.F)) (N : ℕ), Z.Finite ∧ Tendsto (fun p => (· p) '' Z) late (X.systems D) ∧ ∀ η p σ, (∀ a ∈ Z, Good η p σ a) →
      ∃ e ∈ AddSubmonoid.closure (image2 (Seeds.twice S.x · * Seeds.twice S.y ·) (secs X (D + X.first)) (secs X (D + X.first))),
        (Fibred.slight S R).Exact (N * η) {Seeds.twice S.x σ * (Fibred.square S).embed (z p) * Seeds.twice S.y σ - e} := by
    refine AddSubmonoid.closure_induction (fun z m => ?_) ⟨∅, 0, finite_empty, by simpa using tendsto_empty X D, fun _ _ _ _ =>
      ⟨0, zero_mem _, by simpa using Fibration.Square.Slight.Exact.empty.of_span (finite_singleton 0) (by simp)⟩⟩ ?_ ((AddSubgroup.closure_toAddSubmonoid _).le (h m))
    · obtain ⟨a, b, u, v, rfl⟩ : ∃ a b : ℕ → X.F, Tendsto ({a ·}) late (X.systems D) ∧ Tendsto ({b ·}) late (X.systems D) ∧ (fun p => S.x (a p) * S.y (b p)) = z := by
        obtain ⟨a, u, b, v, e⟩ | ⟨a, u, b, v, e⟩ := m
        · exact ⟨_, _, u, v, e⟩
        · exact ⟨fun p => -𝕂.j (a p), _, Model.systems_span u (by simp), v, funext fun p => by rw [map_neg, neg_mul, neg_eq_iff_eq_neg]; exact congrFun e p⟩
      refine ⟨{a, b}, 2, by simp, by simpa only [image_pair] using! Model.systems_union u v, fun η p σ k => ?_⟩
      obtain ⟨⟨-, s, i, x⟩, swap, t, j, y⟩ := And.intro (k a (by simp)) (k b (by simp))
      refine ⟨_, AddSubmonoid.subset_closure ⟨s, i, t, j, rfl⟩, (Fibration.Square.Slight.Exact.near (Fibred.slight S R) x y).mono (by push_cast; linarith) (le_of_eq ?_)⟩
      rw [swap.eq]; erw [map_mul _ (S.x _), (Fibred.square S).embed_x, (Fibred.square S).embed_y]; simp only [map_mul, mul_assoc]
    rintro _ _ - - ⟨Z, N, f, u, h⟩ ⟨Z', N', f', v, k⟩
    refine ⟨_, N + N', f.union f', by simpa only [image_union] using Model.systems_union u v, fun η p σ all => ?_⟩
    obtain ⟨⟨_, i, x⟩, _, j, y⟩ := And.intro (h η p σ (all · <| .inl ·)) (k η p σ (all · <| .inr ·))
    exact ⟨_, add_mem i j, by simpa only [Pi.add_apply, map_add, mul_add, add_mul, add_sub_add_comm, Nat.cast_add] using x.add y⟩
  choose! Z N fin tend near using one
  have := f.fintype
  obtain ⟨η, q, small, all⟩ := ((eventually_le_nhds one_pos).and (f.eventually_all.2 fun z _ => (Continuous.tendsto (f := fun η : ℝ => N z * (2 * η)) (by fun_prop) 0).eventually_le_const
    (u := δ / (Fintype.card g + 1)) (by simp; positivity))).exists_gt
  have tend : Tendsto (fun p => (· p) '' ⋃ z ∈ g, Z z) late (X.systems D) := f.induction_on_subset (motive := fun g _ => Tendsto (fun p => (· p) '' ⋃ z ∈ g, Z z) late _) _
    (by simpa using tendsto_empty X D) fun m _ _ ih => by simpa only [biUnion_insert, image_union] using Model.systems_union (tend _ m) ih
  refine (Model.tendsto_systems.1 tend η q).mono fun p sys => ?_
  have le : η • X.first ≤ X.first := fun p => mul_le_of_le_one_left (X.first_nonneg p) small
  have := (f.biUnion fin).to_subtype
  obtain ⟨T, count, lies⟩ := exists_lies (fun z : g => z.1 p, fun a : ⋃ z ∈ g, Z z => X.self.embed (a.1 p))
  obtain ⟨σ, sec, off, w, tiny, clear⟩ := (sys.2.weaken le_rfl le (add_le_add le_rfl le)).exists_unit X.isConvex_first X.first_nonneg (Divisors.add_mem c X.isConvex_first)
    (sys.1.image _).countable count
  have ap := apart_prod.1 (off.apart lies disjoint_compl_left)
  choose! e mem exact using fun z m => near z m (2 * η) p σ fun a k => ⟨(ap.2.symm.apply ⟨a, mem_biUnion m k⟩).symm.commute,
    (clear _ ⟨_, ⟨a, mem_biUnion m k, rfl⟩, rfl⟩).imp fun _ => And.imp_right fun d => (Seeds.norm_le_of_dvd d).trans tiny⟩
  choose! back inside eq using fun y (m : y ∈ (· p) '' g) => m
  refine ⟨σ, σ, e ∘ back, ⟨_, X.isConvex_first, sec⟩, ⟨_, X.isConvex_first, sec⟩, fun y m => ⟨eq y m ▸ ap.1.symm.apply ⟨_, inside y m⟩, mem _ (inside y m)⟩,
    (Fibration.Square.Slight.Exact.biUnion .univ fun (z : g) _ => (exact z z.2).mono (all z z.2) subset_rfl).mono ?_
      (image_subset_iff.2 fun y m => mem_iUnion₂.2 ⟨⟨_, inside y m⟩, by simp, by simp [eq y m]⟩)⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith

local notation "Ω" => ℕ × ℕ × ℕ

variable (𝕂) in
def ContainsFactorSystem (l : List ι) (D : P → ℝ) (M : Ω → Set 𝕂.K) (κ : Ω → ℝ) : Prop := ∃ A V : Ω → Set 𝕂.K,
  (∀ ω, A ω ⊆ M ω ∧ A ω ⊆ span 𝕂.kᵐᵒᵖ (V ω) ∧ ∀ i ∉ l, 𝕂.j '' A ω ⊆ True.field (B.T.rest i)) ∧ Tendsto (𝕂.j '' V ·) (.comap (·.2.2) late) (X.systems D) ∧
    Tendsto (fun ω => excess B.L (κ ω / 2 ^ l.length) (𝕂.j '' A ω) ∅) (.comap (·.2.2) late) (𝓝 1)

variable (𝕂 S R) in
def HasFlag (ε C : ℝ) (D : P → ℝ) (T : Set 𝕂.K) (s : ℕ → Set (𝕂.K × 𝕂.K)) (M : Ω → Set 𝕂.K) (κ : Ω → ℝ) (k : ℕ) : Prop := 0 < k ∧ ∃ g : ℕ → ℕ → Set (ℕ → S.G),
  (∀ q, 1 ∈ g q 0 ∧ ∀ a, (g q a).Finite ∧ g q a ⊆ 𝕂.sums S D) ∧ (𝕂.slights S R).IsFlag tripleUltrafilter ε C k T s (fun ω a => (· ω.2.1) '' g ω.1 a) M κ

attribute [local irreducible] Grand.Variety.tens

set_option maxHeartbeats 1600000 in
theorem exists_flag (two : 2 ≤ frank n) (within : Fibred.Within R β) (count : F₀.Countable) (i) {U : Widths 𝓖} {Q W 𝒯} (convex : IsConvex Q ∧ 0 ≤ Q)
    (sec : ∀ H, ∀ a ∈ U.sec H, Tendsto (fun m => {B.T.f i (a m)}) late (X.systems (|H| • Q))) (h : U.HasLayers β 𝔻 F₀ W 𝒯) (wide : Tendsto (fun m => B.T.f i '' W m) late (X.systems D))
    (tiny : ∀ V ∈ X.systems 0, ∃ δ > 0, ∀ T ∈ 𝒯, Variety.Cover.Tiny 𝓖.factor.H δ T → B.T.f i '' T ∈ V) : ∃ C > 0, ∀ ε > 0, ∃ E, IsConvex E ∧ ∀ s : Finset 𝔽, ↑s ⊆ F₀ →
      ∃ (k : ℕ) (h : ℕ → 𝔻) (M A V : Ω → Set 𝔽) (κ : Ω → ℝ), 𝕂.HasFlag S R ε C E (𝕂.f i '' F₀) (fun a => (fun b => (𝕂.f i b, 𝕂.f i (translate (h a).1⁻¹ b))) '' s) (𝕂.f i '' M ·) κ k ∧
        (∀ ω, (A ω).Finite ∧ A ω ⊆ M ω ∧ A ω ⊆ span (Legs 𝓖)ᵐᵒᵖ (V ω)) ∧ Tendsto (B.T.f i '' V ·) (.comap (·.2.2) late) (X.systems D) ∧
          Tendsto (fun ω => excess (Legs 𝓖) (κ ω) (A ω) ∅) (.comap (·.2.2) late) (𝓝 1) := by
  obtain ⟨φ, lift⟩ := Fibred.exists_lift S i
  have left (a) : φ (sqX L n a) = 𝕂.x S (𝕂.f i a) := (lift a).1.trans (congrArg S.x (𝕂.eq i a).symm)
  have right (a) : φ (emb 𝔽 𝔼 a) = emb 𝕂.K S.G (𝕂.f i a) := (lift a).2.trans (congrArg S.y (𝕂.eq i a).symm)
  have lin (a : 𝔽) (z : 𝔼) : φ (MulOpposite.op a • z) = MulOpposite.op (𝕂.f i a) • φ z := (map_mul φ z _).trans (congrArg _ (right a))
  have up {T z} := map_mem_span (𝕂.f i).toRingHom φ.toRingHom.toAddMonoidHom lin (T := T) (x := z)
  have row {N : Set 𝔼} (f : N.Finite) (s : N ⊆ simple L n) : IsRow (𝕂.x S) (φ '' N) :=
    ⟨f.image _, image_subset_iff.2 fun _ m => span_mono (by rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨_, (left a).symm⟩) (up (s m))⟩
  have pos (q : ℕ) : (0 : ℝ) < 1 / (q + 1) := Nat.one_div_pos_of_nat
  have zero : Tendsto (fun q : ℕ => 1 / (q + 1 : ℝ)) late (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  have (q : ℕ) : ∃ γ > 0, γ ≤ 1 / (q + 1 : ℝ) ∧ ∀ {N}, IsSlight β γ N → (𝕂.slights S R).Is (1 / (q + 1)) (φ '' N) := let ⟨γ, p, k⟩ := within.slight i lift (pos q)
    ⟨_, lt_min p (pos q), inf_le_right, fun {N} h => (k (Subtype.val ⁻¹' N) (fun _ m => h.2 m) fun t m => (h.3 t m).mono le_rfl inf_le_left le_rfl).mono le_rfl
      (image_subset_iff.2 fun z m => ⟨⟨z, simple_poly (h.2 m)⟩, m, rfl⟩)⟩
  choose γ pγ small slight using this
  obtain ⟨o, assoc⟩ := exists_assoc
  have move {q r E g Z M} : Certified β (γ q) r (tens E g) (od '' Z) M →
      (𝕂.slights S R).RankLeModuloRow (1 / (q + 1)) r (block (𝕂.x S) (φ '' E) (φ '' g) (𝕂.f i '' M)) (block (𝕂.x S) 1 (φ '' Z) (𝕂.f i '' M)) := fun ⟨p, N, h, l⟩ => by
    have e (E g) : (o • ·) '' (φ '' tens (tens E g) (sqX L n '' M)) = block (𝕂.x S) (φ '' E) (φ '' g) (𝕂.f i '' M) := by
      rw [image_tens, image_tens, image_comm left]
      simp only [block, tens_eq, image_image2]; exact image2_assoc fun _ _ _ => by simp only [map_mul, smul_mul', assoc, mul_assoc]
    rw [← one_tens] at l
    exact (GradedSmallSetSystem.RankLeModuloRow.copy o ⟨p, _, row h.1 h.2, slight q h, l.trans' (Rk_image_le (𝕂.f i).toRingHom φ.toRingHom.toAddMonoidHom lin _
      fun _ m => image_union .. ▸ up m)⟩).mono (e E g).ge ((e 1 Z).le.trans (by simp [singleton_one]))
  obtain ⟨u, cover⟩ := countable_iff_exists_subset_range.1 count
  refine h.imp fun C => .imp_right fun h ε p => (h ε p).elim fun H h => ⟨|H| • Q, Divisors.smul_mem (abs_nonneg H) convex.1, fun s sub => ?_⟩
  obtain ⟨k, h, mem, all⟩ := h s sub
  choose g r first sum rows all using fun q => all _ (pγ q) (((finite_lt_nat q).image u).inter_of_left F₀).toFinset (by simp)
  choose p' good fixed using fun q => exists_retraction (all q)
  have (ω : Ω) := tiny _ (Model.eventually_isSystem 0 (pos ω.2.2))
  choose η pη narrow using this
  choose m sys κ M has total steps using fun ω : Ω => ((Model.tendsto_systems.1 wide _ (pos ω.2.2)).and ((good ω.1 ω.2.1).2 _ (lt_min (pη ω) (pos ω.2.2)))).exists
  choose fin pκ A inside rich T mT thin spans using has
  have last := zero.comp (tendsto_comap (f := fun ω : Ω => ω.2.2))
  refine ⟨k + 1, fun a => ⟨_, mem a⟩, M, A, fun ω => tens (W (m ω)) (T ω), κ, ⟨k.succ_pos, fun q a => (fun z p => φ (z p)) '' g q a,
    fun q => ⟨⟨1, (first q).ge rfl, funext fun _ => map_one φ⟩, fun a => ⟨(rows q a).1.image _, image_subset_iff.2 ((rows q a).2.trans ?_)⟩⟩, ?_⟩,
    fun ω => ⟨(fin ω).subset (inside ω), inside ω, spans ω⟩, Model.tendsto_systems.2 fun δ p => (last.eventually_le_const (half_pos p)).mono fun ω l => ?_,
    tendsto_of_tendsto_of_tendsto_of_le_of_le (sub_zero (1 : ℝ) ▸ last.const_sub 1 :) tendsto_const_nhds (fun ω => (rich ω).trans' (sub_le_sub_left inf_le_right _)) fun _ => excess_le_one⟩
  · have near {a} (m : a ∈ U.sec H) : Tendsto (fun m => {𝕂.j (𝕂.f i (a m))}) late (X.systems (|H| • Q)) := by
      simpa only [𝕂.eq] using sec H a m
    exact (AddSubgroup.closure_le ((𝕂.sums S _).comap (φ.toRingHom.compLeft ℕ).toAddMonoidHom)).2 <| image2_subset_iff.2 fun a x b y =>
      AddSubgroup.subset_closure ⟨_, near x, _, near y, funext fun _ => ((map_mul φ _ _).trans (congrArg₂ _ (left _) (right _))).symm⟩
  swap
  · rw [image_tens]; exact ((sys ω).tens (narrow ω _ (mT ω) ((thin ω).weaken inf_le_left))).mono ((add_le_add l l).trans (add_halves δ).le) (add_zero D).le
  set G := fun (ω : Ω) a => (· ω.2.1) '' ((fun (z : ℕ → 𝔼) p => φ (z p)) '' g ω.1 a)
  have eq (ω a) : G ω a = φ '' ((· ω.2.1) '' g ω.1 a) := image_comm fun _ => rfl
  have gens (ω a) : IsRow (𝕂.x S) (G ω a) := eq ω a ▸ row ((rows _ a).1.image _) (image_subset_iff.2 fun _ m => Widths.sums_simple ((rows _ a).2 m) _)
  have diff (a) : φ '' letters s (h a) = diffs (𝕂.x S) ((fun b => (𝕂.f i b, 𝕂.f i (translate (h a)⁻¹ b))) '' s) := by simp only [letters, diffs, image_image, map_sub, left, right]
  have stage := zero.comp tendsto_stage
  have same : ∀ᶠ ω : Ω in tripleUltrafilter, p' ω.1 ω.2.1 = ω.2.1 := eventually_threefoldUltrafilter.2 (.of_forall fun q => eventually_pair_iff_eventually_eventually.2 ((fixed q).mono fun _ e => .of_forall fun _ => e))
  refine .of_last (fun _ => ⟨toFinite _, forall_mem_image.2 fun b m => ⟨b, sub m, rfl⟩⟩) gens (fun ω => (fin ω).image _) pκ stage (same.mono fun ω e => ?_) ?_
  · have := And.intro (good ω.1 ω.2.1).1 (And.intro (total ω) (steps ω))
    simp only [e, ← image_image od (fun z : ℕ → 𝔼 => z ω.2.1)] at this
    refine ⟨eq ω k ▸ slight _ this.1, ?_, (r ω.1 · * κ ω), by rw [← Finset.sum_mul]; gcongr; exacts [(pκ ω).le, sum _], fun a l => ?_⟩
    · exact (move (q := ω.1) (E := 1) (g := (· ω.2.1) '' ⋃ j ≤ k, g ω.1 j) (Z := ∅) (M := M ω) (by rw [image_empty, one_tens]; exact this.2.1)).mono (by simp [eq, image_iUnion, singleton_one]) (by simp [block])
    · simpa only [diff, eq, image_iUnion] using! move (this.2.2 a l).2
  rintro _ ⟨b, m, rfl⟩
  obtain ⟨j, rfl⟩ := cover m
  filter_upwards [same, tendsto_stage (Nat.hyperfilter_le_atTop (eventually_gt_atTop j))] with ω e lt a l
  have := (steps ω a l).1
  rw [e, ← image_image od] at this
  rw [eq]
  exact ((move this).weaken le_rfl (mul_le_mul_of_nonneg_right (small _) (pκ ω).le)).mono
    (tens_mono (singleton_subset_iff.2 ⟨_, ⟨u j, (Finite.mem_toFinset _).2 ⟨⟨j, lt, rfl⟩, m⟩, rfl⟩, left _⟩) le_rfl) le_rfl

end Core

end FormsAsCovers.Summit.Diagonal.Layers
