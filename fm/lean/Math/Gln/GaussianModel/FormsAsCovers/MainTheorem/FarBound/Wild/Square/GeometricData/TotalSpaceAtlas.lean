import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.GeometricData.AlignedAtlas
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.TotalSpace.Main

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Robustness Robustness.Polytopes Counted Diagonal.True OpHom
open Grand.Variety (emb late)
open FormsAsCovers.Cover.Model (Special)
open FormsAsCovers.Blur.True (thetas)
open Kept (port exponents Outline)
open Robustness.Whole (Charts)
open scoped Pointwise Grand.Volume
open FormsAsCovers.Graph (Meets IsGauss)
open NumberField

variable {L : Lin} [World L] [Arith L] {n d : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} {P' P ι : Type} [Meets d P'] [Divisors P] [Fintype ι] {W' : Counted P'} {B₀ : W'.Atlas}
  {turn : (ι → Special n) → P → P}

theorem Grounds.order {X : Summit.Model P d} {R : Footed 𝓖 X turn} {G} (h : Grounds R G) : Order X R.ready.B.e R.size := fun A a => by
  obtain ⟨x, z, box⟩ := h.box
  have many (k : ℕ) : X.Effective (k • (x • R.ready.B.Z - R.size)) := by
    induction k with | zero => exact .of_nonneg (zero_smul ..).ge | succ k ih => rw [succ_nsmul]; exact ih.add box
  have cv (k) := Divisors.add_mem a (R.ready.B.isConvex_Z k)
  refine ⟨2 ^ R.ready.B.e * X.vol (A + (⌈x⌉₊ : ℝ) • R.ready.B.Z), fun T one => (Summit.Model.Effective.vol_le ((many ⌈T⌉₊).mono fun p => ?_)
    (Divisors.add_mem a (Divisors.smul_mem (by positivity) R.comes_size.convex)) (cv _)).trans ((R.ready.B.vol_tiles a ⌈x⌉₊ (k := ⌈T⌉₊) (by positivity)).trans ?_)⟩
  · simp only [← Nat.cast_smul_eq_nsmul ℝ, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_right (Nat.le_ceil T) (R.size_nonneg p), mul_le_mul_of_nonneg_right (Nat.le_ceil x) (mul_nonneg ⌈T⌉₊.cast_nonneg (R.ready.B.Z_nonneg p))]
  rw [mul_right_comm, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (by gcongr; linarith [Nat.ceil_lt_add_one (zero_le_one.trans one)]) (Summit.Free.vol_nonneg X (cv _))

variable [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓗 : Grand.Setting L (Graph.base n)} {S : Total.Surface L n} {T : Total 𝓖 𝓗 S} (full : T.IsFull)

structure IsTrueBase {X : Summit.Model P d} (R : Footed 𝓖 X turn) (π : P → T.P) : Prop where
  size_eq : R.size = (T.innerBase full).size ∘ π
  comes (u) : R.Comes u ↔ ∃ v, (T.innerBase full).Descends v ∧ v ∘ π = u
  size : R.IsInner R.size
  unit (ψ) : R.IsInner fun p => T.val (π p) (full.hom.exp ψ)

variable {full} in
theorem IsTrueBase.det {X : Summit.Model P d} {R : Footed 𝓖 X turn} {π} (h : IsTrueBase full R π) (f) : R.IsInner fun p => (T.place (π p)).1.det.G f :=
  (T.exists_exp full f).elim fun ψ e => by simpa only [e] using h.unit ψ

set_option maxHeartbeats 1600000

theorem exists_isSlow [Nonempty ι] {H' : W'.Fibres 𝓖 ι} {Y : B₀.Places P} {C s} {good : IsGood P H' C B₀} {R : Footed 𝓖 Y.model turn} {A₀ : (T.innerBase full).counted.Atlas}
    {π : P → T.P} (f : A₀.model.Hom Y.model ((T.innerBase full).pull · ∘ π)) (eq : R.ready.B = good.fibred Y s)
    (k : ∀ p : ∀ (Q) [Divisors Q] (e) (X₀ : Summit.Model Q e) (pull), X₀.Hom Y.model pull → Prop, p _ _ _ _ f → p _ _ _ _ R.map)
    (dense : ∀ {Δ}, IsPolytope Δ → ∀ ε > 0, ∃ m Q, IsPolytope Q ∧ ∀ p, |Q (A₀.model.val m p) - Δ ((T.innerBase full).counted.val p)| ≤ ε * majorant p)
    (le : ∀ p, majorant (π p) ≤ majorant p) (even : Kept.IsEven H' B₀) (inscribes : Y.model.NearlyContainsPolytopes) (base : ∀ φ i, H'.hom.exp φ (H'.index i) = 0)
    (unit : ∀ ψ : W'.E, (∀ i, ψ (H'.index i) = 0) → ∃ φ, ∀ p, Y.val p ψ = T.val (π p) (full.hom.exp φ)) (exp : ∀ m φ i, (f.exp m φ).1 (H'.index i) = 0)
    (const : ∀ a : Op (T.innerBase full).counted.Ω, ∃ b, f.change.hom (emb _ (T.innerBase full).counted.F a) = emb (Op W'.Ω) W'.F (ofFEmb H'.hom.emb b))
    (box : ∃ x ≥ (0 : ℝ), Y.model.Effective (x • (good.fibred Y s).Z - (T.innerBase full).size ∘ π)) : IsTrueBase full R π ∧ ∃ G, IsSlow H' C R G := by
  let B := T.innerBase full
  obtain ⟨size, comes⟩ : R.size = B.size ∘ π ∧ ∀ u, R.Comes u ↔ ∃ v, B.Descends v ∧ v ∘ π = u :=
    k (fun _ _ _ _ pull _ => pull majorant = B.size ∘ π ∧ ∀ u, (∃ v, IsConvex v ∧ pull v = u) ↔ ∃ v, B.Descends v ∧ v ∘ π = u)
    ⟨congrArg (· ∘ π) Counted.Base.descends_size.pull_eq, fun u => ⟨fun ⟨v, c, e⟩ => ⟨B.pull v, c, e⟩, fun ⟨_, c, e⟩ => ⟨_, c.isConvex, (congrArg (· ∘ π) c.pull_eq).trans e⟩⟩⟩
  have key {u} (h : B.Descends u) (near : ∀ ε > 0, ∃ Δ, IsPolytope Δ ∧ ∀ p, u p - Δ ((T.val p).comp full.hom.exp) ∈ Icc 0 (ε * majorant p)) : R.IsInner (u ∘ π) := by
    refine ⟨(comes _).2 ⟨u, h, rfl⟩, fun ε z => ?_⟩
    obtain ⟨Δ, q, a⟩ := near _ (half_pos z)
    obtain ⟨m, Q, q, b⟩ := k (fun _ _ _ X pull _ => ∃ m Q, IsPolytope Q ∧ ∀ p, |pull (Q ∘ X.val m) p - Δ ((T.val (π p)).comp full.hom.exp)| ≤ ε / 2 * pull majorant p)
      ((dense q _ (half_pos z)).imp fun _ => .imp fun _ => .imp_right fun l p =>
        le_of_eq_of_le (congrArg (|_ - ·|) (congrFun (Counted.Base.pull_toric (B := B) q.toric) (π p)).symm) (B.isPull.abs_sub_le l (π p)))
    refine ⟨_, R.isCharted q, fun p => ?_⟩
    have x : ε * R.size p ≤ ε * majorant (π p) := mul_le_mul_of_nonneg_left (size ▸ B.le (π p)) z.le
    constructor <;> linarith! [(a (π p)).1, (a (π p)).2, abs_le.1 (show _ ≤ ε / 2 * R.size p from b p), mul_le_mul_of_nonneg_left ((le p).trans (Y.model.le_weak p)) z.le]
  have true : IsTrueBase full R π := ⟨size, comes, size ▸ key Counted.Base.descends_size (T.isTame full).below, fun ψ =>
    key (Counted.Base.descends_unit (B := B) ψ) fun ε z => ⟨_, Toric.isPolytope_lin ψ, fun p => mem_of_eq_of_mem (sub_self _) ⟨le_rfl, (mul_pos z (majorant_pos p)).le⟩⟩⟩
  have lower {ψ : W'.E} (z : ∀ i, ψ (H'.index i) = 0) : R.Comes (Y.val · ψ) := let ⟨φ, e⟩ := unit ψ z; funext e ▸ (true.unit φ).1
  have outline := even.exists_outline base good Y s
  rw [← eq] at outline
  obtain ⟨G, a, b, c⟩ := outline
  have small : smallOf R.ready.B = range (emb (C.Field H'.hom) W'.F) := by rw [eq]
  have pads := k (fun _ _ _ X _ f => ∀ m, (∀ φ i, (f.exp m φ).1 (H'.index i) = 0) ∧ (∀ φ, f.change.hom ((X.chart m).x φ) ∈ field G.bottom) ∧
      ∀ᶠ i in late, ∀ b ∈ (X.chart m).base i, f.change.hom b ∈ field G.bottom) fun m => by
    have x (φ) : f.change.hom ((A₀.model.chart m).x φ) ∈ field G.bottom := subset_field _ (.inl (c.ge
      ⟨_, ⟨Submodule.mem_iSup_of_mem m (f.exp m φ).2, exp m φ⟩, (((f.maps m).x φ).trans ((B₀.piece m).x _)).symm⟩))
    refine ⟨exp m, x, ((A₀.piece m).exists_terms.choose_spec 1 one_pos).mono fun i k b i => ?_⟩
    obtain ⟨p, -, rfl⟩ := k.2 b i
    obtain ⟨a, e⟩ := const p.2
    exact mem_of_eq_of_mem ((map_mul ..).trans (congrArg₂ (· * ·) (congrArg _ ((A₀.piece m).x p.1).symm) e))
      ((field G.bottom).mul_mem (x p.1) (subset_field _ (.inr (small.ge ⟨_, C.emb_compatibility H'.hom a⟩))))
  refine ⟨true, G, ⟨(pads · |>.2.1), (pads · |>.2.2), fun _ m => ?_, by rw [eq]; exact fun φ => lower (base φ.1), by rwa [eq, size], true.size, inscribes⟩,
    fun _ _ => by rw [eq], small, fun ψ => Submodule.mem_iSup_of_mem _ (good.stage.choose_spec.1 ψ), a, b, c, lower, (pads · |>.1)⟩
  obtain ⟨ψ, ⟨i, z⟩, rfl⟩ := c.le m
  obtain ⟨m, i⟩ := (Whole.eventually_exponent.1 i).exists
  exact ⟨m, fun a => W'.x (a • ψ), _, ⟨⟨ψ, i⟩, fun _ => (B₀.piece m).x _, rfl⟩, congrArg _ (one_smul ..), lower z⟩

variable [NeZero (2 * frank n - 2)]

theorem welcomes (c : Polytopes.Ready L n) {T : Total c.𝓖 𝓗 S} (full : T.IsFull) (C) (E : Source.Has.Embedding (W := T.source) (𝓖 := c.𝓖) (T.source.has (some true)) c.M (c.Θ.γ 0)) :
    EventuallyHostsWithLines ι (W := T.counted) c full.fibres (T.place · |>.1.chain) C E.hom E.exp 0 := fun P _ d =>
  (eventually_half_cover_condition (P' := P) (d' := d + 1) (ι := ι) c T full C E true).mono fun _ h => h.mono fun _ h good R _ _ _ _ _ k f a b x y => by
    obtain ⟨B, hom, ⟨Z, h⟩, -⟩ := h good R k f a (fun m ψ i => b m ψ i) x y
    exact (Whole.exists_wide B f Z fun j => (h.2.2 j).1.trans (add_zero _)).imp fun _ => .imp_left (Eq.trans · hom)

include full in
theorem exists_averaging_of_slow_atlas {V : Set (Grand.Test (Fin n) ℝ)} {𝓐 : Set (Op (Sht (matrices L) n))} (cV : V.Countable) (c𝓐 : 𝓐.Countable)
    {Γ : Set (Special n)} (count : Γ.Countable) : ∃ (Λ : Subgroup (Special n)) (s : Set (Exponent n)), Countable Λ ∧ s.Countable ∧
    ∀ (E : Submodule ℚ (Exponent n)) (𝓡 : Set (Set (Op (Sht (matrices L) n)))), Countable E ∧ Countable 𝓡 → s ⊆ E →
      ∃ c : Polytopes.Ready L n, c.𝓖 = 𝓖 ∧ V ⊆ c.V ∧ 𝓐 ⊆ c.A ∧ ∀ Γ' ⊆ Γ, ExtendsSlowerAtlas c Λ Γ' 𝓡 E := by
  obtain ⟨𝔾, _, le, -, all⟩ := Polytopes.exists_absorbs (n := n) L (empty_subset _) countable_empty
  obtain ⟨φ₀, -, all⟩ := all 𝓖 (Total.suits full.left (le.trans Blur.True.special_le))
  obtain ⟨c₀, rfl, rfl, -⟩ := all cV c𝓐 ∅
  obtain ⟨θ, sways⟩ := Join.exists_sways (c₀.mem 0)
  obtain ⟨Λ, _, labels⟩ : ∃ Λ : Subgroup (Special n), Countable Λ ∧ Γ ∪ (resGL n ·.toGL) ⁻¹' c₀.𝔾 ⊆ Λ := by
    have := (count.union (Set.Countable.preimage (s := (c₀.𝔾 : Set (GL (Fin n) 𝔸))) c₀.countable Whole.res_injective)).to_subtype
    generalize Γ ∪ _ = s at this ⊢
    exact ⟨.closure s, by simpa only [FreeGroup.closure_eq_range] using! (countable_range (FreeGroup.lift (Subtype.val : s → _))).to_subtype, Subgroup.subset_closure⟩
  refine ⟨Λ, _, ‹_›, Set.Countable.preimage (s := (c₀.V : Set (Grand.Test (Fin n) ℝ))) (f := Exponent.val) c₀.M.countable fun _ _ => Exponent.ext, fun E 𝓡 ⟨few, _⟩ has => ?_⟩
  obtain ⟨c, same, group, eq, sub, sub', absorbs⟩ := all ((cV.insert θ).union (Set.Countable.image (s := (E : Set (Exponent n))) few Exponent.val)) c𝓐 𝓡
  refine ⟨c, eq, fun _ m => sub (.inl (.inr m)), sub', fun _ le => ⟨‹_›, fun _ m => labels (.inl (le m)), fun _ m => labels (.inr (group.le m)),
    ⟨⟨θ, sub (.inl (.inl rfl))⟩, by rwa [c.eq, same, ← c₀.eq]⟩, absorbs, fun ψ m => sub (.inr ⟨ψ, m, rfl⟩), c₀.Θ, funext fun i => by rw [c.terms, c₀.terms, c.eq, c₀.eq, same], fun φ m => ?_⟩⟩
  have term (i) : c₀.Θ.γ i ∈ ↑c₀.V ∩ thetas n := ⟨c₀.terms i ▸ (c₀.γ i).2, c₀.Θ.mem i⟩
  obtain ⟨m, theta⟩ : φ ∈ ↑c₀.V ∩ thetas n := union_subset (range_subset_iff.2 fun x : c.𝔾 × ℕ =>
    mem_inter (c₀.stable ⟨x.1, group.le x.1.2⟩ ⟨_, (term x.2).1⟩) (Polytopes.smul_mem_thetas (Blur.True.absDet_special _ (c.le x.1.2)) (term x.2).2)) c₀.exhausts.le m
  exact ⟨⟨φ - c₀.Θ.γ 0, sub_eq_zero.2 (theta.2.1.trans (term 0).2.2.1.symm), (map_sub Grand.Test.mass ..).trans (sub_eq_zero.2 (theta.2.2.trans (term 0).2.2.2.symm))⟩,
    has (c₀.V.sub_mem m (term 0).1), add_sub_cancel ..⟩

end FormsAsCovers.Summit.Far.Halves
