import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Graded.GenericFlag
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Graded.StepSum
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.ChangeOfRing

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Seeds PartialClassEmbedding PartialClassEmbedding.Test Finset Tests.Filtration
open scoped ENNReal NNReal Pointwise

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {H : (convex P).Convex} {T : Test (X.self.all.axes H)} {δ : ℝ} {m : ℝ≥0}

local notation "𝔽" => X.self.Fn

theorem exists_trans {i j : Site ↪ Site} (h : Set.range i ⊆ .range j) : ∃ k : Site ↪ Site, i = k.trans j := by
  choose k e using Set.range_subset_iff.1 h
  exact ⟨⟨k, fun a b h => i.injective (by rw [← e, h, e])⟩, by ext; exact (e _).symm⟩

theorem move_axis (j i) : (move j <| X.self.all.value ((X.self.all.axes H).x i) ·) = X.self.all.value ((X.self.all.axes H).x i) := by
  obtain ⟨x, -, m, e⟩ := (X.self.all.exists_params (g' := (convex P).polar H) H.2).choose_spec.2.1
  rw [show X.self.all.value ((X.self.all.axes H).x i) = _ from (congrArg _ (e i)).trans (value_of (m i))]
  exact funext fun n => smul_center (Subring.mem_center_iff.2 fun a => congrFun (Subring.mem_center_iff.1 (x i).2 fun _ => a) n) _

section
variable {R N : Type} [Ring R] [BigLength R] [AddCommGroup N] [Module R N] {Z : Deg H → Submodule R N}

theorem PartialClassEmbedding.Test.Has.move {C η a} {u : 𝔽 → Module.End R N} {k : IsAction (secs X) u} (h : T.Has (k.exact H 1).hom C Z η a) (plain : T.IsPlain) (j)
    (l : IsAction (fun g : Deg H => X.self.all.sec g) (u <| QuaternionForms.move j <| X.self.fn ·)) : T.Has l.hom C Z η a := by
  let f : X.self.all.Map X.self.all H H := ⟨.id _, (moveHom j).compLeft ℕ, fun {_ s} m =>
    let ⟨g, e⟩ := exists_move_on j (Set.countable_range s); Set.mem_of_eq_of_mem (funext fun n => e _ ⟨n, rfl⟩) (X.self.hasSwaps.copy g m)⟩
  have same {g x} (m : x ∈ X.self.all.deg H g) (e : f.ring (X.self.all.value x) = X.self.all.value x) : f.alg x = x := by
    nth_rw 1 [← of_value m, f.alg_of (value_mem m), e]; exact of_value m
  have axes (i) := same ((X.self.all.axes H).mem i) (move_axis j i)
  convert h.comp (φ := f.alg) ⟨fun _ _ => f.alg_mem _ _, rfl, fun i => (axes i).symm ▸ (X.self.all.axes H).central i, fun i => ⟨1, Ideal.subset_span ⟨i, by simp [axes]⟩⟩⟩
    fun δ z => same (T.ξ δ).mem (by rw [plain.2 δ z, map_one]) using 1
  exact (IsAction.ext _ fun g s m => by rw [RingHom.comp_apply, f.alg_of m, IsAction.hom_of _ (f.mem m)]; exact congrArg u (move_mk j s).symm).symm

theorem Fits.move {C η y ℓ a} (h : Fits T C δ m η y Z ℓ a) (plain : T.IsPlain) (j) : Fits T C δ m η (y.comp (moveHom j)) Z ℓ a :=
  ⟨fun _ _ _ m => h.1 _ (smul_mem_sections₃ _ m), h.2.move (k := .of y) plain j _, h.3, h.4, h.5, fun n l => by
    simpa only [missed, RingHom.comp_apply, moveHom_apply, fun i => (move_mk j _).trans (congrArg X.self.fn (move_axis (H := H) j i))] using h.6 n l⟩

end

structure IsCell (F₀ : Subring X.F) (β : Set (𝔽 →ₒ 𝔽)) : Prop where
  torus : Nonempty (Torus X F₀)
  tight : ∀ a ∈ F₀, IsTight (X.self.embed a)
  copy (γ : 𝔖) : ∀ a ∈ F₀, γ • a ∈ F₀
  mem : ∀ h ∈ β, ∀ s ∈ allDegreeSections X, h s ∈ allDegreeSections X
  const (c) : ∀ h ∈ β, h (X.self.embed (emb X.k X.F c)) = X.self.embed (emb X.k X.F c)

structure IsTame (F₀ : Subring X.F) (φ : 𝔽 →ₒ 𝔽) : Prop where
  mem {D s} : s ∈ secs X D → φ s ∈ allDegreeSections X
  fixed : ∀ a ∈ F₀, φ (X.self.embed a) ∈ X.self.embed '' F₀
  const (c) : ∃ b, φ (X.self.embed (emb X.k X.F c)) = X.self.embed (emb X.k X.F b)

def Zone.of (i : Site ↪ Site) (ψ : 𝔽 →ₒ 𝔽) (mem : ∀ {D s}, s ∈ secs X D → ψ s ∈ allDegreeSections X) : Zone X (.range i) :=
  ⟨(moveHom i).comp ψ.toRingHom, (lies_range i <| ψ ·), fun m => copy_mem_allDegreeSections _ (mem m), fun γ z => by simp [QuaternionForms.move, ← map_smul, smul_center z]⟩

variable [NeZero d]

variable (d) in
def Ranges (b K K' : ℕ) : Prop := ∃ C C' C'', letI c (C : ℕ) := (C + 1) * many d C
  (next d (next d b) ≤ C ∧ HasAgreeingTests d (next d (next d b)) C) ∧ (c C ≤ C' ∧ HasAgreeingTests d (c C) C') ∧ (K ≤ C'' ∧ HasAgreeingTests d K C'') ∧
    K = next d b * (next d (next d b) * (c C * (6 + (c C + 1) * (1 + c C' * 6)))) ∧ many d C + many d C' + c C'' * 6 ≤ K'

theorem exists_ranges (h : ∀ b, ∃ C, b ≤ C ∧ HasAgreeingTests d b C) (b) : ∃ K K', Ranges d b K K' := by
  choose C h using h; exact ⟨_, _, _, _, _, h _, h _, h _, rfl, le_rfl⟩

namespace Pairing
variable {k : Type} {S : Pairing X} [OpField k] [Consts k S.Φ] [Serves k S.Φ] {V : Set S.U} {C : S.Contacts} {F₀ : Subring X.F} {β : Set (X.self.Fn →ₒ X.self.Fn)} {t ε : ℝ} {b K K' : ℕ}

open Classical in
theorem IsGood.works (free : S.IsFree) (plain : S.IsPlain k V) (cell : IsCell F₀ β) {φ} (tame : IsTame F₀ φ) {R N : Type} [Ring R] [Algebra ℚ R] [BigLength R] [AddCommGroup N]
    [Module R N] [Module S.Φ N] [SMulCommClass S.Φ R N] {Q : S.Product R N} {B c} (flat : Q.IsFlat (ParametrisedFamilies.gauge R) B c) (simple : T.IsPlain) {θ s ζ} (suits : Suits T b K δ m θ s (m * ζ))
    (far : b ≤ K) {i L h W W'} (good : S.IsGood i L (s.image (.map fun p => (φ (X.self.embed p.1), φ p.2))) ζ h W W') (label : h ∈ β) {r : ℝ≥0} (rank : Rk W W' = r)
    (mem : ∀ l ∈ s, ∀ p ∈ l, ∃ D, p.2 ∈ secs X D) {η Z ℓ a core} (fits : Fits T (many d K) δ m η ((Module.toModuleEnd R N).comp (S.ι.comp (h.comp φ)).toRingHom) Z ℓ a)
    (full : ∀ g, S.IsFull (Z g)) (inside : Q.prod (L ∩ W) (Z 0) ≤ core) :
    Q.Fills H (.of i φ tame.mem) δ core η ℓ b ((K + 1) * many d K) W W' r ∧ Q.Passes T (.of i φ tame.mem) δ core η ℓ (r * a) b ((K + 1) * many d K) θ W W' r := by
  have moved : Fits T (many d K) δ m η (S.inY R N ((moveHom i).comp (h.comp φ).toRingHom)) Z ℓ a := by
    convert ((fits.move simple TestsBoundedBy.even).move simple TestsBoundedBy.even).move simple i using 1
    exact RingHom.ext fun s => congrArg (Module.toModuleEnd R N) (by simp [ev, move_hom])
  have key {f M} (x : Q.Starts (.of i φ tame.mem) δ core η ℓ W W' r f M) :=
    good.toIsStep.has Q free flat simple suits far (j := .of i φ tame.mem) (k := .of i (h.comp φ) fun m => cell.mem _ label _ (tame.mem m)) (fun c => by
        obtain ⟨b, e⟩ := tame.const c
        change S.x (QuaternionForms.move i (φ _)) = S.y (QuaternionForms.move i (h (φ _)))
        rw [e, cell.const b _ label, ← move_hom S.x, ← move_hom S.y, show X.self.embed (emb X.k X.F b) = _ from (emb_mk₂ fun _ => b).symm, plain.agree])
      rank good.basis (fun p m => by
        have := good.rank_error_le _ (mem_image_of_mem _ m)
        rw [← enorm_norm, ← φ.rank_map, enorm_norm, map_list_sum φ]
        simpa only [move_slip_eq_sum, residue, List.map_map, Function.comp_def, map_mul] using! this) mem moved full x.lattice x.sub x.pos x.error
      ((Gauge.mono_left _ (le_inf inside (Q.prod_mono Set.inter_subset_right le_top))).trans x.first) x.size
  simp only [← mul_assoc, ← Nat.cast_add_one, ← Nat.cast_mul] at key
  exact ⟨fun _ _ x => (key x).1, fun _ _ _ x l => (key x).2 fun n o => l n (o.trans (Nat.le_mul_of_pos_left _ K.succ_pos))⟩

set_option maxHeartbeats 400000 in
theorem Contacts.HasLayers.exists_closed (layers : C.HasLayers (X.self.embed '' F₀) β) (free : S.IsFree) (plain : S.IsPlain k V) (cell : IsCell F₀ β) (ranges : Ranges d b K K')
    (halves : C.Halves t) (pos : 0 < ε) : ∃ D, IsConvex D ∧ ∀ ⦃H⦄ (T : Test (X.self.all.axes H)), X.IsBig H → T.IsPlain → ∀ δ > 0, ∀ m ⦃φ⦄, IsTame F₀ φ → ∀ ⦃s : C.State⦄ ⦃μ⦄,
      s.Keeps (t • X.first) μ 0 → ∃ (A : _) (j : Zone X A) (θ : _) (n : ℕ) (ρ : ℕ → ℝ≥0) (g : ℕ → β) (U : _), letI r := ∑ i ∈ range n, ρ i
        Twist.IsUnipotent θ ∧ (∃ i, ∀ a, j.hom a = move (.trans i TestsBoundedBy.even) (φ a)) ∧ S.Off A s.p.ker ∧ μ ≤ r + 3 * .ofReal ε ∧
        s.p.ker ≤ U ∧ Rk.Closed U ∧ (∃ W ≥ S.all, S.IsStep (.range TestsBoundedBy.even) W U ∧ S.Off A U) ∧
        r ≤ Rk (S.gen (t • X.first)) U ∧ ∀ {R N : Type} [Ring R] [Algebra ℚ R] [BigLength R] [AddCommGroup N] [Module R N] [Module S.Φ N] [SMulCommClass S.Φ R N]
          {Q : S.Product R N} {B c}, Q.IsFlat (ParametrisedFamilies.gauge R) B c → ∀ ⦃core η ℓ⦄ ⦃a : _ → ℝ⦄, (∀ h ∈ β, ∃ Z, Fits T K' δ m η ((Module.toModuleEnd R N).comp (S.ι.comp (h.comp φ)).toRingHom) Z ℓ (a h) ∧
            (∀ g, S.IsFull (Z g)) ∧ Q.prod ((S.poly D D : Set S.E) • S.lat (t • X.first)) (Z 0) ≤ core) →
              ∀ W ≤ U, S.Off A W → Q.Fills H j δ core η ℓ K K' S.all W r ∧ Q.Passes T j δ core η ℓ (∑ i ∈ range n, ρ i * a (g i)) b K θ S.all W r := by
  classical
  refine (layers.exists_flag free plain (Set.forall_mem_image.2 cell.tight) (fun γ => Set.forall_mem_image.2 fun a m => ⟨_, cell.copy γ a m, map_smul ..⟩) halves.pos pos).imp
    fun D ⟨cv, flag⟩ => ⟨cv, fun H T big simple δ pδ m φ tame s μ keeps => ?_⟩
  obtain ⟨C₁, C₂, C₃, ⟨far₁, twins₁⟩, ⟨far₂, twins₂⟩, ⟨far₃, twins₃⟩, eK, top⟩ := ranges
  beta_reduce at top
  obtain ⟨torus⟩ := cell.torus
  obtain ⟨θ, s₁, ζ₁, z₁, unipotent, mem₁, suits₁⟩ := twins₁ torus big simple δ pδ m
  obtain ⟨θ₂, s₂, ζ₂, z₂, -, mem₂, suits₂⟩ := twins₂ torus big simple δ pδ m
  obtain ⟨θ₃, s₃, ζ₃, z₃, -, mem₃, suits₃⟩ := twins₃ torus big simple δ pδ m
  obtain ⟨J, sub, large⟩ := s.exists_point free halves
  obtain ⟨i, n, U, U', h, even, all, first, anti, base, off, good, rank⟩ := flag J ((s₁ ∪ s₂ ∪ s₃).image (.map fun p => (φ (X.self.embed p.1), φ p.2)))
    (forall_mem_image.2 fun l x => List.forall_mem_map.2 fun p y => (forall_mem_union.2 ⟨forall_mem_union.2 ⟨mem₁, mem₂⟩, mem₃⟩ l x p y).imp (tame.fixed _) (·.elim fun _ => tame.mem))
    (min (min ζ₁ ζ₂) ζ₃ / m) (by simp [z₁.ne', z₂.ne', z₃.ne'])
  obtain ⟨W, W', all, first, anti, base, off, good, rank⟩ : ∃ W W' : ℕ → _, S.all ≤ W 0 ∧ W 0 ≤ Rk.closure (S.all ⊔ S.ideal J.N) ∧ Antitone W ∧ Rk.closure (S.ideal J.N) ≤ W n ∧
      (∀ k, W n ≤ W k ∧ S.Off (.range i) (W k)) ∧ (∀ k < n, W (k + 1) ≤ W' k ∧ S.IsGood i ((S.poly D D : Set S.E) • S.lat (t • X.first))
        ((s₁ ∪ s₂ ∪ s₃).image (.map fun p => (φ (X.self.embed p.1), φ p.2))) (min (min ζ₁ ζ₂) ζ₃ / m) (h k) (W k) (W' k)) ∧
          Rk S.all (S.ideal J.N) ≤ ∑ k ∈ range n, Rk (W k) (W' k) + 3 * .ofReal ε :=
    ⟨(Rk.closure <| U ·), (Rk.closure <| U' ·), all.trans (Rk.le_closure _), Rk.closure_mono first, fun _ _ l => Rk.closure_mono (anti l), Rk.closure_mono base,
      fun k => (off k).imp Rk.closure_mono .closure, fun k l => (good k l).imp Rk.closure_mono .closure, by simpa only [Rk.closure_left, Rk.closure_right] using rank⟩
  let r (i) := (Rk (W i) (W' i)).toNNReal
  have eq (i) (l : i < n) : Rk (W i) (W' i) = r i := (ENNReal.coe_toNNReal (good i l).2.finite).symm
  have sum : ∑ i ∈ range n, Rk (W i) (W' i) = ↑(∑ i ∈ range n, r i) := by push_cast; exact sum_congr rfl fun i m => eq i (mem_range.1 m)
  have bot : S.Off (.range i) s.p.ker := .of_lies fun f m => (s.on.rel f m).mono (disjoint_halves.mono even s.subset).subset_compl_left
  have step {A} (l : A ⊆ Set.range TestsBoundedBy.even) := (J.isStep free l (.sup ⟨fun m _ => m⟩ (J.off l)) (J.off l) le_rfl le_sup_right le_rfl).closure
  refine ⟨_, Zone.of i φ tame.mem, θ, n, r, h, _, unipotent, ⟨_, fun a => congrArg (QuaternionForms.move · (φ a)) (exists_trans even).choose_spec⟩, bot, sum ▸ (large μ keeps).trans rank, (ideal_mono sub).trans (Rk.le_closure _), Rk.closed_closure _,
    ⟨_, le_sup_left.trans (Rk.le_closure _), step le_rfl, (step even).bot⟩, ?_,
    fun {R N _ _ _ _ _ _ _ Q B c} flat core η ℓ a calm O low bot => ?_⟩
  · grw [← sum, sum_le_sum fun i m => Rk.anti_right (good i (mem_range.1 m)).1, Rk.sum_chain anti, first, ← base, Rk.closure_left, Rk.closure_right, Rk.closure_right, Rk.sup_self, J.rank_le]
  choose Z fits full inside using fun k => calm _ (h k).2
  replace inside (k) : Q.prod ((S.poly D D : Set S.E) • S.lat (t • X.first) ∩ W k) (Z k 0) ≤ core ⊓ Q.whole S.all ⊓ Q.whole (W k) :=
    le_inf ((Q.prod_mono Set.inter_subset_left le_rfl).trans (le_inf (inside k) (Q.prod_mono (Set.smul_subset_iff.2 fun _ x _ y =>
      free.poly_mem cv x _ (gen_le_all (convex_first X halves.pos.le) (lat_subset y))) le_top))) (Q.prod_mono Set.inter_subset_right le_top)
  have each {b C θ s ζ} (suits : Suits T b C δ m θ s ζ) (far : b ≤ C) (o : many d C ≤ K') (sub : s ⊆ s₁ ∪ s₂ ∪ s₃) (small : min (min ζ₁ ζ₂) ζ₃ ≤ ζ) (k) (l : k < n) :=
    IsGood.works free plain cell tame flat simple (suits.mono (ENNReal.mul_div_le.trans small)) far
      { (good k l).2 with rank_error_le := fun p m => (good k l).2.rank_error_le p (image_subset_image sub m) } (h k).2 (eq k l)
      (fun l x p y => (forall_mem_union.2 ⟨forall_mem_union.2 ⟨mem₁, mem₂⟩, mem₃⟩ l (sub x) p y).2) ((fits k).mono o) (full k) ((inside k).trans inf_le_left)
  have flag : Q.IsFlag (A := .range i) (core ⊓ Q.whole S.all) η ℓ n W W' O r :=
    ⟨anti, fun k => (low.trans base).trans (off k).1, bot, (off · |>.2), fun k l => (good k l).imp_right (·.bot), fun k l => by
      grw [← inside, ← flat.positive _ _ (full k 0), (fits k).large 0 bot_le, zero_smul, mul_add, ← eq k l]; gcongr ?_ * _ + _
      refine ENNReal.le_of_forall_pos_le_add fun ε z _ => ?_
      obtain ⟨β, e⟩ := (good k l).2.basis (ε := ε) (by simpa using z.ne')
      grw [e, β.le]; gcongr Rk ?_ _ + _; exact Submodule.span_le.2 (Set.range_subset_iff.2 fun l => Submodule.smul_mem _ _ (Submodule.subset_span (β.mem l)))⟩
  have starts {f} {M : Deg H → _} (x : Q.Starts (Zone.of i φ tame.mem) δ core η ℓ S.all O (∑ i ∈ range n, r i) f M) :
      Q.Starts (Zone.of i φ tame.mem) δ (core ⊓ Q.whole S.all) η ℓ (W 0) O (∑ i ∈ range n, r i) f M :=
    ⟨x.1, fun g => (x.2 g).trans (Q.whole_mono all), x.3, x.4, (Gauge.mono_left _ inf_le_left).trans x.5, x.6⟩
  have nonneg := smul_nonneg pδ.le big.nonneg
  have short := le_many (d := d) (C := C₁)
  have last : many d C₃ ≤ (C₃ + 1) * many d C₃ := Nat.le_mul_of_pos_left _ C₃.succ_pos
  refine ⟨fun f M x k l => (flag.fills nonneg (fun k l => (each suits₃ far₃ (by omega) subset_union_right (min_le_right ..) k l).1) (starts x) k l).trans
    (add_le_add le_rfl (ENNReal.coe_le_coe.2 (mul_le_mul_left (Nat.cast_le.2 (by omega)) _))), fun o f M x => ?_⟩
  rw [eK]
  exact flag.passes nonneg simple ((far₁.trans C₁.le_succ).trans (Nat.le_mul_of_pos_right _ (by omega)))
    (fun k l => (each suits₂ far₂ (by omega) (subset_union_right.trans subset_union_left) (min_le_of_left_le (min_le_right ..)) k l).1)
    (fun k l => (each suits₁ far₁ (by omega) (subset_union_left.trans subset_union_left) (min_le_of_left_le (min_le_left ..)) k l).2) o (starts x)

theorem Contacts.HasLayers.exists_passes (layers : C.HasLayers (X.self.embed '' F₀) β) (free : S.IsFree) (plain : S.IsPlain k V) (cell : IsCell F₀ β) (ranges : Ranges d b K K')
    (halves : C.Halves t) (pos : 0 < ε) : ∃ D, IsConvex D ∧ ∀ ⦃H⦄ (T : Test (X.self.all.axes H)), X.IsBig H → T.IsPlain → ∀ δ > 0, ∀ m ⦃φ⦄, IsTame F₀ φ → ∀ ⦃s : C.State⦄ ⦃μ⦄,
      s.Keeps (t • X.first) μ 0 → ∃ (A : _) (j : Zone X A) (θ : _) (n : ℕ) (ρ : ℕ → ℝ≥0) (g : ℕ → β), letI r := ∑ i ∈ range n, ρ i
        Twist.IsUnipotent θ ∧ (∃ i, ∀ a, j.hom a = move (.trans i TestsBoundedBy.even) (φ a)) ∧ S.Off A s.p.ker ∧ μ ≤ r + 3 * .ofReal ε ∧
        r ≤ Rk (S.gen (t • X.first)) s.p.ker ∧ ∀ {R N : Type} [Ring R] [Algebra ℚ R] [BigLength R] [AddCommGroup N] [Module R N] [Module S.Φ N] [SMulCommClass S.Φ R N]
          {Q : S.Product R N} {B c}, Q.IsFlat (ParametrisedFamilies.gauge R) B c → ∀ ⦃core η ℓ⦄ ⦃a : _ → ℝ⦄, (∀ h ∈ β, ∃ Z, Fits T K' δ m η ((Module.toModuleEnd R N).comp (S.ι.comp (h.comp φ)).toRingHom) Z ℓ (a h) ∧
            (∀ g, S.IsFull (Z g)) ∧ Q.prod ((S.poly D D : Set S.E) • S.lat (t • X.first)) (Z 0) ≤ core) →
              Q.Fills H j δ core η ℓ K K' S.all s.p.ker r ∧ Q.Passes T j δ core η ℓ (∑ i ∈ range n, ρ i * a (g i)) b K θ S.all s.p.ker r :=
  (layers.exists_closed free plain cell ranges halves pos).imp fun _ => .imp_right fun h _ T big simple δ z m _ tame _ _ keeps =>
    let ⟨A, j, θ, n, ρ, g, _, a, b, off, c, le, _, _, rank, h⟩ := h T big simple δ z m tame keeps
    ⟨A, j, θ, n, ρ, g, a, b, off, c, rank.trans (Rk.anti_right le), fun flat _ _ _ _ calm => h flat calm _ le off⟩

end Pairing

end FormsAsCovers.Summit.Diagonal
