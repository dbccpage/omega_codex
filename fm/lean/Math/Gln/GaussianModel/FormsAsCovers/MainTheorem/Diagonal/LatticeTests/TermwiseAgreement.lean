import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.WideRingLatticeAction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.ChangeOfRing

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Diagonal.PartialClassEmbedding

open GaussianFoundations.Laurent Grand Grand.Variety Grand.Limit RamanujanBound RamanujanBound.Axes Filter Topology Model.Over Tests.Filtration
open scoped ENNReal NNReal

variable {R V P : Type} [Ring R] [BigLength R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [Divisors P] {d b : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex}
  {T : Test (X.self.all.axes H)} {M N : Deg H → Submodule R V} {η : ℝ≥0} {x δ : ℝ} {y : X.self.flat.Fn →+* Module.End R V} (big : X.IsBig H)

local notation "𝔤" => ParametrisedFamilies.gauge R
local notation "𝐡" => Tests.Space.polar H

instance : X.self.wide.IsWhole := ⟨rfl⟩

theorem proper_of {A A' : Type} [Ring A] [Ring A'] {F : Tests.Filtration (convex P) d A} {F' : Tests.Filtration (convex P) d A'} [F.IsWhole] {f : F.Map F' H H} (h : f.IsProper)
    (e : f.deg = .id _) : Proper (F'.axes H) (F.axes H) f.alg := ⟨fun g x m => by simpa [e] using f.alg_mem g x m, rfl, h.axes.central, h.axes.noZero⟩

omit [NeZero d] in
theorem fn_central (x : Subring.center X.self.Ring) : X.self.fn x ∈ Subring.center _ :=
  Subring.mem_center_iff.2 ((UltraPower.mk_surjective late).forall.2 fun a => (Commute.map (Subring.mem_center_iff.1 x.2 a) X.self.fn).eq)

variable (X H) in
theorem proper_constantSectionMap : Proper (X.self.wide.axes H) (X.self.all.axes H) (X.self.constantSectionMap H).alg := proper_of (X.self.isProper_constantSectionMap H) rfl

variable (X H) in
theorem proper_term : Proper (X.self.wide.axes H) (X.self.all.axes H) (termMap X H).alg := by
  have f := X.self.isProper_flat H
  obtain ⟨y, chart, h⟩ := exists_spread X H.2
  refine ⟨(termMap X H).alg_mem, rfl, fun i y => ?_, fun j => Model.pow_mem_trans f.commute_x ((X.self.wide.axes H).central j) (f.axes.noZero j) fun j =>
    Model.pow_mem_trans (fun i => f.commute (g := 𝐡) (h i).1) (f.commute_x j) ⟨d + 1, ?_⟩ fun i => ?_⟩
  · obtain ⟨x, -, m, k⟩ := (X.self.all.exists_params (g' := 𝐡) H.2).choose_spec.2.1
    rw [show (X.self.all.axes H).x i = _ from k i, Map.alg_of (g := 𝐡) _ (m i)]
    exact (Subring.mem_center_iff.1 (X.self.wide.cen _ ⟨_, central_map (termwise X) (fn_central (x i))⟩).2 y).symm
  · obtain ⟨s, m, e⟩ := exists_of (SetLike.pow_mem_graded (d + 1) ((X.self.flat.all.axes H).mem j))
    obtain ⟨b, p, rfl⟩ := Model.exists_sum_of_koszul (N := fun j => X.self.flat.all.sec (0 + j • H.1)) (X.self.flat.sec_le (zero_add _).ge m)
      fun _ => koszul_of_isChart chart (zero_mem (convex P).Convex)
    replace p i : b i ∈ X.self.flat.all.sec ↑(d • 𝐡) := X.self.flat.sec_le (zero_add _).le (p i)
    rw [← map_pow, ← e, succ_nsmul, of_sum (g := d • (X.self.flat.all.axes H).h + (X.self.flat.all.axes H).h) fun i _ => X.self.flat.all.mul (p i) (h i).1]
    refine Ideal.mem_comap.1 (Ideal.sum_mem _ fun i _ => ?_)
    rw [of_mul (p i) (show _ ∈ X.self.flat.all.sec (𝐡).1 from (h i).1) (show _ = d • (X.self.flat.all.axes H).h + (X.self.flat.all.axes H).h from rfl)]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_comap.2 (Ideal.subset_span ⟨i, rfl⟩))
  obtain ⟨n, z, m, e⟩ := h i
  rw [show (X.self.flatMap H).alg (X.self.flat.all.of 𝐡 (y i)) = (termMap X H).alg (X.self.all.of 𝐡 z) by
    rw [Map.alg_of (g := 𝐡) _ n, Map.alg_of (g := 𝐡) _ m, ← e]; exact congrArg _ (termwise_fn z).symm]
  exact ((X.self.all.rich H).irrelevant 1 one_pos (X.self.all.of 𝐡 z) (by rw [one_smul]; exact of_mem ..)).imp fun _ m => by
    simpa only [map_pow, Ideal.map_span, ← Set.range_comp] using! Ideal.mem_map_of_mem (termMap X H).alg m

theorem IsAction.res {w : _ → Module.End R V} (k : IsAction (fun g : Deg H => X.self.wide.sec g) w) (f : X.self.all.Map X.self.wide H H) :
    IsAction (fun g : Deg H => X.self.all.sec g) (w ∘ f.ring) := k.comp _ fun a => ⟨f.deg a, fun _ => f.mem⟩

include big

theorem IsAction.transfer {w : _ → Module.End R V} (k : IsAction (fun g : Deg H => X.self.wide.sec g) w) (p : T.IsPlain) (keeps : Keeps (X.self.wide.deg H) k.hom N)
    {f g : X.self.all.Map X.self.wide H H} (u : Proper (X.self.wide.axes H) (X.self.all.axes H) f.alg) (v : Proper (X.self.wide.axes H) (X.self.all.axes H) g.alg)
    (h : T.Has (k.res f).hom (Test.next d b) N η x) (e : f.deg = .id _ := by rfl)
    (e' : g.deg = .id _ := by rfl) : T.Has (k.res g).hom b N (Test.next d b * η) x := by
  have eq (f : X.self.all.Map X.self.wide H H) : k.hom.comp f.alg = (k.res f).hom := IsAction.ext _ fun _ _ m => (congrArg _ (f.alg_of m)).trans (k.hom_of (f.mem m))
  rw [← eq] at h ⊢
  have one {a : Deg H} (m : 1 ∈ X.self.wide.sec a) := (k.hom_of m).trans k.one
  have cen (a : Deg H) z : Commute (X.self.wide.of a 1) z := (Subring.mem_center_iff.1 (X.self.wide.cen a 1).2 z).symm
  refine h.transfer (X.self.wide.rich H) u v keeps ⟨⟨𝐡, _, of_mem .., cen 𝐡⟩, rfl, one (X.self.wide.one big.nonneg)⟩ fun δ z => ?_
  have m := p.2 δ z ▸ value_mem (T.ξ δ).mem
  rw [← of_value (T.ξ δ).mem, p.2 δ z, f.alg_of m, g.alg_of m, map_one, map_one, e', ← e]
  exact ⟨rfl, one (map_one f.ring ▸ f.mem m), cen _⟩

theorem IsLimit.keeps_wide (h : IsLimit (y ∘ X.self.seq) N) : Keeps (X.self.wide.deg H) (IsAction.of y).hom (plus N) := (IsAction.keeps _).2 fun _ _ _ m =>
  let ⟨_, t, _, b, e⟩ := exists_den big m
  Submodule.map_le_iff_le_comap.1 (h.keeps_fraction big t b ((map_mul y ..).symm.trans (congrArg y e)))

variable {op : (ℕ × ℕ × ℕ → X.self.Ring) → Module.End R V} (hM : IsLimit op M) (hN : IsLimit (y ∘ X.self.seq) N) (pos : 0 < δ)
  (agree : ∀ a : Deg H, ∀ s ∈ X.self.all.sec a, ∀ τ β, AreSections τ → AreSections β → (termMap X H).ring s * X.self.seq τ = X.self.seq β → y ((termMap X H).ring s) * op τ = op β)
include hM agree

theorem IsLimit.keeps_term : Keeps (X.self.all.deg H) ((IsAction.of y).res (termMap X H)).hom (plus M) := (IsAction.keeps _).2 fun _ _ s m =>
  let ⟨_, t, _, b, e⟩ := exists_den big (fn_mem m)
  Submodule.map_le_iff_le_comap.1 (hM.keeps_fraction big t b (agree _ s m _ _ (areSections t.fat) (areSections b) e))

include hN pos

theorem IsLimit.gauge_le (first : 𝔤 (N 0) (M 0) ≤ η) (margin : ∀ n ≤ b, 𝔤 (N (n • 𝐡 + δ • 𝐡)) (N (n • 𝐡)) ≤ η)
    (spans : ∀ n < b + d, missed (fun s => y (mk₃ fun _ => s)) N (n • 𝐡 - d • 𝐡) ≤ η) : 𝔤 (plus N (b • 𝐡)) (plus M (b • 𝐡)) ≤ 4 * (d + 2) ^ (b + d) * η := by
  let ρ := (IsAction.of (sec := fun g : Deg H => X.self.wide.sec g) y).hom
  have eq (f : X.self.all.Map X.self.wide H H) : ρ.comp f.alg = ((IsAction.of y).res f).hom :=
    IsAction.ext _ fun _ _ m => (congrArg ρ (f.alg_of m)).trans ((IsAction.of y).hom_of (f.mem m))
  let G := gen (X.self.wide.deg H) ρ (N (-(d • 𝐡))) (-(d • 𝐡))
  replace margin n (l : n ≤ b) : 𝔤 (plus N (n • 𝐡)) (N (n • 𝐡)) ≤ η := by grw [plus_le N _ pos, (𝔤).closure_left, margin n l]
  have old := gauge_spans (b := b + d) (M := fun n => N (n • 𝐡 - d • 𝐡)) (N := fun n => G (n • 𝐡 - d • 𝐡)) (η := η)
    (fun i => y (X.self.steady (X.self.all.value ((X.self.all.axes H).x i))))
    (((𝔤).eq_zero fun v m => by simpa using mem_gen (ρ := ρ) (a := -(d • 𝐡)) (c := -(d • 𝐡)) (x := 1) (by simpa using SetLike.one_mem_graded (X.self.wide.deg H)) m).trans_le zero_le)
    (fun n i => ((IsAction.of y).hom_of (F := X.self.wide) (g := 𝐡) (steady_mem (value_mem ((X.self.all.axes H).mem i)))) ▸ keeps_gen.map_le (by simpa [add_smul] using of_mem ..))
    fun n l => by rw [succ_nsmul, add_sub_right_comm]; exact spans n l
  have p := proper_term X H
  have new := gauge_spans (b := b) (M := fun n => G (n • 𝐡)) (N := fun n => plus M (n • 𝐡)) (η := η + η) (fun i => ρ.comp (termMap X H).alg ((X.self.all.axes H).x i))
    (((𝔤).mono_left (gen_le fun _ m v o => hN.keeps_wide big m v (hN.le_plus big _ o))).trans (((𝔤).triangle ..).trans
      (add_le_add (margin 0 zero_le) (by grw [← hM.le_plus big, zero_smul, first]))))
    (fun n i => eq _ ▸ (hM.keeps_term big agree).map_le (by simpa [add_smul] using! (X.self.all.axes H).mem i)) fun n _ =>
      ((𝔤).eq_zero (succ_nsmul 𝐡 n ▸ gen_spans (X.self.wide.rich H) (p.axes (X.self.wide.rich H)) (X.self.wide.rich H).mem
        (show n • 𝐡 - -(d • 𝐡) - d • 𝐡 ∈ _ by simpa using! nsmul_mem (X.self.wide.rich H).mem n))).trans_le zero_le
  rw [add_smul, add_sub_cancel_right] at old
  have one : (1 : ℝ≥0∞) ≤ d + 2 := le_add_left one_le_two
  grw [(𝔤).triangle _ (G (b • 𝐡)), (𝔤).triangle _ (N (b • 𝐡)), old, new, (margin b le_rfl).trans (le_mul_of_one_le_left' (one_le_pow₀ (n := b + d) one)),
    pow_le_pow_right₀ one (b.le_add_right d)]
  exact le_of_eq (by ring)

omit big hM hN agree pos in
variable (d) in
abbrev after (k b : ℕ) : ℕ := k.rec b fun _ => Test.next d

omit big hM hN agree pos in
theorem lt_next (b) : b + d < Test.next d b := by have := Test.le_next (r := d) (b := b); have := le_width (r := d); grind

omit big hM hN agree pos in
theorem le_after (k) : b ≤ after d k b := Nat.rec (motive := fun j => b ≤ after d j b) le_rfl (fun _ l => (l.trans (Nat.le_add_right ..)).trans (lt_next _).le) k

omit big hM hN agree pos in
variable (d b) in
irreducible_def agreementCostConst : ℕ :=
  after d 1 b * (after d 2 b * (after d 3 b * (after d 4 b * 2 + (4 * (d + 2) ^ (after d 3 b + d) + 1)))) + (4 * (d + 2) ^ (after d 3 b + d) + 1)

omit big hM hN agree pos in
theorem IsAction.hat {u : _ → Module.End R V} (h : IsAction (fun g : Deg H => X.self.all.sec g) u) : IsAction (fun g : Deg H => X.self.all.sec g) fun s => hatEnd R V (u s) :=
  ⟨(congrArg _ h.one).trans (hatEnd R V).map_one, fun p q => (congrArg _ (h.add p q)).trans ((hatEnd R V).map_add ..), fun p q => (congrArg _ (h.mul p q)).trans ((hatEnd R V).map_mul ..)⟩

omit hN pos in
theorem IsLimit.has_plus (p : T.IsPlain) (h : T.Has ((IsAction.of y).res (termMap X H)).hom (after d 3 b) (plus M) η x)
    (act : IsAction (fun g : Deg H => X.self.all.sec g) fun s => op fun _ => s) : T.Has act.hom b (plus M) (after d 1 b * (after d 2 b * (after d 3 b * η))) x := by
  obtain ⟨W, w, wide, ι, null, ⟨L, keeps, same⟩, on⟩ := hM.exists_wide big
  have comm {u : _ → Module.End R V} (h : IsAction (fun g : Deg H => X.self.all.sec g) u) : Commutes h.hom h.hat.hom (toHat R V) := h.commutes h.hat fun _ s _ => hat_toHat (u s)
  have term : Commutes (wide.res (termMap X H)).hom ((IsAction.of y).res (termMap X H)).hat.hom ι := IsAction.commutes _ _ fun a s m => by
    obtain ⟨τ, t, β, b, e⟩ := exists_den big ((termMap X H).mem m)
    exact on (a := a) ((termMap X H).mem m) t b e (agree a s m τ β (areSections t.fat) (areSections b) e)
  have old : Commutes (wide.res (X.self.constantSectionMap H)).hom act.hat.hom ι := IsAction.commutes _ _ fun a s m =>
    on (a := a) (β := fun _ => s) (g := op fun _ => s) (steady_mem m) (.one big) (NearSection₂.of_mem big fun _ => m) (by rw [map_one, mul_one]; rfl) (by rw [hM.one, mul_one])
  replace h := (h.map (comm _) (p.acts _) null_toHat.1).near (N' := fun a => (L a).map ι) (δ := 0) fun _ _ => ⟨((𝔤).eq_zero (same _).2).le, (same _).1.le⟩
  replace h := h.pull (b := after d 2 b) ((wide.res (termMap X H)).keeps.2 fun _ _ _ m => wide.keeps.1 keeps _ ((termMap X H).mem m)) term (p.acts _)
    fun _ _ => ((𝔤).mono_left inf_le_right).trans (null.trans_le zero_le)
  replace h := (wide.transfer (b := after d 1 b) big p keeps (proper_term X H) (proper_constantSectionMap X H) h).map old (p.acts _) null
  replace h := h.near (N' := fun a => (plus M a).map (toHat R V)) (δ := 0) fun _ _ => ⟨(same _).1.le, ((𝔤).eq_zero (same _).2).le⟩
  rw [add_zero, add_zero] at h
  exact h.pull (act.keeps.2 fun _ _ _ m => Submodule.map_le_iff_le_comap.1 (hM.keeps_plus big (NearSection₂.of_mem big fun _ => m))) (comm _) (p.acts _)
    fun _ _ => ((𝔤).mono_left inf_le_right).trans (null_toHat.1.trans_le zero_le)

theorem IsLimit.has (p : T.IsPlain) (k : Matches (after d 4 b) δ η (fun s => y (mk₃ fun _ => s)) M N)
    (size : ∀ n ≤ after d 4 b, 𝔤 (M (n • 𝐡 + δ • 𝐡)) ⊥ ≤ η + 𝔤 (N (n • 𝐡)) ⊥)
    (h : T.Has ((IsAction.of y).res (X.self.constantSectionMap H)).hom (after d 4 b) N η x) (act : IsAction (fun g : Deg H => X.self.all.sec g) fun s => op fun _ => s) :
    T.Has act.hom b (fun g => M (g + δ • 𝐡)) (agreementCostConst d b * η) x := by
  have far : after d 3 b + d < after d 4 b := lt_next _
  obtain ⟨K, eq⟩ : ∃ K : ℕ, 4 * (d + 2) ^ (after d 3 b + d) = K := ⟨_, rfl⟩
  have le n (l : n ≤ after d 3 b) : 𝔤 (plus N (n • 𝐡)) (plus M (n • 𝐡)) ≤ K * η := by
    grw [hM.gauge_le big hN pos agree k.first (fun n _ => k.margin n (by omega)) fun n _ => k.spans n (by omega), ← eq]; norm_cast; gcongr; all_goals omega
  have size n (l : n ≤ after d 3 b) : 𝔤 (M (n • 𝐡 + δ • 𝐡)) ⊥ ≤ η + 𝔤 (plus N (n • 𝐡)) ⊥ := by grw [size n (by omega), ← hN.le_plus big]
  have ge n (l : n ≤ after d 3 b) : 𝔤 (plus M (n • 𝐡)) (plus N (n • 𝐡)) ≤ K * η + η := ENNReal.le_of_add_le_add_right (hN.finite_plus (n • 𝐡)) <| by
    grw [(𝔤).swap bot_le bot_le, le n l, plus_le M _ pos, (𝔤).closure_left, size n l, add_assoc]
  have margin n (l : n ≤ after d 4 b) : 𝔤 (N (n • 𝐡)) (plus N (n • 𝐡)) ≤ η ∧ 𝔤 (plus N (n • 𝐡)) (N (n • 𝐡)) ≤ η :=
    ⟨((𝔤).eq_zero (hN.le_plus big _)).trans_le zero_le, by grw [plus_le N _ pos, (𝔤).closure_left, k.margin n l]⟩
  have last n (l : n ≤ after d 3 b) : 𝔤 (plus M (n • 𝐡)) (M (n • 𝐡 + δ • 𝐡)) ≤ η + K * η ∧ 𝔤 (M (n • 𝐡 + δ • 𝐡)) (plus M (n • 𝐡)) ≤ η + K * η := by
    refine ⟨((𝔤).le_closure_iff.1 (plus_le M _ pos)).trans_le zero_le, ENNReal.le_of_add_le_add_right (hM.finite_plus (n • 𝐡)) ?_⟩
    grw [← (𝔤).closure_left (M _), (𝔤).add_of_le (plus_le M _ pos) bot_le, (𝔤).closure_left, size n l, (𝔤).triangle (plus N _) (plus M (n • 𝐡)), le n l, add_assoc]
  replace h : T.Has ((IsAction.of y).res (termMap X H)).hom (after d 3 b) (plus N) (after d 4 b * (η + η)) x :=
    (IsAction.of y).transfer big p (hN.keeps_wide big) (proper_constantSectionMap X H) (proper_term X H) (h.near (N' := plus N) margin)
  replace h := hM.has_plus big agree p (h.near (N' := plus M) (δ := K * η + η) fun n l => ⟨(le n l).trans (le_self_add (b := (η : ℝ≥0∞))), ge n l⟩) act
  exact (h.near (N' := fun g => M (g + δ • 𝐡)) (δ := η + K * η) fun n l => last n (l.trans (le_after 3))).mono le_rfl (le_of_eq (by rw [agreementCostConst_def, eq]; push_cast; ring))

end FormsAsCovers.Summit.Diagonal.PartialClassEmbedding
