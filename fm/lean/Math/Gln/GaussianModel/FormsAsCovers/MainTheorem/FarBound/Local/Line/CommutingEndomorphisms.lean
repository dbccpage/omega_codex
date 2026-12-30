import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.WideRounding

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset Filter Tests.Filtration Robustness.Ranks GaussianFoundations.Laurent
open GenericFibreTheory.Rational (Spaces)
open Grand.Limit (Divisors)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Grand.GradedComplexes (Kills)
open MonoidAlgebra (single)
open scoped Grand.GradedComplexes

section
variable {P A σ : Type} [Ring A] [CommMonoid σ] {S : Tests.Space P} {d : ℕ} {F : Tests.Filtration S d A} [F.IsWhole] {H : S.Convex} {U : AddSubgroup A} {p : MonoidAlgebra A σ}

variable (σ) in
def allIn (U : AddSubgroup A) : AddSubgroup (MonoidAlgebra A σ) where
  carrier := {p | ∀ m, p.coeff m ∈ U}
  zero_mem' _ := U.zero_mem
  add_mem' a b m := U.add_mem (a m) (b m)
  neg_mem' a m := U.neg_mem (a m)

theorem single_allIn {s} (h : s ∈ U) (m : σ) : single m s ∈ allIn σ U := fun n => by by_cases e : m = n <;> simp [e, h]

theorem sum_coeff {t : Finset σ} (l : p.coeff.support ⊆ t) : ∑ m ∈ t, single m (p.coeff m) = p :=
  (Finsupp.sum_of_support_subset _ l single (by simp)).symm.trans p.sum_coeff_single

theorem allIn_induction {q : MonoidAlgebra A σ → Prop} (h : p ∈ allIn σ U) (one : ∀ m, ∀ s ∈ U, q (single m s))
    (add : ∀ a ∈ allIn σ U, ∀ b ∈ allIn σ U, q a → q b → q (a + b)) : q p :=
  sum_coeff (p := p) le_rfl ▸ (sum_induction _ (fun a => a ∈ allIn σ U ∧ q a) (fun a b u v => ⟨add_mem u.1 v.1, add a u.1 b v.1 u.2 v.2⟩)
    ⟨zero_mem _, by simpa using one 1 0 (zero_mem _)⟩ fun m _ => ⟨single_allIn (h m) m, one m _ (h m)⟩).2

def monomial (m : σ) (x : Subring.center A) : Subring.center (MonoidAlgebra A σ) :=
  ⟨single m x, Subring.mem_center_iff.2 fun p => (MonoidAlgebra.single_commute (.all m) (fun s => (Subring.mem_center_iff.1 x.2 s).symm) p).symm⟩

theorem coeff_koszul (x : Fin d → Subring.center A) (c : _ → MonoidAlgebra A σ) (T m) : (Koszul.d (monomial (1 : σ) <| x ·) c T).coeff m = Koszul.d x (c · |>.coeff m) T := by
  let π : MonoidAlgebra A σ →+ A := .mk' (·.coeff m) fun _ _ => rfl
  rw [Koszul.d_apply, Koszul.d_apply]
  exact (map_sum π ..).trans (sum_congr rfl fun i _ => (π.map_zsmul ..).trans (congrArg _ (MonoidAlgebra.coeff_single_one_mul (c (T.erase i)) (x i).1 m)))

set_option maxHeartbeats 600000 in
variable (F σ) in
def polys : Tests.Filtration S d (MonoidAlgebra A σ) where
  sec D := allIn σ (F.sec D)
  one p := single_allIn (F.one p) 1
  mul {D D' _ t} a b := allIn_induction (q := (· * t ∈ allIn σ (F.sec (D + D')))) a (fun m s u => allIn_induction (q := (single m s * · ∈ allIn σ (F.sec (D + D')))) b
    (fun _ _ v => by simpa using single_allIn (F.mul u v) _) fun _ _ _ _ => by rw [mul_add]; exact add_mem) fun _ _ _ _ => by rw [add_mul]; exact add_mem
  X := 0
  mem := AddSubgroup.zero_mem _
  IsChart L y := ∃ x, F.IsChart L x ∧ (∀ i, (x i).1 ∈ F.sec L) ∧ y = (monomial 1 <| x ·)
  params {L} l := by
    classical
    obtain ⟨x, chart, mem, ex⟩ := F.params l
    refine ⟨_, ⟨x, chart, mem, rfl⟩, fun i => single_allIn (mem i) 1, fun Q q c _ h _ z => ?_⟩
    have key := coeff_koszul (σ := σ) x
    choose b f u _ e using fun m => ex Q q (c · |>.coeff m) 0 (h · m) (fun _ => zero_mem _) (funext fun T => by simp [← key, z])
    refine ⟨fun T => ∑ m ∈ univ.biUnion (c · |>.coeff.support), single m (b m T), 0, fun T => sum_mem fun m _ => single_allIn (u m T) m, fun _ => zero_mem _, ?_⟩
    ext T m
    rw [zero_smul, add_zero, key]
    by_cases k : ∃ T, (c T).coeff m ≠ 0
    · simpa [Finsupp.single_apply, k, IsWhole.zero] using congrFun (e m) T
    · refine .trans (congrArg (Koszul.d x · T) (show _ = 0 from funext fun _ => ?_)) (.trans (by simp) (not_exists_not.1 k T).symm)
      simp [Finsupp.single_apply, k]
  skoda {U V s} u v h := by
    choose a p b q _ _ e using fun m => F.skoda u v (h m)
    simp only [IsWhole.zero, zero_smul, add_zero] at e
    exact ⟨∑ m ∈ s.coeff.support, _, sum_mem fun m _ => single_allIn (p m) m, ∑ m ∈ s.coeff.support, _, sum_mem fun m _ => single_allIn (q m) m, 0, zero_mem _, by
      simp only [zero_smul, add_zero, ← sum_add_distrib, ← MonoidAlgebra.single_add, e, sum_coeff le_rfl]⟩

instance : (polys σ F).IsWhole := ⟨rfl⟩

variable (F H σ) in
abbrev toPolys : F.Map (polys σ F) H H := ⟨.id _, MonoidAlgebra.singleOneRingHom, (single_allIn · 1)⟩

theorem isProper_toPolys : (toPolys σ F H).IsProper := ⟨(monomial 1 · |>.2), by
  obtain ⟨_, ⟨x, -, mem, rfl⟩, -, ex⟩ := (polys σ F).params H.2
  refine ⟨d + 1, x, mem, fun s m => ?_⟩
  obtain ⟨b, p, e⟩ := Summit.Model.exists_sum_of_koszul (x := (monomial (1 : σ) <| x ·)) (N := fun j => (polys σ F).sec (0 + j • H.1)) (by rwa [zero_add]) fun c h z => by
    obtain ⟨b, _, p, -, e⟩ := ex 0 (zero_mem _) c 0 h (fun _ => zero_mem _) (by simpa)
    exact ⟨b, p, by simpa [IsWhole.zero] using e⟩
  exact ⟨b, by simpa [succ_nsmul] using! p, e⟩⟩

section
variable {C : Type*} [Category C] [Abelian C] (M : GrMod (F.deg H) C) (e : σ →* End M) {a b : S.under H}

def polyAct (a b : S.under H) (p : MonoidAlgebra A σ) : M.obj a ⟶ M.obj b := p.coeff.sum fun m s => GrMod.Hom.app (e m) a ≫ M.act a b (F.of (b - a) s)

theorem of_zero' (g : S.under H) : F.of g 0 = 0 := by simpa using of_add (F := F) (g := g) (zero_mem _) (zero_mem _)

theorem polyAct_single (m s) : polyAct M e a b (single m s) = GrMod.Hom.app (e m) a ≫ M.act a b (F.of (b - a) s) := Finsupp.sum_single_index (by simp [of_zero'])

theorem polyAct_add {p q} (u : p ∈ allIn σ (F.sec ↑(b - a))) (v : q ∈ allIn σ (F.sec ↑(b - a))) : polyAct M e a b (p + q) = polyAct M e a b p + polyAct M e a b q := by
  classical
  have sum {r : MonoidAlgebra A σ} (l : r.coeff.support ⊆ p.coeff.support ∪ q.coeff.support) : polyAct M e a b r = _ := Finsupp.sum_of_support_subset _ l _ (by simp [of_zero'])
  rw [sum (r := p + q) Finsupp.support_add, sum subset_union_left, sum subset_union_right, ← sum_add_distrib]
  exact sum_congr rfl fun m _ => by simp [of_add (u m) (v m)]

abbrev polyMod : GrMod ((polys σ F).deg H) C := .mk' M.obj (fun a b x _ => polyAct M e a b ((polys σ F).value x))
  (fun _ _ _ _ p q => by rw [RingHom.map_add, polyAct_add M e (value_mem p) (value_mem q)])
  (fun _ _ => by rw [RingHom.map_one, MonoidAlgebra.one_def, polyAct_single, sub_self, of_one, M.act_one, e.map_one]; exact Category.id_comp _)
  fun a b c x y p q _ => by
    rw [RingHom.map_mul]
    have mul {p q} := (polys σ F).mul_mem_sub (a := a) (b := b) (c := c) (s := p) (t := q)
    refine allIn_induction (q := fun r => polyAct M e a c (_ * r) = polyAct M e a b r ≫ _) (value_mem p) (fun m s u => ?_) fun _ u _ v i j => by
      rw [mul_add, polyAct_add M e (mul u (value_mem q)) (mul v (value_mem q)), i, j, polyAct_add M e u v, Preadditive.add_comp]
    refine allIn_induction (q := fun r => polyAct M e a c (r * _) = _ ≫ polyAct M e b c r) (value_mem q) (fun n t v => ?_) fun _ v _ w i j => by
      rw [add_mul, polyAct_add M e (mul (single_allIn u m) v) (mul (single_allIn u m) w), i, j, polyAct_add M e v w, Preadditive.comp_add]
    simp only [MonoidAlgebra.single_mul_single, polyAct_single, Category.assoc]
    rw [reassoc_of% GrMod.Hom.comm (e n) a b, act_of M u v, e.map_mul]; exact Category.assoc ..

theorem polyMod_act {g : S.under H} {s} (u : s ∈ F.sec g) (m a b) :
    (polyMod M e).act a b ((polys σ F).of g (single m s)) = GrMod.Hom.app (e m) a ≫ M.act a b (F.of g s) := by
  obtain rfl | n := eq_or_ne g (b - a)
  · exact (GrMod.mk'_act (of_mem ..)).trans (by rw [value_of (F := polys σ F) (single_allIn u m), polyAct_single])
  rw [GrMod.act_of_ne _ (of_mem ..) (mt eq_sub_of_add_eq n), M.act_of_ne (of_mem ..) (mt eq_sub_of_add_eq n), comp_zero]

theorem polyMod_act_toPolys {g x} (m : x ∈ F.deg H g) (a b) : (polyMod M e).act a b ((toPolys σ F H).alg x) = M.act a b x := by
  obtain ⟨s, n, rfl⟩ := exists_of m
  rw [Map.alg_of _ n]; exact (polyMod_act M e n 1 a b).trans (by rw [e.map_one]; exact Category.id_comp _)

def polyIso : (toPolys σ F H).res (polyMod M e) ≅ M := Hom.isoMk' (fun _ => .refl _) fun a b _ m =>
  (Category.comp_id _).trans (((polyMod M e).restrict_act _ _ (toPolys σ F H).alg_mem m).trans ((polyMod_act_toPolys M e m a b).trans (Category.id_comp _).symm))

end

variable [MulSemiringAction Sym A]

instance instMulSemiringActionSymMonoidAlgebra : MulSemiringAction Sym (MonoidAlgebra A σ) where
  smul_one _ := by simp [MonoidAlgebra.one_def]
  smul_mul g p q := by
    have e (p : MonoidAlgebra A σ) : g • p = MonoidAlgebra.mapRingHom σ (MulSemiringAction.toRingHom _ A g) p := by ext; simp
    simp only [e, map_mul]

theorem lies_coeff {T} (h : Lies T p) (m) : Lies T (p.coeff m) := let ⟨U, a, b, h⟩ := h; ⟨U, a, b, fun g k => congr(($(h g k)).coeff m)⟩

instance instNominalMonoidAlgebra [Nominal A] : Nominal (MonoidAlgebra A σ) := ⟨fun p => by
  choose T _ c l using ‹Nominal A›.1
  exact ⟨_, Set.subset_univ _, p.coeff.finite_range.countable.biUnion fun a _ => c a, fun g k => by ext m; exact l _ g fun t i => k t (Set.mem_biUnion ⟨m, rfl⟩ i)⟩⟩

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Tests Tests.Filtration in
open GaussianFoundations.TestsBoundedBy (even odd) in
theorem moves_of_swaps [Nominal A] (swaps : ∀ (γ : GaussianFoundations.Laurent.Sym) (s : A), ∃ θ ∈ F.sec 0, ∃ θ' ∈ F.sec 0, θ * θ' = 1 ∧ θ' * θ = 1 ∧ θ * s * θ' = γ • s)
    (comm : ∀ {S} {a b : A}, Lies S a → Lies Sᶜ b → Commute a b) (H : S.Convex) : Nonempty (Rate.Moves (F.deg H) .univ) := by
  have key (J : Site ↪ Site) {g : S.under H} {s} (m : s ∈ F.sec g) : move J s ∈ F.sec g ∧
      ∃ θ ∈ F.deg H 0, ∃ θ' ∈ F.deg H 0, θ * θ' = 1 ∧ θ' * θ = 1 ∧ θ * F.of g s * θ' = F.of g (move J s) := by
    obtain ⟨γ, e⟩ := exists_move_eq J s
    obtain ⟨θ, a, θ', b, i, j, k⟩ := swaps γ s
    have n : θ * s ∈ F.sec g := by simpa using F.mul a m
    rw [e, ← k]
    exact ⟨by simpa using F.mul n b, _, of_mem 0 θ, _, of_mem 0 θ', by rw [← of_mul (g := 0) (g' := 0) a b (add_zero _), i, of_one],
      by rw [← of_mul (g := 0) (g' := 0) b a (add_zero _), j, of_one], by rw [← of_mul (g := 0) a m (zero_add _), ← of_mul (g' := 0) n b (add_zero _)]⟩
  let f : F.Map F H H := ⟨.id _, moveHom even, fun m => (key even m).1⟩
  refine ⟨f.alg, f.alg_mem _ _, fun z => ?_, fun _ e => ?_⟩
  · classical
    rw [← DirectSum.sum_support_decompose (F.deg H) z.1, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    obtain ⟨s, m, e⟩ := exists_of (DirectSum.decompose (F.deg H) z.1 g).2
    obtain ⟨θ, a, θ', -, i, -, k⟩ := (key even m).2
    rw [e, (Frame.commute_decompose a (Subring.mem_center_iff.1 z.2 θ) g).eq, mul_assoc, i, mul_one] at k
    exact (e ▸ f.alg_of m).trans k.symm
  obtain ⟨s, m, rfl⟩ := exists_of e
  obtain ⟨n, θ, a, θ', b, i, j, k⟩ := key odd m
  refine ⟨θ, a, θ', b, i, j, fun x => k ▸ ?_⟩
  induction x using DirectSum.Decomposition.inductionOn (F.deg H) with
  | zero => simp
  | add _ _ a b => exact map_add f.alg .. ▸ a.add_right b
  | homogeneous x =>
    obtain ⟨t, m, e⟩ := exists_of x.2
    have l := (key even m).1
    rw [← e, f.alg_of m]
    refine (of_mul n l rfl).symm.trans (.trans (congrArg _ (comm (lies_move odd (Nominal.lies s)) ((lies_move even (Nominal.lies t)).mono ?_)).eq)
      (of_mul l n (add_comm ..)))
    rintro _ ⟨_, -, rfl⟩ ⟨_, -, e⟩; exact TestsBoundedBy.even_ne_odd _ _ e.symm

end

variable {P R σ : Type} [Divisors P] [CommMonoid σ] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} [Ring R] [BigLength R]

open QuaternionForms Grand Grand.Variety in
variable (Y H σ) in
def polyMoves : Rate.Moves ((polys σ Y.all).deg H) .univ := Nonempty.some <| moves_of_swaps (F := polys σ Y.all) (fun γ p => by
  obtain ⟨s, all⟩ := Set.countable_iff_exists_subset_range.1 p.coeff.finite_range.countable
  have this n : ∃ θ : (UltraPower Y.K Grand.Variety.late)ˣ, ∀ j, Grand.Variety.emb _ _ θ.1 * s j n = γ • s j n * Grand.Variety.emb _ _ θ.1 := by
    obtain ⟨_, ⟨θ, rfl⟩, -, e⟩ := Serves.out (K := UltraPower Y.K Grand.Variety.late) γ ∅ (s · n) Set.countable_empty (by simp)
    exact ⟨θ, e⟩
  choose θ e using this
  have i : Y.const (θ · |>.1) * Y.const (θ · |>.2) = 1 := by rw [← map_mul, ← Y.const.map_one]; exact congrArg _ (funext (θ · |>.3))
  have j : Y.const (θ · |>.2) * Y.const (θ · |>.1) = 1 := funext fun n => mul_eq_one_symm (congrFun i n)
  refine ⟨_, single_allIn (Y.const_mem_sec (θ · |>.1)) 1, _, single_allIn (Y.const_mem_sec (θ · |>.2)) 1, by rw [MonoidAlgebra.single_mul_single, i, mul_one]; rfl,
    by rw [MonoidAlgebra.single_mul_single, j, mul_one]; rfl, ?_⟩
  ext m : 2
  obtain ⟨j, k⟩ := all ⟨m, rfl⟩
  rw [MonoidAlgebra.coeff_mul_single_one, MonoidAlgebra.coeff_single_one_mul, ← k, show Y.const (θ · |>.1) * s j = γ • s j * Y.const (θ · |>.1) from funext (e · j), mul_assoc, i, mul_one, k]; rfl)
  (fun {_ p q} a b => sum_coeff (p := p) le_rfl ▸ sum_coeff (p := q) le_rfl ▸ .sum_left _ _ _ fun m _ => .sum_right _ _ _ fun n _ =>
    MonoidAlgebra.single_commute_single (.all ..) (Language.Thick.commute_tower Y.tower (lies_coeff a m) (lies_coeff b n))) H

end FormsAsCovers.Summit.Far.Line
