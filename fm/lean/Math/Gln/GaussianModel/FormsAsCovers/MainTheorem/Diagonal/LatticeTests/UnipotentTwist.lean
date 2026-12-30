import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.TermwiseAgreement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.KoszulProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Diagonal.PartialClassEmbedding

open CategoryTheory GaussianFoundations.Laurent Grand Grand.Variety Grand.Limit RamanujanBound RamanujanBound.Axes Finset Model.Over Tests.Filtration
open scoped ENNReal NNReal

variable {R V : Type} [Ring R] [BigLength R] [AddCommGroup V] [Module R V]

local notation "𝔤" => ParametrisedFamilies.gauge R

theorem Keeps.flaw_eq_add_of_idempotent {r ρ N} {e : Module.End R V} (h : Keeps (spaceDeg r) ρ N) (c : Commutes ρ ρ e) (i : ∀ v, e (e v) = e v) (l : ∀ a, ∀ v ∈ N a, e v ∈ N a) (a) :
    koszulIrregularity ρ N a = koszulIrregularity ρ (N · ⊓ e.ker) a + koszulIrregularity ρ (fun a => (N a).map e) a := by
  have iso : h.mod ≅ (h.ker c).mod ⊞ (h.map c).mod := ShortComplex.Splitting.isoBinaryBiproduct
    (S := .mk ((h.ker c).hom (φ := .id) h (fun _ _ => rfl) fun _ _ => And.left) (h.hom (h.map c) c fun _ v m => ⟨v, m, rfl⟩) (by ext _ v; exact v.2.2))
    ⟨h.hom (φ := 1 - e) (h.ker c) (fun x v => by simp [c x v]) fun a v m => ⟨sub_mem m (l a v m), by simp [i]⟩,
      (h.map c).hom (φ := .id) h (fun _ _ => rfl) fun a => Submodule.map_le_iff_le_comap.2 (l a), by ext _ v; exact sub_eq_self.2 v.2.2,
      by ext _ ⟨_, v, _, rfl⟩; exact i v, by ext _ v; exact sub_add_cancel v.1 (e v)⟩
  simp only [h.koszulIrregularity_eq_total, (h.ker c).koszulIrregularity_eq_total, (h.map c).koszulIrregularity_eq_total, total, Infinity.True.Inverse.Down.kl_iso (one.mapIso iso), Robustness.Ranks.kl_sum, ENNReal.tsum_add]

variable {P : Type} [Divisors P] {d b n : ℕ} {X : Model P d} {H : (convex P).Convex} {T : Test (X.self.all.axes H)} {N : Deg H → Submodule R V} {η : ℝ≥0} {x : ℝ}
  {f g : X.self.Fn →+* Module.End R V} {p : ℕ → Module.End R V}

local notation "𝐡" => Tests.Space.polar H

theorem IsAction.fn (f : X.self.Fn →+* Module.End R V) : IsAction (fun g : Deg H => X.self.all.sec g) (f ∘ X.self.fn) := .of (f.comp X.self.fn)

abbrev acting (f : X.self.Fn →+* Module.End R V) := (IsAction.fn (H := H) f).hom

theorem Test.IsPlain.acts_of_one (plain : T.IsPlain) {ρ : _ →+* Module.End R V} (h : ∀ y : Form (X.self.all.deg H), X.self.all.value y.x = 1 → ρ y.x = 1) : T.Acts ρ :=
  ⟨h _ plain.1 ▸ Function.bijective_id, fun δ z => h _ (plain.2 δ z) ▸ (𝔤).eq_zero fun _ => id⟩

structure Triangular (n : ℕ) (p : ℕ → Module.End R V) (f g : X.self.all.Alg H →+* Module.End R V) (N : Deg H → Submodule R V) : Prop where
  zero : p 0 = 0
  last : p n = 1
  mul (i j v) : p i (p j v) = p (min i j) v
  commute (i s v) : g s (p i v) = p i (g s v)
  same {i v} (s) : p i v = 0 → p (i + 1) (f s v) = p (i + 1) (g s v)
  mem (i a) : ∀ v ∈ N a, p i v ∈ N a
  left : Keeps (X.self.all.deg H) f N
  right : Keeps (X.self.all.deg H) g N
  one (y : Form (X.self.all.deg H)) : X.self.all.value y.x = 1 → f y.x = 1 ∧ g y.x = 1

namespace Triangular

variable {f g : X.self.all.Alg H →+* Module.End R V} (h : Triangular n p f g N)
include h

theorem ker (i) : (p (i + 1)).ker = (p i).ker ⊓ (p (i + 1)).ker := right_eq_inf.2 fun v (z : _ = 0) => by simpa [z] using (h.mul i (i + 1) v).symm

theorem chain {F : Submodule R V → ℝ≥0∞} {G : ℕ → ℝ≥0∞} (e : ∀ i, F (p i).ker = F ((p i).ker ⊓ (p (i + 1)).ker) + G i) : F ⊤ = F ⊥ + ∑ i ∈ range n, G i := by
  have (m : ℕ) : F ⊤ = F (p m).ker + ∑ i ∈ range m, G i := m.rec (by simp [h.zero]) fun m k => by rw [k, e, ← h.ker, sum_range_succ_comm, add_assoc]
  simpa [h.last, Module.End.one_eq_id] using this n

theorem commutes (i) : Commutes g g (p i) := fun _ _ => (h.commute ..).symm

variable [NeZero d] [Algebra ℚ R] (plain : T.IsPlain)
include plain

theorem has_sum {ε : ℕ → ℝ≥0} {u : ℕ → ℝ} (s : ∀ i < n, T.Has g (after d 2 b) (fun a => (N a ⊓ (p i).ker).map (p (i + 1))) (ε i) (u i))
    (l : ∑ i ∈ range n, ε i ≤ η) : T.Has f b N (after d 1 b * (after d 2 b * η)) (∑ i ∈ range n, u i) := by
  have e i s v : p (i + 1) (f s (p (i + 1) v)) = p (i + 1) (f s v) := by
    simpa [h.commute, h.mul, sub_eq_zero] using h.same (i := i) (v := p (i + 1) v - v) s (by simp [h.mul])
  have ex i : ∃ π : X.self.all.Alg H →+* Module.End R V, ∀ s, π s = p (i + 1) * f s + (1 - p (i + 1)) * g s :=
    ⟨.mk' ⟨⟨fun s => p (i + 1) * f s + (1 - p (i + 1)) * g s, by simp⟩, fun s t => by ext v; simp [e, h.commute, h.mul]⟩
    fun s t => by simp only [MonoidHom.coe_mk, OneHom.coe_mk, map_add, mul_add]; exact add_add_add_comm .., fun _ => rfl⟩
  choose π eq using ex
  refine (plain.acts_of_one (h.one · · |>.1)).has_sum (π := π) (ψ := fun i => p (i + 1)) (K := fun i => (p i).ker) (ε := fun i => after d 2 b * ε i) h.left
    ⟨by simp [h.zero], h.ker, fun i _ _ => by simp [eq, e, h.commute, h.mul]⟩ (by simp [h.last, Module.End.one_eq_id]) (fun i l => ?_)
    (by grw [← mul_sum, l])
  have fix a : Set.EqOn (p (i + 1) - p i) id ((N a ⊓ (p i).ker).map (p (i + 1))) := by rintro _ ⟨v, ⟨-, z : _ = 0⟩, rfl⟩; simp [h.mul, z]
  have same a : ((N a ⊓ (p i).ker).map (p (i + 1))).map (p (i + 1) - p i) = _ := SetLike.coe_injective (fix a).image_eq_self
  simpa only [same] using! (s i l).push (b := after d 1 b) (φ := p (i + 1) - p i) (ρ' := π i) ((h.right.ker (h.commutes i)).map (h.commutes _))
    (fun s v => by
      change _ = π i _ (p (i + 1) v - p i v)
      rw [eq, LinearMap.add_apply, Module.End.mul_apply, h.same _ (by simp [h.mul])]; simp [h.commute, h.mul])
    (plain.acts_of_one fun y e => by simp [eq, h.one y e]) fun _ _ => ((𝔤).eq_zero (by rintro v ⟨m, z⟩; exact (fix _ m).symm.trans z)).trans_le zero_le

omit h plain in
variable (d b) in
theorem exists_has : ∃ C : ℕ, ∀ {P R V : Type} [Divisors P] [Ring R] [Algebra ℚ R] [BigLength R] [AddCommGroup V] [Module R V] {X : Model P d} {H} {T : Test (X.self.all.axes H)}
    {n p f g} {N : Deg H → Submodule R V} {η x}, T.IsPlain → Triangular n p f g N → T.Has g C N η x → T.Has f b N (C * η) x := by
  obtain ⟨B, eq⟩ : ∃ B, more d (after d 2 (Test.wider d b)) = B := ⟨_, rfl⟩
  obtain ⟨K, k⟩ : ∃ K : ℝ≥0, ∀ η, after d 1 (Test.wider d b) * (after d 2 (Test.wider d b) * (B * (#(Ioc (d : ℤ) B) * (2 ^ (d + 1) * (3 * d + 5) * η)))) = K * η := by
    simp only [← mul_assoc]; exact ⟨_, fun _ => rfl⟩
  obtain ⟨C, far, cost⟩ := ((Filter.eventually_ge_atTop (B + width d)).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (K + (sumCost d + 1) * (1 + K)))).exists
  refine ⟨C, fun {P R V _ _ _ _ _ _ X H T n p f g N η x} plain h has => ?_⟩
  have fair := (has.isNearlyRegularLattice_of_has h.right).mono (b' := B) (by omega) le_rfl
  let F i a := koszulIrregularity (g.comp (X.self.all.axes H).toSpace.ring) ((fun a => (N a ⊓ (p i).ker).map (p (i + 1))) ∘ (X.self.all.axes H).toSpace.deg) a
  have sum : ∑ i ∈ range n, ∑ a ∈ Ioc (d : ℤ) B, F i a ≤ (#(Ioc (d : ℤ) B) * (2 ^ (d + 1) * (3 * d + 5) * η) : ℝ≥0) := by
    refine sum_comm.trans_le ((sum_le_card_nsmul _ _ _ fun a m => le_trans ?_ (fair.flaw a (mem_Ioc.1 m).1 (mem_Ioc.1 m).2)).trans (by simp))
    simpa only [inf_top_eq] using le_add_self.trans (h.chain (G := (F · a))
      (F := fun K => koszulIrregularity (g.comp (X.self.all.axes H).toSpace.ring) ((N · ⊓ K) ∘ (X.self.all.axes H).toSpace.deg) a) fun i => by
        simp only [← inf_assoc]
        exact ((h.right.ker (h.commutes i)).toSpace _).flaw_eq_add_of_idempotent (fun _ => h.commutes (i + 1) _) (by simp [h.mul]) (fun _ v m => ⟨h.mem _ _ v m.1, by simpa [h.mul] using m.2⟩) a).ge
  have fin := ENNReal.sum_ne_top.1 (ne_top_of_le_ne_top ENNReal.coe_ne_top sum)
  choose! u s using fun i (l : i < n) => (plain.acts_of_one (h.one · · |>.2)).exists_has (b := after d 2 (Test.wider d b)) (η := (∑ a ∈ Ioc (d : ℤ) B, F i a).toNNReal)
    ((h.right.ker (h.commutes i)).map (h.commutes (i + 1))) (eq.symm ▸ ⟨fun n l => ne_top_of_le_ne_top (fair.finite l)
      ((QuaternionForms.Gauge.map_bot ..).trans_le (QuaternionForms.Gauge.mono _ inf_le_left bot_le)), fun a p q =>
        (single_le_sum (f := F i) (by simp) (mem_Ioc.2 ⟨p, q⟩)).trans (ENNReal.coe_toNNReal (fin i (mem_range.2 l))).ge⟩)
  rw [eq] at s
  have all {f} (h : Triangular n p f g N) := h.has_sum plain s ((mul_sum ..).ge.trans (mul_le_mul_right
    ((ENNReal.toNNReal_sum fin).ge.trans ((ENNReal.toNNReal_mono ENNReal.coe_ne_top sum).trans_eq (ENNReal.toNNReal_coe _))) _))
  rw [k] at all
  have l := (has.mono (by omega) le_rfl).unique ((all (f := g) { h with same := fun _ _ => rfl, left := h.right, one := fun y e => by simp [h.one y e] }).mono le_add_self le_rfl)
  refine ((all h).congr (δ := ‖∑ i ∈ range n, u i - x‖₊) le_rfl).mono le_self_add (NNReal.coe_le_coe.1 ?_)
  push_cast at l ⊢
  grw [Real.norm_eq_abs, abs_sub_comm, l, ← cost]; exact le_of_eq (by ring)

end Triangular

structure IsTriangle (n : ℕ) (p : ℕ → Module.End R V) (f g : X.self.Fn →+* Module.End R V) (N : Deg H → Submodule R V) : Prop where
  zero : p 0 = 0
  last : p n = 1
  mul (i j v) : p i (p j v) = p (min i j) v
  commute (i s v) : g s (p i v) = p i (g s v)
  same {i v} (s) : p i v = 0 → p (i + 1) (f s v) = p (i + 1) (g s v)
  mem (i a) : ∀ v ∈ N a, p i v ∈ N a
  left : Keeps (X.self.all.deg H) (acting f) N
  right : Keeps (X.self.all.deg H) (acting g) N

namespace IsTriangle

variable (h : IsTriangle n p f g N)
include h

theorem triangular : Triangular n p (acting f) (acting g) N :=
  have e (f : X.self.Fn →+* Module.End R V) (s) : acting (H := H) f s = f (X.self.fn (X.self.all.value s)) :=
    congr($((IsAction.fn (H := H) f).ext (f := (f.comp X.self.fn).comp X.self.all.value) fun _ _ m => congrArg (f ∘ X.self.fn) (value_of m)) s).symm
  { h with commute := by simp [e, h.commute], same := fun s z => by rw [e, e, h.same _ z], one := by simp +contextual [e] }

theorem missed_le {a} (fin : 𝔤 (N (a + 𝐡)) ⊥ ≠ ∞) : missed f N a ≤ missed g N a := by
  have le {f} (k : Keeps (X.self.all.deg H) (acting f) N) : ⨆ i, (N a).map (f (X.self.fn (X.self.all.value ((X.self.all.axes H).x i)))) ≤ N (a + 𝐡) :=
    iSup_le fun i => Submodule.map_le_iff_le_comap.2 ((IsAction.keeps _).1 k _ ((add_sub_cancel_left a 𝐡).symm ▸ value_mem ((X.self.all.axes H).mem i)))
  have sum B := h.triangular.chain (F := fun K => 𝔤 (B ⊓ K) ⊥) (G := fun i => 𝔤 ((B ⊓ (p i).ker).map (p (i + 1))) ⊥) fun i => by rw [← inf_assoc, add_comm, (𝔤).map_add_ker]
  simp only [inf_top_eq, inf_bot_eq] at sum
  refine ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top fin ((𝔤).mono_left (le h.left)))
    ((((𝔤).add_of_le (le h.left) bot_le).trans ((𝔤).add_of_le (le h.right) bot_le).symm).trans_le (add_le_add le_rfl ?_))
  refine (sum _).trans_le (le_of_le_of_eq (add_le_add le_rfl (sum_le_sum fun i _ => (𝔤).mono_left ?_)) (sum _).symm)
  rintro _ ⟨v, ⟨m, z : _ = 0⟩, rfl⟩
  rw [← sub_zero v, ← z]
  refine (Submodule.mem_comap (f := p (i + 1) ∘ₗ (1 - p i))).1 (SetLike.le_def.1 (iSup_le fun j => Submodule.map_le_iff_le_comap.2 fun w m => ?_) m)
  have z : p i (w - p i w) = 0 := by simp [h.mul]
  refine ⟨_, ⟨Submodule.mem_iSup_of_mem j ⟨_, sub_mem m (h.mem i a w m), rfl⟩, ?_⟩, (h.same _ z).trans (by simp [h.commute])⟩
  obtain _ | i := i
  exacts [by simp [h.zero], (h.same _ ((h.triangular.ker i).le z).1).trans (by rw [← h.commute, z, map_zero])]

end IsTriangle

theorem ev_central (x : Subring.center X.self.Ring) : (fun n => ev (x.1 n)) = x := funext fun n => congrFun (X.self.hasSwaps.fix _ x) n

theorem exists_axis (i) : ∃ x : Subring.center X.self.Ring, x.1 ∈ X.self.all.sec (𝐡).1 ∧ (X.self.all.axes H).x i = X.self.all.of 𝐡 x :=
  let ⟨x, _, m, k⟩ := (X.self.all.exists_params (g' := 𝐡) H.2).choose_spec.2.1; ⟨x i, m i, k i⟩

theorem ev_axes (i) : ev (X.self.fn (X.self.all.value ((X.self.all.axes H).x i))) = X.self.fn (X.self.all.value ((X.self.all.axes H).x i)) := by
  obtain ⟨x, m, e⟩ := exists_axis (X := X) (H := H) i
  rw [e, value_of m]; exact Near.Lift.fixed_of_central (fn_central x) _

theorem Test.Has.even (h : T.Has (acting f) b N η x) (plain : T.IsPlain) : T.Has (acting (f.comp (ev : X.self.Fn →+* _))) b N η x := by
  let φ : X.self.all.Map X.self.all H H := ⟨.id _, RingHom.compLeft ev ℕ, fun {a s} m => by
    obtain ⟨γ, e⟩ : ∃ γ : GaussianFoundations.Laurent.Sym, γ • s = fun n => ev (s n) := (QuaternionForms.exists_move_eq GaussianFoundations.TestsBoundedBy.even s).imp fun _ e =>
      e.symm.trans (funext fun n => QuaternionForms.map_move _ (fun s : X.self.Ring => s n) (fun _ _ => rfl) s)
    obtain ⟨u, p, v, q, -, k⟩ := X.self.hasSwaps γ s
    simpa only [k, e, zero_add, add_zero] using! X.self.all.mul (X.self.all.mul p m) q⟩
  have fix {a : Deg H} (x : Subring.center X.self.Ring) (m : x.1 ∈ X.self.all.sec a) : φ.alg (X.self.all.of a x) = X.self.all.of a x := (φ.alg_of m).trans (congrArg _ (ev_central x))
  have axes i : φ.alg ((X.self.all.axes H).x i) = (X.self.all.axes H).x i := let ⟨x, m, e⟩ := exists_axis i; e ▸ fix x m
  rw [acting, ← IsAction.ext (f := (acting f).comp φ.alg) _ fun _ s m => (congrArg _ (φ.alg_of m)).trans (((IsAction.fn f).hom_of (φ.mem m)).trans
    (congrArg f (move_mk ..).symm))]
  exact h.comp ⟨φ.alg_mem, rfl, fun i => (axes i).symm ▸ (X.self.all.axes H).central i, fun i => ⟨1, Ideal.subset_span ⟨i, (axes i).trans (pow_one _).symm⟩⟩⟩ fun δ z => by
    rw [← of_value (T.ξ δ).mem, plain.2 δ z]; exact fix 1 (Set.mem_of_eq_of_mem (plain.2 δ z).symm (value_mem (T.ξ δ).mem))

end FormsAsCovers.Summit.Diagonal.PartialClassEmbedding
