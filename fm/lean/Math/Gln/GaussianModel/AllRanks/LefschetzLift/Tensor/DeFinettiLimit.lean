import Gln.GaussianModel.AllRanks.LefschetzLift.Tensor.DeFinettiSubspaces
import Gln.GaussianModel.QuaternionForms.Rings.TensorPowers

noncomputable section
namespace Grand.Lift
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter RamanujanBound RamanujanBound.DeFinettiTheory
open GaussianFoundations.Laurent (Op OpField Lies Sym exists_lies)
open QuaternionForms (NRing)

inductive Test (𝔄 J : Type)
  | ran (x : 𝔄)
  | ker (x : 𝔄)
  | slot (s : Site) (t : J)
  | inf (A B : Test 𝔄 J)
  | sup (A B : Test 𝔄 J)

variable {𝔄 J : Type} {S T I : Set Site} {A : Test 𝔄 J}

namespace Test

@[simp] def val {L : Type} [Lattice L] (r k : 𝔄 → L) (Z : Site → J → L) : Test 𝔄 J → L
  | ran x => r x
  | ker x => k x
  | slot s t => Z s t
  | inf A B => A.val r k Z ⊓ B.val r k Z
  | sup A B => A.val r k Z ⊔ B.val r k Z

@[simp] def prob (r : 𝔄 → ℝ) (z : J → ℝ) : Test 𝔄 J → ℝ
  | ran x => r x
  | ker x => 1 - r x
  | slot _ t => z t
  | inf A B => A.prob r z * B.prob r z
  | sup A B => A.prob r z + B.prob r z - A.prob r z * B.prob r z

variable [NRing 𝔄] (g : Laurent.Sym)

def copy : Test 𝔄 J → Test 𝔄 J
  | ran x => ran (g • x)
  | ker x => ker (g • x)
  | slot s t => slot (g s) t
  | inf A B => inf A.copy B.copy
  | sup A B => sup A.copy B.copy

instance : MulAction Laurent.Sym (Test 𝔄 J) where
  smul := copy
  one_smul A := show A.copy 1 = A by induction A <;> simp [copy, *]
  mul_smul g h A := show A.copy _ = (A.copy h).copy g by induction A <;> simp [copy, mul_smul, *]

@[simp] theorem smul_ran (x) : g • (ran x : Test 𝔄 J) = ran (g • x) := rfl
@[simp] theorem smul_ker (x) : g • (ker x : Test 𝔄 J) = ker (g • x) := rfl
@[simp] theorem smul_slot (s t) : g • (slot s t : Test 𝔄 J) = slot (g s) t := rfl
@[simp] theorem smul_inf (A B : Test 𝔄 J) : g • inf A B = inf (g • A) (g • B) := rfl
@[simp] theorem smul_sup (A B : Test 𝔄 J) : g • sup A B = sup (g • A) (g • B) := rfl

inductive Once (I : Set Site) : Set Site → Test 𝔄 J → Prop
  | ran {S : Set Site} {x} : Lies S x → Once I S (ran x)
  | ker {S : Set Site} {x} : Lies S x → Once I S (ker x)
  | slot {S : Set Site} {s t} : s ∈ I → s ∈ S → Once I S (slot s t)
  | inf {S T U : Set Site} {A B} : Once I S A → Once I T B → Disjoint S T → S ⊆ U → T ⊆ U → Once I U (inf A B)
  | sup {S T U : Set Site} {A B} : Once I S A → Once I T B → Disjoint S T → S ⊆ U → T ⊆ U → Once I U (sup A B)

theorem Once.mono (h : Once I S A) (l : S ⊆ T) : Once I T A := by
  obtain a | a | ⟨a, b⟩ | ⟨a, b, d, p, q⟩ | ⟨a, b, d, p, q⟩ := h
  exacts [.ran (a.mono l), .ker (a.mono l), .slot a (l b), .inf a b d (p.trans l) (q.trans l), .sup a b d (p.trans l) (q.trans l)]

theorem Once.smul (h : Once I S A) (m : ∀ s ∈ I, g s ∈ I := by simp) : Once I (g '' S) (g • A) := by
  induction h with
  | ran a => exact .ran (a.image g)
  | ker a => exact .ker (a.image g)
  | slot a b => exact .slot (m _ a) ⟨_, b, rfl⟩
  | inf _ _ d p q a b => exact .inf a b (Set.disjoint_image_of_injective g.injective d) (Set.image_mono p) (Set.image_mono q)
  | sup _ _ d p q a b => exact .sup a b (Set.disjoint_image_of_injective g.injective d) (Set.image_mono p) (Set.image_mono q)

theorem Once.eventually (h : Once I S A) : ∀ᶠ I : Finset Site in atTop, Once I S A := by
  induction h with
  | ran a => exact .of_forall fun _ => .ran a
  | ker a => exact .of_forall fun _ => .ker a
  | @slot _ s _ _ b => exact (eventually_ge_atTop {s}).mono fun _ m => .slot (by simpa using m) b
  | inf _ _ d p q a b => exact (a.and b).mono fun _ h => .inf h.1 h.2 d p q
  | sup _ _ d p q a b => exact (a.and b).mono fun _ h => .sup h.1 h.2 d p q

end Test

variable [NRing 𝔄]

variable (𝔄 J) in
structure RankRelationData where
  r : 𝔄 → ℝ
  z : J → ℝ
  Rel : Site → 𝔄 → J → J → J → J → Prop
  r_smul (g : Laurent.Sym) (x) : r (g • x) = r x
  rel_smul (g : Laurent.Sym) {s x a b c d} : Rel s x a b c d → Rel (g s) (g • x) a b c d
  rel_apart {s x} (a) : Lies {s}ᶜ x → Rel s x a a a a
  swaps (t : Finset 𝔄) : ∃ I : Finset Site, ∀ (g : Laurent.Sym) (T : Set Site), T.Countable → ↑I ⊆ T → (∀ s ∈ T, g s = s) →
    ∃ θ : 𝔄, IsUnit θ ∧ Lies Tᶜ θ ∧ ∀ x ∈ t, θ * x = g • x * θ

structure RankRelationData.Stage (w : RankRelationData 𝔄 J) (I : Set Site) where
  N : Lin
  [ranked : Ranked N]
  φ : 𝔄 →+* Op N
  Z : Site → J → N.Sub Unit
  rk_val {S : Set Site} {A : Test 𝔄 J} : A.Once I S → rk (A.val (φ · |>.range) (φ · |>.ker) Z) = A.prob w.r w.z
  square {s x a b c d} : s ∈ I → w.Rel s x a b c d → Square (φ x) (Z s a) (Z s b) (Z s c) (Z s d)

attribute [instance] RankRelationData.Stage.ranked

structure RankRelationData.Limit (w : RankRelationData 𝔄 J) extends w.Stage .univ where
  τ : Laurent.Sym → Op N
  τ_one : τ 1 = 1
  τ_mul {π σ} : (moved π).Finite → (moved σ).Finite → τ π * τ σ = τ (π * σ)
  τ_φ {π} (x) : (moved π).Finite → τ π * φ x = φ (π • x) * τ π
  τ_Z {π} (s t) : (moved π).Finite → img (τ π) (Z s t) ≤ Z (π s) t

namespace RankRelationData
variable {w : RankRelationData 𝔄 J}

theorem sum_inf {N : Lin} {α : Type} [Fintype α] (P Q : α → N.Sub Unit) : Power.sum P ⊓ Power.sum Q = Power.sum fun a => P a ⊓ Q a := by
  ext; simp [forall_and]

theorem img_sum {N : Lin} {α : Type} [Fintype α] (r : α → Op N) (P) : img (Power.op r id) (Power.sum P) = Power.sum fun a => img (r a) (P a) := by
  ext; simp [mem_img, funext_iff, Classical.skolem, forall_and]; rfl

theorem nonempty_limit (h : ∀ I : Finset Site, w.Stage I) : Nonempty w.Limit := by
  classical
  obtain ⟨𝒰, ev⟩ := Ultrafilter.exists_le (atTop : Filter (Finset Site))
  obtain ⟨L, _, ⟨Λ⟩⟩ := Ultra.exists 𝒰 fun I => power (h I).N (orders I)
  obtain ⟨ψ, e⟩ := exists_action_lim Λ (Pi.evalRingHom _) fun _ => trivial
  have eq {x y} (h : ∀ᶠ I in atTop, x I = y I) : ψ x = ψ y :=
    Op.graph_inj.1 (by rw [e, e]; exact Λ.lim_congr ((h.filter_mono ev).mono fun _ => congrArg _))
  have im (x X) : img (ψ x) (Λ.lim X) = Λ.lim fun I => img (x I) (X I) := by simp [img_eq, e]
  have pr (x X) : pre (ψ x) (Λ.lim X) = Λ.lim fun I => pre (x I) (X I) := by simp [pre, e]
  have mem {I} (π : orders I) (s) (m : s ∈ I) : π.1 s ∈ I := by
    obtain ⟨_, σ, rfl⟩ := π; exact (Equiv.Perm.ofSubtype_apply_mem_iff_mem σ s).2 m
  let f : 𝔄 →+* ∀ I, Op (power (h I).N (orders I)) := .mk' ⟨⟨fun x I => Power.op (fun π => (h I).φ (π.1 • x)) id, by simp; rfl⟩,
    fun _ _ => by simp; rfl⟩ fun _ _ => by simp; rfl
  have hf (x I) : f x I = Power.op (fun π => (h I).φ (π.1 • x)) id := rfl
  clear_value f
  refine ⟨⟨L, ψ.comp f, fun s t => Λ.lim fun I => Power.sum fun π => (h I).Z (π.1 s) t, fun {S A} o => ?_, fun {s x a b c d} _ r => ?_⟩,
    fun σ => ψ fun I => Power.op 1 fun π => if h : σ ∈ orders I then π * ⟨σ, h⟩ else π, ?_, fun p q => ?_, fun x p => ?_, fun s t p => ?_⟩
  · trans rk (Λ.lim fun I => Power.sum fun π : orders I => (π.1 • A).val ((h I).φ · |>.range) ((h I).φ · |>.ker) (h I).Z)
    · congr 1; clear o
      induction A with
      | ran x => simp [← Power.range_op, ← hf]; simp [Op.range, e]
      | ker x => exact .trans (b := Λ.lim fun I => (f x I).ker) (by simp [Op.ker, e]) (congrArg _ (by ext; simp [hf, funext_iff]; rfl))
      | slot => rfl
      | inf _ _ a b => simp only [Test.val, a, b, Test.smul_inf, ← sum_inf]; simp
      | sup _ _ a b => simp only [Test.val, a, b, Test.smul_sup, ← Power.sum_sup]; simp
    refine tendsto_nhds_unique (Λ.tendsto_rk _) (tendsto_nhds_of_eventually_eq ((o.eventually.filter_mono ev).mono fun I o => ?_))
    have (g : Laurent.Sym) : (g • A).prob w.r w.z = A.prob w.r w.z := by clear * -; induction A <;> simp [w.r_smul, *]
    simp [Power.rk_sum, fun π : orders I => (h I).rk_val (o.smul π.1 (mem π)), this]
  · have k := ((eventually_ge_atTop {s}).filter_mono ev).mono fun I m (π : orders I) => (h I).square (mem π s (by simpa using m)) (w.rel_smul π.1 r)
    simp only [Square, RingHom.comp_apply, im, pr]
    constructor
    · refine .trans (by simp; rfl) (Λ.lim_congr (X := fun I => _ ⊓ pre (f x I) _) (k.mono fun I k => ?_))
      ext; simp [← (k _).1, hf, forall_and]; exact fun _ => .rfl
    · refine .trans (by simp; rfl) (Λ.lim_congr (X := fun I => img (f x I) _ ⊔ _) (k.mono fun I k => ?_))
      simp [← (k _).2, hf, img_sum, Power.sum_sup]
  · exact (congrArg ψ (funext fun j => by simp [one_mem]; rfl)).trans ψ.map_one
  · rw [← map_mul]; refine eq ?_
    filter_upwards [eventually_mem_orders p, eventually_mem_orders q] with I p q
    simp [Power.op_mul, p, q, mul_mem p q, mul_assoc, Pi.one_def]
  · simp only [RingHom.comp_apply, ← map_mul ψ]
    exact eq ((eventually_mem_orders p).mono fun I p => by simp [hf, Power.op_mul, p, mul_smul])
  · rw [im]
    refine Λ.lim_mono (((eventually_mem_orders p).filter_mono ev).mono fun I p v m => ?_)
    obtain ⟨a, m, e⟩ := mem_img.1 m
    exact Power.mem_sum.2 fun π => by rw [← e]; simp only [p, dite_true]; exact Power.mem_sum.1 m (π * ⟨_, p⟩)

namespace Limit
variable (Y : w.Limit) {π g : Laurent.Sym} {x : 𝔄}

abbrev val (A : Test 𝔄 J) : Y.N.Sub Unit := A.val (Y.φ · |>.range) (Y.φ · |>.ker) Y.Z

theorem φ_Z {s} (o : Lies {s}ᶜ x) (t) : img (Y.φ x) (Y.Z s t) ≤ Y.Z s t := sup_eq_right.1 (Y.square trivial (w.rel_apart t o)).2

theorem img_val {ι : Type} {l : Filter ι} {θ : ι → Op Y.N} (h : A.Once I S) (p : ∀ x, Lies S x → ∀ᶠ i in l, θ i * Y.φ x = Y.φ (g • x) * θ i)
    (q : ∀ s ∈ S, ∀ t, ∀ᶠ i in l, img (θ i) (Y.Z s t) ≤ Y.Z (g s) t) : ∀ᶠ i in l, img (θ i) (Y.val A) ≤ Y.val (g • A) := by
  induction h with
  | ran a =>
    refine (p _ a).mono fun i e => ?_
    simp only [val, Test.smul_ran, Test.val]
    rw [← img_top, img_img, e, img_top]; exact Op.range_mul_le
  | ker a =>
    refine (p _ a).mono fun i e v m => ?_
    obtain ⟨u, m, k⟩ := mem_img.1 m
    simpa [← k, show Y.φ _ u = 0 from Op.mem_ker.1 m] using congr($e u).symm
  | slot _ b => exact q _ b _
  | inf _ _ _ u v a b =>
    filter_upwards [a (fun _ o => p _ (o.mono u)) fun _ m => q _ (u m), b (fun _ o => p _ (o.mono v)) fun _ m => q _ (v m)] with i a b
    exact le_inf ((img_mono inf_le_left).trans a) ((img_mono inf_le_right).trans b)
  | sup _ _ _ u v a b =>
    filter_upwards [a (fun _ o => p _ (o.mono u)) fun _ m => q _ (u m), b (fun _ o => p _ (o.mono v)) fun _ m => q _ (v m)] with i a b
    exact img_sup.trans_le (sup_le_sup a b)

theorem commute_τ (o : Lies S x) (f : (moved π).Finite) (d : Disjoint S (moved π)) : Commute (Y.τ π) (Y.φ x) := by
  rw [commute_iff_eq, Y.τ_φ _ f, o.fixed fun s m => not_not.1 (Set.disjoint_left.1 d m)]

inductive Gen (S : Set Site) : (Laurent.Sym → Op Y.N) → Prop
  | mk {x : 𝔄} {π : Laurent.Sym} : Lies S x → (moved π).Finite → moved π ⊆ S → Gen S fun g => Y.τ (g * π * g⁻¹) * Y.φ (g • x)

def symmetric : RamanujanBound.DeFinettiTheory.Symmetric Y.N where
  gen S := {r | Y.Gen S r}
  test S := {P | ∃ A : Test 𝔄 J, A.Once .univ S ∧ P = fun g => Y.val (g • A)}
  gen_mono _ _ l := by rintro _ ⟨o, f, m⟩; exact ⟨o.mono l, f, m.trans l⟩
  test_mono _ _ l _ := fun ⟨A, o, e⟩ => ⟨A, o.mono l, e⟩
  gen_copy h := by
    rintro _ @⟨x, π, o, f, m⟩
    simpa [mul_smul, mul_assoc] using Gen.mk (Y := Y) (π := h * π * h⁻¹) (o.image h) (moved_conj h π ▸ f.image h) (moved_conj h π ▸ Set.image_mono m)
  test_copy h _ := fun ⟨_, o, e⟩ => ⟨_, o.smul h, by simp [e, mul_smul]⟩
  gen_fixed f := by rintro _ ⟨o, -, m⟩; simp [o.fixed f, conj_eq fun _ n => f _ (m n)]
  test_fixed {S g} f := by
    rintro _ ⟨A, o, rfl⟩
    suffices g • A = A by simp [this]
    induction o with
    | ran a | ker a => simp [a.fixed f]
    | slot _ b => simp [f _ b]
    | inf _ _ _ u v a b | sup _ _ _ u v a b => simp [a fun _ m => f _ (u m), b fun _ m => f _ (v m)]
  top _ := ⟨.ran 1, .ran QuaternionForms.lies_one, by simp⟩
  commute d := by
    rintro _ @⟨a, π, o, f, m⟩ _ @⟨b, σ, o', f', m'⟩
    have : Commute (Y.τ π) (Y.τ σ) := by
      rw [commute_iff_eq, Y.τ_mul f f', Y.τ_mul f' f,
        (Equiv.Perm.Disjoint.commute fun x => or_iff_not_and_not.2 fun n => Set.disjoint_left.1 d (m n.1) (m' n.2)).eq]
    simpa using (this.mul_right (Y.commute_τ o' f (d.symm.mono_right m))).mul_left
      ((Y.commute_τ o f' (d.mono_right m')).symm.mul_right ((o.apart o' d).comm.map Y.φ))
  stable d := by
    rintro _ @⟨a, π, o, f, m⟩ _ ⟨A, h, rfl⟩
    rw [stable_iff, ← img]
    simpa using Y.img_val (l := pure ()) (θ := fun _ => Y.τ π * Y.φ a) (g := 1) h
      (fun x o' => by simpa using ((Y.commute_τ o' f (d.symm.mono_right m)).mul_left ((o.apart o' d).comm.map Y.φ)).eq) fun s n t => by
        replace n := Set.disjoint_right.1 d n
        simpa [← img_img, show π s = s from not_not.1 fun k => n (m k)] using (img_mono (Y.φ_Z (s := s) (o.mono (by simpa)) t)).trans (Y.τ_Z s t f)
  apart d := by
    rintro _ ⟨A, a, rfl⟩ _ ⟨B, b, rfl⟩
    refine ⟨⟨_, a.inf b d le_sup_left le_sup_right, rfl⟩, ⟨_, a.sup b d le_sup_left le_sup_right, rfl⟩, ?_⟩
    simp only [one_smul, val, Y.rk_val a, Y.rk_val b]; exact Y.rk_val (a.inf b d le_sup_left le_sup_right)
  inner g U c f := by
    have (t : Finset 𝔄) (I : Finset Site) : ∃ (π : Laurent.Sym) (θ : 𝔄), (moved π).Finite ∧ moved π ⊆ Uᶜ ∧ (∀ s ∈ I, π s = g s) ∧ IsUnit θ ∧
        Lies (U ∪ I)ᶜ θ ∧ ∀ x ∈ t, Y.τ π * Y.φ θ * Y.φ x = Y.φ (g • x) * (Y.τ π * Y.φ θ) := by
      classical
      obtain ⟨I₀, h⟩ := w.swaps t
      obtain ⟨π, fin, m, ag⟩ := exists_finitary g (I ∪ I₀)
      obtain ⟨θ, u, o, e⟩ := h (π⁻¹ * g) (U ∪ ↑(I ∪ I₀)) (c.union (Finset.countable_toSet _)) (by grind) <| by
        rintro s (k | k) <;> rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
        exacts [(f s k).trans (not_not.1 fun n => m n (f s k)).symm, (ag s k).symm]
      refine ⟨π, θ, fin, fun s n k => m n (f s k), by grind, u, o.mono (by grind), fun x k => ?_⟩
      rw [mul_assoc, ← map_mul, e x k, map_mul, ← mul_assoc, Y.τ_φ _ fin, smul_smul, mul_inv_cancel_left, mul_assoc]
    choose π θ fin m ag u o sw using this
    have late (x : 𝔄) (I) : ∀ᶠ t : Finset 𝔄 × Finset Site in atTop ×ˢ atTop, x ∈ t.1 ∧ I ⊆ t.2 := by
      simpa using (eventually_ge_atTop ({x} : Finset 𝔄)).prod_mk (eventually_ge_atTop I)
    refine ⟨.map (fun t h => Y.τ (h * π t.1 t.2 * h⁻¹) * Y.φ (h • θ t.1 t.2)) (atTop ×ˢ atTop),
      frequently_map.2 (.of_forall fun ⟨t, I⟩ => ⟨?_, ?_⟩), fun S _ => ⟨?_, ?_⟩⟩
    · have i := moved_inv _ ▸ fin t I
      simpa using (isUnit_iff_exists.2 ⟨Y.τ (π t I)⁻¹, by simp [Y.τ_mul (fin t I) i, Y.τ_mul i (fin t I), Y.τ_one]⟩ : IsUnit (Y.τ (π t I))).mul ((u t I).map Y.φ)
    · obtain ⟨T, l, c, o⟩ := (o t I).exists_countable
      exact ⟨_, Set.union_subset (l.trans (by simp)) (m t I), c.union (fin t I).countable, o.mono le_sup_left, fin t I, le_sup_right⟩
    all_goals simp only [eventually_map, one_smul, one_mul, inv_one, mul_one]
    · rintro _ @⟨a, σ, -, k, -⟩
      simp only [one_smul, one_mul, inv_one, mul_one]
      filter_upwards [late a k.toFinset] with t h
      rw [(Y.commute_τ (o ..) k (Set.disjoint_left.2 fun s p q => p (.inr (h.2 (k.mem_toFinset.2 q))))).symm.mul_mul_mul_comm, Y.τ_mul (fin ..) k,
        conj_congr fun s n => ag _ _ s (h.2 (k.mem_toFinset.2 n)), ← Y.τ_mul (moved_conj g _ ▸ k.image g) (fin ..), mul_assoc,
        ← mul_assoc (Y.τ (π ..)), sw _ _ a h.1, ← mul_assoc]
    rintro _ ⟨A, a, rfl⟩
    filter_upwards [Y.img_val (θ := fun t : _ × _ => Y.τ (π t.1 t.2) * Y.φ (θ t.1 t.2)) a (fun x _ => (late x ∅).mono fun t h => sw _ _ x h.1)
      fun s _ j => (late 0 {s}).mono fun t h => by
        have n : s ∈ t.2 := by simpa using h.2
        rw [← img_img, ← ag t.1 _ s n]; exact (img_mono (Y.φ_Z ((o ..).mono (by simp [n])) j)).trans (Y.τ_Z s j (fin ..))] with t h
    have i := moved_inv _ ▸ fin t.1 t.2
    have v : IsUnit (Y.τ (π t.1 t.2)) := isUnit_iff_exists.2 ⟨Y.τ (π t.1 t.2)⁻¹, by simp [Y.τ_mul (fin ..) i, Y.τ_mul i (fin ..), Y.τ_one]⟩
    simp only [one_smul]
    refine eq_of_le_of_not_lt (by rwa [turn_eq_image]) fun l => (rk_strictMono l).ne ?_
    rw [rk_turn_graph (v.mul ((u ..).map Y.φ)), Y.rk_val a, Y.rk_val (a.smul g)]
    clear * -; induction A <;> simp [w.r_smul, *]

end Limit

theorem exists_field {R : Type} [OpField R] (c : R →+* 𝔄) (k : ∀ (g : Laurent.Sym) a, c (g • a) = g • c a) (h : ∀ I : Finset Site, w.Stage I) :
    ∃ (K : Type) (_ : OpField K) (T : 𝔄 →+* K) (e : Site → J → K), (∀ (g : Laurent.Sym) x, T (g • x) = g • T x) ∧ (∀ x, ‖T x‖ = w.r x) ∧
      (∀ (g : Laurent.Sym) s t, e (g s) t ∣ g • e s t) ∧ (∀ s t, ‖e s t‖ = w.z t) ∧
      ∀ ⦃s x a b c d⦄, w.Rel s x a b c d → e s d ∣ T x * e s a ∧ e s d ∣ e s b ∧ ∃ u v, e s d = T x * e s a * u + e s b * v := by
  obtain ⟨Y⟩ := nonempty_limit h
  let α : SubMulAction Laurent.Sym (Test 𝔄 J) := ⟨{A | ∃ S : Set Site, S.Countable ∧ A.Once .univ S}, fun g _ ⟨_, c, o⟩ => ⟨_, c.image g, o.smul g⟩⟩
  obtain ⟨K, _, T, e, sm, cp, n, sq⟩ := exists_keep (α := α) Y.symmetric Y.φ (Y.val ·.1) c k
    (fun x => (exists_lies x).imp fun S o => ⟨o.1, by
      simpa [Y.τ_one, Limit.symmetric] using Limit.Gen.mk (Y := Y) (π := 1) o.2 (by simp [moved]) (by simp [moved])⟩)
    fun A => A.2.imp fun S o => ⟨o.1, _, o.2, rfl⟩
  replace n (A : α) : ‖e A‖ = A.1.prob w.r w.z := A.2.elim fun _ o => (n A).trans (Y.rk_val o.2)
  let ran (x : 𝔄) : α := ⟨.ran x, (exists_lies x).imp fun _ o => ⟨o.1, .ran o.2⟩⟩
  let slot (s t) : α := ⟨.slot s t, {s}, by simp, .slot trivial rfl⟩
  refine ⟨K, _, T, fun s t => e (slot s t), sm, fun x => ?_, fun g s t => cp g (slot s t), fun _ _ => n _,
    fun s x a b c d r => sq x _ _ (slot s c) _ (Y.square trivial r)⟩
  obtain ⟨⟨p, l⟩, -, u, v, q⟩ := sq x (ran 1) (ran 0) ⟨.ker x, (exists_lies x).imp fun _ o => ⟨o.1, .ker o.2⟩⟩ (ran x)
    ⟨by ext; simp [ran, Laurent.unit_fun_eq], by simp [ran]⟩
  have r (x) : ‖e (ran x)‖ = ‖Y.φ x‖ := (n _).trans (Y.rk_val (.ran (Laurent.Nominal.lies x))).symm
  rw [show e (ran 0) = 0 from norm_eq_zero.1 (by simp [r, ← Op.rk_range]), zero_mul, add_zero] at q
  rw [← Laurent.rank_mul_unit (x := e (ran 1)) (Laurent.isUnit_iff_rank.2 (by simp [r, ← Op.rk_range])), ← show _ = w.r x from n (ran x)]
  exact le_antisymm (l ▸ Laurent.rank_mul_le_left ..) (q ▸ Laurent.rank_mul_le_left ..)

end RankRelationData
end Grand.Lift
