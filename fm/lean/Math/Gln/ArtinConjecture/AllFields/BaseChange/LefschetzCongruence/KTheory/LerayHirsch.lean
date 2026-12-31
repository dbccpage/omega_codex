import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.KTheory.Circle
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.ComplexKTheory.KTheoryExactness
open Function Set Topology

variable {ι : Type} [Fintype ι]

section
variable {R R' M N M' N' : Type} [CommRing R] [CommRing R'] [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N']
  [Module R N] [Module R' N']

def lin (φ : M →+ N) (e : ι → R) : (ι → M) →+ N := .mk' (fun x => ∑ i, e i • φ (x i)) fun _ _ => by simp [Finset.sum_add_distrib]

theorem lin_nat {φ : M →+ N} {e : ι → R} {φ' : M' →+ N'} {e' : ι → R'} (m : N →+ N') (n : M → M') (x)
    (h₁ : ∀ i y, m (e i • y) = e' i • m y) (h₂ : ∀ x, m (φ x) = φ' (n x)) : m (lin φ e x) = lin φ' e' fun i => n (x i) := by
  simp [lin, h₁, h₂]
end

variable {A B C D P X : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D] [TopologicalSpace P]
  [TopologicalSpace X] (π : C(P, X)) (e : ι → K P)

def kTheoryPullbackCombination : (ι → K X) →+ K P := lin (pull π).toAddMonoidHom e

theorem isFreeOn_iff : IsFreeOn π e ↔ Bijective (kTheoryPullbackCombination π e) :=
  Eq.to_iff (congrArg _ (funext fun _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _))

variable {π e} in
theorem isFreeOn_pull (h : IsFreeOn π e) (m : C(A, P)) (n : C(P, A)) (h₁ : ∀ a, n (m a) = a) (h₂ : ∀ p, m (n p) = p) :
    IsFreeOn (π.comp m) fun i => pull m (e i) := by
  simpa [IsFreeOn, comp_def, pull_pull'] using
    (bijective_iff_has_inverse.2 ⟨pull n, pull_cancel n m h₂, pull_cancel m n h₁⟩ : Bijective (pull m)).comp h

variable [CompactSpace A] [CompactSpace B] [CompactSpace C] [CompactSpace D] [CompactSpace P] [CompactSpace X]
  [T2Space A] [T2Space B] [T2Space C] [T2Space D] [T2Space P] [T2Space X] {f : C(A, B)} {g : C(A, C)} {u : C(B, D)} {v : C(C, D)}

theorem δ_smul (s : IsGlue f g u v) (ξ : K D) (x) : RelativeKTheory.δ s (pull f (pull u ξ) • x) = ξ • RelativeKTheory.δ s x := by
  obtain ⟨r, hr⟩ := (RelativeKTheory.exc s).surjective (RelativeKTheory.d s.inj_f x)
  have : RelativeKTheory.exc s (ξ • r) = pull u ξ • RelativeKTheory.exc s r := relativeKTheory_map_smul u _ _ (mapsTo_of_comm s.comm) ξ r
  rw [RelativeKTheory.δ_apply, RelativeKTheory.δ_apply, d_smul, ← hr, ← this, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, relativeKTheory_map_smul]
  exact congrArg (· • _) (K0_map_id ξ)

theorem bij_even (h : IsFreeOn π e) : Bijective (lin (RelativeKTheory.out π (B := ∅)) e) := by
  rw [← (fg_bij P).of_comp_iff']
  convert ((isFreeOn_iff π e).1 h).comp (fg_bij X).comp_left using 1
  exact funext fun x => lin_nat fg fg x (fun _ _ => fg_smul _ _) fun _ => fg_map ..

theorem bij_odd (h : IsFreeOn π e) (h' : IsFreeOn (π.prodMap (.id Circle)) fun i => pull .fst (e i)) :
    Bijective (lin (RelativeKTheory.loop.out π (B := ∅)) e) := by
  rw [isFreeOn_iff] at h h'
  have key x : circleSuspensionHom P (lin (RelativeKTheory.loop.out π (B := ∅)) e x) = kTheoryPullbackCombination (π.prodMap (.id Circle)) (fun i => pull .fst (e i)) fun i => circleSuspensionHom X (x i) :=
    lin_nat (circleSuspensionHom P) (circleSuspensionHom X) x (fun _ _ => suspension_smul _ _) (suspension_out π)
  refine ⟨fun x y k => funext fun i => sus_injective X (congrFun (h'.1 ((key x).symm.trans ((congrArg _ k).trans (key y)))) i), fun y => ?_⟩
  obtain ⟨x, hx⟩ := h'.2 (circleSuspensionHom P y)
  have : (fun i => pull (slice X 1) (x i)) = 0 := h.1 (by
    rw [map_zero, ← pull_slice_sus_eq_zero y, ← hx]
    exact (lin_nat (pull (slice P 1)).toAddMonoidHom (pull (slice X 1)) x
      (fun i y => by simp [pull_cancel (slice P (1 : Circle)) .fst fun _ => rfl]) 
      fun _ => pull_pull_of_comm_square (f := slice P 1) (g := π.prodMap (.id Circle)) (f' := π) (g' := slice X 1) fun _ => rfl).symm)
  choose a ha using fun i => exists_sus_eq_of_pull_slice_eq_zero _ (congrFun this i)
  exact ⟨a, sus_injective P (by rw [key, ← hx]; simp only [ha])⟩

def Good (p : C(A, X)) : Prop := IsFreeOn (Fib.fst p π) fun i => pull (Fib.snd p π) (e i)

def GoodOn (U : Set X) : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (p : C(Y, X)), (∀ y, p y ∈ U) → Good π e p

def F0 (p : C(A, X)) : (ι → RelativeKTheory.Abs A) →+ RelativeKTheory.Abs (Fib p π) := lin (RelativeKTheory.out (Fib.fst p π)) fun i => pull (Fib.snd p π) (e i)
def F1 (p : C(A, X)) : (ι → RelativeKTheory.loop.Abs A) →+ RelativeKTheory.loop.Abs (Fib p π) := lin (RelativeKTheory.loop.out (Fib.fst p π)) fun i => pull (Fib.snd p π) (e i)

def Both (p : C(A, X)) : Prop := Bijective (F0 π e p) ∧ Bijective (F1 π e p)

theorem both {U} (h : GoodOn π e U) (p : C(A, X)) (hp : ∀ a, p a ∈ U) : Both π e p := by
  refine ⟨bij_even _ _ (h A p hp), bij_odd _ _ (h A p hp) ?_⟩
  have := isFreeOn_pull (A := Fib p π × Circle) (h (A × Circle) (p.comp .fst) fun z => hp z.1)
    ⟨fun z => ⟨((z.1.1.1, z.2), z.1.1.2), z.1.2⟩, by fun_prop⟩ ⟨fun z => (⟨(z.1.1.1, z.1.2), z.2⟩, z.1.1.2), by fun_prop⟩
    (fun _ => rfl) fun _ => rfl
  simp only [pull_pull'] at this ⊢
  exact this

section
variable {p : C(A, X)} {q : C(B, X)} (h : ∀ a, q (f a) = p a)

def up : C(Fib p π, Fib q π) := ⟨fun z => ⟨(f z.1.1, z.1.2), (h _).trans z.2⟩, by fun_prop⟩

theorem up_eq {z w} : up π h z = w ↔ f z.1.1 = w.1.1 ∧ z.1.2 = w.1.2 := Subtype.ext_iff.trans Prod.ext_iff

theorem mem_up {w : Fib q π} : w.1.1 ∈ range f → w ∈ range (up π h) := fun ⟨a, ha⟩ =>
  ⟨⟨(a, w.1.2), by rw [← h, ← w.2, ← ha]⟩, (up_eq π h).2 ⟨ha, rfl⟩⟩

theorem up_inj (hf : Injective f) : Injective (up π h) := fun _ _ k => Subtype.ext (Prod.ext (hf ((up_eq π h).1 k).1) ((up_eq π h).1 k).2)

theorem F0_nat (x) : RelativeKTheory.out (up π h) (F0 π e q x) = F0 π e p fun i => RelativeKTheory.out f (x i) :=
  lin_nat _ (RelativeKTheory.out f) x (fun _ _ => by rw [relativeKTheory_map_smul, pull_pull']; rfl) fun _ => RelativeKTheory.square fun _ => rfl

theorem F1_nat (x) : RelativeKTheory.loop.out (up π h) (F1 π e q x) = F1 π e p fun i => RelativeKTheory.loop.out f (x i) :=
  lin_nat _ (RelativeKTheory.loop.out f) x (fun _ _ => by rw [loop_smul, pull_pull']; rfl) fun _ => RelativeKTheory.loop.square fun _ => rfl
end

theorem patch (s : IsGlue f g u v) (y : RelativeKTheory.Abs B) (z : RelativeKTheory.Abs C) (h : RelativeKTheory.out f y = RelativeKTheory.out g z) :
    ∃ w : RelativeKTheory.Abs D, RelativeKTheory.out u w = y ∧ RelativeKTheory.out v w = z := by
  obtain ⟨w, h1, h2⟩ := (milnor_of_glue s).k_ex (fg y) (fg z) ((fg_map ..).symm.trans ((congrArg fg h).trans (fg_map ..)))
  obtain ⟨w, rfl⟩ := (fg_bij D).2 w
  exact ⟨w, (fg_bij B).1 ((fg_map ..).trans h1), (fg_bij C).1 ((fg_map ..).trans h2)⟩

theorem five (s : IsGlue f g u v) {a : C(A, X)} {b : C(B, X)} {c : C(C, X)} {d : C(D, X)} (hA : Both π e a) (hB : Both π e b)
    (hC : Both π e c) (hf : ∀ x, b (f x) = a x) (hg : ∀ x, c (g x) = a x) (hu : ∀ x, d (u x) = b x) (hv : ∀ x, d (v x) = c x) :
    Bijective (F0 π e d) := by
  have t : IsGlue (up π hf) (up π hg) (up π hu) (up π hv) := ⟨fun z => (up_eq π hu).2 ⟨s.comm _, rfl⟩, up_inj π hf s.inj_f,
    up_inj π hv s.inj_v, fun z => (s.cover z.1.1).imp (mem_up π hu) (mem_up π hv), fun x y k => mem_up π hf (s.mem _ _ ((up_eq π hu).1 k).1),
    fun x hx y hy k => Subtype.ext (Prod.ext (s.injOn (mt (mem_up π hf) hx) (mt (mem_up π hf) hy) ((up_eq π hu).1 k).1) ((up_eq π hu).1 k).2)⟩
  have hδ x : RelativeKTheory.δ t (F1 π e a x) = F0 π e d fun i => RelativeKTheory.δ s (x i) :=
    lin_nat _ (RelativeKTheory.δ s) x (fun _ _ => by rw [← δ_smul, pull_pull', pull_pull']; rfl)
      (RelativeKTheory.link.natural (A := .of (Fib a π)) (B := .of (Fib b π)) (C := .of (Fib c π)) (D := .of (Fib d π)) (A' := .of A) (B' := .of B)
        (C' := .of C) (D' := .of D) t s (Fib.fst a π) (Fib.fst b π) (Fib.fst c π) (Fib.fst d π) rfl rfl rfl)
  refine ⟨(injective_iff_map_eq_zero _).2 fun w h => ?_, fun w => ?_⟩
  · have h1 : (fun i => RelativeKTheory.out u (w i)) = 0 := hB.1.1 (by rw [← F0_nat π e hu, h, map_zero, map_zero])
    have h2 : (fun i => RelativeKTheory.out v (w i)) = 0 := hC.1.1 (by rw [← F0_nat π e hv, h, map_zero, map_zero])
    choose x hx using fun i => (RelativeKTheory.exact₁ s (w i)).1 ⟨congrFun h1 i, congrFun h2 i⟩
    obtain ⟨y, z, k⟩ := (RelativeKTheory.exact₃ t (F1 π e a x)).1 (by simpa only [hδ, hx] using h)
    obtain ⟨y, rfl⟩ := hB.2.2 y
    obtain ⟨z, rfl⟩ := hC.2.2 z
    rw [F1_nat, F1_nat, ← map_add] at k
    exact funext fun i => (hx i).symm.trans ((RelativeKTheory.exact₃ s _).2 ⟨y i, z i, congrFun (hA.2.1 k) i⟩)
  · obtain ⟨y, hy⟩ := hB.1.2 (RelativeKTheory.out (up π hu) w)
    obtain ⟨z, hz⟩ := hC.1.2 (RelativeKTheory.out (up π hv) w)
    have : (fun i => RelativeKTheory.out f (y i)) = fun i => RelativeKTheory.out g (z i) := hA.1.1 (by
      rw [← F0_nat π e hf, ← F0_nat π e hg, hy, hz]; exact RelativeKTheory.square t.comm)
    choose x h1 h2 using fun i => patch s _ _ (congrFun this i)
    obtain ⟨r, hr⟩ := (RelativeKTheory.exact₁ t (w - F0 π e d x)).1 (by simp only [map_sub, F0_nat, h1, h2, hy, hz, sub_self, and_self])
    obtain ⟨r, rfl⟩ := hA.2.2 r
    exact ⟨(fun i => RelativeKTheory.δ s (r i)) + x, by rw [map_add, ← hδ, hr, sub_add_cancel]⟩

theorem free_of_even (h : Bijective (lin (RelativeKTheory.out π (B := ∅)) e)) : IsFreeOn π e := by
  rw [isFreeOn_iff, ← Bijective.of_comp_iff _ (fg_bij X).comp_left]
  convert (fg_bij P).comp h using 1
  exact funext fun x => Eq.symm (lin_nat fg fg x (fun _ _ => fg_smul _ _) fun _ => fg_map ..)

theorem goodOn_union {U V : Set X} (hU : IsClosed U) (hV : IsClosed V) (h : GoodOn π e U) (h' : GoodOn π e V) : GoodOn π e (U ∪ V) := by
  intro Y _ _ _ p hp
  have := isCompact_iff_compactSpace.1 (hU.preimage p.continuous).isCompact
  have := isCompact_iff_compactSpace.1 (hV.preimage p.continuous).isCompact
  have := isCompact_iff_compactSpace.1 ((hU.inter hV).preimage p.continuous).isCompact
  have s : IsGlue (A := p ⁻¹' (U ∩ V)) (B := p ⁻¹' U) (C := p ⁻¹' V) (.inclusion fun _ k => k.1) (.inclusion fun _ k => k.2)
      ⟨_, continuous_subtype_val⟩ ⟨_, continuous_subtype_val⟩ :=
    ⟨fun _ => rfl, fun _ _ k => Subtype.ext (congrArg Subtype.val k :), Subtype.val_injective, fun y => by simpa using hp y,
      fun b c (k : b.1 = c.1) => ⟨⟨b, b.2, k ▸ c.2⟩, rfl⟩, Subtype.val_injective.injOn⟩
  exact free_of_even _ _ (five π e s (d := p) (both π e h (p.restrict _) (·.2.1)) (both π e h (p.restrict _) (·.2))
    (both π e h' (p.restrict _) (·.2)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl)

theorem leray (h : ∀ x, ∃ U ∈ 𝓝 x, GoodOn π e U) : IsFreeOn π e := by
  have : GoodOn π e (closure univ) := by
    refine isCompact_univ.induction_on (p := fun U => GoodOn π e (closure U)) ?_
      (fun U V k h Y _ _ _ p hp => h Y p fun y => closure_mono k (hp y))
      (fun U V h h' => closure_union (s := U) ▸ goodOn_union π e isClosed_closure isClosed_closure h h') fun x _ => ?_
    · rw [closure_empty]
      intro Y _ _ _ p hp
      exact free_of_even _ _ ⟨(injective_iff_map_eq_zero _).2 fun x _ => funext fun i => RelativeKTheory.eq_zero (A := ∅) hp _,
        fun y => ⟨0, by rw [map_zero, RelativeKTheory.eq_zero (A := ∅) (fun z => hp z.1.1) y]⟩⟩
    · obtain ⟨U, hU, k⟩ := h x
      obtain ⟨V, h1, h2, h3⟩ := exists_mem_nhds_isClosed_subset hU
      exact ⟨V, by simpa, fun Y _ _ _ p hp => k Y p fun y => h3 (h2.closure_subset (hp y))⟩
  have := isFreeOn_pull (A := P) (this X (.id X) (by simp)) ⟨fun z => ⟨(π z, z), rfl⟩, by fun_prop⟩ (Fib.snd _ _) (fun _ => rfl)
    fun z => Subtype.ext (Prod.ext z.2.symm rfl)
  refine (congrArg (IsFreeOn π) (funext fun i => ?_)).mp this
  exact pull_cancel _ _ (fun _ => rfl) _

end ArtinAllFields.ComplexKTheory.KTheoryExactness
