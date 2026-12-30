import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.HypothesisDefs
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.CommonCurve
open RingTheory.Sequence
variable {A B N : Type} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup N] [Module A N] {P : Cx A} {k i : ℤ} {𝔞 : Ideal A}

theorem dd (i j l : ℤ) (x : P.X i) : dif P j l (dif P i j x) = 0 := congrArg (fun f => f.hom x) (P.d_comp_d i j l)

def Coc (u : P.X i →ₗ[A] N) : Prop := ∀ j, j + 1 = i → ∀ p, u (dif P j i p) = 0
def Cob (u : P.X i →ₗ[A] N) : Prop := ∃ b : P.X (i + 1) →ₗ[A] N, ∀ p, u p = b (dif P i (i + 1) p)

theorem mem_boundaries_bot_iff₃ {j} (e : j + 1 = i) {x : P.X i} : x ∈ boundary₂ P ⊥ i ↔ ∃ y, dif P j i y = x := by
  obtain rfl : j = i - 1 := by omega
  simp [boundary₂]

structure IsRes (P : Cx A) (k : ℤ) (𝔞 : Ideal A) : Prop where
  ff : IsTermwiseFiniteFree P
  bd : ∀ i > k, Subsingleton (P.X i)
  line : IsLine P ⊥ k 𝔞

namespace IsRes
variable (R : IsRes P k 𝔞)
include R

theorem lift {N' : Type} [AddCommGroup N'] [Module A N'] (g : N' →ₗ[A] N) (u : P.X i →ₗ[A] N) (h : ∀ p, ∃ y, g y = u p) :
    ∃ w : P.X i →ₗ[A] N', ∀ p, g (w p) = u p := by
  have := (R.ff i).2
  obtain ⟨w, e⟩ := Module.projective_lifting_property g.rangeRestrict (u.codRestrict (LinearMap.range g) h) g.surjective_rangeRestrict
  exact ⟨w, fun p => congrArg Subtype.val (LinearMap.congr_fun e p)⟩

theorem mem_cyc (p) : p ∈ cyc P ⊥ k := by simpa [cyc] using (R.bd (k + 1) (by omega)).elim _ _

theorem htpy {Φ : P ⟶ P} {φ : A} (v : HasVal ⊥ k Φ φ) (i) :
    ∃ H : P.X (i + 1) →ₗ[A] P.X i, ∀ p, Φ.f i p - φ • p - H (dif P i (i + 1) p) ∈ boundary₂ P ⊥ i := by
  rcases lt_or_ge k i with h | h
  · exact ⟨0, fun p => by simp [(R.bd i h).elim p 0]⟩
  obtain ⟨n, e⟩ := Int.le.dest h
  induction n generalizing i with
  | zero =>
    obtain rfl : i = k := by omega
    exact ⟨0, fun p => by simpa using v p (R.mem_cyc p)⟩
  | succ n ih =>
    obtain ⟨H, h⟩ := ih (i + 1) (by omega) (by omega)
    obtain ⟨w, hw⟩ := R.lift (dif P i (i + 1)) ((Φ.f _).hom - φ • LinearMap.id - H ∘ₗ dif P _ _) fun p => (mem_boundaries_bot_iff₃ rfl).1 (h p)
    refine ⟨w, fun p => R.line.below i (by omega) ?_⟩
    have : dif P i (i + 1) (Φ.f i p) = Φ.f _ (dif P i (i + 1) p) := congrArg (fun f => f.hom p) (Φ.comm i (i + 1))
    simp [cyc, hw, dd, this]

theorem val {Φ : P ⟶ P} {φ : A} (v : HasVal ⊥ k Φ φ) {u : P.X i →ₗ[A] N} (c : Coc u) : Cob (u ∘ₗ (Φ.f i).hom - φ • u) := by
  obtain ⟨H, h⟩ := R.htpy v i
  refine ⟨u ∘ₗ H, fun p => ?_⟩
  obtain ⟨y, e⟩ := (mem_boundaries_bot_iff₃ (sub_add_cancel i 1)).1 (h p)
  simpa [e, sub_eq_zero] using c _ (sub_add_cancel i 1) y

omit [Algebra A B] in
theorem aug (g : A →+* B) (hg : ∀ x ∈ 𝔞, g x = 0) : ∃ (ε : P.X k →ₛₗ[g] B) (v : _), ε v = 1 ∧ ∀ x ∈ boundary₂ P ⊥ k, ε x = 0 := by
  obtain ⟨v, -, h1, h2⟩ := R.line.gen
  obtain ⟨w, hw⟩ := R.lift ((boundary₂ P ⊥ k).mkQ ∘ₗ LinearMap.toSpanSingleton A _ v) (boundary₂ P ⊥ k).mkQ fun p =>
    (h1 p (R.mem_cyc p)).imp fun a h => ((Submodule.Quotient.eq _).2 h).symm
  have hw : ∀ p, w p • v - p ∈ boundary₂ P ⊥ k := fun p => (Submodule.Quotient.eq _).1 (hw p)
  refine ⟨g.toSemilinearMap.comp w, v, ?_, fun x hx => hg _ ((h2 _).1 (by simpa using add_mem (hw x) hx))⟩
  simpa [sub_eq_zero] using hg (w v - 1) ((h2 _).1 (by simpa [sub_smul] using hw v))

variable [Module B N] [IsScalarTower A B N]

theorem kill {y : B} (hy : y ∈ 𝔞.map (algebraMap A B)) {u : P.X i →ₗ[A] N} (c : Coc u) : Cob (y • u) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    obtain ⟨v, -, h1, h2⟩ := R.line.gen
    have : HasVal ⊥ k (0 : P ⟶ P) (-a) := fun p hp => by
      obtain ⟨b, hb⟩ := h1 p hp
      simpa [smul_sub, smul_comm a b] using add_mem (Submodule.smul_mem _ a hb) (Submodule.smul_mem _ b ((h2 a).2 ha))
    simpa using R.val this c
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ a b =>
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    exact ⟨a + b, fun p => by simp [← ha, ← hb, add_smul]⟩
  | smul x y _ a =>
    obtain ⟨a, ha⟩ := a
    exact ⟨x • a, fun p => by simp [← ha, mul_smul]⟩

theorem cancel' {N' : Type} [AddCommGroup N'] [Module A N'] {z : B} (hz : IsSMulRegular N z) (q : N →ₗ[A] N') (s : Function.Surjective q)
    (hq : ∀ x, q x = 0 ↔ ∃ y : N, z • y = x) (H : ∀ w : P.X (i + 1) →ₗ[A] N', Coc w → Cob w)
    {u : P.X i →ₗ[A] N} (c : Cob (z • u)) : Cob u := by
  obtain ⟨b, hb⟩ := c
  obtain ⟨e, he⟩ := H (q ∘ₗ b) fun j hj p => by
    obtain rfl : j = i := by omega
    exact (hq _).2 ⟨_, hb p⟩
  obtain ⟨e', he'⟩ := R.lift q e fun _ => s _
  obtain ⟨w, hw⟩ := R.lift (i := i + 1) (z • (LinearMap.id : N →ₗ[A] N)) (b - e' ∘ₗ dif P (i + 1) (i + 1 + 1)) fun p => (hq _).1 (by simp [he', ← he])
  exact ⟨w, fun p => hz (by simpa [dd, ← hb] using (hw (dif P i (i + 1) p)).symm)⟩

open Pointwise in
theorem cancel {z : B} (hz : IsSMulRegular N z) (H : ∀ w : P.X (i + 1) →ₗ[A] QuotSMulTop z N, Coc w → Cob w)
    {u : P.X i →ₗ[A] N} (c : Cob (z • u)) : Cob u :=
  R.cancel' hz ((z • ⊤ : Submodule B N).mkQ.restrictScalars A) (z • ⊤ : Submodule B N).mkQ_surjective
    (by simp [Submodule.mem_smul_pointwise_iff_exists]) H c

theorem vanish {l : List B} (m : ∀ y ∈ l, y ∈ 𝔞.map (algebraMap A B)) (r : IsWeaklyRegular N l) (h : k < i + l.length)
    (u : P.X i →ₗ[A] N) (c : Coc u) : Cob u := by
  induction l generalizing N i with
  | nil => exact ⟨0, fun p => by simp [(R.bd i (by simpa using h)).elim p 0]⟩
  | cons y l ih =>
    rw [isWeaklyRegular_cons_iff] at r
    rw [List.forall_mem_cons] at m
    exact R.cancel r.1 (ih m.2 r.2 (by simp at h; omega)) (R.kill m.1 c)
end IsRes

variable {h : ℕ} (a : Fin h → A)

def kos (w : Finset (Fin h) → N) (J : Finset (Fin h)) : N := ∑ k ∈ Jᶜ, (kosSign J k * a k) • w (insert k J)

theorem kosSign_insert {J : Finset (Fin h)} {i} (hi : i ∉ J) (j) : kosSign (insert i J) j = if i < j then -kosSign J j else kosSign J j := by
  unfold kosSign
  rw [Finset.filter_insert]
  split_ifs <;> simp [hi, pow_succ]

theorem kos_kos (w : Finset (Fin h) → N) (J) : kos a (kos a w) J = 0 := by
  simp only [kos, Finset.smul_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ fun _ _ => rfl
  all_goals
    rintro ⟨i, j⟩ m
    obtain ⟨hi, ne, hj⟩ : i ∉ J ∧ j ≠ i ∧ j ∉ J := by simpa using m
  · simp only [kosSign_insert hi, kosSign_insert hj]
    rw [Finset.insert_comm]
    rcases ne.lt_or_gt with l | l <;> simp only [l, l.not_gt, if_true, if_false, Int.cast_neg] <;> module
  · simp [ne]
  · simp [hi, hj, ne.symm]

theorem descend (m : Finset (Fin h) → ∀ i, P.X i →ₗ[A] N) {i₀ : ℤ}
    (rel : ∀ (J : Finset _) (i : ℤ), i + J.card + 1 = k → ∀ p, m J (i + 1) (dif P i (i + 1) p) = kos a (m · i p) J)
    (top : ∀ J : Finset _, i₀ + J.card = k → Cob (m J i₀)) (ex : ∀ i > i₀, ∀ u : P.X i →ₗ[A] N, Coc u → Cob u) (i) (hi : i₀ ≤ i) :
    ∃ w : Finset (Fin h) → P.X i →ₗ[A] N, ∀ J : Finset _, i + J.card = k → Cob (m J i - kos a w J) := by
  induction i, hi using Int.le_induction with
  | base => exact ⟨0, by simpa [kos] using top⟩
  | succ i hi ih =>
    obtain ⟨w, hw⟩ := ih
    choose! b hb using hw
    refine ⟨b, fun J hJ => ex _ (by omega) _ fun j hj p => ?_⟩
    obtain rfl : j = i := by omega
    refine Eq.trans ?_ (LinearMap.congr_fun (kos_kos a w J) p)
    rw [LinearMap.sub_apply, rel J j (by omega), kos, kos, kos, LinearMap.sum_apply, LinearMap.sum_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have := Finset.card_insert_of_notMem (Finset.mem_compl.1 hx)
    simp [← hb (insert x J) (by omega), smul_sub]

open IsLocalRing in
theorem no_seq {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] {s : A →+* A} {I : Ideal A} {f : ℕ} {a : Fin (f + 1) → A} {c : A}
    {M : Finset (Fin (f + 1)) → Mat P ((twist s).obj P)} (h : IsBruhat s I a c M) (R : IsRes P k 𝔞) {Φ : P ⟶ P} {φ : A} (val : HasVal ⊥ k Φ φ)
    (eq : ∀ J, J.card = f → Inter ⊥ f (M J) Φ ((twist s).map Φ)) (g : A →+* B) (hg : ∀ x ∈ 𝔞, g x = 0) (hI : ∀ x ∈ I, g x ∈ maximalIdeal B)
    {z : B} {l : List B} (hz : z - g (s φ - φ) ∈ 𝔞.map (g.comp s)) (hl : ∀ y ∈ l, y ∈ 𝔞.map (g.comp s)) (len : l.length = f)
    (r : IsWeaklyRegular B (z :: l)) : g c ∈ maximalIdeal B := by
  obtain ⟨ε, v, ε1, ε0⟩ := R.aug g hg
  let _ := (g.comp s).toAlgebra
  have sm : ∀ (x : A) (y : B), x • y = g (s x) * y := fun _ _ => rfl
  have hs : ∀ x, g x ∈ maximalIdeal B → g (s x) ∈ maximalIdeal B := fun x hx => by
    simpa only [map_sub, sub_add_cancel] using add_mem (hI _ (h.congr x)) hx
  have le : 𝔞.map (g.comp s) ≤ maximalIdeal B := Ideal.map_le_iff_le_comap.2 fun x hx => hs x (hg x hx ▸ zero_mem _)
  have r' := ((isWeaklyRegular_append_iff _ _ _).1 (isWeaklyRegular_of_perm_of_subset_maximalIdeal r (List.perm_append_singleton z l).symm
    (List.forall_mem_cons.2 ⟨by simpa only [sub_add_cancel] using add_mem (le hz) (hI _ (h.congr φ)), fun y hy => le (hl y hy)⟩))).1
  rw [isWeaklyRegular_cons_iff] at r
  obtain ⟨e, he⟩ : ∃ e : ((twist s).obj P).X k →ₗ[A] B, ∀ x, e x = ε (untwist x) :=
    ⟨⟨⟨fun x => ε (untwist x), fun _ _ => ε.map_add _ _⟩, fun x y => ε.map_smulₛₗ (s x) (untwist y)⟩, fun _ => rfl⟩
  have ed : ∀ j, j + 1 = k → ∀ x, e (dif ((twist s).obj P) j k x) = 0 := fun j hj x =>
    (he _).trans (ε0 _ ((mem_boundaries_bot_iff₃ hj).2 ⟨untwist x, rfl⟩))
  have eΦ : ∀ x, e ((((twist s).map Φ).f k).hom x) = g φ * e x := fun x => by
    have := ε0 _ (val _ (R.mem_cyc (untwist x)))
    rw [map_sub, sub_eq_zero, ε.map_smulₛₗ] at this
    rw [he, he]; exact this
  have res : e (M ∅ k k v) - g c ∈ maximalIdeal B := by
    have : ∀ x ∈ I • (⊤ : Submodule A (P.X k)), ε x ∈ maximalIdeal B := fun x hx =>
      Submodule.smul_induction_on hx (fun x hx y _ => by rw [ε.map_smulₛₗ]; exact Ideal.mul_mem_right _ _ (hI x hx))
        fun x y a b => by rw [map_add]; exact add_mem a b
    simpa only [he, map_sub, ε.map_smulₛₗ, ε1, smul_eq_mul, mul_one] using this _ (h.res k v)
  have mem := h.mem
  have hrel := h.rel
  have top := h.top
  clear h
  clear he
  generalize (twist s).map Φ = Ψ at *
  generalize (twist s).obj P = Q at *
  have rel : ∀ (J : Finset _) (i : ℤ), i + J.card + 1 = k → ∀ p, e (M J (i + 1) k (dif P i (i + 1) p)) = kos a (fun J => e (M J i k p)) J :=
    fun J i hi p => by simpa [kos, comm, comp, Units.smul_def, ed _ hi] using congrArg e (LinearMap.congr_fun (hrel J i k hi) p)
  obtain ⟨i, hi⟩ : ∃ i, i + (f : ℤ) = k := ⟨k - f, by omega⟩
  obtain ⟨w, hw⟩ := descend a (fun J i => e ∘ₗ M J i k) (i₀ := i) rel (fun J hJ => by
    have co : Coc (e ∘ₗ M J i k) := by
      rintro j rfl p
      refine (rel J j (by omega) p).trans (Finset.sum_eq_zero fun x hx => ?_)
      have := Finset.card_insert_of_notMem (Finset.mem_compl.1 hx)
      simp [(insert x J).eq_univ_of_card (by rw [Fintype.card_fin]; omega), top]
    refine R.cancel r.1 (R.vanish hl r.2 (by omega)) ?_
    obtain ⟨b1, h1⟩ := R.kill hz co
    obtain ⟨b2, h2⟩ := R.val val co
    obtain ⟨b0, b3, h3⟩ := eq J (by omega) i k hi
    rw [Submodule.bot_smul, Submodule.mem_bot] at h3
    simp only [Pi.sub_apply, comp] at h3
    rw [add_zero, hi] at h3
    refine ⟨b1 - b2 + e ∘ₗ b3, fun p => ?_⟩
    have := congrArg e (LinearMap.congr_fun h3 p)
    simp [← h1, ← h2, ed, eΦ, sm] at this ⊢
    linear_combination this) (fun j hj => R.vanish hl r' (by omega)) k (by omega)
  obtain ⟨b, hb⟩ := hw ∅ (by simp)
  have := hb v
  rw [(R.bd (k + 1) (by omega)).elim (dif P k (k + 1) v) 0, map_zero, LinearMap.sub_apply, sub_eq_zero, LinearMap.comp_apply] at this
  refine (Submodule.sub_mem_iff_right _ ?_).1 res
  rw [this, kos, LinearMap.sum_apply]
  exact sum_mem fun x _ => Ideal.mul_mem_right _ _ (hs _ (hI _ (I.mul_mem_left _ (mem x))))

end ArtinAllFields.CyclicPatchedModules.CommonCurve
