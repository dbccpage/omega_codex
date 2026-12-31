import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.CompleteSubmoduleRetraction
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open ArtinAllFields.EF.An

section Psum
variable {p : ℕ} {R B κ : Type} [CommRing R] [Ring B] [Algebra R B] {x y : κ → B}

theorem natPow_dvd_mul (e : ℕ) (a : B) {u : B} (h : (p : B) ^ e ∣ u) : (p : B) ^ e ∣ a * u := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨a * c, by rw [← mul_assoc, ← mul_assoc, ((Nat.cast_commute p a).pow_left e).eq]⟩

theorem natPow_dvd_smul (e : ℕ) (r : R) {u : B} (h : (p : B) ^ e ∣ u) : (p : B) ^ e ∣ r • u := by
  rw [Algebra.smul_def]
  exact natPow_dvd_mul e _ h

theorem mem_span_pow_smul_top (e : ℕ) (u : B) :
    u ∈ (Ideal.span {(p : R)} ^ e • ⊤ : Submodule R B) ↔ (p : B) ^ e ∣ u := by
  have hs (c : B) : ((p : R) ^ e) • c = (p : B) ^ e * c := by
    rw [Algebra.smul_def, map_pow, map_natCast]
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨c, _, hc⟩ => ⟨c, by rw [← hc, hs]⟩, fun ⟨c, hc⟩ => ⟨c, trivial, by rw [hs, hc]⟩⟩

theorem eq_of_natPow_dvd (hc : IsAdicComplete (Ideal.span {(p : R)}) B) {u v : B} (h : ∀ e : ℕ, (p : B) ^ e ∣ u - v) :
    u = v :=
  sub_eq_zero.1 <| hc.toIsHausdorff.haus' _ fun e => SModEq.zero.2 ((mem_span_pow_smul_top (R := R) e _).2 (h e))

theorem exists_sum (hc : IsAdicComplete (Ideal.span {(p : R)}) B) (hx : ∀ e : ℕ, ∀ᶠ α in cofinite, (p : B) ^ e ∣ x α) :
    ∃ L : B, ∀ e : ℕ, ∀ᶠ s in atTop, (p : B) ^ e ∣ L - ∑ i ∈ s, x i := by
  classical
  let A : ℕ → Finset κ := fun e => (eventually_cofinite.1 (hx e)).toFinset
  have hA (e : ℕ) (α : κ) (h : α ∉ A e) : (p : B) ^ e ∣ x α := by
    by_contra hn
    exact h (by simpa [A] using hn)
  have key (e : ℕ) (s : Finset κ) (h : A e ⊆ s) : (p : B) ^ e ∣ (∑ i ∈ s, x i) - ∑ i ∈ A e, x i := by
    rw [← Finset.sum_sdiff h, add_sub_cancel_right]
    exact Finset.dvd_sum fun i hi => hA e i (Finset.mem_sdiff.1 hi).2
  have mono {m n : ℕ} (h : m ≤ n) : A m ⊆ A n := by
    intro α hα
    have hα' : ¬ (p : B) ^ m ∣ x α := by simpa [A] using hα
    by_contra hn
    exact hα' ((pow_dvd_pow _ h).trans (hA n α hn))
  obtain ⟨L, hL⟩ := hc.toIsPrecomplete.prec' (fun e => ∑ i ∈ A e, x i) fun {m n} h => by
    rw [SModEq.sub_mem, mem_span_pow_smul_top, ← dvd_neg, neg_sub]
    exact key m _ (mono h)
  refine ⟨L, fun e => eventually_atTop.2 ⟨A e, fun s hs => ?_⟩⟩
  have h1 : (p : B) ^ e ∣ (∑ i ∈ A e, x i) - L := (mem_span_pow_smul_top (R := R) e _).1 (SModEq.sub_mem.1 (hL e))
  have h2 := (key e s hs).add h1
  rw [← dvd_neg, neg_sub]
  simpa using h2

theorem psum_spec (hc : IsAdicComplete (Ideal.span {(p : R)}) B) (hx : ∀ e : ℕ, ∀ᶠ α in cofinite, (p : B) ^ e ∣ x α)
    (e : ℕ) : ∀ᶠ s in atTop, (p : B) ^ e ∣ psum p x - ∑ i ∈ s, x i :=
  Classical.epsilon_spec (exists_sum hc hx) e

theorem psum_unique (hc : IsAdicComplete (Ideal.span {(p : R)}) B) {L : B}
    (h : ∀ e : ℕ, ∀ᶠ s in atTop, (p : B) ^ e ∣ L - ∑ i ∈ s, x i) : psum p x = L := by
  refine eq_of_natPow_dvd hc fun e => ?_
  have h' : ∀ᶠ s in atTop, (p : B) ^ e ∣ psum p x - ∑ i ∈ s, x i :=
    Classical.epsilon_spec (p := fun u : B => ∀ e : ℕ, ∀ᶠ s in atTop, (p : B) ^ e ∣ u - ∑ i ∈ s, x i) ⟨L, h⟩ e
  obtain ⟨s, h1, h2⟩ := (h'.and (h e)).exists
  simpa using dvd_sub h1 h2

theorem psum_zero (hc : IsAdicComplete (Ideal.span {(p : R)}) B) : psum p (fun _ : κ => (0 : B)) = 0 :=
  psum_unique hc fun e => Eventually.of_forall fun s => by simp

theorem psum_add (hc : IsAdicComplete (Ideal.span {(p : R)}) B) (hx : ∀ e : ℕ, ∀ᶠ α in cofinite, (p : B) ^ e ∣ x α)
    (hy : ∀ e : ℕ, ∀ᶠ α in cofinite, (p : B) ^ e ∣ y α) : psum p (fun α => x α + y α) = psum p x + psum p y := by
  refine psum_unique hc fun e => ((psum_spec hc hx e).and (psum_spec hc hy e)).mono fun s h => ?_
  rw [Finset.sum_add_distrib, add_sub_add_comm]
  exact h.1.add h.2

theorem psum_smul (hc : IsAdicComplete (Ideal.span {(p : R)}) B) (hx : ∀ e : ℕ, ∀ᶠ α in cofinite, (p : B) ^ e ∣ x α)
    (r : R) : psum p (fun α => r • x α) = r • psum p x := by
  refine psum_unique hc fun e => (psum_spec hc hx e).mono fun s h => ?_
  rw [← Finset.smul_sum, ← smul_sub]
  exact natPow_dvd_smul e r h

end Psum

variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N]
  {F : Model 𝔈 K} {P : Par N} {G B : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [Ring B] [Algebra (NormalClosureIntegers K)[X] B] {ρ : GL (Fin N) K → B}

theorem exists_saturated_testVector_submodule (h : P.IsSub ρ) : ∃ M : Submodule (NormalClosureIntegers K)[X] (G → Pole p (F.Idx N) → B),
    (∀ t, t ∈ M ↔ IsTest F P ρ S t) ∧ ∀ t, p • t ∈ M → t ∈ M := by
  have hc := h.complete
  have := h.free
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have mv_add {t u : G → Pole p (F.Idx N) → B} (ht : IsTest F P ρ S t) (hu : IsTest F P ρ S u) (g k : GL (Fin N) K)
      (c : G) (β : Pole p (F.Idx N)) :
      mv F (integersToAlgebraHom K B) S.π (t + u) g k c β = mv F (integersToAlgebraHom K B) S.π t g k c β + mv F (integersToAlgebraHom K B) S.π u g k c β := by
    simp only [mv, Pi.add_apply, mul_add]
    exact psum_add hc (fun e => (ht.null _ e).mono fun α hα => natPow_dvd_mul e _ hα)
      (fun e => (hu.null _ e).mono fun α hα => natPow_dvd_mul e _ hα)
  have mv_smul {t : G → Pole p (F.Idx N) → B} (ht : ∀ c (e : ℕ), ∀ᶠ α in cofinite, (p : B) ^ e ∣ t c α) (r : (NormalClosureIntegers K)[X])
      (g k : GL (Fin N) K) (c : G) (β : Pole p (F.Idx N)) :
      mv F (integersToAlgebraHom K B) S.π (r • t) g k c β = r • mv F (integersToAlgebraHom K B) S.π t g k c β := by
    simp only [mv, Pi.smul_apply, mul_smul_comm]
    exact psum_smul hc (fun e => (ht _ e).mono fun α hα => natPow_dvd_mul e _ hα) r
  let M : Submodule (NormalClosureIntegers K)[X] (G → Pole p (F.Idx N) → B) :=
    { carrier := {t | IsTest F P ρ S t}
      zero_mem' :=
        { null := fun c e => Eventually.of_forall fun α => dvd_zero _
          act := fun g _ k _ c β => by
            have h0 : mv F (integersToAlgebraHom K B) S.π (0 : G → Pole p (F.Idx N) → B) g k c β = 0 := by
              simp only [mv, Pi.zero_apply, mul_zero]
              exact psum_zero hc
            simp [h0]
          cts := fun e => ⟨⊤, fun u _ c α => by simp⟩ }
      add_mem' := fun {t u} ht hu =>
        { null := fun c e => ((ht.null c e).and (hu.null c e)).mono fun α hα => hα.1.add hα.2
          act := fun g hg k hk c β => by
            rw [mv_add ht hu, mul_add, add_mul, ht.act g hg k hk c β, hu.act g hg k hk c β]
            rfl
          cts := fun e => by
            obtain ⟨U, hU⟩ := ht.cts e
            obtain ⟨V, hV⟩ := hu.cts e
            refine ⟨U ⊓ V, fun v hv c α => ?_⟩
            simp only [Pi.add_apply]
            rw [add_sub_add_comm]
            exact (hU v hv.1 c α).add (hV v hv.2 c α) }
      smul_mem' := fun r t ht =>
        { null := fun c e => (ht.null c e).mono fun α hα => natPow_dvd_smul e r hα
          act := fun g hg k hk c β => by
            rw [mv_smul ht.null r, mul_smul_comm, smul_mul_assoc, ht.act g hg k hk c β]
            rfl
          cts := fun e => by
            obtain ⟨U, hU⟩ := ht.cts e
            refine ⟨U, fun u hu c α => ?_⟩
            simp only [Pi.smul_apply]
            rw [← smul_sub]
            exact natPow_dvd_smul e r (hU u hu c α) } }
  refine ⟨M, fun t => Iff.rfl, fun t ht => ?_⟩
  have ht' : IsTest F P ρ S (p • t) := ht
  have cancel {u : B} {e : ℕ} (hu : (p : B) ^ (e + 1) ∣ p • u) : (p : B) ^ e ∣ u := by
    obtain ⟨c, hc'⟩ := hu
    refine ⟨c, nsmul_right_injective hp ?_⟩
    simp only [nsmul_eq_mul] at hc' ⊢
    rw [hc', pow_succ', mul_assoc]
  have tnull (c : G) (e : ℕ) : ∀ᶠ α in cofinite, (p : B) ^ e ∣ t c α :=
    (ht'.null c (e + 1)).mono fun α hα => cancel hα
  refine show IsTest F P ρ S t from { null := tnull, act := fun g hg k hk c β => ?_, cts := fun e => ?_ }
  · refine nsmul_right_injective hp ?_
    have h1 := ht'.act g hg k hk c β
    rw [← Nat.cast_smul_eq_nsmul (NormalClosureIntegers K)[X] p t, mv_smul tnull, Nat.cast_smul_eq_nsmul, mul_smul_comm,
      smul_mul_assoc] at h1
    simp only [Pi.smul_apply, Nat.cast_smul_eq_nsmul] at h1
    exact h1
  · obtain ⟨U, hU⟩ := ht'.cts (e + 1)
    refine ⟨U, fun u hu c α => cancel ?_⟩
    rw [smul_sub]
    exact hU u hu c α

end ArtinAllFieldsProofs.CompleteSubmoduleRetraction
