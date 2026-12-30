import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.Stability
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.RingTheory.Finiteness.Ideal
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false
noncomputable section
open Filter TensorProduct
namespace ArtinAllFieldsProofs.FlatLimitRings

theorem span_pow_le {R : Type} [CommRing R] : ∀ (r : ℕ) (g : Fin r → R) (m : ℕ),
    Ideal.span (Set.range g) ^ (r * m + 1) ≤ Ideal.span (Set.range fun j => g j ^ m)
  | 0, g, m => by simp [Set.range_eq_empty]
  | r + 1, g, m => by
    rw [← Fin.cons_self_tail g, Fin.range_cons, Ideal.span_insert,
      show (r + 1) * m + 1 = m + (r * m + 1) by ring]
    refine Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le ?_ ?_)
    · rw [Ideal.span_singleton_pow]
      exact Ideal.span_mono (by simp)
    · refine (span_pow_le r (Fin.tail g) m).trans (Ideal.span_mono ?_)
      rintro _ ⟨j, rfl⟩
      exact ⟨j.succ, by simp [Fin.tail]⟩

theorem mem_span_smul_top {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] {r : ℕ} (f : Fin r → R) {v : V}
    (h : v ∈ Ideal.span (Set.range f) • (⊤ : Submodule R V)) : ∃ W : Fin r → V, v = ∑ j, f j • W j := by
  refine Submodule.smul_induction_on (p := fun v => ∃ W : Fin r → V, v = ∑ j, f j • W j) h ?_ ?_
  · intro a ha n _
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 ha
    refine ⟨fun j => c j • n, ?_⟩
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_eq_mul, mul_smul, smul_comm]
  · rintro _ _ ⟨W1, rfl⟩ ⟨W2, rfl⟩
    exact ⟨W1 + W2, by simp [smul_add, Finset.sum_add_distrib]⟩

section Tens
variable {Q Λ P : Type} [CommRing Q] [CommRing Λ] [AddCommGroup P] [Module Q P] (x : Q →+* Λ)

theorem tmul_surj (hx : Function.Surjective x) :
    letI := x.toAlgebra; ∀ t : Λ ⊗[Q] P, ∃ v : P, (1 : Λ) ⊗ₜ[Q] v = t := by
  letI := x.toAlgebra
  intro t
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul l v =>
    obtain ⟨a, rfl⟩ := hx l
    refine ⟨a • v, ?_⟩
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]; rfl
  | add s t hs ht =>
    obtain ⟨v, rfl⟩ := hs; obtain ⟨w, rfl⟩ := ht
    exact ⟨v + w, by rw [TensorProduct.tmul_add]⟩

theorem tmul_eq_zero (hx : Function.Surjective x) (v : P) :
    letI := x.toAlgebra; (1 : Λ) ⊗ₜ[Q] v = 0 ↔ v ∈ RingHom.ker x • (⊤ : Submodule Q P) := by
  letI := x.toAlgebra
  let f : Q →ₐ[Q] Λ := Algebra.ofId Q Λ
  have hf : Function.Surjective f := hx
  let E := Ideal.quotientKerAlgEquivOfSurjective hf
  let Φ : Λ ⊗[Q] P ≃ₗ[Q] P ⧸ (RingHom.ker f • (⊤ : Submodule Q P)) :=
    (TensorProduct.congr E.toLinearEquiv (LinearEquiv.refl Q P)).symm ≪≫ₗ TensorProduct.quotTensorEquivQuotSMul P _
  have h1 : Φ ((1 : Λ) ⊗ₜ[Q] v) = Submodule.Quotient.mk v := by
    have : (E : (Q ⧸ RingHom.ker f) ≃ₗ[Q] Λ).symm 1 = Ideal.Quotient.mk _ 1 := by
      show E.symm 1 = _; rw [map_one, map_one]
    simp only [Φ, LinearEquiv.trans_apply, TensorProduct.congr_symm_tmul, LinearEquiv.refl_symm, LinearEquiv.refl_apply]
    rw [this, TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul]
  rw [← Φ.map_eq_zero_iff, h1, Submodule.Quotient.mk_eq_zero]
  rfl
end Tens

section Coord
variable {R V E : Type} [CommRing R] [AddCommGroup V] [Module R V]

theorem mem_smul_top_iff_repr (bs : Module.Basis E R V) (J : Ideal R) (v : V) :
    v ∈ J • (⊤ : Submodule R V) ↔ ∀ e, bs.repr v e ∈ J := by
  constructor
  · intro h
    refine Submodule.smul_induction_on (p := fun v => ∀ e, bs.repr v e ∈ J) h ?_ ?_
    · intro r hr n _ e
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact J.mul_mem_right _ hr
    · intro v w hv hw e
      simp only [map_add, Finsupp.add_apply]
      exact J.add_mem (hv e) (hw e)
  · intro h
    rw [← bs.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum]
    exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem_smul (h e) trivial

theorem good_free [Module.Free R V] (J1 J2 : Ideal R) {L B : ℕ} (a : Fin L → R) (k : Fin B → Fin L → R)
    (h : ∀ w : Fin L → R, ∑ l, a l * w l ∈ J1 → ∃ y : Fin B → R, ∀ l, w l - ∑ b, k b l * y b ∈ J2)
    (w : Fin L → V) (hw : ∑ l, a l • w l ∈ J1 • (⊤ : Submodule R V)) :
    ∃ y : Fin B → V, ∀ l, w l - ∑ b, k b l • y b ∈ J2 • (⊤ : Submodule R V) := by
  classical
  let bs := Module.Free.chooseBasis R V
  let c : Module.Free.ChooseBasisIndex R V → Fin L → R := fun e l => bs.repr (w l) e
  have hc : ∀ e, ∑ l, a l * c e l ∈ J1 := fun e => by
    have := (mem_smul_top_iff_repr bs J1 _).1 hw e
    simpa [c, map_sum, Finsupp.finsetSum_apply] using this
  let Y : Module.Free.ChooseBasisIndex R V → Fin B → R := fun e =>
    if ∀ l, c e l = 0 then 0 else (h (c e) (hc e)).choose
  have hY : ∀ e l, c e l - ∑ b, k b l * Y e b ∈ J2 := fun e l => by
    by_cases h0 : ∀ l, c e l = 0
    · simp [Y, h0]
    · simp only [Y, if_neg h0]; exact (h (c e) (hc e)).choose_spec l
  let s : Finset (Module.Free.ChooseBasisIndex R V) := Finset.univ.biUnion fun l => (bs.repr (w l)).support
  have hs : ∀ b e, Y e b ≠ 0 → e ∈ s := fun b e he => by
    by_contra hn
    apply he
    have h0 : ∀ l, c e l = 0 := fun l => by
      by_contra hl
      exact hn (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Finsupp.mem_support_iff.2 hl⟩)
    simp [Y, h0]
  refine ⟨fun b => bs.repr.symm (Finsupp.onFinset s (fun e => Y e b) (hs b)), fun l => ?_⟩
  rw [mem_smul_top_iff_repr bs]
  intro e
  simpa [map_sum, Finsupp.finsetSum_apply, c] using hY e l
end Coord

section
variable {I : Type} {R : I → Type} [∀ i, CommRing (R i)] {Λ : Type} [CommRing Λ]
  (𝒰 : Ultrafilter I) (x : (∀ i, R i) →+* Λ) {r : ℕ} (g : Fin r → ∀ i, R i)

def gi (i : I) : Ideal (R i) := Ideal.span (Set.range fun j => g j i)

theorem map_eval_pow (i : I) (n : ℕ) :
    Ideal.map (Pi.evalRingHom R i) (Ideal.span (Set.range g) ^ n) = gi g i ^ n := by
  rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp]; rfl

theorem map_x_pow (n : ℕ) :
    Ideal.map x (Ideal.span (Set.range g) ^ n) = Ideal.span (Set.range (x ∘ g)) ^ n := by
  rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp]

variable {𝒰 x g}
variable (hx : Function.Surjective x) (hker : ∀ a, x a = 0 ↔ ∀ n : ℕ, ∀ᶠ i in 𝒰, a i ∈ gi g i ^ n)
include hx hker

theorem ev_of_mem {a : ∀ i, R i} {n : ℕ} (h : x a ∈ Ideal.span (Set.range (x ∘ g)) ^ n) :
    ∀ᶠ i in 𝒰, a i ∈ gi g i ^ n := by
  rw [← map_x_pow, Ideal.mem_map_iff_of_surjective x hx] at h
  obtain ⟨b, hb, e⟩ := h
  have h0 : x (a - b) = 0 := by rw [map_sub, e, sub_self]
  refine ((hker _).1 h0 n).mono fun i hi => ?_
  have hbi : b i ∈ gi g i ^ n := by
    rw [← map_eval_pow]; exact Ideal.mem_map_of_mem _ hb
  simpa using Ideal.add_mem _ hi hbi

omit hx in
theorem mem_of_ev {a : ∀ i, R i} {n : ℕ} (h : ∀ᶠ i in 𝒰, a i ∈ gi g i ^ n) :
    x a ∈ Ideal.span (Set.range (x ∘ g)) ^ n := by
  classical
  obtain ⟨t, G, hG⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (Ideal.FG.pow (n := n) (Submodule.fg_span (R := ∀ i, R i) (M := ∀ i, R i) (Set.finite_range g)))
  have hGi : ∀ i, gi g i ^ n = Ideal.span (Set.range fun s => G s i) := fun i => by
    rw [← map_eval_pow, ← hG, Ideal.map_span, ← Set.range_comp]; rfl
  have h' : ∀ᶠ i in 𝒰, ∃ c : Fin t → R i, ∑ s, c s • G s i = a i :=
    h.mono fun i hi => by rw [hGi] at hi; exact (Submodule.mem_span_range_iff_exists_fun _).1 hi
  let C : Fin t → ∀ i, R i := fun s i => if hh : ∃ c : Fin t → R i, ∑ s, c s • G s i = a i then hh.choose s else 0
  have hb : ∑ s, C s * G s ∈ Ideal.span (Set.range g) ^ n := by
    rw [← hG]; exact Ideal.sum_mem _ fun s _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨s, rfl⟩)
  have h0 : x (a - ∑ s, C s * G s) = 0 := by
    refine (hker _).2 fun n' => h'.mono fun i hi => ?_
    have : (a - ∑ s, C s * G s) i = 0 := by
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, C, dif_pos hi]
      rw [sub_eq_zero]; exact (hi.choose_spec).symm
    rw [this]; exact Ideal.zero_mem _
  have : x a = x (∑ s, C s * G s) := by rw [← sub_eq_zero, ← map_sub, h0]
  rw [this, ← map_x_pow]
  exact Ideal.mem_map_of_mem _ hb

theorem ev_good [IsNoetherianRing Λ] {L : ℕ} (a : Fin L → ∀ i, R i) :
    ∃ (B : ℕ) (k : Fin B → Fin L → ∀ i, R i) (c : ℕ), (∀ b, ∑ l, x (a l) * x (k b l) = 0) ∧
      ∀ N : ℕ, ∀ᶠ i in 𝒰, ∀ w : Fin L → R i, ∑ l, a l i * w l ∈ gi g i ^ (N + c) →
        ∃ y : Fin B → R i, ∀ l, w l - ∑ b, k b l i * y b ∈ gi g i ^ N := by
  classical
  let 𝔪 : Ideal Λ := Ideal.span (Set.range (x ∘ g))
  let φ : (Fin L → Λ) →ₗ[Λ] Λ := Fintype.linearCombination Λ (fun l => x (a l))
  have hφ : ∀ v, φ v = ∑ l, v l * x (a l) := fun v => by
    simp [φ, Fintype.linearCombination_apply]
  obtain ⟨B, h, hh⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian (LinearMap.ker φ))
  choose k hk using fun b l => hx (h b l)
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul 𝔪 (Submodule.span Λ (Set.range fun l => x (a l)))
  have hker_h : ∀ b, φ (h b) = 0 := fun b => by
    have : h b ∈ LinearMap.ker φ := hh ▸ Submodule.subset_span ⟨b, rfl⟩
    exact this
  refine ⟨B, k, c, fun b => ?_, fun N => ?_⟩
  · rw [← hker_h b, hφ]; exact Finset.sum_congr rfl fun l _ => by rw [hk, mul_comm]
  by_contra hne
  rw [← Ultrafilter.eventually_not] at hne
  let bad : I → Prop := fun i => ∃ w : Fin L → R i, ∑ l, a l i * w l ∈ gi g i ^ (N + c) ∧
    ∀ y : Fin B → R i, ∃ l, w l - ∑ b, k b l i * y b ∉ gi g i ^ N
  have hbad : ∀ᶠ i in 𝒰, bad i := hne.mono fun i hi => by
    push Not at hi; exact hi
  let W : Fin L → ∀ i, R i := fun l i => if hb : bad i then hb.choose l else 0
  have h1 : ∀ᶠ i in 𝒰, (∑ l, a l * W l) i ∈ gi g i ^ (N + c) := hbad.mono fun i hi => by
    simpa only [Finset.sum_apply, Pi.mul_apply, W, dif_pos hi] using hi.choose_spec.1
  have h2 := mem_of_ev hker h1
  rw [map_sum] at h2
  have h3 : ∑ l, x (W l) • x (a l) ∈ 𝔪 ^ N • Submodule.span Λ (Set.range fun l => x (a l)) := by
    have hin : ∑ l, x (W l) • x (a l) ∈ 𝔪 ^ (N + c) • (⊤ : Submodule Λ Λ) ⊓
        Submodule.span Λ (Set.range fun l => x (a l)) := by
      refine ⟨?_, Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)⟩
      have h2' : ∑ l, x (W l) * x (a l) ∈ 𝔪 ^ (N + c) := by
        simpa only [map_mul, mul_comm] using h2
      show _ ∈ 𝔪 ^ (N + c) • (⊤ : Submodule Λ Λ)
      rw [smul_eq_mul, Ideal.mul_top]
      simpa only [smul_eq_mul] using h2'
    rw [hc (N + c) (Nat.le_add_left c N), Nat.add_sub_cancel] at hin
    exact Submodule.smul_mono le_rfl inf_le_right hin
  obtain ⟨d, hd, e⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum _ _ _).1 h3
  rw [Finsupp.sum_fintype _ _ (by simp)] at e
  have h4 : (fun l => x (W l) - d l) ∈ LinearMap.ker φ := by
    rw [LinearMap.mem_ker, hφ]
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    simpa only [smul_eq_mul] using e.symm
  rw [← hh] at h4
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun Λ).1 h4
  choose Y hY using fun b => hx (z b)
  have h5 : ∀ l, ∀ᶠ i in 𝒰, (W l - ∑ b, k b l * Y b) i ∈ gi g i ^ N := fun l => by
    refine ev_of_mem hx hker ?_
    have hzl := congrFun hz l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hzl
    have : x (W l - ∑ b, k b l * Y b) = d l := by
      rw [map_sub, map_sum]
      simp only [map_mul, hk, hY]
      rw [show ∑ b, h b l * z b = ∑ b, z b * h b l from Finset.sum_congr rfl fun b _ => mul_comm _ _, hzl]
      ring
    rw [this]; exact hd l
  obtain ⟨i, hib, hi5⟩ := (hbad.and (Filter.eventually_all.2 h5)).exists
  obtain ⟨l, hl⟩ := hib.choose_spec.2 fun b => Y b i
  apply hl
  have := hi5 l
  simpa only [Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, W, dif_pos hib] using this

variable {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (R i) (V i)]

omit hx in
theorem ev_of_smul {u : ∀ i, V i} (h : u ∈ RingHom.ker x • (⊤ : Submodule (∀ i, R i) (∀ i, V i))) :
    ∀ n : ℕ, ∀ᶠ i in 𝒰, u i ∈ gi g i ^ n • (⊤ : Submodule (R i) (V i)) := by
  refine Submodule.smul_induction_on
    (p := fun u : ∀ i, V i => ∀ n : ℕ, ∀ᶠ i in 𝒰, u i ∈ gi g i ^ n • (⊤ : Submodule (R i) (V i))) h ?_ ?_
  · intro k hk v _ n
    exact ((hker k).1 hk n).mono fun i hi => Submodule.smul_mem_smul hi trivial
  · intro u w hu hw n
    exact ((hu n).and (hw n)).mono fun i hi => Submodule.add_mem _ hi.1 hi.2

omit hx in
theorem smul_of_ev {ν : I → ℕ} (hν : Tendsto ν 𝒰 atTop) {u : ∀ i, V i}
    (h : ∀ n : ℕ, ∀ᶠ i in 𝒰, u i ∈ gi g i ^ n • (⊤ : Submodule (R i) (V i))) :
    u ∈ RingHom.ker x • (⊤ : Submodule (∀ i, R i) (∀ i, V i)) := by
  classical
  let Pm : I → ℕ → Prop := fun i m => u i ∈ gi g i ^ (r * m + 1) • (⊤ : Submodule (R i) (V i))
  let m : I → ℕ := fun i => Nat.findGreatest (Pm i) (ν i)
  have hm : ∀ n, ∀ᶠ i in 𝒰, n ≤ m i ∧ Pm i (m i) := fun n =>
    ((h (r * n + 1)).and (hν.eventually (eventually_ge_atTop n))).mono fun i hi =>
      ⟨Nat.le_findGreatest hi.2 hi.1, Nat.findGreatest_spec hi.2 hi.1⟩
  have hW : ∀ i, Pm i (m i) → ∃ W : Fin r → V i, u i = ∑ j, g j i ^ m i • W j := fun i hi =>
    mem_span_smul_top (fun j => g j i ^ m i)
      (Submodule.smul_mono_left (span_pow_le r (fun j => g j i) (m i)) hi)
  let W : Fin r → ∀ i, V i := fun j i => if hi : Pm i (m i) then (hW i hi).choose j else 0
  let k : Fin r → ∀ i, R i := fun j i => g j i ^ m i
  let ε : ∀ i, R i := fun i => if Pm i (m i) then 0 else 1
  have hk : ∀ j, k j ∈ RingHom.ker x := fun j => by
    rw [RingHom.mem_ker, hker]
    intro n
    exact (hm n).mono fun i hi => Ideal.pow_le_pow_right hi.1
      (Ideal.pow_mem_pow (Ideal.subset_span ⟨j, rfl⟩ : g j i ∈ gi g i) _)
  have hε : ε ∈ RingHom.ker x := by
    rw [RingHom.mem_ker, hker]
    intro n
    refine (hm 0).mono fun i hi => ?_
    simp only [ε, if_pos hi.2]; exact Ideal.zero_mem _
  have e : u = ∑ j, k j • W j + ε • u := by
    funext i
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply', k, W, ε]
    by_cases hi : Pm i (m i)
    · simp only [dif_pos hi, if_pos hi, zero_smul, add_zero]
      exact (hW i hi).choose_spec
    · simp [dif_neg hi, if_neg hi]
  rw [e]
  exact Submodule.add_mem _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem_smul (hk j) trivial)
    (Submodule.smul_mem_smul hε trivial)

omit hx hker in
theorem smul_one_tmul (q : ∀ i, R i) (v : ∀ i, V i) :
    letI := x.toAlgebra; x q • ((1 : Λ) ⊗ₜ[∀ i, R i] v) = (1 : Λ) ⊗ₜ[∀ i, R i] (q • v) := by
  letI := x.toAlgebra
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  rfl

theorem flat_lim [IsNoetherianRing Λ] {ν : I → ℕ} (hν : Tendsto ν 𝒰 atTop) [∀ i, Module.Free (R i) (V i)] :
    letI := x.toAlgebra; Module.Flat Λ (TensorProduct (∀ i, R i) Λ (∀ i, V i)) := by
  letI := x.toAlgebra
  classical
  refine Module.Flat.of_forall_isTrivialRelation ?_
  intro L f m hrel
  choose a ha using fun l => hx (f l)
  choose v hv using fun l => tmul_surj (P := ∀ i, V i) x hx (m l)
  have hsum : (1 : Λ) ⊗ₜ[∀ i, R i] (∑ l, a l • v l) = 0 := by
    rw [← hrel, TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [← hv, ← ha, smul_one_tmul]
  have h0 : (∑ l, a l • v l) ∈ RingHom.ker x • (⊤ : Submodule (∀ i, R i) (∀ i, V i)) :=
    (tmul_eq_zero (P := ∀ i, V i) x hx _).1 hsum
  have hev : ∀ n : ℕ, ∀ᶠ i in 𝒰, (∑ l, a l • v l) i ∈ gi g i ^ n • (⊤ : Submodule (R i) (V i)) :=
    ev_of_smul (V := V) hker h0
  obtain ⟨B, k, c, hrelk, hgood⟩ := ev_good hx hker a
  let T : I → ℕ → Prop := fun i N => (∀ w : Fin L → R i, ∑ l, a l i * w l ∈ gi g i ^ (N + c) →
      ∃ y : Fin B → R i, ∀ l, w l - ∑ b, k b l i * y b ∈ gi g i ^ N) ∧
    ∑ l, a l i • v l i ∈ gi g i ^ (N + c) • (⊤ : Submodule (R i) (V i))
  let Nm : I → ℕ := fun i => Nat.findGreatest (T i) (ν i)
  have hT : ∀ n, ∀ᶠ i in 𝒰, n ≤ Nm i ∧ T i (Nm i) := fun n =>
    (((hgood n).and (hev (n + c))).and (hν.eventually (eventually_ge_atTop n))).mono fun i hi => by
      have hTi : T i n := ⟨hi.1.1, by simpa only [Finset.sum_apply, Pi.smul_apply'] using hi.1.2⟩
      exact ⟨Nat.le_findGreatest hi.2 hTi, Nat.findGreatest_spec hi.2 hTi⟩
  have hy : ∀ i, T i (Nm i) → ∃ y : Fin B → V i, ∀ l, v l i - ∑ b, k b l i • y b ∈
      gi g i ^ Nm i • (⊤ : Submodule (R i) (V i)) := fun i hi =>
    good_free _ _ (fun l => a l i) (fun b l => k b l i) hi.1 (fun l => v l i) hi.2
  let Y : Fin B → ∀ i, V i := fun b i => if hi : T i (Nm i) then (hy i hi).choose b else 0
  have hres : ∀ l, v l - ∑ b, k b l • Y b ∈ RingHom.ker x • (⊤ : Submodule (∀ i, R i) (∀ i, V i)) :=
    fun l => smul_of_ev hker hν fun n => (hT n).mono fun i hi => by
      have := (hy i hi.2).choose_spec l
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply', Y, dif_pos hi.2]
      exact Submodule.smul_mono_left (Ideal.pow_le_pow_right hi.1) this
  refine ⟨B, fun l b => x (k b l), fun b => (1 : Λ) ⊗ₜ[∀ i, R i] Y b, fun l => ?_, fun b => ?_⟩
  · have h0 := (tmul_eq_zero x hx _).2 (hres l)
    rw [TensorProduct.tmul_sub, sub_eq_zero, hv, TensorProduct.tmul_sum] at h0
    rw [h0]
    exact Finset.sum_congr rfl fun b _ => (smul_one_tmul (x := x) _ _).symm
  · rw [← hrelk b]
    exact Finset.sum_congr rfl fun l _ => by rw [ha]

theorem flat_lim_base [IsNoetherianRing Λ] {ν : I → ℕ} (hν : Tendsto ν 𝒰 atTop) [∀ i, Module.Free (R i) (V i)]
    {A : Type} [CommRing A] (f : Λ →+* A) :
    letI := (f.comp x).toAlgebra; Module.Flat A (TensorProduct (∀ i, R i) A (∀ i, V i)) := by
  letI : Algebra (∀ i, R i) Λ := x.toAlgebra
  letI : Algebra Λ A := f.toAlgebra
  letI : Algebra (∀ i, R i) A := (f.comp x).toAlgebra
  haveI : IsScalarTower (∀ i, R i) Λ A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Module.Flat Λ (TensorProduct (∀ i, R i) Λ (∀ i, V i)) := flat_lim hx hker hν
  exact Module.Flat.of_linearEquiv
    (TensorProduct.AlgebraTensorModule.cancelBaseChange (∀ i, R i) Λ A A (∀ i, V i)).symm
end
end ArtinAllFieldsProofs.FlatLimitRings
