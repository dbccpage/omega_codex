import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.CurveFunctions
noncomputable section
namespace ArtinAllFields.SphereSpectrum.PerfectRings
open Topology Function Filter
open scoped Classical nonZeroDivisors
set_option linter.unusedSectionVars false
open Meas
variable {p : ℕ} [hp : Fact p.Prime] {E 𝔞 𝔟 k J : Type} [Field E] [CharZero E] [Field k] [CharP k p] [TopologicalSpace k] [DiscreteTopology k]
  [AddCommGroup 𝔞] [Module E 𝔞] [TopologicalSpace 𝔞] [Tate 𝔞] [ContinuousConstSMul E 𝔞]
  [AddCommGroup 𝔟] [Module E 𝔟] [TopologicalSpace 𝔟] [Tate 𝔟] [ContinuousConstSMul E 𝔟] [Fintype J] [DecidableEq J]
  {S : Set (J → E)} {v w ξ : J → E} {f : PseudoMeasureFunctions 𝔞 𝔟 k J} {g : 𝔞 → PseudoMeasure 𝔟 k} {h : PseudoMeasure 𝔟 k}

@[simp] theorem onLine_ps (n : v ≠ 0) (m : Meas 𝔟 k) : onLine n (ps m) = ps (Meas.map (line 𝔟 v) m) := PseudoMeasure.map_ps _ _
@[simp] theorem onLine_τ (n : v ≠ 0) (t : 𝔟) : onLine n (τ k t) = τ k (line 𝔟 v t) := PseudoMeasure.map_τ _ _
theorem onLine_reg (n : v ≠ 0) : h ∈ reg 𝔟 k → onLine n h ∈ reg _ k := (tame_map _).mem
@[simp] theorem pull_apply (n : v ≠ 0) (x) : pull n g x = onLine n (g (form 𝔞 v x)) := rfl
theorem pull_reg (n : v ≠ 0) : g ∈ Reg 𝔟 𝔞 k → pull n g ∈ Reg _ _ k := (tame_map _).conj_mem _
theorem pull_bdd (n : v ≠ 0) : g ∈ Bdd 𝔟 𝔞 k → pull n g ∈ Bdd _ _ k := (tame_map _).conj_bdd _
theorem line_add (y : 𝔟) : line 𝔟 (v + w) y = line 𝔟 v y + line 𝔟 w y := funext fun _ => add_smul ..
theorem line_smul (a : E) (y : 𝔟) : line 𝔟 (a • v) y = line 𝔟 v (a • y) := funext fun i => by simp [line_apply, smul_smul, mul_comm]
@[simp] theorem line_zero (y : 𝔟) : line 𝔟 (0 : J → E) y = 0 := funext fun _ => zero_smul E y
@[simp] theorem form_zero (y) : form 𝔟 (0 : J → E) y = 0 := by simp [form_apply]
theorem form_add (y) : form 𝔟 (v + w) y = form 𝔟 v y + form 𝔟 w y := by simp [form_apply, add_smul, Finset.sum_add_distrib]
theorem form_smul (a : E) (y) : form 𝔟 (a • v) y = a • form 𝔟 v y := by simp [form_apply, mul_smul, Finset.smul_sum]

theorem mem_constantSubalgebra_iff : f ∈ DirectionConstantSubalgebra 𝔞 𝔟 k ξ ↔ f ∈ Reg _ _ k ∧ (∀ t, Periodic f (line 𝔞 ξ t)) ∧ ∀ x, ∃ m : Meas _ k, IsSupportedOnSet {l | form 𝔟 ξ l = 0} m ∧ ps m = f x := by
  simp only [DirectionConstantSubalgebra, Algebra.mem_inf, Algebra.mem_iInf, AlgHom.mem_equalizer, and_assoc, funext_iff]; rfl

theorem dual_dot (ξ : Module.Dual E (J → E)) (v) : (fun i => ξ (Pi.single i 1)) ⬝ᵥ v = ξ v := LinearMap.congr_fun ((dotProductEquiv E J).apply_symm_apply ξ) v

theorem exists_algebraMap_eq_of_span_eq_top (sp : Submodule.span E S = ⊤) (r : f ∈ Reg _ _ k) (h : ∀ ξ ∈ S, f ∈ DirectionConstantSubalgebra 𝔞 𝔟 k ξ) : ∃ c, algebraMap k _ c = f := by
  obtain ⟨m, e⟩ := mem_reg.1 (Reg.apply r 0)
  have all (w) : w ∈ Submodule.span E S := sp ▸ trivial
  have per (w : J → E) (t) : line 𝔞 w t ∈ periods f := by
    induction all w using Submodule.closure_induction with
    | zero => simp
    | add _ _ _ _ a b => rw [line_add]; exact add_mem a b
    | smul_mem a ξ m => rw [line_smul]; exact (mem_constantSubalgebra_iff.1 (h ξ m)).2.1 _
  refine ⟨mass m, funext fun x => ?_⟩
  have : x ∈ periods f := by rw [← Finset.univ_sum_single x]; exact sum_mem fun i _ => by simpa using per (std E i) (x i)
  rw [Periodic.eq this, ← e, Pi.algebraMap_apply, ← ps.commutes]; congr 1; ext ψ c
  let q (v w : J → E) : C(J → 𝔟, J → 𝔟) := ⟨fun l => line 𝔟 v (form 𝔟 w l), by fun_prop⟩
  have per (v w) : q v w ∈ periods fun r : C(J → 𝔟, J → 𝔟) => m fun l => ψ (r l) := by
    induction all w using Submodule.closure_induction with
    | zero => intro; simp [q]
    | add _ _ _ _ a b => convert add_mem a b using 1; ext1; simp [q, form_add]
    | smul_mem a ξ s =>
      obtain ⟨n, o, z⟩ := (mem_constantSubalgebra_iff.1 (h ξ s)).2.2 0
      obtain rfl := ps_injective (z.trans e.symm)
      exact fun r => o.congr (fun l (z : _ = _) => by simp [q, form_smul, z]) (c.comp' (map_continuous _))
  have := sum_mem fun i (_ : i ∈ Finset.univ) => per (std E i) (std E i)
  rw [Meas.algebraMap_apply c, mass_apply, ← int_mul']; simpa [q, Finset.univ_sum_single] using (this 0).symm

def loc {A : Type} [CommRing A] [Algebra k A] (B : Subalgebra k A) (M : Submonoid A) : Subalgebra k A where
  carrier := {f | ∃ d ∈ B, d ∈ M ∧ d * f ∈ B}
  mul_mem' := fun ⟨d, a, u, h⟩ ⟨e, b, v, g⟩ => ⟨d * e, mul_mem a b, mul_mem u v, by convert mul_mem h g using 1; ring⟩
  add_mem' := fun ⟨d, a, u, h⟩ ⟨e, b, v, g⟩ => ⟨d * e, mul_mem a b, mul_mem u v, by convert add_mem (mul_mem h b) (mul_mem g a) using 1; ring⟩
  algebraMap_mem' c := ⟨1, one_mem _, one_mem _, by simp⟩

theorem le_loc {A : Type} [CommRing A] [Algebra k A] {B : Subalgebra k A} {M} : B ≤ loc B M := fun _ h => ⟨1, one_mem _, one_mem _, by simpa⟩

namespace Kernel
variable [One 𝔞] [One 𝔟] (D : Kernel p E 𝔞 𝔟 k)

theorem K_zero : (D.arr J).K 0 = ⊥ := iSup_neg (not_not.2 rfl)
theorem mem_K (n : v ≠ 0) : f ∈ (D.arr J).K v ↔ ∃ g ∈ D.curve, pull n g = f := by rw [show (D.arr J).K v = _ from iSup_pos n]; rfl
theorem pull_K (n : v ≠ 0) (m : g ∈ D.curve) : pull n g ∈ (D.arr J).K v := (D.mem_K n).2 ⟨g, m, rfl⟩
theorem pull_R (s : v ∈ S) (n : v ≠ 0) (m : g ∈ D.curve) : pull n g ∈ (D.arr J).R S := le_iSup₂ (f := fun v (_ : v ∈ S) => (D.arr J).K v) v s (D.pull_K n m)

theorem R_le {B} (h : ∀ v ∈ S, ∀ n : v ≠ 0, ∀ g ∈ D.curve, pull n g ∈ B) : (D.arr J).R S ≤ B :=
  iSup₂_le fun v s => iSup_le fun n => Subalgebra.map_le.2 (h v s n)

theorem curve_apply (m : g ∈ D.curve) (x) : g x ∈ pole 𝔟 k := (D.curve_pole m).mono fun _ h => h x

theorem exists_local {K : OpenAddSubgroup 𝔞} (c : IsCompact (K : Set 𝔞)) (n : v ≠ 0) (m : h ∈ pole 𝔟 k) : pull n (cs k K 0 · • h) ∈ (D.arr J).O ⊔ (D.arr J).K v := by
  have b := Bdd.scalar (isSch_cs c 0).per h
  obtain ⟨f, m, r⟩ := D.exists_curve (Bdd.per b) (fun _ => Submodule.smul_mem _ _ m) c fun x n => by simp [cs, n]
  rw [← sub_add_cancel (cs k K 0 · • h) f, map_add]
  exact add_mem (Algebra.mem_sup_left (pull_reg n (Bdd.mem (sub_mem b (D.curve_bdd m)) r))) (Algebra.mem_sup_right (D.pull_K n m))

include D in
theorem one_mem_span {Q : 𝔟 → Prop} (q : ∀ᶠ t in 𝓝 0, Q t) : 1 ∈ Submodule.span k {f | ∃ a : E, Q (a • 1) ∧ ∃ h ∈ pole 𝔟 k, τ k (a • 1) * h = f} := by
  obtain ⟨M, -, hM⟩ := exists_small q
  obtain ⟨s, le, o⟩ := D.line𝔟.fg M
  obtain ⟨a, L, a0, l, hL⟩ := D.line𝔟.exists_lat (q.and o)
  have t := isSch_cs (k := k) l.compact 0
  have := aug_le_span s (x := 1 - (D.β a (cs k L 0))⁻¹ • D.bern a (cs k L 0)) fun ψ c z => by
    have := D.trβ.cs_eq (φ := ψ) D.line𝔟 l (fun t m => closure_minimal ((AddSubgroup.closure_le (periods ψ)).2 z) (isClosed_periods c) (hL t m).2) 0
    simp only [mul_comm (ψ _)] at this
    meas [D.bern_eq t, this]; simp [D.trβ.cs_ne D.line𝔟 a0 l]
  obtain ⟨c, e⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' _).1 this
  rw [← map_one (ps (U := 𝔟) (k := k)), ← eq_sub_iff_add_eq.1 e, map_add, map_sum, map_smul]
  refine add_mem (sum_mem fun u m => Submodule.subset_span ?_)
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, (hL _ l.mem).1, _, D.pol_mem t, (D.pol_spec t (cs_per l.mem)).symm⟩))
  obtain ⟨m', b, rfl⟩ := le m
  exact ⟨b, hM _ m', _, reg_pole (ps_mem (c (b • 1))), by rw [smul_eq_mul, map_mul, mul_comm, τ]⟩

theorem flat (n : v ≠ 0) (m : g ∈ D.curve) :
    1 ∈ Submodule.span k {a | a ∈ (D.arr J).O ∧ a * pull n g ∈ (D.arr J).O} * ((D.arr J).O ⊔ (D.arr J).K v).toSubmodule := by
  obtain ⟨K, c, far⟩ := D.curve_far m
  set I := Submodule.span k {a | a ∈ (D.arr J).O ∧ a * pull n g ∈ (D.arr J).O}
  have key {a} (r : a ∈ Reg 𝔟 𝔞 k) (h : ∀ x, a x * g x ∈ reg 𝔟 k) : pull n a ∈ I :=
    Submodule.subset_span ⟨pull_reg n r, by rw [← map_mul]; exact pull_reg n (Bdd.mem (mul_mem (Reg.bdd r) (D.curve_bdd m)) h)⟩
  let T : PseudoMeasure 𝔟 k →ₗ[k] 𝔞 → PseudoMeasure 𝔟 k := .pi fun x => cs k K 0 x • .id
  rw [show (1 : PseudoMeasureFunctions 𝔞 𝔟 k J) = pull n (1 - T 1) * 1 + pull n (T 1) by simp]
  refine add_mem (Submodule.mul_mem_mul (key (sub_mem (one_mem _) (Reg.scalar (isSch_cs c 0).per (one_mem _))) fun x => ?_) (Subalgebra.one_mem _))
    ((Submodule.span_le (p := Submodule.comap ((pull n).toLinearMap ∘ₗ T) (I * ((D.arr J).O ⊔ (D.arr J).K v).toSubmodule))).2 ?_ (D.one_mem_span (D.curve_pole m)))
  · by_cases h : x ∈ K <;> simp [T, cs, h, far]
  · rintro _ ⟨a, r, h, q, rfl⟩
    change pull n (T _) ∈ I * _
    rw [show T (τ k (a • 1) * h) = (fun _ => τ k (a • 1)) * T h by ext; simp [T], map_mul]
    exact Submodule.mul_mem_mul (key (Reg.const (τ_mem _)) r) (D.exists_local c n q)

theorem div (n : v ≠ 0) (e : ξ ⬝ᵥ v = 1) (r : f ∈ Reg _ _ k) (hg : g ∈ D.curve) (B : Submodule k (PseudoMeasureFunctions 𝔞 𝔟 k J))
    (hB : ∀ F ∈ DirectionConstantSubalgebra 𝔞 𝔟 k ξ, (∀ η, η ⬝ᵥ v = 0 → f ∈ DirectionConstantSubalgebra 𝔞 𝔟 k η → F ∈ DirectionConstantSubalgebra 𝔞 𝔟 k η) → F ∈ B) :
    f * pull n g ∈ (D.arr J).O.toSubmodule ⊔ B * ((D.arr J).K v).toSubmodule := by
  obtain ⟨K, cK, far⟩ := D.curve_far hg
  obtain ⟨M, -, hM⟩ := exists_small (((line 𝔞 ξ).continuous.tendsto' 0 0 (map_zero (line 𝔞 ξ))).eventually r.1)
  obtain ⟨L, -, hL⟩ := exists_small (D.curve_pole hg)
  obtain ⟨C, c, o⟩ := r.2
  choose m o hm using o
  obtain ⟨s, hs⟩ := exists_part k M cK
  obtain ⟨s', hs'⟩ := exists_part k L (c.image (form 𝔟 ξ).continuous)
  let μ (t a x) := push (fun l => l - line 𝔟 v (form 𝔟 ξ l)) (fun l => cs k L a (form 𝔟 ξ l)) (m (x - line 𝔞 ξ (form 𝔞 v x) + line 𝔞 ξ t))
  let F (t a) : PseudoMeasureFunctions 𝔞 𝔟 k J := fun x => ps (μ t a x)
  let G (t : 𝔞) (a : 𝔟) (x : 𝔞) := cs k M t x • ps (δ k a)
  have per {t} (h : Periodic f t) : Periodic m t := fun x => ps_injective (by rw [hm, hm, h])
  have sup (t a x) {A A' : Set (J → 𝔟)} (o : ∀ x, IsSupportedOnSet A (m x)) (h : ∀ l ∈ A, l - line 𝔟 v (form 𝔟 ξ l) ∈ A') : IsSupportedOnSet A' (μ t a x) := fun ψ c z =>
    (push_apply (by fun_prop) (by fun_prop) c).trans (o _ _ (by fun_prop) fun l m => by simp [z _ (h l m)])
  have rG (t a) : G t a ∈ Reg 𝔟 𝔞 k := Reg.scalar (isPer_of M fun _ => cs_per) (ps_mem _)
  have rF (t a) : F t a ∈ Reg _ _ k := by
    refine ⟨((Continuous.tendsto' (f := fun x => x - line 𝔞 ξ (form 𝔞 v x)) (by fun_prop) 0 0 (by simp)).eventually r.1).mono fun y h x => ?_,
      _, c.image (f := fun l => l - line 𝔟 v (form 𝔟 ξ l)) (by fun_prop), fun x => ⟨_, sup t a x o fun l h => ⟨l, h, rfl⟩, rfl⟩⟩
    simp only [F, μ, map_add]; rw [← per h (x - _ + _)]; congr 3; abel
  have hF (t a) : F t a ∈ B := by
    refine hB _ (mem_constantSubalgebra_iff.2 ⟨rF t a, by simp [F, μ, dotProduct_comm v, e], fun x => ⟨_, sup t a x o (by simp [e]), rfl⟩⟩) fun η z h => ?_
    obtain ⟨-, q, h⟩ := mem_constantSubalgebra_iff.1 h
    refine mem_constantSubalgebra_iff.2 ⟨rF t a, fun y x => ?_, fun x => ⟨_, sup t a x (A := {l | form 𝔟 η l = 0}) (fun x => ?_) (by simp [z]), rfl⟩⟩
    · simp only [F, μ, map_add, form_line, dotProduct_comm v, z, zero_smul, add_zero]; rw [← per (q y) (x - _ + _)]; congr 3; abel
    · obtain ⟨n, o, h⟩ := h x; rwa [ps_injective ((hm x).trans h.symm)]
  have rest := sub_mem r (sum_mem fun t (_ : t ∈ s) => sum_mem fun a (_ : a ∈ s') => mul_mem (rF t a) (pull_reg n (rG t a)))
  rw [← sub_add_cancel f (∑ t ∈ s, ∑ a ∈ s', F t a * pull n (G t a)), add_mul]
  refine add_mem (Submodule.mem_sup_left (Bdd.mem (mul_mem (Reg.bdd rest) (pull_bdd n (D.curve_bdd hg))) fun x => ?_)) ?_
  · by_cases hx : form 𝔞 v x ∈ K
    swap; exact mul_mem (Reg.apply rest x) (onLine_reg n (far _ hx))
    have kill (t) (h : t ∈ L) : τ k (line 𝔟 v t) * pull n g x ∈ reg _ k := by simpa using onLine_reg n (hL t h (form 𝔞 v x))
    obtain ⟨a, a0, ha⟩ := exists_rat E (Q := (· ∈ L)) L.mem_nhds_zero
    have w : Wild k (line 𝔟 v (a • 1)) := .comap (form 𝔟 ξ) (by simpa [e] using D.line𝔟.wild k a0)
    suffices m x - ∑ t ∈ s, ∑ a ∈ s', cs k M t (form 𝔞 v x) • (μ t a x * δ k (line 𝔟 v a)) ∈ aug k {t | τ k t * pull n g x ∈ reg _ k} by
      simpa [F, G, hm] using w.mul_mem (kill _ ha) this
    intro ψ c q
    rw [Meas.sub_apply, sub_eq_zero, Meas.sum_apply]
    refine .trans (by simp) ((hs _ hx (fun t => m (x - line 𝔞 ξ (form 𝔞 v x) + line 𝔞 ξ t) ψ) fun t h => ?_).trans (Finset.sum_congr rfl fun t _ => ?_))
    · rw [map_add, ← add_assoc]; exact congrArg (· ψ) (per (hM t h) _)
    rw [(o _).congr (φ := ψ) (ψ := fun l => ∑ a ∈ s', ψ (line 𝔟 v a + (l - line 𝔟 v (form 𝔟 ξ l))) * cs k L a (form 𝔟 ξ l)) fun l h =>
      .trans (by simp) (hs' (form 𝔟 ξ l) ⟨l, h, rfl⟩ _ fun t h => by rw [map_add, add_right_comm, q _ (kill t h)]), mul_comm]
    meas [μ, Finset.mul_sum]
  · simp only [Finset.sum_mul, mul_assoc, ← map_mul]
    refine sum_mem fun t _ => sum_mem fun a _ => ?_
    have b := mul_mem (Reg.bdd (rG t a)) (D.curve_bdd hg)
    obtain ⟨g', m, r⟩ := D.exists_curve (Bdd.per b) (fun x => mul_pole (Reg.apply (rG t a) x) (D.curve_apply hg x)) cK fun x h => mul_mem (Reg.apply (rG t a) x) (far x h)
    rw [← sub_add_cancel (G t a * g) g', map_add, mul_add]
    exact Submodule.add_mem_sup ((Reg _ _ k).mul_mem (rF t a) (pull_reg n (Bdd.mem (sub_mem b (D.curve_bdd m)) r))) (Submodule.mul_mem_mul (hF t a) (D.pull_K n m))

theorem hartogs {y : 𝔟} (w : Wild k (line 𝔟 v y)) (m : f ∈ (D.arr J).ArrangementSubalgebra {w | w ∉ E ∙ v}) (x) {d} (hd : d ∈ reg _ k) (r : τ k (line 𝔟 v y) * (d * f x) ∈ reg _ k) :
    d * f x ∈ reg _ k := by
  let M : Submonoid (PseudoMeasure (J → 𝔟) k) := ⟨⟨{d | d ∈ reg _ k ∧ ∀ h, τ k (line 𝔟 v y) * h ∈ reg _ k → d * h ∈ reg _ k → h ∈ reg _ k},
    fun a b => ⟨mul_mem a.1 b.1, fun h r z => b.2 h r (a.2 _ (by rw [mul_left_comm]; exact mul_mem b.1 r) (by rwa [← mul_assoc]))⟩⟩, one_mem _, by simp⟩
  have : (D.arr J).ArrangementSubalgebra {w | w ∉ E ∙ v} ≤ (loc (reg _ k) M).comap (Pi.evalAlgHom k _ x) := sup_le (fun f r => le_loc (Reg.apply r x)) <| D.R_le fun u s n g m => by
    obtain ⟨a, a0, r⟩ := exists_rat E (D.curve_apply m (form 𝔞 u x))
    obtain ⟨ξ, ne, z⟩ := Submodule.exists_le_ker_of_notMem s
    refine ⟨τ k (line 𝔟 u (a • 1)), τ_mem _, ⟨τ_mem _, fun h r q => ?_⟩, by simpa using onLine_reg n r⟩
    obtain ⟨θ, e⟩ := mem_reg.1 r
    refine (w.mem_reg e).2 (coprime (u := line 𝔟 u (a • 1)) (form 𝔟 fun i => ξ (Pi.single i 1)) ?_ ?_ ((w.mem_reg (by rw [map_mul, e, mul_left_comm]; rfl)).1 q))
    · rw [form_line, dual_dot, smul_smul]; exact D.line𝔟.wild k (mul_ne_zero ne a0)
    · rw [form_line, dual_dot, z (Submodule.mem_span_singleton_self v), zero_smul]
  obtain ⟨a, -, c, z⟩ := (loc (reg _ k) M).mul_mem (le_loc hd) (this m)
  exact c.2 _ r z

theorem indep (n : v ≠ 0) (e : ξ ⬝ᵥ v = 1) {ι : Type} [Fintype ι] {g : ι → 𝔞 → PseudoMeasure 𝔟 k} {r : ι → PseudoMeasureFunctions 𝔞 𝔟 k J} (hg : ∀ i, g i ∈ D.curve)
    (hr : ∀ i, r i ∈ DirectionConstantSubalgebra 𝔞 𝔟 k ξ ⊔ (D.arr J).R {w | ξ ⬝ᵥ w = 0}) (ind : ∀ (c : ι → k) a, ∑ i, c i • g i = algebraMap k _ a → c = 0)
    (mem : ∑ i, r i * pull n (g i) ∈ (D.arr J).ArrangementSubalgebra {w | w ∉ E ∙ v}) (i x) : r i x = 0 := by
  let B := (onGrp k (form 𝔟 ξ).toAddMonoidHom.ker).map ps
  have per (i t) : r i (x + line 𝔞 ξ t) = r i x := (sup_le (c := (Pi.evalAlgHom k (fun _ => PseudoMeasure (J → 𝔟) k) (x + line 𝔞 ξ t)).equalizer (Pi.evalAlgHom k _ x))
    (fun f h => (mem_constantSubalgebra_iff.1 h).2.1 t x) (D.R_le fun w (z : ξ ⬝ᵥ w = 0) n g _ => by simp [dotProduct_comm w, z])) (hr i)
  have : DirectionConstantSubalgebra 𝔞 𝔟 k ξ ⊔ (D.arr J).R {w | ξ ⬝ᵥ w = 0} ≤ (loc B (IsUnit.submonoid _)).comap (Pi.evalAlgHom k _ x) :=
    sup_le (fun f h => le_loc (B := B) ((mem_constantSubalgebra_iff.1 h).2.2 x)) <| D.R_le fun w (z : ξ ⬝ᵥ w = 0) n g m => by
      obtain ⟨a, a0, r⟩ := exists_rat E (D.curve_apply m (form 𝔞 w x))
      have b {h} (r : h ∈ reg 𝔟 k) : onLine n h ∈ B := by
        obtain ⟨m, rfl⟩ := mem_reg.1 r
        exact ⟨_, (on_map m.supp.choose_spec.2 (line 𝔟 w)).mono (by rintro _ ⟨y, -, rfl⟩; simp [z]), (onLine_ps n m).symm⟩
      exact ⟨_, b (τ_mem _), (D.line𝔟.wild k a0).isUnit.map (onLine n), by simpa using b r⟩
  obtain ⟨d, hd, u, h⟩ : ∃ d ∈ reg _ k, IsUnit d ∧ ∀ i, ∃ m : Meas _ k, IsSupportedOnSet {l | form 𝔟 ξ l = 0} m ∧ ps m = d * r i x := by
    choose d hd u h using fun i => this (hr i)
    refine ⟨∏ i, d i, prod_mem fun i _ => (hd i).imp fun _ => And.right, IsUnit.prod_univ_iff.2 u, fun i => (?_ : _ ∈ B)⟩
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]; exact mul_mem (prod_mem fun i _ => hd i) (h i)
  choose m o hm using h
  suffices m i = 0 from u.mul_right_eq_zero.1 (by rw [← hm, this, map_zero])
  ext ψ c
  refine congrFun ((D.liouville (sum_mem fun i _ => Subalgebra.smul_mem _ (hg i) (m i ψ)) fun t => ?_).elim (ind (m · ψ))) i
  obtain ⟨a, a0, h⟩ := exists_rat E (eventually_all.2 fun i => D.curve_apply (hg i) t)
  choose θ hθ using fun i => mem_reg.1 (h i)
  have w : Wild k (line 𝔟 v (a • 1)) := .comap (form 𝔟 ξ) (by simpa [e] using D.line𝔟.wild k a0)
  have q : ps (∑ i, Meas.map (line 𝔟 v) (θ i) * m i) = τ k (line 𝔟 v (a • 1)) * (d * (∑ i, r i * pull n (g i)) (x + line 𝔞 ξ (t - form 𝔞 v x))) := by
    simp only [map_sum, Finset.sum_apply, Finset.mul_sum, map_mul, ← onLine_ps n, hθ, hm, Pi.mul_apply, per, pull_apply, map_add, form_line,
      dotProduct_comm v, e, one_smul, add_sub_cancel, onLine_τ]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine ((D.line𝔟.wild k a0).mem_reg (θ := ∑ i, m i ψ • θ i) (by simp [hθ, Finset.mul_sum])).2 (Meas.dvd_iff.2 fun φ c' z => ?_)
  refine .trans ?_ (Meas.dvd_iff.1 ((w.mem_reg q).1 (D.hartogs w mem _ hd ⟨_, q⟩)) (fun l => ψ (l - line 𝔟 v (form 𝔟 ξ l)) * φ (form 𝔟 ξ l)) (by fun_prop) (by simp [e, z _]))
  have (i y : _) : (m i fun l => ψ (l - line 𝔟 v (form 𝔟 ξ l)) * φ (form 𝔟 ξ l + y)) = m i fun l => ψ l * φ y := (o i).congr fun l (z : _ = _) => by simp [z]
  meas [e, this]

theorem K_smul (a : E) (v) : (D.arr J).K (a • v) ≤ (D.arr J).K v := iSup_le fun n => Subalgebra.map_le.2 fun g m => by
  obtain ⟨a0, v0⟩ := smul_ne_zero_iff.1 n
  obtain ⟨φ, s, rfl⟩ := D.mem_curve.1 m
  obtain ⟨c, e⟩ := D.fn_scal (U := J → 𝔟) a0
  refine (D.mem_K v0).2 ⟨_, Subalgebra.smul_mem _ (D.fn_mem (a⁻¹ * 1) (s.comp (fun y => (a • y.1, a⁻¹ • y.2)) (fun y => (a⁻¹ • y.1, a • y.2)) (by simp [a0]))) c, funext fun x => ?_⟩
  simpa [form_smul, onLine] using (e (split_line v0) (split_line n) (line_smul a) 1 φ (form 𝔞 v x) s).symm

theorem expansion_arrangement_valid : (D.arr J).Valid where
  K_zero := D.K_zero
  K_smul := D.K_smul
  fay_identity v w f hf g hg := by
    obtain rfl | v0 := eq_or_ne v 0
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_left hf) (by rwa [zero_add])
    obtain rfl | w0 := eq_or_ne w 0
    · exact Submodule.mul_mem_mul_rev (Submodule.mem_sup_right hg) (by rwa [add_zero])
    obtain z | n := eq_or_ne (v + w) 0
    · rw [← mul_one (f * g)]
      exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Subalgebra.mul_mem _ hf (D.K_smul (-1) v (by rwa [neg_one_smul, neg_eq_of_add_eq_zero_right z])))) (Subalgebra.one_mem _)
    obtain ⟨f, a, rfl⟩ := (D.mem_K v0).1 hf
    obtain ⟨g, b, rfl⟩ := (D.mem_K w0).1 hg
    refine D.addition (split_line v0) (split_line w0) (split_line n) (DFunLike.ext _ _ line_add) (form 𝔞 v) (form 𝔞 w) _ (fun f a g b => ?_) a b
    rw [show ⇑(form 𝔞 v) + ⇑(form 𝔞 w) = form 𝔞 (v + w) from (funext form_add).symm]
    exact ⟨Submodule.mul_mem_mul (Submodule.mem_sup_left (D.pull_K v0 a)) (D.pull_K n b), Submodule.mul_mem_mul (Submodule.mem_sup_right (D.pull_K w0 a)) (D.pull_K n b)⟩
  flat v g m := by
    obtain rfl | n := eq_or_ne v 0
    · rw [← mul_one 1]; rw [K_zero] at m
      exact Submodule.mul_mem_mul (Submodule.subset_span ⟨one_mem _, mul_mem (one_mem _) (bot_le (a := (D.arr J).O) m)⟩) (Subalgebra.one_mem _)
    obtain ⟨g, h, rfl⟩ := (D.mem_K n).1 m
    exact D.flat n h
  I_le _ := inf_le_left.trans inf_le_left
  const Ξ sp f r h := exists_algebraMap_eq_of_span_eq_top (S := (dotProductEquiv E J).symm.toLinearMap '' Ξ) (by rw [← Submodule.map_span, sp]; simp) r (Set.forall_mem_image.2 h)
  div v ξ Ξ e z f r h g m := by
    have n : v ≠ 0 := by rintro rfl; simp at e
    obtain ⟨g, hg, rfl⟩ := (D.mem_K n).1 m
    exact D.div n ((dual_dot ξ v).trans e) r hg _ fun F a b => ⟨a, Algebra.mem_iInf.2 fun η => Algebra.mem_iInf.2 fun m => b _ ((dual_dot η v).trans (z η m)) (h η m)⟩
  indep v ξ e ι _ g r m hr ind mem := by
    have n : v ≠ 0 := by rintro rfl; simp at e
    choose g' hg q using fun i => (D.mem_K n).1 (m i)
    refine funext₂ (D.indep n ((dual_dot ξ v).trans e) hg (by simp only [dual_dot]; exact hr) (fun c a h => ind c (Algebra.mem_bot.2 ⟨a, ?_⟩)) (by simpa only [q]))
    simpa [q] using congrArg (pull n) h.symm

end Kernel
end ArtinAllFields.SphereSpectrum.PerfectRings
