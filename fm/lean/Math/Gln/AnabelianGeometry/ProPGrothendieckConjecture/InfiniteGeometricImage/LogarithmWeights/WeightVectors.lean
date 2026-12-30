import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.EchelonForm

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries Matrix
open scoped Classical
open Module LinearMap in
theorem finrank_coker_add_eq_of_exact {k A B D A' B' D' : Type} [Field k] [AddCommGroup A] [AddCommGroup B] [AddCommGroup D] [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup D'] [Module k A] [Module k B] [Module k D] [Module k A'] [Module k B'] [Module k D']
    (p : A →ₗ[k] B) (q : B →ₗ[k] D) (p' : A' →ₗ[k] B') (q' : B' →ₗ[k] D') (a : A' →ₗ[k] A) (b : B' →ₗ[k] B) (d : D' →ₗ[k] D) (pi : Function.Injective p) (di : Function.Injective d) (e : ∀ x, q x = 0 ↔ ∃ y, p y = x) (e' : ∀ x, q' x = 0 → ∃ y, p' y = x)
    (c1 : ∀ x, p (a x) = b (p' x)) (c2 : ∀ x, q (b x) = d (q' x)) [Module.Finite k (B ⧸ range b)] [Module.Finite k (D ⧸ range q)] :
    finrank k (A ⧸ range a) + finrank k (D ⧸ range d) + finrank k (D' ⧸ range q') = finrank k (B ⧸ range b) + finrank k (D ⧸ range q) := by
  let E := range (d ∘ₗ q')
  let P := (range a).mapQ (range b) p (by rintro _ ⟨x, rfl⟩; exact ⟨_, (c1 x).symm⟩)
  let Q := (range b).mapQ E q (by rintro _ ⟨x, rfl⟩; exact ⟨_, (c2 x).symm⟩)
  let U := E.mapQ (range q) .id (by rintro _ ⟨x, rfl⟩; exact ⟨_, c2 x⟩)
  let V := E.mapQ (range d) .id (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩)
  let W := (range q').mapQ E d (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩)
  have z := fun (S : Submodule k D) x => Submodule.Quotient.mk_eq_zero S (x := x)
  have h1 : Function.Injective P := (injective_iff_map_eq_zero P).2 ((Submodule.mkQ_surjective _).forall.2 fun x o => ((Submodule.Quotient.mk_eq_zero _).1 o).elim fun y u =>
    (e' y (di (by rw [← c2, u, (e _).2 ⟨x, rfl⟩, map_zero]))).elim fun w v => (Submodule.Quotient.mk_eq_zero _).2 ⟨w, pi (by rw [c1, v, u])⟩)
  have h2 : ker Q = range P := Submodule.ext ((Submodule.mkQ_surjective _).forall.2 fun x => ⟨fun o => ((z _ _).1 o).elim fun y u => ((e (x - b y)).1 (by rw [map_sub, c2, sub_eq_zero]; exact u.symm)).elim fun w v =>
    ⟨.mk _ w, (Submodule.Quotient.eq _).2 ⟨-y, by simp [v]⟩⟩, fun ⟨y, u⟩ => u ▸ (Submodule.mkQ_surjective _ y).elim fun w v => v ▸ (z _ _).2 ⟨0, by simp [(e _).2 ⟨w, rfl⟩]⟩⟩)
  have h3 : ker U = range Q := Submodule.ext ((Submodule.mkQ_surjective _).forall.2 fun x => ⟨fun o => ((z _ _).1 o).elim fun y u => ⟨.mk _ y, congrArg E.mkQ u⟩,
    fun ⟨y, u⟩ => u ▸ (Submodule.mkQ_surjective _ y).elim fun w v => v ▸ (z _ _).2 ⟨w, rfl⟩⟩)
  have h4 : ker V = range W := Submodule.ext ((Submodule.mkQ_surjective _).forall.2 fun x => ⟨fun o => ((z _ _).1 o).elim fun y u => ⟨.mk _ y, congrArg E.mkQ u⟩,
    fun ⟨y, u⟩ => u ▸ (Submodule.mkQ_surjective _ y).elim fun w v => v ▸ (z _ _).2 ⟨w, rfl⟩⟩)
  have h5 : Function.Injective W := (injective_iff_map_eq_zero W).2 ((Submodule.mkQ_surjective _).forall.2 fun x o => (Submodule.Quotient.mk_eq_zero _).2 (((z _ _).1 o).imp fun y u => di u))
  have h6 : range U = ⊤ := range_eq_top.2 ((Submodule.mkQ_surjective _).forall.2 fun x => ⟨.mk _ x, rfl⟩)
  have h7 : range V = ⊤ := range_eq_top.2 ((Submodule.mkQ_surjective _).forall.2 fun x => ⟨.mk _ x, rfl⟩)
  have : Module.Finite k (D ⧸ E) := .of_exact (exact_iff.2 h3) (range_eq_top.1 h6)
  have u1 := Q.finrank_range_add_finrank_ker
  have u2 := U.finrank_range_add_finrank_ker
  have u3 := V.finrank_range_add_finrank_ker
  rw [h2, finrank_range_of_inj h1] at u1
  rw [h3, h6, finrank_top] at u2
  rw [h4, h7, finrank_top, finrank_range_of_inj h5] at u3
  omega
section
variable {k : Type} [Field k] (α β : k) {r s : ℕ} (μ : Fin r → k) {ν : Fin s → k} (c : k)
def WeightVectorSubmodule : Submodule k (Fin r → PolynomialPowerSeries k⟦X⟧) := ⨅ (a) (i : ℕ) (n) (j : ℕ) (_ : ¬ (n = 0 ∧ i * α + j * β + μ a = c)), LinearMap.ker (kc i n j ∘ₗ .proj a)
theorem mem_Fw_iff_coeff_eq_zero {x} : x ∈ WeightVectorSubmodule α β μ c ↔ ∀ a (i : ℕ) n (j : ℕ), ¬ (n = 0 ∧ i * α + j * β + μ a = c) → cf i n j (x a) = 0 := by simp only [WeightVectorSubmodule, Submodule.mem_iInf]; rfl
def pr (x : Fin r → PolynomialPowerSeries k⟦X⟧) : Fin r → PolynomialPowerSeries k⟦X⟧ := wt α β μ c ((io.comp ev) ∘ x)
theorem coeff_weightProjection (x a i n j) : cf i n j (pr α β μ c x a) = if n = 0 ∧ i * α + j * β + μ a = c then cf i n j (x a) else 0 := by
  by_cases o : n = 0 <;> simp [pr, cf_io_eq_ite, o]; simp [cf]
theorem pr_mem_Fw (x) : pr α β μ c x ∈ WeightVectorSubmodule α β μ c := (mem_Fw_iff_coeff_eq_zero ..).2 fun _ _ _ _ o => (coeff_weightProjection ..).trans (if_neg o)
def MulXOnWeightVectors : WeightVectorSubmodule α β μ (c - β) →ₗ[k] WeightVectorSubmodule α β μ c := ((LinearMap.lsmul (PolynomialPowerSeries k⟦X⟧) _ X).restrictScalars k).restrict fun x m => (mem_Fw_iff_coeff_eq_zero ..).2 fun a i n j o => by
  cases j
  exacts [cf_zero_X_mul, cf_succ_X_mul.trans ((mem_Fw_iff_coeff_eq_zero ..).1 m _ _ _ _ fun e => o ⟨e.1, by push_cast; linear_combination e.2⟩)]
variable {α β μ c}
theorem pr_eq_self_of_mem_Fw {x} (m : x ∈ WeightVectorSubmodule α β μ c) : pr α β μ c x = x := funext fun a => polynomialPowerSeries_coeff_ext fun i n j => (coeff_weightProjection ..).trans (ite_eq_left_iff.2 fun o => ((mem_Fw_iff_coeff_eq_zero ..).1 m a i n j o).symm)
theorem IsWeightZeroMatrix.pr {B} (h : IsWeightZeroMatrix α β μ ν B) (c x) : pr α β μ c (B *ᵥ x) = B *ᵥ pr α β ν c x :=
  (congrArg _ (funext fun a => (RingHom.map_mulVec (P.io.comp ev) B x a).trans (congrArg (mulVec · _ a) h.io))).trans (h.wt c _)
def IsWeightZeroMatrix.lin {B} (h : IsWeightZeroMatrix α β μ ν B) (c : k) : WeightVectorSubmodule α β ν c →ₗ[k] WeightVectorSubmodule α β μ c := (B.mulVecLin.restrictScalars k).restrict fun x m => Set.mem_of_eq_of_mem ((h.pr c x).trans (congrArg _ (pr_eq_self_of_mem_Fw m))).symm (pr_mem_Fw α β μ c _)
theorem IsWeightZeroMatrix.on {B} (h : IsWeightZeroMatrix α β μ ν B) {y : WeightVectorSubmodule α β μ c} (o : ∃ x, B *ᵥ x = y) : ∃ x, h.lin c x = y := o.elim fun x e => ⟨⟨_, pr_mem_Fw α β ν c x⟩, Subtype.ext ((h.pr c x).symm.trans ((congrArg _ e).trans (pr_eq_self_of_mem_Fw y.2)))⟩
theorem sk_s (a : Fin r) (i : ℕ) (b i' n j) : cf i' n j ((Pi.single a (io (C (X ^ i))) : Fin r → PolynomialPowerSeries k⟦X⟧) b) = if b = a ∧ n = 0 ∧ j = 0 ∧ i' = i then 1 else 0 := by
  rw [Pi.single_apply, apply_ite (cf i' n j), cf_io_eq_ite, coeff_C, apply_ite (coeff i'), coeff_X_pow]
  simp [ite_and]
variable (α μ c) in
def hc : ℕ := (Finset.univ.filter fun a => ∃ i : ℕ, i * α + μ a = c).card
theorem sk_x [CharZero k] (a0 : α ≠ 0) : Module.Finite k (_ ⧸ (MulXOnWeightVectors α β μ c).range) ∧ Module.finrank k (_ ⧸ (MulXOnWeightVectors α β μ c).range) = hc α μ c := by
  choose i hi using fun a : {a // ∃ i : ℕ, i * α + μ a = c} => a.2
  let φ : WeightVectorSubmodule α β μ c →ₗ[k] _ → k := LinearMap.pi fun a => kc (i a) 0 0 ∘ₗ .proj a.1 ∘ₗ Submodule.subtype _
  have e := (Submodule.quotEquivOfEq (MulXOnWeightVectors α β μ c).range φ.ker (le_antisymm (by rintro _ ⟨x, rfl⟩; exact funext fun a => cf_zero_X_mul) fun x o => by
    choose z hz using fun a => X_dvd_iff.2 (show constantCoeff (x.1 a) = 0 from Polynomial.ext fun n => PowerSeries.ext fun l => (show _ = cf l n 0 (x.1 a) by simp [cf]).trans (by_contra fun w => by
      obtain ⟨rfl, u⟩ := not_not.1 (mt ((mem_Fw_iff_coeff_eq_zero ..).1 x.2 a l n 0) w)
      replace u : l * α + μ a = c := by simpa using u
      exact w ((congrArg (cf · 0 0 (x.1 a)) (Nat.cast_injective (mul_right_cancel₀ a0 (add_right_cancel (u.trans (hi ⟨a, l, u⟩).symm))))).trans (congrFun o ⟨a, l, u⟩))))
    exact ⟨⟨z, (mem_Fw_iff_coeff_eq_zero ..).2 fun a i n j w => cf_succ_X_mul.symm.trans (hz a ▸ (mem_Fw_iff_coeff_eq_zero ..).1 x.2 _ _ _ _ fun e => w ⟨e.1, by have := e.2; push_cast at this; linear_combination this⟩)⟩, Subtype.ext (funext hz).symm⟩)).trans
    (φ.quotKerEquivOfSurjective fun z => pi_eq_sum_univ' z ▸ φ.range.sum_mem fun a _ => φ.range.smul_mem _ ⟨⟨Pi.single a.1 (io (C (X ^ i a))), (mem_Fw_iff_coeff_eq_zero ..).2 fun b l n j w => (sk_s a.1 (i a) b l n j).trans (if_neg fun e => w ⟨e.2.1, by rw [e.1, e.2.2.1, e.2.2.2]; simpa using hi a⟩)⟩,
      funext fun b => (sk_s a.1 (i a) b.1 (i b) 0 0).trans (by by_cases o : b = a <;> simp [o, Subtype.val_inj])⟩)
  exact ⟨.equiv e.symm, by rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype, hc]⟩
theorem sk_h [CharZero k] (a0 : α ≠ 0) : (hc α μ c : k) = hc α μ (c - α) + (∑ a, Finsupp.single (μ a) (1 : k)) c := by
  simp only [hc, Finset.card_filter, Nat.cast_sum, Finsupp.finsetSum_apply, Finsupp.single_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases o : μ a = c
  · rw [if_pos ⟨0, by simp [o]⟩, if_neg fun ⟨i, e⟩ => mul_ne_zero i.cast_add_one_ne_zero a0 (by linear_combination e - o), if_pos o]; simp
  rw [if_neg o, add_zero, if_congr (show _ ↔ ∃ i : ℕ, i * α + μ a = c - α from ⟨?_, fun ⟨i, e⟩ => ⟨i + 1, by push_cast; linear_combination e⟩⟩) rfl rfl]
  rintro ⟨_ | i, e⟩
  exacts [(o (by simpa using e)).elim, ⟨i, by push_cast at e; linear_combination e⟩]
end
theorem sk_holds : GradedSequenceCount := by
  intro k _ _ _ α β r a0 s t μ ν ω p q N hp hq pi ex on
  have sm : ∀ c (y : WeightVectorSubmodule α β ω c), (∀ a, HasOrderAtLeast N (y.1 a)) → y ∈ (hq.lin c).range := fun c y o => hq.on (on _ o)
  have fi : ∀ c, Module.Finite k (_ ⧸ (hq.lin c).range) := fun c => by
    let φ : WeightVectorSubmodule α β ω c →ₗ[k] Fin t × Fin N × Fin N → k := LinearMap.pi fun a => kc a.2.1 0 a.2.2 ∘ₗ .proj a.1 ∘ₗ Submodule.subtype _
    have := Module.Finite.equiv φ.quotKerEquivRange.symm
    exact .of_surjective (φ.ker.mapQ _ .id fun y o => sm c y fun a i n j l => (em (n = 0)).elim (fun e => e ▸ congrFun o (a, ⟨i, by omega⟩, ⟨j, by omega⟩)) fun e => (mem_Fw_iff_coeff_eq_zero ..).1 y.2 _ _ _ _ fun w => e w.1)
      ((Submodule.mkQ_surjective _).forall.2 fun x => ⟨.mk _ x, rfl⟩)
  have z : ∀ c, Module.finrank k (_ ⧸ (hq.lin c).range) = 0 ↔ ∀ y, y ∈ (hq.lin c).range := fun c => by rw [Module.finrank_zero_iff, Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
  obtain ⟨m, hm⟩ : ∃ m : k →₀ ℕ, ∀ c, m c = Module.finrank k (_ ⧸ (hq.lin c).range) := ⟨.onFinset (wS α β ω N) _ fun c => Not.imp_symm fun o => (z c).2 fun y => sm c y fun a i n j l => (mem_Fw_iff_coeff_eq_zero ..).1 y.2 _ _ _ _ fun w => o (w.2 ▸ weight_mem_wS l a), fun _ => rfl⟩
  have xe : ∀ c x, hq.lin c x = 0 ↔ ∃ y, hp.lin c y = x := fun c x => ⟨fun o => hp.on (ex.le (congrArg Subtype.val o)), fun ⟨y, o⟩ => Subtype.ext (ex.ge ⟨y, congrArg Subtype.val o⟩)⟩
  have eu : ∀ c, (hc α ν c + hc α ω c + m (c - β) : k) = hc α μ c + m c := fun c => by
    have := (sk_x (β := β) (μ := μ) (c := c) a0).1
    have := finrank_coker_add_eq_of_exact (hp.lin c) (hq.lin c) (hp.lin _) (hq.lin _) (MulXOnWeightVectors α β ν c) (MulXOnWeightVectors α β μ c) (MulXOnWeightVectors α β ω c) (fun _ _ o => Subtype.ext (pi (congrArg Subtype.val o))) (fun _ _ o => Subtype.ext (smul_right_injective _ (show (X : PolynomialPowerSeries k⟦X⟧) ≠ 0 from X_ne_zero) (congrArg Subtype.val o)))
      (xe c) (fun x => (xe _ x).1) (fun x => Subtype.ext (mulVec_smul p (X : PolynomialPowerSeries k⟦X⟧) x.1)) fun x => Subtype.ext (mulVec_smul q (X : PolynomialPowerSeries k⟦X⟧) x.1)
    simp only [(sk_x a0).2, ← hm] at this
    exact_mod_cast this
  obtain ⟨M, hM⟩ : ∃ M : k → k →₀ k, ∀ g, (∀ c, M g c = m (c - g)) ∧ ∀ f : k → k, Finsupp.linearCombination k f (M g) = ∑ c ∈ m.support, m c * f (c + g) := ⟨fun g => ∑ c ∈ m.support, .single (c + g) (m c), fun g =>
    ⟨fun c => by simp +contextual [Finsupp.single_apply, ← eq_sub_iff_add_eq], fun f => by simp⟩⟩
  have := fun e : ℕ => congrArg (Finsupp.linearCombination k (· ^ e)) (show ∑ a, .single (ν a) 1 + ∑ a, .single (ω a) 1 - ∑ a, .single (μ a) 1 = M 0 - M α - M β + M (α + β) from Finsupp.ext fun c => by
    simp only [Finsupp.add_apply, Finsupp.sub_apply, hM, sub_zero, ← sub_sub]
    linear_combination eu c - eu (c - α) - sk_h (μ := ν) (c := c) a0 - sk_h (μ := ω) (c := c) a0 + sk_h (μ := μ) (c := c) a0)
  simp only [map_add, map_sub, map_sum, hM, Finsupp.linearCombination_single, one_smul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib (s := m.support)] at this
  refine ⟨∑ c ∈ m.support, m c, Nat.cast_injective (R := k) (by simpa [sub_eq_zero] using this 0), (sub_eq_zero.1 (by simpa only [pow_one] using (this 1).trans (Finset.sum_eq_zero fun c _ => by ring))).symm, ?_, fun o y => ?_,
    fun o => Finset.sum_eq_zero fun c _ => (hm c).trans ((z c).2 fun y => hq.on (o y))⟩
  · rw [Nat.cast_sum, Finset.mul_sum, eq_comm, ← sub_eq_iff_eq_add', this 2]
    exact Finset.sum_congr rfl fun c _ => by ring
  refine pi_eq_sum_univ' y ▸ q.mulVecLin.range.sum_mem fun a _ => Submodule.smul_mem _ _ ?_
  obtain ⟨x, u⟩ := (z (ω a)).1 ((hm _).symm.trans (by_contra fun n => n (Finset.sum_eq_zero_iff.1 o _ (Finsupp.mem_support_iff.2 n)))) ⟨Pi.single a (io (C (X ^ 0))), (mem_Fw_iff_coeff_eq_zero ..).2 fun b l n j w => (sk_s a 0 b l n j).trans (if_neg fun e => w ⟨e.2.1, by simp [e.1, e.2.2.1, e.2.2.2]⟩)⟩
  exact ⟨x, (congrArg Subtype.val u).trans (by simp)⟩
end ProPGrothendieck.SO.P
