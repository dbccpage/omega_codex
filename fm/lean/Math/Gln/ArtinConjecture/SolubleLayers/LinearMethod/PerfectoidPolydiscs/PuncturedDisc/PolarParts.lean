import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.ConeExponentials
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Divisor
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.AnnulusSheaf
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.PuncturedDisc₂
open Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R : Type}
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
set_option linter.unusedSectionVars false
variable (Fr : Frame K) (p2 : p ≠ 2) {δ η : Kˣ →ₜ* Rˣ} {σ : Emb p K} {k : Emb p K → ℕ} {N : ℕ} {x g : Per p R}

variable (δ) in
def tp (w : weil K) : Per p R →ₗ[R] Per p R := (δ (recip w) : R) • DistribSMul.toLinearMap R _ w.1
theorem characterTwist_apply (w) : tp δ w x = (δ (recip w) : R) • w.1 • x := rfl
@[simp] theorem tw_eq (w x i) : tw (ofChar δ) w x i = tp δ w (x ()) := by simp [tw_apply, characterTwist_apply]
@[simp] theorem characterTwist_one : tp δ 1 x = x := by simp [characterTwist_apply]
theorem characterTwist_mul (v w) : tp δ (v * w) x = tp δ v (tp δ w x) := by simp only [characterTwist_apply, map_mul, Units.val_mul, Subgroup.coe_mul, mul_smul, smul_comm v.1 (_ : R)]

theorem tp_prod_ell_pow_mul (s : Finset (Emb p K)) (w) :
    tp δ w ((∏ σ ∈ s, Fr.ell R σ ^ k σ) * x) = (∏ σ ∈ s, Fr.ell R σ ^ k σ) * algebraMap _ R (∏ σ ∈ s, σ (recip w) ^ k σ) • tp δ w x := by
  simp only [characterTwist_apply, smul_mul', Finset.smul_prod', smul_pow', Fr.smul_ell, Algebra.smul_def (R := R), map_prod, map_pow, mul_pow, Finset.prod_mul_distrib]
  ring
theorem tp_prod_ell_pow_mul_of_shift (h : Shift k δ η) (w) : tp η w ((∏ σ, Fr.ell R σ ^ k σ) * x) = (∏ σ, Fr.ell R σ ^ k σ) * tp δ w x := by
  rw [tp_prod_ell_pow_mul, characterTwist_apply, characterTwist_apply, h, smul_smul, mul_comm (η _ : R)]
theorem ell_pow_dvd_characterTwist (w) : Fr.ell R σ ^ N ∣ x → Fr.ell R σ ^ N ∣ tp δ w x := fun ⟨y, e⟩ => by
  have := tp_prod_ell_pow_mul Fr (k := fun _ => N) (x := y) (δ := δ) {σ} w
  rw [Finset.prod_singleton, ← e] at this
  exact ⟨_, this⟩
theorem dvd_cob {w} (h : Fr.ell R σ ^ N ∣ tp δ w x - x) (e : Fr.ell R σ ^ N ∣ g - x) : Fr.ell R σ ^ N ∣ tp δ w g - g := by
  convert h.add ((ell_pow_dvd_characterTwist Fr (δ := δ) w e).sub e) using 1; rw [map_sub]; ring

variable (R σ N) in
def van (d : ℤ) : Ideal (Per p R) := (Ideal.span {Per.res (.pure d) (Fr.ell R σ) ^ N}).comap (Per.res (.pure d))
theorem mem_van {d : ℤ} : x ∈ van R Fr σ N d ↔ Per.res (.pure d) (Fr.ell R σ) ^ N ∣ Per.res (.pure d) x := by rw [van, Ideal.mem_comap, Ideal.mem_span_singleton]

theorem tp_mem_van (w : weil K) {d d' : ℤ} (e : d' + deg w.1 = d) (h : x ∈ van R Fr σ N d) : tp δ w x ∈ van R Fr σ N d' := by
  refine Submodule.smul_of_tower_mem _ (δ (recip w) : R) (x := w.1 • x) ?_
  rw [mem_van] at h ⊢
  have := map_dvd (Ann.mor (J' := .pure d') w.1 fun s h => NonemptyInterval.mem_pure.2 (by rw [NonemptyInterval.mem_pure.1 h]; exact_mod_cast e)) h
  rw [map_pow, Ann.mor_res, Ann.mor_res, Fr.smul_ell, map_smul, Algebra.smul_def, mul_pow] at this
  exact dvd_of_mul_left_dvd this

variable (R σ) in
def atT : Per p R →+* R := ⟨⟨⟨fun x => fontaineMap (Fr.pt σ • x), by simpa using fontaineMap_inf_eq_theta (p := p) (R := R) 1⟩, by simp [smul_mul', fontaineMap_mul]⟩, by simp, by simp⟩

include p2
variable (R σ) in
theorem reg_res (J) : IsLeftRegular (Per.res J (Fr.ell R σ)) := (Fr.exists_retraction (R := R) p2 σ J).elim fun q h => Function.LeftInverse.injective (g := q) h

variable (R k) in
theorem emb_prod (s : Finset (Emb p K)) : IsEmbedding fun x => (∏ σ ∈ s, Fr.ell R σ ^ k σ) * x :=
  let M : Submonoid (Per p R) := ⟨⟨{a | IsEmbedding (a * ·)}, fun a b => by simpa only [Set.mem_setOf_eq, Function.comp_def, mul_assoc] using IsEmbedding.comp a b⟩,
    by simp only [Set.mem_setOf_eq, one_mul]; exact .id⟩
  M.prod_mem fun σ _ => M.pow_mem (Fr.isClosedEmbedding_mul p2 σ).1 _

theorem dvd_of_van (h : ∀ d, x ∈ van R Fr σ N d) : Fr.ell R σ ^ N ∣ x := by
  simp only [mem_van] at h
  induction N generalizing x with
  | zero => simp
  | succ N ih =>
    simp only [pow_succ'] at h ⊢
    obtain ⟨y, rfl⟩ := Fr.ell_dvd p2 σ fun d => dvd_of_mul_right_dvd (h d)
    exact mul_dvd_mul_left _ (ih fun d => (reg_res R Fr p2 σ _).dvd_cancel_left.1 (by simpa only [map_mul] using h d))

theorem exists_spread (h : ∀ w : weil K, deg w.1 = 0 → Fr.ell R σ ^ N ∣ tp η w x - x) :
    ∃ s, s - x ∈ van R Fr σ N (deg (Fr.pt σ)) ∧ ∀ w, Fr.ell R σ ^ N ∣ tp η w s - s := by
  have ml (N) (y : ℤ → Per p R) : ∃ s, ∀ d, s - y d ∈ van R Fr σ N d := by
    simp only [mem_van]
    obtain ⟨I, -, hI⟩ := Fr.exists_interpolate (R := R) p2 σ
    induction N with
    | zero => simp
    | succ N ih =>
      choose s q e using ih
      refine ⟨s - Fr.ell R σ ^ N * I q, fun d => (hI q d).elim fun a h => ⟨-a, ?_⟩⟩
      simp only [map_sub, map_mul, map_pow] at e ⊢
      linear_combination e d - Per.res _ (Fr.ell R σ) ^ N * h
  choose! W hW using fun (d : ℤ) (h : ∃ w : weil K, d + deg w.1 = deg (Fr.pt σ)) => h
  obtain ⟨s, hs⟩ := ml N fun d => tp η (W d) x
  have key (d) (w : weil K) (e : d + deg w.1 = deg (Fr.pt σ)) : s - tp η w x ∈ van R Fr σ N d := by
    have e' := hW d ⟨w, e⟩
    have := map_dvd (Per.res (.pure (deg (Fr.pt σ)))) (h (w⁻¹ * W d) (by simp; omega))
    rw [map_pow, ← mem_van] at this
    simpa [← characterTwist_mul] using add_mem (hs d) (tp_mem_van Fr (δ := η) w e this)
  refine ⟨s, by simpa using key (deg (Fr.pt σ)) 1, fun v => dvd_of_van Fr p2 fun d => ?_⟩
  by_cases c : ∃ w : weil K, d + deg w.1 = deg (Fr.pt σ)
  · obtain ⟨w, e⟩ := c
    simpa [← characterTwist_mul] using sub_mem (tp_mem_van Fr (δ := η) v rfl (key (d + deg v.1) (v⁻¹ * w) (by simp; omega))) (key d w e)
  · exact (mem_van Fr).2 ((Fr.isUnit_ell p2 σ fun w h => c ⟨w⁻¹, by simp [← Int.cast_injective (NonemptyInterval.mem_pure.1 h)]⟩).pow N).dvd

theorem exists_quot (sh : Shift k δ η) (h : ∀ σ w, Fr.ell R σ ^ k σ ∣ tp η w g - g) :
    ∃ z ∈ Z1 (ofChar δ), ∀ w, (∏ σ, Fr.ell R σ ^ k σ) * z w () = tp η w g - g := by
  choose z e using fun w => Fintype.prod_dvd_of_coprime (fun σ _ h => (Fr.isCoprime_ell p2 σ h).pow) (h · w)
  have E := emb_prod R Fr p2 k .univ
  refine ⟨fun w _ => z w, ⟨continuous_pi fun _ => E.continuous_iff.2 (.congr ?_ e), fun v w => funext fun _ => E.2 ?_⟩, fun w => (e w).symm⟩
  · exact ((Units.continuous_val.comp (η.comp recip).continuous).smul (continuous_subtype_val.smul continuous_const)).sub continuous_const
  · simp only [Pi.add_apply, tw_eq, mul_add, ← tp_prod_ell_pow_mul_of_shift Fr sh, ← e, characterTwist_mul, map_sub]; ring

theorem cls_quot [DecidableEq (Emb p K)] (sh : Shift k δ η) (pos : ∀ σ, 0 < k σ) (hw : ∀ σ, wt δ σ = k σ) {z : weil K → Unit → Per p R}
    (h : ∀ w, (∏ σ, Fr.ell R σ ^ k σ) * z w () = tp η w g - g) :
    cls _ z = ∑ σ, (atT R Fr σ g * cp p R (∏ τ ∈ {σ}ᶜ, Fr.per σ τ ^ k τ)⁻¹) • Fr.exp δ σ := by
  have : Nonempty (Emb p K) := ⟨K.val⟩
  obtain ⟨A, hA⟩ := (exists_sum_eq_one_iff_pairwise_coprime' (s := fun σ => Fr.ell R σ ^ k σ)).2 fun σ _ h => (Fr.isCoprime_ell p2 σ h).pow
  obtain ⟨M, hM⟩ : ∃ M : Emb p K → Per p R, ∀ σ, ∏ τ ∈ {σ}ᶜ, Fr.ell R τ ^ k τ = M σ := ⟨_, fun _ => rfl⟩
  simp only [hM] at hA
  have d0 {σ τ} (h : τ ≠ σ) : Fr.ell R τ ^ k τ ∣ M σ := hM σ ▸ Finset.dvd_prod_of_mem _ (by simpa)
  have d1 (σ) : Fr.ell R σ ^ k σ ∣ 1 - A σ * M σ := by
    rw [← hA, ← Finset.sum_erase_eq_sub (f := fun σ => A σ * M σ) (Finset.mem_univ σ)]
    exact Finset.dvd_sum fun τ h => (d0 (Finset.ne_of_mem_erase h).symm).mul_left _
  have this (σ) := exists_quot Fr p2 (g := M σ * (g * A σ)) sh fun τ w => by
    obtain rfl | ne := eq_or_ne τ σ
    · exact dvd_cob Fr (x := g) (h w ▸ (Finset.dvd_prod_of_mem (fun σ => Fr.ell R σ ^ k σ) (Finset.mem_univ τ)).mul_right _) ((d1 τ).trans ⟨-g, by ring⟩)
    · exact (ell_pow_dvd_characterTwist Fr w ((d0 ne).mul_right _)).sub ((d0 ne).mul_right _)
  choose c m e using this
  have : z = (∑ σ, ⟨c σ, m σ⟩ : Z1 (ofChar δ)).1 := funext₂ fun w () => (emb_prod R Fr p2 k .univ).2 <| by
    simp only [Submodule.coe_sum, Finset.sum_apply, Finset.mul_sum, e, h]
    simp only [Finset.sum_sub_distrib, ← map_sum, mul_comm (M _), mul_assoc, ← Finset.mul_sum, hA, mul_one]
  rw [this, cls_eq (Subtype.prop _), Subtype.coe_eta, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← cls_eq, Fr.cls_isPolar p2 (hw σ) (s := g * A σ) fun w => (emb_prod R Fr p2 k {σ}ᶜ).2 ?_]
  · have v (τ) : atT R Fr σ (Fr.ell R τ) = _ := Fr.fontaineMap_smul_ell p2 σ τ
    have a := map_dvd (atT R Fr σ) (d1 σ)
    rw [map_pow, v, (Fr.per_eq_zero p2 σ σ).2 rfl, map_zero, zero_pow (pos σ).ne', zero_dvd_iff, map_sub, map_one, map_mul, sub_eq_zero] at a
    refine congrArg (· • _) (((atT R Fr σ).map_mul _ _).trans (congrArg _ (left_inv_eq_right_inv a.symm ?_)))
    have := congrArg (cp p R) (mul_inv_cancel₀ (a := ∏ τ ∈ {σ}ᶜ, Fr.per σ τ ^ k τ) (by simp [Finset.prod_eq_zero_iff, Fr.per_eq_zero p2]))
    simpa only [← hM, map_mul, map_one, map_prod, map_pow, v] using this
  · have a := e σ w
    rw [← hM, tp_prod_ell_pow_mul, Fintype.prod_eq_prod_compl_mul σ, characterTwist_apply] at a
    rw [sh, mul_assoc, ← map_mul, Fintype.prod_eq_prod_compl_mul σ, mul_inv_cancel_right₀ (by simp), mul_comm (η _ : R), mul_smul]
    linear_combination a

end ArtinSoluble.L.BerkovichSpaces.PuncturedDisc₂
