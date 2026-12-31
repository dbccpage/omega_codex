import Gln.GaussianModel.FiniteCovers.Algebraicity.Chebotarev.PrimeWeights
import Gln.GaussianModel.Foundations.Motives.Reductions.Main
import Gln.GaussianModel.Foundations.Motives.Reductions.Curve
import Gln.GaussianModel.Foundations.Motives.Reductions.Liouville
import Gln.GaussianModel.Foundations.Motives.Arithmetic.Main

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.ChebotarevSplittingField
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Rules Filter MeasureTheory Set
open Integers (placesOver primesIn mem_primesIn weight_pos)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (C : Motives.Curve D Z) {ψ α : Z → ℝ}
  {S : Finset Nat.Primes} {U : Set Z} {ι : ℝ}

theorem weil (o : IsOpenProfile ψ) (o' : IsOpenProfile α) (short : IsShort α) (apart : ψ ⊓ α = 0) (m : mass ψ + mass α < 1) (e : C.energy ψ ≠ ∞)
    (e' : C.energy α ≠ ∞) (good : ∀ p ∈ S, p ∈ C.good) (u : MeasurableSet U) {h : ℝ} (pos : 0 < h)
    (fits : ∀ p ∈ S, ∀ θ ∈ U, Z.pos θ = Real.log p → ∀ z, 0 < α z → α z + h / Z.exp z ≤ ψ (z * θ⁻¹)) :
    h * mass α * ∑ p ∈ S, Real.log p / p * (placesOver D p).real {v | C.frob (p, v) ∈ U} ≤
      mass ψ * comass α + mass α * comass ψ + (C.energy ψ).toReal + (C.energy α).toReal := by
  have μ := mass_sup_add_inf o.profile o'.profile
  have ν := comass_sup_add_inf o.profile o'.profile
  simp only [apart, mass_zero, comass_zero, add_zero] at μ ν
  have m₁ : mass ψ < (1 : ℕ) := by push_cast; linarith [mass_nonneg o'.profile]
  have m₂ : mass α < (1 : ℕ) := by push_cast; linarith [mass_nonneg o.profile]
  have m₃ : mass (ψ ⊔ α) < (1 : ℕ) := by simpa [μ]
  have b := (C.bdl_K o m₁).2 e
  have b' := (C.bdl_K o' m₂).2 e'
  have inf := C.K_sup o o' m₃
  have rank := inf ▸ C.rk_K (o.sup o') m₃
  classical
  have : HasTotalLengthLeCost (mass ψ * comass α + mass α * comass ψ + (C.energy ψ).toReal + (C.energy α).toReal)
      fun v a => if ReductionLE v a (C.K 1 ψ) (C.K 1 α) then mass α else 0 := by
    refine (cost_lengthBound_inf b b').mono ?_ fun v r a p => ?_
    · have h₁ := C.ht_K o m₁ e
      have h₂ := C.ht_K o' m₂ e'
      have h₃ := C.slopes_K (o.sup o') m₃ (Bdl.inf b b') inf.ge
      simp only [rank, μ, ν, Nat.cast_one, one_mul, div_one] at h₁ h₂ h₃
      linarith [ht_nonneg (Bdl.sup b b')]
    split_ifs with k
    · simp [inf_eq_left.2 (k.le r p), rank, C.rk_K o m₁, μ]
    · simpa using rk_mono (le_inf ((redAt v a).mono (inf_le_left (a := C.K 1 ψ) (b := C.K 1 α))) ((redAt v a).mono inf_le_right))
  obtain ⟨δ, int, nonneg, sum, le⟩ := this.exists_loss D
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun p mem => ?_).trans (sum S)
  have k : MeasurableSet {v | C.frob (p, v) ∈ U} := C.measurable_frob.comp measurable_prodMk_left u
  refine le_trans (le_of_eq ?_) (integral_mono_ae ((integrable_const (h * Real.log p / p * mass α)).indicator k) (int p) ?_)
  · rw [integral_indicator_const _ k, smul_eq_mul]; ring
  filter_upwards [nonneg p, le p, C.crossing p (good p mem)] with v n le cross
  refine indicator_apply_le' (fun k => ?_) fun _ => n
  simpa [cross 1 ψ α o o' short m₁ h pos (fits p mem _ k (C.pos_frob _))] using
    le (h * Real.log p / p) (mul_div_assoc h _ _ ▸ mul_pos pos (weight_pos p))

theorem comass_cell_le_one (o : IsOpen U) (i : ι ∈ Ioc 0 (1 / 2)) : comass (cell U ι) ≤ 1 :=
  (comass_cell_le o).trans <| (mul_le_mul ((Real.exp_le_exp.2 i.2).trans (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)))
    ((mass_cell_le o i.1.le).trans i.2) (mass_nonneg (isOpen_cell o ι).profile) (by norm_num)).trans (by norm_num)

theorem weight_le {H : Subgroup Z} (o : IsOpen (H : Set Z)) {G P : ℝ} (one : 1 ≤ G) (e : C.energy (cell H (1 / 2)) ≤ .ofReal G)
    (e' : C.energy (cell H (1 / 10)) ≤ .ofReal G) (large : 40 ≤ P) (sub : S ⊆ primesIn (2 / 5) P) (good : ∀ p ∈ S, p ∈ C.good) :
    ∑ p ∈ S, Real.log p / p * (placesOver D p).real {v | C.frob (p, v) ∈ H} ≤ 3 / 5 / H.index + 30 * H.index * G * Real.exp (-(P / 2)) := by
  set h := Real.exp (-(P / 2))
  set s := Real.exp (P + 2 / 5)
  have N := one_le_index o
  have pos : 0 < h := Real.exp_pos _
  have thin : h ≤ 20⁻¹ := by simp only [h, Real.exp_neg]; gcongr; linarith [Real.add_one_le_exp (P / 2)]
  have unit : 1 ≤ s * h * h := by simp only [s, h, ← Real.exp_add, Real.one_le_exp_iff]; linarith
  let α := h • Z.shift (Z.real (P + 2 / 5)) (cell H (1 / 10))
  have o' := (isOpen_cell o (1 / 10)).shift (Z.real (P + 2 / 5))
  classical
  have val (z) : α z = if (P + 2 / 5 < Z.pos z ∧ Z.pos z < P + 1 / 2) ∧ z ∈ H then h else 0 := by
    simp only [α, Pi.smul_apply, Flow.shift, cell_apply, SetLike.mem_coe, H.mul_mem_cancel_right (inv_mem (Cells.real_mem o _)), Z.pos_mul,
      Z.pos_inv, Z.pos_real, smul_eq_mul]
    grind
  have μ : mass α = h * (1 / 10 / H.index) := by rw [mass_smul, mass_shift, mass_cell o (by norm_num)]
  have μ' := mass_cell o (ι := 1 / 2) (by norm_num)
  have ν : comass α ≤ h * (s * (10 / 9 * (1 / 10 / H.index))) := by
    grw [comass_smul, comass_shift, Z.exp_real, comass_cell_le o, mass_cell o (by norm_num)]
    gcongr
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have energy : C.energy α ≤ .ofReal (h ^ 2 * (s * G)) := by
    grw [C.energy_const_smul o' pos, C.energy_shift (isOpen_cell o _), e', Z.exp_real, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have := weil C (α := α) (isOpen_cell o (1 / 2)) (o'.smul pos.le) ⟨P, fun z => by rw [val]; grind⟩
    (funext fun z => by simp only [Pi.inf_apply, Pi.zero_apply, val, cell_apply]; grind)
    (by grw [μ, μ', ← N, thin]; norm_num) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top e) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top energy)
    good o.measurableSet (h := 19 / 20 * s) (by positivity) fun p m θ k l z => by
      have w := l ▸ mem_primesIn.1 (sub m)
      rw [val]
      split_ifs with c
      swap; simp
      rw [cell_apply, ite_eq_left ⟨by simp only [Z.pos_mul, Z.pos_inv]; grind, mul_mem c.2 (inv_mem k)⟩]
      have : 19 / 20 * s / Z.exp z ≤ 19 / 20 := by rw [div_le_iff₀ (Z.exp_pos z)]; gcongr; exact Real.exp_le_exp.2 c.1.1.le
      exact fun _ => by linarith
  rw [μ, μ'] at this
  grw [ν, comass_cell_le_one o (by norm_num), ENNReal.toReal_le_of_le_ofReal (by positivity) e, ENNReal.toReal_le_of_le_ofReal (by positivity) energy] at this
  refine le_of_mul_le_mul_left (this.trans ?_) (by positivity)
  have : 19 / 20 * s * (h * (1 / 10 / H.index)) * (30 * H.index * G * h) = 57 / 20 * G * (s * h * h) := by field_simp; ring
  have : 1 / 2 / H.index * (h * (s * (10 / 9 * (1 / 10 / H.index)))) ≤ 19 / 20 * s * (h * (1 / 10 / H.index)) * (3 / 5 / H.index) := by
    field_simp; linarith [Real.exp_pos (P + 2 / 5)]
  have small : h * (1 / 10 / H.index) * 1 ≤ G / 2 := by grw [← N, thin, ← one]; norm_num
  linarith [mul_le_mul_of_nonneg_left unit (zero_le_one.trans one)]

open Trace (rest rest_submodular) in
theorem energy_cell_le {Γ : Type} {s : Z → Γ} (c : IsLocallyConstant s) (o : IsOpen U) (i : ι ∈ Ioc 0 (1 / 2)) (e : C.energy (cell U ι) ≠ ∞) {K : ℝ}
    (k : 0 ≤ K) (each : ∀ γ, C.energy (cell (s ⁻¹' {γ}) ι) ≤ .ofReal (K * comass (cell (s ⁻¹' {γ}) ι))) {A : Finset Γ} (n : A.Nonempty) :
    C.energy (cell (U ∩ s ⁻¹' A) ι) ≤ .ofReal ((C.energy (cell U ι)).toReal + K + 1) := by
  have sup (V W : Set Z) : cell V ι ⊔ cell W ι = cell (V ∪ W) ι := funext fun z => by simp only [Pi.sup_apply, cell_apply]; grind
  have inf (V W : Set Z) : cell V ι ⊓ cell W ι = cell (V ∩ W) ι := funext fun z => by simp only [Pi.inf_apply, cell_apply]; grind
  have prod {V : Set Z} (o : IsOpen V) : mass (cell V ι) * comass (cell V ι) ∈ Icc 0 (1 / 2) :=
    have p := (isOpen_cell o ι).profile
    ⟨mul_nonneg (mass_nonneg p) (comass_nonneg p), (mul_le_of_le_one_right (mass_nonneg p) (comass_cell_le_one o i)).trans ((mass_cell_le o i.1.le).trans i.2)⟩
  let Q (A : Set Γ) := C.energy (cell (s ⁻¹' A) ι) ≠ ∞ ∧ rest C (cell (s ⁻¹' A) ι) ≤ K * comass (cell (s ⁻¹' A) ι)
  have one (γ) : Q {γ} := ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (each γ), (sub_le_self _ (prod (c _)).1).trans <|
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg k (comass_nonneg (isOpen_cell (c _) ι).profile)) (each γ)⟩
  have all : Q A := by
    induction n using Finset.Nonempty.cons_induction with
    | singleton γ => simpa using one γ
    | cons γ A m _ ih =>
      have a := isOpen_cell (c {γ}) ι
      have b := isOpen_cell (c A) ι
      obtain ⟨f, -, le⟩ := rest_submodular C a b (one γ).1 ih.1
      have ν := comass_sup_add_inf a.profile b.profile
      have zero : cell (s ⁻¹' {γ} ∩ s ⁻¹' A) ι = 0 := funext fun z => by simp only [cell_apply, Pi.zero_apply]; grind
      simp only [sup, inf, zero, comass_zero, add_zero, ← preimage_union, singleton_union] at f le ν
      rw [Finset.coe_cons]
      exact ⟨f, by rw [ν]; linarith [(one γ).2, ih.2, show 0 ≤ rest C 0 by simp [rest]]⟩
  obtain ⟨-, f, le⟩ := rest_submodular C (isOpen_cell o ι) (isOpen_cell (c A) ι) e all.1
  grw [all.2, comass_cell_le_one (c A) i] at le
  simp only [sup, inf, rest] at f le
  rw [ENNReal.le_ofReal_iff_toReal_le f (by positivity)]
  linarith [(prod o).1, (prod (o.union (c A))).2, (prod (o.inter (c A))).2, (C.energy (cell (U ∪ s ⁻¹' A) ι)).toReal_nonneg]

theorem exists_weight_le {F : Frobenii D} {N : Galois.SubField L} {ρ : Integers.Acts Z N} (T : Tower F ρ) {H : Subgroup Z} [H.Normal]
    (o : IsOpen (H : Set Z)) : ∃ K ≥ (0 : ℝ), ∀ (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E], ∀ V ≥ E.fixingSubgroup, ∀ P ≥ 40,
      ∀ S ⊆ primesIn (2 / 5) P, (∀ p ∈ S, T.inertia p ≤ H ∧ inertia p ≤ E.fixingSubgroup) → letI U := H ⊓ V.comap T.galois
        ∑ p ∈ S, Real.log p / p * (placesOver D p).real {v | T.frob (p, v) ∈ U} ≤ 3 / 5 / U.index + K * U.index * genus E * Real.exp (-(P / 2)) := by
  obtain ⟨c, strip⟩ := T.energy_strip
  let K (ι : ℝ) := (T.energy (cell H ι)).toReal + |c| * (1 + |Real.log ι⁻¹|) + 1
  have one (ι) : 1 ≤ K ι := le_add_of_nonneg_left (by positivity)
  refine ⟨30 * max (K (1 / 2)) (K (1 / 10)), by positivity, fun E _ _ V le P large S sub good => ?_⟩
  have := QuotientGroup.discreteTopology o
  have gen := Arithmetic.one_le_genus E
  obtain ⟨Y, q, π, lie, eq, ker, -⟩ := Onto.exists_lie (.prod ⟨QuotientGroup.mk' H, QuotientGroup.continuous_mk⟩
    (.comp ⟨GalQ.res E, InfiniteGalois.restrictNormalHom_continuous E⟩ T.galois)) Motives.Local.noSmall_discrete
  replace eq (z) : π (q z) = ((z : Z ⧸ H), GalQ.res E (T.galois z)) := eq z
  have clopen (A) : IsClopen (π ⁻¹' A) := (isClopen_discrete A).preimage π.2
  have pull (W ι) : cell W ι ∘ q = cell (q ⁻¹' W) ι := funext fun z => by rw [Function.comp_apply, cell_apply, cell_apply, q.pos_hom]; rfl
  let U := (Subgroup.prod ⊥ (V.map (GalQ.res E))).comap π.1
  have same : U.comap q.hom.1 = H ⊓ V.comap T.galois := Subgroup.ext fun z => by
    have := SetLike.ext_iff.1 (V.comap_map_eq_self (f := GalQ.res E) fun _ h => le ((GalQ.res_eq_one E).1 h)) (T.galois z)
    change π (q z) ∈ Subgroup.prod _ _ ↔ _
    rw [eq]; exact and_congr (QuotientGroup.eq_one_iff z) this
  have energy (ι) (i : ι ∈ Ioc (0 : ℝ) (1 / 2)) : (T.curve q lie).energy (cell U ι) ≤ .ofReal (K ι * genus E) := by
    classical
    have := energy_cell_le (T.curve q lie).1 (s := fun y => (π y).2) (fun A => (clopen (Prod.snd ⁻¹' A)).2) (clopen {x | x.1 = 1}).2 i
      ((T.curve q lie).energy_clopen 0 ι one_pos (clopen _)) (K := |c| * (1 + |Real.log ι⁻¹|) * genus E) (by positivity)
      ((GalQ.res_surjective E).forall.2 fun g => ?_) (A := {γ | γ ∈ V.map (GalQ.res E)}) ⟨1, Finset.mem_filter.2 ⟨Finset.mem_univ _, one_mem _⟩⟩
    · rw [T.energy_curve q lie (isOpen_cell (clopen _).2 ι), pull, show q ⁻¹' π ⁻¹' {x | x.1 = 1} = H by ext; simp [eq], Finset.coe_filter_univ] at this
      exact this.trans (ENNReal.ofReal_le_ofReal (by simp only [K]; nlinarith [(T.energy (cell H ι)).toReal_nonneg]))
    have p : IsOpenProfile (cell ((fun y => (π y).2) ⁻¹' {GalQ.res E g}) ι) := isOpen_cell (clopen (Prod.snd ⁻¹' {GalQ.res E g})).2 ι
    have ν := comass_nonneg p.profile
    have : cell ((fun y => (π y).2) ⁻¹' {GalQ.res E g}) ι ∘ q = constIndicatorProfile 1 {z | Z.pos z ∈ Ioo 0 (0 + ι) ∧ g⁻¹ * T.galois z ∈ E.fixingSubgroup} := by
      rw [pull, cell]; congr 1; ext z
      simp only [← GalQ.res_eq_one, map_mul, map_inv, inv_mul_eq_one, mem_inter_iff, mem_preimage, eq, zero_add, mem_singleton_iff, mem_ofPred, eq_comm (a := GalQ.res E g)]
    have le := strip E g 0 1 one_pos ι i
    simp only [← this, ← T.energy_curve q lie p, q.comass_comp p.2.measurable] at le
    refine le.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_one, mul_right_comm, mul_assoc |c|]
    refine mul_le_mul_of_nonneg_right ?_ ν
    grw [le_abs_self (c * _), abs_mul, abs_add_le, abs_of_nonneg (zero_le_one.trans gen)]
    gcongr; nlinarith [abs_nonneg (Real.log ι⁻¹)]
  have := weight_le (T.curve q lie).1 (H := U) (clopen (SetLike.coe (Subgroup.prod ⊥ (V.map (GalQ.res E))))).2 (G := max (K (1 / 2)) (K (1 / 10)) * genus E)
    (one_le_mul_of_one_le_of_one_le (le_max_of_le_left (one _)) gen) ((energy _ (by norm_num)).trans (by gcongr; simp))
    ((energy _ (by norm_num)).trans (by gcongr; simp)) large sub fun p m => (T.good_iff q lie p).2 fun u k => (ker u).2 ⟨T.pos_inertia p u k,
      Prod.ext ((QuotientGroup.eq_one_iff u).2 ((good p m).1 k)) ((GalQ.res_eq_one E).2 ((good p m).2 (T.galois_inertia p u k)))⟩
  rw [← same, U.index_comap_of_surjective q.surjective]
  simp only [T.frob_curve] at this
  exact this.trans_eq (by ring)

end FiniteCoverTheory.DivisibilityMarkings.ChebotarevSplittingField
