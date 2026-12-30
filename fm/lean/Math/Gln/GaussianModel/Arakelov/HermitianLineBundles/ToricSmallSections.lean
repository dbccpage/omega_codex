import Gln.GaussianModel.Arakelov.HermitianLineBundles.GradedRing
import Gln.GaussianModel.Arakelov.HermitianLineBundles.StrictInclusions.KoszulSerreVanishing
import Gln.GaussianModel.Arakelov.HermitianLineBundles.StrictInclusions.SupremumNorm

set_option maxHeartbeats 400000
noncomputable section
namespace Arakelov.Locus
open MvPolynomial Filter Finset Real Analysis RamanujanBound
variable {σ ι A κ β : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [CommRing A] [Algebra ℂ A] {Y : Locus σ ι A} {ε : ℝ}

variable (Y) in
structure Toric (b : κ → β) (y : κ → A) (W : β → MetrisedLineBundle σ ι) (e : β → ℝ) : Prop where
  sec (s) : Y.Sec (W (b s)) (y s)
  large (i v) : ∃ s, b s = i ∧ exp ((W i).2 v.1 - e i) ≤ ‖Y.ev v (y s)‖
  ample (j) : 0 < (∑ i, W i).1 j
  onto (g : β → ℕ) : (∀ i, 0 < g i) → Y.deg (∑ i, g i • W i).1 ≤ (weightedHomogeneousSubmodule ℂ (wt b) (g ·)).map (aeval y).toLinearMap

namespace Toric
variable {W : β → MetrisedLineBundle σ ι} {e : β → ℝ}

theorem comp {κ' : Type} {b : κ → β} {y} (h : Y.Toric b y W e) (j : κ' ≃ κ) : Y.Toric (b ∘ j) (y ∘ j) W e :=
  ⟨fun _ => h.sec _, fun i v => j.surjective.exists.1 (h.large i v), h.ample, fun g p => (h.onto g p).trans <| by
    rintro _ ⟨F, k, rfl⟩
    refine ⟨rename j.symm F, fun α n => ?_, by simp [aeval_rename, Function.comp_def]⟩
    obtain ⟨α, rfl, c⟩ := coeff_rename_ne_zero _ _ _ n
    simp [← k c, Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj j.symm.injective, wt]⟩

variable {d : ℕ} {b : Fin d → β} {y : Fin d → A} (h : Y.Toric b y W e) {F : MvPolynomial (Fin d) ℂ} {g : β → ℕ}
include h

theorem mem (k : F.IsWeightedHomogeneous (wt b) (g ·)) : aeval y F ∈ Y.deg (∑ i, g i • W i).1 := by
  simpa [Fintype.linearCombination_apply, Nat.cast_smul_eq_nsmul, Prod.fst_sum] using
    aeval_mem (Y := Y) (Fintype.linearCombination ℚ fun i => (W i).1).toAddMonoidHom (fun s => by simpa using (h.sec s).mem) k

theorem sec_aeval (k : F.IsWeightedHomogeneous (wt b) (g ·)) {c} (l : total 1 F ≤ exp c) : Y.Sec (∑ i, g i • W i + .const c) (aeval y F) := by
  refine ⟨by simpa using h.mem k, fun v => ?_⟩
  have := eval_le_total zero_le_one (z := (fun i => (exp (-(W i).2 v) : ℂ)) ∘ b * (Y.ev v <| y ·)) (fun s => by
    grw [Pi.mul_apply, norm_mul, (h.sec s).le]; simp [Complex.norm_exp, ← exp_add]) F
  grw [eval_mul k, l] at this
  simpa [Complex.norm_exp, ← exp_nat_mul, ← exp_sum, exp_neg (∑ _, _), inv_mul_le_iff₀ (exp_pos _), exp_add, Prod.snd_sum, comp_aeval_apply] using this

theorem exists_point {I : Ideal (MvPolynomial (Fin d) ℂ)} (hI : ∀ F, F ∈ I ↔ ∀ v t, eval (t ∘ b * (Y.ev v <| y ·)) F = 0)
    (hom : ∀ {F} {g : β → ℕ}, IsWeightedHomogeneous (wt b) F (g ·) → aeval y F = 0 → F ∈ I) {z} (rel : ∀ F ∈ I, eval z F = 0) : ∃ v t, z = t ∘ b * (Y.ev v <| y ·) := by
  classical
  let J := {i // ∃ s, b s = i ∧ z s ≠ 0}
  choose j e n using fun i : J => i.2
  obtain ⟨v, k⟩ : ∃ v, ∀ s : Σ i : J, {s // b s = i}, Y.ev v (z (j s.1) • y s.2 - z s.2 • y (j s.1)) = 0 := by
    by_contra! k
    obtain ⟨K, hK⟩ := exists_span (a := fun s : Σ i : J, {s // b s = i} => (W s.1).1) (fun s => sub_mem (Submodule.smul_mem _ _ (by simpa only [s.2.2] using (h.sec s.2).mem))
      (Submodule.smul_mem _ _ (by simpa only [e] using (h.sec (j s.1)).mem))) k
    obtain ⟨m, l, pos⟩ := ((eventually_all.2 fun i => (tendsto_natCast_atTop_atTop.atTop_mul_const (h.ample i)).eventually_gt_atTop K).and (eventually_gt_atTop 0)).exists
    let M := Ideal.span {F : MvPolynomial _ ℂ | ∃ g : β → ℕ, (∀ i, m ≤ g i) ∧ F.IsWeightedHomogeneous (wt b) (g ·)}
    obtain ⟨v⟩ : Nonempty Y.sphere := not_isEmpty_iff.1 fun _ => by simpa using rel 1 (by simp only [hI, IsEmpty.forall_iff])
    have nonneg i : 0 ≤ (W i).1 := by
      obtain ⟨s, rfl, l⟩ := h.large i v
      obtain ⟨p, k, e⟩ := (h.sec s).mem
      obtain ⟨α, c⟩ := (ne_zero_iff (p := p)).1 (by rintro rfl; simp [← e, (exp_pos _).not_ge] at l)
      exact fun i => by rw [← k c, weight_apply]; exact Nat.cast_nonneg _
    have key : M ≤ I ⊔ RingHom.ker (eval z) * M := by
      refine Ideal.span_le.2 fun F gen => ?_
      obtain ⟨g, big, k⟩ := id gen
      let G i := g i + if ∃ s, b s = i ∧ z s ≠ 0 then 1 else 0
      have k : (F * ∏ i, X (j i)).IsWeightedHomogeneous (wt b) (G ·) := by
        convert k.mul (IsWeightedHomogeneous.prod univ _ _ fun i _ => isWeightedHomogeneous_X ℂ (wt b) (j i)) with i
        simp only [wt, e]; rw [← sum_subtype (p := fun i => ∃ s, b s = i ∧ z s ≠ 0) {i | ∃ s, b s = i ∧ z s ≠ 0} (by simp) (Pi.single · 1)]; simp [G]
      obtain ⟨F', ⟨k', mem⟩, eq⟩ := hK _ (fun i => (l i).trans_le (by simp [Prod.fst_sum, mul_sum]; gcongr with j; exacts [nonneg _ _, le_add_right (big j)]))
        ((weightedHomogeneousSubmodule ℂ (wt b) (G ·) ⊓ (RingHom.ker (eval z) * M).restrictScalars ℂ).map (aeval y).toLinearMap) (fun ⟨i, s, bs⟩ c mem => by
          let g' t := if t = i.1 then g t else G t
          have hg t : (g' t : ℚ) = G t - wt b s t := by simp only [g']; split_ifs with k <;> simp [k, bs, G, i.2, wt]
          have big t : m ≤ g' t := by grind
          obtain ⟨F, k, rfl⟩ := h.onto g' (pos.trans_le <| big ·) (x := c) (by simpa [← Nat.cast_smul_eq_nsmul ℚ, -nsmul_eq_mul, hg, sub_smul, Pi.single_apply, wt, bs] using mem)
          refine ⟨(C (z (j i)) * X s - C (z s) * X (j i)) * F, ⟨?_, Ideal.mul_mem_mul (by simp [mul_comm]) (show F ∈ M from Ideal.subset_span ⟨g', big, k⟩)⟩, by simp [Algebra.smul_def]⟩
          have x s c := (isWeightedHomogeneous_X ℂ (wt b) s).C_mul c
          rw [show (G · : β → ℚ) = wt b s + fun i => (g' i : ℚ) by ext; simp [hg]]
          exact .mul (sub_mem (H := weightedHomogeneousSubmodule ℂ _ _) (x ..) (by simpa [wt, e, bs] using x (j i) (z s))) k) (h.mem k)
      have zero : F * ∏ i, X (j i) - F' ∈ I := hom (g := G) ((weightedHomogeneousSubmodule ℂ _ _).sub_mem k k') (by rw [map_sub, ← eq]; exact sub_self _)
      have := Submodule.add_mem_sup zero ((RingHom.ker (eval z) * M).add_mem mem (Ideal.mul_mem_mul (r := C (∏ i, z (j i)) - ∏ i, X (j i)) (by simp) (show F ∈ M from Ideal.subset_span gen)))
      exact (Ideal.unit_mul_mem_iff_mem _ (((prod_ne_zero_iff (s := univ)).2 fun i _ => n i).isUnit.map C)).1 (Set.mem_of_eq_of_mem (by ring) this)
    obtain ⟨r, one, le⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (IsNoetherian.noetherian M) le_rfl key
    suffices r ∈ I by simp [rel r this] at one
    refine (hI r).2 fun v => ?_
    have c : Continuous fun t : β → ℂ => eval (t ∘ b * (Y.ev v <| y ·)) r := r.continuous_eval.comp (by fun_prop)
    refine congrFun (c.ext_on (dense_pi .univ fun _ _ => dense_compl_singleton (0 : ℂ)) continuous_const fun t n => ?_)
    choose s bs l using (h.large · v)
    refine eq_zero_of_ne_zero_of_mul_right_eq_zero (prod_ne_zero_iff.2 fun i (_ : i ∈ univ) => pow_ne_zero m (mul_ne_zero (n i trivial) (norm_pos_iff.1 ((exp_pos _).trans_le (l i))))) ?_
    have := (hI (r * ∏ i, X (s i) ^ m)).1 (le ⟨_,
      Ideal.subset_span ⟨fun _ => m, by simp, by convert IsWeightedHomogeneous.prod univ _ _ fun i _ => (isWeightedHomogeneous_X ℂ (wt b) (s i)).pow m; simp [wt, bs, ← mul_sum]⟩, rfl⟩) v t
    exact Eq.trans (by simp [bs]) this
  simp only [map_sub, map_smul, sub_eq_zero, smul_eq_mul] at k
  refine ⟨v, fun i => if m : _ then z (j ⟨i, m⟩) / Y.ev v (y (j ⟨i, m⟩)) else 0, _root_.funext fun s => ?_⟩
  dsimp; split_ifs with m
  · have : Y.ev v (y (j ⟨_, m⟩)) ≠ 0 := fun zero => let ⟨t, e, l⟩ := h.large (b s) v; norm_pos_iff.1 ((exp_pos _).trans_le l) (by simpa [zero, n] using k ⟨⟨_, m⟩, t, e⟩)
    simp [div_mul_eq_mul_div, k ⟨⟨_, m⟩, s, rfl⟩, this]
  · grind

theorem reduce (p : 0 < ε) : ∃ C, ∀ (g : β → ℕ) c G, IsWeightedHomogeneous (wt b) G (g ·) → Y.Sec (∑ i, g i • W i + .const c) (aeval (R := ℂ) y G) →
    ∃ F, IsWeightedHomogeneous (wt b) F (g ·) ∧ aeval y F = aeval y G ∧ total 1 F ≤ exp (C + (c + ∑ i, g i * (e i + ε))) := by
  obtain ⟨I, hI⟩ : ∃ I : Ideal (MvPolynomial (Fin d) ℂ), ∀ F, F ∈ I ↔ ∀ v t, eval (t ∘ b * (Y.ev v <| y ·)) F = 0 := ⟨⨅ (v) (t), RingHom.ker (eval (t ∘ b * (Y.ev v <| y ·))), by simp⟩
  have val v F : eval (Y.ev v <| y ·) F = Y.ev v (aeval y F) := (comp_aeval_apply ..).symm
  have : IsReduced (_ ⧸ I) := (Ideal.isRadical_iff_quotient_reduced _).1 fun F ⟨n, m⟩ => by simp_all
  have hom {F} {g : β → ℕ} (k : IsWeightedHomogeneous (wt b) F (g ·)) : F ∈ I ↔ aeval y F = 0 := by
    simp only [hI, eval_mul k, val]
    exact ⟨fun z => eq_zero_of_ev (h.mem k) fun v => by simpa using z v 1, by simp +contextual⟩
  let G : Grading (Fin d) (MvPolynomial (Fin d) ℂ) := ⟨2, one_lt_two, (dilate 2).toLinearMap, fun k m => by simp [-aeval_eq_bind₁, dilate_homogeneous k], top_unique fun F _ =>
    sum_homogeneousComponent F ▸ sum_mem fun n _ => Submodule.subset_span ⟨_, by simp, dilate_homogeneous (homogeneousComponent_isHomogeneous n F) 2⟩⟩
  obtain ⟨u, hu, near⟩ := exists_quotient I one_pos (total_bd (σ := Fin d) zero_le_one)
  obtain ⟨C, hC⟩ := exists_le_sup (G.quot I fun F m => (hI _).2 fun v t => (comp_aeval_apply (fun s => (2 : ℂ) • X s) (aeval _) F).trans <|
      Eq.trans (by simp [Pi.mul_def, mul_assoc]) ((hI F).1 m v (2 * t)))
    (Ideal.Quotient.mk_surjective.forall₂.2 fun x y => congrArg (Ideal.Quotient.mk I) (map_mul (dilate 2) x y)) one_pos (one_lt_exp_iff.2 p) hu
  refine ⟨C, fun g c F k s => ?_⟩
  set S := exp (c + ∑ i, g i * (e i + ε))
  have le : u (I.mkQ F) ≤ C * S := hC _ _ ⟨exp_nonneg _, fun φ l => by
    have eq F : φ (I.mkQ F) = eval (below _ φ) F := congr($(aeval_unique (φ.comp (Ideal.Quotient.mkₐ ℂ I))) F)
    generalize below (Fin d) φ = z at eq l
    rw [eq]
    obtain ⟨v, t, rfl⟩ := h.exists_point hI (fun k => (hom k).2) (z := z) fun F k => by rw [← eq, I.mkQ_apply, (Submodule.Quotient.mk_eq_zero I).2 k, map_zero]
    have ht i : ‖t i‖ ≤ exp (ε - ((W i).2 v - e i)) := by
      obtain ⟨s, rfl, k⟩ := h.large i v
      rw [exp_sub, le_div_iff₀ (exp_pos _)]; grw [k, ← l s]; simp
    grw [eval_mul k, norm_mul, val, s.le, norm_prod]
    simp only [norm_pow]; grw [ht]
    simp only [← exp_nat_mul, ← exp_sum, ← exp_add, S, exp_le_exp]
    simp [Prod.snd_sum, mul_sub, mul_add, sum_add_distrib]; linarith⟩
  obtain ⟨F', m, l⟩ := near F S (exp_pos _)
  refine ⟨part b (g ·) F', weightedHomogeneousComponent_mem .., ?_, by grw [total_part_le, l, le, exp_add, ← add_one_le_exp C, add_one_mul]⟩
  have := eq_zero_of_ev (h.mem (g := g) (weightedHomogeneousComponent_mem _ (F' - F) _)) fun v => (val ..).symm.trans (eval_part_eq_zero (fun t _ => (hI _).1 m v t) _)
  rwa [map_sub, k.weightedHomogeneousComponent_same, map_sub, sub_eq_zero] at this

theorem lift (p : 0 < ε) : ∃ C, ∀ g : β → ℕ, (∀ i, 0 < g i) → ∀ c f, Y.Sec (∑ i, g i • W i + .const c) f →
    ∃ F, IsWeightedHomogeneous (wt b) F (g ·) ∧ aeval y F = f ∧ total 1 F ≤ exp (C + (c + ∑ i, g i * (e i + ε))) := (h.reduce p).imp fun _ H g pos c f s => by
  obtain ⟨F, k, rfl⟩ := h.onto g pos (x := f) (by simpa using s.mem)
  exact H g c F k s

theorem koszul [LinearOrder κ] [Fintype κ] {i} {x : κ → Fin d} (inj : Function.Injective x) (hx : ∀ s, b s = i ↔ s ∈ Set.range x) (nonneg : 0 ≤ e i) :
    ∃ g₀ : ℕ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ (m : ℕ) (g : β → ℕ) (c : Finset κ → A), (∀ i, 0 < g i) → g₀ ≤ g i → ∑ i, g i + Fintype.card κ * m ≤ n →
      (∀ U, Y.Sec (∑ i, g i • W i + (#U * m) • W i) (c U)) → Koszul.d (fun j => y (x j) ^ m) c = 0 → ∃ a : Finset κ → A,
        (∀ U, Y.Sec (∑ i, g i • W i + (#U * m) • W i + .const (∑ i, g i * e i + Fintype.card κ * m * e i + ε * n)) (a U)) ∧ Koszul.d (fun j => y (x j) ^ m) a = c := by
  classical
  let M : Submodule (MvPolynomial (Fin d) ℂ) (Unit → MvPolynomial (Fin d) ℂ) := (⨅ (v) (t), RingHom.ker (eval (t ∘ b * (Y.ev v <| y ·)))).restrictScalars _ |>.comap (.proj ())
  have hM F : F ∈ M ↔ ∀ v t, eval (t ∘ b * (Y.ev v <| y ·)) (F ()) = 0 := by simp [M]
  have val v F : eval (Y.ev v <| y ·) F = Y.ev v (aeval y F) := (comp_aeval_apply ..).symm
  obtain ⟨g₀, H⟩ := exists_coboundary inj hx (e := 0) (M := M) (fun g F m => (hM _).2 fun v t =>
    eval_part_eq_zero (fun t' _ => by rw [← mul_assoc]; exact (hM F).1 m v (t' * t)) _) (Fintype.card κ + 1)
  refine ⟨⌈g₀⌉₊, fun ε p => ?_⟩
  have p : 0 < ε / 3 := by positivity
  obtain ⟨C, lift⟩ := h.lift p
  filter_upwards [H _ p, (tendsto_natCast_atTop_atTop.const_mul_atTop p).eventually_ge_atTop C] with n H big m g c pos high low sec zero
  let G (U : Finset κ) j := g j + if j = i then #U * m else 0
  have sum U : ∑ j, G U j • W j = ∑ i, g i • W i + (#U * m) • W i := by simp [G, -nsmul_eq_mul, add_smul, sum_add_distrib]
  have hom (F : Finset κ → Unit → MvPolynomial (Fin d) ℂ) : pieces b m i 0 (g ·) F = F ↔ ∀ U, (F U ()).IsWeightedHomogeneous (wt b) (G U ·) := by
    have (U : Finset κ) : (g · : β → ℚ) + (#U * m) • Pi.single i 1 - 0 = (G U · : β → ℚ) := by ext; simp [G, Pi.single_apply]
    simp only [funext_iff, pieces, piece_apply, Pi.zero_apply, this, Unique.forall_iff]
    exact forall_congr' fun U => ⟨fun e => e ▸ weightedHomogeneousComponent_mem .., (·.weightedHomogeneousComponent_same)⟩
  have mem {F} (k : pieces b m i 0 (g ·) F = F) (U : Finset κ) : F U ∈ M ↔ aeval y (F U ()) = 0 := by
    have k := (hom F).1 k U
    simp only [hM, eval_mul k, val]
    exact ⟨fun z => eq_zero_of_ev (h.mem k) fun v => by simpa using z v 1, by simp +contextual⟩
  have map (F : Finset κ → Unit → MvPolynomial (Fin d) ℂ) U : aeval y (kos x m F U ()) = Koszul.d (fun j => y (x j) ^ m) (fun U => aeval y (F U ())) U := by simp [Koszul.d_apply, mul_left_comm]
  have keep {F : Finset κ → Unit → _} (k : pieces b m i 0 (g ·) F = F) := (pieces_kos (fun j => (hx _).2 ⟨j, rfl⟩) F).trans (congrArg _ k)
  choose F k lifts le using fun U => lift (G U) (fun j => (pos j).trans_le le_self_add) 0 (c U) ((sum U ▸ sec U).cast)
  have k := (hom fun U _ => F U).2 k
  obtain ⟨a, ha, H⟩ := H m _ (exp (∑ i, g i * e i + Fintype.card κ * m * e i + 2 * (ε / 3 * n))) _ (Nat.ceil_le.1 high) (mod_cast low) k (by omega)
    (fun U => by simp [mem (keep k), map, lifts, zero]) fun U => le_trans (by simp [size_apply]) <| (le U).trans <| exp_le_exp.2 <| by
      rify at low
      simp only [G]; push_cast
      simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
      grw [card_le_univ U]; simp only [mul_add, sum_add_distrib, ← sum_mul]; nlinarith
  refine ⟨fun U => aeval y (a U ()), fun U => sum U ▸ h.sec_aeval ((hom a).1 ha U) ?_, funext fun U => ?_⟩
  · exact le_trans (by simp [size_apply]) ((H U).2.trans_eq (by rw [← exp_add]; ring_nf))
  · have := (mem (F := (fun U _ => F U) - kos x m a) ((hom _).2 fun U => by
      rw [Pi.sub_apply, Pi.sub_apply]; exact (weightedHomogeneousSubmodule ℂ _ _).sub_mem ((hom _).1 k U) ((hom _).1 (keep ha) U)) U).1 (H U).1
    simpa [map, lifts, sub_eq_zero, eq_comm (a := c U)] using this

end Toric
end Arakelov.Locus
