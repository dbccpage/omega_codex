import Gln.GaussianModel.AllRanks.Families.SectionDimensions

noncomputable section

namespace Grand.ParametrisedFamilies

open Finset Toric Chow Filter Topology

variable {E E' : Type} [AddCommGroup E] [AddCommGroup E'] {D : Val E → ℝ} {d : ℕ}

theorem fibre_mul_eq_zero {τ : E} (a : IsToric D) (h : ∀ G : Val E, G τ = 0 → D G = 0) : fibre τ * of D = 0 := by
  obtain ⟨n, l⟩ := a.fun_abs.hoffman_lemma_toric (isPolytope_abs τ).toric (fun _ => abs_nonneg _) (by simpa using h)
  let F (G : Val E) := max (min (D G) (n * max (G τ) 0)) (-(n * max (G τ) 0))
  have e : fibre τ = of (seg (-τ)) := by rw [seg_neg]; exact (of_sub_unit (isToric_seg τ) τ).symm
  rw [mul_comm, fibre, of_mul_congr a (D' := F) (by fun_prop) fun G p => ?_, ← fibre, e]
  · exact of_mul_of_eq_zero fun G => (le_total (G τ) 0).imp (by simp +contextual [F]) (by simp [seg])
  · have p : 0 ≤ G τ := le_of_lt (by simpa using p)
    have := abs_le.1 (abs_of_nonneg p ▸ l G)
    simp [F, p, this]

theorem fibre_mul_map {τ : E'} {f g : E →+ E'} (h : ∀ G : Val E', G τ = 0 → G.comp f = G.comp g) (w) : fibre τ * Chow.map f w = fibre τ * Chow.map g w := by
  let I : Ideal (Chow E') := (LinearMap.mulLeft (Chow E') (fibre τ)).ker
  have : (Ideal.Quotient.mkₐ ℝ I).comp (Chow.map f) = (Ideal.Quotient.mkₐ ℝ I).comp (Chow.map g) := algHom_ext fun P p => Ideal.Quotient.eq.2 <| by
    change fibre τ * (Chow.map f (of P) - Chow.map g (of P)) = 0
    rw [map_of f p.toric, map_of g p.toric, ← of_sub (p.toric.comp f) (p.toric.comp g)]
    exact fibre_mul_eq_zero ((p.toric.comp f).sub (p.toric.comp g)) fun G z => by simp [h G z]
  rw [← sub_eq_zero, ← mul_sub]
  exact Ideal.Quotient.eq.1 congr($this w)

variable (E) in
def positive : Ideal (Chow E) := .span (.range of)

theorem of_mem_positive : of D ∈ positive E := Ideal.subset_span ⟨D, rfl⟩

theorem num_eq_zero (Y : Numbers E d) {z} (m : z ∈ positive E ^ (d + 1)) : Y.num z = 0 := by
  rw [positive, Ideal.span, Submodule.span_pow] at m
  refine Submodule.closure_induction (by simp) (by simp +contextual) (fun c x m => ?_) m
  obtain ⟨f, rfl⟩ := Set.mem_pow.1 m
  choose D e using fun i => (f i).2
  induction c using Chow.induction with
  | add x y a b => rw [add_smul, map_add, a, b, add_zero]
  | prod c k P _ =>
    have := Y.prod_eq_zero (s := univ) (Sum.elim P D) (by simp; omega)
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, e] at this
    rw [smul_assoc, map_smul, List.prod_ofFn, smul_eq_mul (∏ _, _), this, smul_zero]

theorem chernChar_sub_mem_positive_sq (D : Val E → ℝ) : ch D - 1 - of D ∈ positive E ^ 2 := (isNilpotent D).elim fun n z => by
  rw [chernCharacter_eq_sum (pow_eq_zero_of_le (n.le_add_right 2) z), sum_range_succ', sum_range_succ']
  simpa using sum_mem fun k _ => Submodule.smul_of_tower_mem _ _ (Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow of_mem_positive _))

theorem num_mul_chernCharacter (Y : Numbers E d) {ι : Type} {J : Finset ι} (l : d ≤ #J + 1) (L : ι → Val E → ℝ) (D : Val E → ℝ) :
    Y.num ((∏ b ∈ J, (1 - ch (-L b))) * ch D) = Y.num (∏ b ∈ J, (1 - ch (-L b))) + Y.num (of D * ∏ b ∈ J, of (L b)) := by
  have one (D : Val E → ℝ) : ch D - 1 ∈ positive E ^ 1 := by
    simpa using add_mem (Ideal.pow_le_self two_ne_zero (chernChar_sub_mem_positive_sq D)) (of_mem_positive (D := D))
  have mul {m n : ℕ} {x y} (a : x ∈ positive E ^ m) (b : y ∈ positive E ^ n) : x * y ∈ positive E ^ (m + n) := by
    rw [pow_add]; exact Ideal.mul_mem_mul a b
  have key : ∏ b ∈ J, of (L b) ∈ positive E ^ #J ∧ ∏ b ∈ J, (1 - ch (-L b)) - ∏ b ∈ J, of (L b) ∈ positive E ^ (#J + 1) := by
    clear l
    induction J using Finset.cons_induction with
    | empty => simp
    | cons b J _ ih =>
      rw [prod_cons, prod_cons, card_cons]
      refine ⟨by rw [pow_succ']; exact Ideal.mul_mem_mul of_mem_positive ih.1, ?_⟩
      convert Submodule.neg_mem _ (Ideal.add_mem _ (mul ih.2 (one (-L b))) (mul ih.1 (chernChar_sub_mem_positive_sq (-L b)) :)) using 1
      rw [of_neg]; ring
  rw [← map_add, ← sub_eq_zero, ← map_sub]
  refine num_eq_zero Y (Ideal.pow_le_pow_right (Nat.succ_le_succ l) ?_)
  convert Ideal.add_mem _ (mul key.2 (one D)) (mul key.1 (chernChar_sub_mem_positive_sq D) :) using 1
  ring

variable {σ : Type} [Fintype σ] (u : σ → E) {Λ Λ' : Val (E × (σ → ℤ)) → ℝ}

def subst : E × (σ → ℤ) →+ E := .coprod (.id E) (Fintype.linearCombination ℤ u).toAddMonoidHom

theorem subst_apply (x : E × (σ → ℤ)) : subst u x = x.1 + ∑ j, x.2 j • u j := rfl

def bar : (Val (E × (σ → ℤ)) → ℝ) →+ Val E → ℝ := .mk' (fun Λ G => Λ (G.comp (subst u))) fun _ _ => rfl

theorem bar_apply (G : Val E) : bar u Λ G = Λ (G.coprod (G.comp (Fintype.linearCombination ℤ u).toAddMonoidHom)) := by
  simp [bar, subst, AddMonoidHom.comp_coprod]

@[fun_prop] theorem isPolytope_bar (p : IsPolytope Λ) : IsPolytope (bar u Λ) := p.comp _

@[simp] theorem bar_left : bar u (left _ D) = D := by ext; simp [bar_apply]

@[simp] theorem bar_lin (x) : bar u (lin x) = lin (subst u x) := rfl

variable [DecidableEq σ]

@[simp] theorem subst_single (j) : subst u (0, Pi.single j 1) = u j := by simp [subst]

@[simp] theorem bar_cube (a b) : bar u (cube u a b) = 0 := by ext; simp [bar_apply, cube_coprod]

theorem exists_left_le (p : IsPolytope Λ) : ∃ C, IsPolytope C ∧ bar u C = 0 ∧ left _ (bar u Λ) ≤ Λ + C := by
  have e (G w) : cube u (-1) 1 (.coprod G w) = ∑ j, |w (Pi.single j 1) - G (u j)| := by simp [cube_coprod, abs, max_comm]
  obtain ⟨n, l⟩ := ((isPolytope_left (isPolytope_bar u p)).toric.sub p.toric).hoffman_lemma_toric (isPolytope_cube u (-1) 1).toric
    (forall_val.2 fun G w => by rw [e, Pi.zero_apply]; positivity) (forall_val.2 fun G w z => by
      rw [e, sum_eq_zero_iff_of_nonneg (by simp)] at z
      simp only [abs_eq_zero, sub_eq_zero] at z
      have : G.comp (Fintype.linearCombination ℤ u).toAddMonoidHom = w := AddMonoidHom.ext fun m => by
        simp [val_eq_sum w m, z, Fintype.linearCombination_apply]
      simp [bar_apply, this])
  exact ⟨_, (isPolytope_cube u (-1) 1).nsmul n, by rw [map_nsmul, bar_cube, smul_zero], fun G => by simpa [add_comm] using l G⟩

variable [Module ℚ E]

theorem tendsto_cube (χ : Chow E →ₗ[ℝ] ℝ) (w : Chow (E × (σ → ℤ))) :
    Tendsto (fun n : ℕ => torusChi _ χ (w * ch (cube u 0 n)) / n ^ Fintype.card σ) atTop (𝓝 (χ (Chow.map (subst u) w))) := by
  let τ (j : σ) : E × (σ → ℤ) := (-u j, Pi.single j 1)
  let π (T : Finset σ) : E × (σ → ℤ) →+ E × (σ → ℤ) := .mk' (fun x => x - ∑ j ∈ T, x.2 j • τ j) fun _ _ => by simp [add_smul, sum_add_distrib]; abel
  have key (T : Finset σ) : (∏ j ∈ T, fibre (τ j)) * Chow.map (π T) w = (∏ j ∈ T, fibre (τ j)) * w := by
    induction T using Finset.induction with
    | empty => rw [show π ∅ = .id _ from AddMonoidHom.ext (by simp [π]), Chow.map_id, AlgHom.id_apply]
    | insert j T new ih =>
      have := fibre_mul_map (τ := τ j) (f := π (insert j T)) (g := π T) (fun G z => AddMonoidHom.ext fun x => by simp [π, new, z]) w
      rw [prod_insert new]; linear_combination fibre (τ j) * ih + (∏ j ∈ T, fibre (τ j)) * this
  have top : π univ = (AddMonoidHom.inl ..).comp (subst u) := AddMonoidHom.ext fun x => by
    ext <;> simp [π, τ, subst_apply, Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  have t := tendsto_finsetSum univ fun (T : Finset σ) _ =>
    (tendsto_inv_atTop_nhds_zero_nat.pow #Tᶜ).mul_const (torusChi _ χ ((∏ j ∈ T, fibre (τ j)) * w))
  rw [Fintype.sum_eq_single univ (by simp +contextual), ← key, top, Chow.map_comp, AlgHom.comp_apply, torusChi_fibre, compl_univ, card_empty, pow_zero,
    one_mul] at t
  refine t.congr' ((eventually_ne_atTop 0).mono fun n pos => ?_)
  have e : cube u 0 n = ∑ j, seg (n • τ j) := funext fun G => by simp only [cube, map_zsmul, Finset.sum_apply, seg, map_nsmul]; simp [max_comm, τ]
  have f (j) : fibre (n • τ j) = (n : ℝ) • fibre (τ j) := by
    rw [Nat.cast_smul_eq_nsmul]; exact (congrArg of (seg_nsmul ..)).trans (of_nsmul (isToric_seg _) n)
  dsimp only
  rw [e, chernCharacter_sum fun _ => isToric_seg _]
  simp only [chernCharacter_seg, f, prod_one_add, powerset_univ, mul_sum, map_sum, sum_div]
  refine sum_congr rfl fun T _ => ?_
  rw [prod_smul, mul_smul_comm, map_smul, mul_comm w, ← card_add_card_compl T, prod_const, smul_eq_mul, pow_add, inv_pow]
  field_simp

end Grand.ParametrisedFamilies
