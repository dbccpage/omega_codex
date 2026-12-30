import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Rescaling.GeneralMember

open MvPolynomial Matrix Filter
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace L
variable {F σ A : Type} [Field F] [Fintype σ] [Fintype A] {r e : ℕ} {S : Set (MP σ F)}

theorem smoothPoint_smul_of_isHomogeneous (hS : ∀ f ∈ S, ∃ e, f.IsHomogeneous e) {c : F} (hc : c ≠ 0) {x} (h : Smt S r x) : Smt S r (c • x) := by
  have le : ∀ (c : F) x, Submodule.span F (gd (c • x) '' S) ≤ Submodule.span F (gd x '' S) := fun c x => Submodule.span_le.2 (by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨e, he⟩ := hS f hf
    rw [show gd (c • x) f = c ^ (e - 1) • gd x f from _root_.funext fun i => hsm he.pderiv c x]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, hf, rfl⟩))
  have := le c⁻¹ (c • x)
  rw [inv_smul_smul₀ hc] at this
  exact (congrArg (fun W : Submodule F (σ → F) => Module.finrank F W + r + 1) (le_antisymm (le c x) this)).trans h

theorem fin_tan (S : Set (MP σ F)) : ∃ S₀ ⊆ S, S₀.Finite ∧ ∀ x ∈ Zs S, ∀ v, (∀ f ∈ S₀, gd x f ⬝ᵥ v = 0) →
    ∀ y ∈ Submodule.span F (gd x '' S), y ⬝ᵥ v = 0 := by
  obtain ⟨S₀, h, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MP σ F) S).1 (IsNoetherian.noetherian _)
  refine ⟨S₀, h, S₀.finite_toSet, fun x hx v hv y hy => ?_⟩
  have key : ∀ f ∈ Submodule.span (MP σ F) (S₀ : Set (MP σ F)), eval x f = 0 ∧ gd x f ⬝ᵥ v = 0 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f k => exact ⟨hx.2 f (h k), hv f k⟩
    | zero => simp [gd, dotProduct]
    | add f g _ _ a b =>
      rw [show gd x (f + g) = gd x f + gd x g from _root_.funext fun i => by simp [gd], map_add, add_dotProduct]
      simp [a, b]
    | smul c f _ a =>
      rw [show gd x (c • f) = eval x c • gd x f from _root_.funext fun i => by simp [gd, a.1], smul_eq_mul, map_mul, smul_dotProduct]
      simp [a]
  induction hy using Submodule.span_induction with
  | mem y k => obtain ⟨f, hf, rfl⟩ := k; exact (key f (e ▸ Submodule.subset_span hf)).2
  | zero => exact zero_dotProduct _
  | add f g _ _ a b => rw [add_dotProduct, a, b, add_zero]
  | smul c f _ a => rw [smul_dotProduct, a, smul_zero]

theorem ultra {τ : Type} {D : Set (τ → F)} (hD : ∀ Q : MP τ F, Q ≠ 0 → ∃ s ∈ D, eval s Q ≠ 0) :
    ∃ U : Ultrafilter (τ → F), ∀ Q : MP τ F, Q ≠ 0 → ∀ᶠ s in U, s ∈ D ∧ eval s Q ≠ 0 := by
  haveI : NeBot (⨅ Q : {Q : MP τ F // Q ≠ 0}, 𝓟 {s | s ∈ D ∧ eval s Q.1 ≠ 0}) := by
    refine iInf_neBot_of_directed (fun P Q => ⟨⟨_, mul_ne_zero P.2 Q.2⟩, principal_mono.2 fun s k => ⟨k.1, fun u => k.2 ?_⟩,
      principal_mono.2 fun s k => ⟨k.1, fun u => k.2 ?_⟩⟩) fun Q => principal_neBot_iff.2 (hD Q.1 Q.2) <;> simp [u]
  exact ⟨.of _, fun Q h => le_principal_iff.1 ((Ultrafilter.of_le _).trans
    (iInf_le (fun Q : {Q : MP τ F // Q ≠ 0} => 𝓟 {s | s ∈ D ∧ eval s Q.1 ≠ 0}) ⟨Q, h⟩))⟩

omit [Fintype σ] in
theorem perturbedForm_isHomogeneous {t : Fin r → MP σ F} {m : A → MP σ F} (ht : ∀ i, (t i).IsHomogeneous e) (hm : ∀ α, (m α).IsHomogeneous e) (s i) :
    (ts t m s i).IsHomogeneous e := (ht i).add (IsHomogeneous.sum _ _ _ fun α _ => (hm α).C_mul _)

theorem bertini_general_member [CharZero F] (hS : ∀ f ∈ S, ∃ e, f.IsHomogeneous e) (hI : Irr S) {x₀} (h0 : x₀ ∈ Zs S) (hs : Smt S r x₀) {h : MP σ F} {e'}
    (he : h.IsHomogeneous e') (hh : eval x₀ h ≠ 0) {t : Fin r → MP σ F} {m : A → MP σ F} (ht : ∀ i, (t i).IsHomogeneous e ∧ eval x₀ (t i) = 0)
    (hm : ∀ α, (m α).IsHomogeneous e) (b1 : ∀ x ≠ 0, (∀ α, eval x (m α) = 0) → ∃ c : F, x = c • x₀)
    (b2 : ∀ μ, x₀ ⬝ᵥ μ = 0 → ∃ c : A → F, ∑ α, c α • gd x₀ (m α) = μ) {D : Set (Fin r × A → F)}
    (hD : ∀ Q : MP (Fin r × A) F, Q ≠ 0 → ∃ s ∈ D, eval s Q ≠ 0) :
    ∃ s ∈ D, ∀ x ∈ Zs S, (∀ i, eval x (ts t m s i) = 0) → eval x h ≠ 0 ∧ (Smt S r x → Smt (S ∪ Set.range (ts t m s)) 0 x) := by
  haveI := zeroLocusVanishingIdeal_isPrime hI
  obtain ⟨U, hU⟩ := ultra hD
  have hU' := fun Q k => (hU Q k).mono fun s k => k.2
  have th := perturbedForm_isHomogeneous (fun i => (ht i).1) hm
  have zs : ∀ c ≠ (0 : F), ∀ x ∈ Zs S, c • x ∈ Zs S := fun c k x hx => ⟨smul_ne_zero k hx.1, fun f hf =>
    (hS f hf).elim fun e he => by rw [hsm he, hx.2 f hf, mul_zero]⟩
  have c0 : ∀ᶠ s in U, s ∈ D ∧ Smt (S ∪ Set.range (ts t m s)) 0 x₀ := by
    obtain ⟨g, g1, g2⟩ := exists_ind _ x₀ hs
    obtain ⟨w, hw⟩ := ind_dual g1
    let Δ : MP (Fin r × A) F := (of fun i j => C (gd x₀ (t i) ⬝ᵥ w j) + ∑ α, X (i, α) * C (gd x₀ (m α) ⬝ᵥ w j)).det
    have eΔ : ∀ s, eval s Δ = (of fun i j => gd x₀ (ts t m s i) ⬝ᵥ w j).det := fun s => by
      rw [RingHom.map_det]; congr 1; ext i j
      simp [gradient_linearFamily, sum_dotProduct]
    choose c hc using fun i => b2 (g i - gd x₀ (t i)) (by
      have := congrArg (eval x₀) (ht i).1.sum_X_mul_pderiv
      rw [dotProduct_sub, g2, zero_sub, neg_eq_zero]
      simpa [(ht i).2, gd, dotProduct] using this)
    refine (hU Δ fun k => ?_).mono fun s k => ⟨k.1, smoothAt_union_of_independent_gradients hs (ind_of_det (fun j => (hw j).1) (eΔ s ▸ k.2))⟩
    have := eΔ fun a => c a.1 a.2
    simp only [k, map_zero, gradient_linearFamily, hc, add_sub_cancel, fun j => (hw j).2] at this
    exact zero_ne_one (this.trans det_one)
  have c1 : ∀ α, ∀ᶠ s in U, ¬∃ x, x ∈ Zs S ∧ (∀ i, eval x (ts t m s i) = 0) ∧ eval x (m α) ≠ 0 ∧
      ¬Ind (Submodule.span F (gd x '' S)) fun i => gd x (ts t m s i) := fun α => Ultrafilter.eventually_not.2 fun k => by
    obtain ⟨x, hx⟩ := k.choice
    obtain ⟨⟨v, v1, v2⟩, -⟩ := core U hU' x α (hx.mono fun s k => k.2.1) (hx.mono fun s k => k.2.2.1)
    obtain ⟨S₀, s1, s2, s3⟩ := fin_tan S
    obtain ⟨s, k1, k2, k3⟩ := (hx.and (v2.and ((eventually_all_finite s2).2 fun f hf => eventually_all.2
      (v1 f (hx.mono fun s k => k.1.2 f (s1 hf)))))).exists
    exact k1.2.2.2 (ind_of_det (fun j => s3 _ k1.1 _ fun f hf => k3 f hf j) k2)
  have c2 : ∀ α b, ∀ᶠ s in U, ¬∃ x, x ∈ Zs S ∧ (∀ i, eval x (ts t m s i) = 0) ∧ eval x (m α) ≠ 0 ∧ x b = 1 ∧ eval x h = 0 :=
    fun α b => Ultrafilter.eventually_not.2 fun k => by
    obtain ⟨x, hx⟩ := k.choice
    obtain ⟨-, u, hu⟩ := core U hU' x α (hx.mono fun s k => k.2.1) (hx.mono fun s k => k.2.2.1)
    obtain ⟨d, d0, g, hg⟩ := E.alg_dvd (exists_relation_of_smoothAt hI h0 hs) (Fin.cons (X b) fun i => X (u i)) (f := h) fun k => hh (k x₀ h0)
    have ev : ∀ {ι : Type} (y : ι → F) (q : Fin (r + 1) → MP ι F), eval y (aeval q d) = eval (fun i => eval y (q i)) d := fun y q =>
      comp_aeval_apply q (aeval y) d
    refine mul_ne_zero (X_ne_zero 0) d0 (MvPolynomial.funext fun y => ?_)
    rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_left]
    intro y0
    have := congrArg (eval fun i => y i.succ / y 0) (hu (aeval (Fin.cons (C (y 0)) fun i => C (y 0) * X i) d) (hx.mono fun s k => by
      have := hg _ (zs _ y0 _ k.1)
      rw [map_add, map_mul, hsm he, k.2.2.2.2, mul_zero, mul_zero, zero_add, ev] at this
      rw [ev, ← this]
      congr 2
      exact _root_.funext (Fin.cases (by simp [k.2.2.2.1]) fun i => by simp)))
    rw [ev, map_zero] at this
    rw [← this]
    congr 2
    exact _root_.funext (Fin.cases (by simp) fun i => by simp [mul_div_cancel₀ _ y0])
  obtain ⟨s, ⟨k0, k1⟩, k2, k3⟩ := (c0.and ((eventually_all.2 c1).and (eventually_all.2 fun α => eventually_all.2 (c2 α)))).exists
  refine ⟨s, k0, fun x hx z => ?_⟩
  by_cases u : ∀ α, eval x (m α) = 0
  · obtain ⟨c, rfl⟩ := b1 x hx.1 u
    have c0 : c ≠ 0 := fun k => hx.1 (by rw [k, zero_smul])
    refine ⟨by rw [hsm he]; exact mul_ne_zero (pow_ne_zero _ c0) hh, fun _ => smoothPoint_smul_of_isHomogeneous ?_ c0 k1⟩
    rintro f (k | ⟨i, rfl⟩)
    exacts [hS f k, ⟨e, th s i⟩]
  · obtain ⟨α, u⟩ := not_forall.1 u
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hx.1
    refine ⟨fun k => k3 α b ⟨(x b)⁻¹ • x, zs _ (inv_ne_zero hb) x hx, fun i => by rw [hsm (th s i), z, mul_zero], ?_,
      inv_mul_cancel₀ hb, by rw [hsm he, k, mul_zero]⟩, fun k => smoothAt_union_of_independent_gradients k (by_contra fun v => k2 α ⟨x, hx, z, u, v⟩)⟩
    rw [hsm (hm α)]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hb)) u
end L
open L

theorem bertRow_of : BertRow := by
  classical
  intro p _ σ _ k S J r x₀ hJ hF hI _ hs h0 hk e he ε hε t hc ht
  obtain ⟨o, ho⟩ := Function.ne_iff.1 h0.1.1
  replace ho : x₀ o ≠ 0 := ho
  obtain ⟨h, hh, hx⟩ : ∃ h ∈ J, eval x₀ h ≠ 0 := by
    by_contra! u
    exact h0.2 ⟨h0.1.1, u⟩
  obtain ⟨e', he'⟩ := (hF h hh).1
  let m : σ × σ → MP σ ℂ_[p] := fun α => X α.2 ^ (e - 1) * (C (x₀ o) * X α.1 - C (x₀ α.1) * X o)
  have hm : ∀ α, (m α).IsHomogeneous e := fun α => by
    have := (isHomogeneous_X_pow (R := ℂ_[p]) α.2 (e - 1)).mul
      (((isHomogeneous_X _ α.1).C_mul (x₀ o)).sub ((isHomogeneous_X _ o).C_mul (x₀ α.1)))
    rwa [Nat.sub_add_cancel (by omega)] at this
  have mk : ∀ α d, (m α).coeff d ∈ k := fun α d => by
    rw [show m α = MvPolynomial.map k.subtype (X α.2 ^ (e - 1) * (C ⟨_, hk o⟩ * X α.1 - C ⟨_, hk α.1⟩ * X o)) by simp [m], coeff_map]
    exact Subtype.prop _
  let B : ℝ := ∑ α, ∑ d ∈ (m α).support, ‖(m α).coeff d‖
  have np : ‖(p : ℂ_[p])‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact Padic.norm_p_lt_one
  obtain ⟨N, hN⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) np).mul_const B).eventually
    (gt_mem_nhds (show 0 * B < ε by simpa using hε))).exists
  have p0 : (p : ℂ_[p]) ^ N ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  obtain ⟨s, s1, s2⟩ := bertini_general_member (fun f u => (hF f (hJ u)).1) hI h0.1 (hs _ h0) he' hx ht hm (fun x u v => by
      obtain ⟨b, hb⟩ := Function.ne_iff.1 u
      refine ⟨x o / x₀ o, _root_.funext fun a => ?_⟩
      have := v (a, b)
      simp only [m, map_mul, map_pow, map_sub, eval_X, eval_C] at this
      have := (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hb)
      rw [Pi.smul_apply, smul_eq_mul]; field_simp; linear_combination this)
    (fun μ u => by
      refine ⟨fun α => if α.2 = o then μ α.1 / (x₀ o ^ (e - 1) * x₀ o) else 0, _root_.funext fun i => ?_⟩
      have g : ∀ a, gd x₀ (m (a, o)) i = x₀ o ^ (e - 1) * ((if a = i then x₀ o else 0) - x₀ a * if o = i then 1 else 0) := fun a => by
        simp [gd, m, pderiv_X, Pi.single_apply, mul_comm, apply_ite (eval x₀)]
      have g' : ∀ a, μ a / (x₀ o ^ (e - 1) * x₀ o) * gd x₀ (m (a, o)) i =
          (if a = i then μ a else 0) - x₀ a * μ a * ((if o = i then 1 else 0) / x₀ o) := fun a => by
        rw [g]; split_ifs <;> field_simp <;> ring
      simp only [Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, g', Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [show ∑ a, x₀ a * μ a = 0 from u, zero_mul, sub_zero])
    (D := Set.univ.pi fun _ => Set.range fun n : ℕ => (n : ℂ_[p]) * p ^ N) fun Q u => by
      by_contra! v
      exact u (funext_set _ (fun _ => Set.infinite_range_of_injective fun a b w => Nat.cast_injective (mul_right_cancel₀ p0 w))
        fun x w => (v x w).trans (map_zero _).symm)
  choose n hn using fun a => s1 a trivial
  have th := perturbedForm_isHomogeneous (fun i => (ht i).1) hm s
  refine ⟨ts t m s, ?_, fun i => ⟨th i, by simp [ts, m, (ht i).2, mul_comm], fun d => lt_of_le_of_lt ?_ hN⟩, fun x u => ?_⟩
  · rintro _ ⟨i, rfl⟩
    refine ⟨⟨e, th i⟩, fun d => ?_⟩
    rw [show (ts t m s i).coeff d = (t i).coeff d + (∑ α, C (s (i, α)) * m α).coeff d by simp [ts]]
    simp only [coeff_sum, coeff_C_mul, ← hn]
    exact k.add_mem ((hc _ ⟨i, rfl⟩).2 d) (sum_mem fun α _ => mul_mem (mul_mem (natCast_mem k _) (pow_mem (natCast_mem k _) _)) (mk α d))
  · simp only [ts, add_sub_cancel_left, coeff_sum, coeff_C_mul, ← hn]
    rw [Finset.mul_sum]
    refine norm_sum_le_of_le _ fun α _ => ?_
    rw [norm_mul, norm_mul, norm_pow]
    refine mul_le_mul (mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one _ _)) ?_ (norm_nonneg _) (by positivity)
    by_cases v : d ∈ (m α).support
    · exact Finset.single_le_sum (f := fun d => ‖(m α).coeff d‖) (fun _ _ => norm_nonneg _) v
    · rw [notMem_support_iff.1 v, norm_zero]; positivity
  · have z : x ∈ Zs S := ⟨u.1, fun f v => u.2 f (.inl v)⟩
    obtain ⟨a, b⟩ := s2 x z fun i => u.2 _ (.inr ⟨i, rfl⟩)
    have : x ∉ Zs J := fun v => a (v.2 h hh)
    exact ⟨this, b (hs x ⟨z, this⟩)⟩

end MumfordTateTateForms.LG.LevelRing
