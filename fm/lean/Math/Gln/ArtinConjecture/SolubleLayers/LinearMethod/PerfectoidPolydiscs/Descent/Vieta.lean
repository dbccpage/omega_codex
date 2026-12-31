import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Descent.PolynomialMaps
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Descent.Roots
noncomputable section
open Filter Topology MvPolynomial
namespace ArtinSoluble.L.BerkovichSpaces.Desc
open AnalyticGerms₂ (val germs forms IsClosedGerm IsExactGerm Thick)
open Form (fn ofExt dX dFn d deg)
variable {p : ℕ} [Fact p.Prime] {I : Type} {n : ℕ} {ω η : Form ℂ_[p] (Fin n ⊕ I)} {k : ℤ} {l : Filter (Fin n ⊕ I → ℂ_[p])}
local notation "𝐪" => vietaMap ℂ_[p] I n
local notation "𝔖" => Equiv.Perm (Fin n)

def act (g : 𝔖) : Fin n ⊕ I → MvPolynomial (Fin n ⊕ I) ℂ_[p] := X ∘ Sum.map g id
theorem aeval_act (g : 𝔖) (a) : aeval (act g) (𝐪 a) = 𝐪 a := (aeval_perm_vietaMap X g a).trans (aeval_X_left_apply _)
theorem polyMap_polyMap_act (g : 𝔖) (w) : pm 𝐪 (pm (act g) w) = pm 𝐪 w := funext fun a => by rw [pm, eval_polyMap, aeval_act, pm]
theorem ps_act (g : 𝔖) : ps (act g) (ps 𝐪 ω) = ps 𝐪 ω := by simp only [ps_ps, aeval_act]

theorem roots_bdd (T : Thick l) (a) : ∃ B, ∀ᶠ w in l.comap (pm 𝐪), ‖w a‖ ≤ B := by
  choose B b using T.bdd
  obtain i | i := a
  swap; exact ⟨_, ((b (.inr i)).comap _).mono fun w h => by simpa [pm] using h⟩
  obtain ⟨M, one, le⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 fun j => eventually_ge_atTop (B (.inl j)))).exists
  refine ⟨M, ((eventually_all.2 fun j => b (.inl j)).comap _).mono fun w b => (le_total ‖w (.inl i)‖ 1).elim (·.trans one) fun h => ?_⟩
  have r : w (.inl i) ^ n + ∑ j, pm 𝐪 w (.inl j) * w (.inl i) ^ j.1 = 0 := by simpa [mon, pm, Polynomial.eval_finsetSum] using eval_monic_aeval_vieta_eq_zero ℂ_[p] w i
  have : ‖(∑ j, pm 𝐪 w (.inl j) * w (.inl i) ^ j.1) * w (.inl i)‖ ≤ M * ‖w (.inl i)‖ ^ n := by
    rw [Finset.sum_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
    rw [mul_assoc, ← pow_succ]
    exact norm_mul_le_of_le ((b j).trans (le j)) ((norm_pow ..).trans_le (pow_le_pow_right₀ h j.2))
  rw [eq_neg_of_add_eq_zero_right r, norm_mul, norm_neg, norm_pow, mul_comm] at this
  exact le_of_mul_le_mul_right this (by positivity)

theorem roots_mem (T : Thick l) (a) : (· a) ∈ germs (l.comap (pm 𝐪)) :=
  let ⟨_, b⟩ := roots_bdd T a; AnalyticGerms₂.mem_germs.2 ⟨_, b, AnalyticGerms₂.coord a fun _ h => h⟩

theorem thick_roots (T : Thick l) : Thick (l.comap (pm 𝐪)) := by
  refine ⟨roots_bdd T, fun M ⟨_, m, sub⟩ => ?_⟩
  obtain ⟨N, m, sub', s, δ, S⟩ := T.sat _ m
  let l' := l.comap (pm 𝐪) ×ˢ 𝓝 (0 : Fin n ⊕ I → ℂ_[p])
  have a (P) : l'.IsBoundedUnder (· ≤ ·) (norm ∘ fun u => eval u.1 P) := by
    obtain ⟨_, m, ⟨B, b⟩, -⟩ := AnalyticGerms₂.mem_germs.1 (polyCylinder_mem (roots_mem T) P)
    exact ⟨B, by simpa using (eventually_of_mem m b).prod_inl _⟩
  have b (P) : Tendsto (fun u => eval (u.1 + u.2) P - eval u.1 P) l' (𝓝 0) := by
    induction P using MvPolynomial.induction_on with
    | C c => simpa using tendsto_const_nhds
    | add _ _ a b => simpa [add_sub_add_comm] using a.add b
    | mul_X P i h =>
      have s : Tendsto (·.2 i) l' _ := tendsto_pi_nhds.1 tendsto_snd i
      have := ((h.zero_mul_isBoundedUnder_le (a (.X i))).add (s.zero_mul_isBoundedUnder_le (a P))).add (h.mul s)
      simp only [zero_mul, add_zero] at this
      exact this.congr fun u => by simp; ring
  obtain ⟨U, hU, V, hV, le⟩ := mem_prod_iff.1 (show ∀ᶠ u in l', u.1 + u.2 ∈ M by
    filter_upwards [tendsto_fst (preimage_mem_comap m), s.eventually_all.2 fun i _ => NormedAddGroup.tendsto_nhds_zero.1 (b (𝐪 i)) δ S.pos] with u m h
    exact sub (sub' (S.mem _ m _ h)))
  rw [nhds_pi, mem_pi'] at hV
  obtain ⟨s, W, hW, sub⟩ := hV
  obtain ⟨δ, pos, h⟩ := (s.eventually_all.2 fun i _ => eventually_ball_subset (hW i)).exists_gt
  refine ⟨{v | ∃ u ∈ U, ∀ i ∈ s, ‖v i - u i‖ < δ}, mem_of_superset hU fun u m => ⟨u, m, by simp [pos]⟩, fun v ⟨u, m, l⟩ => ?_, s, δ, pos,
    fun v ⟨u, m, l⟩ w k => ⟨u, m, fun i m => by simpa using ArtinSoluble.C.Rec.Ser.add_lt' (k i m) (l i m)⟩⟩
  simpa using @le (u, v - u) ⟨m, sub fun i m => h i m (mem_ball_zero_iff.2 (l i m))⟩

theorem trace_fn {F} (h : F ∈ germs (l.comap (pm 𝐪))) : ∃ G ∈ germs l, ∀ᶠ w in l.comap (pm 𝐪), G (pm 𝐪 w) = ∑ g : 𝔖, F (pm (act g) w) := by
  obtain ⟨_, ⟨N, m, le⟩, h⟩ := AnalyticGerms₂.mem_germs.1 h
  obtain ⟨⟨B, b⟩, h⟩ := AnalyticGerms₂.mono h le
  have key (ε) (pos : 0 < ε) : ∃ f ∈ AnalyticGerms₂.frac N, ∀ w, pm 𝐪 w ∈ N → ‖∑ g : 𝔖, F (pm (act g) w) - f (pm 𝐪 w)‖ ≤ ε := by
    obtain ⟨f, ⟨P, Q, a⟩, h⟩ := h ε pos
    have ev (g : 𝔖) (w) (P : MvPolynomial (Fin n ⊕ I) ℂ_[p]) : eval w (rename (Sum.map g id) P) = eval (pm (act g) w) P := by
      rw [eval_polyMap, act, rename_eq_aeval]
    obtain ⟨M, e⟩ := Finset.dvd_prod_of_mem (fun g : 𝔖 => rename (Sum.map g id) Q) (Finset.mem_univ 1)
    obtain ⟨Q', eQ⟩ := (AlgHom.mem_range _).1 <| of_symmetric (P := ∏ g : 𝔖, rename (Sum.map g id) Q) fun g =>
      (map_prod ..).trans (Fintype.prod_equiv (.mulLeft g) _ _ (by simp))
    obtain ⟨P', eP⟩ := (AlgHom.mem_range _).1 <| of_symmetric (P := ∑ g : 𝔖, rename (Sum.map g id) (P * M)) fun g =>
      (map_sum ..).trans (Fintype.sum_equiv (.mulLeft g) _ _ (by simp))
    have one (u) (m : u ∈ N) : 1 ≤ ‖eval u Q'‖ := by
      obtain ⟨w, rfl⟩ : ∃ w, pm 𝐪 w = u := (vietaMap_surjective ℂ_[p] u).imp fun _ => _root_.funext
      rw [eval_polyMap, eQ, map_prod, norm_prod]
      exact Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun g _ => by
        rw [ev]; exact (a _ (by rwa [Set.mem_preimage, polyMap_polyMap_act])).1
    refine ⟨fun u => eval u P' / eval u Q', ⟨P', Q', fun u m => ⟨one u m, rfl⟩⟩, fun w m => ?_⟩
    beta_reduce
    rw [eval_polyMap _ _ P', eP, map_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg pos.le fun g _ => ?_
    rw [← polyMap_polyMap_act g] at m ⊢
    have z := AnalyticGerms₂.ne_zero (one _ m)
    rw [eval_polyMap 𝐪, show aeval 𝐪 Q' = Q * M by simpa using eQ.trans e] at z ⊢
    rw [map_mul] at z
    rw [ev, map_mul, map_mul, mul_div_mul_right _ _ (right_ne_zero_of_mul z), ← (a _ m).2]
    exact h _ m
  choose s e using fun u => show ∃ w, pm 𝐪 w = u from (vietaMap_surjective ℂ_[p] u).imp fun _ => _root_.funext
  refine ⟨fun u => ∑ g : 𝔖, F (pm (act g) (s u)), AnalyticGerms₂.mem_germs.2 ⟨N, m, ⟨∑ _ : 𝔖, B, fun u m => norm_sum_le_of_le _ fun g _ => b _ ?_⟩, fun ε pos =>
    (key ε pos).imp fun f h => ⟨h.1, fun u => by simpa only [e] using h.2 (s u)⟩⟩, eventually_of_mem (preimage_mem_comap m) fun w m =>
    eq_of_forall_dist_le fun ε pos => ?_⟩
  · rwa [Set.mem_preimage, polyMap_polyMap_act, e]
  · obtain ⟨f, -, h⟩ := key ε pos
    rw [dist_eq_norm]
    exact AnalyticGerms₂.sub_le (h (s (pm 𝐪 w)) (by rwa [e])) (h w m) (by rw [e]; ring)

variable (p I) in
def diff (i : Fin n) : MvPolynomial (Fin n ⊕ I) ℂ_[p] := (mon fun j => 𝐪 (.inl j)).derivative.eval (X (.inl i))
theorem aeval_diff {A : Type} [CommRing A] [Algebra ℂ_[p] A] (w : Fin n ⊕ I → A) (i) :
    aeval w (diff p I i) = (mon fun j => aeval w (𝐪 (.inl j))).derivative.eval (w (.inl i)) := by
  simp [diff, mon, Polynomial.eval_finsetSum, Polynomial.derivative_X_pow, -map_aeval]

theorem val_dX_root_eq_sum {w} {i : Fin n} (h : eval w (diff p I i) ≠ 0) :
    val w (dX (.inl i)) = -(eval w (diff p I i))⁻¹ • ∑ j : Fin n, w (.inl i) ^ j.1 • val w (ps 𝐪 (dX (.inl j))) := by
  obtain ⟨δ, e⟩ : ∃ δ : _ →ₗ[ℂ_[p]] _, ∀ P, val w (dFn (pc P)) = δ P := ⟨(val w).toLinearMap ∘ₗ dFn ∘ₗ pc.toLinearMap, fun _ => rfl⟩
  have mul (P Q) : δ (P * Q) = eval w Q • δ P + eval w P • δ Q := by simp [← e, Form.dFn_mul, Algebra.smul_def, Algebra.commutes]
  have pow (P) (m : ℕ) : δ (P ^ m) = (m * eval w P ^ (m - 1)) • δ P := by
    induction m with
    | zero => simp [← e]
    | succ m ih => rw [pow_succ, mul, ih]; cases m <;> simp; module
  have r : eval w (diff p I i) • δ (X (.inl i)) + ∑ j : Fin n, w (.inl i) ^ j.1 • δ (𝐪 (.inl j)) = 0 := by
    rw [← map_zero δ, ← eval_monic_aeval_vieta_eq_zero ℂ_[p] X i]
    simp [diff, mon, Polynomial.eval_finsetSum, Polynomial.derivative_X_pow, mul, pow, Finset.sum_add_distrib, add_smul, Finset.sum_smul, mul_smul]
    abel
  simp only [polySubst_dX, e, eq_neg_of_add_eq_zero_right r]
  simp [h, ← e]

theorem val_inj {w} (h : ∀ i : Fin n, eval w (diff p I i) ≠ 0) (e : val w (ps 𝐪 ω) = val w (ps 𝐪 η)) : val (pm 𝐪 w) ω = val (pm 𝐪 w) η := by
  have inj : Function.Injective fun i => w (.inl i) := fun i j (e : w _ = w _) => by_contra fun ne => h j <| (aeval_diff w j).trans <| by
    rw [monic_aeval_vieta_eq_nodal, Lagrange.eval_nodal_derivative_eval_node_eq (v := fun i => w (.inl i)) (Finset.mem_univ j), ← e]
    exact Lagrange.eval_nodal_at_node (v := fun i => w (.inl i)) (by simpa)
  obtain ⟨g, a, b⟩ : ∃ g : Ext ℂ_[p] (Fin n ⊕ I) →ₐ[ℂ_[p]] _, (∀ i, g (val w (dX (.inl i))) =
      -(eval w (diff p I i))⁻¹ • ∑ j : Fin n, w (.inl i) ^ j.1 • val w (dX (.inl j))) ∧ ∀ i, g (val w (dX (.inr i))) = val w (dX (.inr i)) :=
    ⟨ExteriorAlgebra.map (Finsupp.linearCombination _ (Sum.elim (fun i => -(eval w (diff p I i))⁻¹ • ∑ j : Fin n, w (.inl i) ^ j.1 • .single (.inl j) 1)
      fun i => .single (.inr i) 1)), by simp [dX, -Finsupp.smul_single]⟩
  have key : ∀ a, g (val w (ps 𝐪 (dX a))) = val w (dX a) := by
    refine Sum.forall.2 ⟨fun j => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ_[p] _).1 fun c => ?_), by simp [polySubst_dX, b]⟩
    refine congrFun (Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero inj (v := fun j => c (g (val w (ps 𝐪 (dX (.inl j)))) - val w (dX (.inl j)))) fun i => ?_) j
    have := congrArg c (a i)
    rw [val_dX_root_eq_sum (h i)] at this
    simpa [h i, mul_sub, sub_eq_zero] using this
  have : ∀ x, g (val w (ps 𝐪 (ofExt x))) = x := AlgHom.congr_fun (show g.comp ((val w).comp ((ps 𝐪).comp ofExt)) = .id _ _ by ext a; exact (key a).trans (AnalyticGerms₂.val_ofExt ..))
  rw [← this (val _ ω), ← val_ps, e, val_ps, this]

def sym : Module.End ℂ_[p] (Form ℂ_[p] (Fin n ⊕ I)) := ∑ g : 𝔖, (ps (act g)).toLinearMap
theorem sym_apply : sym ω = ∑ g : 𝔖, ps (act g) ω := LinearMap.sum_apply ..
theorem sym_congr (h : ∀ᶠ w in l.comap (pm 𝐪), val w ω = val w η) : ∀ᶠ w in l.comap (pm 𝐪), val w (sym ω) = val w (sym η) :=
  ((eventually_comap.1 h).comap _).mono fun w h => by simp only [sym_apply, map_sum, fun g => ps_congr _ (h _ (polyMap_polyMap_act g w))]

variable (T : Thick l) (sep : ∀ i : Fin n, ∃ c > 0, ∀ᶠ w in l.comap (pm (vietaMap ℂ_[p] I n)), c ≤ ‖eval w (diff p I i)‖)
include sep in
theorem eq_of_ps (h : ∀ᶠ w in l.comap (pm 𝐪), val w (ps 𝐪 ω) = val w (ps 𝐪 η)) : ∀ᶠ u in l, val u ω = val u η := by
  choose c pos sep using sep
  refine (eventually_comap.1 ((eventually_all.2 sep).and h)).mono fun u h => ?_
  obtain ⟨w, rfl⟩ : ∃ w, pm 𝐪 w = u := (vietaMap_surjective ℂ_[p] u).imp fun _ => _root_.funext
  exact val_inj (fun i => norm_pos_iff.1 ((pos i).trans_le ((h w rfl).1 i))) (h w rfl).2

include T
theorem d_congr (h : ∀ᶠ w in l.comap (pm 𝐪), val w ω = val w η) : ∀ᶠ w in l.comap (pm 𝐪), val w (d ω) = val w (d η) := by
  obtain ⟨N, m, le, s, δ, S⟩ := T.sat _ (eventually_comap.1 h)
  refine eventually_of_mem (preimage_mem_comap m) fun w m => ?_
  have : ∀ᶠ v in 𝓝 w, val v (ω - η) = 0 := by
    filter_upwards [s.eventually_all.2 fun i _ => ((continuous_eval (𝐪 i)).tendsto w).eventually (eventually_norm_sub_lt _ S.pos)] with v a
    rw [map_sub, le (S.mem _ m (pm 𝐪 v) a) v rfl, sub_self]
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  refine AnalyticGerms₂.form_ind (fun F => ∀ᶠ v in 𝓝 w, F v = 0) (ω - η) (AnalyticGerms₂.null_iff.1 this) (fun F e z => ?_) (by simp +contextual)
  have this (i) : CylinderFunction.pd i F w = 0 := by
    let _ := Classical.decEq (Fin n ⊕ I)
    exact (CylinderFunction.hasDerivAt_partialDeriv i F w).unique ((hasDerivAt_const _ 0).congr_of_eventuallyEq
      ((Continuous.tendsto' (f := Function.update w i) (by fun_prop) _ _ (Function.update_eq_self ..)).eventually z))
  obtain ⟨t, h⟩ := (AnalyticGerms₂.dFn_ev F).exists
  simp [AnalyticGerms₂.d_gen, h, this]

include sep
theorem trace (dg : ω ∈ deg k) (an : ω ∈ forms (germs (l.comap (pm 𝐪)))) :
    ∃ η ∈ deg k, η ∈ forms (germs l) ∧ ∀ᶠ w in l.comap (pm 𝐪), val w (ps 𝐪 η) = val w (sym ω) := by
  let M : Submodule ℂ_[p] (Form ℂ_[p] (Fin n ⊕ I)) :=
    { carrier := {ω | ∃ η ∈ deg k, η ∈ forms (germs l) ∧ ∀ᶠ w in l.comap (pm 𝐪), val w (ps 𝐪 η) = val w (sym ω)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨_, a, b, c⟩ ⟨_, a', b', c'⟩ => ⟨_, add_mem a a', add_mem b b', (c.and c').mono fun _ h => by simp [h]⟩
      smul_mem' := fun c _ ⟨η, a, b, e⟩ => ⟨c • η, Submodule.smul_mem _ _ a, Subalgebra.smul_mem _ b _, e.mono fun _ e => by simp [e]⟩ }
  suffices ∀ (s : List (Fin n ⊕ I)) (F : CylinderFunction ℂ_[p] _), ⇑F ∈ germs (l.comap (pm 𝐪)) → ∀ η ∈ deg (k - s.length), η ∈ forms (germs l) →
      fn F * ps 𝐪 η * (s.map dX).prod ∈ M from
    deg_le M dg an fun F m s e => by simpa using this s F m 1 (by simpa [e] using Form.fn_deg (1 : CylinderFunction ℂ_[p] (Fin n ⊕ I))) (one_mem _)
  intro s
  induction s with
  | nil =>
    intro F m η dg an
    obtain ⟨G, m, e⟩ := trace_fn m
    obtain ⟨G', e'⟩ := T.exists_cylinderFunction_of_mem_germs m
    refine ⟨fn G' * η, by simpa using Form.deg_mul (Form.fn_deg G') dg, mul_mem (fn_mem (AnalyticGerms₂.germs_congr m e')) an, ?_⟩
    filter_upwards [e, Eventually.comap e' _] with w e e'
    simp [sym_apply, ps_act, val_ps_fn, ← e', e, Finset.sum_mul]
  | cons a s ih =>
    intro F m η dg an
    replace ih (F m a) := ih F m (η * dX a) (by convert Form.deg_mul dg (Form.dX_mem_deg_one a) using 2; simp; ring) (mul_mem an (dX_mem_forms a))
    obtain i | i := a
    swap; simpa [polySubst_dX, mul_assoc] using ih F m (.inr i)
    obtain ⟨c, pos, le⟩ := sep i
    have v := AnalyticGerms₂.germs_inv (polyCylinder_mem (roots_mem T) (diff p I i)) pos (by simpa only [polyCylinder_apply] using le)
    obtain ⟨G, e⟩ := (thick_roots T).exists_cylinderFunction_of_mem_germs v
    have mem (j : ℕ) : ⇑(F * -G * (CylinderFunction.X (.inl i) : CylinderFunction ℂ_[p] (Fin n ⊕ I)) ^ j) ∈ germs (l.comap (pm 𝐪)) :=
      AnalyticGerms₂.germs_congr (mul_mem (mul_mem m (neg_mem v)) (pow_mem (roots_mem T (.inl i)) j)) (e.mono fun _ e => by simp [← e])
    obtain ⟨θ, a, b, h⟩ := M.sum_mem (t := .univ) fun (j : Fin n) _ => ih _ (mem j) (.inl j)
    refine ⟨θ, a, b, (h.and (sym_congr ?_)).mono fun _ h => h.1.trans h.2⟩
    filter_upwards [e, le] with w e le
    simp only [map_sum, List.map_cons, List.prod_cons, map_mul (val w), map_mul (ps _), AnalyticGerms₂.val_fn, ← Algebra.smul_def]
    rw [val_dX_root_eq_sum (norm_pos_iff.1 (pos.trans_le le))]
    simp [← e, Finset.smul_sum, Finset.mul_sum, Finset.sum_mul, smul_smul, mul_assoc]
    exact Finset.sum_congr rfl fun _ _ => by congr 1; ring
end ArtinSoluble.L.BerkovichSpaces.Desc
