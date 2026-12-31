import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Basic
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Evaluation.Stalk

open Matrix Filter Topology
namespace ArtinSoluble.C.Zeta.EisensteinKronecker
open Z.K
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n : Type} [Fintype n] [DecidableEq n]
  {d : ℕ}

variable (X n d) in
theorem prim_spec : ∀ᶠ c in atTop, ∀ N (v : Module.Basis (Fin d) ℂ _) (y : n → k), IsFrame X N v c y → ∀ F ∈ stalk X N y [],
    ‖prim v X.ι F‖ ≤ 1 ∧ (∀ g, IsAut X g → IsDiag v (X.gl g) → prim v X.ι (Fn.pull (X.gl g) F) = prim v X.ι F) := by
  filter_upwards [Evaluation₆.small X n d] with c sm N v y fr F m
  obtain ⟨G, an, rfl⟩ := Evaluation₆.stalk_nil m
  obtain ⟨b, l⟩ := (sm fr).prim fr.unit an m
  refine ⟨le_of_tendsto' (l 0).norm fun _ => b.norm_taylorCoeff_le₂ fr.unit _, fun g a e => ?_⟩
  have u (σ) := (Evaluation₆.eig_unit a (e σ)).1
  obtain ⟨τ, hτ⟩ := Evaluation₆.exists_sc fun σ => Evaluation₆.ne_of_one (u σ)
  rw [CechFormalProperties.pull_coe]
  refine Evaluation₆.prim_eq (analyticAt_const.fun_mul (CechFormalProperties.analytic_pull (by simpa))) fun a => ?_
  rw [← CechFormalProperties.pull_coe, Evaluation₆.laurent_pull_eq_prod_mul e hτ (Evaluation₆.laurent_germ_of_analyticAt an).1, hτ.lam (s := []) (fun σ => Evaluation₆.ne_of_one (u σ))
    ⟨_, 0, (Evaluation₆.laurent_germ_of_analyticAt an).2.trans Evaluation₆.frac_zero.symm, by simp⟩, Evaluation₆.lam_coe an, ← one_mul (prim _ _ _)]
  simp only [Pi.mul_apply, Evaluation₆.chi_wt]
  exact (Rec.LF.tendsto_pow_factorial (by simp [u])).mul (l a)

variable (X n d) in
theorem norm_jet_sub_prim : ∀ᶠ c in atTop, ∀ N (v : Module.Basis (Fin d) ℂ _) (y : n → k), IsFrame X N v c y →
    ∀ G : (n × X.Φ → ℂ) → ℂ, AnalyticAt ℂ G 0 → ↑G ∈ stalk X N y [] →
    ∀ (w : ℕ) (δ : ℝ), 0 < w → ‖(w : ℂ_[p])‖ ≤ δ →
      (∀ σ, ‖(∑ a : n × X.Φ, X.Ω a.2 * X.ι (Z.K.emb X.Φ y a * v σ a)) ^ w - 1‖ ≤ δ) →
      ‖X.ι (jet v (w - 1) G) - prim v X.ι G‖ ≤ δ := by
  filter_upwards [Evaluation₆.small X n d] with c sm N v y fr G an m w δ w0 h1 h2
  obtain ⟨b, l⟩ := (sm fr).prim fr.unit an m
  rw [Evaluation₆.jet_eq an, ← mul_one δ]
  refine le_of_tendsto ((l 0).const_sub _).norm (eventually_atTop.2 ⟨w, fun j le => b.kummer fr.unit h1 h2 fun σ =>
    .add_right_cancel' 1 (.trans ?_ (Evaluation₆.wt_mod w0 le 0 σ).symm)⟩)
  simp [Nat.sub_add_cancel w0, Nat.ModEq]

theorem prim_stair (o : Fin d ≃ n × X.Φ) : ∃ s : ℤˣ, ∀ᶠ c in atTop, ∀ N (v : Module.Basis (Fin d) ℂ _) (y : n → k),
    IsFrame X N v c y → ∀ g : Fin d → GL n k, (∀ i, IsAut X (g i) ∧ IsDiag v (X.gl (g i)) ∧ Dvd X N (y ᵥ* (g i).val - y)) →
    ∀ e φ, IsKoszulStaircase dC (fun i b => act (g i) b - b) ⊥ (fun r => rat (loc X N y r)) (List.finRange d) e → HasPoles o (e []) φ →
      X.ι (basisDeterminant o v) * prim v X.ι (atNil (e (List.finRange d))) =
        (s : ℤ) * X.ι (φ 0) * (Matrix.of fun i σ => P.padicLogarithm (X.ι (eig v (X.gl (g i)) σ))).det := by
  refine ⟨(Fin.revPerm (n := d)).sign, (Evaluation₆.small X n d).mono fun _ sm N v y fr g hg e φ st ⟨c₀, e₀, S, hS, pole⟩ => ?_⟩
  replace sm := sm fr
  have u (i σ) := Evaluation₆.eig_unit (hg i).1 ((hg i).2.1 σ)
  choose τ hτ using fun i => Evaluation₆.exists_sc fun σ => Evaluation₆.ne_of_one (u i σ).1
  have (J : List (Fin d)) (h : J.Sublist (.finRange d)) : ∃ (c : List (ChartCandidate (n × X.Φ)) → Fn (n × X.Φ)) (M : ℕ), e J = .ofFun c ∧ M ≠ 0 ∧
      (∀ s, M • c s ∈ stalk X N y s) ∧ ∀ s, d < s.length → c s = 0 := by
    obtain ⟨M, M0, c, m, q⟩ := (st J h).1
    have ne : (M : ℂ) ≠ 0 := by simpa
    refine ⟨(M : ℂ)⁻¹ • c, M, ?_, M0, fun s => ?_, fun s l => ?_⟩
    · rw [Germ.coe_smul, eq_inv_smul_iff₀ ne, Nat.cast_smul_eq_nsmul]; exact q.symm
    all_goals replace m := (AddSubgroup.mem_pi _).1 m s trivial
    · rw [Pi.smul_apply, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ ne]
      split_ifs at m
      exacts [m, bot_le (a := stalk X N y s) m]
    · rw [List.length_finRange, if_neg (by omega)] at m
      rw [Pi.smul_apply, AddSubgroup.mem_bot.1 m, smul_zero]
  choose! c M ec M0 mem zero using this
  have eq (J : List (Fin d)) (h : J.Sublist (.finRange d)) : ∀ᶠ s in far X n N,
      cob (c J) s = Evaluation₆.alt (fun i t => Fn.pull (X.gl (g i)) (c t (s.map (ChartCandidate.pull (X.gl (g i)⁻¹)))) - c t s) J := by
    have := sub_eq_zero.1 (st J h).2
    rw [ec J h, cechDifferential_coe, Evaluation₆.kos_eq, Evaluation₆.alt_congr (F' := fun i t => Germ.coeAddHom _ fun s : List (ChartCandidate (n × X.Φ)) =>
      Fn.pull (X.gl (g i)) (c t (s.map (ChartCandidate.pull (X.gl (g i)⁻¹)))) - c t s) fun i t l _ => by rw [ec t (l.trans h), act_coe _ (hg i).1]; rfl,
      ← Evaluation₆.map_alt] at this
    exact (Germ.coe_eq.1 this).mono fun s q => q.trans (Evaluation₆.map_alt (Pi.evalAddMonoidHom (fun _ => Fn (n × X.Φ)) s))
  obtain ⟨D, D0, hD⟩ := far_basis.eventually_iff.1 ((Germ.coe_eq.1 (e₀.trans (ec [] (by simp)))).and
    ((List.finRange d).sublists.finite_toSet.eventually_all.2 fun J m => eq J (List.mem_sublists.1 m)))
  let Γ := {a : (ChartCandidate (n × X.Φ) → ChartCandidate (n × X.Φ)) × (Fin d → ℂ_[p]) // Tendsto a.1 (chartsAvoidingLatticeFilter X n N) (chartsAvoidingLatticeFilter X n N) ∧ (∀ σ, ‖a.2 σ‖ = 1) ∧
    ∀ U f, Evaluation₆.Eqn X N v U f → Evaluation₆.Eqn X N v (a.1 U) (f.rescale a.2)}
  let one : Γ := ⟨(id, 1), tendsto_id, by simp, fun _ _ h => by simpa⟩
  have t (i) := CechFormalProperties.tendsto_aut (N := N) (CechFormalProperties.aut_inv (hg i).1)
  let γ (i) (a : Γ) : Γ := ⟨(ChartCandidate.pull (X.gl (g i)⁻¹) ∘ a.1.1, a.1.2 * fun σ => X.ι (eig v (X.gl (g i)) σ)⁻¹),
    (CechFormalProperties.tendsto_chartsAvoidingLatticeFilter (t i)).comp a.2.1, fun σ => by simp [a.2.2.1, (u i σ).1], fun U f h => by
      rw [← MvPowerSeries.rescale_rescale]; exact (a.2.2.2 U f h).pull (t i) fun σ => (u i σ).2⟩
  have comm (i j a) : γ i (γ j a) = γ j (γ i a) := by
    have : X.gl (g j)⁻¹ * X.gl (g i)⁻¹ = X.gl (g i)⁻¹ * X.gl (g j)⁻¹ := Units.ext <| toLin'.injective <| v.ext fun σ => by
      simp only [toLin'_apply, Units.val_mul, ← mulVec_mulVec, (u _ σ).2, mulVec_smul]; exact smul_comm ..
    exact Subtype.ext (Prod.ext (by simp only [γ, ← Function.comp_assoc, ← CechFormalProperties.chartCandidate_pull_mul, this]) (mul_right_comm ..))
  obtain ⟨U, f, hU, eqn, rad⟩ := sm.exists_charts (.and hS ((Evaluation₆.words_finite γ one d).eventually_all.2 fun a _ =>
    a.2.1.eventually_mem (CechFormalProperties.chartsAvoidingLatticeFilter_basis.mem_of_mem D0)))
  let ch (x : Γ × Fin d) := x.1.1.1 (U x.2)
  have eqn' (x : Γ × Fin d) : Evaluation₆.Eqn X N v (ch x) _ := x.1.2.2.2 _ _ (eqn x.2)
  obtain ⟨A, hA, pole⟩ := Evaluation₆.pole_of (v := v) (ι := X.ι) (f := f) (map_zero (Z.K.emb X.Φ (n := n)) ▸ pole 0) (fun j => (hU j).1)
    (fun j => CechFormalProperties.ok_of_isChart (eqn j).1) fun j => (eqn j).2.elim fun _ h => h.2.dvd.trans ((Evaluation₆.orig_unit h.1).mul_left_dvd.2 dvd_rfl)
  have lim := Evaluation₆.formal γ one comm fr.unit (fun i σ => Evaluation₆.ne_of_one (u i σ).1) (fun i σ => Evaluation₆.hasLog (u i σ).1) hτ (·.1.2) (·.2.2.1) rfl
    (fun i a => funext fun σ => by simp only [γ, Pi.mul_apply, map_inv₀]; exact inv_mul_cancel_right₀ (Evaluation₆.ne_of_one (u i σ).1) _)
    rad (fun J s => Evaluation₆.laurentExpansion₂ v X.ι (c J (s.map ch))) (fun J h s l => by rw [zero J h _ (by simpa), map_zero]) (fun J h s => ?_)
    (fun J h s w => ?_) (r := X.ι (φ 0)) (A := A) ?_
  · obtain ⟨G, an, q⟩ := Evaluation₆.stalk_nil (mem _ (.refl _) [])
    have := Evaluation₆.prim_eq (v := v) (ι := X.ι) an fun a => ((lim a).nsmul (M (.finRange d))).congr fun _ => by rw [← q, map_nsmul, map_nsmul]; rfl
    rw [← q, map_nsmul, smul_right_inj (M0 _ (.refl _))] at this
    rw [ec _ (.refl _), atNil_coe, this, ← mul_assoc, mul_left_comm, mul_left_comm (X.ι (basisDeterminant o v)), hA, mul_one]
  · obtain ⟨-, m, w, a, b⟩ := Evaluation₆.laurent_of_mem_stalk eqn' s (mem J h _)
    refine eventually_atTop.2 ⟨m, Nat.le_induction ⟨(M J : ℂ_[p])⁻¹ • w, Submodule.smul_mem _ _ ⟨1, sm a⟩, ?_⟩
      fun m _ ⟨w, a, b⟩ => ⟨_ * w, ?_, by rw [pow_succ', mul_assoc, b, _root_.map_mul]⟩⟩
    · rw [Evaluation₆.up_smul, ← b, map_nsmul, map_inv₀, map_natCast, nsmul_eq_mul, mul_left_comm, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 (M0 J h))]
    · refine s.rec (by simpa using a) fun x s ih => ?_
      rw [List.map_cons, List.prod_cons, mul_assoc]; exact Evaluation₆.mul_mem_exponentialSeriesSpace ((eqn' x).mem sm) ih
  · rw [← map_cob, ← cob_map, (hD (x := s.map ch) (List.forall_mem_map.2 fun x m => (hU x.2).2 _ (w x m))).2 J (List.mem_sublists.2 h), Evaluation₆.map_alt]
    refine Evaluation₆.alt_congr fun i t l _ => ?_
    have := (Evaluation₆.laurentExpansion_smul (Evaluation₆.laurent_of_mem_stalk eqn' (s.map (Prod.map (γ i) id)) (mem t (l.trans h) _)).1 (M t : ℂ)⁻¹).1
    rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (M0 t (l.trans h)))] at this
    rw [map_sub, ← Evaluation₆.laurent_pull_eq_prod_mul (hg i).2.1 (hτ i) this, List.map_map, List.map_map]; rfl
  · convert pole using 3 with s
    rw [List.map_map]
    exact (hD (x := s.map U) (List.forall_mem_map.2 fun j _ => (hU j).2 one (Evaluation₆.words_mono γ one d.zero_le rfl))).1.symm

end ArtinSoluble.C.Zeta.EisensteinKronecker
