import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.Steps

open NumberField Filter RamanujanSelberg Complex
open GeneralLinearForms.SatakeSystemBackground (Sys qs)
open GeneralLinearForms.LanglandsGroupStatements (IsWeaklyAutomorphic)
open GeneralLinearForms.Local (Has lr LocalRootRules)
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)
open scoped Classical

namespace GeneralLinearForms.MainStatements₂.Sum
variable {K : Type} [Field K] [NumberField K]

theorem members {α : Type} (S : Multiset α) : Finset.univ.val.map S.toList.get = S := by
  rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]

theorem members_map {β : Type} (P : Isobaric K) (g : CuspidalRep K → β) :
    Finset.univ.val.map (fun i => g ((P.map fun π => (π, (0 : ℝ))).toList.get i).1) = P.map g := by
  have := congrArg (Multiset.map fun y => g y.1) (members (P.map fun π => (π, (0 : ℝ))))
  simpa only [Multiset.map_map, Function.comp_def] using this

theorem roots_zero (P : Isobaric K) : Shifted.roots (P.map fun π => (π, (0 : ℝ))) = P.roots := by
  funext v; simp [Shifted.roots, Isobaric.roots, Multiset.bind_map]

theorem unitary (P : Isobaric K) : P.toIsobaricSumUnshifted.Unitary := fun i => by
  obtain ⟨π, -, e⟩ := Multiset.mem_map.1 (Multiset.mem_toList.1 (List.get_mem (P.map fun π => (π, (0 : ℝ))).toList i))
  exact (congrArg Prod.snd e).symm

theorem roots_single (π : CuspidalRep K) : Isobaric.roots {π} = π.roots := by
  funext v; simp [Isobaric.roots]

theorem roots_add (P Q : Isobaric K) : Isobaric.roots (P + Q) = P.roots + Q.roots := by
  funext v; simp [Isobaric.roots]

theorem qs_neg_mul_I_eq_wave_log (v : Pl K) (u : ℝ) : qs v (-(u * I)) = expImaginaryMul₂ u (Real.log (q v)) := by
  have h : 0 < q v := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot))
  rw [qs, expImaginaryMul₂, neg_neg, cpow_def_of_ne_zero (by exact_mod_cast h.ne'), ← ofReal_log h.le]
  congr 1; push_cast; ring

section
variable (lv : CuspidalRepLevelProperties K) (sh : ShiftedIsobaricProperties K)
include sh

theorem unique (P Q : Isobaric K) (h : P.roots =ᶠ[cofinite] Q.roots) : P = Q :=
  Multiset.map_injective (fun _ _ e => congrArg Prod.fst e) (sh.unique _ _ (by rwa [roots_zero, roots_zero]))

theorem size (P : Isobaric K) : P.toIsobaricSumUnshifted.r = P.card ∧ P.toIsobaricSumUnshifted.rank = P.rank := by
  simpa [Isobaric.toIsobaricSumUnshifted, Isobaric.rank] using sh.size (P.map fun π => (π, (0 : ℝ)))

theorem sat (P : Isobaric K) (v a) : P.toIsobaricSumUnshifted.HasIsobaricSatakeParameters v a ↔ Satake P v a := by
  rw [Isobaric.toIsobaricSumUnshifted, sh.sat, roots_zero]
  simp [Satake, Isobaric.conductor, Multiset.sum_eq_zero_iff]

theorem of_has {Y : RealIsobaricSum K} {γ} (h : Has Y γ) : ∃ P : Isobaric K, P.roots =ᶠ[cofinite] γ ∧ Y.r = P.card ∧ Y.rank = P.rank ∧ ∀ v a, Y.HasIsobaricSatakeParameters v a → Satake P v a := by
  obtain ⟨S, z, c, r, s, -⟩ := sh.ex Y (h.2.mono fun _ h => ⟨_, h⟩)
  obtain ⟨P, rfl⟩ : ∃ P : Isobaric K, S = P.map fun π => (π, (0 : ℝ)) :=
    ⟨S.map Prod.fst, by rw [Multiset.map_map]; exact (Multiset.map_id S).symm.trans (Multiset.map_congr rfl fun y hy => Prod.ext rfl (z h.1 y hy))⟩
  have s' v a (k : Y.HasIsobaricSatakeParameters v a) := (sat sh P v a).1 (s v a k)
  exact ⟨P, h.2.mono fun v k => (s' v _ k).2, by simpa using c.symm, r.symm.trans (size sh P).2, s'⟩

include lv
omit sh in
theorem unramified (P : Isobaric K) : ∀ᶠ v in cofinite, P.conductor v = 0 := by
  induction P using Multiset.induction_on with
  | empty => simp [Isobaric.conductor]
  | cons π P ih => filter_upwards [ih, (lv.invariants π).unramified] with v a b; simpa [Isobaric.conductor, b.1] using a

theorem has (P : Isobaric K) {γ} (e : P.roots =ᶠ[cofinite] γ) : Has P.toIsobaricSumUnshifted γ :=
  ⟨unitary P, ((unramified lv P).and e).mono fun v h => (sat sh P v _).2 h⟩

omit sh in
theorem of_form (π : CuspidalRep K) (γ : Sys K) : (∀ᶠ v in cofinite, Sat v π.form.φ (γ v)) ↔ π.roots =ᶠ[cofinite] γ :=
  eventually_congr ((lv.invariants π).unramified.mono fun v h => (lv.sat π v _).trans (and_iff_right h.1))

theorem cuspidal_iff_exists_cuspidalRep (γ : Sys K) : Cuspidal.IsCuspidalSystem γ ↔ ∃ π : CuspidalRep K, π.roots =ᶠ[cofinite] γ := by
  refine ⟨fun ⟨f, h⟩ => ?_, fun ⟨π, h⟩ => ⟨π.form, (of_form lv π γ).2 h⟩⟩
  obtain ⟨P, e, c, -⟩ := of_has sh (Y := ⟨1, fun _ => f, fun _ => 0⟩) (γ := γ) ⟨fun _ => rfl, h.mono fun v k => ⟨fun _ => γ v, fun _ => k, by simp⟩⟩
  obtain ⟨π, rfl⟩ := Multiset.card_eq_one.1 c.symm
  exact ⟨π, roots_single π ▸ e⟩
end

theorem core (fo : FormProperties K) (fa : FactorProperties K) (lv : CuspidalRepLevelProperties K) (sh : ShiftedIsobaricProperties K) (api : LocalRootRules K) (po : MainTheorems₃.PolesOfSums K) : IsobaricSumProperties K := by
  have wa (P : Isobaric K) : IsWeaklyAutomorphic P.roots := (api.sat _ _ (has lv sh P .rfl)).1
  have ex (γ : Sys K) (w : IsWeaklyAutomorphic γ) : ∃ P : Isobaric K, P.roots =ᶠ[cofinite] γ := (of_has sh (api.full γ w).choose_spec.1).imp fun _ h => h.1
  refine ⟨fun P => ⟨has lv sh P .rfl, wa P, P.toIsobaricSumUnshifted, (has lv sh P .rfl).2, fun τ => (sh.inf _ τ _).2 ?_⟩, sat sh, fun P v => ⟨?_, ?_⟩,
    fun γ w => Classical.epsilon_spec (ex γ w), fun P Y γ h e => ?_, fun P γ e => ⟨?_, fun α => ⟨?_, ?_⟩⟩, fun P γ l T e w u => ?_,
    fun n h => (MultOne.multiplicityOne K n h).1, fun f => ?_, fun π μ hμ φ hφ => ?_, lv.invariants, unique sh⟩
  · simp [Isobaric.exponents, Multiset.bind_map]
  · refine (congrArg Multiset.sum (members_map P fun π => (EpsilonFactors₂.epsilonExponentAndRootNumber v π.form).1)).trans ?_
    simp [lv.data, Isobaric.conductor]
  · refine (congrArg Multiset.prod (members_map P fun π => (EpsilonFactors₂.epsilonExponentAndRootNumber v π.form).2)).trans ?_
    simp [lv.data, Isobaric.rootNumber]
  · obtain ⟨Q, e', c, r, s⟩ := of_has sh h
    obtain rfl := unique sh P Q (e.trans e'.symm)
    refine ⟨c, r, funext fun v => ((GodementJacquetLocalFactors.free K).2.sum _ γ v (has lv sh P e)).trans ?_, s⟩
    refine (congrArg Multiset.sum (members_map P fun π => lr (LanglandsGroupStatements.FunctorialLifts₂.sat π.form) v)).trans ?_
    simp only [← fa.roots]; rfl
  · rw [cuspidal_iff_exists_cuspidalRep lv sh, Multiset.card_eq_one]
    exact exists_congr fun π => ⟨fun h => unique sh _ _ (roots_single π ▸ e.trans h.symm), fun h => by rwa [h, roots_single] at e⟩
  · rintro ⟨c, δ, w, h⟩
    obtain ⟨π, a⟩ := (cuspidal_iff_exists_cuspidalRep lv sh α).1 c
    obtain ⟨Q, b⟩ := ex δ w
    obtain rfl := unique sh P ({π} + Q) (by rw [roots_add, roots_single]; exact (e.trans h).trans (a.add b).symm)
    exact ⟨π, by simp, a⟩
  · rintro ⟨π, m, a⟩
    obtain ⟨Q, rfl⟩ := Multiset.exists_cons_of_mem m
    rw [← Multiset.singleton_add, roots_add, roots_single] at e
    exact ⟨(cuspidal_iff_exists_cuspidalRep lv sh α).2 ⟨π, a⟩, _, wa Q, e.symm.trans (a.add .rfl)⟩
  · rw [po _ γ l T (has lv sh P e) w u, Isobaric.isobaricPoleOrder]
    conv_rhs => rw [← Multiset.map_id P, ← members_map P id, Multiset.countP_map]
    rw [Finset.card_def, Finset.filter_val]
    refine congrArg Multiset.card (@Multiset.filter_congr _ _ _ (_) (_) _ fun i _ => ?_)
    simp only [qs_neg_mul_I_eq_wave_log]
    exact of_form lv _ _
  · obtain ⟨a, ⟨ψ, b, c⟩, -, d⟩ := (MultOne.multiplicityOne K f.n f.pos).2.1 f.φ f.cusp
    simp only [fo.gen]
    exact ⟨a, ⟨ψ, b, c.2⟩, fun h => (d ⟨f.cusp, h⟩).1.2⟩
  · refine (MultOne.multiplicityOne K π.n π.pos).2.2 φ μ ⟨(π.toForm ⟨φ, hφ⟩).cusp, fun ψ h => ?_⟩ hμ
    simp only [← fo.gen, π.generates φ hφ] at h ⊢
    exact π.generates ψ h

end GeneralLinearForms.MainStatements₂.Sum

theorem GeneralLinearForms.MainStatements₂.s_sum : GeneralLinearForms.MainStatements₂.St_sum := fun t fo fa lv sh K _ _ =>
  GeneralLinearForms.MainStatements₂.Sum.core (fo K) (fa K) (lv K) (sh K) ((GeneralLinearForms.MainTheorems₃.analytic t).systems K) ((GeneralLinearForms.MainTheorems₃.extras t).2.poles K).1
