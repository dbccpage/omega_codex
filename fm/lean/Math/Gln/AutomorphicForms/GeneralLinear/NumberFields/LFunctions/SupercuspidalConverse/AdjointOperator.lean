import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SupercuspidalConverse.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SupercuspidalConverse.OperatorKernels
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverseBounds.Totality
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.CuspFormComparison

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff InnerProductSpace

noncomputable section
namespace GeneralLinearForms.Converse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
open GeneralLinearForms.Main.Top Base Loc OperatorKernels
open RamanujanBound.Change.Spectral (L2 Rep right cusp)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n m j : ℕ} {M : (Ad k)ˣ} {φ : G k m → ℂ} {D : Data k n} {τ : D.u.adicCompletion k}
  {w : Pl k} {ν : G k m →₀ ℂ}

lemma q0_act (fr : Free D w) (d : DeltaMultipleProperties w j ν) (h : Q0 D τ φ) (hl : Lev (↑D.S)ᶜ M φ) : Q0 D τ (act ν φ) ∧ Lev (↑D.S)ᶜ M (act ν φ) := by
  have s {v} (c : v ≠ w) : ∀ y ∈ ν.support, gv v y = 1 := fun y hy => by
    obtain ⟨x, -, rfl⟩ := d.on y hy
    exact ((adelicAnalysis_aux_three_holds k m).jF w x).2.2 v c
  refine ⟨⟨fun z g e => by simp only [act, mul_assoc, h.1 z _ e], fun u x g e => act_rt' (s fr.2.2.2.symm) (fun g => h.2.1 u x g e) g,
    fun v hv => act_fix (s fun e => fr.2.1 (e ▸ hv)) (h.2.2.1 v hv), act_fix (s fr.2.2.1.symm) h.2.2.2.1, fun v a b c e => ?_⟩, fun y g e => ?_⟩
  · by_cases z : v = w
    · subst z; exact d.fix _ (h.2.2.2.2 v a b c e)
    · exact act_fix (s z) (h.2.2.2.2 v a b c e)
  · refine Finsupp.sum_congr fun x hx => ?_
    obtain ⟨x, -, rfl⟩ := d.on x hx
    rw [mul_assoc, (comm_jFin (e.2.1 w (by simpa using fr.1)) x).eq, ← mul_assoc, hl y _ e]

lemma form_act (d : DeltaMultipleProperties w j ν) {α} (h : Arcs.InClass α φ) : ∃ S, Grand.Cusp.IsForm S α (act ν φ) := by
  obtain ⟨⟨S, h⟩, -⟩ := h
  refine ⟨insert w S, ?_⟩
  rw [show act ν φ = ∑ y ∈ ν.support, fun g => ν y * φ (g * y) from funext fun g => by simp [act, Finsupp.sum]]
  refine Finset.sum_induction _ _ (fun _ _ a b => a.add b) .zero fun y hy => ?_
  obtain ⟨x, -, rfl⟩ := d.on y hy
  exact ((h.mono (S.subset_insert w)).translate (Arcs.CuspClassStability.matrixAt_mem_unitsOff (S.mem_insert_self w) x)).const_mul _

lemma ex_sat (hm : 0 < m) {α} (h : Arcs.InClass α φ) (h0 : φ ≠ 0) (hu : Fix w (finitePlaceEmbedding w) (KO w m) φ) : ∃ b, Sat w φ b :=
  have hc := Arcs.LocalZetaIntegralTheory.cusp_of h h0
  let ⟨b, _, e⟩ := archimedean_converse_aux_one k w ⟨m, hm, φ, hc⟩
  ⟨b, e φ (Arcs.LocalZetaIntegralTheory.cl_of hm h hc h h0) hu⟩

theorem s_op (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (hb : St_braid k) (hn : St_norm k) (hA : St_supA k) (hB : SupremumBoundForClasses k) : St_op k := by
  intro n n1 m h D v j ν ε κ η c σ he hm fr dl H K sm cs c0
  have B v := hb v m he hm
  have m2 : 2 ≤ m := by omega
  have : NeZero m := ⟨by omega⟩
  obtain ⟨M₀, hM₀, lev⟩ := ex_lev D m2 B
  obtain ⟨a, a0, ha⟩ := hA n n1 m h D ε κ η K sm cs
  obtain ⟨b, b0, hb'⟩ := hB n n1 m h D _ ε κ η M₀ c (2 * σ + (1 - m) / 2) H K sm cs hM₀ c0
  refine ⟨√(b * a) * ‖tr ν‖, fun x x0 τ φ τ1 τ2 au fin cen rt un => ?_⟩
  have τ0 : τ ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow (by omega)] at τ2
    exact (Real.exp_pos _).not_ge τ2
  obtain ⟨M, hM, deep⟩ := ex_deep (m := m) (by omega) τ0 M₀
  have ob {ψ} (q : Q0 D τ ψ) (l : Lev (↑D.S)ᶜ M ψ) : OperatorKernelCondition M (Ann D.S (Q0 D τ)) ψ := ⟨deep ψ (lev τ ψ q.2) l, fun μ e => e.2 ψ q⟩
  obtain ⟨w, hw⟩ := ex_rep au fin
  have hH := inH_rep hw (mem_cusp hw (isCusp au.1.1 au.1.2 (converseParameterLists_cu_holds k m D.u₀ D.δ D.ϖ φ D.typ.1 D.typ.2 au.1.1 (fun γ g _ => au.2 γ g) rt.1)))
    (ob ⟨cen, rt⟩ ((adelicAnalysis_aux_three_holds k m).lev _ M φ au.1.1 fun v hv y g e => fix_on {v} φ ⟨inf_one e, by simpa using e.2.1⟩
      (fun u hu g => by rw [Finset.mem_singleton.1 hu]; exact un v hv _ (e.2.2 v).1 g) g))
  obtain ⟨k1, k2, k3⟩ := near_continuous_hasCompactSupport_biinvariant K sm.continuous cs x
  obtain ⟨T, hT, bd⟩ := hn m (by omega) D.S _ k1 k2 k3
  have hR : Rels D.S (Ann D.S (Q0 (m := m) D τ)) := fun μ e => e.1
  obtain ⟨N, st⟩ := Total.setup hM hR
  have b2 := bd M _ ν (b * Real.exp (-(2 * σ + (1 - m) / 2) * x)) (a * Real.exp ((1 - m) / 2 * x)) hM hR (by positivity) (by positivity)
    (fun y hy => let ⟨_, e, z⟩ := dl.on y hy; z ▸ (jFin_logNormDet_eq_zero_and_commute fr.1 e).1)
    (fun α ψ f => have o := (q0_act fr dl (q0_of m2 f.2.2) fun y g e => f.2.1 y g ⟨e.1, fun _ c => (c trivial).elim, e.2.2⟩).elim ob
      ⟨⟨form_act dl f.1, N, st.ne, fun y hy g => o.1 y g (st.sub y hy)⟩, o⟩)
    (fun α ψ χ f f' z l => ⟨?_, (ha x x0 α ψ f.1 (fun v => unr hM f.2.1) l).2⟩) w hH
  · have e : √(b * Real.exp (-(2 * σ + (1 - m) / 2) * x) * (a * Real.exp ((1 - m) / 2 * x))) = √(b * a) * Real.exp (-σ * x) := by
      rw [mul_mul_mul_comm, Real.sqrt_mul (by positivity), ← Real.exp_add, ← Real.exp_half]; congr 2; ring
    rw [e, ← tr_apply] at b2
    have bc : Arcs.Bc (act ν φ) := by
      obtain ⟨c, C, b⟩ := au.1
      exact ⟨continuous_finsetSum _ fun y _ => continuous_const.mul (c.comp (continuous_mul_const y)), ∑ y ∈ ν.support, ‖ν y‖ * C,
        fun g => norm_sum_le_of_le _ fun y _ => norm_mul_le_of_le le_rfl (b _)⟩
    rw [Arcs.n2, Arcs.n2, (hT _ _ bc (rep_tr hw ν)).enorm, hw.enorm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (b2.trans ((mul_le_mul_of_nonneg_left ((tr ν).le_opNorm w) (by positivity)).trans_eq (by ring)))
  · have q := (q0_of m2 f'.2.2).2
    have e : χ ≠ 0 := by rintro rfl; exact z (funext fun g => by simp [act])
    obtain ⟨s, hs⟩ := ex_sat (by omega) f'.1 e (q.2.2.2 v fr.1 fr.2.1 fr.2.2.1 fr.2.2.2)
    exact hb' x x0 τ α ⟨χ, f'.1, e, q.1, s, hs, dl.gen χ s hs z⟩ ψ τ1 τ2 f.1 (lev τ ψ (q0_of m2 f.2.2).2) l

end GeneralLinearForms.Converse
