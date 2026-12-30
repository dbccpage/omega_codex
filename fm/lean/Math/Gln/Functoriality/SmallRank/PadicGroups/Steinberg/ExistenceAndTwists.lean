import Gln.Functoriality.SmallRank.PadicGroups.Steinberg.EllipticCharacter
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.DualQuotients
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise NNReal TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.SteinbergJacquetFiltration
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.SquareIntegrableExponents AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Red
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
open Classical
theorem ex_st (v : Pl F) (n : ℕ) : ∃ (ρ : Rp (GG v n)) (T : InducedTrivialRep v n →ₗ[ℂ] ρ.Y), ρ.Good ∧ Function.Surjective T ∧
    EqOn (XX v n) ρ.π ⊤ T := by
  obtain ⟨N, A, s, Φ, H⟩ := ex_dat v n
  obtain ⟨i, -⟩ := H.c.cov 1
  let o : Fin N := ⟨0, i.pos⟩
  obtain ⟨a, f, f1, f2⟩ := H.g2' (i := o) rfl (M := ⊥) (parabolicInvariantSum_invariant 0) fun e =>
    one_ne_zero (congrArg (fun x : InducedTrivialRep v n => x.1 1) (e.ge (Submodule.mem_top (x := one v n))))
  have k : ∀ k ≤ n - 1, ¬ FlagStepOccurs A Φ (ParabolicInvariantSum v n k ⊔ UnipotentCoinvariantKernel₃ v n) o := fun k => by
    induction k with
    | zero => exact fun _ => a
    | succ k ih => exact fun hk h => (H.e_sup (parabolicInvariantSum_invariant k) (Inv_XX_VP _) h).elim (ih (by omega)) (H.g3 (i := o) (j := k) rfl (by omega))
  have hM := parabolicInvariantSum_invariant (v := v) (n := n) (n - 1)
  refine ⟨⟨_, quo _ _ hM⟩, Submodule.mkQ _, ⟨smooth_quo smX hM, Submodule.Quotient.nontrivial_iff.2 fun e =>
    k _ le_rfl ⟨f, by rw [e]; simp, f1, f2⟩, fun W hW => or_iff_not_imp_right.2 fun t => ?_⟩, Submodule.mkQ_surjective _, eqOn_mkQ hM⟩
  have i' : Inv (XX v n) (W.comap (Submodule.mkQ _)) := fun g x hx => hW g _ hx
  have m := Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective (ParabolicInvariantSum v n (n - 1))) W
  have b := (H.g2' (i := o) rfl i' fun e => t (by rw [← m, e]; simp)).1
  have := H.le_of hM i' (Submodule.le_comap_mkQ _ _) fun i h => H.g1 fun z => b (by rwa [show o = i from Fin.ext z.symm])
  rw [← m]
  exact eq_bot_iff.2 (Submodule.map_le_iff_le_comap.2 (by simpa using this))
theorem hasChar_tw {H : Type} [Group H] [TopologicalSpace H] {σ : Rp H} {g c} {ω : H →* ℂˣ} (h : DefiniteUnitaryGroup.HasChar σ g c)
    (hω : ∀ᶠ j in 𝓝 (1 : H), ω j = 1) : DefiniteUnitaryGroup.HasChar (twC σ ω) g (ω g * c) := by
  obtain ⟨N, hN, h⟩ := h
  refine ⟨_, inter_mem hN hω, fun J a b s => ?_⟩
  have e : ∀ j ∈ J, ∀ y, (twC σ ω).π j y = σ.π j y := fun j hj y => by
    show (ω j : ℂ) • σ.π j y = _
    rw [show ω j = 1 from (s hj).2]; simp
  suffices k : ∀ Y : Submodule ℂ σ.Y, Y = Representation.invariants (σ.π.comp J.subtype) → FiniteDimensional ℂ Y ∧
      ∃ T : Module.End ℂ Y, LinearMap.trace ℂ _ T = _ ∧ ∀ x, (T x : σ.Y) - (ω g : ℂ) • σ.π g x ∈
        Submodule.span ℂ {z | ∃ k ∈ J, ∃ y, z = (twC σ ω).π k y - y} from
    k _ (Submodule.ext fun x => forall_congr' fun j => by
      show (twC σ ω).π j x = x ↔ σ.π j x = x
      rw [e j j.2])
  rintro _ rfl
  obtain ⟨p, T, q, r⟩ := h J a b fun j hj => (s hj).1
  refine ⟨p, (ω g : ℂ) • T, by rw [map_smul, q]; rfl, fun x => ?_⟩
  rw [LinearMap.smul_apply, Submodule.coe_smul, ← smul_sub]
  refine Submodule.smul_mem _ _ (Submodule.span_mono ?_ (r x))
  rintro _ ⟨k, hk, y, rfl⟩
  exact ⟨k, hk, y, by rw [e k hk]⟩
variable {χ : (Fv F v)ˣ →* ℂˣ} {ρ : Rp (GG v n)}
theorem nh (k : Continuous χ) : ∀ᶠ g : GG v n in 𝓝 1, (χ.comp GeneralLinearGroup.det) g = 1 :=
  (AutomorphicRepresentationsGL.Loc.char_open (χ.comp GeneralLinearGroup.det) (k.comp GeneralLinearGroup.continuous_det)).mono fun _ hg => Units.ext hg
theorem good_twist_det (h : ρ.Good) (c : Continuous χ) : (twC ρ (χ.comp GeneralLinearGroup.det)).Good := by
  refine ⟨Jac.smooth_iff.2 fun y => ?_, irr_tw h.2⟩
  filter_upwards [Jac.smooth_iff.1 h.1 y, nh c] with g a b
  show (((χ.comp GeneralLinearGroup.det) g : ℂ) • ρ.π g) y = y
  simp [a, b]
theorem good_twist₂ (h : ρ.Good) (z) : (ρ.tw z).Good := by
  refine ⟨Jac.smooth_iff.2 fun y => ?_, h.2.1, fun W hW => h.2.2 W fun g y hy => ?_⟩
  · filter_upwards [Jac.smooth_iff.1 h.1 y, integralGLSubgroup_open.mem_nhds (IntegralGLSubgroup v _).one_mem] with g a b
    show (‖g.val.det‖ : ℂ) ^ z • ρ.π g y = y
    rw [a, (mem_integralGL_iff_norm_det.1 b).2]; simp
  · exact (W.smul_mem_iff (Complex.cpow_ne_zero_iff.2 (.inl (by simpa using g.det_ne_zero)))).1 (hW g y hy)
theorem exists_hc_twist_det {d c} (h : HasExponentFormula ρ d c) : ∃ c', HasExponentFormula (twC ρ (χ.comp GeneralLinearGroup.det)) d c' := by
  refine ⟨c - Real.logb (qv v) ‖(χ (unif v) : ℂ)‖, fun κ x z hx ⟨l, l0, l1, l2⟩ => ?_⟩
  have e : GeneralLinearGroup.det (tG v x) = unif v ^ ∑ a, x a := Units.ext (by
    rw [GeneralLinearGroup.val_det_apply, uniformizerTorus_val, det_diagonal, ← Jac.pz, Units.coe_prod])
  have p : 0 < ‖(χ (unif v) : ℂ)‖ := norm_pos_iff.2 (Units.ne_zero _)
  have := h κ x (z / χ (unif v) ^ ∑ a, x a) hx ⟨l, l0, fun u hu y => by
    have := l1 u hu y
    change l ((χ (GeneralLinearGroup.det u) : ℂ) • ρ.π u y) = _ at this
    rwa [show GeneralLinearGroup.det u = 1 from Units.ext (mem_unipotentRadicalGL.1 hu).det, map_one, Units.val_one, one_smul] at this, fun y => by
    have := l2 y
    change l ((χ (GeneralLinearGroup.det (tG v x)) : ℂ) • ρ.π _ y) = _ at this
    rw [e, map_smul, map_zpow, Units.val_zpow_eq_zpow_val, smul_eq_mul] at this
    rw [div_mul_eq_mul_div, eq_div_iff (zpow_ne_zero _ (Units.ne_zero _)), mul_comm]; exact this⟩
  rw [norm_div, div_eq_iff (norm_ne_zero_iff.2 (zpow_ne_zero _ (Units.ne_zero _))), norm_zpow, ← Real.rpow_intCast,
    ← Real.rpow_logb (residueCard_pos₃ v) (one_lt_residueCard₇ v).ne' p, ← Real.rpow_mul (residueCard_pos₃ v).le, ← Real.rpow_add (residueCard_pos₃ v)] at this
  rw [this]; congr 1; ring
theorem ess (n0 : 0 < n) (g : ρ.Good) {t} (h : HasExponentFormula ρ 1 t) : DefiniteUnitaryGroup.EssSq ρ := by
  obtain ⟨δ, T, e⟩ := HasExponentFormula.sq (d := 1) n0 one_pos (good_twist₂ g ((-t : ℝ) : ℂ)) (by simpa using h.tw (-t))
  refine ⟨δ, t, T, fun a y => ?_⟩
  show _ = (_ : ℂ) • δ.π a (T y)
  rw [← e, ← map_smul]; congr 1
  show ρ.π a y = (_ : ℂ) • (_ : ℂ) • ρ.π a y
  rw [smul_smul, ← Complex.cpow_add _ _ (Lc.norm_det_ne_zero _)]; simp
end LocalCoefficients.SteinbergJacquetFiltration
