import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.LPolynomialDegree
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.LocalCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.LiftStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.CuspidalDecay
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.CuspFormsFromIsobaric
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.EmbeddingInGeneralLinear
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.AdelicComponents
section
open NumberField Filter Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryLift.SphericalUnramifiedFactors
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
open AutomorphicComparison (Rp GLv)
open LocalCoefficients.BaseChangeRankOne (One)
variable {K : Type} [Field K] [NumberField K] {v : Pl K}

theorem hecke_one {m : ℕ} (hm : m = 1) {ρ : Rp (GLv (Fin m) v)} (g : ρ.Good)
    (hK : ∀ k ∈ IntegralGLSubgroup v (Fin m), ρ.π k = 1) {χ : ℂ}
    (hS : ∀ g : GLv (Fin m) v, g.val.det = (unif v).val → ρ.π g = χ • 1) : AutomorphicRepresentationsGL.HeckeM ρ fun _ => χ := by
  subst hm
  obtain ⟨c, hc, h⟩ := LocalCoefficients.BaseChangeRankOne.ex_one g
  have := h.nt
  obtain ⟨y, y0⟩ := exists_ne (0 : ρ.Y)
  refine (h.hecke hc _).2 ⟨h.sph.1 ⟨y, y0, fun k hk => by rw [hK k hk]; rfl⟩, ?_⟩
  have e1 := h.act (GeneralLinearGroup.scalar _ (unif v)) y
  rw [hS _ (by simp [AutomorphicRepresentationsGL.det_scalar'])] at e1
  have e2 : GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 1) (unif v)) = unif v :=
    Units.ext (by simp [AutomorphicRepresentationsGL.det_scalar'])
  rw [e2] at e1
  exact smul_left_injective ℂ y0 e1

theorem fin_hecke {ι : Type} [Fintype ι] [DecidableEq ι] (h1 : Fintype.card ι = 1) (δ : SqInt v ι)
    (hK : ∀ k ∈ IntegralGLSubgroup v ι, δ.π k = 1) {χ : ℂ} (hS : ∀ g : GL ι (Fv K v), g.val.det = (unif v).val → δ.π g = χ • 1) :
    AutomorphicRepresentationsGL.HeckeM (AutomorphicRepresentationsGL.reindexToFin (AutomorphicComparison.squareIntegrableRep δ)) fun _ => χ :=
  hecke_one h1 (AutomorphicRepresentationsGL.Lc.good_reidx _ (AutomorphicComparison.sq_good δ))
    (fun k hk => hK _ (UnitaryTraceComparison.ConstantTermAnalysis.reindex_mem_integralGL _ hk))
    fun g e => hS _ ((AutomorphicRepresentationsGL.Lc.det_reindexGL₂ _ g).trans e)

theorem localFactor_eval_eq_prod_of_unramified {k : CharactersWithLocalConditions.Fld} [NumberField k] {N : ℕ} (hN : 0 < N) {w : Pl k} {ρ : Rp (GLv (Fin N) w)} (g : ρ.Good)
    {ψ : AddChar (Fv k w) Circle} (G : WeilDeligneTheory.GoodPsi (WeilDeligneTheory.ptV k w) ψ) (u : Unram w ψ) (gen : AutomorphicRepresentationsGL.Generic ρ ψ)
    {α : Fin N → ℂ} (h : AutomorphicRepresentationsGL.HeckeM ρ α) {ι : Type} [Fintype ι] [DecidableEq ι] (h1 : Fintype.card ι = 1)
    (δ : SqInt w ι) (hK : ∀ k ∈ IntegralGLSubgroup w ι, δ.π k = 1) {χ : ℂ}
    (hS : ∀ g : GL ι (Fv k w), g.val.det = (unif w).val → δ.π g = χ • 1) (l : LF) (L : IsRankinSelbergLocalFactor ρ ψ δ l) :
    l.c = 1 ∧ l.k = 0 ∧ ∀ x : ℂ, l.P.eval x = ∏ a, (1 - α a * χ * x) ∧
      l.Pd.eval x = ∏ a, (1 - (α a)⁻¹ * χ⁻¹ * x) := by
  have hb := fin_hecke h1 δ hK hS
  obtain ⟨e1, e2, e3⟩ := RankinSelbergTheory.le_unr hN (by omega) g (AutomorphicRepresentationsGL.Lc.good_reidx _ (AutomorphicComparison.sq_good δ)) h hb G.1 G.2 gen
    (LPolynomialDegreeBound.gen_sq G δ) L
  have c1 : l.c = 1 := by simpa using congrFun (e3 u) 0
  have q1 : (1 : ℝ) < qv w := one_lt_residueCard₇ w
  refine ⟨c1, ?_, fun x => ⟨?_, ?_⟩⟩
  · have e := congrFun (e3 u) 1
    simp only [c1, one_mul, mul_one, Pi.one_apply] at e
    rw [Complex.cpow_neg, Complex.cpow_intCast, inv_eq_one] at e
    have e' : (qv w) ^ l.k = 1 := by exact_mod_cast e
    by_contra z
    exact z ((zpow_right_injective₀ (by linarith) q1.ne').eq_iff (a := l.k) (b := 0) |>.1 (by simpa using e'))
  · rw [e1, RankinSelbergTheory.rankinSelbergEulerPolynomial_eval, RankinSelbergTheory.eul]
    simp [Finset.prod_const, h1]
  · rw [e2, RankinSelbergTheory.rankinSelbergEulerPolynomial_eval, RankinSelbergTheory.eul]
    simp [Finset.prod_const, h1]
end UnitaryLift.SphericalUnramifiedFactors
end
end
section
open NumberField Filter Matrix
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryLift.SphericalUnramifiedFactors
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer Wh La
open AutomorphicComparison (Rp GLv)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}

theorem up_inv {F : Type} [Field F] {N : ℕ} {p : GL (Fin N) F} (hu : ∀ a b, b < a → p.val a b = 0) :
    (∀ a b, b < a → (p⁻¹).val a b = 0) ∧ (∀ i, (p⁻¹).val i i = (p.val i i)⁻¹) ∧ ∀ i, p.val i i ≠ 0 := by
  have inst : Invertible p.val := ⟨(p⁻¹).val, by simp, by simp⟩
  have e : (p⁻¹).val = (p.val)⁻¹ := by
    have := Matrix.inv_eq_right_inv (A := p.val) (B := (p⁻¹).val) (by simp)
    exact this.symm
  have u1 : ∀ a b, b < a → (p⁻¹).val a b = 0 := fun a b l => by
    have hb : Matrix.BlockTriangular p.val id := fun a b l => hu a b l
    rw [e]; exact Matrix.blockTriangular_inv_of_blockTriangular hb l
  have k : ∀ i, p.val i i * (p⁻¹).val i i = 1 := fun i => by
    have h0 : p.val * (p⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have := Matrix.ext_iff.2 h0 i i
    rw [mul_apply, Finset.sum_eq_single i (fun j _ hj => by
      rcases lt_or_gt_of_ne hj with l | l
      · rw [hu _ _ l, zero_mul]
      · rw [u1 _ _ l, mul_zero]) (by simp), one_apply_eq] at this
    exact this
  exact ⟨u1, fun i => eq_inv_of_mul_eq_one_right (k i), fun i => left_ne_zero_of_mul_eq_one (k i)⟩

theorem tw_rel (w : Ov v) (g : LocalOddUnitary n v) (a b) :
    (toGL (cO w) g)⁻¹.val a b = cw w ((toGL w g).val b.rev a.rev) := by
  have := ev_c w g⁻¹ a b
  rw [← toGL_val, map_inv, map_inv, inv_inv] at this
  exact this

theorem up_tw (w : Ov v) (g : LocalOddUnitary n v) (hu : ∀ a b, b < a → (toGL (cO w) g).val a b = 0) :
    (∀ a b, b < a → (toGL w g).val a b = 0) ∧
      ∀ i, ‖(toGL w g).val i i‖ = ‖(toGL (cO w) g).val i.rev i.rev‖⁻¹ := by
  obtain ⟨u1, u2, -⟩ := up_inv hu
  refine ⟨fun c d l => ?_, fun i => ?_⟩
  · have := tw_rel w g d.rev c.rev
    rw [Fin.rev_rev, Fin.rev_rev, u1 _ _ (Fin.rev_lt_rev.2 l)] at this
    exact (map_eq_zero _).1 this.symm
  · have := tw_rel w g i.rev i.rev
    rw [Fin.rev_rev, u2] at this
    have := congrArg norm this
    rw [norm_inv, norm_conjugatePlaceMap] at this
    exact this.symm

def th (hs : Split v) (w : Ov v) : GL (Fin (2 * n + 1)) (Fv E (cO w).1) ≃ₜ* GL (Fin (2 * n + 1)) (Fv E w.1) :=
  (splitPlaceGLEquiv hs (cO w)).symm.trans (splitPlaceGLEquiv hs w)
theorem th_toGL (hs : Split v) (w : Ov v) (g : LocalOddUnitary n v) : th hs w (toGL (cO w) g) = toGL w g := by
  show splitPlaceGLEquiv hs w ((splitPlaceGLEquiv hs (cO w)).symm (splitPlaceGLEquiv hs (cO w) g)) = _
  rw [ContinuousMulEquiv.symm_apply_apply]; rfl
theorem ex_g (hs : Split v) (w : Ov v) (p : GL (Fin (2 * n + 1)) (Fv E (cO w).1)) : ∃ g : LocalOddUnitary n v, toGL (cO w) g = p :=
  ⟨(splitPlaceGLEquiv hs (cO w)).symm p, (splitPlaceGLEquiv hs (cO w)).apply_symm_apply p⟩

theorem borelRho_rev (N : ℕ) (a : Fin N) : AutomorphicRepresentationsGL.rhoB N a.rev = -AutomorphicRepresentationsGL.rhoB N a := by
  have : (a.rev : ℕ) + a + 1 = N := by rw [Fin.val_rev]; omega
  have h : ((a.rev : ℕ) : ℂ) + a + 1 = N := by exact_mod_cast this
  simp only [AutomorphicRepresentationsGL.rhoB]
  linear_combination -h

theorem norm_det_borel_block {F : Type} [Field F] [NumberField F] {u : Pl F} {N : ℕ} {l} {p : GLv (Fin N) u}
    (h : (AutomorphicRepresentationsGL.borel N).HasLeviComponent l p) (i : Fin N) : ‖(l i).val.det‖ = ‖p.val i i‖ := by
  have U : Subsingleton ((AutomorphicRepresentationsGL.borel N).B i) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  rw [det_eq_elem_of_subsingleton _ (⟨i, rfl⟩ : (AutomorphicRepresentationsGL.borel N).B i), ← h.2]

theorem scal_eq {N : ℕ} (z : Fin N → ℂ) (c d : Fin N → ℝ) (hc : ∀ i, 0 < c i) (h : ∀ i, d i = (c i.rev)⁻¹) :
    ∏ i, ((d i : ℝ) : ℂ) ^ (z i + AutomorphicRepresentationsGL.rhoB N i) = ∏ i, ((c i : ℝ) : ℂ) ^ (-z i.rev + AutomorphicRepresentationsGL.rhoB N i) := by
  rw [← Equiv.prod_comp Fin.revPerm fun i => ((c i : ℝ) : ℂ) ^ (-z i.rev + AutomorphicRepresentationsGL.rhoB N i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Fin.revPerm_apply, Fin.rev_rev, borelRho_rev]
  rw [h, Complex.ofReal_inv, Complex.inv_cpow _ _ (by
    rw [Complex.arg_ofReal_of_nonneg (hc _).le]; exact Real.pi_pos.ne), ← Complex.cpow_neg]
  congr 1; ring

theorem ind_th (hs : Split v) (w : Ov v) {z : Fin (2 * n + 1) → ℂ} {f}
    (hf : f ∈ AutomorphicComparison.ParabolicInducedSpace (AutomorphicRepresentationsGL.borel (2 * n + 1)) (fun _ => AutomorphicRepresentationsGL.triv (GLv _ w.1)) z) :
    f ∘ th hs w ∈ AutomorphicComparison.ParabolicInducedSpace (AutomorphicRepresentationsGL.borel (2 * n + 1)) (fun _ => AutomorphicRepresentationsGL.triv (GLv _ (cO w).1)) fun a => -z a.rev := by
  rw [AutomorphicComparison.mem_parabolicInducedSpace] at hf ⊢
  refine ⟨?_, fun l p g q => ?_⟩
  · have : {h | rt h (f ∘ th hs w) = f ∘ th hs w} = th hs w ⁻¹' {k | rt k f = f} := by
      ext h
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      constructor
      · intro e
        funext x
        obtain ⟨y, rfl⟩ := (th hs w).surjective x
        have := congrFun e y
        simpa [rt, map_mul] using this
      · intro e
        funext x
        have := congrFun e (th hs w x)
        simpa [rt, map_mul] using this
    show IsOpen _
    rw [this]
    exact hf.1.preimage (th hs w).continuous
  · obtain ⟨g0, rfl⟩ := ex_g hs w p
    obtain ⟨u1, u2⟩ := up_tw w g0 q.1
    obtain ⟨l', hl⟩ := Blocks.exists_hasLeviComponent (β := AutomorphicRepresentationsGL.borel (2 * n + 1)) (p := toGL w g0) fun a b c => u1 a b c
    have k := hf.2 l' (toGL w g0) (th hs w g) hl
    simp only [Function.comp, map_mul, th_toGL]
    rw [k]
    refine congrArg₂ (· • ·) ?_ ?_
    · simp only [AutomorphicRepresentationsGL.Lc.rho_borel, norm_det_borel_block hl, norm_det_borel_block q]
      exact scal_eq z _ _ (fun i => norm_pos_iff.2 ((up_inv q.1).2.2 i)) u2
    · exact (LinearMap.congr_fun PiTensorProduct.map_one _).trans (LinearMap.congr_fun PiTensorProduct.map_one _).symm

theorem heckeParameter_conjugatePlace (hs : Split v) (w : Ov v) {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} {ρ : Rp (GLv (Fin (2 * n + 1)) w.1)}
    {ρ' : Rp (GLv (Fin (2 * n + 1)) (cO w).1)} (i : IsIsomorphicViaPlace w 𝒲 ρ) (i' : IsIsomorphicViaPlace (cO w) 𝒲 ρ') (sp : ρ'.Sph) {α}
    (h : AutomorphicRepresentationsGL.HeckeM ρ α) : AutomorphicRepresentationsGL.HeckeM ρ' fun a => (α a.rev)⁻¹ := by
  obtain ⟨T, hT, rT, iT⟩ := i
  obtain ⟨A, hA, rA, iA⟩ := i'
  obtain ⟨e, he⟩ := iso_of (f := toGL w) (π := fun g => ρ'.π (toGL (cO w) g)) T hT rT iT A hA rA iA
  obtain ⟨-, z, ⟨B, Ble, Binv, T', hTs, hTe⟩, hz⟩ := h
  let X := ⨂[ℂ] i : Fin (AutomorphicRepresentationsGL.borel (2 * n + 1)).r, (AutomorphicRepresentationsGL.triv (GLv ((AutomorphicRepresentationsGL.borel (2 * n + 1)).B i) w.1)).Y
  let Φ := LinearMap.funLeft ℂ X (th (n := n) hs w)
  let Ψ := LinearMap.funLeft ℂ X (th (n := n) hs w).symm
  have ΨΦ : ∀ f, Ψ (Φ f) = f := fun f => by
    funext x
    show f (th hs w ((th hs w).symm x)) = f x
    rw [ContinuousMulEquiv.apply_symm_apply]
  have rtΦ : ∀ g f, rt g (Φ f) = Φ (rt (th hs w g) f) := fun g f => by
    funext x
    show f (th hs w (x * g)) = f (th hs w x * th hs w g)
    rw [map_mul]
  refine ⟨sp, fun a => -z a.rev, ⟨B.map Φ, ?_, ?_, e.toLinearMap ∘ₗ T' ∘ₗ Ψ, ?_, ?_⟩, fun a => ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact ind_th hs w (Ble hf)
  · rintro g _ ⟨f, hf, rfl⟩
    exact ⟨_, Binv _ f hf, (rtΦ g f).symm⟩
  · refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨y, rfl⟩ := e.surjective y
    obtain ⟨f, hf, rfl⟩ : y ∈ B.map T' := hTs ▸ Submodule.mem_top
    exact ⟨Φ f, ⟨f, hf, rfl⟩, by
      show e (T' (Ψ (Φ f))) = _
      rw [ΨΦ]⟩
  · rintro g _ ⟨f, hf, rfl⟩
    obtain ⟨g0, rfl⟩ := ex_g hs w g
    show e (T' (Ψ (rt _ (Φ f)))) = ρ'.π _ (e (T' (Ψ (Φ f))))
    rw [rtΦ, ΨΦ, ΨΦ, th_toGL, hTe _ f hf, he]
  · show (α a.rev)⁻¹ = _
    rw [residueCard_conjPlaceOver, neg_neg, hz, Complex.cpow_neg, inv_inv]
end UnitaryLift.SphericalUnramifiedFactors
end
end
section
open NumberField Filter Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
open AutomorphicComparison (Rp GLv)
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ}

theorem SphericalUnramifiedFactors.lFactor_unramified_of_hecke (hS : RankinSelbergTheory.Sha) {v : V k} (hn : 1 ≤ n) (τ : AutomorphicRepresentationsGL.Cusp k (Fin (2 * n + 1))) (ℓ : LTv n v)
    (L : ∀ (w : Ov v) β i δ, IsRankinSelbergLocalFactor (τ.loc w.1) (AutomorphicTensorProduct.ψv w.1) δ (ℓ w β i δ))
    (u : ∀ w : Ov v, Unram w.1 (AutomorphicTensorProduct.ψv w.1)) (t : Ov v → Fin (2 * n + 1) → ℂ)
    (h : ∀ w : Ov v, ∃ e : Equiv.Perm (Fin (2 * n + 1)), AutomorphicRepresentationsGL.HeckeM (τ.loc w.1) (t w ∘ e)) : IsUnramifiedLocalFactor ℓ t := by
  intro 𝔉 χ hU hX j
  obtain ⟨e, he⟩ := h j.1
  have card : Fintype.card ((𝔉 j.1).β.B j.2) = 1 := by
    obtain ⟨a, ha⟩ := (𝔉 j.1).β.surj j.2
    exact Fintype.card_eq_one_iff.2 ⟨⟨a, ha⟩, fun y => Subtype.ext ((hU j.1).1 (y.2.trans ha.symm))⟩
  obtain ⟨c1, k0, ev⟩ := SphericalUnramifiedFactors.localFactor_eval_eq_prod_of_unramified (Nat.succ_pos _) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good τ j.1.1) (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good j.1.1) (u j.1)
    (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_gen hS τ j.1.1 (by omega)) he card ((𝔉 j.1).δ j.2) ((hU j.1).2 j.2) (χ := χ j) (hX j.1 j.2)
    (lf 𝔉 ℓ j) (L j.1 _ _ _)
  refine ⟨c1, k0, fun x => ⟨?_, ?_⟩⟩
  · rw [(ev x).1]; exact Equiv.prod_comp e fun a => 1 - t j.1 a * χ j * x
  · rw [(ev x).2]; exact Equiv.prod_comp e fun a => 1 - (t j.1 a)⁻¹ * (χ j)⁻¹ * x

theorem lift_good' (hC : UnitaryCasselmanShalikaAll) (hS : RankinSelbergTheory.Sha) : AllL fun _ _ _ _ _ ψ m σ0 ℒ =>
    ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → ∀ᶠ v in cofinite, IsGoodUnramifiedPlace ℒ ψ σ 𝒲 v := by
  intro k _ _ n κ ψ m σ0 a st τ ℒ hn hU hψ hL σ 𝒲 z hT
  obtain ⟨hl, hf⟩ := hL σ 𝒲 z hT
  obtain ⟨-, -, ⟨hWM, hsph, -⟩, -, -⟩ := hT
  obtain ⟨α, hα⟩ := RankinSelbergTheory.C4.ae_hecke (τ σ)
  filter_upwards [ψ.ev_odd, hsph, hl.unr, ev_V.1 hα] with v ho hW0 hun ha
  obtain ⟨W, hW, hs⟩ := hW0
  have cs := hC k n v (ψ.at v) hn (tOK k ψ hU v) ho (𝒲 v) (hWM v) W hW hs
  refine ⟨ho, W, hW, ?_⟩
  have u : ∀ w : Ov v, Unram w.1 (AutomorphicTensorProduct.ψv w.1) := fun w => hψ w.1 ▸ (ho w).2
  have L : ∀ (w : Ov v) β i δ, IsRankinSelbergLocalFactor ((τ σ).loc w.1) (AutomorphicTensorProduct.ψv w.1) δ (ℒ.at σ v w β i δ) :=
    fun w β i δ => hψ w.1 ▸ hf w.1 β i δ
  by_cases sp : Split v
  · have c := cs.2 sp ((τ σ).loc (chosenPlaceAbove₂ v).1) (α (chosenPlaceAbove₂ v).1) (hl.split v sp (chosenPlaceAbove₂ v)) (ha (chosenPlaceAbove₂ v))
    refine ⟨_, hs, c, SphericalUnramifiedFactors.lFactor_unramified_of_hecke hS hn (τ σ) _ L u _ fun w => ?_⟩
    rcases placeOver_eq_or_eq_conj (chosenPlaceAbove₂ v) w with rfl | rfl
    · refine ⟨1, ?_⟩
      convert ha (chosenPlaceAbove₂ v) using 1
      funext b; simp
    · refine ⟨Fin.revPerm, ?_⟩
      convert SphericalUnramifiedFactors.heckeParameter_conjugatePlace sp (chosenPlaceAbove₂ v) (hl.split v sp _) (hl.split v sp _) (ha _).1 (ha (chosenPlaceAbove₂ v)) using 1
      funext b
      simp [(split_iff' (chosenPlaceAbove₂ v)).1 sp]
  · obtain ⟨z', hz, c⟩ := cs.1 sp
    refine ⟨_, hs, c, SphericalUnramifiedFactors.lFactor_unramified_of_hecke hS hn (τ σ) _ L u _ fun w => ⟨1, ?_⟩⟩
    obtain rfl := placeOver_eq_of_not_split sp (chosenPlaceAbove₂ v) w
    exact hun sp z' hz

theorem lift_good (hC : UnitaryCasselmanShalikaAll) (_ : RankinSelbergLocalFactorProperties) (_ : UnitaryCuspFamilyBoundExists) (hS : RankinSelbergTheory.Sha) : AllL fun _ _ _ _ _ ψ m σ0 ℒ =>
    ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → ∀ᶠ v in cofinite, IsGoodUnramifiedPlace ℒ ψ σ 𝒲 v := lift_good' hC hS
end UnitaryLift
end
end
