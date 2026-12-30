import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.FrickeSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.GlobalLeastLevel
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.NewformZetaIntegrals.LocalEquation

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Polynomial

noncomputable section
namespace GeneralLinearForms.Newforms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂
open GeneralLinearForms.GodementJacquet (Mx TsF ex0 muM)
open GeneralLinearForms.LocalZetaFunction (LocalMatrixIntegral restrictToDetValuation TA ConjTransposeFourierTransform IsSimpleVector HasLevelAlong HasScalarZetaCoefficients Rep aJ Au)
open GeneralLinearForms.LocalLevelBound (IsFixedByLastRowCongruence Row IR)
open GeneralLinearForms.SpinorDefinitions (kv od TranslatedInnerProduct)
namespace Glue
open NewformLocalEquation
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ} {F : CuspEigenformOfRank k m} {v : Pl k} (L : Loc F v)

theorem equation {e} (e2 : e ^ 2 = 1) (he : Sgn v F.f e) (β a w) : Equation v F.f β a w ↔ β = L.β ∧ a = L.a ∧ w = ‖L.C‖ * e / L.C := by
  have := L.haar
  obtain ⟨g, P, Q, hG, hR, h⟩ := L.eq
  obtain ⟨d, hd, -⟩ := dif (K := k)
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one k
  obtain ⟨φ, hφ⟩ := s_LocalZetaFunction_eigenformClassNonempty k F.f F.eigen
  have dd : L.d = d v := pow_right_injective₀ (one_pos.trans (q1 v)) (q1 v).ne' (L.dif.1.symm.trans (((s_base k m F v L).dif D hD).symm.trans (hd D hD v)))
  replace h : Rel v P Q L.β (-(L.a + F.f.n * d v)) L.C := by
    rw [show -(L.a + F.f.n * d v) = -L.a - (m + 1) * L.d by rw [dd]; push_cast; ring]; exact h
  have e1 : ‖e‖ = 1 := norm_eq_one_of_pow_eq_one e2 two_ne_zero
  have e0 := n0 e1
  have hC := L.ne
  have C0 := norm_pos_iff.2 hC
  have C1 := ofReal_ne_zero.2 C0.ne'
  constructor
  · intro i
    obtain ⟨r, hr, x⟩ := i.2.2 L.μ D hD
    have w0 := n0 i.2.1
    have r0 := ofReal_ne_zero.2 hr.ne'
    obtain ⟨o, ho⟩ := s_WhittakerRays_St_o0 k v _ F.eigen
    obtain ⟨P', Q', σ, hP, hQ, o', hS⟩ := s_LocalZetaFunction_seriesQuotientWithOrders k v L.μ _ o g φ hφ ho hG
    replace x := (e4_iff (hd D hD v)).1 (x φ hφ)
    have h' := h
    rw [← div_one L.C, ← f4_iff hG hR hφ one_ne_zero, f4_iff hG ⟨hQ, σ, hS⟩ hφ one_ne_zero] at h'
    obtain rfl : β = L.β := Multiset.ext.2 fun z => Int.ofNat_inj.1
      ((((neg_iff hG ⟨hQ, σ, hS⟩ hφ w0 he).1 x).poles hP i.1 o' z).trans (h'.poles hP L.roots.2 o' z).symm)
    obtain ⟨a1, a2⟩ := ((neg_iff hG hR hφ w0 he).1 x).uniq h (by simp [*]) hC hR.1
    refine ⟨rfl, by omega, ?_⟩
    simp only [← a2, norm_mul, norm_div, e1, i.2.1, norm_real, Real.norm_of_nonneg hr.le, div_one, mul_one]
    field_simp
  · rintro ⟨rfl, rfl, rfl⟩
    have hw : ‖‖L.C‖ * e / L.C‖ = 1 := by simp [e1, hC]
    refine ⟨L.roots.2, hw, fun μ' _ D hD => ?_⟩
    obtain ⟨t, t0, ht⟩ := zetaIntegral_haar_scaling L.μ μ' F.f.n
    refine ⟨t * ‖L.C‖, mul_pos t0 C0, fun φ hφ => (e4_iff (hd D hD v)).2 (((neg_iff (r := ‖L.C‖) (β := L.β) (N := L.a + F.f.n * d v) hG hR hφ (n0 hw) he).2
      (by convert h using 1; field_simp)).mono fun R ⟨σ, h⟩ => ⟨σ, fun s hs g => ?_⟩)⟩
    rw [ht, ofReal_mul]
    linear_combination t * h s hs g

theorem root {e φ} (he : Sgn v F.f e) (h : InCuspidalClass F.f φ) : ∃ z, L.Root φ (‖L.C‖ * e / L.C) z := by
  obtain ⟨z, hz⟩ := GammaTorusCharacterStage.cuspForm_central_eigen h.1 L.δ
  have := L.ne
  have := ofReal_ne_zero.2 (norm_ne_zero_iff.2 this)
  refine ⟨z, funext fun g => ?_, funext hz⟩
  rw [R, neg_one (f := F.f), he φ h, Pi.smul_apply, smul_eq_mul]
  field_simp

theorem place (least : St_least) (new : St_new) (old : OldformDimensionCount) (gauss : St_gauss) (sum : St_sum) {e} (e2 : e ^ 2 = 1) (he : Sgn v F.f e) {a : ℕ} (ha : a = L.a) :
    AtPlace F v a L.β (‖L.C‖ * e / L.C) := by
  obtain rfl : a = L.a.toNat := by omega
  have B := s_base k m F v L
  exact {
    equation := by simpa only [ha] using equation L e2 he
    least U h h0 l := ((least k m F v L).2 U h h0 l).trans (by omega)
    old U ϖ j h u := by
      convert (old.2 k m F v { L with ϖ := ϖ, unif := u } j U h).1 using 2
      exacts [rfl, funext fun φ => propext (forall_congr' fun γ => and_congr_right fun x => (and_iff_right (h _ x).1).symm)]
    dimension φ h x := by
      have s := (gauss k m F v L φ ⟨.inr h, x⟩ h.1.ne).1
      exact ⟨fun ψ y y0 => ((B.simple _ s).2.2.1 ψ y y0).symm ▸ (B.local_span_stable φ (.inr h)).1, fun j => (old.2 k m F v L j _ (B.simple _ s).2.1).2 s⟩
    whittaker φ ϖ c h x u hc := by
      have V := new k m F v { L with ϖ := ϖ, unif := u, c := c, un := hc }
      refine ⟨by_contra fun z => h.1.ne (V.1 0 φ (.inr h) x fun y l hy _ l0 l1 => ?_), fun y l hy hl => ?_⟩
      · obtain rfl : l = 0 := le_antisymm l1 l0
        push Not at z
        have : (dg fun _ => 1 : GL (Fin m) (kv v)) = 1 := Units.ext (by simp [dg])
        simp [IwahoriForms.NormalizedWhittakerSequence, this, z y hy]
      · have := (V.2 φ ⟨.inr h, x⟩ h.1.ne).1 y l hy hl
        rw [Loc.S, ite_eq_left (.inl rfl)] at this
        rw [div_mul_eq_mul_div, eq_div_iff (zpow_ne_zero _ (by simpa [Real.sqrt_eq_zero'] using one_pos.trans B.q1)), mul_comm]
        exact this
    hecke φ h x := have V := fun ϖ u => ((new k m F v { L with ϖ := ϖ, unif := u }).2 φ ⟨.inr h, x⟩ h.1.ne).2
      ⟨fun z => (V _ L.unif).1 (by rw [← ha, z]; rfl), fun z => ⟨((V _ L.unif).2 (show 0 < L.a by omega)).1, fun ϖ u => ((V ϖ u).2 (show 0 < L.a by omega)).2⟩⟩
    gauss φ ϖ δ D S h x u hD hδ hS := by
      let L' : Loc F v := { L with ϖ := ϖ, unif := u, δ := δ, dif := by rw [hδ, B.dif D hD]; exact L.dif }
      obtain ⟨z, r⟩ := root L' he h
      have := sum k m F v L' φ _ z S ⟨.inr h, x⟩ r hS
      have w1 := ((equation L e2 he _ _ _).2 ⟨rfl, rfl, rfl⟩).2.1
      rw [mul_smul, ← inv_eq_conj w1, eq_inv_smul_iff₀ (n0 w1)]
      exact this }

end Glue
open Glue

theorem glue (least : St_least) (new : St_new) (old : OldformDimensionCount) (gauss : St_gauss) (gOld : GlobalOldformsTheorem) (gWhit : GlobalNewformWhittakerFormula) (gOne : St_gOne) (sum : St_sum) (fricke : St_fricke) :
    NoPremise := fun k _ _ _ m F => by
  obtain ⟨L⟩ := Classical.nonempty_pi.2 (s_space k m F).1
  obtain ⟨𝔠, h⟩ := s_gFin least k m F L
  choose e e2 he using fun v => NewformLocalEquation.sgn v F.eigen
  refine ⟨𝔠, _, _, (s_space k m F).2, fun v => place (L v) least new old gauss sum (e2 v) (he v) (h v), s_gLeast least k m F L 𝔠 h, gOld k m F L 𝔠 h, (gWhit k m F L 𝔠 h).1,
    gOne k m F L 𝔠 h, fun D N c l hD N1 hN => ?_⟩
  choose z hz using fun v => root (L v) (he v) c
  obtain ⟨F', a, b, x⟩ := fricke k m F L D N _ z hD N1 fun v => ⟨(hN v).trans (h v), ⟨.inr c, by rw [← h v]; exact l v⟩, hz v⟩
  obtain ⟨L'⟩ := Classical.nonempty_pi.2 (s_space k m F').1
  obtain ⟨p, hp⟩ := Ideal.exists_maximal (𝓞 k)
  refine ⟨F', a, (b _ (L' ⟨p, hp.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField k)⟩)).2.1.resolve_left F'.cusp.ne, fun v => ?_,
    s_gLeast least k m F' L' 𝔠 fun v => (h v).trans (b v _).1.symm, x⟩
  have := (b v (L' v)).2.2
  rwa [(b v _).1, ← h v] at this

end GeneralLinearForms.Newforms
