import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.HilbertModel
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.RadialAverage
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate InnerProductSpace Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.Coef
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.GlobalFlathSymplectic AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification EisensteinContinuation.N RankinSelbergTheory RankinSelbergTheory.WhittakerModels
theorem integral_eq_smoothing_mul {K : Type} [Field K] [NumberField K] {m : ℕ} (ν : Measure (RankinSelbergTheory.ArchimedeanGL₃ K m)) (a : ArchimedeanMatrixAlgebra₂ K m → ℂ) (f F : RankinSelbergTheory.ArchimedeanGL₃ K m → ℂ)
    (g : RankinSelbergTheory.ArchimedeanGL₃ K m) (c : ℂ) (h : ∀ x, F x = f (g * x) * c) : ∫ x, a (rI x) * F x ∂ν = sm ν a f g * c := by
  unfold sm; simp only [h, ← mul_assoc]; exact integral_mul_const _ _
set_option maxHeartbeats 1000000 in
theorem coefI : SectionCoefficientVector := by
  intro K _ _ m π e u l z ν hn hu hI hν
  have sc : ScOf := _root_.RankinSelbergTheory.S1.scOf
  obtain ⟨D, h, W, M, Mm, fm, hL2⟩ := exists_hilbert_model_with_L2_pairing hn hu false ν
  obtain ⟨μ', _, ca⟩ := M.compactApproximateIdentity₂
  obtain ⟨⟨E1, hE⟩, -⟩ := unitaryFlathProperty_holds _ _ _ _ StrongMultiplicityOne₂.flI (tE D h) μ' ca
  obtain ⟨ip, P⟩ := (unitaryFlathProperty_holds _ _ _ _ StrongMultiplicityOne₂.flI (tE D h) μ' ca).2 E1 (GlobalFlathSymplectic.hom_ne_bot_of_multiplicitySpace_ne_bot hE)
  have := E1.nontriv
  obtain ⟨x1, hx1⟩ := exists_ne (0 : E1.E)
  obtain ⟨b0, tb, x0⟩ := ex_t (ν := ν) hx1
  obtain ⟨κ, a0, t0, n0⟩ := M.nz hn hE x0
  have hΛ := M.wf E1 κ
  have F := M.fac sc hn hu (GlobalFlathSymplectic.hom_ne_bot_of_multiplicitySpace_ne_bot hE) hΛ t0 n0
  obtain ⟨rp, hr⟩ := M.rp
  obtain ⟨lf, l0, hl⟩ := M.core hr sc hn hu hE hΛ t0 n0
  obtain ⟨Φ0, -, e0, -, w0⟩ := hl a0 _ t0
  obtain ⟨-, g2⟩ := fin_fac (b := false) P.adm P.irr ⟨ip, P.pd.1, P.pd.2, P.inv⟩ l0 e0 n0 fun y k => by
    simpa only [inv_one, one_mul] using w0 y 1 k
  obtain ⟨W0, p0, q0⟩ := RankinSelbergTheory.CuspidalMatrixCoefficients.ex_one (b := false) (π := π) fun v => C4.ψf v ▸ (C4.gw (facEx sc) hn hu v).inv
  obtain ⟨y, hy⟩ := g2 W0 p0
  have y0 : ip y y ≠ 0 := fun zz => by
    have := P.pd.1 y (by rintro rfl; simpa [q0] using hy 1)
    rw [zz] at this; exact lt_irrefl _ this
  have y_injective : ∀ v, y.1 v = 0 → v = 0 := fun v hv => by
    have := P.inner_eq y y v v
    rw [hv, inner_zero_left, eq_comm, mul_eq_zero, or_iff_right y0] at this
    exact inner_self_eq_zero.1 this
  obtain ⟨x, fx, xne, sx, hcoef⟩ := coefE1 hI D h hE
  obtain ⟨a1, t1, n1⟩ := ex_t (ν := ν) xne
  obtain ⟨a2, t2, n2⟩ := ex_t (ν := ν) n1
  obtain ⟨a3, t3, n3⟩ := ex_t (ν := ν) n2
  obtain ⟨x', hx'⟩ : ∃ x', x' = ∫ g, a1 (rI g) • E1.ρ g x ∂ν := ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ X2, X2 = ∫ g, a2 (rI g) • E1.ρ g x' ∂ν := ⟨_, rfl⟩
  rw [← hx'] at n1 n2 n3
  rw [← hX2] at n2 n3
  obtain ⟨Φ, f1, -, f2, f3⟩ := hl a2 x' t2
  rw [← hX2] at f1
  have gd : Gd ν E1 x' := ⟨fun g => a1 (rI g), x, tc t1, hx'⟩
  obtain ⟨w0, hw0⟩ : ∃ w0 : RankinSelbergTheory.ArchimedeanGL₃ K m → ℂ, ∀ g, w0 g = W (archimedeanConvolutionOperator ν (tE D h) (fun y => a2 (rI (g⁻¹ * y))) (κ.1 x')) :=
    ⟨_, fun g => rfl⟩
  have cw0 : Continuous w0 := (F.2 a2 x' t2).1.congr fun g => (hw0 g).symm
  have key : ∀ y', ∃ ψ : π.1, IsSmoothBoundedCuspidal ψ.1 ∧ D.i ψ = y'.1 (∫ g, a3 (rI g) • E1.ρ g X2 ∂ν) ∧
      ∀ g k, PartialWhittakerCoefficient (χb K false) 1 ψ.1 (g, k) = sm ν a3 w0 g * lf (IntertwinerRepresentation E1 (tE D h) k y') := fun y' => by
    obtain ⟨ψ, e1, e2⟩ := M.conv _ (tc t3) (Φ y')
    obtain ⟨U, Uo, hU⟩ := (f2 (.inl gd) y').lev
    have hs : IsSmoothBoundedCuspidal (fun g => ∫ x, a3 (rI x) * (Φ y').1 (g * (x, 1)) ∂ν) := sc K m π hn hu ν hν _ (Φ y').2 U Uo hU a3 t3
    have e1' : ψ.1 = fun g => ∫ x, a3 (rI x) * (Φ y').1 (g * (x, 1)) ∂ν := e1
    refine ⟨ψ, by rw [e1']; exact hs, ?_, fun g k => ?_⟩
    · rw [e2, f1, oT_intertwiner_eq_integral y' (tc t3)]
    · have hw := WK_integral_mul_archimedean_convolution (χ := χb K false) (additiveCharacter_property false) ν (η := fun x => a3 (rI x)) (tc t3).1 (tc t3).2
        (φ := (Φ y').1) (π.cont (Φ y').2) 1 (g, k)
      rw [e1']
      refine hw.trans (integral_eq_smoothing_mul ν a3 w0 _ g _ fun x => ?_)
      have e4 : ((g, k) : G K m) * (x, 1) = (g * x, k) := Prod.ext rfl (mul_one k)
      exact (congrArg _ e4).trans ((f3 y' (g * x) k).trans (congrArg (· * _) (hw0 (g * x)).symm))
  obtain ⟨ψ3, -, i3, wk3⟩ := key y
  have wne : sm ν a3 w0 ≠ 0 := fun hw => by
    have z : ψ3 = 0 := Subtype.ext (eq_zero_of_WK_eq_zero hn (additiveCharacter_property false) ψ3.2 fun q => by
      rw [show q = (q.1, q.2) from rfl, wk3, hw]; simp)
    exact n3 (y_injective _ (i3.symm.trans (by rw [z, map_zero])))
  have fac : Fac false π (sm ν a3 w0) := fun W' hW' => by
    obtain ⟨y', hy'⟩ := g2 W' hW'
    obtain ⟨ψ, s, -, wk⟩ := key y'
    exact ⟨ψ.1, ψ.2, s, funext fun q => (wk q.1 q.2).trans (congrArg _ (hy' q.2))⟩
  refine ⟨(Φ y).1, sm ν a2 (sm ν a1 fx), a3, sm ν a3 w0, W0, Mm, f2 (.inl gd) y, section_smoothing ν (section_smoothing ν sx t1) t2, t3,
    continuous_smoothing ν t3 cw0, wne, fac, q0, fun g α => ?_, fm, ?_⟩
  · exact integral_eq_smoothing_mul ν a3 w0 _ g _ fun x => (f3 y (g * x) α).trans (congrArg₂ (· * ·) (hw0 (g * x)).symm (hy α))
  refine kap D h hL2 y.1 y.2.1 y0 (P.inner_eq y y) (f2 (.inl gd) y) (f1 y) fun z' hz' => ?_
  obtain ⟨U, F₀, cF, Uz, hU⟩ := hcoef z' hz'
  refine ⟨U, F₀, cF, Uz, ?_⟩
  rw [hX2]
  refine coef_step cF (section_smoothing ν sx t1).1 t2 ?_
  rw [hx']
  exact coef_step cF sx.1 t1 hU
end ArchimedeanWhittakerTheory.Coef
