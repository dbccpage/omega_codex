import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.CommonPower
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.SameResidue
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordFunctionClass.Part01
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section PXU
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
theorem gaussModel_red_mul₅ (M : GaussModel b F) (i : Fin M.n) {z₁ z₂ : F} (h₁ : z₁ ∈ M.V i) (h₂ : z₂ ∈ M.V i) :
    M.red i (z₁ * z₂) = M.red i z₁ * M.red i z₂ := by
  rw [red_eq_residue_of_mem₃ M i _ (mul_mem h₁ h₂), red_eq_residue_of_mem₃ M i _ h₁, red_eq_residue_of_mem₃ M i _ h₂, ← map_mul]; rfl
theorem gaussModel_red_sub₃ (M : GaussModel b F) (i : Fin M.n) {z₁ z₂ : F} (h₁ : z₁ ∈ M.V i) (h₂ : z₂ ∈ M.V i) :
    M.red i (z₁ - z₂) = M.red i z₁ - M.red i z₂ := by
  rw [red_eq_residue_of_mem₃ M i _ ((M.V i).sub_mem h₁ h₂), red_eq_residue_of_mem₃ M i _ h₁, red_eq_residue_of_mem₃ M i _ h₂, ← map_sub]; rfl
theorem gaussModel_red_one₄ (M : GaussModel b F) (i : Fin M.n) : M.red i 1 = 1 := by
  rw [red_eq_residue_of_mem₃ M i _ (M.V i).one_mem, ← map_one (M.R i)]; rfl
theorem red_c (M : GaussModel b F) (i : Fin M.n) (c : b.O) : M.red i (algebraMap Ω F c) = algebraMap κ (M.Fb i) (b.r c) := by
  have hc : algebraMap Ω F c ∈ M.V i := const_mem_partValuationRing M i c
  rw [red_eq_residue_of_mem₃ M i _ hc]
  exact (M.rd i).2.2.2 c _
theorem red_curve (M : GaussModel b F) (i : Fin M.n) (c₀ : b.O) {x y : F} (hx : x ∈ M.V i) (hy : y ∈ M.V i) :
    M.red i (y * y - x * (x - 1) * (x - algebraMap Ω F c₀)) =
      M.red i y * M.red i y - M.red i x * (M.red i x - 1) * (M.red i x - algebraMap κ (M.Fb i) (b.r c₀)) := by
  have hc : algebraMap Ω F c₀ ∈ M.V i := const_mem_partValuationRing M i c₀
  have h1 := (M.V i).one_mem
  rw [gaussModel_red_sub₃ M i (mul_mem hy hy) (mul_mem (mul_mem hx ((M.V i).sub_mem hx h1)) ((M.V i).sub_mem hx hc)),
    gaussModel_red_mul₅ M i hy hy, gaussModel_red_mul₅ M i (mul_mem hx ((M.V i).sub_mem hx h1)) ((M.V i).sub_mem hx hc),
    gaussModel_red_mul₅ M i hx ((M.V i).sub_mem hx h1), gaussModel_red_sub₃ M i hx h1, gaussModel_red_sub₃ M i hx hc, gaussModel_red_one₄, red_c]
theorem legendre_equation_iff {K : Type} [Field K] (a X Y : K) : (LegendreAffineCurve a).Equation X Y ↔ Y * Y = X * (X - 1) * (X - a) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [LegendreAffineCurve]
  constructor <;> intro h <;> linear_combination h
theorem gaussModel_red_zero₃ (M : GaussModel b F) (i : Fin M.n) : M.red i 0 = 0 := by
  rw [red_eq_residue_of_mem₃ M i _ (M.V i).zero_mem]
  exact map_zero (M.R i)
theorem legendre_equation_red_of_same_part (M M' : GaussModel b F) (i : Fin M.n) (j : Fin M'.n) (hji : M'.V j = M.V i) (c₀ : b.O) {x y : F} (hx : x ∈ M.V i) (hy : y ∈ M.V i)
    (h : M.red i y * M.red i y = M.red i x * (M.red i x - 1) * (M.red i x - algebraMap κ (M.Fb i) (b.r c₀))) :
    M'.red j y * M'.red j y = M'.red j x * (M'.red j x - 1) * (M'.red j x - algebraMap κ (M'.Fb j) (b.r c₀)) := by
  have hc : algebraMap Ω F c₀ ∈ M.V i := const_mem_partValuationRing M i c₀
  have hf : y * y - x * (x - 1) * (x - algebraMap Ω F c₀) ∈ M.V i :=
    sub_mem (mul_mem hy hy) (mul_mem (mul_mem hx (sub_mem hx (M.V i).one_mem)) (sub_mem hx hc))
  have h0 : M.red i (y * y - x * (x - 1) * (x - algebraMap Ω F c₀)) = M.red i 0 := by
    rw [red_curve M i c₀ hx hy, gaussModel_red_zero₃, h, sub_self]
  have hx' : x ∈ M'.V j := hji ▸ hx
  have hy' : y ∈ M'.V j := hji ▸ hy
  have h1 := red_eq_of_red_eq_of_same_part M' M j i hji.symm _ 0 (hji ▸ hf) (M'.V j).zero_mem h0
  rw [red_curve M' j c₀ hx' hy', gaussModel_red_zero₃] at h1
  exact sub_eq_zero.1 h1
end PXU
theorem tracesTermwisePrimePower_holds (h0 : M0) (h2 : M2) (h7 : M7) (hTC : TraceAlongCurveMapStatement) : TracesTermwisePrimePower := by
  intro l _ Ω κ F _ _ _ _ b k τ a ε M r E _ _ p q i v c₀ c M' x y xc yc hA hS hc₀ hff hL hMod
  subst hc₀
  obtain ⟨-, hcom, hV, ⟨pc, hpc⟩, jumpPattern_of_ne⟩ := hMod
  have hN : ∀ ι, ∃ N : GaussModel b (E ι), N.t = p ι M.t ∧ 0 < N.n := fun ι =>
    ((h0 l Ω (E ι)).2 κ b).2.2 (p ι M.t) (hff ι) (transcendental_algHom_apply (p ι) M.ff.2.1)
  choose N hNt _ using hN
  have hj : ∀ ι (i' : Fin (N ι).n), ∃ j, M'.V j = ((N ι).V i').comap (q ι).toRingHom := fun ι i' => by
    obtain ⟨j, hj⟩ := hcom ι ((N ι).V i') (by rw [← hNt ι]; exact ((N ι).ff.2.2.2 _).2 ⟨i', rfl⟩)
    exact ⟨j, hj⟩
  choose jf hjf using hj
  have hqx : ∀ ι i', q ι x ∈ (N ι).V i' := fun ι i' => by
    have := (hV (jf ι i')).1
    rw [hjf] at this
    exact this
  have hqy : ∀ ι i', q ι y ∈ (N ι).V i' := fun ι i' => by
    have := (hV (jf ι i')).2
    rw [hjf] at this
    exact this
  have hEqM : M.red i y * M.red i y = M.red i x * (M.red i x - 1) * (M.red i x - algebraMap κ (M.Fb i) (b.r c₀)) := by
    obtain ⟨-, -, hns, -⟩ := hL
    exact (legendre_equation_iff _ _ _).1 hns.1
  have hEqM' : ∀ j : Fin M'.n, M'.red j y * M'.red j y = M'.red j x * (M'.red j x - 1) * (M'.red j x - algebraMap κ (M'.Fb j) (b.r c₀)) := by
    intro j
    by_cases hji : M'.V j = M.V i
    · exact legendre_equation_red_of_same_part M M' i j hji c₀ hL.1 hL.2.1 hEqM
    · rw [(jumpPattern_of_ne j hji).1, (jumpPattern_of_ne j hji).2]
      obtain ⟨hns, -⟩ := hpc
      have := (legendre_equation_iff _ _ _).1 hns.1
      have e := congrArg (algebraMap κ (M'.Fb j)) this
      simp only [map_mul, map_sub, map_one] at e
      exact e
  have hEqN : ∀ ι i', (N ι).red i' (q ι y) * (N ι).red i' (q ι y) =
      (N ι).red i' (q ι x) * ((N ι).red i' (q ι x) - 1) * ((N ι).red i' (q ι x) - algebraMap κ ((N ι).Fb i') (b.r c₀)) := by
    intro ι i'
    obtain ⟨q', hq', -⟩ := (h7 l Ω κ (E ι) b (N ι) F M' (q ι) i').2 (jf ι i') (hjf ι i').symm
    rw [hq' x, hq' y]
    have e := congrArg q' (hEqM' (jf ι i'))
    simp only [map_mul, map_sub, map_one, AlgHom.commutes] at e
    exact e
  have h2ne : ∀ (L : Type) [Field L] [Algebra κ L], (2 : L) ≠ 0 := fun L _ _ => by
    have := (map_ne_zero (algebraMap κ L)).2 hS.1.1
    rwa [map_ofNat] at this
  have hns : ∀ ι i', (LegendreAffineCurve (algebraMap κ ((N ι).Fb i') (b.r c₀))).Nonsingular ((N ι).red i' (q ι x)) ((N ι).red i' (q ι y)) := fun ι i' =>
    legendre_nonsingular_of_equation₂ (h2ne _) (by simpa using hS.1.2.1) (by
      intro h1; apply hS.1.2.2; exact (algebraMap κ ((N ι).Fb i')).injective (by rw [h1, map_one]))
      (by rw [sq]; exact hEqN ι i')
  have HT := fun (ι : Fin r) (i₀ : Fin M.n) => hTC l Ω κ F b M (E ι) (N ι) (p ι) c₀ ε i₀
    (fun i' => WeierstrassCurve.Affine.Point.some _ _ (hns ι i')) (fun _ => q ι x) (fun _ => q ι y) hS (hNt ι)
    (fun i' => ⟨hqx ι i', hqy ι i', by unfold HasAffineCoordinates₂; exact ⟨_, rfl⟩⟩)
  choose uu xx yy mm pp δδ hδδ hLL hEv using HT
  let δm : NNReal := Finset.univ.sup fun σ : Fin r × Fin M.n => (⟨max (δδ σ.1 σ.2) 0, le_max_right _ _⟩ : NNReal)
  have hδm : (δm : ℝ) < 1 := by
    have : δm < 1 := (Finset.sup_lt_iff (by exact zero_lt_one)).2 fun σ _ =>
      NNReal.coe_lt_coe.1 (by exact max_lt (hδδ σ.1 σ.2) zero_lt_one)
    exact_mod_cast this
  have hδle : ∀ ι i₀, δδ ι i₀ ≤ δm := fun ι i₀ => by
    have : (⟨max (δδ ι i₀) 0, le_max_right _ _⟩ : NNReal) ≤ δm :=
      Finset.le_sup (f := fun σ : Fin r × Fin M.n => (⟨max (δδ σ.1 σ.2) 0, le_max_right _ _⟩ : NNReal)) (Finset.mem_univ (ι, i₀))
    exact (le_max_left _ _).trans (by exact_mod_cast this)
  have hfin : ∀ σ : Fin r × Fin M.n, {W : HPlace κ (M.Fb σ.2) | ¬ (∀ (Q : HPlace Ω F) (E' : HDiv Ω (E σ.1)), M.PlaceReducesTo₂ Q ⟨σ.2, W⟩ → ZarhinThetaJacobians.IsDivisorPullback₂ (p σ.1) (Finsupp.single Q 1) E' → ∃ pt : HPlace Ω (E σ.1) → Pt (b.j c₀), (∀ Q' ∈ E'.support, ∀ w, (N σ.1).PlaceReducesTo₂ Q' w → IsNearValues b Q' (q σ.1 x) (q σ.1 y) (δδ σ.1 σ.2) (pt Q')) ∧ IsNearValues b Q (xx σ.1 σ.2) (yy σ.1 σ.2) (δδ σ.1 σ.2) (l ^ mm σ.1 σ.2 • (E'.sum fun Q' n => n • pt Q') + pp σ.1 σ.2))}.Finite := fun σ => Filter.eventually_cofinite.1 (hEv σ.1 σ.2)
  refine ⟨uu, xx, yy, mm, pp, δm, ⋃ σ : Fin r × Fin M.n, (fun W => (⟨σ.2, W⟩ : M.SpecialFibrePlace)) '' {W : HPlace κ (M.Fb σ.2) | ¬ (∀ (Q : HPlace Ω F) (E' : HDiv Ω (E σ.1)), M.PlaceReducesTo₂ Q ⟨σ.2, W⟩ → ZarhinThetaJacobians.IsDivisorPullback₂ (p σ.1) (Finsupp.single Q 1) E' → ∃ pt : HPlace Ω (E σ.1) → Pt (b.j c₀), (∀ Q' ∈ E'.support, ∀ w, (N σ.1).PlaceReducesTo₂ Q' w → IsNearValues b Q' (q σ.1 x) (q σ.1 y) (δδ σ.1 σ.2) (pt Q')) ∧ IsNearValues b Q (xx σ.1 σ.2) (yy σ.1 σ.2) (δδ σ.1 σ.2) (l ^ mm σ.1 σ.2 • (E'.sum fun Q' n => n • pt Q') + pp σ.1 σ.2))},
    hδm, Set.finite_iUnion fun σ => (hfin σ).image _, hLL, ?_⟩
  intro i₀ W hW Q hQ ι D' hD'
  have hW' : ¬ ¬ _ := fun h => hW (Set.mem_iUnion.2 ⟨(ι, i₀), W, h, rfl⟩)
  obtain ⟨pt, hsupp, hnp⟩ := (not_not.1 hW') Q D' hQ hD'
  refine ⟨pt, fun Q' hQ' => ?_, np_of_radius_le hnp (hδle ι i₀)⟩
  obtain ⟨w, hw⟩ := (h2 l Ω κ (E ι) b (N ι)).2.1 Q'
  exact np_of_radius_le (hsupp Q' hQ' w hw) (hδle ι i₀)
end PadicSections.G.LocalCurveModels
