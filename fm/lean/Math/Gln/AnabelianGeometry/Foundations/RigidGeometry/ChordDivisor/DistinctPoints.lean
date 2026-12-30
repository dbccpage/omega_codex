import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.ChordDivisor.Statement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.ChordDivisor.Part01
import Gln.AnabelianGeometry.Foundations.RigidGeometry.ChordDivisor.DiscCentre
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

open ValuationOrderLemmas (ord)
section U2MC7
variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F B : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F]
  [Algebra Ω F] [NormedField B] [Algebra κ B] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {Y : TiltedEllipticCover E B}
  {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C}

theorem place_value_cast_iff (U : TiltedModelCover X Y) {p i : Fin M.n} (hp : p = i) (Q : HPlace B (U.L p)) (f : ∀ p, U.L p) (c : B) :
    Val (hp ▸ Q) (f i) c ↔ Val Q (f p) c := by
  subst hp; rfl

theorem place_eq_cast_of_unique_above (U : TiltedModelCover X Y) {p i : Fin M.n} (hp : p = i) (Q : HPlace B (U.L i)) (Wp : HPlace κ (M.Fb i))
    (hQc : Q.1.comap (algebraMap (M.Fb i) (U.L i)) = Wp.1) (Q₀ : HPlace B (U.L p)) (W₀ : HPlace κ (M.Fb p))
    (h0 : Q₀.1.comap (algebraMap (M.Fb p) (U.L p)) = W₀.1) (hh : HEq W₀ Wp)
    (huniq : ∀ Q₁ Q₂ : HPlace B (U.L p), Q₁.1.comap (algebraMap (M.Fb p) (U.L p)) = W₀.1 →
      Q₂.1.comap (algebraMap (M.Fb p) (U.L p)) = W₀.1 → Q₁ = Q₂) : Q = hp ▸ Q₀ := by
  subst hp
  have := eq_of_heq hh
  subst this
  exact huniq _ _ hQc h0

theorem pole_eq_disc_centre (hX1 : X1) (U : TiltedModelCover X Y) {i : Fin M.n} {x y : F} {x' y' : S.K} {e : Fin (r + 1) → ℕ}
    (hx : x ∈ IntegralOverChart b M.t) (hx' : ‖x' - X.ex x‖ ≤ ρ) (hy' : ‖y' - X.ex y‖ ≤ ρ) (hSh : IsModelMapWithOrders E S x' y' e)
    (Q : HPlace B (U.L i)) (hQ : algebraMap _ (U.L i) (M.red i x) ∉ Q.1) :
    ∃ j, ∃ hp : (X.w j).1 = i, 0 < e j ∧ Q = hp ▸ U.Q j 0 := by
  let W : ValuationSubring (M.Fb i) := Q.1.comap (algebraMap (M.Fb i) (U.L i))
  have hk : ∀ c : κ, algebraMap κ (M.Fb i) c ∈ W := fun c => by
    show algebraMap (M.Fb i) (U.L i) (algebraMap κ (M.Fb i) c) ∈ Q.1
    rw [(U.xt.1 i).2.2.2.2.2.2.2.2 c]; exact Q.2.1 _
  have hxW : M.red i x ∉ W := hQ
  have hne : W ≠ ⊤ := fun h => hxW (h ▸ ValuationSubring.mem_top _)
  let Wp : HPlace κ (M.Fb i) := ⟨W, hk, hne⟩
  have htW : M.red i M.t ∉ W := fun h =>
    hxW (red_mem_valuationSubring_of_isIntegral i W hk (coordinate_mem_valuationRing M i) h hx (mem_part_ring_of_integralOverChart M i x hx))
  obtain ⟨j, hj⟩ := (X.pl.2.2.2.1 ⟨i, Wp⟩).1 htW
  have hp : (X.w j).1 = i := congrArg Sigma.fst hj
  have hh : HEq (X.w j).2 Wp := (Sigma.ext_iff.1 hj).2
  obtain ⟨φ, -, hall⟩ := (hX1 l κ (M.Fb (X.w j).1) B (U.L (X.w j).1) (U.xt.1 _)).1
  have hQ0 := place_eq_cast_of_unique_above U hp Q Wp rfl (U.Q j 0) (X.w j).2 (comap_disc_centre_eq U j) hh
    (fun Q₁ Q₂ h₁ h₂ => (hall (X.w j).2).1.unique h₁ h₂)
  refine ⟨j, hp, ?_, hQ0⟩
  by_contra he
  have he0 : e j = 0 := by omega
  obtain ⟨-, -, hneg, -, -⟩ := expansion_coeff_bounds_of_pole_orders hx' hy' hSh j
  have hv := (U.pt j 0 (by simp)).2 x (mem_part_ring_of_integralOverChart M _ x hx) (fun n hn => hneg n (by rw [he0]; simpa using hn))
  have hv' := (place_value_cast_iff U hp (U.Q j 0) (fun p => algebraMap (M.Fb p) (U.L p) (M.red p x)) _).2 hv
  rw [← hQ0] at hv'
  exact hQ (LtL_E2_A.val_mem _ hv')

theorem point_and_order_at_disc_centre (U : TiltedModelCover X Y) (hY : LocalSeriesLemmaMu) {i : Fin M.n} {j : Fin (r + 1)} (hp : (X.w j).1 = i) {x y : F}
    {x' y' : S.K} {e : Fin (r + 1) → ℕ} (hx : x ∈ IntegralOverChart b M.t) (hx' : ‖x' - X.ex x‖ ≤ ρ) (hy' : ‖y' - X.ex y‖ ≤ ρ)
    (hSh : IsModelMapWithOrders E S x' y' e) (he : 0 < e j) {uL : PtL (algebraMap κ B a) (U.L i)}
    (hco : HasAffineCoordinates₂ uL (algebraMap _ (U.L i) (M.red i x)) (algebraMap _ (U.L i) (M.red i y))) (hN : IsNonconstantPoint (algebraMap κ B a) uL) :
    vp (algebraMap κ B a) uL (hp ▸ U.Q j 0) = 0 ∧ LtL_E3_B.FibreDivisor₂ (algebraMap κ B a) uL 0 (hp ▸ U.Q j 0) = e j := by
  subst hp
  have hXt := U.xt.1 (X.w j).1
  have hF : IsFunField B (U.L (X.w j).1) := hXt.2.2.2.2.2.2.1
  have : IsAlgClosed B := hXt.2.2.2.2.1
  have hok : IsLegendreParameter (algebraMap κ B a) := ok_algebraMap_of_ok E.ok.2.1.1
  obtain ⟨-, -, hxn, hxy⟩ := orders_at_pole_disc_centre U hY j hx hx' hy' hSh he hco
  have hvp : vp (algebraMap κ B a) uL (U.Q j 0) = 0 := by
    obtain ⟨h, rfl⟩ := hco
    exact (LtL_E3_A.pointValue_eq_zero_iff_pole hF hok h _).2 hxn
  refine ⟨hvp, ?_⟩
  have h0 : ct (algebraMap κ B a) (0 : Pt (algebraMap κ B a)) = (0 : PtL (algebraMap κ B a) (U.L (X.w j).1)) :=
    LtL_E2_A.im_zero' _ _
  have hco' : HasAffineCoordinates₂ (uL - ct (algebraMap κ B a) 0) (algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 x))
      (algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 y)) := by rw [h0, sub_zero]; exact hco
  rw [LtL_E3_B.EP_eq_ord_of_vp_eq _ hF hok hN hvp hco', hxy]

theorem disc_place_injective (U : TiltedModelCover X Y) {i : Fin M.n} {j j' : Fin (r + 1)} (hp : (X.w j).1 = i) (hp' : (X.w j').1 = i)
    {z z' : B} (hz : ‖z‖ < 1) (hz' : ‖z'‖ < 1) (h : hp ▸ U.Q j z = hp' ▸ U.Q j' z') : j = j' ∧ z = z' := by
  by_cases hjj : j = j'
  · subst hjj
    refine ⟨rfl, ?_⟩
    have h' : U.Q j z = U.Q j z' := by subst hp; exact h
    have v1 := value_ta_at_disc_point U j hz
    have v2 := value_ta_at_disc_point U j hz'
    rw [← h'] at v2
    exact LtL_E2_A.val_unique _ v1 v2
  · exfalso
    obtain ⟨a0, v, v', hv, hv', hvv⟩ := exists_function_separating_disc_points U hjj hz hz'
    have t1 := (place_value_cast_iff U hp (U.Q j z) (fun p => algebraMap (M.Fb p) (U.L p) (M.red p a0)) v).2 hv
    have t2 := (place_value_cast_iff U hp' (U.Q j' z') (fun p => algebraMap (M.Fb p) (U.L p) (M.red p a0)) v').2 hv'
    rw [h] at t1
    exact hvv (LtL_E2_A.val_unique _ t1 t2)
end U2MC7
end PadicSections.G.LocalCurveModels
