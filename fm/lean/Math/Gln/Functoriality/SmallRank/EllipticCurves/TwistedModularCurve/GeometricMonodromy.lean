import Mathlib
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NodalReduction
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.FormalGroup
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.GenericCurve
section
open Polynomial Matrix EllipticTateModule
open scoped Classical
noncomputable section
namespace MoretBaillyTheory
namespace TwistedCurveLemmas
theorem eval_zero_eq_zero_of_odd {F : Type} [Field F] [CharZero F] (q : F[X]) (h : q.comp (-X) = -q) : q.eval 0 = 0 := by
  have := congrArg (eval 0) h
  simp only [eval_comp, eval_neg, eval_X, neg_zero] at this
  exact self_eq_neg.1 this

variable {F : Type} [Field F] {Fb : Type} [Field Fb] [Algebra F Fb] {W : WeierstrassCurve F[X]}
theorem eval2_zero_eq_algebraMap_eval (q : F[X]) : eval₂ (algebraMap F Fb) 0 q = algebraMap F Fb (q.eval 0) := by
  rw [← eval₂_at_apply, map_zero]

theorem specialisation_zero₂ [CharZero F] (w : Fam W) : spc Fb W 0 = ⟨0, 0, 0, -1, 0⟩ := by
  ext <;> simp only [spc, WeierstrassCurve.map, coe_eval₂RingHom, eval2_zero_eq_algebraMap_eval]
  · simp [w.a₁]
  · simp [eval_zero_eq_zero_of_odd _ w.s₂]
  · simp [w.a₃]
  · simp [w.z₄]
  · simp [eval_zero_eq_zero_of_odd _ w.s₆]

theorem gen_map (g : AlgClosureRatFunc Fb ≃+* AlgClosureRatFunc Fb) (hg : ∀ q : F[X], g (algebraMap Fb[X] (AlgClosureRatFunc Fb) (q.map (algebraMap F Fb))) =
    algebraMap Fb[X] (AlgClosureRatFunc Fb) (q.map (algebraMap F Fb))) : (gen Fb W).map (g : AlgClosureRatFunc Fb →+* AlgClosureRatFunc Fb) = gen Fb W := by
  ext <;> exact hg _

theorem gen_neg (w : Fam W) (g : AlgClosureRatFunc Fb ≃+* AlgClosureRatFunc Fb)
    (hg : ∀ q : Fb[X], g (algebraMap Fb[X] (AlgClosureRatFunc Fb) q) = algebraMap Fb[X] (AlgClosureRatFunc Fb) (q.comp (-X)))
    (u : (AlgClosureRatFunc Fb)ˣ) (hu : (u : AlgClosureRatFunc Fb) ^ 2 = -1) :
    (gen Fb W).map (g : AlgClosureRatFunc Fb →+* AlgClosureRatFunc Fb) = (⟨u, 0, 0, 0⟩ : WeierstrassCurve.VariableChange (AlgClosureRatFunc Fb)) • gen Fb W := by
  have k : ∀ q : F[X], g (algebraMap Fb[X] (AlgClosureRatFunc Fb) (q.map (algebraMap F Fb))) =
      algebraMap Fb[X] (AlgClosureRatFunc Fb) ((q.comp (-X)).map (algebraMap F Fb)) := fun q => by
    rw [hg, map_comp]; simp
  have i2 : ((u⁻¹ : (AlgClosureRatFunc Fb)ˣ) : AlgClosureRatFunc Fb) ^ 2 = -1 := by
    rw [Units.val_inv_eq_inv_val, inv_pow, hu, inv_neg, inv_one]
  have i4 : ((u⁻¹ : (AlgClosureRatFunc Fb)ˣ) : AlgClosureRatFunc Fb) ^ 4 = 1 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, i2]; ring
  have i6 : ((u⁻¹ : (AlgClosureRatFunc Fb)ˣ) : AlgClosureRatFunc Fb) ^ 6 = -1 := by
    rw [show 6 = 2 * 3 from rfl, pow_mul, i2]; ring
  ext
  · simp [WeierstrassCurve.variableChange_a₁, gen, w.a₁]
  · rw [WeierstrassCurve.variableChange_a₂, i2]; simp [gen, k, w.s₂]
  · simp [WeierstrassCurve.variableChange_a₃, gen, w.a₃]
  · rw [WeierstrassCurve.variableChange_a₄, i4]; simp [gen, k, w.s₄]
  · rw [WeierstrassCurve.variableChange_a₆, i6]; simp [gen, k, w.s₆]

theorem ex_i [CharZero F] [IsAlgClosure F Fb] (h : ¬ IsSquare (-1 : F)) :
    ∃ (i : Fb) (σ : Fb ≃ₐ[F] Fb), i ^ 2 = -1 ∧ σ i = -i := by
  haveI : IsAlgClosed Fb := IsAlgClosure.isAlgClosed F
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Fb) two_pos
  haveI : IsGalois F Fb := {}
  have : ¬ ∀ σ : Fb ≃ₐ[F] Fb, σ i = i := by
    rw [← InfiniteGalois.mem_range_algebraMap_iff_fixed]
    rintro ⟨a, rfl⟩
    refine h ⟨a, (algebraMap F Fb).injective ?_⟩
    rw [map_mul, ← sq, hi]; simp
  obtain ⟨σ, hσ⟩ := not_forall.1 this
  refine ⟨i, σ, hi, (sq_eq_sq_iff_eq_or_eq_neg.1 ?_).resolve_left hσ⟩
  rw [← map_pow, hi]; simp
end TwistedCurveLemmas
open TwistedCurveLemmas

theorem mon (pm : EllipticTateModule.T.PointMapAdditive) (n1 : EllipticTateModule.T.N1) (nod : MoretBaillyTheory.T.NodalInertiaUnipotent) (placeExtension_holds : MoretBaillyTheory.T.PlacesDetectIntegrality) (dec : MoretBaillyTheory.T.DecompositionGroupsLarge) (inf : MoretBaillyTheory.T.InertiaFieldUnramified₂)
    (grp : MoretBaillyTheory.T.TwoTransvections) (torsionBasisReduction_of : MoretBaillyTheory.T.TorsionBasisReduction) : MoretBaillyTheory.T.GeometricMonodromyStatement := by
  intro F _ _ Fb _ _ _ W hsq w l l' hl hl' o o' ne α hα g hg
  haveI : IsAlgClosed Fb := IsAlgClosure.isAlgClosed F
  haveI : CharZero Fb := charZero_of_injective_algebraMap (algebraMap F Fb).injective
  haveI : CharZero (AlgClosureRatFunc Fb) := charZero_of_injective_algebraMap (alg_inj (K := Fb))
  haveI := Fact.mk hl
  obtain ⟨p₀⟩ := (placeExtension_holds Fb).1 0
  obtain ⟨p₁⟩ := (placeExtension_holds Fb).1 1
  have s0 := specialisation_zero₂ (Fb := Fb) w
  obtain ⟨hΔ, r, hr, -⟩ := torsionBasisReduction_of.2 F Fb W 0 p₀ (by
    rw [s0]; simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈])
  have hE : ∀ h : AlgClosureRatFunc Fb ≃+* AlgClosureRatFunc Fb, Geo h → (gen Fb W).map (h : AlgClosureRatFunc Fb →+* AlgClosureRatFunc Fb) = gen Fb W :=
    fun h G => gen_map h fun q => G _
  have tl : ∀ m, l • α m = 0 := fun m => by
    rw [← map_nsmul, ← map_zero α]; congr 1; funext i; simp
  have ev1 : ∀ q : F[X], (q.map (algebraMap F Fb)).eval 1 = algebraMap F Fb (q.eval 1) := fun q => by
    rw [eval_map, ← eval₂_at_apply, map_one]
  obtain ⟨φ, hφ, ⟨P, hP, mv⟩, un⟩ := unip pm nod inf p₁ hE hΔ (by simp [gen, w.a₁]) (by simp [gen, w.a₃])
    (W.a₂.map (algebraMap F Fb)) (W.a₄.map (algebraMap F Fb)) (W.a₆.map (algebraMap F Fb)) rfl rfl rfl
    (by rw [ev1, w.n₂, map_one]) (by rw [ev1, w.n₄, map_zero]) (by rw [ev1, w.n₆, map_zero])
    (by rw [derivative_map, ev1]; exact (_root_.map_ne_zero _).2 w.d₆) hl hl' o o' ne
    ((n1 _ _ l hΔ hl.ne_zero).2.2 (Nat.cast_ne_zero.2 hl.ne_zero))
  haveI := (n1 _ _ l' hΔ hl'.ne_zero).2.1
  obtain ⟨i, σ, hi, hσ⟩ := ex_i (Fb := Fb) hsq
  obtain ⟨g₁, a₁, -, c₁⟩ := dec Fb 0 p₀ σ.toRingEquiv (mapEquiv σ.toRingEquiv) fun q => by
    have := eval₂_at_apply (p := q) (σ.toRingEquiv : Fb →+* Fb) 0
    rw [map_zero, ← eval_map] at this
    exact this
  obtain ⟨g₂, a₂, b₂, c₂⟩ := dec Fb 0 p₀ (RingEquiv.refl _) (algEquivAevalNegX (R := Fb)).toRingEquiv fun q => by
    show eval 0 (aeval (-X) q) = eval 0 q
    rw [← comp_eq_aeval, eval_comp]; simp
  obtain ⟨f₁, s₁, -⟩ := sc_one pm (W := gen Fb W) g₁ (gen_map g₁ fun q => by
    rw [a₁]; congr 1
    show (q.map _).map _ = _
    rw [Polynomial.map_map]; congr 1; ext x; exact σ.commutes x)
  have i0 : algebraMap Fb[X] (AlgClosureRatFunc Fb) (C i) ≠ 0 := by
    rw [map_ne_zero_iff _ alg_inj, C_ne_zero]; rintro rfl; simp at hi
  have u2 : algebraMap Fb[X] (AlgClosureRatFunc Fb) (C i) ^ 2 = algebraMap Fb[X] (AlgClosureRatFunc Fb) (C (-1)) := by
    rw [← map_pow, ← map_pow, hi]
  obtain ⟨f₂, s₂⟩ := sc_u pm (W := gen Fb W) g₂ (Units.mk0 _ i0) (gen_neg w g₂ (fun q => by
    rw [a₂, comp_eq_aeval]; rfl) _ (by rw [Units.val_mk0, u2]; simp))
  rw [Units.val_mk0, u2, ← map_pow, ← map_pow] at s₂
  obtain ⟨ψ, ⟨⟨h, G, s⟩, t⟩, e⟩ := core grp l o α hα.1
    (fun f hf => (((torsionBasisReduction_of.1 _ _ l hl hΔ).2.2 α hα).2.2 f hf).exists) (TorsionFixingEndomorphisms (gen Fb W) l') (torsionFixing_exists_one _) (torsionFixing_exists_mul _)
    (torsionFixing_exists_inv pm hE _) φ hφ (by obtain ⟨m, rfl⟩ := hα.2 P hP; exact ⟨m, mv⟩) (fun m => un _ (tl m)) f₁ f₂ s₁.1 s₂.1
    (exists_mem_ss_intertwining pm hE _ f₁ g₁ _ a₁ 1 1 (by rw [map_one]; exact s₁)) (exists_mem_ss_intertwining pm hE _ f₂ g₂ _ a₂ _ _ s₂)
    (fun m => anti p₀ (by rw [s0]) (by rw [s0]) r l (fun P hP => hr l P hl.ne_zero hP) σ.toRingEquiv (i ^ 3)
      (by show σ (i ^ 3) = _; rw [map_pow, hσ]; ring) f₁ f₂ g₁ g₂ s₁ s₂ c₁ b₂ c₂ _ (tl m)) g hg
  obtain ⟨f, sf, ef⟩ := sc_one pm h (hE h G)
  refine ⟨h, G, fun m => ?_, fun P hP => ?_⟩
  · rw [one_mulVec, one_mulVec, e, ← ef, s.uniq sf]
  · rw [← ef, ← s.uniq sf, t P hP]
end MoretBaillyTheory
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point EllipticTateModule EllipticTateModule.WeierstrassFormalGroup
open scoped Classical
noncomputable section
namespace MoretBaillyTheory.TorsionPointIntegrality
variable {K : Type} [Field K] {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
  {W : WeierstrassCurve K}

def W1 (hv : HasIntegralCoefficients₃ v W) : WeierstrassCurve v.integer :=
  ⟨⟨W.a₁, hv.1⟩, ⟨W.a₂, hv.2.1⟩, ⟨W.a₃, hv.2.2.1⟩, ⟨W.a₄, hv.2.2.2.1⟩, ⟨W.a₆, hv.2.2.2.2⟩⟩

lemma W1_map (hv : HasIntegralCoefficients₃ v W) : (W1 v hv).map v.integer.subtype = W := by
  cases W; rfl

include v in
lemma hb (hv : HasIntegralCoefficients₃ v W) : v W.b₂ ≤ 1 ∧ v W.b₄ ≤ 1 ∧ v W.b₆ ≤ 1 ∧ v W.b₈ ≤ 1 := by
  have h := W1_map v hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h, map_b₂]; exact ((W1 v hv).b₂).2
  · rw [← h, map_b₄]; exact ((W1 v hv).b₄).2
  · rw [← h, map_b₆]; exact ((W1 v hv).b₆).2
  · rw [← h, map_b₈]; exact ((W1 v hv).b₈).2

lemma valuation_formal_addition_estimates (hv : HasIntegralCoefficients₃ v W) {u1 u2 : K} {r : Γ} (hr : r ≤ 1) (h1 : v u1 ≤ r) (h2 : v u2 ≤ r) :
    v (AdditionPolynomialA W u1 u2 - 1) ≤ r ^ 2 ∧ v (WeierstrassAdditionMiddleCoeff W u1 u2 - 2 * (u1 + u2)) ≤ r ^ 2 := by
  obtain ⟨b2, b4, b6, b8⟩ := hb v hv
  have hq : r ^ 2 ≤ 1 := pow_le_one' hr 2
  have hm : ∀ b x : K, v b ≤ 1 → v x ≤ r ^ 2 → v (b * x) ≤ r ^ 2 := fun b x hb hx => by
    rw [map_mul]; exact (mul_le_mul' hb hx).trans_eq (one_mul _)
  have hσ : v (u1 * u2) ≤ r ^ 2 := by rw [map_mul, sq]; exact mul_le_mul' h1 h2
  have hτ : v (u1 + u2) ≤ 1 := (v.map_add_le h1 h2).trans hr
  have hτσ := hm _ _ hτ hσ
  have hσ2 : v ((u1 * u2) ^ 2) ≤ r ^ 2 := by rw [sq]; exact hm _ _ (hσ.trans hq) hσ
  constructor
  · rw [show AdditionPolynomialA W u1 u2 - 1 = -(W.b₄ * (u1 * u2) + W.b₆ * ((u1 + u2) * (u1 * u2)) + W.b₈ * (u1 * u2) ^ 2) by
      simp only [AdditionPolynomialA]; ring, Valuation.map_neg]
    exact v.map_add_le (v.map_add_le (hm _ _ b4 hσ) (hm _ _ b6 hτσ)) (hm _ _ b8 hσ2)
  · rw [show WeierstrassAdditionMiddleCoeff W u1 u2 - 2 * (u1 + u2) = W.b₂ * (u1 * u2) + W.b₄ * ((u1 + u2) * (u1 * u2)) + W.b₆ * (u1 * u2) ^ 2 by
      simp only [WeierstrassAdditionMiddleCoeff]; ring]
    exact v.map_add_le (v.map_add_le (hm _ _ b2 hσ) (hm _ _ b4 hτσ)) (hm _ _ b6 hσ2)

lemma vAf (hv : HasIntegralCoefficients₃ v W) {u1 u2 : K} {r : Γ} (hr : r < 1) (h1 : v u1 ≤ r) (h2 : v u2 ≤ r) :
    v (AdditionPolynomialA W u1 u2) = 1 := by
  have h := (valuation_formal_addition_estimates v hv hr.le h1 h2).1
  have h' : v (AdditionPolynomialA W u1 u2 - 1) < v (1 : K) := by
    rw [map_one]; exact h.trans_lt (pow_lt_one₀ zero_le hr two_ne_zero)
  rw [show AdditionPolynomialA W u1 u2 = 1 + (AdditionPolynomialA W u1 u2 - 1) by ring, Valuation.map_add_eq_of_lt_left v h', map_one]

lemma core (hv : HasIntegralCoefficients₃ v W) {P Q : Pt W} (hP : E1 v P) (hQ : E1 v Q) {r : Γ} (hr : r < 1)
    (h1 : v (xc P)⁻¹ ≤ r) (h2 : v (xc Q)⁻¹ ≤ r) :
    (P + Q).xRep 0 ≠ 0 ∧ (P - Q).xRep 0 ≠ 0 ∧
    AdditionPolynomialA W (xc P)⁻¹ (xc Q)⁻¹ * ((xc (P + Q))⁻¹ * (xc (P - Q))⁻¹) = ((xc P)⁻¹ - (xc Q)⁻¹) ^ 2 ∧
    AdditionPolynomialA W (xc P)⁻¹ (xc Q)⁻¹ * ((xc (P + Q))⁻¹ + (xc (P - Q))⁻¹) = WeierstrassAdditionMiddleCoeff W (xc P)⁻¹ (xc Q)⁻¹ := by
  obtain ⟨c, e0, e1, e2⟩ := key W P Q (E1_u v hP).2 (E1_u v hQ).2
  have hA := vAf v hv hr h1 h2
  have hA0 : AdditionPolynomialA W (xc P)⁻¹ (xc Q)⁻¹ ≠ 0 := by
    intro h; rw [h, _root_.map_zero] at hA; exact zero_ne_one hA
  rw [← e0] at hA0
  have hp : (P + Q).xRep 0 ≠ 0 := fun h => hA0 (by rw [h]; ring)
  have hm : (P - Q).xRep 0 ≠ 0 := fun h => hA0 (by rw [h]; ring)
  refine ⟨hp, hm, ?_, ?_⟩
  · rw [← e2, ← e0, u_eq (P + Q), u_eq (P - Q)]; field_simp
  · rw [← e1, ← e0, u_eq (P + Q), u_eq (P - Q)]; field_simp; ring

lemma fgAdd (hv : HasIntegralCoefficients₃ v W) {P Q : Pt W} (hP : E1 v P) (hQ : E1 v Q) {r : Γ} (hr : r < 1)
    (h1 : v (xc P)⁻¹ ≤ r) (h2 : v (xc Q)⁻¹ ≤ r) :
    E1 v (P + Q) ∧ E1 v (P - Q) ∧ v (xc (P + Q))⁻¹ ≤ r ∧ v (xc (P - Q))⁻¹ ≤ r := by
  obtain ⟨hp, hm, hD, hB⟩ := core v hv hP hQ hr h1 h2
  have hA := vAf v hv hr h1 h2
  have hab := congrArg v hD
  have hs := congrArg v hB
  rw [map_mul, hA, one_mul] at hab hs
  have hDle : v (((xc P)⁻¹ - (xc Q)⁻¹) ^ 2) ≤ r ^ 2 := by
    rw [map_pow]; exact pow_le_pow_left' (v.map_sub_le h1 h2) 2
  have hBle : v (WeierstrassAdditionMiddleCoeff W (xc P)⁻¹ (xc Q)⁻¹) ≤ r := by
    rw [show WeierstrassAdditionMiddleCoeff W (xc P)⁻¹ (xc Q)⁻¹ = 2 * ((xc P)⁻¹ + (xc Q)⁻¹) + (WeierstrassAdditionMiddleCoeff W (xc P)⁻¹ (xc Q)⁻¹ - 2 * ((xc P)⁻¹ + (xc Q)⁻¹)) by ring]
    refine v.map_add_le ?_ (((valuation_formal_addition_estimates v hv hr.le h1 h2).2).trans (by rw [sq]; exact mul_le_of_le_one_left' hr.le))
    rw [map_mul]; exact (mul_le_mul' (v2 v) (v.map_add_le h1 h2)).trans_eq (one_mul _)
  have l1 := ab1 v (r := r) (hs.trans_le hBle) (hab.trans_le hDle)
  have l2 := ab1 v (r := r) (a := (xc (P - Q))⁻¹) (b := (xc (P + Q))⁻¹) (by rw [add_comm]; exact hs.trans_le hBle)
    (by rw [mul_comm]; exact hab.trans_le hDle)
  exact ⟨E1_of v hp (l1.trans_lt hr), E1_of v hm (l2.trans_lt hr), l1, l2⟩

lemma G_step (hv : HasIntegralCoefficients₃ v W) {P : Pt W} (hP : E1 v P) {n : ℕ} (h0 : G v P n) (h1 : G v P (n + 1)) :
    G v P (n + 2) := by
  obtain ⟨-, -, d0⟩ := h0
  obtain ⟨e1, l1, d1⟩ := h1
  have hr := (E1_u v hP).1
  have hs : (n + 1) • P + P = (n + 2) • P := (succ_nsmul P (n + 1)).symm
  have hd : (n + 1) • P - P = n • P := by rw [succ_nsmul, add_sub_cancel_right]
  obtain ⟨E, -, L, -⟩ := fgAdd v hv e1 hP hr l1 le_rfl
  obtain ⟨-, -, -, hB⟩ := core v hv e1 hP hr l1 le_rfl
  have hA := vAf v hv hr l1 le_rfl
  obtain ⟨eA, eB⟩ := valuation_formal_addition_estimates v hv hr.le l1 le_rfl
  rw [hs] at E L hB
  rw [hd] at hB
  refine ⟨E, L, ?_⟩
  generalize (xc ((n + 2) • P))⁻¹ = a at *
  generalize (xc (n • P))⁻¹ = b at *
  generalize (xc ((n + 1) • P))⁻¹ = c at *
  generalize (xc P)⁻¹ = u at *
  generalize AdditionPolynomialA W c u = A at *
  generalize WeierstrassAdditionMiddleCoeff W c u = B at *
  have h2 : v (2 * (c + u)) ≤ 1 := by
    rw [map_mul]
    exact (mul_le_mul' (v2 v) ((v.map_add_le l1 le_rfl).trans hr.le)).trans_eq (one_mul _)
  have he : v (a + b - 2 * (c + u)) ≤ v u ^ 2 := by
    have h := congrArg v (show A * (a + b - 2 * (c + u)) = (B - 2 * (c + u)) - (A - 1) * (2 * (c + u)) by
      linear_combination hB)
    rw [map_mul, hA, one_mul] at h
    rw [h]
    refine v.map_sub_le eB ?_
    rw [map_mul]
    exact (mul_le_mul' eA h2).trans_eq (mul_one _)
  rw [show a - ((n + 2 : ℕ) : K) ^ 2 * u = (a + b - 2 * (c + u)) - (b - (n : K) ^ 2 * u) +
      2 * (c - ((n + 1 : ℕ) : K) ^ 2 * u) by push_cast; ring]
  refine v.map_add_le (v.map_sub_le he d0) ?_
  rw [map_mul]
  exact (mul_le_mul' (v2 v) d1).trans_eq (one_mul _)

lemma allG (hv : HasIntegralCoefficients₃ v W) {P : Pt W} (hP : E1 v P) (n : ℕ) : G v P n ∧ G v P (n + 1) := by
  induction n with
  | zero =>
    refine ⟨⟨.inl (zero_smul _ _), ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp [xCoord_zero]
    · simp [xCoord_zero]
    · simpa using hP
    · simp
    · simp
  | succ n ih => exact ⟨ih.2, G_step v hv hP ih.1 ih.2⟩

lemma valuation_inv_xCoord_nsmul₂ (hv : HasIntegralCoefficients₃ v W) {P : Pt W} (hP : E1 v P) (n : ℕ) (hn : v (n : K) = 1) :
    v (xc (n • P))⁻¹ = v (xc P)⁻¹ := by
  obtain ⟨-, l, d⟩ := (allG v hv hP n).1
  have hr := (E1_u v hP).1
  rcases eq_or_ne (v (xc P)⁻¹) 0 with h | h
  · rw [h] at l ⊢
    exact le_antisymm l zero_le
  · have h2 : v (xc P)⁻¹ ^ 2 < v (xc P)⁻¹ := by
      rw [sq]; exact mul_lt_of_lt_one_left (zero_lt_iff.mpr h) hr
    have hv2 : v ((n : K) ^ 2 * (xc P)⁻¹) = v (xc P)⁻¹ := by
      rw [map_mul, map_pow, hn, one_pow, one_mul]
    rw [show (xc (n • P))⁻¹ = (n : K) ^ 2 * (xc P)⁻¹ + ((xc (n • P))⁻¹ - (n : K) ^ 2 * (xc P)⁻¹) by ring,
      Valuation.map_add_eq_of_lt_left v (d.trans_lt (h2.trans_eq hv2.symm)), hv2]

end MoretBaillyTheory.TorsionPointIntegrality
end
end
section
open Polynomial Matrix EllipticTateModule
open scoped Polynomial.Bivariate Classical
noncomputable section
namespace MoretBaillyTheory
open TwistedCurvePlaneModel

theorem twistedPlaneModelStrong_of (pm : EllipticTateModule.T.PointMapAdditive) (ti : MoretBaillyTheory.T.UnitOrderTorsionIntegral) (placeExtension_holds : MoretBaillyTheory.T.PlacesDetectIntegrality) (dec : MoretBaillyTheory.T.DecompositionGroupsLarge) (torsionBasisReduction_of : MoretBaillyTheory.T.TorsionBasisReduction)
    (mon : MoretBaillyTheory.T.GeometricMonodromyStatement) (sep : MoretBaillyTheory.T.EquivariantSeparatingFunctions) : MoretBaillyTheory.T.TwistedPlaneModelStrong := by
  intro F _ _ Fb _ _ _ W h1 hW h2 S _ τ hτ l ρ hL β hβ hdet
  have : IsAlgClosed Fb := IsAlgClosure.isAlgClosed F
  have : CharZero Fb := charZero_of_injective_algebraMap (algebraMap F Fb).injective
  have : ∀ i, NeZero (l i) := fun i => ⟨(hL.prime i).ne_zero⟩
  have : CharZero (AlgClosureRatFunc Fb) := by
    have : CharZero (FractionRing Fb[X]) :=
      charZero_of_injective_algebraMap (IsFractionRing.injective Fb[X] (FractionRing Fb[X]))
    exact charZero_of_injective_algebraMap (algebraMap (FractionRing Fb[X]) (AlgClosureRatFunc Fb)).injective
  obtain ⟨c, hc, hinj⟩ := exists_c sep torsionBasisReduction_of hL
    (fun o : Option S => spc Fb W (o.elim 2 fun v => algebraMap F Fb (τ v))) (by
      rintro (_ | v)
      · exact h2
      · exact hτ v)
  have hi2 : Function.Injective (TorsionCoordCombination c : Tp (spc Fb W 2) l → Fb) := hinj none
  have hiτ : ∀ v, Function.Injective (TorsionCoordCombination c : Tp (spc Fb W (algebraMap F Fb (τ v))) l → Fb) :=
    fun v => hinj (some v)
  obtain ⟨p₂⟩ := (placeExtension_holds Fb).1 2
  have hΔ : (gen Fb W).Δ ≠ 0 := (torsionBasisReduction_of.2 F Fb W 2 p₂ h2).1
  have := finite_torsionBasisTuples torsionBasisReduction_of hL.prime hΔ
  have := Fintype.ofFinite (Tp (gen Fb W) l)
  obtain ⟨r₂, R₂, hb₂, hr₂, hy₂, he₂⟩ := exists_R W pm torsionBasisReduction_of hL.prime p₂ h2
  obtain ⟨α₀, hα₀⟩ := hb₂.2 ⟨β, hβ⟩
  have hβα : ∀ i m, r₂ (α₀.1 i m) = β i m := fun i m => by rw [← hr₂, hα₀]
  have hs2 : ∀ σ : Fb ≃ₐ[F] Fb, σ 2 = 2 := fun σ => map_ofNat σ 2
  obtain ⟨Φ, Ψ, hm, hirr, hdvd, H⟩ := main (F := F) placeExtension_holds (TorsionCoordCombination (up c) : Tp (gen Fb W) l → AlgClosureRatFunc Fb)
    (fun α α' h => hb₂.1 (hi2 (by rw [← hy₂, ← hy₂, h]))) (fun a p α => yy_up_mem_valuationRing W ti hΔ c p α) α₀
    (fun h hh α => by
      obtain ⟨α', e⟩ := exists_tw pm torsionBasisReduction_of hL.prime hΔ (ok_gen_of_geo W hh) (fun _ => 1) α
      exact ⟨α', yy_up_eq_apply_of_geo W pm c hh fun i m => by rw [← e]; simp⟩)
    (fun σ => by
      obtain ⟨g, g1, -, g3⟩ := dec Fb 2 p₂ (σ : Fb ≃+* Fb) (Polynomial.mapEquiv (σ : Fb ≃+* Fb)) (fun q => by
        have := hom_eval₂ q (RingHom.id Fb) (σ : Fb →+* Fb) 2
        rw [RingHom.comp_id, map_ofNat, eval₂_id, ← eval_map] at this
        exact this.symm)
      have g1' : ∀ q, g (algebraMap Fb[X] (AlgClosureRatFunc Fb) q) = algebraMap Fb[X] (AlgClosureRatFunc Fb) (q.map (σ : Fb →+* Fb)) := g1
      have hg := isRingHomFixingCurve_generic W σ g g1'
      have hcg : ∀ μ, up c (act ρ σ μ) = g (up c μ) := fun μ => by
        rw [up, up, g1', hc, map_C]
        rfl
      refine ⟨g, g1', fun α => ?_, ?_⟩
      · obtain ⟨α', e⟩ := exists_tw pm torsionBasisReduction_of hL.prime hΔ hg (fun i => ρ i σ) α
        exact ⟨α', yy_eq_apply_of_tw pm ρ σ hg hcg e⟩
      · obtain ⟨α', e⟩ := exists_tw pm torsionBasisReduction_of hL.prime hΔ hg (fun i => ρ i σ) α₀
        choose u hu using fun i =>
          ((torsionBasisReduction_of.1 _ (gen Fb W) (l i) (hL.prime i) hΔ).2.2 _ (α₀.2 i)).1 _ (α'.2 i)
        obtain ⟨h, hh, k⟩ := conj W pm mon hL h1 hW c (fun i => (u i).val) (fun i => by
          have := hdet i σ ((u i).val * (ρ i σ).val) (fun m => by
            rw [one_mulVec, one_mulVec, ← mulVec_mulVec, ← hβα, ← hu, e,
              he₂ g σ hg (ok_spc_of_fixed W σ (hs2 σ)) g3 (l i) _ (NeZero.ne _) (tors _ _), hβα])
          rw [det_mul] at this
          exact ((Matrix.isUnit_iff_isUnit_det _).1 (ρ i σ).isUnit).mul_eq_right.1 this) hu
        exact ⟨h, hh, by rw [← k, yy_eq_apply_of_tw pm ρ σ hg hcg e]⟩)
  have key : ∀ (a : Fb) (ha : (spc Fb W a).Δ ≠ 0) (p : PlaceOverPoint₂ a) (r : Pt (gen Fb W) →+ Pt (spc Fb W a))
      (R : Tp (gen Fb W) l → Tp (spc Fb W a) l), (∀ σ : Fb ≃ₐ[F] Fb, σ a = a) →
      Function.Injective (TorsionCoordCombination c : Tp (spc Fb W a) l → Fb) → Function.Injective R →
      (∀ α i m, (R α).1 i m = r (α.1 i m)) → (∀ α, p.π (TorsionCoordCombination (up c) α) = TorsionCoordCombination c (R α)) →
      ∀ g : ∀ i, Matrix (Fin 2) (Fin 2) (ZMod (l i)), (∀ i, (g i).det = 1) → ∃ b : Fb, ev2 Φ a b = 0 ∧
        ev2 (derivative Ψ) a b ≠ 0 ∧
        ∀ σ : Fb ≃ₐ[F] Fb, (∀ i, Eqv _ ((R α₀).1 i) (g i) σ (ρ i σ).val) → σ b = b := by
    intro a ha p r R hs hi hR hr hy g hg
    obtain ⟨α, e⟩ := exists_torsionBases_mulVec_det_one torsionBasisReduction_of hL.prime hΔ α₀ g hg
    refine ⟨p.π (TorsionCoordCombination (up c) α), (H a p).2.2 α (conj W pm mon hL h1 hW c g hg e),
      (H a p).2.1 (fun s t h => hR (hi (by rw [← hy, ← hy]; exact h))) α, fun σ hσ => ?_⟩
    rw [hy]
    refine (yy_eq_apply_of_tw pm ρ σ (ok_spc_of_fixed W σ (hs σ)) (hc σ) fun i m => ?_).symm
    rw [hr, hr, e, e, ← hr, ← hr]
    exact hσ i m
  refine ⟨Φ, Ψ, hm, hirr, hdvd, ?_, ?_, ?_⟩
  · intro a b ha k0 k1 i
    obtain ⟨p⟩ := (placeExtension_holds Fb).1 a
    obtain ⟨r, R, hb, -, hy, -⟩ := exists_R W pm torsionBasisReduction_of hL.prime p ha
    obtain ⟨α, e, hu⟩ := (H a p).1 b k0 k1
    refine ⟨(R α).1 i, (R α).2 i, fun σ sa sb m => ?_⟩
    obtain ⟨γ, hγ⟩ := exists_tw pm torsionBasisReduction_of hL.prime ha (ok_spc_of_fixed W σ sa) (fun i => ρ i σ) (R α)
    obtain ⟨α', rfl⟩ := hb.2 γ
    have : α' = α := hu α' (by rw [hy, yy_eq_apply_of_tw pm ρ σ (ok_spc_of_fixed W σ sa) (hc σ) hγ, ← hy, e, sb])
    subst this
    rw [one_mulVec, one_mulVec]
    exact hγ i m
  · have := key 2 h2 p₂ r₂ R₂ hs2 hi2 hb₂.1 hr₂ (hy₂ c)
    rw [hα₀] at this
    exact this
  · intro v
    obtain ⟨p⟩ := (placeExtension_holds Fb).1 (algebraMap F Fb (τ v))
    obtain ⟨r, R, hb, hr, hy, -⟩ := exists_R W pm torsionBasisReduction_of hL.prime p (hτ v)
    exact ⟨(R α₀).1, (R α₀).2, key _ (hτ v) p r R (fun σ => σ.commutes _) (hiτ v) hb.1 hr (hy c)⟩
end MoretBaillyTheory
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point EllipticTateModule EllipticTateModule.WeierstrassFormalGroup
open scoped Classical
noncomputable section
namespace MoretBaillyTheory.TorsionPointIntegrality
variable {K : Type} [Field K] {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
  {W : WeierstrassCurve K}

lemma x_int (hv : HasIntegralCoefficients₃ v W) {P : Pt W} {n : ℕ} (hn : v (n : K) = 1) (h0 : n • P = 0) :
    v (xc P) ≤ 1 := by
  by_contra hx
  rw [not_le] at hx
  have hm := valuation_inv_xCoord_nsmul₂ v hv (.inr hx : E1 v P) n hn
  rw [h0, xCoord_zero, inv_zero, _root_.map_zero] at hm
  rw [map_inv₀] at hm
  have hp : v (xc P) ≠ 0 := (zero_lt_one.trans hx).ne'
  exact inv_ne_zero hp hm.symm

lemma y_int (hv : HasIntegralCoefficients₃ v W) {x y : K} (h : W.toAffine.Equation x y) (hx : v x ≤ 1) : v y ≤ 1 := by
  obtain ⟨a1, a2, a3, a4, a6⟩ := hv
  have e := (equation_iff _ _).1 h
  by_contra hy
  rw [not_le] at hy
  have hc : v (W.a₁ * x + W.a₃) ≤ 1 :=
    v.map_add_le (by rw [map_mul]; exact mul_le_one' a1 hx) a3
  have hr : v (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) ≤ 1 := by
    refine v.map_add_le (v.map_add_le (v.map_add_le ?_ ?_) ?_) a6
    · rw [map_pow]; exact pow_le_one' hx 3
    · rw [map_mul, map_pow]; exact mul_le_one' a2 (pow_le_one' hx 2)
    · rw [map_mul]; exact mul_le_one' a4 hx
  have hy0 : 0 < v y := zero_lt_one.trans hy
  have e' : y * y = (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) - (W.a₁ * x + W.a₃) * y := by
    linear_combination e
  have h1 : v (y * y) ≤ v y := by
    rw [e']
    refine (v.map_sub _ _).trans (max_le (hr.trans hy.le) ?_)
    rw [map_mul]; exact mul_le_of_le_one_left' hc
  rw [map_mul] at h1
  exact absurd (lt_mul_of_one_lt_left hy0 hy) h1.not_gt

end MoretBaillyTheory.TorsionPointIntegrality

namespace MoretBaillyTheory
theorem ti : T.UnitOrderTorsionIntegral := by
  intro K _ Γ _ v W P n _ hv hn h0
  have hx := TorsionPointIntegrality.x_int v hv hn h0
  refine ⟨hx, ?_⟩
  rcases exPt W P with rfl | ⟨x, y, h, rfl⟩
  · show v 0 ≤ 1
    simp
  · exact TorsionPointIntegrality.y_int v hv h.1 hx
end MoretBaillyTheory
end
end
section
open Polynomial
open scoped Polynomial.Bivariate
noncomputable section
namespace MoretBaillyTheory.InterpolatingEllipticFamily

theorem exists_point (Fb A : Type) [Field Fb] [IsAlgClosed Fb] [CommRing A] [Nontrivial A] [Algebra Fb A]
    [Algebra.FiniteType Fb A] : Nonempty (A →ₐ[Fb] Fb) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  haveI : Algebra.FiniteType Fb (A ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ Fb m) (Ideal.Quotient.mkₐ_surjective Fb m)
  haveI : Module.Finite Fb (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing Fb (A ⧸ m)
  have bij : Function.Bijective (algebraMap Fb (A ⧸ m)) := IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact ⟨((AlgEquiv.ofBijective (Algebra.ofId Fb (A ⧸ m)) bij).symm : (A ⧸ m) →ₐ[Fb] Fb).comp
    (Ideal.Quotient.mkₐ Fb m)⟩

def cf {K : Type} [Field K] (P : K[X][Y]) : Finset K := by
  classical exact P.support.biUnion (fun n => (P.coeff n).coeffs)

theorem coeff_coeff_mem_coefficients {K : Type} [Field K] (P : K[X][Y]) (n m : ℕ) (h : (P.coeff n).coeff m ≠ 0) :
    (P.coeff n).coeff m ∈ cf P := by
  classical
  refine Finset.mem_biUnion.mpr ⟨n, ?_, ?_⟩
  · rw [mem_support_iff]
    intro h0
    rw [h0] at h
    simp at h
  · exact coeff_mem_coeffs h

theorem exists_monic_map_eq_of_coeff_mem {Fb K : Type} [Field Fb] [Field K] [Algebra Fb K] (A : Subalgebra Fb K) (P : K[X][Y])
    (hc : ∀ n m, (P.coeff n).coeff m ∈ A) (hP : P.Monic) :
    ∃ Q : A[X][Y], Q.map (mapRingHom (algebraMap A K)) = P ∧ Q.natDegree = P.natDegree ∧ Q.Monic := by
  apply lifts_and_natDegree_eq_and_monic _ hP
  rw [lifts_iff_coeff_lifts]
  intro n
  have : P.coeff n ∈ lifts (algebraMap A K) := by
    rw [lifts_iff_coeff_lifts]
    intro m
    exact ⟨⟨_, hc n m⟩, rfl⟩
  obtain ⟨q, hq⟩ := this
  exact ⟨q, by simpa using hq⟩

theorem desc {Fb K : Type} [Field Fb] [IsAlgClosed Fb] [Field K] (τ : Fb →+* K) (Ψ : Fb[X][Y]) (f g : K[X][Y])
    (hf : f.Monic) (hg : g.Monic) (h : f * g = Ψ.map (mapRingHom τ)) :
    ∃ f' g' : Fb[X][Y], f'.Monic ∧ g'.Monic ∧ f'.natDegree = f.natDegree ∧ g'.natDegree = g.natDegree ∧
      f' * g' = Ψ := by
  classical
  letI : Algebra Fb K := τ.toAlgebra
  let A : Subalgebra Fb K := Algebra.adjoin Fb (↑(cf f ∪ cf g) : Set K)
  haveI : Algebra.FiniteType Fb A := (Subalgebra.fg_iff_finiteType A).mp (Subalgebra.fg_adjoin_finset _)
  obtain ⟨φ⟩ := exists_point Fb A
  have mem : ∀ (P : K[X][Y]), cf P ⊆ cf f ∪ cf g → ∀ n m, (P.coeff n).coeff m ∈ A := by
    intro P hs n m
    by_cases h0 : (P.coeff n).coeff m = 0
    · rw [h0]; exact A.zero_mem
    · exact Algebra.subset_adjoin (by exact_mod_cast hs (coeff_coeff_mem_coefficients P n m h0))
  obtain ⟨fA, hfA, dfA, mfA⟩ := exists_monic_map_eq_of_coeff_mem A f (mem f Finset.subset_union_left) hf
  obtain ⟨gA, hgA, dgA, mgA⟩ := exists_monic_map_eq_of_coeff_mem A g (mem g Finset.subset_union_right) hg
  have inj : Function.Injective (mapRingHom (algebraMap A K)) :=
    Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective A K)
  have hprod : fA * gA = Ψ.map (mapRingHom (algebraMap Fb A)) := by
    apply Polynomial.map_injective _ inj
    rw [Polynomial.map_mul, hfA, hgA, h, Polynomial.map_map]
    congr 1
    ext c
    · simp
      rfl
    · simp
  refine ⟨fA.map (mapRingHom φ.toRingHom), gA.map (mapRingHom φ.toRingHom), mfA.map _, mgA.map _, ?_, ?_, ?_⟩
  · rw [mfA.natDegree_map, dfA]
  · rw [mgA.natDegree_map, dgA]
  · rw [← Polynomial.map_mul, hprod, Polynomial.map_map]
    have : (mapRingHom φ.toRingHom).comp (mapRingHom (algebraMap Fb A)) = RingHom.id _ := by
      ext c
      · simp
      · simp
    rw [this, Polynomial.map_id]

theorem gi1 (F : Type) [Field F] (Fb : Type) [Field Fb] [Algebra F Fb] [IsAlgClosure F Fb] (Φ : F[X][Y])
    (hΦ : Φ.Monic) (hi : Irreducible (Φ.map (mapRingHom (algebraMap F Fb))))
    (k : Type) [Field k] [Algebra F k] : Irreducible (Φ.map (mapRingHom (algebraMap F k))) := by
  haveI : IsAlgClosed Fb := IsAlgClosure.isAlgClosed F
  haveI : Algebra.IsAlgebraic F Fb := IsAlgClosure.isAlgebraic
  let K := AlgebraicClosure k
  let τ : Fb →ₐ[F] K := IsAlgClosed.lift
  have hm : ∀ (L : Type) [Field L] [Algebra F L], (Φ.map (mapRingHom (algebraMap F L))).Monic :=
    fun L _ _ => hΦ.map _
  have hdeg : ∀ (L : Type) [Field L] [Algebra F L], (Φ.map (mapRingHom (algebraMap F L))).natDegree = Φ.natDegree :=
    fun L _ _ => hΦ.natDegree_map _
  rw [(hm Fb).irreducible_iff_natDegree] at hi
  rw [(hm k).irreducible_iff_natDegree]
  have hd0 : Φ.natDegree ≠ 0 := by
    intro h0
    apply hi.1
    have : (Φ.map (mapRingHom (algebraMap F Fb))).natDegree = 0 := by rw [hdeg Fb, h0]
    exact (hm Fb).natDegree_eq_zero.mp this
  refine ⟨?_, ?_⟩
  · intro h1
    apply hd0
    rw [← hdeg k, h1, natDegree_one]
  · intro f g hf hg hfg
    let ι : k[X] →+* K[X] := mapRingHom (algebraMap k K)
    obtain ⟨f', g', mf, mg, df, dg, e⟩ := desc (τ : Fb →+* K) (Φ.map (mapRingHom (algebraMap F Fb)))
      (f.map ι) (g.map ι) (hf.map _) (hg.map _) (by
        rw [← Polynomial.map_mul, hfg, Polynomial.map_map, Polynomial.map_map]
        congr 1
        ext c
        · simp [ι, K, AlgHom.commutes, IsScalarTower.algebraMap_apply F k (AlgebraicClosure k)]
        · simp [ι])
    have := hi.2 f' g' mf mg e
    rw [df, dg, hf.natDegree_map, hg.natDegree_map] at this
    exact this
end MoretBaillyTheory.InterpolatingEllipticFamily
end
end
section
open Matrix
noncomputable section
namespace MoretBaillyTheory.InterpolatingEllipticFamily
variable {l : ℕ} [Fact l.Prime]

def up (t : ZMod l) : GL (Fin 2) (ZMod l) :=
  ⟨!![1, t; 0, 1], !![1, -t; 0, 1], by simp [Matrix.mul_fin_two, Matrix.one_fin_two],
    by simp [Matrix.mul_fin_two, Matrix.one_fin_two]⟩
def lo (t : ZMod l) : GL (Fin 2) (ZMod l) :=
  ⟨!![1, 0; t, 1], !![1, 0; -t, 1], by simp [Matrix.mul_fin_two, Matrix.one_fin_two],
    by simp [Matrix.mul_fin_two, Matrix.one_fin_two]⟩

theorem up_add (s t : ZMod l) : up (s + t) = up s * up t := by
  apply Units.ext
  simp [up, Matrix.mul_fin_two, add_comm]
theorem lo_add (s t : ZMod l) : lo (s + t) = lo s * lo t := by
  apply Units.ext
  simp [lo, Matrix.mul_fin_two, add_comm]
theorem up_zero : up (0 : ZMod l) = 1 := by
  apply Units.ext
  simp [up, Matrix.one_fin_two]
theorem lo_zero : lo (0 : ZMod l) = 1 := by
  apply Units.ext
  simp [lo, Matrix.one_fin_two]

theorem up_nat (a : ZMod l) (n : ℕ) : up ((n : ZMod l) * a) = up a ^ n := by
  induction n with
  | zero => simp [up_zero]
  | succ n ih => rw [pow_succ, ← ih, ← up_add]; congr 1; push_cast; ring
theorem lo_nat (a : ZMod l) (n : ℕ) : lo ((n : ZMod l) * a) = lo a ^ n := by
  induction n with
  | zero => simp [lo_zero]
  | succ n ih => rw [pow_succ, ← ih, ← lo_add]; congr 1; push_cast; ring

theorem up_mem (H : Subgroup (GL (Fin 2) (ZMod l))) {a : ZMod l} (ha : a ≠ 0) (h : up a ∈ H) (t : ZMod l) :
    up t ∈ H := by
  have : t = (((t / a).val : ℕ) : ZMod l) * a := by
    rw [ZMod.natCast_zmod_val]; field_simp
  rw [this, up_nat]
  exact H.pow_mem h _
theorem lo_mem (H : Subgroup (GL (Fin 2) (ZMod l))) {a : ZMod l} (ha : a ≠ 0) (h : lo a ∈ H) (t : ZMod l) :
    lo t ∈ H := by
  have : t = (((t / a).val : ℕ) : ZMod l) * a := by
    rw [ZMod.natCast_zmod_val]; field_simp
  rw [this, lo_nat]
  exact H.pow_mem h _

theorem gen_of_c (H : Subgroup (GL (Fin 2) (ZMod l))) (hu : ∀ t, up t ∈ H) (hl : ∀ t, lo t ∈ H)
    (g : GL (Fin 2) (ZMod l)) (hd : g.val.det = 1) (hc : g.val 1 0 ≠ 0) : g ∈ H := by
  have e : g = up ((g.val 0 0 - 1) / g.val 1 0) * lo (g.val 1 0) * up ((g.val 1 1 - 1) / g.val 1 0) := by
    apply Units.ext
    rw [Matrix.det_fin_two] at hd
    have hb : g.val 0 1 = (g.val 0 0 * g.val 1 1 - 1) / g.val 1 0 := by
      field_simp
      linear_combination -hd
    ext i j
    fin_cases i <;> fin_cases j <;> simp [up, lo, Matrix.mul_fin_two] <;> field_simp <;> (try rw [hb]) <;>
      (try field_simp) <;> ring
  rw [e]
  exact H.mul_mem (H.mul_mem (hu _) (hl _)) (hu _)

theorem gen_all (H : Subgroup (GL (Fin 2) (ZMod l))) (hu : ∀ t, up t ∈ H) (hl : ∀ t, lo t ∈ H)
    (g : GL (Fin 2) (ZMod l)) (hd : g.val.det = 1) : g ∈ H := by
  by_cases hc : g.val 1 0 = 0
  · have ha : g.val 0 0 ≠ 0 := by
      intro h0
      rw [Matrix.det_fin_two, h0, hc] at hd
      simp at hd
    have h2 : lo 1 * g ∈ H := by
      apply gen_of_c H hu hl
      · rw [Units.val_mul, Matrix.det_mul, hd]
        simp [lo, Matrix.det_fin_two]
      · have e : (lo 1 * g).val 1 0 = g.val 0 0 + g.val 1 0 := by
          simp [lo, Matrix.mul_apply, Fin.sum_univ_two]
        rw [e, hc, add_zero]
        exact ha
    have := H.mul_mem (H.inv_mem (hl 1)) h2
    simpa using this
  · exact gen_of_c H hu hl g hd hc

variable {k : Type} [Field k]
theorem exists_eq_smul_add_smul_of_det_ne_zero (w y z : Fin 2 → k) (D : w 0 * y 1 - w 1 * y 0 ≠ 0) : ∃ α β : k, z = α • w + β • y := by
  refine ⟨(z 0 * y 1 - z 1 * y 0) / (w 0 * y 1 - w 1 * y 0), (w 0 * z 1 - w 1 * z 0) / (w 0 * y 1 - w 1 * y 0), ?_⟩
  ext i
  fin_cases i
  · show z 0 = _ / _ * w 0 + _ / _ * y 0
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff D]
    ring
  · show z 1 = _ / _ * w 1 + _ / _ * y 1
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff D]
    ring

theorem det_ne (w y : Fin 2 → k) (hw : w ≠ 0) (hy : ∀ c : k, y ≠ c • w) : w 0 * y 1 - w 1 * y 0 ≠ 0 := by
  intro D
  by_cases h0 : w 0 = 0
  · have h1 : w 1 ≠ 0 := by
      intro h1
      apply hw
      ext i
      fin_cases i <;> simp [h0, h1]
    apply hy (y 1 / w 1)
    have hy0 : y 0 = 0 := by
      rw [h0] at D
      simpa [h1] using D
    ext i
    fin_cases i
    · show y 0 = _ / _ * w 0
      simp [h0, hy0]
    · show y 1 = _ / _ * w 1
      field_simp
  · apply hy (y 0 / w 0)
    ext i
    fin_cases i
    · show y 0 = _ / _ * w 0
      field_simp
    · show y 1 = _ / _ * w 1
      field_simp
      linear_combination D

theorem nil_val (n : Matrix (Fin 2) (Fin 2) k) (hn : n ≠ 0) (hnn : n * n = 0) (w y : Fin 2 → k) (hw : w ≠ 0)
    (hnw : n *ᵥ w = 0) (hy : ∀ c : k, y ≠ c • w) : ∃ a : k, a ≠ 0 ∧ n *ᵥ y = a • w := by
  have D := det_ne w y hw hy
  obtain ⟨a, b, h⟩ := exists_eq_smul_add_smul_of_det_ne_zero w y (n *ᵥ y) D
  have hz : n *ᵥ y ≠ 0 := by
    intro h0
    apply hn
    apply Matrix.ext_of_mulVec_single
    intro i
    obtain ⟨α, β, hz⟩ := exists_eq_smul_add_smul_of_det_ne_zero w y (Pi.single i 1) D
    rw [hz, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hnw, h0]
    simp
  have h2 : b • (n *ᵥ y) = 0 := by
    have : n *ᵥ (n *ᵥ y) = 0 := by rw [Matrix.mulVec_mulVec, hnn]; simp
    rw [h, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hnw] at this
    simpa using this
  have hb : b = 0 := by
    rcases smul_eq_zero.mp h2 with h3 | h3
    · exact h3
    · exact absurd h3 hz
  refine ⟨a, ?_, by simpa [hb] using h⟩
  rintro rfl
  apply hz
  simpa [hb] using h

theorem conj_col (A : Matrix (Fin 2) (Fin 2) k) (w y : Fin 2 → k) (p q r s : k)
    (h1 : A *ᵥ w = p • w + r • y) (h2 : A *ᵥ y = q • w + s • y) :
    A * !![w 0, y 0; w 1, y 1] = !![w 0, y 0; w 1, y 1] * !![p, q; r, s] := by
  have a0 := congrFun h1 0
  have a1 := congrFun h1 1
  have b0 := congrFun h2 0
  have b1 := congrFun h2 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at a0 a1 b0 b1
  rw [Matrix.eta_fin_two A, Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j
  · simp; linear_combination a0
  · simp; linear_combination b0
  · simp; linear_combination a1
  · simp; linear_combination b1

theorem grp_main (N : Subgroup (GL (Fin 2) (ZMod l))) (u : GL (Fin 2) (ZMod l))
    (𝒳 : Set (GL (Fin 2) (ZMod l))) (huN : u ∈ N) (hu1 : u ≠ 1) (hsq : (u.val - 1) * (u.val - 1) = 0)
    (hX : ∀ x ∈ 𝒳, ∀ n ∈ N, x * n * x⁻¹ ∈ N)
    (hmv : ∀ w : Fin 2 → ZMod l, w ≠ 0 → ∃ x ∈ 𝒳, ∀ c : ZMod l, x.val *ᵥ w ≠ c • w)
    (g : GL (Fin 2) (ZMod l)) (hd : g.val.det = 1) : g ∈ N := by
  obtain ⟨n, hndef⟩ : ∃ n, n = u.val - 1 := ⟨_, rfl⟩
  rw [← hndef] at hsq
  have hun : u.val = n + 1 := by rw [hndef, sub_add_cancel]
  have hn : n ≠ 0 := by
    intro h0
    apply hu1
    apply Units.ext
    rw [hun, h0]; simp
  obtain ⟨v, hv⟩ : ∃ v, n *ᵥ v ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hn
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [hc, Matrix.zero_mulVec]
  obtain ⟨w, hwdef⟩ : ∃ w, w = n *ᵥ v := ⟨_, rfl⟩
  rw [← hwdef] at hv
  have hnw : n *ᵥ w = 0 := by rw [hwdef, Matrix.mulVec_mulVec, hsq]; simp
  obtain ⟨x, hx, hxw⟩ := hmv w hv
  obtain ⟨y, hydef⟩ : ∃ y, y = x.val *ᵥ w := ⟨_, rfl⟩
  rw [← hydef] at hxw
  obtain ⟨a, ha, hay⟩ := nil_val n hn hsq w y hv hnw hxw
  obtain ⟨m, hmdef⟩ : ∃ m, m = x.val * n * (x⁻¹).val := ⟨_, rfl⟩
  have hxx : (x⁻¹).val * x.val = 1 := Units.inv_mul x
  have hxx' : x.val * (x⁻¹).val = 1 := Units.mul_inv x
  have hm0 : m ≠ 0 := by
    intro h0
    apply hn
    have : (x⁻¹).val * m * x.val = n := by
      rw [hmdef]
      calc (x⁻¹).val * (x.val * n * (x⁻¹).val) * x.val
          = ((x⁻¹).val * x.val) * n * ((x⁻¹).val * x.val) := by simp only [mul_assoc]
        _ = n := by rw [hxx]; simp
    rw [← this, h0]; simp
  have hmm : m * m = 0 := by
    rw [hmdef]
    calc x.val * n * (x⁻¹).val * (x.val * n * (x⁻¹).val)
        = x.val * n * ((x⁻¹).val * x.val) * n * (x⁻¹).val := by simp only [mul_assoc]
      _ = x.val * (n * n) * (x⁻¹).val := by rw [hxx]; simp only [mul_assoc, mul_one]
      _ = 0 := by rw [hsq]; simp
  have hmy : m *ᵥ y = 0 := by
    rw [hydef, Matrix.mulVec_mulVec, hmdef]
    have : x.val * n * (x⁻¹).val * x.val = x.val * n := by rw [mul_assoc, hxx, mul_one]
    rw [this, ← Matrix.mulVec_mulVec, hnw]; simp
  have hy0 : y ≠ 0 := by
    intro h0
    exact hxw 0 (by simpa using h0)
  have hwy : ∀ c : ZMod l, w ≠ c • y := by
    intro c hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hv (by simpa using hc)
    apply hxw c⁻¹
    rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  obtain ⟨b, hb, hbw⟩ := nil_val m hm0 hmm y w hy0 hmy hwy
  have D := det_ne w y hv hxw
  have hdet : (!![w 0, y 0; w 1, y 1] : Matrix (Fin 2) (Fin 2) (ZMod l)).det ≠ 0 := by
    rw [Matrix.det_fin_two_of]
    intro h
    apply D
    linear_combination h
  obtain ⟨P, hP⟩ : ∃ P : GL (Fin 2) (ZMod l), P.val = !![w 0, y 0; w 1, y 1] :=
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet, rfl⟩
  have e1 : u * P = P * up a := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, hP]
    apply conj_col
    · rw [hun, Matrix.add_mulVec, hnw]; simp
    · rw [hun, Matrix.add_mulVec, hay]; simp [add_comm]
  have hu' : (x * u * x⁻¹).val = m + 1 := by
    rw [Units.val_mul, Units.val_mul, hun, hmdef, mul_add, add_mul, mul_one, hxx']
  have e2 : (x * u * x⁻¹) * P = P * lo b := by
    apply Units.ext
    rw [Units.val_mul (x * u * x⁻¹) P, Units.val_mul P, hP, hu']
    apply conj_col
    · rw [Matrix.add_mulVec, hbw]; simp [add_comm]
    · rw [Matrix.add_mulVec, hmy]; simp
  let H : Subgroup (GL (Fin 2) (ZMod l)) := N.comap (MulAut.conj P).toMonoidHom
  have hH : ∀ t, t ∈ H ↔ P * t * P⁻¹ ∈ N := fun t => by simp [H, Subgroup.mem_comap, MulAut.conj_apply]
  have h1 : up a ∈ H := by
    rw [hH, ← e1]
    simpa using huN
  have h2 : lo b ∈ H := by
    rw [hH, ← e2]
    simpa using hX x hx u huN
  have hg : P⁻¹ * g * P ∈ H := by
    apply gen_all H (up_mem H ha h1) (lo_mem H hb h2)
    simp only [Units.val_mul, Matrix.det_mul, hd, mul_one]
    rw [mul_comm, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  rw [hH] at hg
  have : P * (P⁻¹ * g * P) * P⁻¹ = g := by group
  rwa [this] at hg
end MoretBaillyTheory.InterpolatingEllipticFamily
end
end
section
open Polynomial Matrix EllipticTateModule
open scoped Polynomial.Bivariate
noncomputable section
namespace MoretBaillyTheory
namespace InterpolatingEllipticFamily
variable {F : Type} [Field F] [CharZero F]

theorem interp {S : Type} [Finite S] (e : S → ℕ) (he : Function.Injective e) (h3 : ∀ v, 3 ≤ e v)
    (c0 c1 c4 : F) (d : S → F) :
    ∃ q : F[X], q.eval 0 = c0 ∧ q.eval 1 = c1 ∧ q.eval 4 = c4 ∧ ∀ v, q.eval ((e v : F) ^ 2) = d v := by
  classical
  haveI := Fintype.ofFinite S
  let ν' : Fin 3 ⊕ S → ℕ := Sum.elim (fun i => (i : ℕ)) e
  have hν' : Function.Injective ν' := by
    apply Function.Injective.sumElim Fin.val_injective he
    intro i v h
    have := h3 v
    have := i.isLt
    omega
  let ν : Fin 3 ⊕ S → F := fun i => ((ν' i ^ 2 : ℕ) : F)
  have hν : Function.Injective ν := by
    intro a b h
    exact hν' (Nat.pow_left_injective (n := 2) (by norm_num) (Nat.cast_injective h))
  let r : Fin 3 ⊕ S → F := Sum.elim ![c0, c1, c4] d
  refine ⟨Lagrange.interpolate Finset.univ ν r, ?_, ?_, ?_, ?_⟩
  · have := Lagrange.eval_interpolate_at_node (s := Finset.univ) r (hν.injOn) (Finset.mem_univ (Sum.inl 0))
    simpa [ν, ν', r] using this
  · have := Lagrange.eval_interpolate_at_node (s := Finset.univ) r (hν.injOn) (Finset.mem_univ (Sum.inl 1))
    simpa [ν, ν', r] using this
  · have := Lagrange.eval_interpolate_at_node (s := Finset.univ) r (hν.injOn) (Finset.mem_univ (Sum.inl 2))
    have h4 : ν (Sum.inl 2) = 4 := by
      simp [ν, ν']
      norm_num
    rw [h4] at this
    simpa [r] using this
  · intro v
    have := Lagrange.eval_interpolate_at_node (s := Finset.univ) r (hν.injOn) (Finset.mem_univ (Sum.inr v))
    simpa [ν, ν', r] using this

theorem comp_sq (q : F[X]) : (q.comp (X ^ 2)).comp (-X) = q.comp (X ^ 2) := by
  rw [comp_assoc]
  simp

theorem fam_ex {S : Type} [Finite S] (e : S → ℕ) (he : Function.Injective e) (h3 : ∀ v, 3 ≤ e v)
    (E : WeierstrassCurve F) (E₁ : S → WeierstrassCurve F) (h1 : E.a₁ = 0) (h2 : E.a₃ = 0)
    (h4 : ∀ v, (E₁ v).a₁ = 0 ∧ (E₁ v).a₃ = 0) :
    ∃ W : WeierstrassCurve F[X], Fam W ∧ W.map (evalRingHom 2) = E ∧
      ∀ v, W.map (evalRingHom (e v : F)) = E₁ v := by
  obtain ⟨q₂, -, b₂, c₂, d₂⟩ := interp e he h3 (0 : F) 1 (E.a₂ / 2) (fun v => (E₁ v).a₂ / (e v : F))
  obtain ⟨q₄, a₄, b₄, c₄, d₄⟩ := interp e he h3 (-1 : F) 0 E.a₄ (fun v => (E₁ v).a₄)
  obtain ⟨q₆, -, b₆, c₆, d₆⟩ := interp e he h3 (0 : F) 1 (E.a₆ / 6)
    (fun v => (E₁ v).a₆ / ((e v : F) * ((e v : F) ^ 2 - 1)))
  have t₂ : ∀ t : F, (X * q₂.comp (X ^ 2)).eval t = t * q₂.eval (t ^ 2) := fun t => by simp [eval_comp]
  have t₄ : ∀ t : F, (q₄.comp (X ^ 2)).eval t = q₄.eval (t ^ 2) := fun t => by simp [eval_comp]
  have t₆ : ∀ t : F, (X * (X ^ 2 - 1) * q₆.comp (X ^ 2)).eval t = t * (t ^ 2 - 1) * q₆.eval (t ^ 2) :=
    fun t => by simp [eval_comp]
  have sq2 : (2 : F) ^ 2 = 4 := by norm_num
  have ne0 : ∀ v, (e v : F) ≠ 0 := fun v => by
    have := h3 v
    exact_mod_cast (by omega : e v ≠ 0)
  have ne1 : ∀ v, (e v : F) ^ 2 - 1 ≠ 0 := fun v => by
    have := h3 v
    intro h
    have h' : ((e v ^ 2 : ℕ) : F) = ((1 : ℕ) : F) := by push_cast; linear_combination h
    have h'' := Nat.cast_injective h'
    nlinarith
  refine ⟨⟨0, X * q₂.comp (X ^ 2), 0, q₄.comp (X ^ 2), X * (X ^ 2 - 1) * q₆.comp (X ^ 2)⟩, ?_, ?_, ?_⟩
  · refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (X * q₂.comp (X ^ 2)).comp (-X) = -(X * q₂.comp (X ^ 2))
      rw [mul_comp, X_comp, comp_sq]
      ring
    · exact comp_sq q₄
    · show (X * (X ^ 2 - 1) * q₆.comp (X ^ 2)).comp (-X) = -(X * (X ^ 2 - 1) * q₆.comp (X ^ 2))
      rw [mul_comp, mul_comp, X_comp, comp_sq]
      simp
    · show (q₄.comp (X ^ 2)).eval 0 = -1
      rw [t₄]
      simpa using a₄
    · show (X * q₂.comp (X ^ 2)).eval 1 = 1
      rw [t₂]
      simpa using b₂
    · show (q₄.comp (X ^ 2)).eval 1 = 0
      rw [t₄]
      simpa using b₄
    · show (X * (X ^ 2 - 1) * q₆.comp (X ^ 2)).eval 1 = 0
      rw [t₆]
      simp
    · show (derivative (X * (X ^ 2 - 1) * q₆.comp (X ^ 2))).eval 1 ≠ 0
      have : (derivative (X * (X ^ 2 - 1) * q₆.comp (X ^ 2) : F[X])).eval 1 = 2 * q₆.eval 1 := by
        rw [derivative_mul, derivative_mul]
        simp [eval_comp]
        left
        norm_num
      rw [this, b₆]
      norm_num
  · apply WeierstrassCurve.ext
    · simp [WeierstrassCurve.map, h1]
    · show (X * q₂.comp (X ^ 2)).eval 2 = E.a₂
      rw [t₂, sq2, c₂]
      field_simp
    · simp [WeierstrassCurve.map, h2]
    · show (q₄.comp (X ^ 2)).eval 2 = E.a₄
      rw [t₄, sq2, c₄]
    · show (X * (X ^ 2 - 1) * q₆.comp (X ^ 2)).eval 2 = E.a₆
      rw [t₆, sq2, c₆]
      norm_num
      field_simp
  · intro v
    have k := ne0 v
    have k' := ne1 v
    apply WeierstrassCurve.ext
    · simp [WeierstrassCurve.map, (h4 v).1]
    · show (X * q₂.comp (X ^ 2)).eval (e v : F) = (E₁ v).a₂
      rw [t₂, d₂]
      field_simp
    · simp [WeierstrassCurve.map, (h4 v).2]
    · show (q₄.comp (X ^ 2)).eval (e v : F) = (E₁ v).a₄
      rw [t₄, d₄]
    · show (X * (X ^ 2 - 1) * q₆.comp (X ^ 2)).eval (e v : F) = (E₁ v).a₆
      rw [t₆, d₆]
      field_simp
end InterpolatingEllipticFamily

theorem grp : T.TwoTransvections := by
  intro l _ N u 𝒳 huN hu1 hsq hX hmv g hd
  exact InterpolatingEllipticFamily.grp_main N u 𝒳 huN hu1 hsq hX hmv g hd

theorem gi : T.GeometricIrreducibilityAndFamily := by
  refine ⟨fun F _ Fb _ _ _ Φ hΦ hi k _ _ => InterpolatingEllipticFamily.gi1 F Fb Φ hΦ hi k, ?_⟩
  intro F _ _ E E₁ h1 h2 h3 h4
  obtain ⟨W, hW, e2, e3⟩ := InterpolatingEllipticFamily.fam_ex (S := Unit) (fun _ => 3) (fun _ _ _ => rfl) (fun _ => le_rfl) E
    (fun _ => E₁) h1 h2 (fun _ => ⟨h3, h4⟩)
  refine ⟨W, hW, e2, ?_⟩
  simpa using e3 ()

theorem gi2 : T.WeierstrassFamilyExists := by
  intro F _ _ S _ E E₁ h1 h2 h3
  obtain ⟨n, ⟨ε⟩⟩ := Finite.exists_equiv_fin S
  obtain ⟨W, hW, e2, e3⟩ := InterpolatingEllipticFamily.fam_ex (fun v => 3 + (ε v : ℕ))
    (fun a b h => ε.injective (Fin.val_injective (by simpa using h))) (fun _ => by omega) E E₁ h1 h2 h3
  exact ⟨W, fun v => ((3 + (ε v : ℕ) : ℕ) : F), hW, e2, e3⟩
end MoretBaillyTheory
end
end
section
open scoped Pointwise
namespace MoretBaillyTheory.InertiaFieldUnramified

def ctr {R Ω Γ : Type} [CommRing R] [Field Ω] [Algebra R Ω] [LinearOrderedCommGroupWithZero Γ]
    (B : Subalgebra R Ω) (v : Valuation Ω Γ) (hv : ∀ b ∈ B, v b ≤ 1) : Ideal B where
  carrier := {b | v b < 1}
  add_mem' := fun {a b} ha hb => by
    show v ((a : Ω) + b) < 1
    exact v.map_add_lt ha hb
  zero_mem' := by
    show v ((0 : B) : Ω) < 1
    simp
  smul_mem' := fun c x hx => by
    show v ((c : Ω) * x) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (hv _ c.2)) hx

theorem isPrime_centre {R Ω Γ : Type} [CommRing R] [Field Ω] [Algebra R Ω] [LinearOrderedCommGroupWithZero Γ]
    (B : Subalgebra R Ω) (v : Valuation Ω Γ) (hv : ∀ b ∈ B, v b ≤ 1) : (ctr B v hv).IsPrime := by
  constructor
  · rw [Ideal.ne_top_iff_one]
    show ¬ v ((1 : B) : Ω) < 1
    simp
  · intro a b h
    have h' : v ((a : Ω) * b) < 1 := h
    rw [map_mul] at h'
    by_contra hc
    rw [not_or] at hc
    have h1 : v a = 1 := le_antisymm (hv _ a.2) (not_lt.1 hc.1)
    have h2 : v b = 1 := le_antisymm (hv _ b.2) (not_lt.1 hc.2)
    simp [h1, h2] at h'

theorem conj {R M Ω Γ : Type} [CommRing R] [Field M] [Field Ω] [Algebra R Ω] [Algebra R M] [Algebra M Ω]
    [IsScalarTower R M Ω] [IsGalois M Ω] [LinearOrderedCommGroupWithZero Γ] (v w : Valuation Ω Γ)
    (hv : ∀ b, IsIntegral R b → v b ≤ 1) (hw : ∀ b, IsIntegral R b → w b ≤ 1)
    (h : ∀ m : M, IsIntegral R (algebraMap M Ω m) → (v (algebraMap M Ω m) < 1 ↔ w (algebraMap M Ω m) < 1)) :
    ∃ g : Ω ≃ₐ[M] Ω, ∀ b, IsIntegral R b → (w (g b) < 1 ↔ v b < 1) := by
  haveI : SMulCommClass (Ω ≃ₐ[M] Ω) R Ω := ⟨fun g r x => by
    show g (r • x) = r • g x
    rw [← algebraMap_smul M r x, map_smul, algebraMap_smul]⟩
  let B := integralClosure R Ω
  letI : TopologicalSpace B := ⊥
  haveI : DiscreteTopology B := ⟨rfl⟩
  haveI : ContinuousSMul (Ω ≃ₐ[M] Ω) B := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro x
    have hx : IsIntegral M (x : Ω) := Algebra.IsIntegral.isIntegral _
    haveI := IntermediateField.adjoin.finiteDimensional hx
    refine Subgroup.isOpen_mono (H₁ := (IntermediateField.adjoin M {(x : Ω)}).fixingSubgroup) ?_
      (IntermediateField.fixingSubgroup_isOpen _)
    intro g hg
    apply Subtype.ext
    exact hg ⟨x, IntermediateField.mem_adjoin_simple_self M (x : Ω)⟩
  let A := FixedPoints.subring B (Ω ≃ₐ[M] Ω)
  haveI : SMulCommClass (Ω ≃ₐ[M] Ω) A B := ⟨fun g a b => by
    show g • ((a : B) * b) = (a : B) * g • b
    rw [smul_mul', a.2 g]⟩
  haveI : Algebra.IsInvariant A B (Ω ≃ₐ[M] Ω) := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  haveI := isPrime_centre B v hv
  haveI := isPrime_centre B w hw
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := A) (G := Ω ≃ₐ[M] Ω)
    (ctr B v hv) (ctr B w hw) (by
      ext a
      obtain ⟨m, hm⟩ : ((a : B) : Ω) ∈ Set.range (algebraMap M Ω) := by
        rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
        intro g
        exact congrArg Subtype.val (a.2 g)
      show v ((a : B) : Ω) < 1 ↔ w ((a : B) : Ω) < 1
      have := (a : B).2
      rw [← hm] at this ⊢
      exact h m this)
  refine ⟨g, fun b hb => ?_⟩
  have : g • (⟨b, hb⟩ : B) ∈ ctr B w hw ↔ (⟨b, hb⟩ : B) ∈ ctr B v hv := by
    rw [hg, Ideal.smul_mem_pointwise_smul_iff]
  exact this

theorem val_fix {R Ω Γ : Type} [CommRing R] [IsDomain R] [Field Ω] [Algebra R Ω] [FaithfulSMul R Ω]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation Ω Γ) (h : Ω ≃ₐ[R] Ω)
    (hh : ∀ z, v (h z) ≤ 1 ↔ v z ≤ 1) (z : Ω) (hz : IsAlgebraic R z) : v (h z) = v z := by
  have key : ∀ a b, v (h a) ≤ v (h b) ↔ v a ≤ v b := by
    have : (v.comap (h : Ω →+* Ω)).IsEquiv v := by
      rw [Valuation.isEquiv_iff_val_le_one]
      intro x
      exact hh x
    exact fun a b => this a b
  have klt : ∀ a b, v a < v b → v (h a) < v (h b) := fun a b hab => by
    rw [← not_le] at hab ⊢
    rwa [key]
  obtain ⟨p, hp0, hp⟩ := hz
  have hroot : ∀ n, h^[n] z ∈ p.rootSet Ω := by
    intro n
    rw [Polynomial.mem_rootSet_of_ne hp0]
    induction n with
    | zero => exact hp
    | succ n ih => rw [Function.iterate_succ_apply', Polynomial.aeval_algHom_apply, ih, map_zero]
  have hni : ¬ Function.Injective (fun n : ℕ => v (h^[n] z)) := by
    intro hi
    have hi' : Function.Injective (fun n : ℕ => h^[n] z) := Function.Injective.of_comp (f := v) hi
    exact Set.infinite_of_injective_forall_mem hi' hroot (p.rootSet_finite Ω)
  rcases lt_trichotomy (v (h z)) (v z) with hl | he | hl
  · refine absurd (strictAnti_nat_of_succ_lt fun n => ?_).injective hni
    induction n with
    | zero => exact hl
    | succ n ih =>
      have := klt _ _ ih
      simpa only [Function.iterate_succ_apply'] using this
  · exact he
  · refine absurd (strictMono_nat_of_lt_succ fun n => ?_).injective hni
    induction n with
    | zero => exact hl
    | succ n ih =>
      have := klt _ _ ih
      simpa only [Function.iterate_succ_apply'] using this

open Polynomial in
theorem horner {R Ω Γ : Type} [CommRing R] [Field Ω] [Algebra R Ω] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation Ω Γ) (S : Set (ValuationSubring Ω)) (hS : ∀ W ∈ S, ∀ r, algebraMap R Ω r ∈ W)
    (hI : ∀ z, (∀ W ∈ S, z ∈ W) → IsIntegral R z) (hv : ∀ b, IsIntegral R b → v b ≤ 1)
    (z : Ω) (hz : v z ≤ 1) (p : R[X]) (hp : aeval z p = 0) (i : ℕ)
    (hi : ¬ v (algebraMap R Ω (p.coeff i)) < 1) :
    ∃ q : R[X], IsIntegral R (aeval z q) ∧ IsIntegral R (aeval z q * z) ∧ v (aeval z q) = 1 := by
  have hc : ∀ j k, (divX^[j] p).coeff k = p.coeff (k + j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => intro k; rw [Function.iterate_succ_apply', coeff_divX, ih]; congr 1; ring
  have hs : ∀ j, aeval z (divX^[j + 1] p) * z = aeval z (divX^[j] p) - algebraMap R Ω (p.coeff j) := by
    intro j
    have := congrArg (aeval z) (divX_mul_X_add (divX^[j] p))
    rw [map_add, map_mul, aeval_X, aeval_C, hc, zero_add] at this
    rw [Function.iterate_succ_apply', ← this]; ring
  have hint : ∀ j, IsIntegral R (aeval z (divX^[j] p)) := by
    intro j
    refine hI _ fun W hW => ?_
    by_cases hzW : z ∈ W
    · rw [aeval_eq_sum_range]
      refine sum_mem fun k _ => ?_
      rw [Algebra.smul_def]
      exact mul_mem (hS W hW _) (pow_mem hzW _)
    · have hz0 : z ≠ 0 := fun h0 => hzW (h0 ▸ zero_mem W)
      have hinv : z⁻¹ ∈ W := (W.mem_or_inv_mem z).resolve_left hzW
      induction j with
      | zero => simp [hp]
      | succ j ih =>
        rw [← mul_inv_cancel_right₀ hz0 (aeval z (divX^[j + 1] p)), hs]
        exact mul_mem (sub_mem ih (hS W hW _)) hinv
  by_contra hn
  have hlt : ∀ j, v (aeval z (divX^[j] p)) < 1 := by
    intro j
    cases j with
    | zero => simp [hp]
    | succ j =>
      refine lt_of_le_of_ne (hv _ (hint _)) fun h1 => hn ⟨_, hint _, ?_, h1⟩
      rw [hs]
      exact (hint j).sub isIntegral_algebraMap
  apply hi
  have : algebraMap R Ω (p.coeff i) = aeval z (divX^[i] p) - aeval z (divX^[i + 1] p) * z := by
    rw [hs]; ring
  rw [this]
  refine v.map_sub_lt (hlt _) ?_
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' hz) (hlt _)

end MoretBaillyTheory.InertiaFieldUnramified
end
section
set_option linter.style.haveILetI false
open Polynomial
namespace MoretBaillyTheory.InertiaFieldUnramified
variable {R F Ω Γ : Type} [CommRing R] [Field F] [Field Ω] [Algebra R F] [Algebra F Ω] [Algebra R Ω]
  [IsScalarTower R F Ω] [LinearOrderedCommGroupWithZero Γ]

theorem valuation_algEquiv_le_one (v : Valuation Ω Γ) (hv : ∀ b, IsIntegral R b → v b ≤ 1)
    (hH : ∀ z, v z ≤ 1 → ∃ q : R[X], IsIntegral R (aeval z q) ∧ IsIntegral R (aeval z q * z) ∧ v (aeval z q) = 1)
    (g : Ω ≃ₐ[F] Ω) (hg : ∀ b, IsIntegral R b → (v (g b) < 1 ↔ v b < 1)) (z : Ω) (hz : v z ≤ 1) :
    v (g z) ≤ 1 := by
  obtain ⟨q, h1, h2, h3⟩ := hH z hz
  have i1 : IsIntegral R (g (aeval z q)) := h1.map (g.restrictScalars R)
  have i2 : IsIntegral R (g (aeval z q * z)) := h2.map (g.restrictScalars R)
  have e : v (g (aeval z q)) = 1 := le_antisymm (hv _ i1) (not_lt.1 fun h => ((hg _ h1).1 h).ne h3)
  have := hv _ i2
  rwa [map_mul, map_mul, e, one_mul] at this

theorem stab (v : Valuation Ω Γ) (hv : ∀ b, IsIntegral R b → v b ≤ 1)
    (hH : ∀ z, v z ≤ 1 → ∃ q : R[X], IsIntegral R (aeval z q) ∧ IsIntegral R (aeval z q * z) ∧ v (aeval z q) = 1)
    (g : Ω ≃ₐ[F] Ω) (hg : ∀ b, IsIntegral R b → (v (g b) < 1 ↔ v b < 1)) (z : Ω) :
    v (g z) ≤ 1 ↔ v z ≤ 1 := by
  refine ⟨fun h => ?_, valuation_algEquiv_le_one v hv hH g hg z⟩
  have := valuation_algEquiv_le_one v hv hH g.symm (fun b hb => by
    have := hg (g.symm b) (hb.map (g.symm.restrictScalars R))
    rw [g.apply_symm_apply] at this
    exact this.symm) _ h
  rwa [g.symm_apply_apply] at this

theorem sep [IsGalois F Ω] (v : Valuation Ω Γ) (hv : ∀ b, IsIntegral R b → v b ≤ 1)
    (hH : ∀ z, v z ≤ 1 → ∃ q : R[X], IsIntegral R (aeval z q) ∧ IsIntegral R (aeval z q * z) ∧ v (aeval z q) = 1)
    (hres : ∀ c, v c ≤ 1 → ∃ r : R, v (c - algebraMap R Ω r) < 1) (x : Ω)
    (hx : ∀ g : Ω ≃ₐ[F] Ω, (∀ z, v (g z) ≤ 1 ↔ v z ≤ 1) → g x = x)
    (τ : IntermediateField.adjoin F {x} →ₐ[F] Ω) (hτ : τ ≠ (IntermediateField.adjoin F {x}).val) :
    ∃ e : IntermediateField.adjoin F {x}, IsIntegral R (e : Ω) ∧ v e = 1 ∧ v (τ e) < 1 := by
  obtain ⟨g, hg⟩ : ∃ g : Ω ≃ₐ[F] Ω, ∀ m : IntermediateField.adjoin F {x}, g m = τ m := by
    refine ⟨AlgEquiv.ofBijective (τ.liftNormal Ω) (AlgHom.normal_bijective F Ω Ω _), fun m => ?_⟩
    exact AlgHom.liftNormal_commutes τ Ω m
  have hgi : ∀ b, IsIntegral R b → IsIntegral R (g b) := fun b hb => hb.map (g.restrictScalars R)
  by_contra hn
  have h1 : ∀ e : IntermediateField.adjoin F {x}, IsIntegral R (e : Ω) → v (τ e) < 1 → v e < 1 :=
    fun e he h => lt_of_le_of_ne (hv _ he) fun h' => hn ⟨e, he, h', h⟩
  have h2 : ∀ e : IntermediateField.adjoin F {x}, IsIntegral R (e : Ω) → v e < 1 → v (τ e) < 1 := by
    intro e he h
    have hle : v (τ e) ≤ 1 := hg e ▸ hv _ (hgi _ he)
    obtain ⟨r, hr⟩ := hres _ hle
    have hc : ((e - algebraMap F _ (algebraMap R F r) : IntermediateField.adjoin F {x}) : Ω)
        = e - algebraMap R Ω r := by
      rw [IsScalarTower.algebraMap_apply R F Ω]; rfl
    have := h1 (e - algebraMap F _ (algebraMap R F r)) (by rw [hc]; exact he.sub isIntegral_algebraMap)
      (by rwa [map_sub, τ.commutes, ← IsScalarTower.algebraMap_apply])
    rw [hc] at this
    have h3 : τ e = (τ e - algebraMap R Ω r) + (e - (e - algebraMap R Ω r)) := by ring
    rw [h3]
    exact v.map_add_lt hr (v.map_sub_lt h this)
  haveI : IsScalarTower R (IntermediateField.adjoin F {x}) Ω := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R F Ω, IsScalarTower.algebraMap_apply R F (IntermediateField.adjoin F {x})]
    rfl
  obtain ⟨k, hk⟩ := conj (R := R) (M := IntermediateField.adjoin F {x}) v (v.comap (g : Ω →+* Ω)) hv
    (fun b hb => hv _ (hgi b hb)) (fun m hm => by
      show v m < 1 ↔ v (g m) < 1
      rw [hg]
      exact ⟨h2 m hm, h1 m hm⟩)
  have := hx ((k.restrictScalars F).trans g) (stab v hv hH _ hk)
  have hkx : k x = x := k.commutes ⟨x, IntermediateField.mem_adjoin_simple_self F x⟩
  have hgx : g x = x := by
    have h4 : g (k x) = x := this
    rwa [hkx] at h4
  apply hτ
  refine IntermediateField.algHom_ext_of_eq_adjoin F rfl ?_
  intro y hy
  obtain rfl : y = x := hy
  exact (hg ⟨y, _⟩).symm.trans hgx

theorem core [IsDomain R] [IsIntegrallyClosed R] [IsFractionRing R F] [IsGalois F Ω] [IsAlgClosed Ω]
    (v : Valuation Ω Γ) (hv : ∀ b, IsIntegral R b → v b ≤ 1)
    (hH : ∀ z, v z ≤ 1 → ∃ q : R[X], IsIntegral R (aeval z q) ∧ IsIntegral R (aeval z q * z) ∧ v (aeval z q) = 1)
    (hres : ∀ c, v c ≤ 1 → ∃ r : R, v (c - algebraMap R Ω r) < 1) (γ : Γ)
    (hγ : ∀ r : R, v (algebraMap R Ω r) < 1 → v (algebraMap R Ω r) ≤ γ) (x : Ω) (hx1 : v x < 1)
    (hx : ∀ g : Ω ≃ₐ[F] Ω, (∀ z, v (g z) ≤ 1 ↔ v z ≤ 1) → g x = x) : v x ≤ γ := by
  classical
  have hs := sep v hv hH hres x hx
  have hxm := IntermediateField.mem_adjoin_simple_self F x
  haveI := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := F) x)
  generalize IntermediateField.adjoin F {x} = M at *
  have hiM : ∀ y : M, IsIntegral R (y : Ω) → IsIntegral R y := fun y hy =>
    (isIntegral_algHom_iff (M.val.restrictScalars R) Subtype.val_injective).1 hy
  have hτi : ∀ (τ : M →ₐ[F] Ω) (y : M), IsIntegral R (y : Ω) → v (τ y) ≤ 1 := fun τ y hy =>
    hv _ ((hiM y hy).map (τ.restrictScalars R))
  have hN : ∀ y : M, IsIntegral R (y : Ω) → v y < 1 → (∀ τ : M →ₐ[F] Ω, τ ≠ M.val → v (τ y) = 1) →
      v y ≤ γ := by
    intro y hy h1 h2
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_norm F (hiM y hy))
    have e : v (algebraMap R Ω r) = v y := by
      rw [IsScalarTower.algebraMap_apply R F Ω, hr, Algebra.norm_eq_prod_embeddings F Ω, map_prod,
        Finset.prod_eq_single M.val (fun τ _ h => h2 τ h) (by simp)]
      rfl
    rw [← e] at h1 ⊢
    exact hγ r h1
  choose! e he1 he2 he3 using hs
  set f : M := ∏ τ ∈ Finset.univ.erase M.val, e τ with hf
  have hfc : (f : Ω) = ∏ τ ∈ Finset.univ.erase M.val, (e τ : Ω) := map_prod M.val _ _
  have f1 : IsIntegral R (f : Ω) := by
    rw [hfc]
    exact IsIntegral.prod _ fun τ hτ => he1 τ (Finset.ne_of_mem_erase hτ)
  have f2 : v f = 1 := by
    rw [hfc, map_prod]
    exact Finset.prod_eq_one fun τ hτ => he2 τ (Finset.ne_of_mem_erase hτ)
  have f3 : ∀ τ : M →ₐ[F] Ω, τ ≠ M.val → v (τ f) < 1 := by
    intro τ hτ
    rw [hf, map_prod, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hτ, Finset.mem_univ τ⟩)]
    refine lt_of_le_of_lt (mul_le_of_le_one_right' (Finset.prod_le_one' fun σ hσ => ?_)) (he3 τ hτ)
    exact hτi _ _ (he1 σ (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hσ)))
  obtain ⟨r, hr⟩ := hres _ f2.le
  have r1 : v (algebraMap R Ω r) = 1 := by
    have : algebraMap R Ω r = f - (f - algebraMap R Ω r) := by ring
    rw [this, v.map_sub_eq_of_lt_left (f2 ▸ hr), f2]
  set u : M := f - algebraMap F M (algebraMap R F r) with hu
  have huc : (u : Ω) = f - algebraMap R Ω r := by
    rw [IsScalarTower.algebraMap_apply R F Ω]; rfl
  have u1 : IsIntegral R (u : Ω) := by rw [huc]; exact f1.sub isIntegral_algebraMap
  have u3 : ∀ τ : M →ₐ[F] Ω, τ ≠ M.val → v (τ u) = 1 := by
    intro τ hτ
    rw [hu, map_sub, τ.commutes, ← IsScalarTower.algebraMap_apply,
      v.map_sub_eq_of_lt_right (r1 ▸ f3 τ hτ), r1]
  have u2 : v u ≤ γ := hN u u1 (huc ▸ hr) u3
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨q, q1, q2, q3⟩ := hH x hx1.le
  set c : M := aeval (⟨x, hxm⟩ : M) q * ⟨x, hxm⟩ with hc
  have hcc : (c : Ω) = aeval x q * x := by
    have := aeval_algHom_apply (M.val.restrictScalars R) (⟨x, hxm⟩ : M) q
    exact congrArg (· * x) this.symm
  have c1 : IsIntegral R (c : Ω) := hcc ▸ q2
  have c2 : v ((c : Ω) * f) = v x := by rw [hcc, map_mul, map_mul, q3, f2, one_mul, mul_one]
  have y2 : v ((c * f + u : M) : Ω) = v x := by
    show v ((c : Ω) * f + u) = _
    rw [v.map_add_eq_of_lt_left (c2 ▸ lt_of_le_of_lt u2 hlt), c2]
  have := hN (c * f + u) ((c1.mul f1).add u1) (y2 ▸ hx1) fun τ hτ => by
    rw [map_add, map_mul, v.map_add_eq_of_lt_right, u3 τ hτ]
    rw [u3 τ hτ, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (hτi τ c c1)) (f3 τ hτ)
  rw [y2] at this
  exact absurd hlt (not_lt.2 this)

end MoretBaillyTheory.InertiaFieldUnramified
end
section
set_option linter.style.haveILetI false
open Polynomial EllipticTateModule
namespace MoretBaillyTheory.InertiaFieldUnramified
variable {K : Type} [Field K] {a : K}

theorem pol_le (p : PlaceOverPoint₂ a) (r : K[X]) : p.O.valuation (algebraMap K[X] (AlgClosureRatFunc K) r) ≤ 1 :=
  (p.O.valuation_le_one_iff _).2 (p.pol r).1

theorem pol_lt (p : PlaceOverPoint₂ a) (r : K[X]) : p.O.valuation (algebraMap K[X] (AlgClosureRatFunc K) r) < 1 ↔ X - C a ∣ r := by
  rw [← p.rd.ker _ (pol_le p r), (p.pol r).2, dvd_iff_isRoot, IsRoot]

theorem res (p : PlaceOverPoint₂ a) (z : AlgClosureRatFunc K) (hz : p.O.valuation z ≤ 1) :
    p.O.valuation (z - algebraMap K[X] (AlgClosureRatFunc K) (C (p.π z))) < 1 := by
  have h1 := p.O.valuation.map_sub_le hz (pol_le p (C (p.π z)))
  rw [← p.rd.ker _ h1]
  have := p.rd.add _ _ h1 (pol_le p (C (p.π z)))
  rw [sub_add_cancel, (p.pol _).2, eval_C] at this
  exact left_eq_add.1 (this.trans (add_comm _ _))

theorem int_le (p : PlaceOverPoint₂ a) (b : AlgClosureRatFunc K) (hb : IsIntegral K[X] b) : p.O.valuation b ≤ 1 := by
  obtain ⟨q, hq, hb⟩ := hb
  let φ : K[X] →+* p.O := (algebraMap K[X] (AlgClosureRatFunc K)).codRestrict p.O fun r => (p.pol r).1
  have : IsIntegral p.O b := ⟨q.map φ, hq.map φ, by rw [eval₂_map]; exact hb⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact (p.O.valuation_le_one_iff _).2 y.2

theorem alg (z : AlgClosureRatFunc K) : IsAlgebraic K[X] z :=
  (IsFractionRing.isAlgebraic_iff K[X] (FractionRing K[X]) (AlgClosureRatFunc K)).2 (Algebra.IsAlgebraic.isAlgebraic z)

theorem faith : FaithfulSMul K[X] (AlgClosureRatFunc K) := by
  rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq K[X] (FractionRing K[X]) (AlgClosureRatFunc K)]
  exact (algebraMap (FractionRing K[X]) (AlgClosureRatFunc K)).injective.comp (IsFractionRing.injective _ _)

theorem den (p : PlaceOverPoint₂ a) (hI : ∀ z : AlgClosureRatFunc K, (∀ (a : K) (p : PlaceOverPoint₂ a), z ∈ p.O) → IsIntegral K[X] z)
    (z : AlgClosureRatFunc K) (hz : p.O.valuation z ≤ 1) : ∃ q : K[X][X], IsIntegral K[X] (aeval z q) ∧
      IsIntegral K[X] (aeval z q * z) ∧ p.O.valuation (aeval z q) = 1 := by
  classical
  haveI := faith (K := K)
  obtain ⟨q, hq0, hq⟩ := alg z
  have h1 := aeval_primPart_eq_zero hq0 hq
  obtain ⟨i, hi⟩ : ∃ i, ¬ X - C a ∣ q.primPart.coeff i := by
    by_contra hn
    push Not at hn
    exact not_isUnit_X_sub_C a (q.isPrimitive_primPart _ ((C_dvd_iff_dvd_coeff _ _).2 hn))
  refine horner p.O.valuation {W | ∃ (a : K) (p : PlaceOverPoint₂ a), W = p.O} ?_
    (fun z h => hI z fun a p => h _ ⟨a, p, rfl⟩) (int_le p) z hz _ h1 i (by rwa [pol_lt])
  rintro _ ⟨a, p, rfl⟩ r
  exact (p.pol r).1

end MoretBaillyTheory.InertiaFieldUnramified

namespace MoretBaillyTheory
open InertiaFieldUnramified
theorem inf (placeExtension_holds : MoretBaillyTheory.T.PlacesDetectIntegrality) (dec : MoretBaillyTheory.T.DecompositionGroupsLarge) : MoretBaillyTheory.T.InertiaFieldUnramified₂ := by
  intro K _ _ _ a p
  haveI := faith (K := K)
  constructor
  · intro h hg hO z
    have key : ∀ z, p.O.valuation (h z) = p.O.valuation z := fun z =>
      val_fix p.O.valuation ({ h with commutes' := hg } : AlgClosureRatFunc K ≃ₐ[K[X]] AlgClosureRatFunc K) (fun z => by
        rw [p.O.valuation_le_one_iff, p.O.valuation_le_one_iff]
        exact hO z) z (alg z)
    refine ⟨key z, fun hz => ?_⟩
    have h1 := res p z ((p.O.valuation_le_one_iff _).2 hz)
    rw [← key, map_sub, hg] at h1
    have := p.rd.add _ _ h1.le (pol_le p (C (p.π z)))
    rwa [sub_add_cancel, (p.pol _).2, eval_C, (p.rd.ker _ h1.le).2 h1, zero_add] at this
  · intro x hx1 hx
    haveI : CharZero (FractionRing K[X]) := algebraRat.charZero _
    refine core (R := K[X]) (F := FractionRing K[X]) p.O.valuation (int_le p) (den p (placeExtension_holds K).2.1)
      (fun c hc => ⟨_, res p c hc⟩) _ (fun r hr => ?_) x hx1 fun g hg => hx g (fun r => ?_) fun z => ?_
    · obtain ⟨s, rfl⟩ := (pol_lt p r).1 hr
      rw [map_mul, map_mul]
      exact mul_le_of_le_one_right' (pol_le p s)
    · exact (g.restrictScalars K[X]).commutes r
    · rw [← p.O.valuation_le_one_iff, ← p.O.valuation_le_one_iff]
      exact hg z
end MoretBaillyTheory
end
