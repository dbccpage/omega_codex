import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.Derivations
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.PointsAgree
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.FiniteAlgebraicImage


namespace AbsoluteGrothendieck.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem cuspClass_fterm_atEveryPrime (h : InAtEveryPrime p) (hsp : AlgebraicFormsSpanAtEveryPrime p)
    (hreg : ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
      [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M], RegularityStatement (Qb p) M)
    (hnb : ∀ T : PreAtEveryPrime A, T.Tower → ¬ T.Br) {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (hf : M.IsFull) (hlev : z.Level) (hz : z.Alg A)
    {y : Fin (M.d + 1) → z.G.CC} [Algebra (RatFunc ℂ_[p]) (L0.Rat p y)]
    [IsScalarTower ℂ_[p] (RatFunc ℂ_[p]) (L0.Rat p y)] [FiniteDimensional (RatFunc ℂ_[p]) (L0.Rat p y)]
    (u : L0.Rat p y) (hX : algebraMap (RatFunc ℂ_[p]) (L0.Rat p y) RatFunc.X = u)
    (hur : ∃ j i, (u : z.G.CC) = y j / y i) {x : z.G.CC} (hx : z.Cl x) (hat : z.HasBlockPointAt x y) (hT : IsTowerFormAtPointAtEveryPrime A z x) :
    ∃ S : Finset z.G.CC, finsetAlgebraicOver z.G.FF S ∧ ∀ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC)
      (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (D : Fin (M.d + 1) → z.G.CC → z.G.CC), isLogDerivations (z.G.ext hL) D →
      (∀ s ∈ S, s ∈ L) → (∀ r : L0.Rat p y, (r : z.G.CC) ∈ L) → ∀ j k, D k u ≠ 0 →
      ∀ (P : Place ℂ_[p] (L0.Rat p y)) (t : L0.Rat p y) (O : ValuationSubring z.G.CC), IsUnif P t →
        O.comap ((L0.Rat p y).val : L0.Rat p y →+* z.G.CC) = P.1 →
        O.valuation (z.E x j k * z.G.θ k / D k u * (t / dx ℂ_[p] (L0.Rat p y) t : L0.Rat p y)) < 1 := by
  obtain ⟨T, hT, io, q, hq, he⟩ := hT
  have hV : IsOpen (M.V : Set X.F) := M.ex.1
  haveI := (h.gal X A T.toPre0AtEveryPrime M.V hV).1
  have hw := (hsp X A M z hz).1
  choose g hg using fun l => exists_characterDifferential_atEveryPrime h.gal h.om T hV (hw l)
  let g0 : Fin (M.d + 1) → T.M M.V := fun l => ⟨g l, characterDifferential_mem_atEveryPrime h.gal h.om T hV (hw l) (hg l)⟩
  let φ : T.M M.V →+* z.G.CC := io.comp (algebraMap (T.M M.V) T.KK)
  obtain ⟨S, hS, hS'⟩ := exists_finset_algebraic_containing_image z.G (k := Qb p) φ (fun c => (z.G.memIffMemRangeEmbedding _).mpr ⟨_, (hq.1 c).symm⟩) hq.2.2.1
  refine ⟨S, hS, fun L x0 F hL D hD h1 h2 j k hk P t O ht hO => ?_⟩
  have hφ := hS' L (isDer_of_isLogDerivations z.G hL hD k).2.1 h1
  have hE : ∀ j k, z.E x j k * z.G.θ k = - (io (g j) * D k (io T.x)) := fun j k => by
    rw [← pullback_form_mul_theta_eq_atEveryPrime h hsp T z hz hg z.G hq hL hD (hφ (algebraMap (RatFunc (Qb p)) (T.M M.V) RatFunc.X)), PtAtEveryPrime.E, he]
    simp [GaussField₂.frm]
  obtain ⟨⟨r, Y, hr, hY⟩, -⟩ := h.r1 X M z hf hlev x hx
  obtain ⟨k0, hk0⟩ : ∃ k0, z.G.frm (z.c k0) Y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hat.1 (funext fun i => funext fun k => by rw [hY, hcon, mul_zero]; rfl)
  have hE0 : z.E x k0 k0 ≠ 0 := by
    have : z.E x k0 k0 = r * z.G.frm (z.c k0) Y * z.G.frm (z.c k0) Y := by
      have h5 : ∀ W : z.G.CC, z.G.frm (z.c k0) (fun i => r * Y i * W) = r * z.G.frm (z.c k0) Y * W := fun W => by
        simp only [GaussField₂.frm, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp only [PtAtEveryPrime.E, hY, h5]
    rw [this]
    exact mul_ne_zero (mul_ne_zero hr hk0) hk0
  obtain ⟨la, hla⟩ := hat.2 k0
  have hθ : z.G.θ k0 ≠ 0 := fun h0 => by simpa [h0] using norm_theta_eq_one₂ z.G k0
  have hla0 : la * z.G.θ k0 ≠ 0 := mul_ne_zero (left_ne_zero_of_mul (hla k0 ▸ hE0)) hθ
  have hD0 : - D k0 (io T.x) ≠ 0 := neg_ne_zero.mpr (right_ne_zero_of_mul (neg_ne_zero.mp (hE k0 k0 ▸ mul_ne_zero hE0 hθ)))
  have hy : ∀ l, io (g l) * - D k0 (io T.x) = y l * (la * z.G.θ k0) := fun l => by
    have := hE l k0
    rw [hla] at this
    linear_combination -this
  obtain ⟨j1, i1, hu⟩ := hur
  have h3 := hreg (T.M M.V) ℂ_[p] (L0.Rat p y) z.G.CC (L0.Rat p y).val φ z.G.C' L (D k) (fun c => hq.1 c)
    (fun c => (z.G.memIffMemRangeEmbedding _).mpr ⟨c, rfl⟩) (isDer_of_isLogDerivations z.G hL hD k) hφ h2
    ⟨g0 j1 / g0 i1, u, by
      rw [map_div₀]
      change io (g j1) / io (g i1) = (u : z.G.CC)
      rw [hu, ← mul_div_mul_right _ _ hD0, hy, hy, mul_div_mul_right _ _ hla0], by
      rw [← hX]
      exact (transcendental_algebraMap_iff (algebraMap (RatFunc ℂ_[p]) (L0.Rat p y)).injective).mpr
        RatFunc.transcendental_X⟩ (by rw [hX]; exact hk) (g0 j)
    (mem_WW_zero_of_om_atEveryPrime h T (fun O d hd => by_contra fun h1 => hnb T hT ⟨O, d, h1, hd⟩) hV (hw j) (hg j)) P t O ht hO
  rw [hX] at h3
  rw [hE, neg_div, neg_mul, Valuation.map_neg]
  exact h3

theorem cuspClass_derivation_ww_atEveryPrime (h : InAtEveryPrime p) (hsp : AlgebraicFormsSpanAtEveryPrime p) (hfl : FiniteSetInFiniteExtension p)
    (hreg : ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
      [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M], RegularityStatement (Qb p) M)
    (hnb : ∀ T : PreAtEveryPrime A, T.Tower → ¬ T.Br) {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (hf : M.IsFull) (hlev : z.Level) (hz : z.Alg A)
    {XX : Finset z.G.CC} (hXX : z.Reps XX) {y : Fin (M.d + 1) → z.G.CC}
    (hyalg : ∀ j k, isAlgebraicOverSubfield z.G.FF (y j / y k)) {N : ℕ} {w : z.G.CC → ℕ} (hN : N ≠ 0)
    (hw : ∀ x ∈ XX, w x ≠ 0 → z.HasBlockPointAt x y ∧ IsTowerFormAtPointAtEveryPrime A z x)
    (heq : ∀ i k, (N : z.G.CC) * z.etaAt XX y i k = ∑ x ∈ XX, (w x : z.G.CC) * z.eta x i k)
    [Algebra (RatFunc ℂ_[p]) (L0.Rat p y)] [IsScalarTower ℂ_[p] (RatFunc ℂ_[p]) (L0.Rat p y)]
    [FiniteDimensional (RatFunc ℂ_[p]) (L0.Rat p y)] (u : L0.Rat p y)
    (hX : algebraMap (RatFunc ℂ_[p]) (L0.Rat p y) RatFunc.X = u) (hu : (u : z.G.CC) ∉ z.G.C')
    (hur : ∃ j i, (u : z.G.CC) = y j / y i) (f : Fin (M.d + 1) → L0.Rat p y)
    (hAB : ∀ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F)
      (D : Fin (M.d + 1) → z.G.CC → z.G.CC), isLogDerivations (z.G.ext hL) D → (∀ r : L0.Rat p y, (r : z.G.CC) ∈ L) →
      ∀ j k, z.G.frm (z.c j) (fun i => z.etaAt XX y i k) * z.G.θ k = (f j : z.G.CC) * D k u) :
    ∀ j, f j ∈ FunctionFieldAdelesRiemannRoch.WW (0 : FunctionFieldAdelesRiemannRoch.Dv ℂ_[p] (L0.Rat p y)) := by
  classical
  intro j
  obtain ⟨S0, hS0, hS0'⟩ := exists_finset_algebraic_containing_image z.G (k := ℂ_[p]) ((L0.Rat p y).val : L0.Rat p y →+* z.G.CC)
    (fun c => (z.G.memIffMemRangeEmbedding _).mpr ⟨c, rfl⟩) (by
      obtain ⟨a, b, hab⟩ := hur
      rw [hX]
      change isAlgebraicOverSubfield z.G.FF (u : z.G.CC)
      rw [hab]
      exact hyalg a b)
  have h1 := fun (x : {x // x ∈ XX ∧ w x ≠ 0}) => cuspClass_fterm_atEveryPrime h hsp hreg hnb z hf hlev hz u hX hur (hXX.1 x x.2.1)
    (hw x x.2.1 x.2.2).1 (hw x x.2.1 x.2.2).2
  choose S hS hS' using h1
  haveI : Finite {x // x ∈ XX ∧ w x ≠ 0} := (XX.finite_toSet.subset fun x (hx : x ∈ XX ∧ w x ≠ 0) => hx.1).to_subtype
  haveI := Fintype.ofFinite {x // x ∈ XX ∧ w x ≠ 0}
  obtain ⟨L, x0, F, hL, D, a1, hD, a2, a3⟩ := hfl _ z.G (S0 ∪ Finset.univ.biUnion S) fun s hs => by
    rcases Finset.mem_union.mp hs with hs | hs
    · exact hS0 s hs
    · obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.mp hs
      exact hS x s hx
  have hR := hS0' L (a2 0).2.1 fun s hs => a1 s (Finset.mem_union_left _ hs)
  obtain ⟨k, hk⟩ := a3 _ (hR u) hu
  replace hk : D k (u : z.G.CC) ≠ 0 := hk
  refine mem_WW_zero_of_div_dx_mem _ fun P t ht => ?_
  obtain ⟨O, hO⟩ := valuationRingExtends_holds _ _ ((L0.Rat p y).val : L0.Rat p y →+* z.G.CC) P.1
  have hN' : (N : z.G.CC) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h2 : ((f j * (t / dx ℂ_[p] (L0.Rat p y) t) : L0.Rat p y) : z.G.CC) = (N : z.G.CC)⁻¹ * ∑ x ∈ XX,
      (w x : z.G.CC) * (z.E x j k * z.G.θ k / D k u * (t / dx ℂ_[p] (L0.Rat p y) t : L0.Rat p y)) := by
    have h3 : (N : z.G.CC) * z.G.frm (z.c j) (fun i => z.etaAt XX y i k) = ∑ x ∈ XX, (w x : z.G.CC) * z.E x j k := by
      simp only [PtAtEveryPrime.E, GaussField₂.frm, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_left_comm, heq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    have h4 := hAB L x0 F hL D hD hR j k
    rw [eq_inv_mul_iff_mul_eq₀ hN', IntermediateField.coe_mul, ← (div_eq_iff hk).mpr h4]
    generalize ((t / dx ℂ_[p] (L0.Rat p y) t : L0.Rat p y) : z.G.CC) = τ
    calc _ = (N : z.G.CC) * z.G.frm (z.c j) (fun i => z.etaAt XX y i k) * (z.G.θ k / D k u * τ) := by ring
      _ = _ := by
        rw [h3, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by ring
  have hNO : O.valuation (N : z.G.CC)⁻¹ ≤ 1 := by
    have := P.2.1 (N : ℂ_[p])⁻¹
    rw [← hO] at this
    rw [O.valuation_le_one_iff]
    simpa using this
  have h5 : O.valuation ((f j * (t / dx ℂ_[p] (L0.Rat p y) t) : L0.Rat p y) : z.G.CC) < 1 := by
    rw [h2, map_mul]
    refine mul_lt_one_of_nonneg_of_lt_one_right hNO zero_le' ?_
    refine Valuation.map_sum_lt _ one_ne_zero fun x hx => ?_
    by_cases h0 : w x = 0
    · simp [h0]
    rw [map_mul]
    refine mul_lt_one_of_nonneg_of_lt_one_right ((O.valuation_le_one_iff _).mpr (natCast_mem O _)) zero_le' ?_
    exact hS' ⟨x, hx, h0⟩ L x0 F hL D hD (fun s hs => a1 s (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hs⟩))) hR j k hk P t O ht hO
  have h6 := ht.2.2 _ ((valuation_lt_one_iff_map_of_inv_mem_iff P.1 O ((L0.Rat p y).val : L0.Rat p y →+* z.G.CC)
    (f j * (t / dx ℂ_[p] (L0.Rat p y) t)) (by rw [← hO]; rfl)).mpr h5)
  rw [← P.1.valuation_le_one_iff]
  rw [show f j * (t / dx ℂ_[p] (L0.Rat p y) t) = f j / dx ℂ_[p] (L0.Rat p y) t * t by ring, map_mul] at h6
  exact (mul_le_iff_le_one_left ((Valuation.pos_iff _).mpr ht.1)).mp h6

end

end AbsoluteGrothendieck.TowerFormsPoints.KY
