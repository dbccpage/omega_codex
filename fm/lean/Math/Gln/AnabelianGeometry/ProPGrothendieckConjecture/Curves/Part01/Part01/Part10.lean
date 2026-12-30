import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part26
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.LineFamily.InvolutionLevel

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.SurfaceActionWeightCriterion (valuation_map_lt_one_iff_of_mem_iff₂ valuation_map_eq_one_iff)
variable {p : ℕ} [hp : Fact p.Prime]
section
variable {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L L' : IntermediateField (Qb p) F} {x a : F} {V V' W W' : ValuationSubring F}
theorem valuation_lt_one_of_absValue_lt_one (w : IsSpecialFibrePoint₂ p v W) (h : v a < 1) : W.valuation a < 1 := (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).2 (or_iff_not_imp_left.2 fun n m => by
  have := w.1 _ m
  rw [map_inv₀, inv_le_one₀ (v.pos n)] at this
  exact this.not_gt h)
theorem mem_valuationSubring_of_mem_Lr (w : IsSpecialFibrePoint₂ p v W) (h : a ∈ ModelLocalRing L x W) : a ∈ W := by
  obtain ⟨y, m, -, b, -, b2, b3⟩ := h
  exact (W.valuation_le_one_iff _).1 (by simpa [b2] using (W.valuation_le_one_iff _).2 (d3_pt w m (mem_regularOnSpecialFibreChart_of_mem_modelChart b3)))
theorem mem_field_of_mem_Lr (h : a ∈ ModelLocalRing L x W) : a ∈ L := by
  obtain ⟨y, -, -, b, b1, b2, b3⟩ := h
  have b0 : b ≠ 0 := fun e => by simp [e] at b2
  simpa [b0] using div_mem b3.1 b1.1
theorem mem_localRing_of_mem_chart {y : F} (m : y ∈ W) (e : y = x ∨ y = x⁻¹) (h : a ∈ ModelChart L y) : a ∈ ModelLocalRing L x W := ⟨y, m, e, 1, mem_modelChart_iff_mem_integralChartSubring.2 (one_mem _), map_one _, by rwa [mul_one]⟩
theorem specializes_of_le_field (l : L ≤ L') (h : PlaceLiesInResidueDisc L' x W V) : PlaceLiesInResidueDisc L x W V :=
  ⟨h.1, fun a ⟨y, m, e, b, b1, b2, b3⟩ => h.2 a ⟨y, m, e, b, ⟨l b1.1, b1.2⟩, b2, l b3.1, b3.2⟩⟩
variable (σ : RingAut F) (sc : ∀ c, σ (algebraMap (Qb p) F c) = algebraMap _ F c)
include sc
theorem place_of_place_of_mem_iff (e : ∀ a, σ a ∈ V' ↔ a ∈ V) (h : IsPlaceTrivialOnConstants (Qb p) V') : IsPlaceTrivialOnConstants (Qb p) V :=
  ⟨fun o => h.1 (eq_top_iff.2 (σ.surjective.forall.2 fun a _ => (e a).2 (o.ge (ValuationSubring.mem_top a)))),
    fun a m => (e a).1 (h.2 _ (m.algHom (AlgEquiv.ofRingEquiv (f := σ) sc).toAlgHom))⟩
theorem specializes_of_map (e : ∀ a, σ a ∈ V' ↔ a ∈ V) (l : ∀ a ∈ ModelLocalRing L x W, σ a ∈ ModelLocalRing L x W' ∧ (W.valuation a < 1 → W'.valuation (σ a) < 1)) (h : PlaceLiesInResidueDisc L x W' V') : PlaceLiesInResidueDisc L x W V :=
  ⟨place_of_place_of_mem_iff σ sc e h.1, fun a m => (h.2 _ (l a m).1).imp fun c k => ⟨(valuation_map_lt_one_iff_of_mem_iff₂ (e := σ.toRingHom) e _).1 (by
    change V'.valuation (σ _) < 1
    rw [map_sub σ, sc]; exact k.1), fun o => k.2 ((l a m).2 o)⟩⟩
theorem map_mem_localRing_of_mem (e : ∀ a, σ a ∈ W' ↔ a ∈ W) (l : ∀ a ∈ L, σ a ∈ L) (sx : σ x = x) (h : a ∈ ModelLocalRing L x W) : σ a ∈ ModelLocalRing L x W' := by
  obtain ⟨y, m, o, b, b1, b2, b3⟩ := h
  have sy : σ y = y := by rcases o with rfl | rfl; exacts [sx, by rw [map_inv₀, sx]]
  have k : ∀ a ∈ ModelChart L y, σ a ∈ ModelChart L y := fun a m => ⟨l a m.1, d3_val.2 fun U s => d3_val.1 m.2 (U.comap σ.toRingHom) fun z o => by
    have : σ z = z := by rcases o with rfl | ⟨c, -, rfl⟩; exacts [sy, sc c]
    exact show σ z ∈ U from this.symm ▸ s o⟩
  exact ⟨y, sy ▸ (e y).2 m, o, σ b, k b b1, (valuation_map_eq_one_iff (e := σ.toRingHom) e b).2 b2, map_mul σ a b ▸ k _ b3⟩
omit sc
variable (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖)
include vc in
theorem smallForm_key (w : IsSpecialFibrePoint₂ p v W) (s : PlaceLiesInResidueDisc L x W V) (s' : PlaceLiesInResidueDisc L x W' V) (a0 : a ≠ 0) (h : a ∈ ModelLocalRing L x W) (h' : a⁻¹ ∈ ModelLocalRing L x W') : a ∈ W' := by
  by_contra n
  obtain ⟨c, c1, c2⟩ := s'.2 _ h'
  replace c2 := c2 ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).2 (.inr (by rwa [inv_inv])))
  obtain ⟨b, b1, -⟩ := s.2 _ h
  have aV : V.valuation a ≤ 1 := by simpa using V.valuation.map_add_le b1.le ((V.valuation_le_one_iff _).2 (s.1.2 _ (isAlgebraic_algebraMap b)))
  obtain ⟨e, e1, e2⟩ := s.2 (algebraMap _ F c * a) (by
    obtain ⟨y, m, o, b, b1, b2, b3⟩ := h
    exact ⟨y, m, o, b, b1, b2, mul_assoc _ a b ▸ mem_modelChart_iff_mem_integralChartSubring.2 (mul_mem (mem_modelChart_iff_mem_integralChartSubring.1 ⟨L.algebraMap_mem c, d3_in (.inr ⟨c, c2.le, rfl⟩)⟩) (mem_modelChart_iff_mem_integralChartSubring.1 b3))⟩)
  replace e2 := e2 (valuation_lt_one_of_absValue_lt_one w (abv_mul_lt_of_lt_of_le_one (by rwa [vc]) (w.1 _ (mem_valuationSubring_of_mem_Lr w h))))
  have k : V.valuation ((a⁻¹ - algebraMap _ F c) * a) < 1 := by rw [map_mul]; exact (mul_le_of_le_one_right' aV).trans_lt c1
  have := V.valuation.map_add_lt k e1
  rw [sub_mul, inv_mul_cancel₀ a0, sub_add_sub_cancel, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← map_one (algebraMap (Qb p) F), ← map_sub, ← map_inv₀, map_eq_zero] at this
  exact this.elim (fun o => by simp [← sub_eq_zero.1 o] at e2) (· (s.1.2 _ (isAlgebraic_algebraMap _)))
include na vc
theorem mem_of_place_in_unique_disc (g : Gd v D L x) (w : IsSpecialFibrePoint₂ p v W) (w' : IsSpecialFibrePoint₂ p v W') (s : PlaceLiesInResidueDisc L x W V) (s' : PlaceLiesInResidueDisc L x W' V) (l : a ∈ L) (h : a ∈ W) : a ∈ W' := by
  obtain ⟨b, ⟨y, m, o, f, f1, f2, f3⟩, k⟩ := g.2.2 W w a l h
  obtain ⟨y1, y2, -⟩ := d3_x na vc g.1.1 o
  have y0 : y ≠ 0 := fun e => by simp [e] at y2
  have f0 : f ≠ 0 := fun e => by simp [e] at f2
  have m' : y ∈ W' := (W'.mem_or_inv_mem y).elim id fun i => smallForm_key vc w s s' y0 (mem_localRing_of_mem_chart m o ⟨y1, d3_in (.inl rfl)⟩)
    (mem_localRing_of_mem_chart i (by rcases o with rfl | rfl <;> simp) ⟨inv_mem y1, d3_in (.inl rfl)⟩)
  have := smallForm_key vc w s s' (inv_ne_zero f0) ⟨y, m, o, f, f1, f2, by rw [inv_mul_cancel₀ f0]; exact mem_modelChart_iff_mem_integralChartSubring.2 (one_mem _)⟩ (by rw [inv_inv]; exact mem_localRing_of_mem_chart m' o f1)
  simpa [f0] using add_mem (w'.2.1 _ k) (mul_mem (d3_pt w' m' (mem_regularOnSpecialFibreChart_of_mem_modelChart f3)) this)
end
variable {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK}
theorem genus_one_of_unramified (g : IsFunctionFieldOfGenus (Qb p) (fx (Qb p) T.af ⊤) 1) (N : OpenSubgroup Y.Q) (n : N.toSubgroup.Normal) (h : ∀ V d, IsPlaceTrivialOnConstants (Qb p) V → Kv (T.af d) V → d ∈ N) : IsFunctionFieldOfGenus (Qb p) (fx (Qb p) T.af N) 1 := by
  obtain ⟨m, hm⟩ := fixedField_openSubgroup_isFunctionField T N
  let _ : Algebra (fx (Qb p) T.af ⊤) (fx (Qb p) T.af N) := (inclusion (tower_fixedField_top_le T N)).toRingHom.toAlgebra
  have : IsScalarTower (Qb p) (fx (Qb p) T.af ⊤) (fx (Qb p) T.af N) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional (fx (Qb p) T.af ⊤) (fx (Qb p) T.af N) := (tower_finrank_level_eq_index T N N.isOpen).1
  suffices m = 1 from this ▸ hm
  obtain ⟨_, _, _, e1⟩ := hm
  obtain ⟨_, _, _, e2⟩ := g
  have h1 := (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.riemannHurwitzFormula_holds₄ (Qb p) (fx (Qb p) T.af ⊤) (fx (Qb p) T.af N) (fun _ => 1) fun P V t hV hu => (SurfaceActionWeightCriterion.level_ord_eq_one T _ N.isOpen n (fun O d o => h O.1 d ⟨O.2.2, fun z i => by
    obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ z (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible i.isIntegral))
    exact O.2.1 c⟩ fun z => (o z).symm) P V t hV hu).symm).2
  rw [e1, e2] at h1
  simp only [sub_self, finsum_zero, add_zero, Nat.cast_one, mul_one, mul_zero] at h1
  omega
variable (T v x) in
def oneBranchPlaceInDisc (O : Subgroup Y.Q) : Prop := ∀ W V V' d d', IsSpecialFibrePoint₂ p v W → PlaceLiesInResidueDisc (fx (Qb p) T.af O) x W V → PlaceLiesInResidueDisc (fx (Qb p) T.af O) x W V' → d ≠ 1 → Kv (T.af d) V → d' ≠ 1 → Kv (T.af d') V' →
  ∀ a ∈ fx (Qb p) T.af O, a ∈ V' ↔ a ∈ V
theorem oneBranchPlaceInDisc_top_of_goodOrdinary {r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q} (mk : IsGoodOrdinaryGenusOne T v D x S) : oneBranchPlaceInDisc T v x ⊤ := fun W V V' d d' w s s' n k n' k' a m => by
  obtain ⟨-, -, -, -, U, u1, u2⟩ := mk
  obtain ⟨i, q, e⟩ := u2 V d s.1 n k
  obtain ⟨j, o, e'⟩ := u2 V' d' s'.1 n' k'
  have t : ∀ q, ∀ a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W, T.af q a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W ∧ (W.valuation a < 1 → W.valuation (T.af q a) < 1) := fun q a m => by
    rw [(tower_mem_fixedField_top_iff T a).1 (mem_field_of_mem_Lr m)]; exact ⟨m, id⟩
  obtain rfl := (u1 i).2.2 j W w (specializes_of_map _ (T.lin.1 q) e (t q) s) (specializes_of_map _ (T.lin.1 o) e' (t o) s')
  have := (e' a).trans (e a).symm
  rwa [(tower_mem_fixedField_top_iff T a).1 m, (tower_mem_fixedField_top_iff T a).1 m] at this
theorem af_mem_fx_of_normal {U : Subgroup Y.Q} (n : U.Normal) (q : Y.Q) {a} (m : a ∈ fx (Qb p) T.af U) : T.af q a ∈ fx (Qb p) T.af U := (tower_mem_fixedField_iff T _ _).2 fun d o => by
  rw [← gal_mul, show d * q = q * (q⁻¹ * d * q⁻¹⁻¹) by group, gal_mul, (tower_mem_fixedField_iff T _ _).1 m _ (n.conj_mem d o _)]
variable (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖)
include na vc
theorem oneBranchPlaceInDisc_of_Gd (top : oneBranchPlaceInDisc T v x ⊤) (hx : x ∈ fx (Qb p) T.af ⊤) (iso : ∀ d a, v (T.af d a) = v a) (U : OpenSubgroup Y.Q) (n : U.toSubgroup.Normal) (g : Gd v D (fx _ T.af U) x)
    (st : ∀ W d, IsSpecialFibrePoint₂ p v W → Kv (T.af d) W → d ∈ U) : oneBranchPlaceInDisc T v x U := fun W V V' d d' w s s' n1 k n' k' a m => by
  obtain ⟨o, -, e⟩ := exists_conj_valuationSubring_of_eq_on_fixedField T ⊤ V V' fun z m => (top W V V' d d' w (specializes_of_le_field (tower_fixedField_top_le T _) s) (specializes_of_le_field (tower_fixedField_top_le T _) s') n1 k n' k' z m).symm
  obtain ⟨Z, z⟩ : ∃ Z : ValuationSubring T.KK, ∀ a, T.af o a ∈ W ↔ a ∈ Z := ⟨W.comap (T.af o).toRingHom, fun _ => .rfl⟩
  have w' : IsSpecialFibrePoint₂ p v Z := ⟨fun a m => iso o a ▸ w.1 _ ((z a).2 m), fun a l => (z a).1 (w.2.1 _ ((iso o a).trans_lt l)), fun c l => (z _).1 ((T.lin.1 o c).symm ▸ w.2.2.1 c l), by
    obtain ⟨a, a1, a2⟩ := (T.af o).surjective.exists.1 w.2.2.2
    exact ⟨a, iso o a ▸ a1, mt (z a).2 a2⟩⟩
  have t := specializes_of_map _ (T.lin.1 o) e (fun a m => ⟨map_mem_localRing_of_mem _ (T.lin.1 o) z (fun _ => af_mem_fx_of_normal n o) ((tower_mem_fixedField_top_iff T x).1 hx o) m, (valuation_map_lt_one_iff_of_mem_iff₂ (e := (T.af o).toRingHom) z a).2⟩) s'
  obtain ⟨c, cU, f⟩ := exists_conj_valuationSubring_of_eq_on_fixedField T U W Z fun z m => ⟨mem_of_place_in_unique_disc na vc g w w' s t m, mem_of_place_in_unique_disc na vc g w' w t s m⟩
  have := st W (o * c) w fun a => by rw [gal_mul, z, f]
  rw [← e a, (tower_mem_fixedField_iff T _ _).1 m o ((mul_mem_cancel_right cU).1 this)]
theorem isUnramifiedOverLayer_of_pow_sub_one_lt_one (ds : OrdinaryDiscs) (b0 : B0) (hF : CentralizerFixesRootsOfUnity T) (hx : x ∈ fx (Qb p) T.af ⊤) (hD : D x = 1) (O : OpenSubgroup Y.Q) (g : Gd v D (fx _ T.af O) x) (oc : oneBranchPlaceInDisc T v x O) {y : T.KK}
    (m : y ^ p ∈ fx (Qb p) T.af O) (l : v (y ^ p - 1) < 1) : IsUnramifiedOverLayer T O y := fun V pl d o k => by
  by_contra n
  have y1 : v (y ^ p) = 1 := (abv_eq_of_abv_sub_lt₂ na (l.trans_eq (map_one v).symm)).trans (map_one v)
  have y0 : y ≠ 0 := fun e => by simp [e, hp.out.ne_zero] at y1
  have sm : v (p * D y / y) < 1 := by
    have := (g.1.2.2.2.2 _ (sub_mem m (one_mem _))).2
    rw [hD, map_one, mul_one, map_sub, D.map_one_eq_zero, sub_zero] at this
    rw [← logDeriv_pow_prime y0, map_div₀, y1, div_one]
    exact this.trans_lt l
  obtain ⟨d1, d2⟩ := ds p Y T v D x hF na vc hx hD O g
  obtain ⟨W, w, s⟩ := d1 V pl
  obtain ⟨A, t, φ, e, u, -, f, -⟩ := d2 W w
  have ne : ∀ d, T.af d y ≠ y → d ≠ 1 := fun d n e => n (by rw [e, map_one]; rfl)
  refine (valuation_lt_one_of_absValue_lt_one w ?_).ne (b0 p Y T v D x hF na vc hx hD O g y W V t d o m w u s k n fun V' s' => or_iff_not_imp_right.2 fun h => ?_)
  · obtain ⟨z, z1, z2⟩ : ∃ z ∈ ModelLocalRing (fx (Qb p) T.af O) x W, v (D z) = 1 := by
      obtain ⟨x1, x2, -⟩ := d3_x na vc g.1.1 (.inl rfl)
      exact (W.mem_or_inv_mem x).elim (fun i => ⟨x, mem_localRing_of_mem_chart i (.inl rfl) ⟨x1, d3_in (.inl rfl)⟩, by simp [hD]⟩)
        fun i => ⟨x⁻¹, mem_localRing_of_mem_chart i (.inr rfl) ⟨inv_mem x1, d3_in (.inl rfl)⟩, by simp [D.leibniz_inv, hD, x2]⟩
    obtain ⟨b, b1, -⟩ := (f ⟨z, e.ge z1⟩).2.2.2
    rw [← show b * D t = D z from b1, map_mul] at z2
    refine abv_mul_lt_of_lt_of_le_one ?_ (w.1 _ (mem_valuationSubring_of_mem_Lr w (e.le t.2)))
    rw [div_eq_mul_inv _ (D t)]
    exact abv_mul_lt_of_lt_of_le_one sm (by rw [map_inv₀, ← eq_inv_of_mul_eq_one_left z2]; exact w.1 _ (mem_valuationSubring_of_mem_Lr w (e.le b.2)))
  · push Not at h
    obtain ⟨c, -, c1, c2⟩ := h
    exact oc W V V' d c w s s' (ne d n) k (ne c c2) c1
end ProPGrothendieck.CurveTowers.A.P
