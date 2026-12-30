import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part20
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.ClassCount

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.B
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂ PlaceLiesInLocalDisc)
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_algebraMap_eq_of_isAlgebraic₄ {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] {a : F} (h : IsAlgebraic k a) : ∃ c, algebraMap k F c = a :=
  minpoly.mem_range_of_degree_eq_one k a (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral))
theorem b1_eq {E F : Type} [Field E] [Field F] (i : E →+* F) (V : ValuationSubring F) : (V.comap i).valuation.IsEquiv (V.valuation.comap i) :=
  Valuation.isEquiv_iff_val_le_one.2 fun {x} => by rw [ValuationSubring.valuation_le_one_iff, Valuation.comap_apply, ValuationSubring.valuation_le_one_iff]; rfl
theorem b1_lt {E F : Type} [Field E] [Field F] (i : E →+* F) (V : ValuationSubring F) (a : E) : (V.comap i).valuation a < 1 ↔ V.valuation (i a) < 1 := Valuation.isEquiv_iff_val_lt_one.1 (b1_eq i V)
theorem inv_notMem_valuationSubring_of_lt_one {F : Type} [Field F] {V : ValuationSubring F} {a : F} (h : V.valuation a < 1) (a0 : a ≠ 0) : a⁻¹ ∉ V := fun m => by
  have := mul_lt_one_of_lt_of_le h ((V.valuation_le_one_iff _).2 m)
  rw [← map_mul, mul_inv_cancel₀ a0, map_one] at this
  exact lt_irrefl _ this
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L M : IntermediateField (Qb p) F} {W W' : ResidueDisc₂ F} {s : F}
theorem b1_tr (h : D s ≠ 0) : Transcendental (Qb p) s := fun a => by
  obtain ⟨c, rfl⟩ := exists_algebraMap_eq_of_isAlgebraic₄ a
  exact h (D.map_algebraMap c)
theorem valuation_lt_one_of_absoluteValue_lt_one {V : ValuationSubring F} (h : IsSpecialFibrePoint₂ p v V) {a : F} (m : v a < 1) : V.valuation a < 1 := by
  refine lt_of_not_ge fun o => ?_
  have a0 : a ≠ 0 := fun e => by rw [e, map_zero] at o; exact absurd o (not_le.2 zero_lt_one)
  have := h.1 a⁻¹ ((V.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ o))
  rw [map_inv₀, inv_le_one₀ (v.pos a0)] at this
  exact absurd m (not_lt.2 this)
theorem disc_parameter_eq_one_and_ne_algebraMap (h : IsDiscParameter₂ v D L W s) : v s = 1 ∧ ∀ c, s ≠ algebraMap (Qb p) F c := by
  obtain ⟨-, -, -, -, -, m, φ, e, h, -⟩ := h
  obtain ⟨h1, ⟨⟨n, h2⟩, h3⟩, -⟩ := h ⟨s, m⟩
  have h4 := h3 ⟨1, rfl⟩
  simp only [e, PowerSeries.coeff_X] at h2 h4
  refine ⟨le_antisymm ?_ (by simpa using h4), fun c o => ?_⟩
  · rw [← h2]; split_ifs <;> simp
  · simpa [PowerSeries.coeff_C] using congrArg (PowerSeries.coeff 1) (e.symm.trans (h1 c o))
theorem b1_sz (h : IsDiscParameter₂ v D L W s) (h' : IsDiscParameter₂ v D M W' s) (le : W.A ≤ W'.A) {V} (z : PlaceLiesInLocalDisc p W' V) : PlaceLiesInLocalDisc p W V := ⟨z.1, fun a m => (z.2 a (le m)).imp fun c o => ⟨o.1, fun t => o.2 <| by
  have s0 : s ≠ 0 := by simpa using (disc_parameter_eq_one_and_ne_algebraMap h).2 0
  have aL := ((h.2.2.1 a).1 m).1
  obtain ⟨b, b1, b2⟩ := (h.2.2.2.2.1 (a / s) (div_mem aL h.2.1.1)).2 ((W.W.valuation_le_one_iff _).1 (by rw [map_div₀]; exact div_le_one_of_le₀ (h.2.1.2.2 a aL t) zero_le))
  have : a = s * (a / s - b + b) := by field_simp; ring
  show W'.W.valuation a < 1
  rw [this, map_mul]
  exact mul_lt_one_of_lt_of_le h'.2.1.2.1 ((W'.W.valuation_le_one_iff _).2 (add_mem (h'.1.2.1 _ b2) (h'.2.2.2.1 _ (le b1))))⟩⟩
theorem algebraMap_mem_disc_ring_of_norm_le_one (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (h : IsDiscParameter₂ v D L W s) {c : Qb p} (m : ‖c‖ ≤ 1) : algebraMap _ F c ∈ W.A :=
  (h.2.2.1 _).2 ⟨L.algebraMap_mem c, (vc c).trans_le m, fun _ z => z.1.2 _ (isAlgebraic_algebraMap c)⟩
theorem smul_add_mem_disc_ring_and_uniformizer (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (h : IsDiscParameter₂ v D L W s) {t e : Qb p} (ht : ‖t‖ = 1) (he : ‖e‖ < 1) {s' : F} (hs : s' = t • s + algebraMap _ _ e) : s' ∈ W.A ∧ IsParameterAt L W.W s' := by
  have s0 : s ≠ 0 := by simpa using (disc_parameter_eq_one_and_ne_algebraMap h).2 0
  obtain ⟨m, -⟩ := h.2.2.2.2.2
  have t0 : t ≠ 0 := fun o => by simp [o] at ht
  have a : s' ∈ W.A := by rw [hs, Algebra.smul_def]; exact add_mem (mul_mem (algebraMap_mem_disc_ring_of_norm_le_one vc h ht.le) m) (algebraMap_mem_disc_ring_of_norm_le_one vc h he.le)
  have t1 : W.W.valuation (algebraMap _ F t) = 1 := ((W.W.valuation_le_one_iff _).2 (h.1.2.2.1 t ht.le)).eq_of_not_lt fun o =>
    inv_notMem_valuationSubring_of_lt_one o ((map_ne_zero _).2 t0) (by rw [← map_inv₀]; exact h.1.2.2.1 _ (by simp [ht]))
  have e1 : W.W.valuation s' = W.W.valuation s := by
    have : s' = s * (algebraMap _ _ t + algebraMap _ _ e / s) := by rw [hs, Algebra.smul_def]; field_simp
    rw [this, map_mul, Valuation.map_add_eq_of_lt_left, t1, mul_one]
    rw [t1]
    exact valuation_lt_one_of_absoluteValue_lt_one h.1 (by rwa [map_div₀, (disc_parameter_eq_one_and_ne_algebraMap h).1, vc, div_one])
  exact ⟨a, ((h.2.2.1 _).1 a).1, e1 ▸ h.2.1.2⟩
theorem b1_sh (o : p ≠ 2) (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (h : IsSmoothWithCoordinate v D L s) (c : Qb p) (m : ‖c‖ ≤ 1) : IsSmoothWithCoordinate v D L (s + algebraMap _ _ c) := by
  obtain ⟨-, h1, h2⟩ := (s0_holds p F v D L o na vc s h).2 _ (add_mem h.1.1 (L.algebraMap_mem c))
  exact h2 ((h1 ((na _ _).trans (max_le h.1.2.1 ((vc c).trans_le m)))).2 (by rw [map_add, D.map_algebraMap, add_zero]))
variable {E : Type} [Field E] [Algebra (Qb p) E] {v' : AbsoluteValue E ℝ} {D' : Derivation (Qb p) E E} {L' : IntermediateField (Qb p) E} {ι : E →ₐ[Qb p] F} {t : E}
  (hv : ∀ a, v' a = v (ι a)) (hD : ∀ a, ι (D' a) = D (ι a))
theorem apply_mem_map_intermediateField_iff (a : E) : ι a ∈ L'.map ι ↔ a ∈ L' := ⟨fun ⟨_, m, e⟩ => ι.injective e ▸ m, fun m => ⟨a, m, rfl⟩⟩
include hv hD in
theorem Sm_of_Sm_map (h : IsSmoothWithCoordinate v D (L'.map ι) (ι t)) : IsSmoothWithCoordinate v' D' L' t := by
  classical
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩ := h
  refine ⟨⟨(apply_mem_map_intermediateField_iff t).1 h1, (hv t).trans_le h2, fun b m => ?_⟩, fun A => ?_, fun a m o => ?_, fun o => h6 (by rw [← hD, o, map_zero]), fun a m => ?_⟩
  · rw [hv, map_sub, map_pow]; exact h3 _ ((apply_mem_map_intermediateField_iff b).2 m)
  · obtain ⟨N, ϖ, n1, n2, n3, n4⟩ := h4 (A.image fun a : L' => ⟨ι a, (apply_mem_map_intermediateField_iff _).2 a.2⟩)
    refine ⟨N.comap ι.toRingHom, ϖ, fun a m => (apply_mem_map_intermediateField_iff a).1 (n1 m), fun a m => n2 _ (Finset.mem_image_of_mem _ m), show ι _ ∈ N by rwa [ι.commutes], fun a m => ⟨fun o => ?_, fun o => ?_⟩⟩
    · rw [hv]; exact (n4 _ m).1 ((map_ne_zero ι).2 o)
    · obtain ⟨b, hb⟩ := (n4 _ m).2 (hv a ▸ o)
      choose b' _ e using fun i => n1 (b i).2
      have e : ∀ i, ι (b' i) = b i := e
      refine ⟨fun i => ⟨b' i, show ι _ ∈ N from e i ▸ (b i).2⟩, ?_⟩
      simp only [hv, map_sub, map_sum, map_mul, map_pow, e]
      exact hb
  · obtain ⟨c, hc⟩ := h5 (ι a) (hv a ▸ m) fun n => (o n).elim fun b k => ⟨ι b, (apply_mem_map_intermediateField_iff b).2 k.1, by simpa only [hv, map_sub, map_pow] using k.2⟩
    exact ⟨c, by rwa [hv, map_sub, ι.commutes]⟩
  · rw [← apply_mem_map_intermediateField_iff (ι := ι), hv, hv, hv, hD, hD]; exact h7 _ ((apply_mem_map_intermediateField_iff a).2 m)
def discComap (ι : E →ₐ[Qb p] F) (W : ResidueDisc₂ F) : ResidueDisc₂ E := ⟨W.W.comap ι.toRingHom, W.A.comap ι.toRingHom⟩
theorem b1_dn (h : IsDiscParameter₂ v D L W (ι t)) {V} (z : PlaceLiesInLocalDisc p W V) : PlaceLiesInLocalDisc p (discComap ι W) (V.comap ι.toRingHom) := by
  refine ⟨⟨fun o => ?_, fun a m => z.1.2 _ (m.algHom ι)⟩, fun a m => (z.2 _ m).imp fun c k => ⟨(b1_lt _ _ _).2 ?_, fun o => k.2 ((b1_lt _ _ _).1 o)⟩⟩
  · obtain ⟨m, -⟩ := h.2.2.2.2.2
    obtain ⟨c, k, -⟩ := z.2 _ m
    refine inv_notMem_valuationSubring_of_lt_one k (sub_ne_zero.2 ((disc_parameter_eq_one_and_ne_algebraMap h).2 c)) ?_
    rw [← ι.commutes, ← map_sub, ← map_inv₀]
    exact (o.ge (ValuationSubring.mem_top _) :)
  · rw [map_sub]; exact (congrArg (V.valuation <| ι a - ·) (ι.commutes c)).trans_lt k.1
theorem b1_up (h : IsDiscParameter₂ v D (L'.map ι) W s) {V'} (z : PlaceLiesInLocalDisc p (discComap ι W) V') : ∃ V, V.comap ι.toRingHom = V' ∧ PlaceLiesInLocalDisc p W V := by
  obtain ⟨V, rfl⟩ := PadicSimpsonCocycles.exists_valuationSubring_comap_eq₄ ι.toRingHom V'
  refine ⟨V, rfl, ⟨fun o => z.1.1 (by rw [o]; rfl), fun a m => ?_⟩, fun a m => ?_⟩
  · obtain ⟨c, rfl⟩ := exists_algebraMap_eq_of_isAlgebraic₄ m
    rw [← ι.commutes]; exact z.1.2 _ (isAlgebraic_algebraMap c)
  · obtain ⟨a, -, rfl⟩ := ((h.2.2.1 a).1 m).1
    refine (z.2 a m).imp fun c k => ⟨?_, fun o => k.2 ((b1_lt _ _ _).2 o)⟩
    rw [← ι.commutes]; exact (map_sub ι _ _ ▸ (b1_lt _ _ _).1 k.1 :)
theorem Un_comap_of_Un_map {V : ValuationSubring F} (h : IsParameterAt (L'.map ι) V (ι t)) : IsParameterAt L' (V.comap ι.toRingHom) t :=
  ⟨(apply_mem_map_intermediateField_iff t).1 h.1, (b1_lt _ _ _).2 h.2.1, fun a m o => (b1_eq _ _ _ _).2 (h.2.2 _ ((apply_mem_map_intermediateField_iff a).2 m) ((b1_lt _ _ _).1 o))⟩
include hv hD in
theorem disc_discComap (h : IsDiscParameter₂ v D (L'.map ι) W (ι t)) : IsDiscParameter₂ v' D' L' (discComap ι W) t := by
  obtain ⟨h1, h2, h3, h4, h5, m, φ, h6, h7, h8, h9⟩ := id h
  have on : ∀ a ∈ W.A, ∃ b, ι b = a := fun a m => ((h3 a).1 m).1.imp fun _ o => o.2
  have sb : ∀ (a : E) (c : Qb p), ι (a - algebraMap _ _ c) = ι a - algebraMap _ _ c := fun a c => by rw [map_sub, ι.commutes]
  let j : (discComap ι W).A →+* W.A := ι.toRingHom.restrict _ _ fun _ m => m
  refine ⟨⟨fun a m => (hv a).trans_le (h1.1 _ m), fun a m => h1.2.1 _ (hv a ▸ m), fun c m => show ι _ ∈ W.W by rw [ι.commutes]; exact h1.2.2.1 c m, t⁻¹, ?_, ?_⟩, Un_comap_of_Un_map h2, fun a => ?_, fun a m => h4 _ m,
    fun a m => ⟨?_, fun o => ?_⟩, m, φ.comp j, h6, fun a => ?_, fun c o => ?_, fun V' c z o => ?_⟩
  · rw [hv, map_inv₀, map_inv₀, (disc_parameter_eq_one_and_ne_algebraMap h).1, inv_one]
  · exact inv_notMem_valuationSubring_of_lt_one (Un_comap_of_Un_map h2).2.1 fun o => (disc_parameter_eq_one_and_ne_algebraMap h).2 0 (by rw [o, map_zero, map_zero])
  · refine (h3 (ι a)).trans (and_congr (apply_mem_map_intermediateField_iff a) (and_congr (by rw [hv]) ⟨fun k V' z => ?_, fun k V z => k _ (b1_dn h z)⟩))
    obtain ⟨V, rfl, y⟩ := b1_up h z
    exact k V y
  · obtain ⟨b, b1, b2, b3⟩ := (h5 _ ((apply_mem_map_intermediateField_iff a).2 m)).1
    obtain ⟨b, rfl⟩ := on b b1
    exact ⟨b, b1, (map_ne_zero ι).1 b2, show ι _ ∈ W.A by rwa [map_mul]⟩
  · obtain ⟨b, b1, b2⟩ := (h5 _ ((apply_mem_map_intermediateField_iff a).2 m)).2 o
    obtain ⟨b, rfl⟩ := on b b1
    exact ⟨b, b1, by rwa [hv, map_sub]⟩
  · obtain ⟨k1, k2, k3, ⟨b, b1⟩, k4, k5⟩ := h7 (j a)
    obtain ⟨b, rfl⟩ := on b b1
    exact ⟨fun c o => k1 c ((congrArg ι o).trans (ι.commutes c)), hv a ▸ k2, k3, ⟨b, b1⟩, ι.injective (show ι _ = ι _ by rw [map_mul, hD, hD]; exact k4), k5⟩
  · obtain ⟨V, z, k⟩ := h8 c o
    exact ⟨_, b1_dn h z, (b1_lt _ _ _).2 ((congrArg _ (sb t c)).trans_lt k)⟩
  · obtain ⟨V, rfl, y⟩ := b1_up h z
    obtain ⟨k1, k2⟩ := h9 V c y ((congrArg _ (sb t c)).symm.trans_lt ((b1_lt _ _ _).1 o))
    refine ⟨Un_comap_of_Un_map (sb t c ▸ k1), fun a => (k2 (j a)).imp fun b k => ⟨k.1, (b1_lt _ _ _).2 ((congrArg _ (sb a b)).trans_lt k.2.1), ?_⟩⟩
    show ι _ ∈ W.A
    rw [map_div₀, sb, sb]; exact k.2.2
end ProPGrothendieck.CurveTowers.T.B
