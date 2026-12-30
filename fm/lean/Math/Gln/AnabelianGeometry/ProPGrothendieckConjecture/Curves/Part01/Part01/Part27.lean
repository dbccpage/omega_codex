import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part26
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part20

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open ProPGrothendieck.CurveTowers.O (eq_Z isIntegral_apply_of_mem_chart)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L L' : IntermediateField (Qb p) F} {x : F} {W W' V V' : ValuationSubring F}
theorem specializes_mono_field (l : L ≤ L') (h : PlaceLiesInResidueDisc L' x W V) : PlaceLiesInResidueDisc L x W V := ⟨h.1, fun a ⟨y, m, e, b, i, j, k⟩ => h.2 a ⟨y, m, e, b, ⟨l i.1, i.2⟩, j, l k.1, k.2⟩⟩
theorem valuation_map_lt_one_iff_of_mem_iff {σ : F ≃+* F} (h : ∀ a ∈ L, σ a ∈ W' ↔ a ∈ W) {a : F} (m : a ∈ L) : W'.valuation (σ a) < 1 ↔ W.valuation a < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem, valuation_lt_one_iff_eq_zero_or_inv_notMem, ← map_inv₀, h _ (inv_mem m), map_eq_zero]
theorem p0_mv {σ : F ≃+* F} {g} (Z : eq_Z v L σ g) (sx : σ x = x) (xL : x ∈ L) (h : ∀ a ∈ L, σ a ∈ W' ↔ a ∈ W) (k : ∀ a ∈ L, σ a ∈ V' ↔ a ∈ V) (pl : IsPlaceTrivialOnConstants (Qb p) V') (z : PlaceLiesInResidueDisc L x W V) : PlaceLiesInResidueDisc L x W' V' := by
  refine ⟨pl, σ.surjective.forall.2 fun a m => ?_⟩
  have aL := (Z.mem a).1 (a0_L m)
  obtain ⟨y, m, e, b, i, j, l⟩ := m
  obtain ⟨b, rfl⟩ := σ.surjective b
  have ⟨sy, yL⟩ : σ y = y ∧ y ∈ L := by
    rcases e with rfl | rfl
    exacts [⟨sx, xL⟩, ⟨by rw [map_inv₀, sx], inv_mem xL⟩]
  have ch : ∀ b, σ b ∈ ModelChart L y → b ∈ ModelChart L y := fun b m => ⟨(Z.mem b).1 m.1, by
    simpa using isIntegral_apply_of_mem_chart σ.symm (S := Subring.closure (insert y (algebraMap (Qb p) F '' {c | ‖c‖ ≤ 1}))) (Subring.subset_closure (.inl (σ.symm_apply_eq.2 sy.symm)))
      (fun c l => Subring.subset_closure (.inr ⟨_, (Z.symm.nrm c).trans_le l, (Z.symm.cst c).symm⟩)) m⟩
  have bL := (ch b i).1
  obtain ⟨c, c1, c2⟩ := z.2 a ⟨y, (h y yL).1 (sy.symm ▸ m), e, b, ch b i, ((W.valuation_le_one_iff _).2 ((h b bL).1 ((W'.valuation_le_one_iff _).1 j.le))).eq_of_not_lt
    fun o => ((valuation_map_lt_one_iff_of_mem_iff h bL).2 o).ne j, ch _ (map_mul σ a b ▸ l)⟩
  exact ⟨g c, by rw [← Z.cst, ← map_sub]; exact (valuation_map_lt_one_iff_of_mem_iff k (sub_mem aL (L.algebraMap_mem c))).2 c1, fun o => (Z.nrm c).trans_lt (c2 ((valuation_map_lt_one_iff_of_mem_iff h aL).1 o))⟩
theorem p0_cg (v : AbsoluteValue F ℝ) (xL : x ∈ L) (h : ∀ a ∈ L, a ∈ W' ↔ a ∈ W) (z : PlaceLiesInResidueDisc L x W V) : PlaceLiesInResidueDisc L x W' V :=
  p0_mv (v := v) (σ := .refl F) (g := .refl _) ⟨fun _ => .rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ rfl xL h (fun _ _ => .rfl) z.1 z
theorem place_lies_in_unique_disc (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (gd : Gd v D L x) (P : IsSpecialFibrePoint₂ p v W) (P' : IsSpecialFibrePoint₂ p v W') (z : PlaceLiesInResidueDisc L x W V) (z' : PlaceLiesInResidueDisc L x W' V) : ∀ a ∈ L, a ∈ W → a ∈ W' := fun a m i => by
  have K : ∀ f ≠ 0, f ∈ ModelLocalRing L x W' → f⁻¹ ∈ ModelLocalRing L x W → ¬ W'.valuation f < 1 := fun f f0 m n o => by
    obtain ⟨c, c1, c2⟩ := z'.2 f m
    have l : v (c • f⁻¹) < 1 := by rw [abv_smul_eq_norm_mul vc]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (c2 o) (P.1 _ (a0_W P n))
    obtain ⟨e, e1, e2⟩ := z.2 _ (a0_sat P gd n l.le)
    obtain ⟨d, d1, -⟩ := z.2 _ n
    obtain rfl := SurfaceActionLimitTower.A.place_residue_unique z.1 (c := 1) (by
      rw [show c • f⁻¹ - algebraMap (Qb p) F 1 = -((f - algebraMap _ F c) * f⁻¹) by rw [Algebra.smul_def, map_one]; field_simp; ring, Valuation.map_neg, map_mul]
      exact mul_lt_one_of_lt_of_le c1 ((V.valuation_le_one_iff _).2 (mem_of_valuation_sub_algebraMap_lt_one z.1 d1))) e1
    simpa using e2 (a0_lt P l)
  obtain ⟨b, ⟨y, n, e, f, j, k, l⟩, o⟩ := gd.2.2 W P a m i
  have xL := gd.1.1.1
  have ch : ∀ y ∈ L, y ∈ ModelChart L y := fun y m => ⟨m, isIntegral_algebraMap (x := (⟨y, Subring.subset_closure (Set.mem_insert _ _)⟩ : Subring.closure _))⟩
  have yL : y ∈ L := e.elim (· ▸ xL) (· ▸ inv_mem xL)
  have yW : y ∈ W' := by_contra fun u => K y⁻¹ (inv_ne_zero fun o => u (o ▸ zero_mem _)) (a0_lr ((W'.mem_or_inv_mem y).resolve_left u) (e.symm.imp (fun o => by rw [o, inv_inv]) (congrArg _)) (ch _ (inv_mem yL)))
    (by rw [inv_inv]; exact a0_lr n e (ch y yL)) (by rw [valuation_lt_one_iff_eq_zero_or_inv_notMem, inv_inv]; exact .inr u)
  have := K f (fun o => by simp [o] at k) (a0_lr yW e j) (a0_inv (a0_lr n e j) k)
  simpa using add_mem (P'.2.1 _ o) (a0_W P' ⟨y, yW, e, f, j, ((W'.valuation_le_one_iff _).2 (mem_of_mem_modelChart P' yW j)).eq_of_not_lt this, l⟩)
end
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.SurfaceActionWeightCriterion in
theorem exists_uniformizer_top_of_inertia_le {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] (T : ProPGrothendieck.BranchedGaloisCover k Q) (N : Subgroup Q) (hN : IsOpen (N : Set Q)) (n : N.Normal)
    (ur : ∀ V, IsPlaceTrivialOnConstants k V → ∀ d, Kv (T.af d) V → d ∈ N) (V : ValuationSubring T.KK) (pl : IsPlaceTrivialOnConstants k V) : ∃ t ∈ fx k T.af ⊤, V.valuation t < 1 ∧ ∀ z ∈ fx k T.af N, V.valuation z < 1 → V.valuation z ≤ V.valuation t := by
  classical
  let O : Place k T.KK := ⟨V, SurfaceActionLimitTower.A.place_algebraMap_mem pl, pl.1⟩
  obtain ⟨U, hU⟩ := (level_places_extend_and_restrict T ⊤ isOpen_univ).2 O
  obtain ⟨V', hV'⟩ := (level_places_extend_and_restrict T N hN).2 O
  let _ : Algebra (fx k T.af ⊤) (fx k T.af N) := (inclusion (tower_fixedField_top_le T N)).toRingHom.toAlgebra
  have : IsScalarTower k (fx k T.af ⊤) (fx k T.af N) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional (fx k T.af ⊤) (fx k T.af N) := (tower_finrank_level_eq_index T N hN).1
  have hd : Module.finrank (fx k T.af ⊤) (fx k T.af N) = N.index := (tower_finrank_level_eq_index T N hN).2
  obtain ⟨g, hT⟩ := T.curveCondition
  obtain ⟨m, _, _, _, -⟩ := exists_genus_of_finite_extension (L := fx k T.af N) hT
  obtain ⟨_, _, _, -⟩ := hT
  obtain ⟨t, ht⟩ := exists_isUnif_thm U
  obtain ⟨h1, h2, h3⟩ := (FunctionFieldAdelesRiemannRoch.fundamentalEquality_holds k (fx k T.af ⊤) (fx k T.af N)).2 U t ht
  have hc := ProfiniteSurfaceGroupLocal.RiemannHurwitz₂.index_le_ncard_places_over ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits (fx k T.af ⊤).val (fx k T.af N).val (inclusion (tower_fixedField_top_le T N)) T.lin (base_level_is_fixed_field T) N N hN
    (level_is_fixed_field_of_subgroup T N) (fun _ => rfl) n le_rfl U (fun O' _ f hf => ur O'.1 ⟨O'.2.2, fun z a => by
      obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one k z (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible a.isIntegral))
      exact O'.2.1 c⟩ f fun a => (hf a).symm) h1
  rw [finsum_mem_eq_finite_toFinset_sum _ h1] at h3
  have h4 := ProfiniteSurfaceGroupLocal.RiemannHurwitz₂.eq_one_of_sum_eq_of_le_card h1.toFinset _ _ (fun a ha => h2 a (h1.mem_toFinset.1 ha)) h3
    (by rw [hd, ← Set.ncard_eq_toFinset_card _ h1]; exact hc) V' (h1.mem_toFinset.2 (place_comap_inclusion_eq (tower_fixedField_top_le T N) hU hV'))
  exact ⟨t, t.2, (place_valuation_lt_one_iff_of_comap_eq₂ hU t).2 ht.2.1, fun z m l => valuation_le_uniformizer_of_lt_one (tower_fixedField_top_le T N) hV' (FunctionFieldAdelesRiemannRoch.isUnif_of_ord V' h4) m l⟩
theorem p0_fac (ds : OrdinaryDiscs) : ForAllCoversWithDerivation fun p _ Y T v D x => Gd v D (fx (Qb p) T.af ⊤) x → ∀ (N : Subgroup Y.Q) (n : ℕ) W, IsOpen (N : Set Y.Q) → N.Normal → (∀ V, IsPlaceTrivialOnConstants (Qb p) V → ∀ d, Kv (T.af d) V → d ∈ N) → n ≠ 0 → IsSpecialFibrePoint₂ p v W →
    ∀ y ∈ fx (Qb p) T.af N, y ≠ 0 → y ^ n ∈ fx (Qb p) T.af ⊤ → ∃ g ∈ fx (Qb p) T.af ⊤, ∃ u, W.valuation u = 1 ∧ y ^ n = g ^ n * u := by
  intro p _ Y T v D x auxiliaryFullCondition na vc mx dx gd N n W hN nN hu n0 pt y yN y0 my
  obtain ⟨A, s, φ, hA, un, φs, h1, -, h3⟩ := (ds p Y T v D x auxiliaryFullCondition na vc mx dx ⊤ gd).2 W pt
  replace hA : ∀ {a}, a ∈ A ↔ a ∈ ModelLocalRing (fx _ T.af ⊤) x W := Set.ext_iff.1 hA _
  have al := k0_alg T mx (k0_tr T (dx ▸ one_ne_zero))
  have ur : ∀ V t, IsPlaceTrivialOnConstants (Qb p) V → IsParameterAt (fx _ T.af ⊤) V t → ∀ w ∈ fx (Qb p) T.af N, V.valuation w < 1 → V.valuation w ≤ V.valuation t := fun V t pl h w m l => by
    obtain ⟨u, a, b, c⟩ := exists_uniformizer_top_of_inertia_le T N hN nN hu V pl
    exact (c w m l).trans (h.2.2 _ a b)
  have le := tower_fixedField_top_le T N
  change IsParameterAt (fx (Qb p) T.af ⊤) _ _ at un
  change ∀ V c, PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) _ _ _ → _ → IsParameterAt (fx (Qb p) T.af ⊤) _ _ ∧ _ at h3
  generalize fx (Qb p) T.af ⊤ = L at *
  generalize fx (Qb p) T.af N = M at *
  have aW : ∀ {a}, a ∈ A → a ∈ W := fun m => a0_W pt (hA.1 m)
  have v1 : ∀ (f : A) n, 1 ≤ ‖PowerSeries.coeff n (φ f)‖ → v f = 1 := fun f n l => le_antisymm (pt.1 _ (aW f.2)) (l.trans ((h1 f).2.1.2 ⟨n, rfl⟩))
  have t1 : ∀ {c : Qb p}, ‖c‖ < 1 → v (s - algebraMap _ _ c) = 1 ∧ W.valuation (s - algebraMap _ _ c) < 1 ∧ s.1 - algebraMap _ _ c ∈ A := fun {c} l =>
    have e := v1 s 1 (by simp [φs])
    ⟨(abv_eq_of_abv_sub_lt₂ na (by simpa [e, vc] using l)).trans e, W.valuation.map_sub_lt un.2.1 (a0_lt pt (vc c ▸ l)), sub_mem s.2 (hA.2 (a0_c l.le))⟩
  have ind : ∀ P : T.KK → Prop, (∀ f ∈ A, v f = 1 → (∀ c : Qb p, ‖c‖ < 1 → ∀ k, ∀ f' ∈ A, f = (s - algebraMap _ _ c) ^ (k + 1) * f' → P f') → P f) → ∀ f ∈ A, v f = 1 → P f := fun P h f m o => by
    have dv : ∀ (c : A), (∃ d, ‖d‖ < 1 ∧ c.1 = algebraMap (Qb p) _ d) → ∀ (f : A) k n, 1 ≤ ‖PowerSeries.coeff n (φ ((s - c) ^ k * f))‖ → ∃ m, m + k = n ∧ 1 ≤ ‖PowerSeries.coeff m (φ f)‖ := fun c ⟨d, l, e⟩ f k => by
      induction k with
      | zero => exact fun n h => ⟨n, rfl, by simpa using h⟩
      | succ k ih =>
        intro n h
        rw [pow_succ', mul_assoc, map_mul, map_sub, φs, (h1 c).1 d e, sub_mul, map_sub, PowerSeries.coeff_C_mul] at h
        have u : ‖d * PowerSeries.coeff n (φ ((s - c) ^ k * f))‖ < 1 := by
          rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) l (((h1 _).2.1.2 ⟨n, rfl⟩).trans (pt.1 _ (aW (Subtype.prop _))))
        replace h := (le_max_iff.1 ((h.trans_eq (congrArg _ (sub_eq_add_neg _ _))).trans (IsUltrametricDist.norm_add_le_max _ _))).resolve_right (by rw [norm_neg]; exact u.not_ge)
        cases n with
        | zero => norm_num at h
        | succ n =>
          obtain ⟨m, rfl, h'⟩ := ih n (by rwa [PowerSeries.coeff_succ_X_mul] at h)
          exact ⟨m, rfl, h'⟩
    obtain ⟨n, hn⟩ := (h1 ⟨f, m⟩).2.1.1
    replace hn := (hn.trans o).ge
    clear o
    induction n using Nat.strong_induction_on generalizing f with | _ n ih =>
    refine h f m (v1 _ n hn) fun c l k f' m' e => ?_
    obtain ⟨j, rfl, hj⟩ := dv ⟨_, hA.2 (a0_c l.le)⟩ ⟨c, l, rfl⟩ ⟨f', m'⟩ (k + 1) n (by subst e; exact hn)
    exact ih j (by omega) f' m' hj
  have st : ∀ f ∈ A, v f = 1 → W.valuation f = 1 ∨ ∃ V c t, t = s.1 - algebraMap (Qb p) _ c ∧ ‖c‖ < 1 ∧ IsPlaceTrivialOnConstants (Qb p) V ∧ V.valuation f < 1 ∧ IsParameterAt L V t ∧ (∀ a ∈ A, ∃ b, (a - algebraMap (Qb p) _ b) / t ∈ A) ∧
      ∀ a ∈ A, V.valuation a < 1 → a / t ∈ A := fun f m o => ((W.valuation_le_one_iff _).2 (aW m)).eq_or_lt.imp_right fun l => by
    obtain ⟨V, sz, l⟩ := exists_valuation_lt_one_zero_in_disc pt gd hA m o l
    obtain ⟨c, c1, c2⟩ := sz.2 s (hA.1 s.2)
    obtain ⟨k1, k2⟩ := h3 V c sz c1
    refine ⟨V, c, _, rfl, c2 un.2.1, sz.1, l, k1, fun a m => (k2 ⟨a, m⟩).imp fun _ h => h.2.2, fun a m l => ?_⟩
    obtain ⟨b, -, b1, b2⟩ := k2 ⟨a, m⟩
    obtain rfl := SurfaceActionLimitTower.A.place_residue_unique sz.1 (c := 0) (by simpa using l) b1
    simpa using b2
  have sc : ∀ b ∈ A, b ≠ 0 → ∃ c : Qb p, v (c ^ n • b) = 1 := fun b m o => by
    obtain ⟨j, hn⟩ := (h1 ⟨b, m⟩).2.1.1
    obtain ⟨c, e⟩ := IsAlgClosed.exists_pow_nat_eq (PowerSeries.coeff j (φ ⟨b, m⟩))⁻¹ n0.pos
    exact ⟨c, by rw [abv_smul_eq_norm_mul vc, e, norm_inv, show ‖_‖ = v b from hn, inv_mul_cancel₀ (v.ne_zero o)]⟩
  have sa : ∀ {a}, a ∈ A → ∀ {c : Qb p}, v (c • a) = 1 → c • a ∈ A := fun m _ o => hA.2 (a0_sat pt gd (hA.1 m) o.le)
  obtain ⟨b, b1, b0, b2⟩ := a0_fr (W := W) gd.1.1.1 my (al.1 _)
  have mf : (b * y) ^ n ∈ A := by
    rw [mul_pow, ← pow_sub_one_mul n0 b, mul_assoc]; exact mul_mem (pow_mem (hA.2 b1) _) (hA.2 b2)
  obtain ⟨c, e⟩ := sc _ mf (pow_ne_zero _ (mul_ne_zero b0 y0))
  have c0 : c • b ≠ 0 := smul_ne_zero (by rintro rfl; simp [n0] at e) b0
  obtain ⟨g, mg, u, mu, u1, k⟩ := ind (fun f => ∀ y ∈ M, y ^ n = f → ∃ g ∈ L, ∃ u ∈ A, W.valuation u = 1 ∧ f = g ^ n * u) (fun f m o ih y yM e => by
    obtain l | ⟨V, c, t, ht, c1, pl, l, k1, -, k2⟩ := st f m o
    · exact ⟨1, one_mem _, f, m, l, by simp⟩
    have t0 : t ≠ 0 := v.ne_zero_iff.1 (by rw [ht, (t1 c1).1]; exact one_ne_zero)
    have t2 := zero_lt_iff.2 ((map_ne_zero V.valuation).2 t0)
    have y1 := ur V t pl k1 y yM (by rwa [← e, map_pow, pow_lt_one_iff n0] at l)
    have : ∀ k ≤ n, f / t ^ k ∈ A := fun k => by
      induction k with
      | zero => simp [m]
      | succ k i =>
        intro l
        rw [pow_succ, ← div_div]
        refine k2 _ (i (by omega)) ?_
        rw [map_div₀, map_pow, div_lt_one₀ (pow_pos t2 _), ← e, map_pow]
        exact (pow_le_pow_left' y1 n).trans_lt (pow_lt_pow_right_of_lt_one₀ t2 k1.2.1 l)
    obtain ⟨g, mg, u, mu, u1, k⟩ := ih c c1 (n - 1) _ (this n le_rfl) (by rw [← ht, Nat.sub_add_cancel n0.pos, mul_div_cancel₀ _ (pow_ne_zero _ t0)]) (y / t) (div_mem yM (le k1.1)) (by rw [div_pow, e])
    exact ⟨t * g, mul_mem k1.1 mg, u, mu, u1, by rw [mul_pow, mul_assoc, ← k, mul_div_cancel₀ _ (pow_ne_zero _ t0)]⟩) _ (sa mf e) e _ (M.smul_mem (mul_mem (le (a0_L b1)) yN)) (smul_pow ..)
  refine ⟨g / c • b, div_mem mg (L.smul_mem (a0_L b1)), u, u1, ?_⟩
  rw [div_pow, div_mul_eq_mul_div, ← k, ← smul_pow, ← smul_mul_assoc, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ c0)]
end ProPGrothendieck.CurveTowers.A.P
