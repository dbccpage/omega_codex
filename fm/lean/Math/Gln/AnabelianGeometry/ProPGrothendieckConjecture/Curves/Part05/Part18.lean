import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part19
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.G
open Polynomial ProPGrothendieck.CurveTowers.F IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
section
variable {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {L : IntermediateField (Qb p) F} (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖)
include hv hc
theorem d3_x {x t : F} (h : ResidueNotPthPower v L x) (e : t = x ∨ t = x⁻¹) : t ∈ L ∧ v t = 1 ∧ t⁻¹ ∉ regularOnSpecialFibreChart p v t := by
  have x1 : v x = 1 := le_antisymm h.2.1 (by simpa [hp.out.ne_zero] using h.2.2 0 (zero_mem L))
  have n (c : Qb p) : ¬ v (x - algebraMap _ F c) < 1 := by
    obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hp.out.pos
    rw [map_pow]
    exact (h.2.2 _ (L.algebraMap_mem r)).not_gt
  rcases e with rfl | rfl
  · refine ⟨h.1, x1, fun m => ?_⟩
    obtain ⟨c, i⟩ := d3_const hv hc m (d3_in (.inl rfl))
    have t0 : t ≠ 0 := fun e => by simp [e] at x1
    have c1 : 1 ≤ v (algebraMap _ F c) := by
      by_contra! l
      simpa [x1] using et_alt hv i l
    have c0 : algebraMap _ F c ≠ 0 := fun e => by rw [e, v.map_zero] at c1; linarith
    refine n c⁻¹ ?_
    rw [v.map_sub] at i
    convert abv_mul_lt_of_lt_of_le_one (abv_mul_lt_of_lt_of_le_one i x1.le) ((map_inv₀ v _).trans_le (inv_le_one_of_one_le₀ c1)) using 2
    rw [map_inv₀]
    field_simp
  · refine ⟨inv_mem h.1, by simp [x1], fun m => ?_⟩
    rw [inv_inv] at m
    exact (d3_const hv hc (d3_in (.inl rfl)) m).elim n
variable {ζ : Qb p} (hζ : IsPrimitiveRoot ζ p)
include hζ
theorem d3_z {G y : F} (vG : v G ≤ 1) (e : y ^ p = 1 + (ζ - 1) ^ p • G) : ∃ z, y = 1 + (algebraMap _ F ζ - 1) * z ∧ v z ≤ 1 ∧ v (y - 1) < 1 ∧ v y = 1 ∧
    ∀ t, ∀ f ∈ regularOnSpecialFibreChart p v t, f * G ∈ regularOnSpecialFibreChart p v t → f * z ∈ regularOnSpecialFibreChart p v t := by
  have h := hζ.map_of_injective (algebraMap _ F).injective
  rw [Algebra.smul_def, map_pow, map_sub, map_one] at e
  have o := sub_ne_zero.2 (h.ne_one hp.out.one_lt)
  have a := et_y hv h vG e
  have vp : v p < 1 := by
    rw [← map_natCast (algebraMap (Qb p) _), hc, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have b : v (y - 1) < 1 := a.trans_lt (lt_of_pow_lt_pow_left₀ (p - 1) zero_le_one (by rwa [abv_primitiveRoot_sub_one_pow_eq_abv_prime hv h, one_pow]))
  refine ⟨(y - 1) / (algebraMap _ F ζ - 1), by field_simp; ring, by rw [map_div₀]; exact div_le_one_of_le₀ a (v.nonneg _), b, ?_, fun t f i j => d3_val.2 fun W w => ?_⟩
  · simpa using hv.add_eq_left_of_lt (b := 1) (a := y - 1) v.map_neg (by simpa using b)
  have z1 : ‖ζ‖ ≤ 1 := (hc ζ).ge.trans (et_one (p := p) (by rw [h.1, map_one])).le
  refine d3_prod W hp.out.pos (e := fun i => f * ∑ k ∈ Finset.range i, algebraMap _ F ζ ^ k) (fun n => d3_val.1 (mul_mem i (sum_mem fun k _ => pow_mem (d3_k z1) k)) W w) ?_
  have := congrArg (eval y) (X_pow_sub_C_eq_prod h hp.out.pos (one_pow p))
  simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod, mul_one, e, add_sub_cancel_left] at this
  rw [Finset.prod_congr rfl (g := fun i => f / (algebraMap _ F ζ - 1) * (y - algebraMap _ F ζ ^ i)) fun i _ => by
    rw [geom_sum_eq (sub_ne_zero.1 o)]; field_simp; ring, Finset.prod_mul_distrib, ← this, Finset.prod_const, Finset.card_range, div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ o),
    ← Nat.sub_add_cancel hp.out.pos, pow_succ, mul_assoc]
  exact d3_val.1 (mul_mem (pow_mem i _) j) W w
theorem d3_chart {x t y z : F} (h : ResidueNotPthPower v L x) (e : t = x ∨ t = x⁻¹) (y0 : y ≠ 0) (yz : y = 1 + (algebraMap _ F ζ - 1) * z) (z1 : v z ≤ 1)
    (a : ∀ W, IsSpecialFibrePoint₂ p v W → ∃ g ∈ L, ∃ G ∈ ModelLocalRing L x W, y ^ p = g ^ p * (1 + (ζ - 1) ^ p • G)) : ∃ b ∈ L, z - b ∈ regularOnSpecialFibreChart p v t := by
  obtain ⟨t1, t2, t3⟩ := d3_x hv hc h e
  have x0 : x ≠ 0 := fun o => by simpa [o] using (d3_x hv hc h (.inl rfl)).2.1
  let N : AddSubgroup F :=
    { carrier := {z | ∃ b ∈ L, z - b ∈ regularOnSpecialFibreChart p v t}
      add_mem' := fun ⟨c, m, i⟩ ⟨d, n, j⟩ => ⟨c + d, add_mem m n, by rw [add_sub_add_comm]; exact add_mem i j⟩
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      neg_mem' := fun ⟨c, m, i⟩ => ⟨-c, neg_mem m, by rw [← neg_sub']; exact neg_mem i⟩ }
  refine d3_glue hv hc t1 t2 t3 N (fun r m a ⟨c, n, i⟩ => ⟨r * c, mul_mem m.1 n, by rw [← mul_sub]; exact mul_mem (mem_regularOnSpecialFibreChart_of_mem_modelChart m) i⟩) (fun a m => ⟨0, zero_mem _, d3_m (by simpa)⟩) z1 fun W w m => ?_
  obtain ⟨g, gL, G, Gm, q⟩ := a W w
  obtain ⟨f, f1, f2, f3⟩ := d3_loc x0 h.1 Gm m e
  have g0 : g ≠ 0 := fun h => pow_ne_zero p y0 (by rw [q, h, zero_pow hp.out.ne_zero, zero_mul])
  obtain ⟨z', k1, k2, k3, k4, k5⟩ := d3_z hv hc hζ (y := y / g) (w.1 G ((W.valuation_le_one_iff _).1 (by simpa [f2] using (W.valuation_le_one_iff _).2 (d3_pt w m (mem_regularOnSpecialFibreChart_of_mem_modelChart f3)))))
    (by rw [div_pow, q, mul_div_cancel_left₀ _ (pow_ne_zero _ g0)])
  have o := sub_ne_zero.2 ((hζ.map_of_injective (algebraMap _ F).injective).ne_one hp.out.one_lt)
  have k : z - z' = y / g * ((g - 1) / (algebraMap _ F ζ - 1)) := by
    rw [← mul_div_assoc, eq_div_iff o, mul_sub_one (y / g), div_mul_cancel₀ _ g0]
    linear_combination k1 - yz
  have k6 : v (z - z') ≤ 1 := sub_mem (show z ∈ abvIntegerSubring hv from z1) k2
  rw [k, map_mul, k4, one_mul] at k6
  refine ⟨f, f1, f2, _, mul_mem f1.1 (div_mem (sub_mem gL (one_mem L)) (sub_mem (L.algebraMap_mem ζ) (one_mem L))), ?_⟩
  convert add_mem (k5 t f (mem_regularOnSpecialFibreChart_of_mem_modelChart f1) (mem_regularOnSpecialFibreChart_of_mem_modelChart f3)) (mul_mem (mem_regularOnSpecialFibreChart_of_mem_modelChart f1) (d3_m (abv_mul_lt_of_lt_of_le_one k3 k6))) using 1
  linear_combination f * k
omit hζ in
theorem d3_red {D} {x a : F} (h : Gd v D L x) (aL : a ∈ L) (m : a ∈ regularOnSpecialFibreChart p v x) : ∃ b ∈ ModelChart L x, v (a - b) < 1 := by
  obtain ⟨t1, t2, t3⟩ := d3_x hv hc h.1.1 (.inl rfl)
  have o {a} (m : a ∈ ModelChart L x) : v a ≤ 1 := d3_le hv hc t2.le (mem_regularOnSpecialFibreChart_of_mem_modelChart m)
  let N : AddSubgroup F :=
    { carrier := {a | ∃ b ∈ integralChartSubring L x, v (a - b) < 1}
      add_mem' := fun ⟨c, m, i⟩ ⟨d, n, j⟩ => ⟨c + d, add_mem m n, by rw [add_sub_add_comm]; exact et_alt hv i j⟩
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      neg_mem' := fun ⟨c, m, i⟩ => ⟨-c, neg_mem m, by rwa [neg_sub_neg, v.map_sub]⟩ }
  refine d3_glue hv hc t1 t2 t3 N (fun r m a ⟨c, n, i⟩ => ⟨r * c, mul_mem (mem_modelChart_iff_mem_integralChartSubring.1 m) n, by rw [← mul_sub, mul_comm]; exact abv_mul_lt_of_lt_of_le_one i (o m)⟩) (fun a m => ⟨0, zero_mem _, by simpa⟩)
    (d3_le hv hc t2.le m) fun W w n => ?_
  obtain ⟨b, b1, b2⟩ := h.2.2 W w a aL (d3_pt w n m)
  obtain ⟨f, f1, f2, f3⟩ := d3_loc (fun o => by simp [o] at t2) t1 b1 n (.inl rfl)
  exact ⟨f, f1, f2, _, f3, by rw [← mul_sub, mul_comm]; exact abv_mul_lt_of_lt_of_le_one b2 (o f1)⟩
end
theorem d3_cls (s0 : S0) (nd : F.KummerNormalForm) (st : ST) (a1 : A1) : ForAllTowerLayers fun p _ _ T v _ x O L => ∀ (f : O → ZMod p) (d : O), (∀ a b, f (a * b) = f a + f b) → Continuous f → (∀ d : O, d.1 ∈ AuxiliaryGroupSubset T v → f d = 0) → f d = 1 →
    ∃ z, (∀ d : O, (f d = 0 → T.af d z = z) ∧ (f d = 1 → v (T.af d z - z) = 1)) ∧ ∀ t, t = x ∨ t = x⁻¹ → ∃ b ∈ L, z - b ∈ regularOnSpecialFibreChart p v t := by
  intro p hp Y T v D x auxiliaryFullCondition hv hc hx Dx O gd f d fa fc fi f1
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have := tower_isGalois_fixedField_top T
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) p
  have f0 : f 1 = 0 := by simpa using fa 1 1
  obtain ⟨y, y0, hy⟩ := exists_ne_zero_resolvent_act_eq_smul T O ⟨⟨fun d => ζ ^ (f d).val, by simp [f0]⟩, fun a b => by dsimp only; rw [fa, ZMod.val_add, ← pow_eq_pow_mod _ hζ.pow_eq_one, pow_add]⟩
    ((isOpen_discrete {a : ZMod p | ζ ^ a.val = 1}).preimage fc)
  replace hy : ∀ d : O.toSubgroup, T.af d y = ζ ^ (f d).val • y := hy
  obtain ⟨g, hg, G, hG, η, e1, vG, hη⟩ := nd p T.KK v D _ Y.odd hv hc x ζ gd.1 hζ (y ^ p)
    ((tower_mem_fixedField_iff T _ _).2 fun d o => by rw [map_pow, hy ⟨d, o⟩, _root_.smul_pow, pow_right_comm, hζ.pow_eq_one, one_pow, one_smul]) (pow_ne_zero _ y0)
  have g0 : g ≠ 0 := fun h => pow_ne_zero p y0 (by rw [e1, h, zero_pow hp.out.ne_zero, zero_mul])
  have e2 : (y / g) ^ p = 1 + η ^ p • G := by rw [div_pow, e1, mul_div_cancel_left₀ _ (pow_ne_zero _ g0)]
  have e3 (d : O.toSubgroup) : T.af d (y / g) = ζ ^ (f d).val • (y / g) := by rw [map_div₀, hy, (tower_mem_fixedField_iff T _ _).1 hg d d.2, smul_div_assoc]
  have e0 := div_ne_zero y0 g0
  generalize y / g = u at e2 e3 e0
  have o := sub_ne_zero.2 ((hζ.map_of_injective (algebraMap _ T.KK).injective).ne_one hp.out.one_lt)
  rcases hη with rfl | ⟨h1, h2, h3⟩
  · obtain ⟨z, k1, k2, -, k4, -⟩ := d3_z hv hc hζ vG e2
    refine ⟨z, fun c => ?_, fun t e => d3_chart hv hc hζ gd.1.1 e e0 k1 k2 fun W w => ((a1 p Y T v D x auxiliaryFullCondition hv hc hx Dx O gd ζ _ G u hζ hG vG e2).2 rfl W w).1⟩
    have k := congrArg (T.af c) k1
    rw [e3, map_add, map_mul, map_sub, map_one, T.lin.1] at k
    refine ⟨fun h => mul_left_cancel₀ o ?_, fun h => (congrArg v (mul_left_cancel₀ o ?_)).trans k4⟩
    · rw [h, ZMod.val_zero, pow_zero, one_smul] at k
      linear_combination k1 - k
    · rw [h, ZMod.val_one, pow_one, Algebra.smul_def] at k
      linear_combination k1 - k
  exfalso
  have e4 : T.af d u = ζ • u := by rw [e3, f1, ZMod.val_one, pow_one]
  let σ : T.KK ≃ₐ[fx _ T.af O] T.KK := AlgEquiv.ofRingEquiv (f := T.af d) fun m => (tower_mem_fixedField_iff T _ _).1 m.2 d d.2
  have η0 : 0 < ‖η‖ := (norm_nonneg _).trans_lt h1
  obtain ⟨-, -, -, a2⟩ := st p T.KK v D _ Y.odd hv hc ζ η G u (η⁻¹ • (u - 1)) σ _ _
    ⟨hζ, h1, h2, ((s0 p T.KK v D _ Y.odd hv hc x gd.1).2 G hG).2.2 h3, e2, by rw [smul_inv_smul₀ (norm_pos_iff.1 η0), add_sub_cancel], e4⟩ rfl rfl
  have l1 : fx _ T.af O ≤ (fx _ T.af O)⟮u⟯.restrictScalars (Qb p) := fun z hz => IntermediateField.algebraMap_mem _ (⟨z, hz⟩ : fx _ T.af O)
  obtain ⟨R, r1, r2⟩ := exists_valuationSubring_of_isNonarchimedean v hv
  obtain ⟨τ, t1, t2⟩ := SenTheoryCharts.exists_inertia_lift R (extendScalars ((tower_fixedField_top_le T _).trans l1)) (AlgEquiv.ofRingEquiv (f := T.af d) fun m => (tower_mem_fixedField_top_iff T _).1 m.2 d)
    fun a ha hR => (r2 _).2 (lt_of_mul_lt_mul_right (a := ‖η‖) ((a2 a ha).2.1.trans_lt ((mul_le_of_le_one_right (norm_nonneg _) ((r1 a).1 hR)).trans_lt (by rwa [one_mul]))) η0.le)
  obtain ⟨c, m, e⟩ := ((towerGaloisCorrespondence_holds _ _ T).2.1 O O.isOpen).2.2 τ.toRingEquiv fun z hz => (t2 z (l1 hz)).trans ((tower_mem_fixedField_iff T _ _).1 hz d d.2)
  have e' : ∀ z, T.af c z = τ z := fun z => by rw [← e]; rfl
  have k := e3 ⟨c, m⟩
  rw [fi ⟨c, m⟩ fun a ha => by rw [e']; exact (r2 _).1 (t1 a ((r1 a).2 ha)), ZMod.val_zero, pow_zero, one_smul, e', t2 u (mem_adjoin_simple_self _ u)] at k
  have := e4.symm.trans k
  rw [Algebra.smul_def, mul_eq_right₀ e0] at this
  exact o (sub_eq_zero.2 this)
theorem d3_cnt {O : Type} [Group O] [TopologicalSpace O] (I : O → Prop) (m : ℕ) (h : ∀ (f : Fin (m + 1) → O → ZMod p) (d : Fin (m + 1) → O),
    (∀ i, (∀ a b, f i (a * b) = f i a + f i b) ∧ Continuous (f i) ∧ ∀ d, I d → f i d = 0) → ¬ ∀ i, flip f (d i) = Pi.single i 1) :
    Nat.card {l : O →* Multiplicative (ZMod p) // Continuous l ∧ ∀ d, I d → l d = 1} ≤ p ^ m := by
  let V : Submodule (ZMod p) (O → ZMod p) :=
    { carrier := {f | (∀ a b, f (a * b) = f a + f b) ∧ Continuous f ∧ ∀ d, I d → f d = 0}
      add_mem' := fun i j => ⟨fun a b => by simp [i.1, j.1, add_add_add_comm], i.2.1.add j.2.1, fun d o => by simp [i.2.2 d o, j.2.2 d o]⟩
      zero_mem' := ⟨by simp, continuous_const, by simp⟩
      smul_mem' := fun c f i => ⟨fun a b => by simp [i.1, mul_add], i.2.1.const_mul c, fun d o => by simp [i.2.2 d o]⟩ }
  have r : Module.rank (ZMod p) V < (m + 1 : ℕ) := by
    by_contra! r
    obtain ⟨f, li⟩ := natCast_le_rank_iff.1 r
    have sp := span_flip_eq_top_iff_linearIndependent.2 (li.map' V.subtype V.ker_subtype)
    have k : ∀ w ∈ Submodule.span (ZMod p) (Set.range (flip (V.subtype ∘ f))), ∃ d, flip (V.subtype ∘ f) d = w := fun w hw => by
      have z : flip (V.subtype ∘ f) 1 = 0 := funext fun i => show (f i).1 1 = 0 by simpa using (f i).2.1 1 1
      have s (a b) : flip (V.subtype ∘ f) (a * b) = flip (V.subtype ∘ f) a + flip (V.subtype ∘ f) b := funext fun i => (f i).2.1 a b
      induction hw using Submodule.span_induction with
      | mem w hw => exact hw
      | zero => exact ⟨1, z⟩
      | add a b _ _ i j => exact i.elim fun a i => j.elim fun b j => ⟨_, i ▸ j ▸ s a b⟩
      | smul c w _ i =>
        obtain ⟨a, rfl⟩ := i
        obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective c
        refine ⟨a ^ n, ?_⟩
        induction n with
        | zero => simpa using z
        | succ n i => rw [pow_succ, s, i, Nat.cast_succ, add_smul, one_smul]
    choose d hd using fun i => k (Pi.single i 1) (sp.ge trivial)
    exact h _ d (fun i => (f i).2) hd
  have : Module.Finite (ZMod p) V := Module.rank_lt_aleph0_iff.1 (r.trans Cardinal.natCast_lt_aleph0)
  have := Module.finite_of_finite (ZMod p) (M := V)
  rw [← Module.finrank_eq_rank, Nat.cast_lt] at r
  refine (Nat.card_le_card_of_injective (β := V) (fun l => ⟨fun d => (l.1 d).toAdd, fun a b => by simp, l.2.1, l.2.2⟩) fun a b e => Subtype.ext (MonoidHom.ext (congrFun (congrArg Subtype.val e)))).trans ?_
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  exact Nat.pow_le_pow_right hp.out.pos (by omega)
theorem d3_of (s0 : S0) (nd : F.KummerNormalForm) (st : ST) (_ : ResidueDiscLemma) (a1 : A1) (_ : A4) (d1 : D1) : D3 := by
  intro p hp Y T v D x auxiliaryFullCondition hv hc hx Dx O gd iv
  refine d3_cnt _ _ fun f d hf fd => ?_
  replace fd (i j) : f j (d i) = (Pi.single i 1 : _ → ZMod p) j := congrFun (fd i) j
  choose z z1 z2 using fun i => d3_cls s0 nd st a1 p Y T v D x auxiliaryFullCondition hv hc hx Dx O gd (f i) (d i) (hf i).1 (hf i).2.1 (hf i).2.2 (by simp [fd])
  choose b bL b1 using fun i => z2 i x (.inl rfl)
  choose b' bL' b2 using fun i => z2 i x⁻¹ (.inr rfl)
  obtain ⟨xL, x1, -⟩ := d3_x hv hc gd.1.1 (.inl rfl)
  have x0 : x ≠ 0 := fun o => by simp [o] at x1
  obtain ⟨k, hk⟩ := (Filter.eventually_all.2 fun i => d3_pow (b2 i)).exists
  choose β β1 β2 using fun i => d3_red hv hc gd (mul_mem (pow_mem xL k) (sub_mem (bL' i) (bL i))) (by
    convert sub_mem (mul_mem (pow_mem (show x ∈ regularOnSpecialFibreChart p v x from d3_in (.inl rfl)) k) (b1 i)) (hk i) using 1
    ring)
  obtain ⟨c, i, c1, c2, e, e1, e', e2, q⟩ := (d1 p Y T v D x auxiliaryFullCondition hv hc hx Dx O gd _ rfl).2 (fun i => β i / x ^ k) k fun i => by
    rw [mul_div_cancel₀ _ (pow_ne_zero k x0)]; exact β1 i
  have β3 (i) : v (b' i - b i - β i / x ^ k) < 1 := by
    convert abv_mul_lt_of_lt_of_le_one (b := (x ^ k)⁻¹) (β2 i) (by simp [x1]) using 2
    field_simp
  simp only [Algebra.smul_def] at q
  obtain ⟨r, hr⟩ := d3_const hv hc (w := ∑ j, algebraMap _ _ (c j) * (z j - b j) - e) (sub_mem (sum_mem fun j _ => mul_mem (d3_k (c2 j)) (b1 j)) (mem_regularOnSpecialFibreChart_of_mem_modelChart e1)) (by
    convert add_mem (add_mem (sum_mem (t := Finset.univ) fun j _ => mul_mem (d3_k (c2 j)) (add_mem (b2 j) (d3_m (β3 j)))) (mem_regularOnSpecialFibreChart_of_mem_modelChart e2)) (d3_m q) using 1
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring)
  have fL {a} (m : a ∈ fx _ T.af O) : T.af (d i) a = a := (tower_mem_fixedField_iff T _ _).1 m _ (d i).2
  have := (iv (d i) _).trans_lt hr
  rw [v.map_sub] at hr
  rw [map_sub (T.af _), T.lin.1] at this
  refine (et_tr hv this hr).ne ?_
  rw [map_sub (T.af _), fL e1.1, sub_sub_sub_cancel_right, map_sum (T.af _), ← Finset.sum_sub_distrib, Finset.sum_eq_single i (fun j _ n => by
    rw [map_mul, T.lin.1, map_sub, fL (bL j), (z1 j _).1 (by simp [fd, n]), sub_self]) (by simp),
    map_mul (T.af _), T.lin.1, map_sub (T.af _), fL (bL i), ← mul_sub, sub_sub_sub_cancel_right, map_mul, hc, c1, (z1 i _).2 (by simp [fd]), one_mul]
end ProPGrothendieck.CurveTowers.G
