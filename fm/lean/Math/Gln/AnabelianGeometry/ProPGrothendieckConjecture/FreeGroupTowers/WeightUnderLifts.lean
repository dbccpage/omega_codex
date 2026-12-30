import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.Statements

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {k G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G]

variable (p k) in
theorem exists_fixing_toZMod_cyclotomicCharacter_eq_one : ∃ ζ : k, ∀ σ : k ≃+* k, σ ζ = ζ → PadicInt.toZMod (cyclotomicCharacter k p σ : ℤ_[p]) = 1 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p : k) := ⟨by exact_mod_cast hp.ne_zero⟩
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : Fact (1 < p ^ 1) := ⟨by simpa using hp.one_lt⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (p ^ 1)
  refine ⟨ζ, fun σ h => ?_⟩
  have h1 := cyclotomicCharacter.spec p (n := 1) σ ζ hζ.pow_eq_one
  rw [h] at h1
  have h2 : PadicInt.toZModPow 1 (cyclotomicCharacter k p σ : ℤ_[p]) = 1 :=
    ZMod.val_injective _ (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (by rw [← h1, ZMod.val_one, pow_one]))
  rw [← sub_eq_zero, ← map_one (PadicInt.toZMod (p := p)), ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod,
    PadicInt.maximalIdeal_eq_span_p, ← pow_one (p : ℤ_[p]), ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, h2, map_one, sub_self]

theorem eq_of_pow_eq_of_toZMod_eq_one (hp : p ≠ 2) {N : ℕ} (hN : N ≠ 0) {a : ℤ_[p]} {b : ℤ_[p]ˣ} (ha : PadicInt.toZMod a = 1)
    (hb : PadicInt.toZMod (b : ℤ_[p]) = 1) (h : a ^ N = (b : ℤ_[p]) ^ N) : a = b := by
  have h1 : PadicInt.toZMod (↑b⁻¹ : ℤ_[p]) = 1 := by
    have := congrArg PadicInt.toZMod b.mul_inv
    rwa [map_mul, hb, one_mul, map_one] at this
  have := torsion_padicInt_eq_one_of_toZMod_eq_one_of_pow_eq_one hp N hN (a * ↑b⁻¹) (by rw [map_mul, ha, h1, one_mul]) (by rw [mul_pow, h, ← mul_pow, b.mul_inv, one_pow])
  rwa [Units.mul_inv_eq_one] at this

theorem pow_exponent_injective_of_toZMod_eq_one (hp : p ≠ 2) {b : ℤ_[p]ˣ} (hb : PadicInt.toZMod (b : ℤ_[p]) = 1) (h1 : b ≠ 1) {m n : ℕ}
    (h : (b : ℤ_[p]) ^ m = (b : ℤ_[p]) ^ n) : m = n := by
  have : ¬ IsOfFinOrder b := fun h0 => by
    obtain ⟨N, hN, e⟩ := isOfFinOrder_iff_pow_eq_one.1 h0
    exact h1 (Units.ext (torsion_padicInt_eq_one_of_toZMod_eq_one_of_pow_eq_one hp N hN.ne' b hb (by rw [← Units.val_pow_eq_pow_val, e, Units.val_one])))
  exact injective_pow_iff_not_isOfFinOrder.2 this (Units.ext (by exact_mod_cast h))

theorem topPowerAction_pow {V : Subgroup G} {n : ℕ} {κ : MulAut G} {u : ℤ_[p]} (h : ActsOnExteriorPowerBy p V n κ u) (N : ℕ) : ActsOnExteriorPowerBy p V n (κ ^ N : MulAut G) (u ^ N) := by
  induction N with
  | zero => exact ⟨fun _ h => h, fun l x _ => by simp⟩
  | succ N ih =>
    obtain ⟨h1, h2⟩ := h
    obtain ⟨h3, h4⟩ := ih
    rw [pow_succ' κ]
    refine ⟨fun x hx => h1 _ (h3 x hx), fun l x hl => ?_⟩
    rw [pow_succ' u, mul_assoc, ← h4 l x hl]
    exact h2 l (fun i => ⟨_, h3 _ (x i).2⟩) hl

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {r : ℕ}

theorem exists_finset_inv_mul_mem_of_isOpen (T : BranchedGaloisCover k G) (W : Set G) (hW : IsOpen W) (h1 : (1 : G) ∈ W) :
    ∃ B : Finset T.KK, ∀ σ τ κ, T.LiesOverWithActionFixing σ τ κ B → ∀ x, x⁻¹ * κ x ∈ W := by
  classical
  obtain ⟨B, hB⟩ := exists_finset_stabilizer_subset_of_isOpen T W hW h1
  have hf : ∀ z : T.KK, (Set.range fun d => T.af d z).Finite := fun z => by
    refine IsLocallyConstant.range_finite ((IsLocallyConstant.iff_exists_open _).2 fun d => ?_)
    refine ⟨(fun x => d⁻¹ * x) ⁻¹' {f | T.af f z = z}, (T.lin.2 z).preimage (continuous_const.mul continuous_id), by simp, fun x hx => ?_⟩
    have hx : T.af (d⁻¹ * x) z = z := hx
    conv_rhs => rw [← hx, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel_left]
  refine ⟨B.biUnion fun z => (hf z).toFinset, fun σ τ κ hO x => hB _ fun z hz => ?_⟩
  have k1 : ∀ d, τ (T.af d z) = T.af d z := fun d =>
    hO.2.2 _ (Finset.mem_biUnion.2 ⟨z, hz, (hf z).mem_toFinset.2 ⟨d, rfl⟩⟩)
  have e := hO.2.1 x z
  have k2 : τ z = z := by simpa using k1 1
  rw [k1, k2] at e
  rw [map_mul, RingAut.mul_apply, ← e, ← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, RingAut.one_apply]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
theorem topPowerAction_unique (hB : LevelHomologyCoordinates p G r) (hF : Fr p G r) {V : Subgroup G} (hV : IsOpen (V : Set G)) {κ : MulAut G} (hc : Continuous κ)
    {u u' : ℤ_[p]} (h : ActsOnExteriorPowerBy p V (rk V r) κ u) (h' : ActsOnExteriorPowerBy p V (rk V r) κ u') : u = u' := by
  obtain ⟨e, ab, -, -, -, -, -, H⟩ := hB hF V hV
  have := H κ h.1 hc.continuousOn fun v _ v' _ => map_mul κ v v'
  rw [(this u).1 h, (this u').1 h']

theorem smallLift_acts_on_topPower_by_unit_near_one (hB : LevelHomologyCoordinates p G r) (hF : Fr p G r) {V : Subgroup G} (hV : IsOpen (V : Set G)) (T : BranchedGaloisCover k G) :
    ∃ B : Finset T.KK, ∀ σ τ κ, T.LiesOverWithActionFixing σ τ κ B → ∃ u, ActsOnExteriorPowerBy p V (rk V r) κ u ∧ PadicInt.toZMod u = 1 := by
  classical
  obtain ⟨e, ab, he, hh, h1, -, -, H⟩ := hB hF V hV
  have ho : IsOpen ((V : Set G) ∩ ⋂ i, ((V : Set G) ∩ (fun v => ab v i) ⁻¹' Metric.ball 0 1)) :=
    hV.inter (isOpen_iInter_of_finite fun i => (hh i).1.isOpen_inter_preimage hV Metric.isOpen_ball)
  obtain ⟨B, hB⟩ := exists_finset_inv_mul_mem_of_isOpen T _ ho ⟨V.one_mem, Set.mem_iInter.2 fun i => ⟨V.one_mem, by
    have := (hh i).2 1 V.one_mem 1 V.one_mem
    have : ab 1 i = 0 := by simpa using this
    simp [this]⟩⟩
  refine ⟨B, fun σ τ κ hO => ⟨_, (H κ (fun v hv => ?_) ((ga_holds₂ k G T).2.2.1 _ _ _ _ hO).continuousOn
    (fun v _ v' _ => map_mul κ v v') _).2 rfl, ?_⟩⟩
  · simpa using V.mul_mem hv (hB σ τ κ hO v).1
  · rw [RingHom.map_det, ← Matrix.det_one (n := Fin (rk V r))]
    congr 1
    ext i l
    have h2 := Set.mem_iInter.1 (hB σ τ κ hO (e l)).2 i
    have h3 := (hh i).2 _ (he l) _ h2.1
    have h4 : PadicInt.toZMod (ab ((e l)⁻¹ * κ (e l)) i) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZMod]
      exact PadicInt.mem_nonunits.2 (by simpa using h2.2)
    simp only [mul_inv_cancel_left] at h3
    simp [h3, h4, h1, Matrix.one_apply, Pi.single_apply, apply_ite]

theorem inertiaActsOnTopPowerTower_of_extension (hB : LevelHomologyCoordinates p G r) (hF : Fr p G r) {V : Subgroup G} (hV : IsOpen (V : Set G)) {ι : k →+* Qb p} {T : BranchedGaloisCover k G}
    {U : BranchedGaloisCover (Qb p) G} {J} (e : T.Ext ι U J) {w : ℕ} (h : InertiaActsOnTopPowerTower p U (RingHom.id _) V (rk V r) w) : InertiaActsOnTopPowerTower p T ι V (rk V r) w := by
  classical
  obtain ⟨B1, h⟩ := h
  obtain ⟨B, c, hc⟩ := exists_finsets_fixing_finset_constantExtension e B1
  obtain ⟨B0, h0⟩ := smallLift_acts_on_topPower_by_unit_near_one hB hF hV T
  obtain ⟨ζ, hζ⟩ := exists_fixing_toZMod_cyclotomicCharacter_eq_one p k
  refine ⟨insert (algebraMap k _ ζ) (B ∪ B0), fun σ hH s0 τ κ hs o => ?_⟩
  obtain ⟨σ0, rfl⟩ := (twi_holds k G T s0 τ κ _ o).1
  obtain ⟨t, ot, ht⟩ := exists_lift_constantExtension_of_lift (glu_holds₂ k (Qb p) G) e σ0 σ.toRingEquiv hs o
  obtain ⟨N, hN, hx⟩ := exists_pow_algEquiv_fixes_finset c σ
  obtain ⟨u, hu, hu1⟩ := h0 σ0 τ κ ⟨o.1, o.2.1, fun z hz => o.2.2 z (by simp [hz])⟩
  have o2 : U.LiesOverWithActionFixing σ t κ (B.image J) := ⟨ot.1, ot.2.1, fun y hy => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    rw [ht, o.2.2 z (by simp [hz])]⟩
  have o3 := towerLift_over_pow o2 N
  have h4 := h (σ ^ N) (pow_mem hH N) _ (t ^ N) (κ ^ N) (fun _ => rfl) ⟨o3.1, o3.2.1,
    hc _ (fun z hz => o3.2.2 _ (Finset.mem_image_of_mem _ hz)) fun x hx' => by rw [o3.1, hx x hx']⟩
  have h5 := topPowerAction_unique hB hF hV ((ga_holds₂ _ G U).2.2.1 _ _ _ _ o3) (topPowerAction_pow hu N) h4
  have h6 : PadicInt.toZMod (padicCyclotomicChar σ : ℤ_[p]) = 1 := by
    rw [CurvesBelowTowersStatements.padicCyclotomicChar_eq_cyclotomicCharacter, CurvesBelowTowersStatements.chi_eq p ι σ0 σ.toRingEquiv hs]
    exact hζ σ0 ((algebraMap k T.KK).injective ((o.1 ζ).symm.trans (o.2.2 _ (Finset.mem_insert_self _ _))))
  have h7 : u = ((padicCyclotomicChar σ ^ w : ℤ_[p]ˣ) : ℤ_[p]) := eq_of_pow_eq_of_toZMod_eq_one hF.1 hN hu1 (by simp [h6]) (by
    rw [h5, map_pow]; push_cast; rw [← pow_mul, ← pow_mul, mul_comm])
  rw [h7] at hu
  exact_mod_cast hu

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
theorem exists_lift_inertia_infinite_order (hp : p ≠ 2) {K : Type} [Field K] [Algebra K k] [Algebra.IsAlgebraic K k] {ι : k →+* Qb p} {T T' : BranchedGaloisCover k G} {R}
    (hF : FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap K k c)))) (h : T.SmallAutomorphismsLiftToTowers p T' K R) (B) :
    ∃ σ ∈ padicInertiaSubgroup p, ∃ σ0 τ κ, (∀ c, ι (σ0 c) = σ (ι c)) ∧ T.LiesOverWithActionFixing σ0 τ κ B ∧ R (padicCyclotomicChar σ) κ ∧
      ∀ m n : ℕ, (padicCyclotomicChar σ : ℤ_[p]) ^ m = (padicCyclotomicChar σ : ℤ_[p]) ^ n → m = n := by
  classical
  obtain ⟨c0, h0⟩ := h B ∅
  obtain ⟨c1, h1⟩ := exists_finset_fixes_imp_fixes_intermediateField (adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap K k c)))
  obtain ⟨ζ, hζ⟩ := exists_fixing_toZMod_cyclotomicCharacter_eq_one p (Qb p)
  obtain ⟨σ, hσ, hx, hne⟩ := (ine_holds₂ p).2 (insert ζ (c0.image ι ∪ c1))
  rw [Finset.forall_mem_insert, Finset.forall_mem_union] at hx
  obtain ⟨σ0, hs⟩ := exists_algEquiv_restrict_algebraicClosure (K := K) ι σ.toRingEquiv fun x => h1 σ hx.2.2 _ (subset_adjoin _ _ ⟨x, rfl⟩)
  obtain ⟨τ, -, κ, o, -, hR⟩ := h0 σ0 fun x hx' => ι.injective ((hs x).trans (hx.2.1 _ (Finset.mem_image_of_mem _ hx')))
  refine ⟨σ, hσ, σ0, τ, κ, hs, o, ?_, fun m n => pow_exponent_injective_of_toZMod_eq_one hp (hζ σ.toRingEquiv hx.1) hne⟩
  rw [CurvesBelowTowersStatements.padicCyclotomicChar_eq_cyclotomicCharacter, CurvesBelowTowersStatements.chi_eq p ι σ0.toRingEquiv σ.toRingEquiv hs]
  exact hR
end ProPGrothendieck.FreeGroupTowers
