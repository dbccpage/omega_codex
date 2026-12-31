import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part23
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Filter Topology IntermediateField Multiplicative ProPGrothendieck.CurveTowers.U.W ProPGrothendieck.CurveTowers.U.V
open ProPGrothendieck.CurveTowers.A.P (Su IsModelSubfield)
open ProPGrothendieck.CurveTowers.G (valuation_lt_one_iff_eq_zero_or_inv_notMem)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
theorem relIndex_le_card_of_separating {G I X : Type} [Group G] [Finite X] (A B : Subgroup G) (ρ : I → G) (s : ∀ b ∈ B, ∃ i, ρ i = b) (f : I → X) (h : ∀ i j, f i = f j → (ρ i)⁻¹ * ρ j ∈ A) : A.relIndex B ≤ Nat.card X := by
  choose r hr using fun b : B => s b b.2
  refine Nat.card_le_card_of_injective (fun q : B ⧸ A.subgroupOf B => f (r q.out)) fun q q' e => ?_
  rw [← q.out_eq', ← q'.out_eq']
  have := h _ _ e
  rw [hr, hr] at this
  exact QuotientGroup.eq.2 this
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p}
theorem pow_dvd_iff_toZModPow_eq_zero (a : ℕ) (x : ℤ_[p]) : (p : ℤ_[p]) ^ a ∣ x ↔ PadicInt.toZModPow a x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
theorem isOpen_setOf_pow_dvd₂ {X : Type} [TopologicalSpace X] {f : X → ℤ_[p]} (c : Continuous f) (a : ℕ) : IsOpen {x | (p : ℤ_[p]) ^ a ∣ f x} := by
  simp only [pow_dvd_iff_toZModPow_eq_zero]
  exact ((MeasureValuedCocycles.isLocallyConstant_toZModPow₉ a).comp_continuous c).isOpen_fiber 0
variable {t t' : Y.Q →* Multiplicative ℤ_[p]}
theorem mem_lv_iff_pow_dvd {a k : ℕ} {d} : d ∈ TowerLevelSubgroup t t' a k ↔ (p : ℤ_[p]) ^ a ∣ (t d).toAdd ∧ (p : ℤ_[p]) ^ k ∣ (t' d).toAdd := and_congr Ideal.mem_span_singleton Ideal.mem_span_singleton
theorem toAdd_eq_linear_comb_of_ker_inf_le (c : Continuous t) (c' : Continuous t') {ε σ} (e1 : t ε = ofAdd 1) (e2 : t' ε = 1) (s1 : t σ = 1) (s2 : t' σ = ofAdd 1) (l : Y.Q →* Multiplicative ℤ_[p]) (cl : Continuous l)
    (k : t.ker ⊓ t'.ker ≤ l.ker) (d) : (l d).toAdd = (l ε).toAdd * (t d).toAdd + (l σ).toAdd * (t' d).toAdd := by
  have a := continuous_toAdd.comp c
  have b := continuous_toAdd.comp c'
  obtain ⟨z, m, e⟩ := (PadicInt.denseRange_natCast.prodMap PadicInt.denseRange_natCast).induction_on
    (p := (· ∈ (fun d => ((t d).toAdd, (t' d).toAdd)) '' {d | (l d).toAdd = (l ε).toAdd * (t d).toAdd + (l σ).toAdd * (t' d).toAdd})) ((t d).toAdd, (t' d).toAdd)
    ((isClosed_eq (continuous_toAdd.comp cl) ((continuous_const.mul a).add (continuous_const.mul b))).isCompact.image (a.prodMk b)).isClosed
    fun n => ⟨ε ^ n.1 * σ ^ n.2, by simp [e1, e2, s1, s2, mul_comm], by simp [e1, e2, s1, s2, Prod.map]⟩
  have e1 : t z = t d := congrArg Prod.fst e
  have e2 : t' z = t' d := congrArg Prod.snd e
  rw [← e1, ← e2, ← l.eq_iff.2 (k ⟨t.eq_iff.1 e1, t'.eq_iff.1 e2⟩)]
  exact m
theorem exists_level_groups_preserving_lv (c : Continuous t) (c' : Continuous t') (su : Function.Surjective (t.prod t')) {σ} (s1 : t σ = 1) (s2 : t' σ = ofAdd 1) {G : Type} [Group G] [TopologicalSpace G] (κ : G →* MulAut Y.Q)
    (k1 : ∀ d, Continuous (κ · d)) (k2 : ∀ g, Continuous (κ g)) (k3 : ∀ g, ∀ d ∈ t.ker ⊓ t'.ker, κ g d ∈ t.ker ⊓ t'.ker) : ∃ A : ℕ → Subgroup G, Antitone A ∧ ∀ n, (A n : Set G) ∈ 𝓝 1 ∧
      (∃ f : A n → ZMod (p ^ 1), ∀ g h, f g = f h → g.1⁻¹ * h ∈ A (n + 1)) ∧ (∀ g q, κ g = MulAut.conj q → g ∈ A n) ∧ ∀ g ∈ A n, (∀ d, κ g d ∈ TowerLevelSubgroup t t' n 2 ↔ d ∈ TowerLevelSubgroup t t' n 2) ∧ ∀ j : ℕ, κ g (σ ^ j) * (σ ^ j)⁻¹ ∈ TowerLevelSubgroup t t' n 2 := by
  obtain ⟨ε, e⟩ := su (ofAdd 1, 1)
  have e1 : t ε = ofAdd 1 := congrArg Prod.fst e
  have e2 : t' ε = 1 := congrArg Prod.snd e
  have l1 : ∀ g d, (t (κ g d)).toAdd = (t (κ g ε)).toAdd * (t d).toAdd + (t (κ g σ)).toAdd * (t' d).toAdd := fun g =>
    toAdd_eq_linear_comb_of_ker_inf_le c c' e1 e2 s1 s2 (t.comp (κ g).toMonoidHom) (c.comp (k2 g)) fun d m => (k3 g d m).1
  have l2 : ∀ g d, (t' (κ g d)).toAdd = (t' (κ g ε)).toAdd * (t d).toAdd + (t' (κ g σ)).toAdd * (t' d).toAdd := fun g =>
    toAdd_eq_linear_comb_of_ker_inf_le c c' e1 e2 s1 s2 (t'.comp (κ g).toMonoidHom) (c'.comp (k2 g)) fun d m => (k3 g d m).2
  let A : ℕ → Subgroup G := fun n =>
    { carrier := {g | ∀ d, ((p : ℤ_[p]) ^ 2 ∣ (t (κ g d)).toAdd - (t d).toAdd ∧ (p : ℤ_[p]) ^ 2 ∣ (t' (κ g d)).toAdd - (t' d).toAdd) ∧ ((p : ℤ_[p]) ^ n ∣ (t (κ g d)).toAdd ↔ (p : ℤ_[p]) ^ n ∣ (t d).toAdd)}
      one_mem' := fun d => by simp
      mul_mem' := fun {g h} a b d => by
        rw [map_mul, MulAut.mul_apply]
        exact ⟨⟨by simpa using (a (κ h d)).1.1.add (b d).1.1, by simpa using (a (κ h d)).1.2.add (b d).1.2⟩, (a _).2.trans (b d).2⟩
      inv_mem' := fun {g} a d => by
        have := a (κ g⁻¹ d)
        rw [map_inv, MulAut.apply_inv_self, ← map_inv] at this
        exact ⟨⟨dvd_sub_comm.1 this.1.1, dvd_sub_comm.1 this.1.2⟩, this.2.symm⟩ }
  have a1 : ∀ n, ∀ g ∈ A n, (p : ℤ_[p]) ^ n ∣ (t (κ g σ)).toAdd := fun n g a => (a σ).2.2 (by simp [s1])
  have a2 : ∀ n m, ∀ g ∈ A n, (p : ℤ_[p]) ^ m ∣ (t (κ g σ)).toAdd → g ∈ A m := fun n m g a b d => ⟨(a d).1, by
    rw [l1, dvd_add_left (b.mul_right _), IsUnit.dvd_mul_left]
    refine (IsLocalRing.isUnit_or_isUnit_one_sub_self _).resolve_right fun u => PadicInt.irreducible_p.not_isUnit (isUnit_of_dvd_unit ((dvd_pow_self _ two_ne_zero).trans (dvd_sub_comm.1 ?_)) u)
    simpa [e1] using (a ε).1.1⟩
  refine ⟨A, fun n m l g a => a2 _ _ g a ((pow_dvd_pow _ l).trans (a1 _ g a)), fun n => ⟨?_, ⟨fun g => PadicInt.toZModPow 1 (a1 n g g.2).choose, fun g h e => ?_⟩, fun g q e d => by simp [e], fun g a => ⟨fun d => ?_, fun j => ?_⟩⟩⟩
  · have o : ∀ (l : Y.Q →* Multiplicative ℤ_[p]), Continuous l → ∀ d m, ∀ᶠ g in 𝓝 1, (p : ℤ_[p]) ^ m ∣ (l (κ g d)).toAdd - (l d).toAdd := fun l c d m =>
      (isOpen_setOf_pow_dvd₂ ((continuous_toAdd.comp (c.comp (k1 d))).sub continuous_const) m).mem_nhds (by simp)
    filter_upwards [o t c ε 2, o t c σ 2, o t' c' ε 2, o t' c' σ 2, o t c σ n] with g h1 h2 h3 h4 h5
    simp only [e1, e2, s1, s2, toAdd_ofAdd, toAdd_one, sub_zero] at h1 h2 h3 h4 h5
    refine a2 0 n g (fun d => ⟨⟨?_, ?_⟩, by simp⟩) h5
    · convert (h1.mul_right (t d).toAdd).add (h2.mul_right (t' d).toAdd) using 1
      rw [l1]; ring
    · convert (h3.mul_right (t d).toAdd).add (h4.mul_right (t' d).toAdd) using 1
      rw [l2]; ring
  · have m := (g⁻¹ * h).2
    refine a2 n _ _ m ?_
    obtain ⟨x, e⟩ := (pow_dvd_iff_toZModPow_eq_zero 1 _).2 ((map_sub _ _ _).trans (sub_eq_zero.2 e))
    have h1 := (a1 n g g.2).choose_spec
    have h2 := (a1 n h h.2).choose_spec
    obtain ⟨y, h3⟩ := a1 n _ m
    obtain ⟨z, h4⟩ := (g.2 ε).1.1
    obtain ⟨w, h5⟩ := (m σ).1.2
    have h6 := l1 g (κ (g⁻¹ * h).1 σ)
    rw [← MulAut.mul_apply, ← map_mul, show g.1 * (g⁻¹ * h).1 = h from mul_inv_cancel_left _ _] at h6
    rw [e1, toAdd_ofAdd] at h4
    rw [s2, toAdd_ofAdd] at h5
    generalize (a1 n g g.2).choose = u, (a1 n h h.2).choose = v at e h1 h2
    refine ⟨-x - p * z * y - p * u * w, ?_⟩
    change (t (κ (g⁻¹ * h).1 σ)).toAdd = _
    rw [h3, h1, h2, eq_add_of_sub_eq h4, eq_add_of_sub_eq h5] at h6
    rw [h3]
    linear_combination -h6 - (p : ℤ_[p]) ^ n * e
  · rw [mem_lv_iff_pow_dvd, mem_lv_iff_pow_dvd]
    exact and_congr (a d).2 (dvd_iff_dvd_of_dvd_sub (a d).1.2)
  · rw [mem_lv_iff_pow_dvd, map_mul t, map_mul t', map_inv t, map_inv t', toAdd_mul, toAdd_mul, toAdd_inv, toAdd_inv, ← sub_eq_add_neg, ← sub_eq_add_neg]
    exact ⟨by simpa [s1] using (a (σ ^ j)).2.2 (by simp [s1]), (a _).1.2⟩
section
variable {T : BranchedGaloisCover (Qb p) Y.Q} {e : El T} {K U : Subgroup Y.Q} (ok : e.EllipticSubgroupCondition K) (o : IsOpen (U : Set Y.Q)) (l : K ≤ U) {V : ValuationSubring T.KK} (v : IsPlaceTrivialOnConstants (Qb p) V)
include v
theorem constant_eq_of_valuation_sub_lt_one₄ {z : T.KK} {c c' : Qb p} (h : V.valuation (z - algebraMap _ _ c) < 1) (h' : V.valuation (z - algebraMap _ _ c') < 1) : c = c' := by
  have := V.valuation.map_sub_lt h' h
  rw [sub_sub_sub_cancel_left, ← map_sub, valuation_lt_one_iff_eq_zero_or_inv_notMem, ← map_inv₀] at this
  exact sub_eq_zero.1 ((map_eq_zero _).1 (this.resolve_right fun n => n (v.2 _ (isAlgebraic_algebraMap _))))
variable {N : Subfield T.KK} {γ : T.KK ≃ₐ[N] T.KK} {g : Qb p ≃ₐ[ℚ_[p]] Qb p} (hg : ∀ z, algebraMap _ T.KK (g z) = γ (algebraMap _ _ z))
include hg in
theorem isPlace_smul₃ : IsPlaceTrivialOnConstants (Qb p) (γ • V) := ⟨fun a => v.1 (eq_top_iff.2 fun y _ => ValuationSubring.smul_mem_pointwise_smul_iff.1 (a ▸ trivial : γ • y ∈ γ • V)), fun y a => by
  obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ y (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible a.isIntegral))
  obtain ⟨c, rfl⟩ := g.surjective c
  rw [hg]
  exact ValuationSubring.smul_mem_pointwise_smul _ _ _ (v.2 _ (isAlgebraic_algebraMap _))⟩
include ok o l
theorem not_cw_iff_x_mem : ¬ PlaceRelationOverLayer T U e.O V ↔ e.x U ∈ V := by
  obtain ⟨a, -, b, -, -, c⟩ := ok.2.2 ⟨U, o⟩ l
  refine ⟨fun n => ?_, ?_⟩
  · simpa using add_mem ((V.valuation_le_one_iff _).1 (c V v n).1.le) (v.2 _ (isAlgebraic_algebraMap (e.u U V)))
  · rintro m ⟨d, i, rfl⟩
    exact b (((T.af d).symm_apply_eq.2 ((tower_mem_fixedField_iff T _ _).1 (a.le (subset_adjoin _ _ (.inl rfl))) d i).symm) ▸ (show (T.af d).symm (e.x U) ∈ e.O from m))
include hg
theorem conjugate_smul_iff_and_coordinates_smul (x : γ (e.x U) = e.x U) (y : γ (e.y U) = e.y U) : (PlaceRelationOverLayer T U e.O (γ • V) ↔ PlaceRelationOverLayer T U e.O V) ∧ (¬ PlaceRelationOverLayer T U e.O V → e.u U (γ • V) = g (e.u U V) ∧ e.w U (γ • V) = g (e.w U V)) := by
  have a : PlaceRelationOverLayer T U e.O (γ • V) ↔ PlaceRelationOverLayer T U e.O V := not_iff_not.1 (by
    rw [not_cw_iff_x_mem ok o l v, not_cw_iff_x_mem ok o l (isPlace_smul₃ v hg), ← ValuationSubring.smul_mem_pointwise_smul_iff (g := γ) (S := V), show γ • e.x U = e.x U from x])
  have b : ∀ z c, γ z = z → V.valuation (z - algebraMap _ _ c) < 1 → (γ • V).valuation (z - algebraMap _ _ (g c)) < 1 := fun z c f h => by
    rw [hg, ← f, ← map_sub, valuation_lt_one_iff_eq_zero_or_inv_notMem, map_eq_zero, ← map_inv₀]
    exact ((valuation_lt_one_iff_eq_zero_or_inv_notMem _ _).1 h).imp_right (mt ValuationSubring.smul_mem_pointwise_smul_iff.1)
  have c := (ok.2.2 ⟨U, o⟩ l).2.2.2.2.2
  exact ⟨a, fun n => ⟨constant_eq_of_valuation_sub_lt_one₄ (isPlace_smul₃ v hg) (c _ (isPlace_smul₃ v hg) (mt a.1 n)).1 (b _ _ x (c V v n).1), constant_eq_of_valuation_sub_lt_one₄ (isPlace_smul₃ v hg) (c _ (isPlace_smul₃ v hg) (mt a.1 n)).2 (b _ _ y (c V v n).2)⟩⟩
omit v hg
theorem eq_zero_iff_exists_root_of_on {u w : Qb p} (h : LiesOnCubicCurve (e.f U) u w) : w = 0 ↔ ∃ j, u = e.u U (e.E j) := by
  have z : e.u U (e.E 0) = 0 := (ok.2.2 ⟨U, o⟩ l).2.2.2.1
  rw [← pow_eq_zero_iff two_ne_zero, h.2.2, show (e.f U).toPoly.eval u = u * ((u - e.u U (e.E 1)) * (u - e.u U (e.E 2))) by simp [El.f, Cubic.toPoly]; ring]
  simp [Fin.exists_fin_succ, z, sub_eq_zero]
theorem index_eq_of_coordinate_eq {u w : Qb p} (h : LiesOnCubicCurve (e.f U) u w) (i j) (a : e.u U (e.E i) = e.u U (e.E j)) : i = j := by
  have z : e.u U (e.E 0) = 0 := (ok.2.2 ⟨U, o⟩ l).2.2.2.1
  have := h.2.1
  rw [show (e.f U).discr = ((e.u U (e.E 0) - e.u U (e.E 1)) * (e.u U (e.E 0) - e.u U (e.E 2)) * (e.u U (e.E 1) - e.u U (e.E 2))) ^ 2 by simp only [El.f, Cubic.discr, z]; ring] at this
  clear z
  fin_cases i <;> fin_cases j <;> simp_all
end
theorem towerGaloisCorrespondence_of (w2 : W2) (_ : W3) (w6 : W6) : W.FieldsOfDefinitionLemma := by
  intro p hp Y T t t' e ab ok N₀ σ md s1 s2
  classical
  have W := fun U o l => w2 p Y T t t' e ab ok ⟨U, o⟩ l
  have K := fun U o l => ok.2.2 ⟨U, o⟩ l
  have lo : ∀ a, IsOpen (TowerLevelSubgroup t t' a 2 : Set Y.Q) := fun a => by
    rw [show (TowerLevelSubgroup t t' a 2 : Set Y.Q) = {d | _} from Set.ext fun d => mem_lv_iff_pow_dvd]
    exact (isOpen_setOf_pow_dvd₂ (continuous_toAdd.comp ab.2.1) a).inter (isOpen_setOf_pow_dvd₂ (continuous_toAdd.comp ab.2.2.1) 2)
  have lk : ∀ a, t.ker ⊓ t'.ker ≤ TowerLevelSubgroup t t' a 2 := fun a d m => mem_lv_iff_pow_dvd.2 (by simp [show t d = 1 from m.1, show t' d = 1 from m.2])
  obtain ⟨N, -, ⟨⟨B₀, hN⟩, hL, nm⟩, n0⟩ := A.P.exists_Md_ge_containing_finset md ({e.x ⊤, e.y ⊤} ∪ Finset.univ.image fun i => algebraMap _ _ (e.u ⊤ (e.E i))) fun a m =>
    (Finset.mem_union.1 m).elim (fun m => (K ⊤ isOpen_univ le_top).1.le (subset_adjoin _ _ (by simpa using m))) fun m => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 m
      exact IntermediateField.algebraMap_mem _ _
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) T.KK).injective
  have : IsGalois N T.KK := {}
  have NL : ∀ a ∈ N, a ∈ fx (Qb p) T.af ⊤ := fun a m => hL ▸ subset_adjoin _ _ m
  obtain ⟨i, hi⟩ : ∃ i : Y.Q →* (T.KK ≃ₐ[N] T.KK), ∀ q a, i q a = T.af q a :=
    ⟨.mk' (fun q => .ofRingEquiv (f := T.af q) fun a => (tower_mem_fixedField_top_iff T _).1 (NL a a.2) q) fun q r => AlgEquiv.ext fun a => (DFunLike.congr_fun (map_mul T.af q r) a :), fun _ _ => rfl⟩
  obtain ⟨b, bc, hb⟩ := CuspidalExtension.exists_continuous_galois_restriction₂ (L := ℚ_[p]) (L' := N) (algebraMap (Qb p) T.KK) fun c => ⟨⟨_, hN.ge (Subfield.subset_closure (.inr ⟨c, rfl⟩))⟩, rfl⟩
  have bi : ∀ q, b (i q) = 1 := fun q => AlgEquiv.ext fun c => (algebraMap (Qb p) T.KK).injective ((hb _ c).trans ((hi _ _).trans (T.lin.1 q c)))
  have : i.range.Normal := by
    rw [show i.range = b.ker from le_antisymm (by rintro _ ⟨q, rfl⟩; exact bi q) fun s h => ?_]
    · infer_instance
    obtain ⟨c, -, e⟩ := exists_mem_closed_subgroup_eq_of_fixes T.lin.2 ⊤ isClosed_univ s.toRingEquiv fun a m => by
      replace m := hL.ge ((tower_mem_fixedField_iff T _ _).2 m)
      change s a = a
      induction m using adjoin_induction with
      | mem a m => exact s.commutes ⟨a, m⟩
      | algebraMap c => rw [← hb, show b s = 1 from h]; rfl
      | add _ _ _ _ s t => rw [map_add, s, t]
      | inv _ _ s => rw [map_inv₀, s]
      | mul _ _ _ _ s t => rw [map_mul, s, t]
    exact ⟨c, AlgEquiv.ext fun a => (hi c a).trans (DFunLike.congr_fun e a)⟩
  have ic : Continuous i := RestrictedRamification.continuous_algEquiv_of_eventually_eq₂ i fun t z => by simpa only [hi] using (isLocallyConstant_orbit_map₂ T.lin.2 z).eventually_eq t
  have ij : Function.Injective i := fun q r e => T.inj (RingEquiv.ext fun a => by rw [← hi, e, hi])
  have em := (ic.isClosedEmbedding ij).isEmbedding
  obtain ⟨κ, hκ⟩ : ∃ κ : (T.KK ≃ₐ[N] T.KK) →* MulAut Y.Q, ∀ γ q, i (κ γ q) = γ * i q * γ⁻¹ :=
    ⟨(MulAut.congr (MonoidHom.ofInjective ij).symm).toMonoidHom.comp MulAut.conjNormal, fun γ q => MonoidHom.apply_ofInjective_symm ij _⟩
  have im : ∀ d V, mv T d V = i d • V := fun d V => SetLike.ext fun a => by
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, AlgEquiv.smul_def, hi, map_inv]
    rfl
  have k2 : ∀ γ, Continuous (κ γ) := fun γ => em.continuous_iff.2 (((continuous_const.mul ic).mul continuous_const).congr fun q => (hκ γ q).symm)
  obtain ⟨A, an, hA⟩ := exists_level_groups_preserving_lv ab.2.1 ab.2.2.1 ab.2.2.2.1 s1 s2 κ (fun d => em.continuous_iff.2 (((continuous_id.mul continuous_const).mul continuous_inv).congr fun γ => (hκ γ d).symm)) k2 fun γ => by
    rw [ab.2.2.2.2]
    refine Subgroup.topologicalClosure_minimal _ (t := Subgroup.comap (κ γ).toMonoidHom (Subgroup.topologicalClosure _)) ((Subgroup.closure_le _).2 ?_) ((Subgroup.isClosed_topologicalClosure _).preimage (k2 γ))
    rintro d ⟨V, v, m⟩
    exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨γ • V, isPlace_smul₃ v (hb γ), (im (κ γ d) _).trans (by rw [hκ γ d, mul_smul, inv_smul_smul, mul_smul, ← im, m])⟩)
  have x0 : ∀ γ : T.KK ≃ₐ[N] T.KK, γ (e.x ⊤) = e.x ⊤ := fun γ => γ.commutes ⟨_, n0 _ (by simp)⟩
  have y0 : ∀ γ : T.KK ≃ₐ[N] T.KK, γ (e.y ⊤) = e.y ⊤ := fun γ => γ.commutes ⟨e.y ⊤, n0 _ (by simp)⟩
  have t0 := fun γ V v => conjugate_smul_iff_and_coordinates_smul ok isOpen_univ le_top (V := V) v (hb γ) (x0 γ) (y0 γ)
  have fO : ∀ n, ∀ g ∈ (A n).map b, ∃ γ : {γ // γ ∈ A n ∧ γ • e.O = e.O}, b γ = g := by
    rintro n _ ⟨γ, m, rfl⟩
    obtain ⟨d, -, k⟩ := (t0 γ _ ok.1).1.2 ⟨1, trivial, by rw [im, map_one, one_smul]⟩
    exact ⟨⟨(i d)⁻¹ * γ, mul_mem (inv_mem ((hA n).2.2.1 _ d (MulEquiv.ext fun q => ij (by simp [hκ])))) m, by rw [mul_smul, ← k, im, inv_smul_smul]⟩, by simp [bi]⟩
  have t1 := fun a γ (m : γ ∈ A a) (f : γ • e.O = e.O) V v =>
    have := w6 p Y T t t' e ab ok ⟨_, lo a⟩ (lk a) γ.toRingEquiv (fun z => ⟨fun ⟨c, h⟩ => ⟨b γ⁻¹ c, by rw [hb, ← h]; exact (γ.symm_apply_apply z).symm⟩, fun ⟨c, h⟩ => ⟨b γ c, by rw [hb, h]; rfl⟩⟩) (x0 γ) (y0 γ)
      (fun z => by
        rw [tower_mem_fixedField_iff, tower_mem_fixedField_iff, (κ γ).surjective.forall]
        refine forall_congr' fun d => imp_congr (((hA a).2.2.2 γ m).1 d) ?_
        rw [← hi, ← hi, hκ]
        simp) fun h => (K _ (lo a) (lk a)).2.2.1 (ValuationSubring.smul_mem_pointwise_smul_iff.1 (f.symm ▸ h : γ • _ ∈ γ • e.O))
    conjugate_smul_iff_and_coordinates_smul ok (lo a) (lk a) (V := V) v (hb γ) this.1 this.2
  have op : ∀ n, IsOpen ((A n).map b : Set (Qb p ≃ₐ[ℚ_[p]] Qb p)) := fun n => by
    obtain ⟨E, _, h⟩ := (krullTopology_mem_nhds_one_iff N T.KK _).1 (hA n).1
    obtain ⟨S, rfl⟩ := IntermediateField.fg_of_fg_toSubalgebra E (Subalgebra.fg_of_fg_toSubmodule (Module.Finite.iff_fg.1 (show Module.Finite N E from inferInstance)))
    obtain ⟨K', _, k⟩ := C.c4_op hN S.finite_toSet b bc hb
    exact Subgroup.isOpen_mono (k.trans (Subgroup.map_mono h)) K'.fixingSubgroup_isOpen
  refine ⟨fun n => ⟨_, op n⟩, fun n => ⟨Subgroup.map_mono (an n.le_succ), ?_⟩, fun a _ g m' V h c => ?_, fun V v => ?_⟩
  · obtain ⟨f, h⟩ := (hA n).2.1
    exact (relIndex_le_card_of_separating ((A (n + 1)).map b) ((A n).map b) (fun γ : A n => b γ) (fun _ ⟨γ, m, e⟩ => ⟨⟨γ, m⟩, e⟩) f fun γ δ e => ⟨_, h γ δ e, by simp⟩).trans_eq (by simp)
  · obtain ⟨⟨γ, m, f⟩, rfl⟩ := fO a g m'
    obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := h
    · have v : IsPlaceTrivialOnConstants (Qb p) (mv T (σ ^ j) e.O) := im _ _ ▸ isPlace_smul₃ ok.1 (hb _)
      have k := t1 a γ m f _ v
      refine (k.2 c).1.symm.trans (((W _ (lo a) (lk a)).2.1 _ _ v (isPlace_smul₃ v (hb γ)) c (mt k.1.1 c)).1 ⟨_, ((hA a).2.2.2 γ m).2 j, ?_⟩).1.symm
      rw [im, im, ← mul_smul, ← map_mul, inv_mul_cancel_right, hκ, mul_smul, inv_smul_eq_iff.2 f.symm, mul_smul]
    have v := fun j => (K _ (lo a) (lk a)).2.2.2.2.1 j
    have v0 := fun j => ((K _ isOpen_univ le_top).2.2.2.2.1 j).2
    have z := fun j => (eq_zero_iff_exists_root_of_on ok (lo a) (lk a) (((W _ (lo a) (lk a)).1 _ _).2 ⟨_, (v j).1, (v j).2, rfl, rfl⟩)).2 ⟨j, rfl⟩
    have k := t1 a γ m f _ (v j).1
    have u := isPlace_smul₃ (v j).1 (hb γ)
    have z' := (k.2 c).2.trans ((congrArg _ (z j)).trans (map_zero _))
    obtain ⟨r, h⟩ := (eq_zero_iff_exists_root_of_on ok (lo a) (lk a) (((W _ (lo a) (lk a)).1 _ _).2 ⟨_, u, mt k.1.1 c, rfl, rfl⟩)).1 z'
    obtain ⟨d, -, q⟩ := ((W _ (lo a) (lk a)).2.1 _ _ u (v r).1 (mt k.1.1 c) (v r).2).2 ⟨h, z'.trans (z r).symm⟩
    have k0 := t0 γ _ (v j).1
    obtain rfl := index_eq_of_coordinate_eq ok isOpen_univ le_top (((W _ isOpen_univ le_top).1 _ _).2 ⟨_, (v j).1, v0 j, rfl, rfl⟩) r j
      ((((W _ isOpen_univ le_top).2.1 _ _ u (v r).1 (mt k0.1.1 (v0 j)) (v0 r)).1 ⟨d, trivial, q⟩).1.symm.trans ((k0.2 (v0 j)).1.trans
        ((algebraMap _ T.KK).injective ((hb ..).trans (γ.commutes ⟨_, n0 _ (by simp)⟩)))))
    exact (k.2 c).1.symm.trans h
  let S : Qb p → OpenSubgroup (Qb p ≃ₐ[ℚ_[p]] Qb p) := fun z => ⟨MulAction.stabilizer _ z, stabilizer_isOpen_of_isIntegral z⟩
  let R := (S (e.u ⊤ V) ⊓ S (e.w ⊤ V)).toSubgroup
  have := R.quotient_finite_of_isOpen (OpenSubgroup.isOpen _)
  let F : ℕ → OpenSubgroup (Qb p ≃ₐ[ℚ_[p]] Qb p) := fun a => S (if PlaceRelationOverLayer T (TowerLevelSubgroup t t' a 2) e.O V then 0 else e.u (TowerLevelSubgroup t t' a 2) V)
  refine ⟨fun s => (Finset.range (s + 1)).inf F, Nat.card (_ ⧸ R) * p ^ 2, fun s s' l => Finset.inf_mono (Finset.range_mono (by omega)), fun s n l => ?_, fun a _ g m c => ?_⟩
  swap
  · have : g ∈ F a := Finset.inf_le (f := F) (Finset.self_mem_range_succ a) m.2
    simp only [F, if_neg c] at this
    exact this
  let f : (T.KK ≃ₐ[N] T.KK) → _ ⧸ R := fun γ => b γ
  have : ∀ γ, ∃ d, i d • Function.invFun f (f γ) • V = γ • V := fun γ => by
    have h := QuotientGroup.eq.1 (Function.invFun_eq (f := f) ⟨γ, rfl⟩)
    generalize Function.invFun f (f γ) = δ at h
    by_cases c : PlaceRelationOverLayer T ⊤ e.O V
    · obtain ⟨d, -, k⟩ := (t0 γ V v).1.2 c
      obtain ⟨d', -, k'⟩ := (t0 δ V v).1.2 c
      exact ⟨d * d'⁻¹, by rw [← k, ← k', im, im, ← mul_smul, ← map_mul, inv_mul_cancel_right]⟩
    obtain ⟨d, -, k⟩ := ((W _ isOpen_univ le_top).2.1 _ _ (isPlace_smul₃ v (hb δ)) (isPlace_smul₃ v (hb γ)) (mt (t0 δ V v).1.1 c) (mt (t0 γ V v).1.1 c)).2
      ⟨((t0 δ V v).2 c).1.trans (((b δ).symm_apply_eq.1 h.1).symm.trans ((t0 γ V v).2 c).1.symm), ((t0 δ V v).2 c).2.trans (((b δ).symm_apply_eq.1 h.2).symm.trans ((t0 γ V v).2 c).2.symm)⟩
    exact ⟨d, im _ _ ▸ k⟩
  choose d hd using this
  refine (relIndex_le_card_of_separating _ _ _ (fO n) (fun γ => (f γ, PadicInt.toZModPow 2 (t' (d γ)).toAdd, PadicInt.toZModPow s (t (d γ)).toAdd)) fun γ δ h => ?_).trans_eq (by simp [mul_assoc])
  simp only [Prod.mk.injEq] at h
  refine Finset.inf_induction (p := fun J : OpenSubgroup _ => (b γ)⁻¹ * b δ ∈ J) trivial (fun _ x _ y => ⟨x, y⟩) fun a m => ?_
  have l' := Finset.mem_range_succ_iff.1 m
  by_cases c : PlaceRelationOverLayer T (TowerLevelSubgroup t t' a 2) e.O V
  · simp only [F, if_pos c]
    exact map_zero ((b γ)⁻¹ * b δ)
  simp only [F, if_neg c]
  have k := t1 a _ (an (l'.trans l) γ.2.1) γ.2.2 V v
  have k' := t1 a _ (an (l'.trans l) δ.2.1) δ.2.2 V v
  refine (b γ).symm_apply_eq.2 ((k'.2 c).1.symm.trans ((((W _ (lo a) (lk a)).2.1 _ _ (isPlace_smul₃ v (hb γ)) (isPlace_smul₃ v (hb δ)) (mt k.1.1 c) (mt k'.1.1 c)).1 ⟨d δ * (d γ)⁻¹, mem_lv_iff_pow_dvd.2 ⟨(pow_dvd_pow _ l').trans ?_, ?_⟩, ?_⟩).1.symm.trans (k.2 c).1))
  · simp [pow_dvd_iff_toZModPow_eq_zero, h.2.2]
  · simp [pow_dvd_iff_toZModPow_eq_zero, h.2.1]
  · rw [← hd γ, ← hd δ, h.1, im, ← mul_smul, ← map_mul, inv_mul_cancel_right]
end ProPGrothendieck.CurveTowers.U
