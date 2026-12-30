import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Determinant.IdealPowerValues

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open MvPowerSeries IsUltrametricDist
open Multiplicative ProPGrothendieck.MeasureValuedCocycles Filter
open scoped MvPowerSeries.WithPiTopology
section
variable {p : ℕ} [hp : Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] {W : FrobeniusGroupData₂ p E} {L : ProfiniteLayer W} {o : Subring (PadicAlgCl p)}
theorem padicAlgCl_norm_sub_le_max₂ (x y : PadicAlgCl p) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by simpa [sub_eq_add_neg] using norm_add_le_max x (-y)
def hasTorsionLevel {σ : Type} (n : ℕ) (b : MvPowerSeries σ o →+* PadicAlgCl p) : Prop := Continuous b ∧ (∀ x, b (C x) = x) ∧ ∀ i, b (1 + X i) ^ p ^ n = 1
def llr (L : ProfiniteLayer W) (n : ℕ) : L.O →* Multiplicative (Fin L.d → ZMod (p ^ n)) :=
  (AddMonoidHom.toMultiplicative ((PadicInt.toZModPow n).toAddMonoidHom.compLeft _)).comp L.l.toMonoidHom
theorem toAdd_levelReduction_apply (n : ℕ) (x : L.O) (i) : (llr L n x).toAdd i = PadicInt.toZModPow n ((L.l x).toAdd i) := rfl
theorem levelReduction_eq_one_iff_pow_dvd {n : ℕ} {x : L.O} : llr L n x = 1 ↔ ∀ i, (p : ℤ_[p]) ^ n ∣ (L.l x).toAdd i := by
  simp only [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, ← toAdd_levelReduction_apply]
  exact ⟨fun h i => by rw [h]; rfl, fun h => toAdd.injective (funext h)⟩
theorem ofAdd_natCast_mem_map_of_single_mem (S : Submonoid L.O) (h : ∀ x i, L.l x = ofAdd (Pi.single i 1) → x ∈ S) (a : Fin L.d → ℕ) : ofAdd (fun i => (a i : ℤ_[p])) ∈ S.map L.l.toMonoidHom := by
  have : (fun i => (a i : ℤ_[p])) = ∑ i, a i • Pi.single i (1 : ℤ_[p]) := by
    funext k; simp [Pi.single_apply]
  rw [this, ofAdd_sum]
  refine prod_mem fun i _ => ?_
  obtain ⟨x, hx⟩ := L.onto (ofAdd (Pi.single i 1))
  rw [ofAdd_nsmul]
  exact pow_mem (Submonoid.mem_map.2 ⟨x, h x i hx, hx⟩) _
theorem levelReduction_eq_of_eq_ofAdd_val {n : ℕ} (t : Multiplicative (Fin L.d → ZMod (p ^ n))) {s : L.O} (e : L.l s = ofAdd fun i => ((t.toAdd i).val : ℤ_[p])) : llr L n s = t :=
  toAdd.injective (funext fun i => by rw [toAdd_levelReduction_apply, e, toAdd_ofAdd, map_natCast, ZMod.natCast_zmod_val])
theorem llr_surjective (L : ProfiniteLayer W) (n : ℕ) : Function.Surjective (llr L n) := fun t => (L.onto _).imp fun _ => levelReduction_eq_of_eq_ofAdd_val t
theorem mem_of_isClosed_of_single_mem_of_ker_mem (S : Submonoid L.O) (h : ∀ x i, L.l x = ofAdd (Pi.single i 1) → x ∈ S) (h1 : ∀ x, L.l x = 1 → x ∈ S) (c : IsClosed (S : Set L.O)) (x) : x ∈ S := by
  have c' : IsClosed {v : Fin L.d → ℤ_[p] | ofAdd v ∈ S.map L.l.toMonoidHom} := (c.isCompact.image L.l.continuous).isClosed.preimage continuous_ofAdd
  obtain ⟨s, hs, e⟩ : ofAdd (L.l x).toAdd ∈ S.map L.l.toMonoidHom :=
    isClosed_property (DenseRange.piMap fun _ : Fin L.d => PadicInt.denseRange_natCast (p := p)) c' (ofAdd_natCast_mem_map_of_single_mem S h) _
  have e' : L.l s = L.l x := e
  simpa using mul_mem hs (h1 (s⁻¹ * x) (by simp [e']))
theorem mem_of_single_mem_of_levelReduction_ker_mem {n : ℕ} (S : Submonoid L.O) (h : ∀ x i, L.l x = ofAdd (Pi.single i 1) → x ∈ S) (h1 : ∀ x, llr L n x = 1 → x ∈ S) (x) : x ∈ S := by
  obtain ⟨s, hs, e⟩ := ofAdd_natCast_mem_map_of_single_mem S h fun i => ((llr L n x).toAdd i).val
  simpa using mul_mem hs (h1 (s⁻¹ * x) (by simp [levelReduction_eq_of_eq_ofAdd_val _ e]))
variable (Φ : UniversalCharacter₂ L o) {n : ℕ} {b : MvPowerSeries (Fin L.d) o →+* PadicAlgCl p}
theorem exists_coord_eq_single_and_theta_eq_one_add_X (i) : ∃ x, L.l x = ofAdd (Pi.single i 1) ∧ Φ.θ x = 1 + X i := (L.onto _).imp fun x h => ⟨h, (Φ.val x).2 i h⟩
theorem theta_pow_prime_pow_eq_one_of_hasTorsionLevel (h : hasTorsionLevel n b) (x) : b (Φ.θ x) ^ p ^ n = 1 :=
  mem_of_isClosed_of_single_mem_of_ker_mem (((powMonoidHom (p ^ n)).comp (b.toMonoidHom.comp Φ.θ)).eqLocusM 1) (fun x i e => by
    show b (Φ.θ x) ^ p ^ n = 1
    rw [(Φ.val x).2 i e, h.2.2]) (fun x e => by
    show b (Φ.θ x) ^ p ^ n = 1
    rw [(Φ.val x).1 e, map_one, one_pow]) (isClosed_eq ((h.1.comp Φ.ct.1).pow _) continuous_const) x
theorem exists_theta_eq_mul_pow_of_llr_eq {x y : L.O} (e : llr L n x = llr L n y) : ∃ z, Φ.θ x = Φ.θ y * Φ.θ z ^ p ^ n := by
  choose v hv using levelReduction_eq_one_iff_pow_dvd.1 (show llr L n (y⁻¹ * x) = 1 by simp [e])
  obtain ⟨z, hz⟩ := L.onto (ofAdd v)
  have : L.l (y⁻¹ * x) = L.l (z ^ p ^ n) := toAdd.injective (funext fun i => by rw [hv, map_pow, hz]; simp)
  refine ⟨z, ?_⟩
  rw [← map_pow, ← map_mul, ← mul_one (Φ.θ (_ * _)), ← (Φ.val ((z ^ p ^ n)⁻¹ * (y⁻¹ * x))).1 (by rw [map_mul, this]; simp), ← map_mul]
  congr 1; group
theorem theta_eq_of_hasTorsionLevel_of_levelReduction_eq (h : hasTorsionLevel n b) {x y : L.O} (e : llr L n x = llr L n y) : b (Φ.θ x) = b (Φ.θ y) := by
  obtain ⟨z, hz⟩ := exists_theta_eq_mul_pow_of_llr_eq Φ e
  rw [hz, map_mul, map_pow, theta_pow_prime_pow_eq_one_of_hasTorsionLevel Φ h, mul_one]
def gammaRingHom (e : E) : MvPowerSeries (Fin L.d) o →+* MvPowerSeries (Fin L.d) o := (Φ.γ e).toRingEquiv.toRingHom
theorem gammaRingHom_apply (e : E) (f) : gammaRingHom Φ e f = Φ.γ e f := rfl
theorem gamma_apply_C (e : E) (x) : Φ.γ e (C x) = C x := (Φ.γ e).commutes x
theorem hasTorsionLevel_comp_gamma (h : hasTorsionLevel n b) (e : E) : hasTorsionLevel n (b.comp (gammaRingHom Φ e)) := by
  refine ⟨h.1.comp (Φ.ct.2.comp (Continuous.prodMk_right e)), fun x => by rw [RingHom.comp_apply, gammaRingHom_apply, gamma_apply_C, h.2.1], fun i => ?_⟩
  obtain ⟨x, -, hx⟩ := exists_coord_eq_single_and_theta_eq_one_add_X Φ i
  rw [RingHom.comp_apply, gammaRingHom_apply, ← hx, Φ.eqv, theta_pow_prime_pow_eq_one_of_hasTorsionLevel Φ h]
theorem hasTorsionLevel_mono {m : ℕ} (h : hasTorsionLevel m b) (l : m ≤ n) : hasTorsionLevel n b := ⟨h.1, h.2.1, fun i => by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [pow_add, pow_mul, h.2.2, one_pow]⟩
theorem hasTorsionLevel_zero_constantCoeff : hasTorsionLevel 0 (o.subtype.comp (constantCoeff (σ := Fin L.d))) :=
  ⟨continuous_subtype_val.comp (WithPiTopology.continuous_constantCoeff _), by simp, by simp⟩
include Φ in
theorem norm_coe_subring_le_one (x : o) : ‖(x : PadicAlgCl p)‖ ≤ 1 := by
  obtain ⟨_, -, h⟩ := Φ.oi
  exact ((h x).1 x.2).2
theorem exists_eq_sum_theta_of_hasTorsionLevel [CompactSpace o] (n : ℕ) (f) : ∃ c : _ → o, ∀ b, hasTorsionLevel n b → b f = ∑ t, c t * b (Φ.θ (Function.surjInv (llr_surjective L n) t)) := by
  classical
  have c : IsClosed {f | ∃ c : _ → o, ∀ b, hasTorsionLevel n b → b f = ∑ t, c t * b (Φ.θ (Function.surjInv (llr_surjective L n) t))} := by
    have := (isCompact_range (f := fun (c : _ → o) (b : {b // hasTorsionLevel n b}) => ∑ t, c t * b.1 (Φ.θ (Function.surjInv (llr_surjective L n) t))) (by fun_prop)).isClosed.preimage
      (continuous_pi fun b : {b : MvPowerSeries (Fin L.d) o →+* _ // hasTorsionLevel n b} => b.2.1)
    convert this using 1
    ext f
    exact exists_congr fun c => ⟨fun h => funext fun b => (h b.1 b.2).symm, fun h b l => (congrFun h ⟨b, l⟩).symm⟩
  refine WithPiTopology.denseRange_toMvPowerSeries.induction_on f c fun g => ?_
  induction g using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Pi.single 1 a, fun b h => ?_⟩
    rw [Finset.sum_eq_single 1 (fun t _ l => by simp [l]) (by simp), theta_eq_of_hasTorsionLevel_of_levelReduction_eq Φ h (y := 1) (by rw [Function.surjInv_eq (llr_surjective L n), map_one])]
    simp [h.2.1]
  | add g g' h h' =>
    obtain ⟨c, h⟩ := h
    obtain ⟨c', h'⟩ := h'
    exact ⟨c + c', fun b l => by simp [h b l, h' b l, add_mul, Finset.sum_add_distrib]⟩
  | mul_X g i h =>
    obtain ⟨c, h⟩ := h
    obtain ⟨x, -, hx⟩ := exists_coord_eq_single_and_theta_eq_one_add_X Φ i
    refine ⟨fun t => c (t / llr L n x) - c t, fun b l => ?_⟩
    have : X i = Φ.θ x - 1 := by rw [hx, add_sub_cancel_left]
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, this, map_mul, map_sub, map_one, mul_sub_one, h b l, Finset.sum_mul]
    simp only [AddSubgroupClass.coe_sub, sub_mul, Finset.sum_sub_distrib]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight (llr L n x)) _ _ fun t => ?_
    rw [Equiv.coe_mulRight, mul_div_cancel_right, mul_assoc, ← map_mul, ← map_mul]
    exact congrArg _ (theta_eq_of_hasTorsionLevel_of_levelReduction_eq Φ l (by simp only [map_mul, Function.surjInv_eq]))
theorem norm_theta_eq_one_of_hasTorsionLevel (h : hasTorsionLevel n b) (x) : ‖b (Φ.θ x)‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_pos hp.out.pos n).ne').1 (by rw [← norm_pow, theta_pow_prime_pow_eq_one_of_hasTorsionLevel Φ h, norm_one])
include Φ in
theorem norm_le_one_of_hasTorsionLevel [CompactSpace o] (h : hasTorsionLevel n b) (f) : ‖b f‖ ≤ 1 := by
  obtain ⟨c, hc⟩ := exists_eq_sum_theta_of_hasTorsionLevel Φ n f
  rw [hc b h]
  exact norm_sum_le_of_forall_le_of_nonneg zero_le_one fun t _ => by rw [norm_mul, norm_theta_eq_one_of_hasTorsionLevel Φ h, mul_one]; exact norm_coe_subring_le_one Φ _
variable (hE : ∀ (ζ : Fin L.d → PadicAlgCl p) n, (∀ i, ζ i ^ p ^ n = 1) → ∃! a : MvPowerSeries (Fin L.d) o →+* PadicAlgCl p, IsTorsionPointEvaluation a ∧ ∀ i, a (1 + X i) = ζ i)
include hE
theorem eq_of_hasTorsionLevel_of_one_add_X {b'} (h : hasTorsionLevel n b) (h' : hasTorsionLevel n b') (e : ∀ i, b' (1 + X i) = b (1 + X i)) : b' = b :=
  (hE _ n h.2.2).unique ⟨⟨h'.1, h'.2.1, n, h'.2.2⟩, e⟩ ⟨⟨h.1, h.2.1, n, h.2.2⟩, fun _ => rfl⟩
theorem constantCoeff_gamma (e : E) (f) : constantCoeff (Φ.γ e f) = constantCoeff f :=
  Subtype.ext (DFunLike.congr_fun (eq_of_hasTorsionLevel_of_one_add_X hE hasTorsionLevel_zero_constantCoeff (hasTorsionLevel_comp_gamma Φ hasTorsionLevel_zero_constantCoeff e) fun i => by
    have a := (hasTorsionLevel_comp_gamma Φ hasTorsionLevel_zero_constantCoeff e).2.2 i
    have b := (hasTorsionLevel_zero_constantCoeff (L := L) (o := o)).2.2 i
    rw [pow_zero, pow_one] at a b
    rw [a, b]) f)
theorem exists_hasTorsionLevel_eq_character (χ : Multiplicative (Fin L.d → ZMod (p ^ n)) →* (PadicAlgCl p)ˣ) : ∃ b, hasTorsionLevel n b ∧ ∀ x, b (Φ.θ x) = χ (llr L n x) := by
  have z i : (χ (ofAdd (Pi.single i 1))).1 ^ p ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, ← ofAdd_nsmul, ← Pi.single_smul, nsmul_one, ZMod.natCast_self]
    simp
  obtain ⟨b, ⟨⟨b1, b2, -⟩, b3⟩, -⟩ := hE _ n z
  have h : hasTorsionLevel n b := ⟨b1, b2, fun i => b3 i ▸ z i⟩
  refine ⟨b, h, mem_of_single_mem_of_levelReduction_ker_mem (n := n) ((b.toMonoidHom.comp Φ.θ).eqLocusM ((Units.coeHom _).comp (χ.comp (llr L n)))) (fun x i e => ?_) fun x e => ?_⟩
  · show b (Φ.θ x) = χ (llr L n x)
    rw [(Φ.val x).2 i e, b3]
    congr 2
    refine toAdd.injective (funext fun k => ?_)
    by_cases k = i <;> simp [toAdd_levelReduction_apply, *]
  · show b (Φ.θ x) = χ (llr L n x)
    rw [e, theta_eq_of_hasTorsionLevel_of_levelReduction_eq Φ h (e.trans (map_one _).symm)]
    simp
include Φ in
theorem exists_mulAction_smul_levelReduction (n : ℕ) : ∃ _ : MulAction E (Multiplicative (Fin L.d → ZMod (p ^ n))), ∀ (u : E) x, u • llr L n x = llr L n (L.κ u x) := by
  have k u {x y} (e : llr L n x = llr L n y) : llr L n (L.κ u x) = llr L n (L.κ u y) := eq_of_forall_character_padicAlgCl_eq (p := p) fun χ => by
    obtain ⟨b, h, hb⟩ := exists_hasTorsionLevel_eq_character Φ hE χ
    rw [← hb, ← hb, ← Φ.eqv, ← Φ.eqv]
    exact theta_eq_of_hasTorsionLevel_of_levelReduction_eq Φ (hasTorsionLevel_comp_gamma Φ h u) e
  have s := Function.surjInv_eq (llr_surjective L n)
  exact ⟨{ smul := fun u t => llr L n (L.κ u (Function.surjInv (llr_surjective L n) t))
           one_smul := fun t => (congrArg (fun g : MulAut L.O => llr L n (g _)) (map_one L.κ)).trans (s t)
           mul_smul := fun u v t => (congrArg (fun g : MulAut L.O => llr L n (g _)) (map_mul L.κ u v)).trans (k u (s _).symm) }, fun u x => k u (s _)⟩
variable [CompactSpace o]
theorem norm_iterate_mul_gamma_sub_le_norm_prime {y : E} (hy : ∀ x, llr L 1 (L.κ y x) = llr L 1 x) {u} (hu : constantCoeff u = 1) (h : hasTorsionLevel n b) (f) :
    ‖b ((fun z => u * Φ.γ y z)^[p ^ n] f) - b f‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  let s : Set (MvPowerSeries (Fin L.d) o) := insert (p : MvPowerSeries (Fin L.d) o) (Set.range X)
  have k := mem_ideal_of_constantCoeff_eq_zero (Ideal.span s) fun i => Ideal.subset_span (.inr ⟨i, rfl⟩)
  have n0 := (pow_pos hp.out.pos n).ne'
  have pw w : ‖b (p * w)‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    rw [map_mul, map_natCast, norm_mul]
    exact mul_le_of_le_one_right padicAlgCl_norm_prime_pos.le (norm_le_one_of_hasTorsionLevel Φ h w)
  obtain ⟨g, hg, w, e⟩ := twisted_iterate_unipotent_on_ideal_pow hp.out (gammaRingHom Φ y) s (fun f => k _ (by rw [map_sub, gammaRingHom_apply, constantCoeff_gamma Φ hE, sub_self])) (by
    rintro _ (rfl | ⟨i, rfl⟩)
    · simp
    obtain ⟨x, -, hx⟩ := exists_coord_eq_single_and_theta_eq_one_add_X Φ i
    obtain ⟨z, hz⟩ := exists_theta_eq_mul_pow_of_llr_eq Φ (hy x)
    have z1 : Φ.θ z - 1 ∈ Ideal.span s := k _ (by
      have := theta_pow_prime_pow_eq_one_of_hasTorsionLevel Φ hasTorsionLevel_zero_constantCoeff z
      rw [pow_zero, pow_one] at this
      rw [map_sub, map_one, sub_eq_zero]
      exact Subtype.ext this)
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out 1 (Φ.θ z - 1)
    rw [← Φ.eqv, pow_one, ← add_sub_cancel 1 (Φ.θ z), hr, hx, map_add, map_one] at hz
    rw [show gammaRingHom Φ y (X i) - X i = (1 + X i) * ((Φ.θ z - 1) ^ p + (p : MvPowerSeries (Fin L.d) o) * (Φ.θ z - 1) * r) by rw [gammaRingHom_apply]; linear_combination hz]
    exact Ideal.mul_mem_left _ _ (add_mem (Ideal.pow_le_pow_right hp.out.two_le (Ideal.pow_mem_pow z1 p))
      (Ideal.mul_mem_right _ _ (pow_two (Ideal.span s) ▸ Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _)) z1)))) u (k _ (by simp [hu])) n f
  rw [show (fun z => u * Φ.γ y z)^[p ^ n] f = _ from e, add_assoc, map_add, add_sub_cancel_left, map_add]
  refine (norm_add_le_max _ _).trans (max_le (norm_le_of_mem_span_pow b (norm_le_one_of_hasTorsionLevel Φ h) s _ n0 _ padicAlgCl_norm_prime_pos.le ?_ g hg) (pw w))
  rintro _ (rfl | ⟨i, rfl⟩)
  · rw [map_natCast]; exact pow_le_of_le_one padicAlgCl_norm_prime_pos.le padicAlgCl_norm_prime_lt_one₃.le n0
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp.out 1 (X i : MvPowerSeries (Fin L.d) o) n
  have := h.2.2 i
  rw [← map_pow, hr, one_pow, mul_one, mul_assoc, add_assoc, map_add, map_one, add_eq_left, map_add, add_eq_zero_iff_eq_neg, map_pow] at this
  rw [← norm_pow, this, norm_neg]
  exact pw _
variable {U : Subgroup E} {j : U → MvPowerSeries (Fin L.d) o} (hj : ∀ x y, j (x * y) = j x * Φ.γ x (j y)) (j1 : ∀ x, constantCoeff (j x) = 1)
include hj j1
omit hE [CompactSpace o] in
theorem iterate_mul_gamma_eq (y : U) (k : ℕ) (f) : (fun z => j y * Φ.γ y z)^[k] f = j (y ^ k) * Φ.γ (y ^ k : U) f := by
  induction k with
  | zero =>
    have := hj 1 1
    rw [mul_one, OneMemClass.coe_one, map_one, AlgEquiv.one_apply, eq_comm, (isUnit_iff_constantCoeff.2 (j1 1 ▸ isUnit_one)).mul_eq_left] at this
    simp [this]
  | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ', hj, map_mul, Subgroup.coe_mul, map_mul, AlgEquiv.mul_apply, mul_assoc]
variable {y : U} (hy : ∀ x, llr L 1 (L.κ y x) = llr L 1 x) (o2 : p ≠ 2)
include hy
theorem norm_apply_pow_prime_pow_sub_one_le_norm_prime (h : hasTorsionLevel n b) : ‖b (j (y ^ p ^ n)) - 1‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  simpa only [iterate_mul_gamma_eq Φ hj j1, map_one, mul_one] using norm_iterate_mul_gamma_sub_le_norm_prime Φ hE hy (j1 y) h 1
include o2
omit hj j1 in
theorem apply_gamma_pow_eq_of_hasTorsionLevel (h : hasTorsionLevel n b) (f) : b (Φ.γ (y ^ p ^ n : U) f) = b f :=
  DFunLike.congr_fun (eq_of_hasTorsionLevel_of_one_add_X hE h (hasTorsionLevel_comp_gamma Φ h _) fun i => eq_of_pow_prime_pow_eq_one_of_norm_sub_le o2 ((hasTorsionLevel_comp_gamma Φ h _).2.2 i) (h.2.2 i) (by
    have := norm_iterate_mul_gamma_sub_le_norm_prime Φ hE hy (map_one _) h (1 + X i)
    rwa [iterate_mul_gamma_eq Φ (j := fun _ => 1) (by simp) (by simp), one_mul] at this)) f
variable (cm : ∀ x y : E, x * y * x⁻¹ * y⁻¹ ∈ W.G) (fo : ∀ a, IsTorsionPointEvaluation a → ∀ x : U, a ∘ Φ.γ x = a → x.1 ∈ W.G → IsOfFinOrder (a (j x)))
include cm fo
theorem apply_gamma_j_pow_eq_of_hasTorsionLevel (h : hasTorsionLevel n b) (g : U) : b (Φ.γ g (j (y ^ p ^ n))) = b (j (y ^ p ^ n)) := by
  have fx := fun {b} => apply_gamma_pow_eq_of_hasTorsionLevel Φ hE hy o2 (n := n) (b := b)
  have B := fun {b} => norm_apply_pow_prime_pow_sub_one_le_norm_prime Φ hE hj j1 hy (n := n) (b := b)
  generalize y ^ p ^ n = z at fx B
  have m (u v : U) f : Φ.γ (u * v : U) f = Φ.γ u (Φ.γ v f) := by rw [Subgroup.coe_mul, map_mul, AlgEquiv.mul_apply]
  have f1 f : b (Φ.γ (g * z * g⁻¹ : U) f) = b f := by
    rw [m, m]
    refine (fx (hasTorsionLevel_comp_gamma Φ h g) _).trans ?_
    rw [RingHom.comp_apply, gammaRingHom_apply, ← m]
    simp
  have f2 f : b (Φ.γ (g * z * g⁻¹ * z⁻¹ : U) f) = b f := by
    rw [m, f1, ← fx h, ← m]
    simp
  have e := congrArg b (hj g z)
  rw [show g * z = g * z * g⁻¹ * z⁻¹ * (z * g) by group, hj, map_mul b, f2, hj z, map_mul, fx h, map_mul, ← mul_assoc, mul_comm,
    ((isUnit_iff_constantCoeff.2 (j1 g ▸ isUnit_one)).map b).mul_right_inj] at e
  rw [← e, eq_one_of_isOfFinOrder_of_norm_mul_sub_le o2 (padicAlgCl_norm_eq_one_of_norm_sub_one_lt ((B h).trans_lt padicAlgCl_norm_prime_lt_one₃)) _ (fo b ⟨h.1, h.2.1, n, h.2.2⟩ _ (funext f2) (cm g z)), one_mul]
  rw [e, ← sub_sub_sub_cancel_right _ _ 1]
  have := B (hasTorsionLevel_comp_gamma Φ h g)
  rw [RingHom.comp_apply, gammaRingHom_apply] at this
  exact (padicAlgCl_norm_sub_le_max₂ _ _).trans (max_le this (B h))
theorem norm_apply_pow_sub_one_le_norm_prime_pow_of_dvd_relIndex {m N : ℕ} (h : hasTorsionLevel m b) (l : m ≤ n) (H : Subgroup E) (h1 : H ≤ U) (h2 : ∀ u ∈ H, ∀ f, b (Φ.γ u f) = b f)
    (h3 : ∀ (x : L.O) (S : Subgroup E), (¬ ∀ i, (p : ℤ_[p]) ^ m ∣ (L.l x).toAdd i) → (∀ u, u ∈ S ↔ ∀ i, (p : ℤ_[p]) ^ n ∣ (L.l (L.κ u x / x)).toAdd i) → p ^ N ∣ S.relIndex H) :
    ‖b (j (y ^ p ^ n)) - 1‖ ≤ ‖(p : PadicAlgCl p)‖ ^ N := by
  obtain ⟨_, ac⟩ := exists_mulAction_smul_levelReduction Φ hE n
  obtain ⟨c, hc⟩ := exists_eq_sum_theta_of_hasTorsionLevel Φ n (j (y ^ p ^ n))
  have s := Function.surjInv_eq (llr_surjective L n)
  generalize Function.surjInv (llr_surjective L n) = σ at s hc
  have ci (u : H) t : (c (u • t) : PadicAlgCl p) = c t := by
    have := eq_of_sum_mul_character_eq (p := p) (c := fun t => (c (u⁻¹ • t)).1) (c' := fun t => (c t).1) fun χ => by
      obtain ⟨b, h, hb⟩ := exists_hasTorsionLevel_eq_character Φ hE χ
      have e : (b.comp (gammaRingHom Φ u)) _ = _ := apply_gamma_j_pow_eq_of_hasTorsionLevel Φ hE hj j1 hy o2 cm fo h ⟨u, h1 u.2⟩
      rw [hc _ h, hc _ (hasTorsionLevel_comp_gamma Φ h _)] at e
      simp only [RingHom.comp_apply, gammaRingHom_apply, Φ.eqv, hb, ← ac, s] at e
      rw [← e]
      exact (Fintype.sum_equiv (MulAction.toPerm u) _ _ fun t => by rw [MulAction.toPerm_apply, inv_smul_smul]; rfl).symm
    simpa using (congrFun this (u • t)).symm
  have e0 := hc _ (hasTorsionLevel_mono hasTorsionLevel_zero_constantCoeff n.zero_le)
  have e1 x : (o.subtype.comp constantCoeff) (Φ.θ x) = 1 := by simpa only [pow_zero, pow_one] using theta_pow_prime_pow_eq_one_of_hasTorsionLevel Φ hasTorsionLevel_zero_constantCoeff x
  simp only [e1] at e0
  rw [RingHom.comp_apply, j1, map_one] at e0
  rw [hc b (hasTorsionLevel_mono h l), congrArg (_ - ·) e0, ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_pow_dvd_index_stabilizer (H := H) _ N (fun t => ?_) (fun u t => ?_) fun t t0 => ?_
  · refine (padicAlgCl_norm_sub_le_max₂ _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_theta_eq_one_of_hasTorsionLevel Φ h, mul_one]; exact norm_coe_subring_le_one Φ _
    · rw [mul_one]; exact norm_coe_subring_le_one Φ _
  · rw [ci, theta_eq_of_hasTorsionLevel_of_levelReduction_eq Φ (hasTorsionLevel_mono h l) (y := L.κ u (σ t)) (by rw [← ac, s, s]; rfl), ← Φ.eqv, h2 u u.2]
  · refine h3 (σ t) (MulAction.stabilizer E t) (fun d => t0 ?_) fun u => ?_
    · rw [theta_eq_of_hasTorsionLevel_of_levelReduction_eq Φ h ((levelReduction_eq_one_iff_pow_dvd.2 d).trans (map_one _).symm), map_one, map_one, sub_self]
    · rw [← levelReduction_eq_one_iff_pow_dvd, map_div, ← ac, s, div_eq_one, MulAction.mem_stabilizer_iff]
end
theorem auxiliary_lemma_of (r0 : R0) (ev : SubstitutionsAndPoints) (ob : LayerOrbitStatement) : LL := by
  intro p hp E _ _ _ W o2 ax L o Φ U j hj _ fo a ⟨a1, a2, m, a3⟩ x hx
  have h : hasTorsionLevel m a := ⟨a1, a2, a3⟩
  have := (r0.2 p o 0 Φ.oi).2.1
  have hE := (ev p o L.d Φ.oi).2.1
  have cm := ax.2.2.2.2.2.2.1
  let j' : U.toSubgroup → MvPowerSeries (Fin L.d) o := fun x => (j x).1 * C (constantCoeff (j x)⁻¹.1)
  have i1 x : constantCoeff (j x).1 * constantCoeff (j x)⁻¹.1 = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have i2 x : ((constantCoeff (j x)⁻¹.1).1 : PadicAlgCl p) = ((constantCoeff (j x).1).1)⁻¹ := eq_inv_of_mul_eq_one_right (congrArg Subtype.val (i1 x))
  have j1 x : constantCoeff (j' x) = 1 := by simpa [j'] using i1 x
  have hj' x y : j' (x * y) = j' x * Φ.γ x (j' y) := by
    have : constantCoeff (j (x * y))⁻¹.1 = constantCoeff (j x)⁻¹.1 * constantCoeff (j y)⁻¹.1 := Subtype.ext (by
      rw [Subring.coe_mul, i2, i2, i2, hj, map_mul, constantCoeff_gamma Φ hE, Subring.coe_mul, mul_inv])
    simp only [j']
    rw [this, hj, map_mul, map_mul, gamma_apply_C]
    ring
  have v a (t : IsTorsionPointEvaluation a) x : a (j' x) = a (j x) / (constantCoeff (j x).1).1 := by
    simp only [j']
    rw [map_mul, t.2.1, i2, div_eq_mul_inv]
  have fo' a (t : IsTorsionPointEvaluation a) (x : U.toSubgroup) (e : a ∘ Φ.γ x = a) (g : x.1 ∈ W.G) : IsOfFinOrder (a (j' x)) := by
    obtain ⟨k, k0, hk⟩ := (fo _ ⟨hasTorsionLevel_zero_constantCoeff.1, hasTorsionLevel_zero_constantCoeff.2.1, 0, hasTorsionLevel_zero_constantCoeff.2.2⟩ x (funext fun f => congrArg Subtype.val (constantCoeff_gamma Φ hE _ f)) g).exists_pow_eq_one
    rw [v a t, div_eq_mul_inv]
    exact (fo a t x e g).mul (isOfFinOrder_iff_pow_eq_one.2 ⟨k, k0, by rw [inv_pow]; exact inv_eq_one.2 hk⟩)
  rw [← v a ⟨a1, a2, m, a3⟩]
  clear_value j'
  have pw k : a (j' (x ^ k)) = a (j' x) ^ k := by
    induction k with
    | zero => simpa using (congrArg a (iterate_mul_gamma_eq Φ hj' j1 x 0 1)).symm
    | succ k ih => rw [pow_succ', hj', map_mul, pow_succ', ← ih]; exact congrArg _ (congrFun hx _)
  obtain ⟨_, ac⟩ := exists_mulAction_smul_levelReduction Φ hE 1
  obtain ⟨N, N0, hN⟩ := (isOfFinOrder_of_finite (MulAction.toPermHom E (Multiplicative (Fin L.d → ZMod (p ^ 1))) x)).exists_pow_eq_one
  have hy z : llr L 1 (L.κ (x ^ N : U.toSubgroup) z) = llr L 1 z := by
    rw [← map_pow] at hN
    exact (ac _ z).symm.trans (DFunLike.congr_fun hN _)
  let S : Subgroup E :=
    { carrier := {u | ∀ f, a (Φ.γ u f) = a f}
      mul_mem' := fun hu hv f => by rw [map_mul, AlgEquiv.mul_apply, hu, hv]
      one_mem' := fun f => by simp
      inv_mem' := fun {u} hu f => by rw [← hu, ← AlgEquiv.mul_apply, ← map_mul]; simp }
  have So : IsOpen (S : Set E) := S.isOpen_of_mem_nhds (g := 1) (by
    have c i : ∀ᶠ u in nhds (1 : E), ‖a (Φ.γ u (1 + X i)) - a (1 + X i)‖ < ‖(p : PadicAlgCl p)‖ :=
      (((a1.comp (Φ.ct.2.comp (Continuous.prodMk_left _))).sub continuous_const).norm.tendsto' 1 0 (by simp)).eventually_lt_const padicAlgCl_norm_prime_pos
    filter_upwards [eventually_all.2 c] with u hu f
    exact DFunLike.congr_fun (eq_of_hasTorsionLevel_of_one_add_X hE h (hasTorsionLevel_comp_gamma Φ h u) fun i => eq_of_pow_prime_pow_eq_one_of_norm_sub_le o2 ((hasTorsionLevel_comp_gamma Φ h u).2.2 i) (a3 i) (hu i).le) f)
  have B := norm_apply_pow_prime_pow_sub_one_le_norm_prime Φ hE hj' j1 hy h
  rw [← pow_mul, pw] at B
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨N * p ^ m, mul_pos N0 (pow_pos hp.out.pos m), ?_⟩
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (padicAlgCl_norm_prime_pos (p := p)).le padicAlgCl_norm_prime_lt_one₃) fun k => ?_
  obtain ⟨n, l, hn⟩ := ((eventually_ge_atTop m).and (ob p E W o2 ax L (U ⊓ ⟨S, So⟩) m k)).exists
  have := norm_apply_pow_sub_one_le_norm_prime_pow_of_dvd_relIndex Φ hE hj' j1 hy o2 cm fo' h l (W.G ⊓ (U ⊓ ⟨S, So⟩ : OpenSubgroup E)) (fun u hu => hu.2.1) (fun u hu => hu.2.2) hn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [← pow_mul, pw, pow_add p, ← mul_assoc, pow_mul, norm_pow_prime_pow_sub_one_eq o2 B, add_comm m, add_assoc, pow_add] at this
  exact (le_of_mul_le_mul_left this (pow_pos padicAlgCl_norm_prime_pos r)).trans (pow_le_pow_of_le_one padicAlgCl_norm_prime_pos.le padicAlgCl_norm_prime_lt_one₃.le (k.le_add_left m))
end ProPGrothendieck.MarkedExtensions₂.B
