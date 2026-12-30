import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.CharacterExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.RayCharacters.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.PadicLogarithm.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Cocycles.Part06

noncomputable section
namespace ProPGrothendieck.RestrictedRamification
open NumberField MulAction ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.KummerCharacters₂.E
open scoped Pointwise
variable {l : ℕ} [Fact l.Prime] {K N : Type} [Field K] [Field N]
theorem norm_le_norm_of_over_same_place [CharZero N] {τ τ' : N →+* ℂ_[l]} {w} (h : IsPlaceOfEmbedding₃ τ w) (h' : IsPlaceOfEmbedding₃ τ' w) (a : 𝓞 N) : ‖τ' a‖ ≤ ‖τ a‖ := le_of_not_gt fun n => by
  have y0 := (norm_nonneg _).trans_lt n
  have c0 : 0 < (l : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (Fact.out : l.Prime).pos)
  have c1 : (l : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one c0 ((div_lt_one y0).2 n)
  obtain ⟨j, j1, j2⟩ := exists_nat_pow_near_of_lt_one (pow_pos y0 k) (pow_le_one₀ y0.le (norm_embedding_ringOfIntegers_le_one₂ τ' a)) c0 c1
  rw [div_pow, div_lt_iff₀ (pow_pos y0 k)] at hk
  have := norm_le_of_norm_lt_of_same_place h h' (a ^ k) (l ^ (j + 1))
  simp only [map_pow, norm_pow, Nat.cast_pow, padicComplex_norm_prime₇] at this
  exact (this (hk.trans_le (by rw [pow_succ']; gcongr))).not_gt j1
theorem padicComplex_norm_pow_sub_one_le {x : ℂ_[l]} (h : ‖x‖ ≤ 1) (i : ℕ) : ‖x ^ i - 1‖ ≤ ‖x - 1‖ := by
  induction i with
  | zero => simp
  | succ i e =>
    rw [show x ^ (i + 1) - 1 = x * (x ^ i - 1) + (x - 1) by ring]
    exact padicComplex_norm_add_le_of_le₆ (by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) h).trans e) le_rfl
theorem padicComplex_norm_eq_one_of_norm_sub_one_lt {x : ℂ_[l]} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x - 1) (y := 1) (by simpa using h.ne)
  rwa [sub_add_cancel, norm_one, max_eq_right h.le] at this
theorem padicComplex_eq_one_of_pow_eq_one_of_norm_lt {x : ℂ_[l]} {n : ℕ} (e : x ^ n = 1) (h : ‖x - 1‖ < ‖(n : ℂ_[l])‖) : x = 1 := by_contra fun o => by
  have u := padicComplex_norm_eq_one_of_norm_sub_one_lt (h.trans_le (IsUltrametricDist.norm_natCast_le_one _ n))
  have s : ∑ i ∈ Finset.range n, x ^ i = 0 := (mul_eq_zero.1 ((mul_geom_sum x n).trans (by rw [e, sub_self]))).resolve_left (sub_ne_zero.2 o)
  have := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := Finset.range n) (norm_nonneg (x - 1)) fun i _ => padicComplex_norm_pow_sub_one_le u.le i
  rw [Finset.sum_sub_distrib, s, zero_sub, norm_neg] at this
  exact h.not_ge (by simpa using this)
variable [NumberField K] [Algebra K N] [IsAlgClosure K N] {τ : N →+* ℂ_[l]} {w : Ideal (𝓞 N)} (o : IsPlaceOfEmbedding₃ τ w)
include o
theorem norm_apply_eq_of_smul_place_eq {g : N ≃ₐ[K] N} (e : g • w = w) (z : N) : ‖τ (g z)‖ = ‖τ z‖ := by
  have : CharZero N := charZero_of_injective_algebraMap (algebraMap K N).injective
  have : Algebra.IsAlgebraic K N := IsAlgClosure.isAlgebraic
  have o' : IsPlaceOfEmbedding₃ (τ.comp g) w := fun z => by
    rw [← Ideal.smul_mem_pointwise_smul_iff (a := g), e]; exact o (g • z)
  have al : IsAlgebraic ℤ z := (IsFractionRing.isAlgebraic_iff ℤ ℚ N).2 ((Algebra.IsAlgebraic.trans ℚ K N).1 z)
  obtain ⟨d, d0, hd⟩ := al.exists_integral_multiple
  have := (norm_le_norm_of_over_same_place o o' ⟨_, hd⟩).antisymm (norm_le_norm_of_over_same_place o' o ⟨_, hd⟩)
  change ‖τ (g (d • z))‖ = ‖τ (d • z)‖ at this
  simp only [zsmul_eq_mul, map_mul, map_intCast, norm_mul] at this
  exact mul_left_cancel₀ (by simpa using d0) this
theorem exists_fixed_root_of_norm_sub_one_lt {n : ℕ} (n0 : n ≠ 0) {η : N} (f : ∀ g : N ≃ₐ[K] N, g • w = w → g η = η) (h : ‖τ η - 1‖ < ‖(n : ℂ_[l])‖ ^ 2) :
    ∃ ρ, ρ ^ n = η ∧ ∀ g : N ≃ₐ[K] N, g • w = w → g ρ = ρ := by
  have : CharZero N := charZero_of_injective_algebraMap (algebraMap K N).injective
  have := IsAlgClosure.isAlgClosed K (K := N)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero n0
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot N (n + 1)
  have n1 := IsUltrametricDist.norm_natCast_le_one ℂ_[l] (n + 1)
  obtain ⟨ρ, r1, r2⟩ := exists_root_norm_mul_norm_sub_one_le τ z (padicComplex_norm_eq_one_of_norm_sub_one_lt (h.trans_le (pow_le_one₀ (norm_nonneg _) n1)))
  have r3 : ‖τ ρ - 1‖ < ‖((n + 1 : ℕ) : ℂ_[l])‖ := lt_of_mul_lt_mul_left (r2.trans_lt (h.trans_eq (sq _))) (norm_nonneg _)
  have r4 := padicComplex_norm_eq_one_of_norm_sub_one_lt (r3.trans_le n1)
  have r0 : τ ρ ≠ 0 := fun e => by simp [e] at r4
  refine ⟨ρ, r1, fun g e => τ.injective ((div_eq_one_iff_eq r0).1 (padicComplex_eq_one_of_pow_eq_one_of_norm_lt (n := n + 1) ?_ ?_))⟩
  · rw [div_pow, ← map_pow, ← map_pow, ← map_pow, r1, f g e, ← r1, map_pow, div_self (pow_ne_zero _ r0)]
  · have := norm_apply_eq_of_smul_place_eq o e (ρ - 1)
    simp only [map_sub, map_one] at this
    rw [div_sub_one r0, norm_div, r4, div_one, show τ (g ρ) - τ ρ = (τ (g ρ) - 1) + -(τ ρ - 1) by ring]
    exact (padicComplex_norm_add_le_of_le₆ this.le (norm_neg _).le).trans_lt r3
theorem exists_norm_div_sub_one_lt {a : N} (a0 : a ≠ 0) (f : ∀ g : N ≃ₐ[K] N, g • w = w → g a = a) {ε : ℝ} (e0 : 0 < ε) : ∃ b : Kˣ, ‖τ (algebraMap K N b / a) - 1‖ < ε := by
  have : CharZero N := charZero_of_injective_algebraMap (algebraMap K N).injective
  have : Algebra.IsAlgebraic K N := IsAlgClosure.isAlgebraic
  have := Algebra.IsAlgebraic.trans ℚ K N
  have := IsAlgClosure.isAlgClosed K (K := N)
  have : IsAlgClosure ℚ N := ⟨‹_›, ‹_›⟩
  let i := algebraMap (PadicAlgCl l) ℂ_[l]
  have ni : ∀ x, ‖i x‖ = ‖x‖ := fun x => PadicComplex.norm_extends l x
  obtain ⟨t, rfl⟩ : ∃ t : N →+* PadicAlgCl l, τ = i.comp t := by
    obtain ⟨g, e⟩ := exists_algEquiv_eq_comp_of_normal₂ (i.comp (IsAlgClosed.lift (R := ℚ) (S := N) (M := PadicAlgCl l)).toRingHom) τ
    exact ⟨_, e.trans (RingHom.comp_assoc _ _ _)⟩
  let s := (t.comp (algebraMap K N)).fieldRange
  have m : t a ∈ IntermediateField.adjoin ℚ_[l] (s : Set (PadicAlgCl l)) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (IntermediateField.adjoin _ _)]
    rintro ⟨σ, hσ⟩
    obtain ⟨g, e⟩ := exists_algEquiv_eq_comp_of_normal₂ t (σ.toRingEquiv.toRingHom.comp t)
    have e' : ∀ x, σ (t x) = t (g x) := RingHom.congr_fun e
    let g' : N ≃ₐ[K] N := { g with commutes' := fun x => t.injective ((e' _).symm.trans
      ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _ (IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩))) }
    refine (e' a).trans (congrArg t (f g' (smul_eq_iff_eq_inv_smul _ |>.2 (Ideal.ext fun z => ?_))))
    rw [Ideal.mem_inv_pointwise_smul_iff, o, o]
    change ‖i (t z)‖ < 1 ↔ ‖i (t (g z))‖ < 1
    rw [ni, ni, ← e', ← PadicAlgCl.spectralNorm_eq, spectralNorm_eq_of_equiv σ, PadicAlgCl.spectralNorm_eq]
  have m' : t a ∈ s.topologicalClosure := by
    refine IntermediateField.adjoin_le_subfield ℚ_[l] _ ?_ s.le_topologicalClosure m
    rintro _ ⟨x, rfl⟩
    refine (Padic.denseRange_ratCast l).induction_on (p := fun x => algebraMap ℚ_[l] (PadicAlgCl l) x ∈ s.topologicalClosure) x
      (s.isClosed_topologicalClosure.preimage (continuous_algebraMap _ _)) fun q => ?_
    rw [map_ratCast]; exact SubfieldClass.ratCast_mem _ q
  have t0 : t a ≠ 0 := by simpa using a0
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := Metric.mem_closure_iff.1 m' (min ε 1 * ‖t a‖) (by positivity)
  rw [dist_comm, dist_eq_norm, ← div_lt_iff₀ (by positivity), ← norm_div, ← div_sub_one t0] at hb
  refine ⟨.mk0 b fun e => by simp [e] at hb, ?_⟩
  rw [RingHom.comp_apply, ← map_one i, ← map_sub, ni, map_div₀]
  exact hb.trans_le (min_le_left _ _)
variable {p : ℕ} [hp : Fact p.Prime] {ζ : K} (z : IsPrimitiveRoot ζ p)
include z
theorem exists_kummer_map_onto_stabilizer_characters : ∃ κ : Kˣ →* ((N ≃ₐ[K] N) →* Multiplicative (ZMod p)), (∀ b, κ b ∈ ContinuousCharactersModN p (N ≃ₐ[K] N)) ∧
    (∀ b, (∀ g, g • w = w → κ b g = 1) ↔ ∃ y : N, y ^ p = algebraMap K N b ∧ ∀ g : N ≃ₐ[K] N, g • w = w → g y = y) ∧
    ∀ φ ∈ ContinuousCharactersModN p (stabilizer (N ≃ₐ[K] N) w), ∃ b, ∀ g, φ g = κ b g := by
  classical
  have := IsAlgClosure.isAlgClosed K (K := N)
  have z' := z.map_of_injective (algebraMap K N).injective
  let e : Multiplicative (ZMod p) →* N := (AddChar.zmodChar p z'.pow_eq_one).toMonoidHom
  have ee : ∀ j, e j = algebraMap K N ζ ^ j.toAdd.val := fun _ => rfl
  have ei : Function.Injective e := fun a b h => ZMod.val_injective p (z'.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h)
  have eg : ∀ (g : N ≃ₐ[K] N) j, g (e j) = e j := fun g j => by rw [ee, map_pow, g.commutes]
  have es : ∀ a b : N, b ≠ 0 → a ^ p = b ^ p → ∃ j, a = e j * b := fun a b b0 h => by
    obtain ⟨j, j1, j2⟩ := z'.eq_pow_of_pow_eq_one (ξ := a / b) (by rw [div_pow, h, div_self (pow_ne_zero _ b0)])
    exact ⟨.ofAdd j, by rw [ee, toAdd_ofAdd, ZMod.val_cast_of_lt j1, j2, div_mul_cancel₀ _ b0]⟩
  have n0 : ∀ {b : Kˣ} {β : N}, β ^ p = algebraMap K N b → β ≠ 0 := fun h o => by
    rw [o, zero_pow hp.out.ne_zero] at h; simpa using h.symm
  have X : ∀ b : Kˣ, ∃ ψ ∈ ContinuousCharactersModN p (N ≃ₐ[K] N), ∀ β, β ^ p = algebraMap K N b → ∀ g, g β = e (ψ g) * β := fun b => by
    obtain ⟨β, h⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K N b) hp.out.pos
    choose j hj using fun g : N ≃ₐ[K] N => es (g β) β (n0 h) (by rw [← map_pow, h, g.commutes])
    refine ⟨.mk' j fun g g' => ei (mul_right_cancel₀ (n0 h) ?_), Subgroup.isOpen_mono (fun g o => ei (mul_right_cancel₀ (n0 h) ?_)) (stabilizer_isOpen_of_isIntegral (K := K) β), fun γ h' g => ?_⟩
    · rw [← hj, AlgEquiv.mul_apply, hj g', map_mul, eg, hj g, map_mul]; ring
    · rw [map_one, one_mul]; exact (hj g).symm.trans o
    · obtain ⟨i, rfl⟩ := es γ β (n0 h) (h'.trans h.symm)
      rw [map_mul, eg, hj g, mul_left_comm]; rfl
  choose κ k1 k2 using X
  have rt := fun b : Kˣ => IsAlgClosed.exists_pow_nat_eq (algebraMap K N b) hp.out.pos
  refine ⟨.mk' κ fun a b => MonoidHom.ext fun g => ?_, k1, fun b => ⟨fun h => ?_, fun ⟨y, y1, y2⟩ g o => ei (mul_right_cancel₀ (n0 y1) ?_)⟩, fun φ h => ?_⟩
  · obtain ⟨α, h⟩ := rt a
    obtain ⟨β, h'⟩ := rt b
    refine ei (mul_right_cancel₀ (mul_ne_zero (n0 h) (n0 h')) ?_)
    rw [← k2 (a * b) _ (by rw [mul_pow, h, h', Units.val_mul, map_mul]), map_mul, k2 a α h, k2 b β h', MonoidHom.mul_apply, map_mul]; ring
  · obtain ⟨β, h'⟩ := rt b
    exact ⟨β, h', fun g o => by rw [k2 b β h', show κ b g = 1 from h g o, map_one, one_mul]⟩
  · rw [map_one, one_mul]; exact (k2 b y y1 g).symm.trans (y2 g o)
  have := isProfiniteGroup_galoisGroup K N
  obtain ⟨U, ψ, o1, o2⟩ := exists_character_extension_openSubgroup (stabilizer (N ≃ₐ[K] N) w).subtype .subtypeVal h
  let a : (N ≃ₐ[K] N) → Nˣ := fun g => if m : g ∈ U then e.toHomUnits (ψ ⟨g, m⟩) else 1
  have p1 : ∀ g m, a g = e.toHomUnits (ψ ⟨g, m⟩) := fun g m => dif_pos m
  have p2 : ∀ g ∉ U, a g = 1 := fun g m => dif_neg m
  have fx := InfiniteGalois.fixingSubgroup_fixedField ⟨_, isClosed_stabilizer_ideal K N w⟩
  have ae : ∀ g : stabilizer (N ≃ₐ[K] N) w, (a g : N) = e (φ g) := fun g => by
    obtain ⟨m, q⟩ := o2 g
    rw [← q]; exact congrArg Units.val (dif_pos m)
  obtain ⟨β, b0, hβ⟩ := kummer_intermediate_field K N (IntermediateField.fixedField (stabilizer (N ≃ₐ[K] N) w)) a ((IsLocallyConstant.iff_eventually_eq _).2 fun g => by
    refine Filter.mem_of_superset (((U.isOpen.isOpenMap_subtype_val _ o1).preimage (continuous_const_mul g⁻¹)).mem_nhds ⟨1, ψ.ker.one_mem, by simp⟩) ?_
    rintro y ⟨u, u1, u2⟩
    obtain rfl : y = g * u := by rw [u2]; simp
    by_cases m : g ∈ U
    · exact (dif_pos (mul_mem m u.2)).trans (((congrArg _ ((ψ.map_mul ⟨g, m⟩ u).trans (by rw [show ψ u = 1 from u1, mul_one])))).trans (p1 g m).symm)
    · exact (dif_neg fun q => m ((mul_mem_cancel_right u.2).1 q)).trans (p2 g m).symm) fun g m g' m' => by
      rw [ae ⟨g, fx.le m⟩, ae ⟨g', fx.le m'⟩, eg, ← map_mul, ← map_mul, ← ae]; rfl
  have hb : ∀ g : stabilizer (N ≃ₐ[K] N) w, g.1 β = e (φ g) * β := fun g => ae g ▸ hβ g (fx.ge g.2)
  have fa : ∀ g : N ≃ₐ[K] N, g • w = w → g (β ^ p) = β ^ p := fun g m => by
    rw [map_pow, hb ⟨g, m⟩, mul_pow, ee, ← pow_mul, mul_comm _ p, pow_mul, z'.pow_eq_one, one_pow, one_mul]
  obtain ⟨b, q⟩ := exists_norm_div_sub_one_lt o (pow_ne_zero p b0) fa (ε := ‖(p : ℂ_[l])‖ ^ 2) (pow_pos (norm_pos_iff.2 (by simpa using hp.out.ne_zero)) 2)
  obtain ⟨ρ, r1, r2⟩ := exists_fixed_root_of_norm_sub_one_lt (K := K) o hp.out.ne_zero (fun g m => by rw [map_div₀, g.commutes, fa g m]) q
  have r : (β * ρ) ^ p = algebraMap K N b := by rw [mul_pow, r1, mul_div_cancel₀ _ (pow_ne_zero p b0)]
  refine ⟨b, fun g => ei (mul_right_cancel₀ (n0 r) (Eq.trans ?_ (k2 b _ r g)))⟩
  rw [map_mul, hb, r2 _ g.2, mul_assoc]
end ProPGrothendieck.RestrictedRamification
