import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.EqualityCaseToChain
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreFamily.PairsTranscendenceDegree
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.Main
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TowerSizes.Main
import Gln.AbelianVarieties.MumfordTate.TateForms.Assembly.AbelianFamily.ArithmeticLemmas

open Filter Topology Matrix NumberField
noncomputable section
namespace TranscendenceDegreeOne.E
open MumfordTateTateForms MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw

theorem valuesAtPointStatement_holds : ValuesAtPointStatement := by
  intro K₀ n g l _ Φ K f le fd _ p _ io z x hz _ ⟨hg, hx, ⟨hc, _⟩, td⟩
  have h : Std Φ K l := ⟨f, le, fd⟩
  obtain ⟨φ, hφ⟩ := val_reg h io hz hg hx
  have hy : ∀ i, φ ⟨_, pol_le (coordinate_mem_polynomialSubring i)⟩ = x i := fun i => (hφ _).1.trans (value_extendZero_coordinate f io hz x i)
  refine ⟨?_, fun i => hy i ▸ (hφ _).2.1, ?_, φ, fun u => ⟨(hφ u).2.1, (hφ u).1, fun y e => ?_, fun i e => ?_⟩, le_antisymm ?_ ?_,
    fun N X => (val_hom h X io hz hg hx).imp fun _ a u => (a u).1⟩
  · by_contra! a
    rw [trdeg_eq_trdeg_adjoin_range_of_near h hz hg hx le_rfl] at td
    have := IntermediateField.isAlgebraic_adjoin (K := ℚ) (S := Set.range x) (by rintro _ ⟨i, rfl⟩; exact (not_not.1 (a i)).isIntegral)
    rw [trdeg_eq_zero] at td
    exact td rfl
  · let b := Module.finBasis ℚ K
    let k₀ := IntermediateField.adjoin ℚ_[p] (Set.range fun i => io (b i))
    have fin : FiniteDimensional ℚ_[p] k₀ := IntermediateField.finiteDimensional_adjoin (by
      rintro _ ⟨i, rfl⟩
      exact ((Algebra.IsIntegral.isIntegral (R := ℚ) (b i)).map (io.comp (algebraMap K ℂ)).toRatAlgHom).tower_top)
    have m : ∀ y ∈ K, io y ∈ k₀ := fun y a => by
      have : io y = (io.comp (algebraMap K ℂ)).toRatAlgHom (∑ i, b.repr ⟨y, a⟩ i • b i) := by rw [b.sum_repr]; rfl
      rw [this, map_sum]
      refine sum_mem fun i _ => ?_
      rw [Rat.smul_def, map_mul, map_ratCast]
      exact mul_mem (SubfieldClass.ratCast_mem _ _) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    have : FiniteDimensional ℚ_[p] (Subalgebra.toSubmodule k₀.toSubalgebra) := fin
    exact ⟨k₀, fin, m, fun i => closure_minimal (t := (Subalgebra.toSubmodule k₀.toSubalgebra : Set _)) (by rintro _ ⟨y, a, rfl⟩; exact m y a)
      (Submodule.closed_of_finiteDimensional _) (hc i)⟩
  · rw [(hφ u).1, e]; exact val_cst f io hz x _
  · rw [(hφ u).1, e]; exact value_extendZero_coordinate f io hz x _
  · exact IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨u, rfl⟩; exact (hφ u).2.2)
  · refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (rfl | ⟨y, a, rfl⟩ | ⟨i, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ ⟨⟨_, a_mem⟩, (hφ _).1.trans (val_res f io hz x _)⟩
    · have al : IsAlgebraic ℤ y := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2
        (IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨y, a⟩ : K)))
      obtain ⟨m, m0, hm⟩ := al.exists_integral_multiple
      have o : m • y ∈ IntegersAwayFrom₂ K 1 := mem_localizedIntegers_one_iff.2 ⟨zsmul_mem a m, hm⟩
      have e : io y = φ ⟨_, pol_le (cst_pol o)⟩ / m := by
        rw [(hφ _).1, val_cst f io hz, zsmul_eq_mul, map_mul, map_intCast, mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 m0)]
      exact e ▸ div_mem (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩) (intCast_mem _ _)
    · exact IntermediateField.subset_adjoin _ _ ⟨_, hy i⟩

theorem tie_to_chain_auxiliary_statement_holds : TieToChainScales := by
  intro K _ _ p _ x a hx ht a0
  obtain ⟨s, sm, hs⟩ := extraction_of_frequently_atTop (scaleProperty_holds p x hx ht)
  obtain ⟨u, u0, hu⟩ := degreeOnePlacePrimes_holds K
  have rt : ∀ s : ℕ, ∃ κ : ℕ, κ ^ a ≤ s ∧ s < (κ + 1) ^ a := fun s =>
    ⟨Nat.nthRoot a s, Nat.pow_nthRoot_le (.inl a0.ne'), Nat.lt_pow_nthRoot_add_one a0.ne' s⟩
  choose κ k1 k2 using fun j => rt (s j)
  have kt : Tendsto κ atTop atTop := tendsto_atTop.2 fun M => (sm.tendsto_atTop.eventually_ge_atTop (M ^ a)).mono fun j h =>
    Nat.lt_succ_iff.1 (lt_of_pow_lt_pow_left₀ a (Nat.zero_le _) (h.trans_lt (k2 j)))
  obtain ⟨Q, hQ⟩ := hu.choice
  have rtt : Tendsto (fun j => (κ j ^ (5 * a + 1)) ^ 6) atTop atTop :=
    (tendsto_pow_atTop (by norm_num)).comp ((tendsto_pow_atTop (by omega)).comp kt)
  have U : ↑(Ultrafilter.of (atTop : Filter ℕ)) ≤ (atTop : Filter ℕ) := Ultrafilter.of_le _
  refine ⟨.of atTop, fun j => Q ((κ j ^ (5 * a + 1)) ^ 6), κ, s, fun j => max 1 (κ j ^ (5 * a + 1)), U, kt.mono_left U, fun j => lt_max_of_lt_left one_pos,
    U ?_, u, u0, U ((rtt.eventually hQ).mono fun j h => h.2)⟩
  filter_upwards [rtt.eventually hQ, kt.eventually_ge_atTop (2 * 2 ^ (5 * a)), sm.tendsto_atTop.eventually_ge_atTop 1] with j h k s1
  have k0 : 1 ≤ κ j := le_trans (Nat.succ_le_of_lt (by positivity)) k
  rw [max_eq_right (Nat.one_le_pow _ _ k0)]
  refine ⟨hs j, k1 j, ?_, Nat.pow_le_pow_right k0 (by omega), le_rfl, h.1.1, h.1.2.trans ?_⟩
  · have e1 : s j ≤ s j ^ 4 := Nat.le_self_pow (by norm_num) _
    have e2 : s j ^ 5 ≤ ((2 * κ j) ^ a) ^ 5 := Nat.pow_le_pow_left ((k2 j).le.trans (Nat.pow_le_pow_left (by omega) _)) _
    calc s j * (s j ^ 4 + s j) ≤ s j * (s j ^ 4 + s j ^ 4) := by gcongr
      _ = 2 * s j ^ 5 := by ring
      _ ≤ 2 * ((2 * κ j) ^ a) ^ 5 := by gcongr
      _ = κ j ^ (5 * a) * (2 * 2 ^ (5 * a)) := by ring
      _ ≤ κ j ^ (5 * a) * κ j := by gcongr
      _ = _ := (pow_succ _ _).symm
  · rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right k0 (by omega)

variable {K₀ : IntermediateField ℚ ℂ} {n g l k : ℕ} [Fact l.Prime] {Φ : Raw K₀ n g} {K K' : IntermediateField ℚ ℂ}
theorem class_mono_field (le : K ≤ K') {z} {e : TensorCoordinates₂ g k ℤ} (h : Φ.Class l K z e) : Φ.Class l K' z e :=
  ⟨h.1, h.2.1.trans le, fun s => le (h.2.2.1 s), fun σ => h.2.2.2 (.ofRingEquiv (f := σ.toRingEquiv) fun y => σ.commutes ⟨y, le y.2⟩)⟩
theorem seeded_mono_field (le : K ≤ K') {z} {e : TensorCoordinates₂ g k ℤ} (h : Φ.Seeded l K z e) : Φ.Seeded l K' z e := by
  obtain ⟨a, p, i, j, y₀, s, y, c, γ, b, b', b'', d, u, u', C₀, F⟩ := h
  exact ⟨class_mono_field le a, p, i, j, y₀, s, y, c, γ, b, b'.trans le, b'', fun i => ⟨class_mono_field le (d i).1, (d i).2⟩, u, u', C₀,
    fun m => (F m).imp fun C F q _ j h h' => F q j h fun c m => h' c (le m)⟩
theorem exists_int_lift_zmod_vector {N : ℕ} [NeZero N] (w : Fin (g + g) → ZMod N) : ∃ m : Fin (g + g) → ℤ, (fun i => (m i : ZMod N)) = w :=
  ⟨fun i => (w i).val, funext fun i => by rw [Int.cast_natCast, ZMod.natCast_zmod_val]⟩
theorem sends_comp_eq_mul {F : Type} [Field F] {v : Fn n → F} (sep : ∀ a m, (∃ i, v (Φ.Y (l ^ a) m i) ≠ 0) ∧ ∀ m' c, (∀ i, v (Φ.Y (l ^ a) m i) = c * v (Φ.Y (l ^ a) m' i)) →
    ∀ s, (m s : ZMod (l ^ a)) = m' s) (σ τ : F →+* F) {γ γ' γ'' : Mx g ℤ_[l]} (h : Φ.Sends (fun f => σ (v f)) v γ) (h' : Φ.Sends (fun f => τ (v f)) v γ')
    (h'' : Φ.Sends (fun f => σ (τ (v f))) v γ'') : γ'' = γ * γ' := by
  ext i j
  rw [← PadicInt.ext_of_toZModPow]
  intro a
  have : NeZero (l ^ a) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  refine congr_fun₂ (zmod_matrix_eq_of_mulVec_imp (γ''.map (PadicInt.toZModPow a)) ((γ * γ').map (PadicInt.toZModPow a)) fun m m' e => ?_) i j
  obtain ⟨m₁, e₁⟩ := exists_int_lift_zmod_vector (γ'.map (PadicInt.toZModPow a) *ᵥ fun i => (m i : ZMod (l ^ a)))
  obtain ⟨m₂, e₂⟩ := exists_int_lift_zmod_vector (γ.map (PadicInt.toZModPow a) *ᵥ fun i => (m₁ i : ZMod (l ^ a)))
  obtain ⟨c, hc⟩ := h'' a m m' e
  obtain ⟨c₁, h₁⟩ := h' a m m₁ e₁
  obtain ⟨c₂, h₂⟩ := h a m₁ m₂ e₂
  have c0 : c ≠ 0 := by
    obtain ⟨i, hi⟩ := (sep a m).1
    rintro rfl
    exact hi (by simpa using hc i)
  rw [Matrix.map_mul, ← mulVec_mulVec, ← e₁, ← e₂]
  refine funext ((sep a m').2 m₂ (c⁻¹ * (σ c₁ * c₂)) fun i => ?_)
  have := hc i
  simp only [h₁ i, map_mul, h₂ i] at this
  field_simp
  linear_combination -this
def fvL {S : Type} [CommRing S] (k : ℕ) (a : Mx g S) : TensorCoordinates₂ g k S →ₗ[S] TensorCoordinates₂ g k S where
  toFun := slotwiseTensorAction fun _ => a
  map_add' x y := by funext s; simp [slotwiseTensorAction, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by funext s; simp [slotwiseTensorAction, Finset.mul_sum, mul_left_comm]
theorem field_extension_finrank_le {E J : Type} [Field E] [Algebra ℚ E] [Finite J] {L L' : IntermediateField ℚ E} (le : L ≤ L') (U : Submodule L (J → L)) :
    ∃ U' : Submodule L' (J → L'), Module.finrank L' U' ≤ Module.finrank L U ∧
      (fun w s => (w s : E)) '' (U : Set (J → L)) ⊆ (fun w s => (w s : E)) '' (U' : Set (J → L')) := by
  let b := Module.finBasis L U
  let i := IntermediateField.inclusion le
  refine ⟨.span _ (Set.range fun t s => i ((b t).1 s)), (finrank_range_le_card (R := L') fun t s => i ((b t).1 s)).trans_eq (Fintype.card_fin _), ?_⟩
  rintro _ ⟨w, m, rfl⟩
  refine ⟨∑ t, i (b.repr ⟨w, m⟩ t) • fun s => i ((b t).1 s), Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩), funext fun s => ?_⟩
  have := congrArg (fun u : U => i (u.1 s)) (b.sum_repr ⟨w, m⟩)
  simp only [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply, map_sum, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, map_mul] at this
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, this]
  rfl

theorem tie_to_chain_sharp_statement_holds : SharpTieToChainLemma := by
  intro a B K₀ n g l hl Φ f
  have two : 2 ∣ Φ.b := (Dvd.intro _ rfl).trans f.b_dvd.2.2
  replace f := f.wide
  obtain ⟨C, hC⟩ := B K₀ n g l Φ f
  refine ⟨16 * l * C, fun K _ p k _ io z x e U ρ γ S ⟨hg, hx, hc, td⟩ hγ li hU => ?_⟩
  classical
  have l0 : 16 * l ≠ 0 := mul_ne_zero (by norm_num) hl.out.ne_zero
  set ζ := ee (1 / (16 * l)) with hζ
  have z1 : ζ ^ (16 * l) = 1 := by simpa [hζ] using exp_one_div_pow_eq_one l0
  let K' := K ⊔ IntermediateField.adjoin ℚ {ζ}
  have le : K ≤ K' := le_sup_left
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ}) := IntermediateField.adjoin.finiteDimensional
    (IsIntegral.of_pow (Nat.pos_of_ne_zero l0) (z1 ▸ isIntegral_one))
  have fd : FiniteDimensional ℚ K' := IntermediateField.finiteDimensional_sup _ _
  have : NumberField K' := {}
  have zm : ζ ∈ K' := le_sup_right (α := IntermediateField ℚ ℂ) (IntermediateField.mem_adjoin_simple_self _ _)
  have hz := S.1.1
  have k0 : K₀ ≤ K' := (le_sup_left.trans S.1.2.1).trans le
  have h : Std Φ K' l := ⟨f, k0, fd⟩
  have P : Φ.PointDegOne io K' z x := ⟨hg, hx, ⟨fun i => closure_mono (Set.image_mono le) (hc.1 i), hc.2⟩, by rwa [trdeg_eq_trdeg_adjoin_range_of_near h hz hg hx le_rfl, ← trdeg_eq_trdeg_adjoin_range_of_near h hz hg hx le]⟩
  obtain ⟨U', dU, sU⟩ := field_extension_finrank_le (L' := Φ.Kx io K' z x) (IntermediateField.adjoin.mono _ _ _
    (Set.insert_subset_insert (Set.union_subset_union_left _ (Set.image_mono le)))) U
  have sep : ∀ a m, (∃ i, Φ.val io z x (Φ.Y (l ^ a) m i) ≠ 0) ∧ ∀ m' c, (∀ i, Φ.val io z x (Φ.Y (l ^ a) m i) = c * Φ.val io z x (Φ.Y (l ^ a) m' i)) →
      ∀ s, (m s : ZMod (l ^ a)) = m' s := fun a m => by
    obtain ⟨X⟩ := f.cover K' k0 fd a
    obtain ⟨ψ, hψ⟩ := val_hom h X io hz hg hx
    simpa only [(hψ _).1, val_Y f io hz] using (X.sep _ ψ).2.2 m
  choose σ hσ using hγ
  have key := Finset.card_le_mul_card_image_of_maps_to (s := Finset.univ) (f := fun t => σ t (io ζ)) (t := (Polynomial.nthRoots (16 * l) 1).toFinset)
    (fun t _ => by rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (Nat.pos_of_ne_zero l0), ← map_pow, ← map_pow, z1, map_one, map_one])
    (C * (k + 1) ^ a * Module.finrank (Φ.Kx io K' z x) U') fun w _ => ?_
  · rw [Finset.card_univ, Fintype.card_fin] at key
    calc ρ ≤ C * (k + 1) ^ a * Module.finrank (Φ.Kx io K z x) U * (16 * l) := key.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ dU)
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)))
      _ = _ := by ring
  set T := Finset.univ.filter fun t => σ t (io ζ) = w
  rcases T.eq_empty_or_nonempty with e0 | ⟨t₀, m₀⟩
  · simp [e0]
  have ex : ∀ t : T, ∃ γ' ∈ Φ.Gal (l := l) io K' z x, γ t = γ t₀ * γ' := fun t => by
    let τ := ((σ t).trans (σ t₀).symm)
    let E : IntermediateField ℚ ℂ_[p] := (τ.toRingEquiv.toRingHom.eqLocusField (.id _)).toIntermediateField fun r => by simp
    have e1 : Φ.Kx io K z x ≤ E := fun y m => τ.commutes ⟨y, m⟩
    have e2 : K' ≤ E.comap io.toRatAlgHom := sup_le (fun y m => e1 (IntermediateField.subset_adjoin _ _ (.inr (.inl ⟨y, m, rfl⟩))))
      (IntermediateField.adjoin_simple_le_iff.2 (show (σ t₀).symm (σ t (io ζ)) = io ζ by
        rw [(Finset.mem_filter.1 t.2).2, ← (Finset.mem_filter.1 m₀).2, AlgEquiv.symm_apply_apply]))
    have e3 : Φ.Kx io K' z x ≤ E := IntermediateField.adjoin_le_iff.2 (by
      rintro _ (rfl | ⟨y, m, rfl⟩ | m)
      exacts [e1 (IntermediateField.subset_adjoin _ _ (.inl rfl)), e2 m, e1 (IntermediateField.subset_adjoin _ _ (.inr (.inr m)))])
    let τ' : ℂ_[p] ≃ₐ[Φ.Kx io K' z x] ℂ_[p] := .ofRingEquiv (f := τ.toRingEquiv) fun y => e3 y.2
    obtain ⟨γ', q, -⟩ := torsionTower_galois_holds K₀ n g l Φ K' f k0 fd zm p io z x hz (S.1.2.1.trans le) hg hx τ'
    refine ⟨γ', ⟨τ', (q _).2 rfl⟩, sends_comp_eq_mul sep (σ t₀) τ' (hσ t₀) ((q _).2 rfl) ?_⟩
    convert hσ t using 2 with F
    exact (σ t₀).apply_symm_apply _
  choose γ' m' e' using ex
  refine hC K' p k io z x e U' _ (fun i => γ' (T.equivFin.symm i)) zm hz (S.1.2.1.trans le) (fun t => le (S.1.2.2.1 t)) ((seeded_mono_field le S).odd two) P (fun _ => m' _)
    (.of_comp (fvL k (γ t₀)) ?_) (Submodule.span_mono sU hU)
  convert li.comp (fun i => (T.equivFin.symm i).1) (Subtype.val_injective.comp T.equivFin.symm.injective) using 2 with i
  funext i
  simp only [Function.comp, e', act]
  exact (tensorPower_mul₃ _ _ _).symm

end TranscendenceDegreeOne.E
