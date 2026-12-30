import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField Filter Topology WithZero WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.B
noncomputable section
namespace RankinSelbergTheory
theorem chevalley_congruence (k : Type) [Field k] [NumberField k] (S B : Finset (HeightOneSpectrum (𝓞 k))) (n : ℕ) (hn : 0 < n) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 k)), Disjoint T B ∧ ∀ u : kˣ,
    (∀ v ∉ S, v.valuation k (u : k) = 1) → (∀ t ∈ T, t.valuation k ((u : k) - 1) < 1) →
    ∃ b : kˣ, u = b ^ n := by
  let f : k →ₐ[ℚ] Qb := IsAlgClosed.lift
  let L : Fld := f.fieldRange
  let σ : k ≃+* L := (AlgEquiv.ofInjectiveField f).toRingEquiv
  have : NumberField L := NumberField.of_ringEquiv k L σ
  let e := AutomorphicRepresentationsGL.plE σ
  have hv : ∀ w (x : k), w.valuation L (σ x) = (e w).valuation k x := fun w x => (AutomorphicRepresentationsGL.over_placeTransport σ w).val x
  obtain ⟨T, hd, hT⟩ := chevalley' ClassFieldsTheory.chebotarev_holds₂ L (S.map e.symm.toEmbedding) (B.map e.symm.toEmbedding) n hn
  refine ⟨T.map e.toEmbedding, Finset.disjoint_left.2 fun v h1 h2 => ?_, fun u h1 h2 => ?_⟩
  · exact Finset.disjoint_left.1 hd (Finset.mem_map_equiv.1 h1) (Finset.mem_map_equiv.2 (by simpa using h2))
  · obtain ⟨b, -, hb⟩ := hT (Units.map σ.toRingHom.toMonoidHom u)
      (fun v h => (hv v u).trans (h1 _ fun h' => h (Finset.mem_map_equiv.2 (by simpa using h'))))
      fun t h => by
        have := h2 (e t) (Finset.mem_map_equiv.2 (by simpa using h))
        rw [← hv, map_sub, map_one] at this; exact this
    refine ⟨Units.map σ.symm.toRingHom.toMonoidHom b, ?_⟩
    rw [← map_pow, ← hb]; exact Units.ext (σ.symm_apply_apply _).symm
theorem clozel_harris_taylor (k : Type) [Field k] [NumberField k] (S : Finset (HeightOneSpectrum (𝓞 k)))
    {A : Type} [CommGroup A] (hA : ∀ n : ℕ, n ≠ 0 → Function.Surjective fun a : A => a ^ n)
    (l : IdeleGroup₄ k →* A) (hl : IsOpen (l.ker : Set (IdeleGroup₄ k))) {n : ℕ} (hn : 0 < n) (h : ∀ a, l a ^ n = 1) :
    ∃ (μ : IdeleGroup₄ k →* A), IsOpen (μ.ker : Set (IdeleGroup₄ k)) ∧ (∀ u, μ (principalIdele₄ k u) = 1) ∧ (∃ N, 0 < N ∧ ∀ a, μ a ^ N = 1) ∧
      ∀ a, (∀ v ∉ S, evI v a = 1) → μ a = l a := by
  obtain ⟨T, hd, hT⟩ := chevalley_congruence k S S n hn
  let U : Subgroup (IdeleGroup₄ k) := IdelesUnitOutside₂ (S : Set _) ⊓ ⨅ t, ⨅ _ : t ∈ T, (U1 t).comap (evI t)
  have mU : ∀ a, a ∈ U ↔ a ∈ IdelesUnitOutside₂ (S : Set _) ∧ ∀ t ∈ T, evI t a ∈ U1 t := fun a => by
    simp only [U, Subgroup.mem_inf, Subgroup.mem_iInf]; rfl
  obtain ⟨μ, hμ⟩ := extend_div hA (U.subtype.coprod (principalIdele₄ k))
    ((l.comp U.subtype).comp (MonoidHom.fst _ kˣ)) (by
    rintro ⟨b, u⟩ hz
    have e : (b : IdeleGroup₄ k) = principalIdele₄ k u⁻¹ := by
      rw [map_inv]; exact eq_inv_of_mul_eq_one_left hz
    obtain ⟨h1, h2⟩ := (mU _).1 (e ▸ b.2)
    obtain ⟨w, hw⟩ := hT u⁻¹ (fun v hv => (val_alg v _).symm.trans (mem_idelesUnitOutside₂.1 h1 v hv)) fun t ht => by
      rw [← val_alg, map_sub, map_one]; have := h2 t ht; rw [ideleComponent_principalIdele₂] at this; exact this
    change l b = 1
    rw [e, hw, map_pow, map_pow, h])
  have hU : ∀ a ∈ IdelesUnitOutside₂ (S : Set _), (∀ t ∈ T, evI t a ∈ U1 t) → μ a = l a := fun a a1 a2 => by
    simpa using hμ (⟨a, (mU a).2 ⟨a1, a2⟩⟩, 1)
  have hp : ∀ u, μ (principalIdele₄ k u) = 1 := fun u => by simpa using hμ (1, u)
  choose m m0 hm using fun t : HeightOneSpectrum (𝓞 k) => R.exists_pow_units_mem_of_isOpen (open_U1 t)
  have ho : IsOpen (μ.ker : Set (IdeleGroup₄ k)) := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    have : ∀ᶠ a : IdeleGroup₄ k in 𝓝 1, ∀ v ∈ T, evI v a ∈ B.U1 v := (eventually_all_finset T).2 fun v _ =>
      ((open_U1 v).preimage (continuous_ideleComponent₄ v)).mem_nhds (by simp)
    filter_upwards [this, hl.mem_nhds (one_mem _), (isOpen_idelesUnitOutside (S : Set _)).mem_nhds (one_mem _)]
      with a h1 h2 h3
    exact (hU a h3 h1).trans h2
  refine ⟨μ, ho, hp,
    fin_order μ ho hp (c := (∏ t ∈ T, m t) * n) (Nat.mul_pos (Finset.prod_pos fun t _ => m0 t) hn)
      fun a ha => ?_, fun a ha => hU a (mem_idelesUnitOutside₂.2 fun v hv => by rw [ha v hv]; simp) fun t ht => by
        rw [ha t (Finset.disjoint_left.1 hd ht)]; exact one_mem _⟩
  · rw [pow_mul, ← map_pow, hU _ (pow_mem (mem_idelesUnitOutside₂.2 fun v _ => mem_idelesUnitOutside₂.1 ha v (by simp)) _) fun t ht => by
      obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem m ht
      rw [e, map_pow, pow_mul]
      exact pow_mem (hm t _ (mem_completionUnits_iff_valued.2 (mem_idelesUnitOutside₂.1 ha t (by simp)))) c, h]
theorem val_of_norm {K : Type} [Field K] [NumberField K] {v : Pl K} (x : (AdelicSymplecticBasics.Fv K v)ˣ) (m : ℤ)
    (h : ‖(x : AdelicSymplecticBasics.Fv K v)‖ = SymplecticTransfer.qv v ^ m) : log (Valued.v (x : AdelicSymplecticBasics.Fv K v)) = m := by
  have h0 : Valued.v (x : AdelicSymplecticBasics.Fv K v) ≠ 0 := by simp
  rw [SymplecticTransfer.norm_of_val _ (exp_log h0).symm] at h
  exact zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ v) (SymplecticTransfer.one_lt_residueCard₇ v).ne' h
theorem exists_hecke_character_prescribed_root_of_unity (K : Type) [Field K] [NumberField K] (T : Finset (Pl K)) (v₀ : Pl K) (ζ : ℂˣ) (hζ : IsOfFinOrder ζ) :
    ∃ χ : AutomorphicRepresentationsGL.Hecke K, IsOfFinOrder χ.χ ∧ (∀ x, χ.χ (x, 1) = 1) ∧ (∀ v ∈ T, v ≠ v₀ → ∀ x, χ.χ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v x) = 1) ∧
      (v₀ ∈ T → ∀ (x : (AdelicSymplecticBasics.Fv K v₀)ˣ) (m : ℤ), ‖(x : AdelicSymplecticBasics.Fv K v₀)‖ = SymplecticTransfer.qv v₀ ^ m → χ.χ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v₀ x) = ζ ^ m) := by
  obtain ⟨n, hn, hz⟩ := isOfFinOrder_iff_pow_eq_one.1 hζ
  let l : IdeleGroup₄ K →* ℂˣ := MonoidHom.mk' (fun x => ζ ^ log (Valued.v (evI v₀ x : FinitePlaceCompletion v₀))) fun x y => by
    rw [map_mul, Units.val_mul, map_mul, log_mul (by simp) (by simp), zpow_add]
  have hl : ∀ x, l x = ζ ^ log (Valued.v (evI v₀ x : FinitePlaceCompletion v₀)) := fun _ => rfl
  obtain ⟨μ, ho, hp, ⟨N, N0, hN⟩, hμ⟩ := clozel_harris_taylor K T (A := ℂˣ) (fun m hm x => by
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ) (Nat.pos_of_ne_zero hm)
      exact ⟨Units.mk0 z (by rintro rfl; exact x.ne_zero (by rw [← hz, zero_pow hm])), Units.ext (by simpa using hz)⟩) l
    (Subgroup.isOpen_mono (H₁ := IdelesUnitOutside₂ ∅) (fun x hx => by
      rw [MonoidHom.mem_ker, hl, mem_idelesUnitOutside₂.1 hx v₀ (by simp)]; simp) (isOpen_idelesUnitOutside _)) hn
    fun x => by rw [hl, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hz, one_zpow]
  have e1 : ∀ v x, evI v (AutomorphicRepresentationsGL.localIdeleEmbedding₂ (K := K) v x) = x := fun v x => Units.ext (AutomorphicRepresentationsGL.ev_update_self v 1 x.val)
  have e2 : ∀ v w x, w ≠ v → evI w (AutomorphicRepresentationsGL.localIdeleEmbedding₂ (K := K) v x) = 1 := fun v w x h => Units.ext (AutomorphicRepresentationsGL.ev_update_ne h 1 x.val)
  have hj : ∀ v ∈ T, ∀ x, μ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v x) = l (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v x) := fun v hv x => hμ _ fun w hw => e2 _ _ _ (by rintro rfl; exact hw hv)
  have hc : Continuous μ := by
    refine continuous_of_continuousAt_one μ (tendsto_const_nhds.congr' ?_)
    filter_upwards [ho.mem_nhds (one_mem _)] with x hx
    rw [map_one]; exact (MonoidHom.mem_ker.1 hx).symm
  refine ⟨⟨μ, hc, hp⟩, isOfFinOrder_iff_pow_eq_one.2 ⟨N, N0, MonoidHom.ext hN⟩, fun x => ?_, fun v hv e x => ?_,
    fun hv x m hx => ?_⟩
  · show μ _ = 1
    rw [hμ _ fun v _ => ideleComponent_infinite_eq_one₂ v x, hl, ideleComponent_infinite_eq_one₂]; simp
  · show μ _ = 1
    rw [hj v hv, hl, e2 _ _ _ e.symm]; simp
  · show μ _ = _
    rw [hj _ hv, hl, e1, val_of_norm x m hx]
theorem dens : Dens := by
  rintro K _ _ S T ϖ a hST hϖ ⟨v₀, h0, ha⟩
  have hn : 0 < (a v₀).natAbs + 1 := Nat.succ_pos _
  have hζ := Complex.isPrimitiveRoot_exp _ hn.ne'
  set n := (a v₀).natAbs + 1
  let ζ : ℂˣ := Units.mk0 _ (hζ.ne_zero hn.ne')
  have hz : IsPrimitiveRoot ζ n := IsPrimitiveRoot.coe_units_iff.1 hζ
  obtain ⟨χ, h1, h2, h3, h4⟩ := exists_hecke_character_prescribed_root_of_unity K T v₀ ζ (hz.isOfFinOrder hn.ne')
  refine ⟨χ, h1, h2, fun v hv x hx => ?_, ?_⟩
  · by_cases e : v = v₀
    · subst e; rw [h4 hv x 0 (by simpa using hx), zpow_zero]
    · exact h3 v hv e x
  · rw [Finset.prod_eq_single_of_mem v₀ h0 fun v hv e => by rw [h3 v (hST hv) e, one_zpow],
      h4 (hST h0) _ (-1) (by simpa using hϖ v₀), ← zpow_mul, Ne, hz.zpow_eq_one_iff_dvd]
    intro hd
    have := Int.natAbs_le_of_dvd_ne_zero hd (by simpa using ha)
    rw [Int.natAbs_natCast, Int.natAbs_mul] at this
    simp [n] at this
end RankinSelbergTheory
