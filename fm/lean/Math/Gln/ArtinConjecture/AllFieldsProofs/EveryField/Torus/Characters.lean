import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Torus.FreeQuotient
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.DiscIdentityTheorem
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.PrincipalUnitPowers
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 400000
namespace ArtinAllFieldsProofs.TorusCharacters
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Vec (CoefficientExtension₂.U)
open ArtinSoluble.L.Blk (weilToGalois recip weil deg)
open ArtinAllFields.EF
open ArtinAllFields.EF.MC (unitLog₂ fixingCyclotomicCharacter)
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {𝒯 : Companions₂.Torus K}

theorem exists_lift {H : Type} [CommGroup H] (δ : K.fixingSubgroup →* H)
    (k : ∀ g, (∀ l : K.fixingSubgroup →ₜ* Multiplicative ℤ_[p], l g = 1) → δ g = 1) :
    ∃ η : 𝒯.G →* H, ∀ g, η (𝒯.π g) = δ g :=
  ⟨𝒯.π.toMonoidHom.liftOfSurjective 𝒯.onto ⟨δ, fun g h => k g (𝒯.ker g h)⟩,
    fun g => MonoidHom.liftOfRightInverse_comp_apply 𝒯.π.toMonoidHom _ _ ⟨δ, _⟩ g⟩

theorem exists_liftₜ {H : Type} [CommGroup H] [TopologicalSpace H] (δ : K.fixingSubgroup →ₜ* H)
    (k : ∀ g, (∀ l : K.fixingSubgroup →ₜ* Multiplicative ℤ_[p], l g = 1) → δ g = 1) :
    ∃ η : 𝒯.G →ₜ* H, ∀ g, η (𝒯.π g) = δ g := by
  obtain ⟨η, hη⟩ := exists_lift (𝒯 := 𝒯) δ.toMonoidHom k
  have q : IsQuotientMap 𝒯.π := 𝒯.π.continuous.isClosedMap.isQuotientMap 𝒯.π.continuous 𝒯.onto
  exact ⟨⟨η, q.continuous_iff.2 (δ.continuous.congr fun g => (hη g).symm)⟩, hη⟩

theorem pi_unit (u : Kˣ) : 𝒯.S.π u = 𝒯.π (art K u) := by rw [𝒯.π_eq, ArtinSoluble.L.onUnits_eq _ (artin_eq_mk_art u)]

theorem ℓ_unit {z : Kˣ} (h : ‖(z : K)‖ = 1) : (𝒯.E.ℓ (𝒯.S.π z)).toAdd = Vec.logNorm (z : K) := by
  rw [pi_unit, ← 𝒯.ℓ_eq, 𝒯.d_π, ulog_cycK_eq_logNorm_of_norm_eq_one h (artin_eq_mk_art z)]

theorem isLocal : Blk.IsLocal 𝒯.E (onUnits 𝒯.π) :=
  ⟨1, fun u h => ⟨by rw [𝒯.top]; trivial, by rw [one_smul, ← 𝒯.π_eq, ℓ_unit (Pow.norm_of_sub_one h)]; rfl⟩⟩

theorem exists_dir : ∃ κ : Chars 𝒯.G ℂ_[p], (∀ g, (κ g).1 ∈ ArtinSoluble.C.Rec.CompletedUnramifiedIntegers p K) ∧ ¬ IsOfFinOrder κ ∧
    ∀ u : Kˣ, ‖(u : K)‖ = 1 → κ (𝒯.S.π u) = 1 := by
  have := Vec.CoefficientExtension₂.zpFinite p K
  obtain ⟨φ, -, -, hunit, ⟨s, hs⟩, -⟩ := exists_model (K := K)
  obtain ⟨l, hl⟩ := exists_liftₜ (𝒯 := 𝒯) ((ContinuousMonoidHom.fst _ _).comp φ) fun g h => h _
  obtain ⟨u, hu⟩ := Vec.CoefficientExtension₂.lift (K := K) (x := 1 + p) (by
    rw [add_sub_cancel_left, ← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']; exact Padic.norm_p_lt_one)
  obtain ⟨z, hz⟩ := IsFiniteZpModule.exists_zpow (p := p) u
  let i : K →ₐ[ℚ_[p]] ℂ_[p] := (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]).comp K.val
  have ni (x : K) : ‖i x‖ = ‖x‖ := norm_algebraMap' ℂ_[p] (x : PadicAlgCl p)
  let j : Kˣ →ₜ* ℂ_[p]ˣ := ⟨Units.map i.toRingHom.toMonoidHom, Continuous.units_map _ i.toLinearMap.continuous_of_finiteDimensional⟩
  let κ : Chars 𝒯.G ℂ_[p] := j.comp ((Vec.CoefficientExtension₂.incl K).comp (z.comp l))
  refine ⟨κ, fun g => ⟨Subring.le_topologicalClosure _ (Subring.subset_closure (.inl ⟨i, _, rfl⟩)), ?_⟩, fun h => ?_, fun w hw => ?_⟩
  · show ‖i ((z (l g)).1 : K)‖ ≤ 1
    rw [ni, Pow.norm_of_sub_one (z (l g)).2]
  · obtain ⟨n, hn, e⟩ := h.exists_pow_eq_one
    have pw : ∀ n, (κ ^ n) (𝒯.π s) = κ (𝒯.π s) ^ n := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ, pow_succ, ← ih]; rfl
    have k : κ (𝒯.π s) ^ n = 1 := by rw [← pw, e]; rfl
    have v : κ (𝒯.π s) = j (Vec.CoefficientExtension₂.incl K (z (.ofAdd 1))) := congrArg (fun x => j (Vec.CoefficientExtension₂.incl K (z x))) ((hl s).trans hs)
    have k : i (1 + p) ^ n = 1 := by
      rw [v, hz] at k
      rw [← hu]
      exact (Units.val_pow_eq_pow_val _ n).symm.trans (congrArg Units.val k)
    rw [← map_pow, ← map_one i] at k
    have := i.toRingHom.injective k
    rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_pow, Nat.cast_inj, Nat.pow_eq_one] at this
    have := (Fact.out : p.Prime).pos; omega
  · have e : l (𝒯.S.π w) = 1 := by rw [pi_unit, hl]; exact (hunit w _ (artin_eq_mk_art w) hw).1
    show j ((Vec.CoefficientExtension₂.incl K) (z (l (𝒯.S.π w)))) = 1
    rw [e, map_one, map_one, map_one]

theorem norm_tors (odd : p ≠ 2) {u : Kˣ} (h : ‖(u : K) - 1‖ < 1) (f : IsOfFinOrder u) :
    Algebra.norm ℚ_[p] (u : K) = 1 := by
  have n : ‖Algebra.norm ℚ_[p] (u : K) - 1‖ < 1 := Blk.BlockVolumeForm.norm_algebraNorm_sub_one_lt_of_mem_prin h
  have o : IsOfFinOrder (Algebra.norm ℚ_[p] (u : K)) :=
    ((Algebra.norm ℚ_[p]).comp (Units.coeHom K)).isOfFinOrder f
  rw [← norm_sub_eq_zero_iff, ← Blk.StrictBoundaryNorm.norm_padicLog odd n, norm_eq_zero, (HasLog.of_lt p n).padicLog_eq_zero_iff]
  exact o

theorem artin_congr {H : Type} [CommGroup H] (δ : K.fixingSubgroup →* H) (V : Subgroup H) (o : IsOpen (δ ⁻¹' (V : Set H)))
    {u : Kˣ} {s t : K.fixingSubgroup} (hs : artin K u = QuotientGroup.mk s) (ht : artin K u = QuotientGroup.mk t) :
    (δ s)⁻¹ * δ t ∈ V := by
  let D := (QuotientGroup.mk' V).comp δ
  let _ : TopologicalSpace D.range := ⊥
  have : DiscreteTopology D.range := ⟨rfl⟩
  have ok : IsOpen (D.ker : Set K.fixingSubgroup) := by
    convert o using 1; ext s; simp [D]
  have cD : Continuous D.rangeRestrict := continuous_of_continuousAt_one D.rangeRestrict (continuousAt_const.congr
    (Filter.mem_of_superset (ok.mem_nhds (one_mem _)) fun s h => Subtype.ext (show ((1 : D.range) : H ⧸ V) = D s from h.symm)))
  let D' : K.fixingSubgroup →ₜ* D.range := ⟨D.rangeRestrict, cD⟩
  exact QuotientGroup.eq.1 (congrArg Subtype.val ((ArtinSoluble.L.onUnits_eq D' hs).symm.trans (ArtinSoluble.L.onUnits_eq D' ht)))

theorem exists_desc {Λ : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] (odd : p ≠ 2) (δ : K.fixingSubgroup →* Λ) (c : IsCont Λ δ)
    (one : ∀ g, δ g - 1 ∈ maximalIdeal Λ) {k : ℤ}
    (wt : ∀ s : weil K, deg s.1 = 0 → δ (weilToGalois s) = ArtinAllFields.padicIntHom p Λ ↑(fixingCyclotomicCharacter (weilToGalois s) ^ k)) :
    ∃ η : 𝒯.G →* Λˣ, ∀ g, η (𝒯.π g) = δ g := by
  let D := δ.toHomUnits
  have pm : (p : Λ) ∈ maximalIdeal Λ := by
    have := (PComplete.out (p := p) (A := Λ))
    have le := IsAdicComplete.le_jacobson_bot (Ideal.span {(p : Λ)})
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top] at le
    exact le (Ideal.mem_span_singleton_self _)
  let V (n : ℕ) : Subgroup Λˣ := (Units.map (Ideal.Quotient.mk (maximalIdeal Λ ^ n)).toMonoidHom).ker
  have hV {n : ℕ} {x : Λˣ} : x ∈ V n ↔ (x : Λ) - 1 ∈ maximalIdeal Λ ^ n := by
    rw [MonoidHom.mem_ker, ← Units.val_inj]
    show Ideal.Quotient.mk (maximalIdeal Λ ^ n) (x : Λ) = 1 ↔ _
    rw [← map_one (Ideal.Quotient.mk (maximalIdeal Λ ^ n))]; exact Ideal.Quotient.eq
  have pw (g) (n : ℕ) : (δ g) ^ p ^ n - 1 ∈ maximalIdeal Λ ^ (n + 1) := by
    induction n with
    | zero => simpa using one g
    | succ n ih =>
      rw [pow_succ p, pow_mul, ← geom_sum_mul, pow_succ' (maximalIdeal Λ)]
      refine Ideal.mul_mem_mul ?_ ih
      have e : Ideal.Quotient.mk (maximalIdeal Λ) (δ g ^ p ^ n) = 1 := by
        rw [← map_one (Ideal.Quotient.mk (maximalIdeal Λ)), Ideal.Quotient.eq]
        exact Ideal.pow_le_self (Nat.succ_ne_zero n) ih
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
      simpa [e] using Ideal.Quotient.eq_zero_iff_mem.2 pm
  have kill (g) (hg : ∀ l : K.fixingSubgroup →ₜ* Multiplicative ℤ_[p], l g = 1) : D g = 1 := by
    refine Units.ext (sub_eq_zero.1 ?_)
    have inf : (D g : Λ) - 1 ∈ ⨅ n : ℕ, maximalIdeal Λ ^ n := by
      refine Ideal.mem_iInf.2 fun n => Ideal.pow_le_pow_right n.le_succ (hV.1 ?_)
      have op : IsOpen (D ⁻¹' (V (n + 1) : Set Λˣ)) := by
        refine Subgroup.isOpen_of_mem_nhds ((V (n + 1)).comap D) (g := 1) ?_
        obtain ⟨N, -, -, h⟩ := c
        filter_upwards [h (n + 1) 1] with s hs
        refine hV.2 ?_
        rw [map_one, IsLocalRing.ringJacobson_eq_maximalIdeal] at hs
        exact (Submodule.smul_le.2 fun a ha b _ => Ideal.mul_mem_right b _ ha) hs
      refine mem_of_tors D (V (n + 1)) op ?_ ?_ hg
      · exact fun g => ⟨n, hV.2 (by simpa [D] using pw g n)⟩
      · intro u h f
        obtain ⟨w, hw⟩ := Blk.recip_surjective u
        have e : artin K u = QuotientGroup.mk (weilToGalois w) := (Blk.recip_eq_iff w u).1 hw
        have h1 := Pow.norm_of_sub_one h
        have d0 : deg w.1 = 0 := by
          have := Blk.norm_recip w
          rw [hw, h1, one_pow, eq_comm, zpow_eq_one_iff_right₀ p.cast_nonneg (Nat.cast_ne_one.2 (Fact.out : p.Prime).ne_one), neg_eq_zero] at this
          exact this
        have c1 : fixingCyclotomicCharacter (weilToGalois w) = 1 := Units.ext (PadicInt.ext ((cyc_unit h1 e).trans (norm_tors odd h f)))
        have mw : D (weilToGalois w) ∈ V (n + 1) := by
          refine hV.2 ?_
          rw [show (D (weilToGalois w) : Λ) = δ (weilToGalois w) from rfl, wt w d0, c1, one_zpow, Units.val_one, map_one, sub_self]; exact zero_mem _
        exact (Subgroup.mul_mem_cancel_left _ ((V (n + 1)).inv_mem mw)).1 (artin_congr D _ op e (artin_eq_mk_art u))
    rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal Λ).ne_top, Ideal.mem_bot] at inf
  obtain ⟨η, hη⟩ := exists_lift (𝒯 := 𝒯) D kill
  exact ⟨η, fun g => congrArg Units.val (hη g)⟩

theorem exists_chr {C : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] (δ : K.fixingSubgroup →ₜ* Cˣ)
    (one : ∀ g, ‖(δ g : C) - 1‖ < 1) (tors : ∀ u : Kˣ, ‖(u : K) - 1‖ < 1 → IsOfFinOrder u → δ (art K u) = 1) :
    ∃ χ : Chars 𝒯.G C, ∀ g, χ (𝒯.π g) = δ g := by
  refine exists_liftₜ δ fun g hg => Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε e => ?_)))
  have l : min ε 2⁻¹ < (1 : ℝ) := (min_le_right _ _).trans_lt (by norm_num)
  have e0 : 0 < min ε 2⁻¹ := lt_min e (by norm_num)
  refine le_trans ?_ (min_le_left ε 2⁻¹)
  refine Pow.mem_nearOne.1 (mem_of_tors δ.toMonoidHom (Pow.nearOne C e0.le l) ?_ (fun s => ?_) (fun u h f => ?_) hg)
  · refine Subgroup.isOpen_of_mem_nhds ((Pow.nearOne C e0.le l).comap δ.toMonoidHom) (g := 1) ?_
    have c : Continuous fun s => ‖(δ s : C) - 1‖ := ((Units.continuous_val.comp δ.continuous).sub continuous_const).norm
    exact (c.tendsto 1).eventually_le_const (by simpa using e0)
  · obtain ⟨k, hk⟩ := (Pow.eventually_pow (p := p) C (one s) e0).exists
    exact ⟨k, by simpa using hk _ le_rfl⟩
  · simp [tors u h f, e0.le]

end ArtinAllFieldsProofs.TorusCharacters
