import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Markings
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Hilbert90
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.HodgeTate

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Dyadic
open Filter Topology IntermediateField Forms.Rigidity.MochizukiProPIsomorphism
open Forms.Rigidity (IsFunctionField genus)
open scoped Pointwise

section
variable (k : Type) {F Ω : Type} [Field k] [Field F] [Field Ω] [Algebra k Ω] [Algebra F Ω]

structure IsUnramifiedCharacter {C : Type} [NormedRing C] (β : Gal(Ω/F) → C) : Prop where
  continuous : Continuous β
  map_mul (γ δ : Gal(Ω/F)) : β (γ * δ) = β γ + β δ
  unramified (w : Forms.Rigidity.Place k Ω) (γ : Gal(Ω/F)) : γ • w.ring = w.ring → β γ = 0

variable {k} [IsAlgClosed k] [Algebra k F] [IsScalarTower k F Ω] [IsFunctionField k F]

theorem ramificationIndex_eq_one_of_fixed [IsGalois F Ω] {L : Type} [Field L] [Algebra k L] [Algebra F L]
    [Algebra L Ω] [IsScalarTower k F L] [IsScalarTower F L Ω] [IsFunctionField k L]
    (h : ∀ (w : Forms.Rigidity.Place k Ω) (γ : Gal(Ω/F)), γ • w.ring = w.ring →
      ∀ y, γ (algebraMap L Ω y) = algebraMap L Ω y) (w : Forms.Rigidity.Place k L) :
    w.ramificationIndex (IsScalarTower.toAlgHom k F L) = 1 := by
  have := Forms.Rigidity.IsFunctionField.finiteDimensional k F L
  let N := normalClosure F L Ω
  have := Forms.Rigidity.IsFunctionField.of_finite k F N
  have hN := Forms.Rigidity.isUnramifiedCover_of_fixed (k := k) N fun w γ hγ => by
    suffices N ≤ fixedField (MulAction.stabilizer Gal(Ω/F) w.ring) from fun y hy => this hy ⟨γ, hγ⟩
    refine normalClosure_le_iff.2 ?_
    rintro f _ ⟨y, rfl⟩ ⟨γ, hγ : γ • w.ring = w.ring⟩
    obtain ⟨τ, hτ⟩ : ∃ τ : Gal(Ω/F), τ (algebraMap L Ω y) = f y :=
      ⟨.ofBijective (f.liftNormal Ω) (AlgHom.normal_bijective F Ω Ω _), f.liftNormal_commutes Ω y⟩
    obtain ⟨w', hw'⟩ := w.exists_over (τ⁻¹.toAlgHom.restrictScalars k)
    have : τ⁻¹ • w.ring = w'.ring := Forms.Rigidity.smul_valuationSubring_eq_iff.2 fun x => (hw' x).symm
    show γ (f y) = f y
    simpa [hτ] using congrArg τ (h w' (τ⁻¹ * γ * τ) (by simp [← this, mul_smul, hγ]) y)
  let φ := (IsScalarTower.toAlgHom F L N).restrictScalars k
  obtain ⟨u, rfl⟩ := Forms.Rigidity.Place.comap_surjective φ w
  obtain ⟨t, ht⟩ := (u.comap (IsScalarTower.toAlgHom k F N)).exists_ord_eq_one
  have : u.ord (φ (IsScalarTower.toAlgHom k F L t)) = 1 := by
    refine (congrArg _ (IsScalarTower.algebraMap_apply F L N t).symm).trans <|
      (u.ord_map (IsScalarTower.toAlgHom k F N) t).trans ?_
    rw [ht, Forms.Rigidity.ramificationIndex_eq_card_stabilizer Gal(N/F),
      Subgroup.card_eq_one.2 ((Subgroup.eq_bot_iff_forall _).2 (hN u))]
    rfl
  rw [u.ord_map, (u.comap φ).ord_map, mul_left_comm] at this
  exact_mod_cast Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg _) this

variable (k F Ω) in
theorem exists_dual_characters [Forms.Rigidity.RiemannExistence] [CharZero k] [IsAlgClosure F Ω] (p : ℕ)
    [Fact p.Prime] : ∃ (e : Fin (2 * genus k F) → Gal(Ω/F)) (β : _ → Gal(Ω/F) → ℤ_[p]),
      (∀ i, IsUnramifiedCharacter k (β i)) ∧ ∀ i j, β i (e j) = if i = j then 1 else 0 := by
  obtain ⟨G, ρ, a, b, hρ, hab, ker⟩ := Forms.Rigidity.RiemannExistence.exists_presentation k F Ω
  let ε := (finCongr (two_mul (genus k F))).trans finSumFinEquiv.symm
  choose e he using fun j => hρ (Sum.elim a b j)
  have : TotallyDisconnectedSpace (Multiplicative ℤ_[p]) := inferInstanceAs (TotallyDisconnectedSpace ℤ_[p])
  have proP := Forms.Rigidity.isProPGroup_of_tendsto (p := p) (G := Multiplicative ℤ_[p]) fun x =>
    show Tendsto (fun n => p ^ n • x.toAdd) atTop (𝓝 (0 : ℤ_[p])) by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        ((PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p])).2 dvd_rfl)).mul_const x.toAdd
  have dual (c : _ → ℤ_[p]) : ∃ β, IsUnramifiedCharacter k β ∧ ∀ j, β (e j) = c j := by
    obtain ⟨χ, ha, hb⟩ : ∃ χ : G →ₜ* Multiplicative ℤ_[p], χ ∘ a = (fun i => .ofAdd (c (.inl i))) ∧
        χ ∘ b = fun i => .ofAdd (c (.inr i)) :=
      (Forms.Rigidity.IsProPresentation.of_isSurfacePresentation p hab).exists_lift
        (P := .of (Multiplicative ℤ_[p])) proP <|
          show surfaceWord (G := Multiplicative ℤ_[p]) _ _ ![] = 1 by simp [surfaceWord]
    refine ⟨fun γ => (χ (ρ γ)).toAdd, ⟨continuous_toAdd.comp (map_continuous (χ.comp ρ)), by simp,
      fun w γ h => ?_⟩, ?_⟩
    · simp [show ρ γ = 1 from ker.ge (Subgroup.le_topologicalClosure _ (Subgroup.mem_iSup_of_mem w h))]
    · simp only [he]
      exact Sum.rec (congrFun ha) (congrFun hb)
  choose β hβ apply_eq using fun i => dual fun j => if ε i = j then 1 else 0
  exact ⟨e ∘ ε, β, hβ, by simp [apply_eq]⟩

end

theorem IsUnramifiedCharacter.exists_represents {p : ℕ} [Fact p.Prime] {k F Ω : Type} [NormedField k]
    [IsAlgClosed k] [Field F] [Field Ω] [Algebra k F] [Algebra k Ω] [Algebra F Ω] [IsScalarTower k F Ω]
    [IsFunctionField k F] [IsGalois F Ω] [IsAlgClosed Ω] {β : Gal(Ω/F) → ℤ_[p]}
    (hβ : IsUnramifiedCharacter k β) (R : Forms.Rigidity.MochizukiProPIsomorphism.RootSystem p k) :
    ∃ f, R.Represents f β := by
  suffices ∀ n, ∃ f : F, (∀ v : Forms.Rigidity.Place k F, (p : ℤ) ^ n ∣ v.ord f) ∧
      ∀ γ, ‖R.kummer (algebraMap F Ω f) γ - β γ‖ ≤ (p : ℝ)⁻¹ ^ n by
    choose f dvd near using this
    exact ⟨f, dvd, near⟩
  intro n
  obtain ⟨y, y0, eigen⟩ : ∃ y : Ω, y ≠ 0 ∧ ∀ γ, γ • y = R.pow n (β γ) • y := by
    obtain ⟨b, b0, hb⟩ := Forms.Rigidity.exists_coboundary (fun γ => algebraMap k Ω (R.pow n (β γ)))
      (fun γ δ => by rw [hβ.map_mul, R.pow_add, ← γ.smul_def, smul_algebraMap, RingHom.map_mul, mul_comm]) <|
      (((isLocallyConstant_toZModPow n).comp_continuous hβ.continuous).eventually_eq 1).mono fun γ hγ => by
        simp [R.pow_eq_iff.2 hγ, show β 1 = 0 by simpa using hβ.map_mul 1 1]
    refine ⟨b⁻¹, inv_ne_zero b0, fun γ => (map_inv₀ γ b).trans (inv_eq_of_mul_eq_one_right ?_)⟩
    rw [Algebra.smul_def, ← mul_assoc, hb, mul_inv_cancel₀ b0]
  obtain ⟨f, hf⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) (y ^ p ^ n)).2 fun γ => by
    rw [← γ.smul_def, smul_pow', eigen, smul_pow, R.pow_pow, one_smul]
  refine ⟨f, fun v => ?_, fun γ => toZModPow_eq_iff.1 (R.toZModPow_kummer (by simp [hf, y0]) hf.symm (eigen γ))⟩
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := F) y)
  have := Forms.Rigidity.IsFunctionField.of_finite k F F⟮y⟯
  let φ := IsScalarTower.toAlgHom k F F⟮y⟯
  obtain ⟨w, rfl⟩ := Forms.Rigidity.Place.comap_surjective φ v
  have one : w.ramificationIndex φ = 1 := ramificationIndex_eq_one_of_fixed (Ω := Ω) (fun w γ hγ x =>
    (forall_mem_adjoin_smul_eq_self_iff F γ).2 (by simpa [hβ.unramified w γ hγ] using eigen γ) x.1 x.2) w
  have e := w.ord_map φ f
  rw [one, show φ f = AdjoinSimple.gen F y ^ p ^ n from Subtype.ext hf] at e
  exact ⟨w.ord (AdjoinSimple.gen F y), by simpa using e.symm⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Dyadic
