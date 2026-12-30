import Gln.ArtinConjecture.AllFields.PatchedComplexes.Words.Polar
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.PolarMeasureRelations
open ArtinAllFields ArtinAllFields.CyclicPatchedModules ArtinSoluble Iwasawa IsLocalRing MvPowerSeries
variable {p : ℕ} [Fact p.Prime]

local instance cnlZp : CA.IsCNL ℤ_[p] := {}

theorem exists_letter' {O G : Type} [CommRing O] [CA.IsCNL O] [PComplete p O] {t : ℕ} [CommGroup G] [TopologicalSpace G]
    [IsFiniteZpModule p G] [CharP (ResidueField O) p] (φ : Iwasawa (ResidueField O) G →ₗ[ResidueField O] ResidueField O)
    (z : ∀ x ∈ maximalIdeal (Iwasawa (ResidueField O) G) ^ t, φ x = 0) :
    ∃ l : G → O, IsLetter l ∧ ∀ μ, residue O (integ μ l) = φ (mapCoeff G (residue O) μ) := by
  obtain ⟨U, hU⟩ := adicCont_univChar G (maximalIdeal (ResidueField O)) (by simp) t
  rw [← Iwasawa.maximalIdeal_eq] at hU
  obtain ⟨ψ, rfl⟩ : φ ∈ LinearMap.range (Iwasawa.proj (A := ResidueField O) U).toLinearMap.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun x m => z x ((ker_proj U).le.trans (augIdeal_le.2 hU) m)
  choose c hc using fun g => residue_surjective (ψ (.single g 1))
  have h : IsLetter fun g : G => c g := fun _ => ⟨U, fun g u m => by
    simp only [QuotientGroup.mk_mul_of_mem (s := U.toSubgroup) g m, sub_self, zero_mem]⟩
  refine ⟨_, h, fun μ => ?_⟩
  have := h.integ_spec μ 1 U c (by simp)
  rw [pow_one, ← residue_eq_zero_iff, map_sub, sub_eq_zero] at this
  rw [this, LinearMap.dualMap_apply, AlgHom.toLinearMap_apply, proj_mapCoeff]
  induction Iwasawa.proj U μ using Level.induction with
  | single g a => simpa [hc] using (ψ.map_smul (residue O a) (.single (g : G ⧸ U.toSubgroup) 1)).symm
  | add x y a b => rw [map_add, map_add, ← a, ← b, ← map_add, MonoidAlgebra.coeff_add, Finsupp.sum_add_index'] <;> simp [add_mul]

theorem span_trivSqZeroExt_inr_one_sq (k : Type) [Field k] : (Ideal.span {(TrivSqZeroExt.inr 1 : TrivSqZeroExt k k)}) ^ 2 = ⊥ := by
  rw [Ideal.span_singleton_pow, pow_two, TrivSqZeroExt.inr_mul_inr, Ideal.span_singleton_eq_bot]

theorem isAdicComplete_trivSqZeroExt (k : Type) [Field k] :
    IsAdicComplete (Ideal.span {(TrivSqZeroExt.inr 1 : TrivSqZeroExt k k)}) (TrivSqZeroExt k k) := by
  have hn : ∀ n, 2 ≤ n → (Ideal.span {(TrivSqZeroExt.inr 1 : TrivSqZeroExt k k)}) ^ n •
      (⊤ : Submodule (TrivSqZeroExt k k) (TrivSqZeroExt k k)) = ⊥ := fun n hn => by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    exact le_bot_iff.1 ((span_trivSqZeroExt_inr_one_sq k) ▸ Ideal.pow_le_pow_right hn)
  exact
    { haus' := fun x hx => by
        have := hx 2
        rwa [SModEq.sub_mem, sub_zero, hn 2 le_rfl, Submodule.mem_bot] at this
      prec' := fun f hf => ⟨f 2, fun n => by
        by_cases h : n ≤ 2
        · exact hf h
        · have := hf (m := 2) (n := n) (by omega)
          rw [SModEq.sub_mem, hn 2 le_rfl, Submodule.mem_bot, sub_eq_zero] at this
          rw [this]
          exact SModEq.refl _⟩ }

theorem exists_form' {k A : Type} [Field k] [CommRing A] [IsLocalRing A] [Algebra k A] {n t : ℕ}
    (ρ : A →ₐ[k] MvPowerSeries (Fin n) k) (sr : Function.Surjective ρ) (inj : Function.Injective ρ)
    {ζ : A} (hζ : ρ ζ ∉ maximalIdeal (MvPowerSeries (Fin n) k) ^ t) (ψ : A →ₗ[k] k)
    (hψ : ∀ x ∈ maximalIdeal A ^ 2, ψ x = 0) :
    ∃ φ : A →ₗ[k] k, (∀ x ∈ maximalIdeal A ^ (t + 1), φ x = 0) ∧ ∀ x, φ (ζ * x) = ψ x := by
  have mp (t : ℕ) : (maximalIdeal A ^ t).map ρ = maximalIdeal _ ^ t := by
    rw [Ideal.map_pow]; exact congrArg (· ^ t) (map_maximalIdeal_of_surjective ρ.toRingHom sr)
  let π := (Ideal.Quotient.mkₐ k (maximalIdeal A ^ (t + 1))).toLinearMap
  obtain ⟨φ, e⟩ : ψ ∈ LinearMap.range (π ∘ₗ LinearMap.mulLeft k ζ).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro x m
    replace m : ζ * x ∈ _ := Ideal.Quotient.eq_zero_iff_mem.1 m
    have two : ρ x ∈ maximalIdeal (MvPowerSeries (Fin n) k) ^ 2 := by
      have := (mp (t + 1)).le (Ideal.mem_map_of_mem ρ m)
      rw [CyclicPatchedModules.PolarWords.mem_max_pow] at this hζ ⊢
      rw [map_mul, order_mul] at this
      generalize (ρ x).order = a, (ρ ζ).order = b at this hζ ⊢
      cases a <;> cases b <;> first | exact le_top | exact (hζ le_top).elim | (norm_cast at this hζ ⊢; omega)
    obtain ⟨y, hy, e⟩ := (Ideal.mem_map_iff_of_surjective _ sr).1 ((mp 2).ge two)
    rw [inj e] at hy
    exact hψ x hy
  exact ⟨φ ∘ₗ π, fun x m => (congrArg φ (Ideal.Quotient.eq_zero_iff_mem.2 m)).trans φ.map_zero, LinearMap.congr_fun e⟩

theorem exists_polar_letter_padicInt [CharP (ResidueField ℤ_[p]) p] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {r t : ℕ}
    (c : G ≃ₜ* Multiplicative (Fin r → ℤ_[p])) (ζ : Iwasawa ℤ_[p] G)
    (hζ : coords (ResidueField ℤ_[p]) c (mapCoeff G (residue ℤ_[p]) ζ) ∉
      maximalIdeal (MvPowerSeries (Fin r) (ResidueField ℤ_[p])) ^ t)
    (c₀ : ℤ_[p]) (η : G → ZMod p) (add : ∀ x y, η (x * y) = η x + η y) :
    ∃ ℓ : G → ℤ_[p], IsLetter ℓ ∧
      (∀ μ : Iwasawa ℤ_[p] G, mapCoeff G (residue ℤ_[p]) μ ∈ maximalIdeal (Iwasawa (ResidueField ℤ_[p]) G) ^ (t + 1) →
        (p : ℤ_[p]) ∣ integ μ ℓ) ∧
      ∀ x, (p : ℤ_[p]) ∣ conv ζ ℓ x - (c₀ + ((η x).val : ℤ_[p])) := by
  have := isAdicComplete_trivSqZeroExt (ResidueField ℤ_[p])
  have η1 : η 1 = 0 := by
    have h := add 1 1
    rw [mul_one] at h
    exact left_eq_add.1 h
  let e : ZMod p →+* ResidueField ℤ_[p] := ZMod.castHom (dvd_refl p) _
  let χ : G →* TrivSqZeroExt (ResidueField ℤ_[p]) (ResidueField ℤ_[p]) :=
    { toFun := fun g => 1 + TrivSqZeroExt.inr (e (η g))
      map_one' := by simp [η1]
      map_mul' := fun x y => by
        rw [add, map_add]
        ext <;> simp <;> ring }
  obtain ⟨F, hF1, hF2⟩ := exists_ringHom (p := p) (A := ResidueField ℤ_[p]) (G := G)
    (TrivSqZeroExt.inlHom (ResidueField ℤ_[p]) (ResidueField ℤ_[p])) (Ideal.span {TrivSqZeroExt.inr 1}) (by
      have : (p : TrivSqZeroExt (ResidueField ℤ_[p]) (ResidueField ℤ_[p])) = 0 := by ext <;> simp
      rw [this]; exact zero_mem _) χ (fun g => by
      have h1 : χ g - 1 = TrivSqZeroExt.inr (e (η g)) := by simp [χ]
      rw [h1]
      exact Ideal.mem_span_singleton'.2 ⟨TrivSqZeroExt.inl (e (η g)), by rw [TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]⟩)
  let ψ : Iwasawa (ResidueField ℤ_[p]) G →ₗ[ResidueField ℤ_[p]] ResidueField ℤ_[p] :=
    { toFun := fun x => residue ℤ_[p] c₀ * (F x).fst + (F x).snd
      map_add' := fun x y => by simp only [map_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add]; ring
      map_smul' := fun a x => by
        rw [Algebra.smul_def, map_mul, hF1]
        simp [TrivSqZeroExt.snd_mul]
        ring }
  have hE : ∀ x ∈ maximalIdeal (Iwasawa (ResidueField ℤ_[p]) G), (F x).fst = 0 := fun x hx => by
    by_contra hne
    have hy : x - algebraMap (ResidueField ℤ_[p]) _ (F x).fst ∈ maximalIdeal (Iwasawa (ResidueField ℤ_[p]) G) := by
      rw [mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have := (hu.map F).map (TrivSqZeroExt.fstHom (ResidueField ℤ_[p]) (ResidueField ℤ_[p]) (ResidueField ℤ_[p]))
      simp [hF1] at this
    have h2 := sub_mem hx hy
    rw [sub_sub_cancel] at h2
    exact mem_nonunits_iff.1 ((mem_maximalIdeal _).1 h2) ((Ne.isUnit hne).map _)
  have hψ : ∀ x ∈ maximalIdeal (Iwasawa (ResidueField ℤ_[p]) G) ^ 2, ψ x = 0 := fun x hx => by
    rw [sq] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b u v => by rw [map_add, u, v, add_zero])
    show residue ℤ_[p] c₀ * (F (a * b)).fst + (F (a * b)).snd = 0
    rw [map_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, hE a ha, hE b hb]
    simp
  have hζ' : (coords (ResidueField ℤ_[p]) c).toAlgHom (mapCoeff G (residue ℤ_[p]) ζ) ∉
      maximalIdeal (MvPowerSeries (Fin r) (ResidueField ℤ_[p])) ^ t := hζ
  obtain ⟨φ, z, hφ⟩ := exists_form' _ (coords (ResidueField ℤ_[p]) c).surjective (coords (ResidueField ℤ_[p]) c).injective hζ' ψ hψ
  obtain ⟨ℓ, hℓ, hl⟩ := exists_letter' (O := ℤ_[p]) φ z
  refine ⟨ℓ, hℓ, fun μ m => ?_, fun x => ?_⟩
  · have h0 := hl μ
    rw [z _ m, residue_eq_zero_iff, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h0
    exact h0
  · have h0 : residue ℤ_[p] (conv ζ ℓ x) = residue ℤ_[p] (c₀ + ((η x).val : ℤ_[p])) := by
      rw [CyclicPatchedModules.PolarWords.conv_eq hℓ, hl, map_mul, mapCoeff_of, hφ]
      show residue ℤ_[p] c₀ * (F (of _ x)).fst + (F (of _ x)).snd = _
      rw [hF2, map_add, map_natCast]
      simp [χ, e]
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h0
    exact h0

end ArtinAllFieldsProofs.PolarMeasureRelations
