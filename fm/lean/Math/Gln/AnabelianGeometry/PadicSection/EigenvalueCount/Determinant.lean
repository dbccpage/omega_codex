import Gln.AnabelianGeometry.PadicSection.Basic.Sections
import Gln.AnabelianGeometry.PadicSection.EigenvalueCount.Statements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Count
open SectionsAndComplements.FunctionField₂ Filter Topology Curve
open scoped Pointwise

variable {p l : ℕ} [hp : Fact p.Prime] [hl : Fact l.Prime]

section Characters
variable {k G : Type} [Field k] [Group G] [TopologicalSpace G] {ζ : k}

theorem exists_powerResidueCharacter (h₁ : l ≡ 1 [MOD p]) (h₂ : ¬ l ≡ 1 [MOD p ^ 2])
    (hζ : IsPrimitiveRoot ζ p) :
    ∃ ψ : (ZMod l)ˣ →* k, (∀ c, ψ c ^ p = 1) ∧ ∀ c, c ^ p = 1 → ψ c = 1 → c = 1 := by
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' hl.out.one_le] at h₁ h₂
  obtain ⟨e, he⟩ := h₁
  have hpe : p.Coprime e :=
    hp.out.coprime_iff_not_dvd.2 fun h => h₂ (by rw [he, sq]; exact mul_dvd_mul_left p h)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod l)ˣ)
  have ho : orderOf g = p * e := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units, he]
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (ZMod l)ˣ →* k, ψ g = ζ := by
    lift ζ to kˣ using hζ.isUnit hp.out.ne_zero
    have h : orderOf ζ ∣ orderOf g := by rw [ho, ← orderOf_units, ← hζ.eq_orderOf]; simp
    exact ⟨(Units.coeHom k).comp (monoidHomOfForallMemZpowers hg h), by simp⟩
  have hpow (c) : ∃ j : ℕ, g ^ j = c := mem_powers_iff_mem_zpowers.2 (hg c)
  refine ⟨ψ, fun c => ?_, fun c hc hψc => ?_⟩ <;> obtain ⟨j, rfl⟩ := hpow c
  · rw [map_pow, hψ, pow_right_comm, hζ.pow_eq_one, one_pow]
  · rw [map_pow, hψ, hζ.pow_eq_one_iff_dvd] at hψc
    rw [← pow_mul', ← orderOf_dvd_iff_pow_eq_one, ho, Nat.mul_dvd_mul_iff_left hp.out.pos] at hc
    exact orderOf_dvd_iff_pow_eq_one.1 (ho ▸ hpe.mul_dvd_of_dvd_of_dvd hψc hc)

theorem norm_character_le_one [CompactSpace G] {d : G →* ℚ_[l]} (hd : Continuous d) (g : G) :
    ‖d g‖ ≤ 1 := by
  obtain ⟨C, hC⟩ := (isCompact_range hd.norm).bddAbove
  by_contra! h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C h
  exact hn.not_ge (hC ⟨g ^ n, by simp⟩)

theorem exists_powerResidueCharacter_comp [CompactSpace G] (h₁ : l ≡ 1 [MOD p])
    (h₂ : ¬ l ≡ 1 [MOD p ^ 2]) (hζ : IsPrimitiveRoot ζ p) {d : G →* ℚ_[l]} (hd : Continuous d) :
    ∃ χ : G →* k, (∀ᶠ g in 𝓝 1, χ g = 1) ∧ (∀ g, χ g ^ p = 1) ∧ (∀ g h, d g = d h → χ g = χ h) ∧
      ∀ g, IsPrimitiveRoot (d g) p → χ g ≠ 1 := by
  obtain ⟨ψ, hψp, hψ⟩ := exists_powerResidueCharacter h₁ h₂ hζ
  obtain ⟨e, he⟩ : ∃ e : G →* ℤ_[l], ∀ g, d g = e g :=
    ⟨d.codRestrict (PadicInt.subring l) (norm_character_le_one hd), fun _ => rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : G →* (ZMod l)ˣ, ∀ g, r g = PadicInt.toZMod (e g) :=
    ⟨(PadicInt.toZMod.toMonoidHom.comp e).toHomUnits, fun _ => rfl⟩
  refine ⟨ψ.comp r, ?_, fun g => hψp _, fun g h hgh => congrArg ψ (Units.ext ?_), fun g hg h => ?_⟩
  · filter_upwards [Metric.tendsto_nhds.1 (hd.tendsto 1) 1 one_pos] with g hg
    rw [map_one, dist_eq_norm, he] at hg
    have h : e g - 1 ∈ RingHom.ker (PadicInt.toZMod (p := l)) := by
      rw [PadicInt.ker_toZMod]
      exact PadicInt.mem_nonunits.2 hg
    rw [RingHom.sub_mem_ker_iff, map_one, ← hr, Units.val_eq_one] at h
    simp [h]
  · rw [hr, hr, PadicInt.ext (x := e g) (y := e h) (by rwa [← he, ← he])]
  · have hg' : IsPrimitiveRoot (e g) p :=
      .of_map_of_injective (f := PadicInt.Coe.ringHom) (by rwa [he] at hg) Subtype.val_injective
    have h1 : r g = 1 := hψ _ (Units.ext (by
      rw [Units.val_pow_eq_pow_val, hr, ← map_pow, hg'.pow_eq_one, map_one, Units.val_one])) h
    have h0 : (p : ZMod l) = 0 := by
      simpa [← hr, h1] using congrArg PadicInt.toZMod (hg'.geom_sum_eq_zero hp.out.one_lt)
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hl.out.not_dvd_one ((h₁.dvd_iff h0).1 dvd_rfl)

theorem exists_determinant_character {r : ℕ} {ρ : G →* Matrix (Fin r) (Fin r) ℚ_[l]}
    (hρ : Continuous ρ) {W : Submodule ℚ_[l] (Fin r → ℚ_[l])}
    (hW : ∀ g, ∀ w ∈ W, (ρ g).mulVec w ∈ W) :
    ∃ d : G →* ℚ_[l], Continuous d ∧
      ∀ g (c : ℚ_[l]), ρ g = c • 1 → d g = c ^ Module.finrank ℚ_[l] W := by
  let ρW : G →* Module.End ℚ_[l] W :=
    { toFun g := (ρ g).mulVecLin.restrict (hW g)
      map_one' := by ext; simp
      map_mul' g h := LinearMap.ext fun w => Subtype.ext (by
        change (ρ (g * h)).mulVec w.1 = (ρ g).mulVec ((ρ h).mulVec w.1)
        simp) }
  refine ⟨LinearMap.det.comp ρW, ?_, fun g c h => ?_⟩
  · let b := Module.finBasis ℚ_[l] W
    refine (Continuous.matrix_det (continuous_matrix fun i j => ?_)).congr
      fun g => LinearMap.det_toMatrix b (ρW g)
    simp only [LinearMap.toMatrix_apply]
    exact (b.coord i).continuous_of_finiteDimensional.comp
      ((hρ.matrix_mulVec continuous_const).subtype_mk _)
  · have : ρW g = c • 1 := by ext; simp [ρW, h]
    simp [this]

end Characters

variable {X : Curve p} {S K : X.Cover} {z : ValuationSubring X.Ω}

theorem exists_eigenfunction {G : Subgroup X.Galois} {χ : G →* X.k} (hχ : ∀ᶠ σ in 𝓝 1, χ σ = 1) :
    ∃ u : X.Ω, u ≠ 0 ∧ ∀ σ : G, σ.1 u = algebraMap X.k X.Ω (χ σ) * u := by
  obtain ⟨U, hU, hUχ⟩ := (mem_nhds_subtype _ _ _).1 hχ
  obtain ⟨E, _, _, hE⟩ := (krullTopology_mem_nhds_one_iff_of_normal X.F X.Ω U).1 hU
  let r := (AlgEquiv.restrictNormalHom (F := X.F) (K₁ := X.Ω) E).comp G.subtype
  let ψ : G ⧸ r.ker →* X.k := QuotientGroup.lift _ χ fun σ hσ =>
    hUχ (hE (by rwa [SetLike.mem_coe, ← IntermediateField.restrictNormalHom_ker]))
  let ι (q : G ⧸ r.ker) : E →* X.Ω := (E.val.comp (QuotientGroup.kerLift r q).toAlgHom).toMonoidHom
  have hι (σ : G) (x : E) : ι σ x = σ.1 x := AlgEquiv.restrictNormalHom_apply E σ.1 x
  have hinj : Function.Injective ι := fun q q' h =>
    QuotientGroup.kerLift_injective r (AlgEquiv.ext fun x => Subtype.ext (DFunLike.congr_fun h x))
  have := Fintype.ofInjective _ (QuotientGroup.kerLift_injective r)
  obtain ⟨x, hx⟩ : ∃ x, ∑ q, algebraMap X.k X.Ω (ψ q⁻¹) * ι q x ≠ 0 := by
    by_contra! h
    simpa using Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom E X.Ω).comp ι hinj)
      (fun q => algebraMap X.k X.Ω (ψ q⁻¹)) (funext fun x => by rw [Finset.sum_apply]; exact h x) 1
  refine ⟨_, hx, fun σ => ?_⟩
  rw [map_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (σ : G ⧸ r.ker)) _ _ fun q => ?_
  obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective q
  change σ.1 (algebraMap _ _ (χ τ⁻¹) * _) = _ * (algebraMap _ _ (χ (σ * τ)⁻¹) * ι ↑(σ * τ) x)
  rw [hι, hι, map_mul, apply_algebraMap, ← mul_assoc, ← map_mul, mul_comm (χ σ), ← map_mul]
  simp

theorem exists_hasDivisorMod_zpow {f : X.Ω} {D : Set (ValuationSubring X.Ω)} {m : ℤ}
    (hm : ¬ (p : ℤ) ∣ m) (hD : ∀ w ∈ D, ∃ j, X.HasOrder w f (p * j + m))
    (hD' : ∀ w, IsPlace X.k w → w ∉ D → ∃ j, X.HasOrder w f (p * j)) :
    ∃ a : ℤ, X.HasDivisorMod p (f ^ a) D := by
  obtain ⟨b, a, hab⟩ := (Nat.prime_iff_prime_int.1 hp.out).coprime_iff_not_dvd.2 hm
  refine ⟨a, fun w hw => ?_⟩
  by_cases h : w ∈ D
  · obtain ⟨j, hj⟩ := hD w h
    exact ⟨_, hj.zpow a, fun _ => ⟨a * j - b, by linear_combination hab⟩, absurd h⟩
  · obtain ⟨j, hj⟩ := hD' w hw h
    exact ⟨_, hj.zpow a, (absurd · h), fun _ => ⟨a * j, by ring⟩⟩

theorem killsChernClass_of_kummer (hS : X.IsSection S) (hz : X.IsRational ⊥ z)
    (hK : K ≤ X.geometric) (hpK : ¬ p ∣ Module.finrank X.F K) {u : X.Ω} (hu0 : u ≠ 0)
    (hu : u ^ p ∈ S ⊔ K)
    (hunr : ∀ w (σ : X.Galois), IsPlace X.k w → w ∉ X.fibre ⊥ z → Inertial w σ → σ u = u)
    (hram : ∃ σ : X.Galois, Inertial z σ ∧ σ u ≠ u)
    (hconj : ∀ τ ∈ K.fixingSubgroup, ∀ σ : X.Galois, Inertial z σ → σ (τ⁻¹ u / u) = τ⁻¹ u / u) :
    X.KillsChernClass p S z := by
  have : FiniteDimensional X.F K :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero fun h => hpK (h ▸ dvd_zero p))
  have hU : u ^ p ∈ X.universalCover := hS.sup ▸ sup_le_sup_left hK S hu
  obtain ⟨m, hm⟩ := exists_hasOrder hz.isPlace hU (pow_ne_zero p hu0)
  suffices ∃ a : ℤ, X.HasDivisorMod p ((u ^ p) ^ a) (X.fibre ⊥ z) from this.elim fun a =>
    hS.killsChernClass_of_coprime hK (hp.out.coprime_iff_not_dvd.2 hpK).symm (zpow_mem hu a)
  refine exists_hasDivisorMod_zpow (m := m) ?_ (fun w hw => ?_) fun w hw hwz => ?_
  · rintro ⟨j, rfl⟩
    obtain ⟨σ, hσ, hσu⟩ := hram
    exact hσu ((hm.of_pow hp.out.ne_zero).apply_eq hz.isPlace hσ hp.out.ne_zero
      (mem_universalCover_iff.1 hU z σ hz.isPlace hσ))
  · rw [← hz.isGaloisFixed.fibre_eq] at hw
    obtain ⟨τ, hτ, rfl⟩ := mem_fibre_iff_smul.1 (fibre_anti (hK.trans le_sup_right) z hw)
    obtain ⟨j, hj⟩ := exists_hasOrder_of_inertial hz.isPlace (by simpa using hu0) (hconj τ hτ)
    have h := (hasOrder_smul_iff τ).2 ((hj.pow p).mul hm hz.isPlace)
    rw [← mul_pow, div_mul_cancel₀ _ hu0] at h
    exact ⟨j, by simpa using h⟩
  · exact (exists_hasOrder_of_inertial hw hu0 fun σ => hunr w σ hw hwz).imp fun j hj => hj.pow p

variable (X) in
theorem chernClassObstructs : ChernClassObstructs X := by
  rintro l _ S K z R h₁ h₂ ⟨ζ, hζ⟩ hS hz hK hpK hkill W hW
  by_contra hpW
  have : CompactSpace (S ⊔ K).fixingSubgroup :=
    isCompact_iff_compactSpace.1 (InfiniteGalois.fixingSubgroup_isClosed _).isCompact
  obtain ⟨d, hd, hdc⟩ := exists_determinant_character (ρ := alongSection R S)
    (R.continuous.comp (continuous_subtype_val.subtype_mk _)) hW
  obtain ⟨χ, hχ, hχp, hχd, hχ1⟩ := exists_powerResidueCharacter_comp h₁ h₂ hζ hd
  obtain ⟨u, hu0, hu⟩ := exists_eigenfunction hχ
  have hI := le_universalCover_iff.1 (hS.sup ▸ sup_le_sup_left hK S)
  have hχρ {σ τ} {c : ℚ_[l]} (hσ : alongSection R S σ = c • 1) (hτ : alongSection R S τ = c • 1) :
      χ σ = χ τ := hχd σ τ ((hdc σ c hσ).trans (hdc τ c hτ).symm)
  refine hkill (killsChernClass_of_kummer hS hz hK hpK hu0 (mem_iff_forall_fixed.2 fun σ hσ => ?_)
    (fun w σ hw hwz hσ => ?_) ?_ fun τ hτ σ hσ => ?_)
  · rw [map_pow, hu ⟨σ, hσ⟩, mul_pow, ← map_pow, hχp, map_one, one_mul]
  · have h : alongSection R S ⟨σ, hI w σ hw hσ⟩ = 1 := R.unramified w _ hw hwz hσ
    rw [hu ⟨σ, hI w σ hw hσ⟩, hχρ (τ := 1) (c := 1) (by rw [h, one_smul]) (by simp)]
    simp
  · obtain ⟨σ, c, hσ, hc, hσc⟩ := R.primitive
    have hG := hI z σ hz.isPlace hσ
    refine ⟨σ, hσ, fun h => hχ1 ⟨σ, hG⟩ ?_ ?_⟩
    · rw [hdc ⟨σ, hG⟩ c hσc]
      exact hc.pow_of_coprime _ (hp.out.coprime_iff_not_dvd.2 hpW).symm
    · simpa [hu ⟨σ, hG⟩, hu0] using h
  · have hG := hI z σ hz.isPlace hσ
    have hG' := hI _ _ ((isPlace_smul_iff τ).2 hz.isPlace) (inertial_conj hσ τ)
    have hσK := (mem_fixingSubgroup_sup.1 hG).2
    obtain ⟨c, -, hc⟩ := R.scalar ⟨σ, hσK⟩ hσ
    have hc' : R.ρ (⟨τ, hτ⟩ * ⟨σ, hσK⟩ * ⟨τ, hτ⟩⁻¹) = c • 1 := by
      rw [map_mul, map_mul, hc, mul_smul_comm, mul_one, smul_mul_assoc, ← map_mul, mul_inv_cancel,
        map_one]
    have h : σ (τ⁻¹ u) = algebraMap X.k X.Ω (χ ⟨σ, hG⟩) * τ⁻¹ u := τ.injective (by
      simpa [hχρ (σ := ⟨_, hG'⟩) (τ := ⟨σ, hG⟩) hc' hc] using hu ⟨_, hG'⟩)
    rw [map_div₀, h, hu ⟨σ, hG⟩, mul_div_mul_left _ _ (((Group.isUnit _).map χ).map _).ne_zero]

end MainClauses.AnabelianReciprocity.PadicSection.Count
