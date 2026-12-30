import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Statement
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.GrunwaldWang.PrincipalIdeles
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain ClassFieldsTheory.I
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GrunwaldWangTheorem
variable {F : Type} [Field F] [NumberField F]

theorem ev_dvd {p : ℕ} (hp : 0 < p) {v : HeightOneSpectrum (𝓞 F)} {f : Fˣ} (h : HasPowerValuation p v (f : F)) : (p : ℤ) ∣ og v f := by
  obtain ⟨w, hw⟩ := h
  have e : Valued.v (algebraMap F (v.adicCompletion F) (f : F)) = v.valuation F (f : F) :=
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (f : F)
  rw [e, valuation_eq_exp_neg_orderAtPlace] at hw
  have w0 : Valued.v w ≠ 0 := fun e => by
    rw [e, zero_pow hp.ne'] at hw; exact WithZero.exp_ne_zero hw
  rw [← WithZero.exp_log w0, ← WithZero.exp_nsmul] at hw
  have := WithZero.exp_injective hw
  exact ⟨-WithZero.log (Valued.v w), by simp only [nsmul_eq_mul] at this; linarith⟩

theorem sel (p : ℕ) (hp : 0 < p) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ S₁ : Set (HeightOneSpectrum (𝓞 F)), S₁.Finite ∧ (S : Set (HeightOneSpectrum (𝓞 F))) ⊆ S₁ ∧
      ∀ f : Fˣ, (∀ v ∉ S, HasPowerValuation p v (f : F)) → ∃ u ∈ S₁.unit F, ∃ g : Fˣ, f = u * g ^ p := by
  obtain ⟨T₀, hT₀, big⟩ := exists_big F
  refine ⟨(S : Set (HeightOneSpectrum (𝓞 F))) ∪ T₀, S.finite_toSet.union hT₀, Set.subset_union_left,
    fun f hf => ?_⟩
  have big' := big.mono (Set.subset_union_right (s := (S : Set (HeightOneSpectrum (𝓞 F)))))
  have hd : ∀ v ∉ (S : Set (HeightOneSpectrum (𝓞 F))) ∪ T₀, (p : ℤ) ∣ og v f := fun v hv =>
    ev_dvd hp (hf v fun h => hv (Or.inl h))
  obtain ⟨g, hg⟩ := big'.div (fun v => og v f / p) ((orderAtPlace_eventually_eq_zero f).mono fun v h => by simp [h])
  refine ⟨f * g ^ (-(p : ℤ)), mem_unit.2 fun w hw => ?_, g, ?_⟩
  · rw [orderAtPlace_mul₂, orderAtPlace_zpow, hg w hw, neg_mul, Int.mul_ediv_cancel' (hd w hw), add_neg_cancel]
  · rw [mul_assoc, ← zpow_natCast, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]

theorem reps (p : ℕ) (hp : 0 < p) (S₁ : Set (HeightOneSpectrum (𝓞 F))) (hS₁ : S₁.Finite) :
    ∃ R : Finset Fˣ, ∀ u ∈ S₁.unit F, ∃ r ∈ R, ∃ g : Fˣ, u = r * g ^ p := by
  have : Finite S₁ := hS₁.to_subtype
  have h1 : (Submodule.map (unitValuationMap S₁) ⊤).FG := IsNoetherian.noetherian _
  have h2 : (⊤ ⊓ LinearMap.ker (unitValuationMap S₁)).FG := by
    rw [top_inf_eq, ← range_unitsToSUnits_eq_ker, LinearMap.range_eq_map]
    exact (Module.Finite.fg_top).map _
  have : Module.Finite ℤ (Additive (S₁.unit F)) := ⟨Submodule.fg_of_fg_map_of_fg_inf_ker (unitValuationMap S₁) h1 h2⟩
  let N : Submodule ℤ (Additive (S₁.unit F)) := LinearMap.range ((p : ℤ) • LinearMap.id)
  have : Finite (Additive (S₁.unit F) ⧸ N) := by
    refine Module.finite_of_fg_torsion _ fun x => ?_
    obtain ⟨x, rfl⟩ := N.mkQ_surjective x
    refine ⟨⟨p, mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 hp.ne')⟩, ?_⟩
    rw [Submonoid.smul_def, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨x, rfl⟩
  have := Fintype.ofFinite (Additive (S₁.unit F) ⧸ N)
  let sec := Function.surjInv N.mkQ_surjective
  refine ⟨Finset.univ.image fun q => ((Additive.toMul (sec q) : S₁.unit F) : Fˣ), fun u hu => ?_⟩
  let x : Additive (S₁.unit F) := Additive.ofMul ⟨u, hu⟩
  have e := Function.surjInv_eq N.mkQ_surjective (N.mkQ x)
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at e
  obtain ⟨z, hz⟩ := e
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (N.mkQ x)), ((Additive.toMul (-z) : S₁.unit F) : Fˣ), ?_⟩
  have e2 : x = sec (N.mkQ x) + (p : ℤ) • (-z) := by
    have h' : (p : ℤ) • z = sec (N.mkQ x) - x := hz
    calc x = sec (N.mkQ x) - (sec (N.mkQ x) - x) := by abel
      _ = sec (N.mkQ x) - (p : ℤ) • z := by rw [h']
      _ = _ := by simp [sub_eq_add_neg]
  have e3 := congrArg (fun a : Additive (S₁.unit F) => ((Additive.toMul a : S₁.unit F) : Fˣ)) e2
  simpa [x, toMul_add, toMul_zsmul] using e3

end ArtinGaloisProofs.GrunwaldWangTheorem
