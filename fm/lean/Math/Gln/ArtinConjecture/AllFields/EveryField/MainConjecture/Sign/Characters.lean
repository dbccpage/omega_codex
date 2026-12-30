import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystemDefs
noncomputable section
namespace ArtinAllFields.EF.MC.CharacterRelations
open ArtinSoluble Finset

section
variable {Δ : Type} [CommGroup Δ] [Finite Δ]
scoped instance charsFintype : Fintype (Δ →* ℂˣ) := .ofFinite _

theorem card_chars : Fintype.card (Δ →* ℂˣ) = Nat.card Δ := by
  rw [Fintype.card_eq_nat_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]

open Classical in
theorem sum_chars (δ : Δ) : ∑ χ : Δ →* ℂˣ, (χ δ).1 = if δ = 1 then (Nat.card Δ : ℂ) else 0 := by
  split_ifs with h
  · simp [h, card_chars]
  obtain ⟨χ, ne⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Δ ℂ h
  exact sum_hom_units_eq_zero ((Units.coeHom ℂ).comp (MonoidHom.eval δ)) fun e => ne (Units.ext congr($e χ))

theorem prod_chars (odd : Odd (Nat.card Δ)) : ∏ χ : Δ →* ℂˣ, χ = 1 := by
  have (G : Type) [CommGroup G] [Fintype G] (odd : Odd (Fintype.card G)) : ∏ g : G, g = 1 := by
    have e : (∏ g : G, g) ^ 2 = 1 := by rw [sq, mul_eq_one_iff_inv_eq, ← prod_inv_distrib]; exact Equiv.prod_comp (Equiv.inv G) id
    obtain ⟨k, h⟩ := odd
    rw [← pow_card_eq_one (x := ∏ g : G, g), h, pow_succ, pow_mul, e, one_pow, one_mul]
  exact this _ (by rwa [card_chars])

theorem exists_fourier (f : Δ → ℂ) : ∃ c : (Δ →* ℂˣ) → ℂ, ∀ δ, f δ = ∑ χ, c χ * χ δ := by
  let _ := Fintype.ofFinite Δ
  refine ⟨fun χ => ∑ ε, f ε / Nat.card Δ * χ ε⁻¹, fun δ => ?_⟩
  simp only [sum_mul]
  rw [sum_comm]
  simp only [mul_assoc, ← mul_sum, ← Units.val_mul, ← map_mul, sum_chars]
  classical simp [inv_mul_eq_one]
end

def geom : Submodule ℚ (ℕ → ℂ) := .span ℚ (.range fun z : ℂ => (z ^ ·))

variable {W Γ : Type} [Fintype W] [Group Γ]

theorem geom_rel {f : W → ℕ → ℂ} (h : ∀ w, f w ∈ geom) {c : W → ℂ} (e : ∑ w, c w • f w = 0) (τ : ℂ →ₗ[ℚ] ℚ) : ∑ w, τ (c w) • f w = 0 := by
  have li : LinearIndependent ℂ fun (z : ℂ) (a : ℕ) => z ^ a :=
    .of_comp (LinearMap.funLeft ℂ ℂ Multiplicative.toAdd) (by
      convert (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp (powersHom ℂ) (powersHom ℂ).injective using 1 <;> ext <;> first | (simp; done) | rfl)
  unfold geom at h
  generalize (fun (z : ℂ) (a : ℕ) => z ^ a) = v at li h
  obtain ⟨s, hs⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 li)
  obtain ⟨T, hT⟩ : ∃ T : (ℕ → ℂ) →ₗ[ℚ] ℕ → ℂ, ∀ (c : ℂ) z, T (c • v z) = τ c • v z := by
    refine ⟨Finsupp.linearCombination ℚ v ∘ₗ Finsupp.mapRange.linearMap τ ∘ₗ s.restrictScalars ℚ, fun c z => ?_⟩
    have : s (v z) = .single z 1 := by simpa using congr($hs (.single z 1))
    simp [this]
  have (w : W) : T (c w • f w) = τ (c w) • f w := by
    refine Submodule.span_induction (Set.forall_mem_range.2 (hT _)) (by simp) (by simp +contextual) (fun a x _ k => ?_) (h w)
    rw [smul_comm, map_smul, k, smul_comm]
  simpa only [map_sum, this, map_zero] using congrArg T e

theorem rel_of_int {f : W → Γ → ℂ} (h : ∀ w g, (fun a => f w (g ^ a)) ∈ geom) {c L : W → ℂ} (e : ∀ g, ∑ w, c w * f w g = 0)
    (H : ∀ n : W → ℤ, (∀ g, ∑ w, n w * f w g = 0) → ∑ w, n w * L w = 0) : ∑ w, c w * L w = 0 := by
  classical
  have key (τ : ℂ →ₗ[ℚ] ℚ) : ∑ w, τ (c w) • L w = 0 := by
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun w => τ (c w)
    choose n hn using hd
    have k (v : W → ℂ) : ∑ w, n w * v w = d.1 • ∑ w, τ (c w) • v w := by simp only [smul_sum, ← smul_assoc, ← hn, algebraMap_smul]; simp
    refine (smul_eq_zero.1 ((k L).symm.trans (H n fun g => ?_))).resolve_left (nonZeroDivisors.coe_ne_zero d)
    rw [k]
    exact smul_eq_zero_of_right _ (by simpa using congrFun (geom_rel (h · g) (c := c) (funext fun a => by simpa using e _) τ) 1)
  have : ∑ w, c w ⊗ₜ[ℚ] L w = 0 := (TensorProduct.equivFinsuppOfBasisLeft (Module.Free.chooseBasis ℚ ℂ)).injective
    (Finsupp.ext fun k => by simpa using key ((Module.Free.chooseBasis ℚ ℂ).coord k))
  simpa using congrArg (LinearMap.mul' ℚ ℂ) this

open Classical in
theorem geom_ext {H : Subgroup Γ} (χ : H →* ℂˣ) {g : Γ} {m : ℕ} (ne : m ≠ 0) (hm : g ^ m ∈ H) :
    (fun a : ℕ => if h : g ^ a ∈ H then (χ ⟨_, h⟩).1 else 0) ∈ geom := by
  obtain ⟨d, hd⟩ : ∃ d, ∀ a : ℕ, g ^ a ∈ H ↔ d ∣ a := ⟨MulAction.period g ((1 : Γ) : Γ ⧸ H), fun a => by
    rw [← MulAction.pow_smul_eq_iff_period_dvd]; simp [QuotientGroup.eq]⟩
  have pos := ne_zero_of_dvd_ne_zero ne ((hd m).1 hm)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (χ ⟨_, (hd d).2 dvd_rfl⟩).1 pos.bot_lt
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ d := ⟨_, Complex.isPrimitiveRoot_exp d pos⟩
  convert geom.smul_mem (d : ℚ)⁻¹ (geom.sum_mem (t := range d) fun k _ => Submodule.subset_span ⟨z * ζ ^ k, rfl⟩) using 2 with a
  simp only [Pi.smul_apply, Finset.sum_apply, mul_pow, ← mul_sum, pow_right_comm ζ _ a]
  split_ifs with h
  · obtain ⟨b, rfl⟩ := (hd a).1 h
    rw [show (⟨_, h⟩ : H) = ⟨_, (hd d).2 dvd_rfl⟩ ^ b from Subtype.ext (pow_mul ..), map_pow]
    simp [pow_mul, hz, hζ.1, Rat.smul_def, field]
  · have := geom_sum_mul (ζ ^ a) d
    rw [pow_right_comm, hζ.1, one_pow, sub_self, mul_eq_zero, sub_eq_zero, hζ.pow_eq_one_iff_dvd, ← hd] at this
    simp [this.resolve_right h]

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K F : Fld E} (ex : IsInGaloisPExtension K F)
include ex

theorem geom_ind (χ : F.G →* ℂˣ) (g : K.G) : (fun a => ind K (fun g => (χ g).1) (g ^ a)) ∈ geom := by
  let _ := Fintype.ofFinite (K.G ⧸ F.G.subgroupOf K.G)
  obtain ⟨e, he⟩ := ex.pow
  have c (q : K.G) (a : ℕ) : q⁻¹ * g ^ a * q = (q⁻¹ * g * q) ^ a := by simpa using (conj_pow (a := q⁻¹)).symm
  simp only [ind, finsum_eq_sum_of_fintype, ← sum_fn]
  exact sum_mem fun q _ => (congrArg (· ∈ geom) (funext fun a => by rw [c]; rfl)).mp (geom_ext χ (NeZero.ne (p ^ e)) (he _ (q.out⁻¹ * g * q.out).2))

theorem ind_sum (c : W → ℂ) (f : W → F.G → ℂ) (g) : ind K (fun x => ∑ w, c w * f w x) g = ∑ w, c w * ind K (f w) g := by
  let _ := Fintype.ofFinite (K.G ⧸ F.G.subgroupOf K.G)
  simp only [ind, finsum_eq_sum_of_fintype, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun q _ => by split_ifs <;> simp

theorem ind_map {M N : Type} [AddCommMonoid M] [AddCommMonoid N] (a : M →+ N) (f : F.G → M) (g) : ind K (fun x => a (f x)) g = a (ind K f g) := by
  let _ := Fintype.ofFinite (K.G ⧸ F.G.subgroupOf K.G)
  simp only [ind, finsum_eq_sum_of_fintype, map_sum, apply_dite a, map_zero]

theorem ind_twist (ψ : K.G →* ℂˣ) (f : F.G → ℂ) (g) : ind K (fun x => (ψ (Fld.res ex.le x)).1 * f x) g = ψ g * ind K f g := by
  rw [ind, ind, mul_finsum]
  refine finsum_congr fun q => ?_
  split_ifs
  · change (ψ (q.out⁻¹ * g * q.out)).1 * _ = _
    rw [map_mul, map_mul, map_inv, inv_mul_cancel_comm]
  · simp

end ArtinAllFields.EF.MC.CharacterRelations
