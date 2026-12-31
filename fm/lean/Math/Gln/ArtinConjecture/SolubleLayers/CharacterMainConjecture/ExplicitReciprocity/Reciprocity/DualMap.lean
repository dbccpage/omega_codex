import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Reciprocity.ExtensionToAllCharacters
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Reciprocity.Statement
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.Exponentials
noncomputable section
open PadicHodge Filter
namespace ArtinSoluble.C.Rec.Ab
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢]
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] [Nonempty κ] {A : Ab K 𝒢} {z : P.Roots p}
  {U : Unif p K} {s : ι → Γ p} {s' : κ → Γ p}

theorem IsExps.char_ne_one {χ k h} (H : A.IsExps z χ k s h) : χ ≠ 1 := by
  rintro rfl
  obtain ⟨i⟩ := ‹Nonempty ι›
  have e {k} (h) := (A.hasWts_iff (χ := 1) (μ := 1) (k := k) fun _ => rfl).1 h (s i)
  have : k (emb K (s i)) = 0 := Int.cast_injective ((e H.wts).symm.trans (e (A.hasIntegerWeights_of_finite .one)))
  have := (H.exp i).1
  omega

theorem IsReciprocityClassMap.exists_isDualMap {G : Cover p K ι} {G' : Cover p K κ} {y y' v v' 𝔉} (hy : A.IsReciprocityClassMap z U G y) (hy' : A.IsReciprocityClassMap z U G' y')
    (hs : Function.Bijective (Sum.elim (emb K ∘ s) (emb K ∘ s'))) (hv : G.IsBase (emb K ∘ s) v) (hv' : G'.IsBase (emb K ∘ s') v')
    (hF : G'.IsFourier z U G (emb K ∘ s') (emb K ∘ s) v' v 𝔉) : ∃ Θ, A.IsDualMap z U s s' Θ := by
  obtain ⟨a, ha⟩ := hy.recip s v hv
  obtain ⟨b, hb⟩ := hy'.recip s' v' hv'
  choose ν ν1 ν2 ν3 using fun g : ι → comm K => hy.split (g ·) fun j => (g j).2
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : Char p 𝒢 → (Γ p → ℂ_[p]) [⋀^κ]→ₗ[ℂ_[p]] ((ι → comm K) → ℂ_[p]),
      ∀ χ h g, Θ χ h g = χ.toC a * (A.eps / χ).toC b⁻¹ * ν g χ (𝔉 (y' (A.eps / χ) h)) :=
    ⟨fun χ => .pi fun g => (χ.toC a * (A.eps / χ).toC b⁻¹) • (ν g χ ∘L 𝔉).toLinearMap.compAlternatingMap (y' (A.eps / χ)), fun _ _ _ => rfl⟩
  have tw {f} (hf : f ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)) : (fun χ => f (A.eps / χ)) ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K) := by
    simpa only [zpow_neg_one, div_eq_mul_inv] using iwasawaFunctionRing₂.twist_mem hf A.eps_mem (-1)
  have reg {χ} (r : A.Reg χ) : A.Reg (A.eps / χ) := ⟨div_ne_one.2 r.2.symm, fun e => r.1 (div_eq_self.1 e)⟩
  obtain ⟨C, hC, val⟩ := hF.value
  refine ⟨Θ, fun χ h h' e => funext fun g => by rw [hΘ, hΘ, hy'.congr _ h h' e], fun h H g => ?_,
    (-1) ^ Fintype.card κ * C, by simpa using hC, fun χ k h h' H H' ram g => ?_⟩
  · obtain ⟨α, hα, e⟩ := hy'.integral h H
    exact ⟨_, mul_mem (mul_mem (iwasawaFunctionRing₂.toC_mem_iwasawa a) (tw (iwasawaFunctionRing₂.toC_mem_iwasawa b⁻¹))) (ν1 g _ (Ops.over_mem (α := fun χ => α (A.eps / χ)) hF.isOver fun c => tw (hα c))),
      fun χ r => by rw [hΘ, e _ (reg r)]; rfl⟩
  have r : A.Reg χ := ⟨H.char_ne_one, (div_ne_one.1 H'.char_ne_one).symm⟩
  have on (x : K) : (A.eps / χ).on A.art x * χ.on A.art x = A.eps.on A.art x := by rw [← Ops.on_mul, div_mul_cancel]
  have cob {α} (hα : α ∈ G'.cob U ((A.eps / χ).on A.art U.π)) : ν g χ (𝔉 α) = 0 := by
    obtain ⟨β, rfl⟩ := (Ops.mem_cob _ U).1 hα
    have := ν2 g χ _ ((Ops.mem_cob _ U).2 ⟨𝔉 (G'.act U.π β), rfl⟩)
    have e := A.epsArtin U U.π 1 (zpow_one _).symm
    rw [zpow_one] at e
    rw [hF.act, ← inv_div, ← e] at this
    simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this ⊢
    rw [← this, ← mul_assoc, on, mul_inv_cancel_left₀ ((map_ne_zero _).2 U.ne)]
  have crit (τ) : (1 ≤ k τ ↔ τ ∈ Set.range (emb K ∘ s)) ∧ (1 ≤ 1 - k τ ↔ τ ∈ Set.range (emb K ∘ s')) := by
    have h1 : τ ∈ Set.range (emb K ∘ s) → 1 ≤ k τ := fun ⟨i, e⟩ => e ▸ (H.exp i).1
    have h2 : τ ∈ Set.range (emb K ∘ s') → 1 ≤ 1 - k τ := fun ⟨i, e⟩ => e ▸ (H'.exp i).1
    have : τ ∈ Set.range (emb K ∘ s) ∨ τ ∈ Set.range (emb K ∘ s') := Sum.exists.1 (hs.2 τ)
    exact ⟨⟨fun _ => this.resolve_right (mt h2 (by omega)), h1⟩, fun _ => this.resolve_left (mt h1 (by omega)), h2⟩
  have eΨ : onUnits (smooth (χ.on A.art) k)⁻¹ = onUnits (smooth ((A.eps / χ).on A.art) (1 - k)) := by
    funext x
    simp only [onUnits, Pi.inv_apply, smooth]
    split_ifs with hx
    · have x0 : x ≠ 0 := by rintro rfl; simp at hx
      have e := A.epsArtin U x 0 (by rw [hx, zpow_zero])
      rw [zpow_zero, div_one] at e
      refine congrArg _ (inv_eq_of_mul_eq_one_left ?_)
      rw [div_mul_div_comm, on, ← Ops.algChar_add x0, sub_add_cancel, ← e, div_self ((map_ne_zero _).2 x0)]
    · rfl
  have e1 := cob (hb _ _ h' (reg r) H')
  have e2 := congrArg (ν g χ) (val _ (1 - k) (isSchwartz_onUnits H'.wts) fun τ => (crit τ).2)
  have e3 := ν2 g χ _ (hv.frac_fourier U z H.wts (fun τ => (crit τ).1) ram)
  have e4 := ν2 g χ _ (ha χ k h r H)
  have sign : (-1 : ℂ_[p]) ^ (∑ i, (1 - k) ((emb K ∘ s') i)) = (-1) ^ Fintype.card κ * (-1) ^ ∑ i, k (emb K (s' i)) := by
    simp [zpow_sub₀, div_eq_mul_inv, ← inv_zpow]
  have w (τ) : (1 - k) τ - 1 = -k τ := by simp
  have f0 : ∏ τ, ((-k τ).toNat.factorial : ℂ_[p]) ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have b0 : (A.eps / χ).toC b ≠ 0 := norm_ne_zero_iff.1 (by simp [Char.norm_toC])
  simp only [map_sub, map_smul, sub_eq_zero, Cover.F, Cover.bracket, smul_eq_mul, sub_sub_cancel, Finset.prod_mul_distrib, sign, w, eΨ] at e1 e2 e3 e4
  rw [e3, mul_assoc, ← eq_inv_mul_iff_mul_eq₀ f0] at e2
  rw [hΘ, e1, e2, ← ν3 g χ h r fun i => (H.exp i).isCocycle, e4, gammaStar, Finset.prod_div_distrib, map_inv]
  field_simp

end ArtinSoluble.C.Rec.Ab
