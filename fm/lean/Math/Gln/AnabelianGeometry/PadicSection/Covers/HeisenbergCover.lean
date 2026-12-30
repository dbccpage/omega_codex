import Gln.AnabelianGeometry.PadicSection.Covers.Descent
import Gln.AnabelianGeometry.PadicSection.Covers.LargeRank
import Gln.AnabelianGeometry.PadicSection.Covers.HeisenbergStatement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers
open SectionsAndComplements.FunctionField₂ Forms Curve
open scoped Pointwise IntermediateField

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {B : X.Cover} {v z : ValuationSubring X.Ω}

namespace HeisenbergCover

variable (B v) in
def unramifiedFilter : Filter (geometricGroup X B) where
  sets := {s | (∃ Z, X.IsEtale Z ∧ ∀ σ, σ.1 ∈ Z.fixingSubgroup → σ ∈ s) ∧
    ∀ (τ : X.Galois) (σ : geometricGroup X B), Inertial (τ • v) σ.1 → σ ∈ s}
  univ_sets := ⟨⟨⊥, X.isEtale_bot, fun _ _ => trivial⟩, fun _ _ _ => trivial⟩
  sets_of_superset := fun ⟨⟨Z, hZ, h⟩, hI⟩ hs =>
    ⟨⟨Z, hZ, fun σ hσ => hs (h σ hσ)⟩, fun τ σ hσ => hs (hI τ σ hσ)⟩
  inter_sets := fun ⟨⟨_, hZ, h⟩, hI⟩ ⟨⟨_, hZ', h'⟩, hI'⟩ =>
    ⟨⟨_, hZ.sup hZ', fun σ hσ => (mem_fixingSubgroup_sup.1 hσ).imp (h σ) (h' σ)⟩,
      fun τ σ hσ => ⟨hI τ σ hσ, hI' τ σ hσ⟩⟩

theorem eventually_iff {g : ℕ} (hB : IsGoodAt X B v g) {Q : Type} [Group Q]
    {ρ : geometricGroup X B →* Q} : (∀ᶠ σ in unramifiedFilter B v, ρ σ = 1) ↔ IsUnramified v ρ := by
  refine ⟨fun h => ⟨h.1, fun σ hσ => h.2 1 σ (by rwa [one_smul])⟩, fun h => ⟨h.etale, fun τ σ hσ => ?_⟩⟩
  obtain ⟨ν, hν, e⟩ := mem_fibre_iff_smul.1 (mem_fibre_comm.1 (hB.unique τ))
  have := h.inertia (⟨ν, hν⟩ * σ * ⟨ν, hν⟩⁻¹) (e ▸ inertial_conj hσ ν)
  rwa [map_mul, map_mul, map_inv, conj_eq_one_iff] at this

theorem tendsto_conj (δ : B.fixingSubgroup) :
    Filter.Tendsto (conj δ) (unramifiedFilter B v) (unramifiedFilter B v) := by
  rintro s ⟨⟨Z, hZ, h⟩, hI⟩
  obtain ⟨N, hle, hN, _⟩ := hZ.exists_isGalois
  exact ⟨⟨N, hN, fun σ hσ => h _ (le_iff_fixingSubgroup_le.1 hle
    ((normal_fixingSubgroup N).conj_mem _ hσ δ.1))⟩,
    fun τ σ hσ => hI (δ.1 * τ) _ (by rw [mul_smul]; exact inertial_conj hσ δ.1)⟩

theorem surjective_prod {G A H : Type} [Group G] [Group A] [Group H] {χ : G →* A} {ρ : G →* H}
    (hχ : Function.Surjective χ) (hρ : Function.Surjective ρ) (h : (Nat.card A).Coprime (Nat.card H)) :
    Function.Surjective (χ.prod ρ) := by
  rintro ⟨a, b⟩
  obtain ⟨σ, rfl⟩ := ((powCoprime h).surjective.comp hχ) a
  obtain ⟨τ, rfl⟩ := ((powCoprime h.symm).surjective.comp hρ) b
  exact ⟨σ ^ Nat.card H * τ ^ Nat.card A, by simp [pow_card_eq_one']⟩

omit [Fact p.Prime] in
theorem exists_level (hp : 5 ≤ p) (C e d : ℕ) : ∃ n, 0 < n ∧ ∀ g ≤ C * p ^ (5 * n), ∀ m ≤ p ^ n * d,
    (Nat.log p (2 * g) + 1) * (e * m) < p ^ (2 * n) := by
  obtain ⟨n, hn⟩ := exists_gt ((2 * C + 6) * (e * d))
  have h0 : 0 < n := by omega
  refine ⟨n, h0, fun g hg m hm => ?_⟩
  have hlog : Nat.log p (2 * g) ≤ 2 * C + 5 * n := by
    refine (Nat.log_mono_right ?_).trans_eq (Nat.log_pow (by omega) _)
    grw [hg, ← mul_assoc, pow_add, ← (Nat.lt_pow_self (by omega : 1 < p) (n := 2 * C)).le]
  calc _ ≤ (2 * C + 6) * n * (e * (p ^ n * d)) := by gcongr; nlinarith
    _ = (2 * C + 6) * (e * d) * n * p ^ n := by ring
    _ < 2 ^ n * 2 ^ n * p ^ n := by
      gcongr ?_ * _
      exact Nat.mul_lt_mul'' (hn.trans Nat.lt_two_pow_self) Nat.lt_two_pow_self
    _ ≤ _ := by rw [← mul_pow, two_mul n, pow_add]; gcongr; omega

end HeisenbergCover
open HeisenbergCover

theorem exists_heisenbergCover_of (good : GoodAtStep) (hurwitz : HurwitzStep) (smooth : SmoothCoverStep)
    (rank : LargeRankStep) (raynaud : RaynaudStep) (embedding : EmbeddingStep)
    (finiteness : FinitenessStep) (inertia : InertiaStep) (deuring : NewOrdinaryDeuringShafarevich)
    (heisenberg : HeisenbergQuotientStep) (hp : 5 ≤ p) (hX : IsSmoothAt X v ⊥) (hz : IsPlace X.k z) :
    ∃ (Y : X.Cover) (g : ℕ) (Γ : Subgroup X.Galois) (γ c : Γ) (_ : Algebra (PadicAlgCl p) X.Ω)
      (Φ : Frame X v), X.IsRational Y z ∧ Φ.IsSmooth Y ∧ Φ.x ∈ Y ∧ IsHeisenbergCover X Y v g Γ γ c := by
  obtain ⟨B, ψ, hB, hψs, hψ⟩ := rank p X v hX
  obtain ⟨-, -, g₀, hg₀, hgood₀⟩ := good p X v B hB
  obtain ⟨l, χ, Y₀, hl, hpl, hχs, hχ, hY₀, hord⟩ := raynaud p X v B (p + 16) hB
  obtain ⟨Z, hZ, hsplit⟩ := finiteness p X v B hB
  obtain ⟨_, Φ, hΦ⟩ := id hB
  obtain ⟨N, hle, hN, _⟩ := (hZ.sup (hY₀.isEtale.sup (isEtale_adjoin (Set.finite_singleton Φ.x)
    (Set.singleton_subset_iff.2 (X.geometric_le_universalCover Φ.x_mem))))).exists_isGalois
  rw [sup_le_iff, sup_le_iff, IntermediateField.adjoin_simple_le_iff] at hle
  obtain ⟨d, hd⟩ := descent inertia hB hz hN
  obtain ⟨n, hn, hlarge⟩ := exists_level hp (l * g₀) (Module.finrank ℚ_[p] X.k) d
  obtain ⟨H, _, ρ, c₀, hcard, hc₀, hρs, hρ, hfix, hdim⟩ := heisenberg p _ (unramifiedFilter B v) n hp hn
    (fun E Q _ _ _ π ρ h₁ h₂ h₃ h => by
      simp only [eventually_iff hgood₀] at h ⊢
      exact embedding p X v B E Q π ρ hB h₁ h₂ h₃ h) ⟨ψ, hψs, (eventually_iff hgood₀).2 hψ⟩
  have hpos : 0 < p ^ (5 * n) := by positivity
  have : Finite H := Nat.finite_of_card_ne_zero (by omega)
  have hunr := hχ.prod ((eventually_iff hgood₀).1 hρ)
  have hcardl : Nat.card (Multiplicative (ZMod l)) = l := Nat.card_zmod l
  have hcop : p.Coprime l := (Nat.coprime_primes Fact.out hl).2 (by omega)
  have hndvd : ¬ p ∣ l := (Nat.Prime.coprime_iff_not_dvd Fact.out).1 hcop
  have hs := surjective_prod hχs hρs (by rw [hcard, hcardl]; exact hcop.symm.pow_right _)
  obtain ⟨Y, hY, hconst, hrat, hnormal, hdeg, hinertia⟩ := hd _ (χ.prod ρ) (p ^ n) hunr (by positivity)
    fun δ hδ σ => Prod.ext
      (apply_conj_of_isGalois (fun σ h => (hY₀.mem_iff σ).1 (le_iff_fixingSubgroup_le.1 hle.2.1 h))
        (pow_mem hδ (p ^ n)) σ) <| by
      rw [map_pow]
      exact hfix _ (tendsto_conj δ) (fun ε hε => apply_conj_of_isGalois (fun σ h =>
        hsplit ε ((eventually_iff hgood₀).1 hε) σ (le_iff_fixingSubgroup_le.1 hle.1 h)) hδ) σ
  have hsm := (smooth p X v Φ B Y _ _ hΦ hunr hY).1
  obtain ⟨-, -, g, -, hgood⟩ := good p X v Y ⟨_, Φ, hsm⟩
  have hg : 16 < g ∧ g ≤ l * g₀ * p ^ (5 * n) := by
    have h := hurwitz p X B Y g₀ g hY.le hY.isEtale hgood₀.genus_eq hgood.genus_eq
    rw [hY.relIndex_eq hs, Nat.card_prod, hcard, hcardl] at h
    have : 16 ≤ l * p ^ (5 * n) := (Nat.le_mul_of_pos_right l hpos).trans' (by omega)
    rw [mul_right_comm]
    generalize l * p ^ (5 * n) = m at h this
    zify at hg₀ this ⊢
    constructor <;> nlinarith only [h, hg₀, this]
  obtain ⟨γ, hγ⟩ := hs (.ofAdd 1, 1)
  obtain ⟨c, hc⟩ := hs (1, c₀)
  have hγpow (i : ℕ) : γ.1 ^ i ∈ Y.fixingSubgroup ↔ l ∣ i := by
    rw [← Subgroup.coe_pow, hY.mem_iff, map_pow, hγ, ← orderOf_dvd_iff_pow_eq_one, Prod.orderOf]
    simp
  have hcpow (i : ℕ) : c.1 ^ i ∈ Y.fixingSubgroup ↔ p ∣ i := by
    rw [← Subgroup.coe_pow, hY.mem_iff, map_pow, hc, ← orderOf_dvd_iff_pow_eq_one, Prod.orderOf]
    simp [hc₀]
  refine ⟨Y, g, _, γ, c, _, Φ, hrat, hsm, hconst ⟨hle.2.2, Φ.x_mem⟩,
    { good := hgood
      genus_gt := hg.1
      le := fun σ h => (mem_geometricGroup.1 h).2
      apply_mem := hnormal
      central := fun σ hσ f hf => hY.apply_eq (σ := ⟨σ, hσ⟩ * γ) (τ := γ * ⟨σ, hσ⟩) ?_
        (le_sup_left (a := Y) hf)
      order_coprime := ⟨l, hndvd, (hγpow l).2 dvd_rfl⟩
      order_ge := fun i h0 h5 => ⟨mt (hγpow i).1 (Nat.not_dvd_of_pos_of_lt h0 (by omega)),
        mt (hcpow i).1 (Nat.not_dvd_of_pos_of_lt h0 (by omega))⟩
      ordinary := deuring p l X v B Y₀ Y H χ ρ γ hB hndvd (.of_card hcard) hunr hs hY₀ hY
        (congrArg Prod.snd hγ) (hord γ.1 γ.2)
      inertia := hinertia
      large := fun E V _ _ _ _ _ r hr hrc => (hlarge g hg.2 _ hdeg).trans_le ?_ }⟩
  · rw [map_mul, map_mul, hγ]
    exact Prod.ext (mul_comm _ _) (Commute.one_right _)
  · let e := QuotientGroup.quotientKerEquivOfSurjective _ hs
    let r' := QuotientGroup.lift (χ.prod ρ).ker r fun σ h => hr σ ((hY.mem_iff σ).2 h)
    refine hdim E V (r'.comp (e.symm.toMonoidHom.comp (.inr _ _))) ?_
    change r' (e.symm (1, c₀)) ≠ 1
    rwa [(e.symm_apply_eq (y := c)).2 hc.symm]

end MainClauses.AnabelianReciprocity.PadicSection.Covers
