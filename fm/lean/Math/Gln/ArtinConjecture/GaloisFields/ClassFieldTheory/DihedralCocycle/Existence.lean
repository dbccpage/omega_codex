import Gln.ArtinConjecture.GaloisFields.Statements.Deformations.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.DihedralCocycle.UnramifiedQuadratic
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.DihedralCocycle.PrescribedRamification
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.DihedralCocycle.Construction
set_option autoImplicit false
open scoped NumberField Pointwise
open CharactersWithLocalConditions IsDedekindDomain NumberField

noncomputable section
namespace ArtinGaloisProofs.DihedralFieldConstruction
open ArtinGalois.Data

theorem main (hC : CharactersWithLocalConditions.Chebotarev) (p : ℕ) [hp : Fact p.Prime] (d1 : I1) (d2 : I2 d1)
    (d3 : I3 p d1 d2) : ∃ c B, ArtinGalois.AutomorphyLiftingGlobalData.IsDihedralCocycle d2 p c B := by
  classical
  have hp7 : 7 ≤ p := d3.ge7
  have hp2 : p ≠ 2 := by omega
  have hpr : p.Prime := hp.out
  have : NeZero p := ⟨hpr.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb p
  have := fd_adjoin ζ
  set K := QuadraticCharacterField d2 with hKdef
  set N₀ : Fld := d2.k' ⊔ IntermediateField.adjoin ℚ {ζ} ⊔ K with hN₀
  have hμ : ∀ z : Qb, z ^ p = 1 → z ∈ N₀ := fun z hz => by
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    exact (le_sup_right.trans le_sup_left : IntermediateField.adjoin ℚ {ζ} ≤ N₀)
      (pow_mem (IntermediateField.subset_adjoin ℚ {ζ} rfl) i)
  have hcyc : DworkFamily.St.cyc p ≤ N₀ := IntermediateField.adjoin_le_iff.2 fun z hz => hμ z hz
  have hk'N : d2.k' ⊔ DworkFamily.St.cyc p ≤ N₀ := sup_le (le_sup_left.trans le_sup_left) hcyc
  have hKN : K ≤ N₀ := le_sup_right
  have hkpK : d2.kp ≤ K := kPlus_le_quadraticCharacterField d2
  obtain ⟨P₀, hP₀, hP₀B, hP₀s, -⟩ := exists_t hC (hkpK.trans hKN) {p} (by simpa using hpr) 0
  have hpP₀ : (p : Zb) ∉ P₀ := hP₀B p (by simp)
  obtain ⟨ℓ₀, hℓ₀, hℓP⟩ := exists_prime_under P₀
  have hBad : ∀ q ∈ ({p, ℓ₀} : Finset ℕ), q.Prime := by
    intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact hpr
    · exact hℓ₀
  obtain ⟨ξ, N', T, hN', h1, hT, hdecp, hram, hunr⟩ := exists_xi hC (k₀ := d2.kp) (k := K) (N := N₀)
    hkpK hKN hpr hμ {p, ℓ₀} hBad (by simp) P₀ hpP₀ ℓ₀ (by simp) hℓP
    (fun g hg => hP₀s ⟨hg.1, Gal_anti hkpK hg.2⟩)
  have hK : ∀ g, g ∈ Gal K ↔ g ∈ Gal d2.kp ∧ d2.ω g = 1 := fun g => mem_gal_quadraticCharacterField d2
  have hω : ∀ a ∈ Gal d2.kp, ∀ b ∈ Gal d2.kp, d2.ω (a * b) = d2.ω a * d2.ω b :=
    fun a _ b _ => ω_mul d2 a b
  have hv : ∀ a ∈ Gal d2.kp, d2.ω a = 1 ∨ d2.ω a = -1 := fun a _ => ω_val d2 a
  obtain ⟨s, hs, hs1⟩ : ∃ s ∈ Gal d2.kp, d2.ω s = -1 ∨ ∀ a ∈ Gal d2.kp, d2.ω a = 1 := by
    by_cases h : ∃ s ∈ Gal d2.kp, d2.ω s = -1
    · obtain ⟨s, hs, e⟩ := h; exact ⟨s, hs, Or.inl e⟩
    · push_neg at h
      exact ⟨1, one_mem _, Or.inr fun a ha => (hv a ha).resolve_right (h a ha)⟩
  have hcoc := cc_mul_eq_add_mul hK hω hv hp2 ξ hs hs1
  have hunK : ∀ (P : Ideal Zb), P.IsMaximal → ∀ g, g ∈ Ine P → g ∈ Gal d2.kp → g ∈ Gal K :=
    fun P hP g hI hg => (hK g).2 ⟨hg, unram d2 hI hg⟩
  have hXi1 : ∀ g (h : g ∈ Gal K), ξ ⟨g, h⟩ = 1 → CharacterExtendByZero₂ ξ g = 0 := fun g h e => by
    rw [Xi_of ξ h, e, toAdd_one]
  have hsk : ∀ P : Ideal Zb, (s • P).under (𝓞 d2.kp) = P.under (𝓞 d2.kp) := fun P => under_smul hs P
  have hU2 : ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 d2.kp) ≠ P₀.under (𝓞 d2.kp) →
      (∀ Q ∈ T, P.under (𝓞 d2.kp) ≠ Q.under (𝓞 d2.kp)) → ∀ g ∈ Ine P, g ∈ Gal K →
        CharacterExtendByZero₂ ξ g = 0 ∧ CharacterExtendByZero₂ ξ (s * g * s⁻¹) = 0 := by
    intro P hP h0 hQ g hg hgK
    have : (Q : Ideal Zb) → Q ∈ T → Q.IsMaximal := fun Q hQ' => (hT Q hQ').1
    refine ⟨hXi1 g hgK (hunr P hP (fun e => h0 (under_mono hkpK P P₀ e))
      (fun Q hQ' e => by have := (hT Q hQ').1; exact hQ Q hQ' (under_mono hkpK P Q e)) ⟨g, hgK⟩ hg), ?_⟩
    have hm := smul_max s P
    have hsg : s * g * s⁻¹ ∈ Gal K := conj_mem hK hω hv hs hgK
    refine hXi1 _ hsg (hunr (s • P) hm (fun e => h0 ((hsk P).symm.trans (under_mono hkpK _ P₀ e)))
      (fun Q hQ' e => by
        have := (hT Q hQ').1
        exact hQ Q hQ' ((hsk P).symm.trans (under_mono hkpK _ Q e))) ⟨_, hsg⟩ (conj_mem_inertia_smul₁₃ hg))
  refine ⟨cc d2.ω s ξ, insert P₀ (T.filter fun Q => ∃ g ∈ Ine Q ⊓ Gal d2.kp, cc d2.ω s ξ g ≠ 0), ?_⟩
  exact
  { cocycle₃ := hcoc
    cont := by
      obtain ⟨N'', hN'', hle, hnorm⟩ := exists_normal N'
      refine ⟨N'' ⊔ K, inferInstance, fun a ha h hh => ?_⟩
      have hh2 : h ∈ Gal (N'' ⊔ K) := hh.2
      rw [Gal_sup] at hh2
      have hhK := hh2.2
      have hh1 : d2.ω h = 1 := ((hK h).1 hhK).2
      rw [hcoc a ha h hh.1, cc_of ξ hh1]
      have hsg : s * h * s⁻¹ ∈ Gal K := conj_mem hK hω hv hs hhK
      rw [hXi1 h hhK (h1 ⟨h, hhK⟩ (Gal_anti hle hh2.1)),
        hXi1 _ hsg (h1 ⟨_, hsg⟩ (Gal_anti hle (hnorm s h hh2.1)))]
      ring
    atp := fun P hP => by
      have hmax := hP.1
      refine cob hp2 (Gal d2.kp) (Dec P) d2.ω (cc d2.ω s ξ) hω hv hcoc fun g hg hg1 => ?_
      have hgK : g ∈ Gal K := (hK g).2 ⟨hg.2, hg1⟩
      rw [cc_of ξ hg1]
      have hsg : s * g * s⁻¹ ∈ Gal K := conj_mem hK hω hv hs hgK
      have hm := smul_max s P
      rw [hXi1 g hgK (hdecp P hmax hP.2 ⟨g, hgK⟩ hg.1),
        hXi1 _ hsg (hdecp (s • P) hm ((nat_smul_mem s P p).2 hP.2) ⟨_, hsg⟩ (dec_conj hg.1))]
      ring
    ne := Finset.insert_nonempty _ _
    ram := fun P hP => by
      rcases Finset.mem_insert.1 hP with e | hP'
      · rw [e]
        refine ⟨hP₀, hpP₀, fun g hg => Gal_anti hk'N (hP₀s hg), ?_⟩
        obtain ⟨g, hgI, hgξ⟩ := hram
        have hgK : (g : G) ∈ Gal K := g.2
        have hg1 : d2.ω g = 1 := ((hK g).1 hgK).2
        refine ⟨g, ⟨hgI, ((hK g).1 hgK).1⟩, ?_⟩
        have hx : CharacterExtendByZero₂ ξ g ≠ 0 := by
          rw [Xi_of ξ hgK]; intro e; exact hgξ (by rw [← ofAdd_toAdd (ξ _), e]; rfl)
        rw [cc_of ξ hg1]
        rcases hs1 with e | hall
        · have hsg : s * g * s⁻¹ ∈ Gal K := conj_mem hK hω hv hs hgK
          have hm := smul_max s P₀
          have hne0 : (s • P₀).under (𝓞 K) ≠ P₀.under (𝓞 K) := fun h => by
            obtain ⟨τ, hτ, hτe⟩ := trans_primes K P₀ (s • P₀) h.symm
            have hd : τ⁻¹ * s ∈ Dec P₀ := by
              rw [mem_Dec, mul_smul, hτe, inv_smul_smul]
            have h2 : τ⁻¹ * s ∈ Gal K :=
              Gal_anti hKN (hP₀s ⟨hd, (Gal d2.kp).mul_mem ((Gal d2.kp).inv_mem (Gal_anti hkpK hτ)) hs⟩)
            have h3 : s ∈ Gal K := by simpa using mul_mem hτ h2
            rw [((hK s).1 h3).2] at e; norm_num at e
          have hneQ : ∀ Q ∈ T, (s • P₀).under (𝓞 K) ≠ Q.under (𝓞 K) := fun Q hQ h => by
            have := (hT Q hQ).1
            have h2 : ((ℓ₀ : ℕ) : 𝓞 K) ∈ (s • P₀).under (𝓞 K) :=
              (nat_mem_under K _ ℓ₀).2 ((nat_smul_mem s P₀ ℓ₀).2 hℓP)
            rw [h] at h2
            exact (hT Q hQ).2.1 ℓ₀ (by simp) ((nat_mem_under K Q ℓ₀).1 h2)
          rw [hXi1 _ hsg (hunr (s • P₀) hm hne0 hneQ ⟨_, hsg⟩ (conj_mem_inertia_smul₁₃ hgI)), mul_zero, add_zero]
          exact hx
        · have hsK : s ∈ Gal K := (hK s).2 ⟨hs, hall s hs⟩
          rw [Xi_conj hK hω hv ξ hsK hgK, hall s hs]
          intro e
          have : (2 : ZMod p) * CharacterExtendByZero₂ ξ g = 0 := by rw [← e]; push_cast; ring
          rcases mul_eq_zero.1 this with h | h
          · exact two_ne hp2 h
          · exact hx h
      · obtain ⟨hQT, hQc⟩ := Finset.mem_filter.1 hP'
        obtain ⟨hmax, hbad, hspl⟩ := hT P hQT
        exact ⟨hmax, hbad p (by simp), fun g hg => Gal_anti hk'N (hspl hg), hQc⟩
    unr := fun P hP hB g hg => by
      have hgK := hunK P hP g hg.1 hg.2
      have hg1 : d2.ω g = 1 := ((hK g).1 hgK).2
      by_cases hQ : ∃ Q ∈ T, P.under (𝓞 d2.kp) = Q.under (𝓞 d2.kp)
      · obtain ⟨Q, hQT, hPQ⟩ := hQ
        have hQm := (hT Q hQT).1
        have hnot : ¬ ∃ g ∈ Ine Q ⊓ Gal d2.kp, cc d2.ω s ξ g ≠ 0 := fun h =>
          hB Q (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hQT, h⟩)) hPQ
        push_neg at hnot
        obtain ⟨τ, hτ, rfl⟩ := trans_primes d2.kp Q P hPQ.symm
        have hI := conj_mem_inertia_of_mem_smul₂ hg.1
        have hτg : τ⁻¹ * g * τ ∈ Gal d2.kp := mul_mem (mul_mem (inv_mem hτ) hg.2) hτ
        have h0 := hnot _ ⟨hI, hτg⟩
        have e : g = τ * (τ⁻¹ * g * τ) * τ⁻¹ := by group
        rw [e, cocycle_conj₅ (Gal d2.kp) d2.ω (cc d2.ω s ξ) hω hv hcoc hτ hτg (unram d2 hI hτg), h0, mul_zero]
      · push_neg at hQ
        obtain ⟨a1, a2⟩ := hU2 P hP (hB P₀ (Finset.mem_insert_self _ _)) hQ g hg.1 hgK
        rw [cc_of ξ hg1, a1, a2]; ring }
end ArtinGaloisProofs.DihedralFieldConstruction
