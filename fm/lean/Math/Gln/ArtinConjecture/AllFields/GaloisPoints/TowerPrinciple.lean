import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.AllFields.GaloisPoints.DimensionByDerivations
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E}

theorem principle {R : F.Lev → Type} [∀ S, CommRing (R S)] [∀ S, IsCNL (R S)] (π : ∀ {S T}, S ≤ T → R T →+* R S)
    (e : F.Lev → ℕ) (S₀ : F.Lev) (B : ∀ S, Point (R S) → Prop) (m : ∀ S, Point (R S) → ℕ) (c : ℕ)
    (cut : ∀ S T (h : S ≤ T), S₀ ≤ S → T.IsDeep →
      Function.Surjective (π h) ∧ ∃ s : Finset (R T), RingHom.ker (π h) = .span s ∧ s.card + e S ≤ e T)
    (closed : ∀ S, S₀ ≤ S → S.IsDeep → ∃ I, ∀ z, B S z ↔ I ≤ z.ker)
    (down : ∀ S T (h : S ≤ T), S₀ ≤ S → T.IsDeep → ∀ z y, y.ker ≤ (z.comap (π h)).ker → B T y → B S z ∧ m T y ≤ m S z)
    (step : ∀ᶠ S in big F, S₀ ≤ S → ∀ z, B S z → e S < z.dim + c → ∀ᶠ T in big F, ∀ (h : S ≤ T) y,
      y.ker ≤ (z.comap (π h)).ker → B T y → m T y = m S z → y.dim + e S < z.dim + e T) :
    ∀ᶠ T in big F, S₀ ≤ T → ∀ y, B T y → y.dim + c ≤ e T := by
  by_cases h₀ : S₀.IsDeep
  swap
  · filter_upwards [eventually_deep] with T hT le
    exact absurd (fun w hw => hT w (le hw)) h₀
  let z₀ : Point (R S₀) := Point.ofPrime (maximalIdeal (R S₀))
  have hbd : ∀ T, S₀ ≤ T → T.IsDeep → ∀ y, B T y → m T y ≤ m S₀ z₀ := by
    intro T h hT y hy
    refine (down S₀ T h le_rfl hT z₀ y ?_ hy).2
    have hm : (z₀.comap (π h)).ker = maximalIdeal (R T) := by
      rw [Point.ker_comap, Point.ker_ofPrime]
      exact IsLocalRing.eq_maximalIdeal
        (Ideal.comap_isMaximal_of_surjective _ (cut S₀ T h le_rfl hT).1)
    rw [hm]
    exact IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance)
  have lower : ∀ S T (h : S ≤ T), S₀ ≤ S → T.IsDeep → ∀ y, B T y →
      ∃ z, B S z ∧ y.ker ≤ (z.comap (π h)).ker ∧ m T y ≤ m S z ∧ y.dim + e S ≤ z.dim + e T := by
    intro S T h hS hT y hy
    obtain ⟨hsurj, s, hker, hcard⟩ := cut S T h hS hT
    have hs : ∀ a ∈ s, a ∈ maximalIdeal (R T) := fun a ha =>
      IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top (π h))
        (hker ▸ Ideal.subset_span (Finset.mem_coe.2 ha))
    obtain ⟨z', hle, hs', hdim⟩ := y.exists_cut s hs
    obtain ⟨z, rfl⟩ := Point.exists_comap hsurj z'
      (hker ▸ Ideal.span_le.2 fun a ha => hs' a (Finset.mem_coe.1 ha))
    rw [Point.dim_comap hsurj] at hdim
    obtain ⟨hB, hm⟩ := down S T h hS hT z y hle hy
    exact ⟨z, hB, hle, hm, by omega⟩
  let M := m S₀ z₀ + 1
  let pot : ∀ S, Point (R S) → ℕ := fun S z => (z.dim + c - e S) * M + m S z
  suffices H : ∀ n : ℕ, ∀ S, S₀ ≤ S → S.IsDeep →
      (∀ z, B S z → e S < z.dim + c → pot S z < n) →
      ∀ᶠ T in big F, S ≤ T → ∀ y, B T y → y.dim + c ≤ e T by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ z, B S₀ z → e S₀ < z.dim + c → pot S₀ z < n := by
      obtain ⟨D, hD⟩ : ∃ D : ℕ, ∀ z : Point (R S₀), z.dim ≤ D := by
        refine ⟨((ringKrullDim (R S₀)).unbotD 0).toNat, fun z => ?_⟩
        have h1 : (z.dim : WithBot ℕ∞) ≤ ringKrullDim (R S₀) :=
          z.coe_dim ▸ ringKrullDim_le_of_surjective _ Ideal.Quotient.mk_surjective
        have h2 := ringKrullDim_lt_top (R := R S₀)
        revert h1 h2
        generalize ringKrullDim (R S₀) = d
        intro h1 h2
        induction d using WithBot.recBotCoe with
        | bot => simp at h1
        | coe a =>
          induction a using ENat.recTopCoe with
          | top => exact absurd h2 (lt_irrefl _)
          | coe k =>
            rw [WithBot.unbotD_coe, ENat.toNat_natCast]
            exact_mod_cast h1
      refine ⟨(D + c) * M + M, fun z hz _ => ?_⟩
      have a1 : (z.dim + c - e S₀) * M ≤ (D + c) * M :=
        Nat.mul_le_mul_right M (le_trans (Nat.sub_le _ _) (Nat.add_le_add_right (hD z) c))
      have a2 := hbd S₀ le_rfl h₀ z hz
      show (z.dim + c - e S₀) * M + m S₀ z < _
      omega
    exact H n S₀ le_rfl h₀ hn
  have mono : ∀ S T (a b : ℕ), ∀ (z : Point (R S)) (y : Point (R T)), m T y < M → m S z < M →
      b ≤ a → (b = a → m T y ≤ m S z) → b * M + m T y ≤ a * M + m S z ∧
      (b * M + m T y = a * M + m S z → b = a ∧ m T y = m S z) := by
    intro S T a b z y hy hz hab hm
    rcases hab.eq_or_lt with rfl | hlt
    · have := hm rfl
      exact ⟨by omega, fun hh => ⟨rfl, by omega⟩⟩
    · have : (b + 1) * M ≤ a * M := Nat.mul_le_mul_right M hlt
      rw [Nat.succ_mul] at this
      exact ⟨by omega, fun hh => by omega⟩
  intro n
  induction n with
  | zero =>
    intro S hS hSd hn
    filter_upwards [eventually_deep] with T hT le y hy
    obtain ⟨z, hz, -, -, hzd⟩ := lower S T le hS hT y hy
    have := hn z hz
    omega
  | succ n ih =>
    intro S₁ hS₁ hS₁d hn₁
    refine big_bind ?_
    filter_upwards [step, eventually_deep] with S hstep hSd le₁
    have hS : S₀ ≤ S := hS₁.trans le₁
    have hn : ∀ z, B S z → e S < z.dim + c → pot S z < n + 1 := by
      intro y hy hbad
      obtain ⟨z, hz, -, hm, hzd⟩ := lower S₁ S le₁ hS₁ hSd y hy
      have hzn := hn₁ z hz (by omega)
      have hle := (mono S₁ S (z.dim + c - e S₁) (y.dim + c - e S) z y
        (Nat.lt_succ_of_le (hbd S hS hSd y hy)) (Nat.lt_succ_of_le (hbd S₁ hS₁ hS₁d z hz))
        (by omega) fun _ => hm).1
      exact hle.trans_lt hzn
    obtain ⟨I, hI⟩ := closed S hS hSd
    let K : Set (Ideal (R S)) :=
      {P | ∃ z, B S z ∧ e S < z.dim + c ∧ pot S z = n ∧ z.ker = P}
    have hK : K ⊆ I.minimalPrimes := by
      rintro _ ⟨z, hz, hbad, hpot, rfl⟩
      have hIz := (hI z).1 hz
      obtain ⟨P, hP, hPz⟩ := Ideal.exists_minimalPrimes_le hIz
      have : P.IsPrime := hP.1.1
      rcases hPz.eq_or_lt with heq | hlt
      · exact heq ▸ hP
      · exfalso
        have hw : B S (Point.ofPrime P) := (hI _).2 (by rw [Point.ker_ofPrime]; exact hP.1.2)
        have hd : z.dim < (Point.ofPrime P).dim := Point.dim_lt (by rw [Point.ker_ofPrime]; exact hlt)
        have hwn := hn (Point.ofPrime P) hw (by omega)
        have h1 : (z.dim + c - e S + 1) * M ≤ ((Point.ofPrime P).dim + c - e S) * M :=
          Nat.mul_le_mul_right M (by omega)
        rw [Nat.succ_mul] at h1
        have : m S z < M := Nat.lt_succ_of_le (hbd S hS hSd z hz)
        simp only [pot] at hpot hwn
        omega
    have hfin : K.Finite := (Ideal.finite_minimalPrimes_of_isNoetherianRing (R S) I).subset hK
    have hrep : ∀ P ∈ K, ∃ z, B S z ∧ e S < z.dim + c ∧ pot S z = n ∧ z.ker = P := fun _ hP => hP
    choose rep hrepB hrepBad hrepPot hrepKer using hrep
    have hev : ∀ᶠ T in big F, ∀ P : K, ∀ (h : S ≤ T) y,
        y.ker ≤ ((rep P.1 P.2).comap (π h)).ker → B T y → m T y = m S (rep P.1 P.2) →
        y.dim + e S < (rep P.1 P.2).dim + e T := by
      have := hfin.to_subtype
      exact Filter.eventually_all.2 fun P =>
        hstep hS _ (hrepB P.1 P.2) (hrepBad P.1 P.2)
    refine big_bind ?_
    filter_upwards [hev, eventually_deep] with T hT hTd le
    refine ih T (hS.trans le) hTd fun y hy hbad => ?_
    obtain ⟨z, hz, hle, hm, hzd⟩ := lower S T le hS hTd y hy
    have hzbad : e S < z.dim + c := by omega
    have hzn := hn z hz hzbad
    obtain ⟨p1, p2⟩ := mono S T (z.dim + c - e S) (y.dim + c - e T) z y
      (Nat.lt_succ_of_le (hbd T (hS.trans le) hTd y hy)) (Nat.lt_succ_of_le (hbd S hS hSd z hz))
      (by omega) (fun _ => hm)
    simp only [pot] at hzn ⊢
    by_contra hcon
    have hzp : (z.dim + c - e S) * M + m S z = n := by omega
    obtain ⟨q1, q2⟩ := p2 (by omega)
    have hmem : z.ker ∈ K := ⟨z, hz, hzbad, hzp, rfl⟩
    have hk : (rep _ hmem).ker = z.ker := hrepKer _ hmem
    have hd : (rep _ hmem).dim = z.dim := Point.dim_congr hk
    have hrm : m S (rep _ hmem) = m S z := by
      have := hrepPot _ hmem
      simp only [pot, hd] at this
      omega
    have : y.dim + e S < (rep z.ker hmem).dim + e T := hT ⟨z.ker, hmem⟩ le y
      (by rw [Point.ker_comap, hk]; rwa [Point.ker_comap] at hle) hy (by rw [q2, hrm])
    omega

end ArtinAllFields.Gal
