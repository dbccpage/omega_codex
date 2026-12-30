import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.GrunwaldWang.TwoPrimeCharacter
set_option autoImplicit false
noncomputable section
open ArtinSoluble ArtinGalois.ReciprocityTheoremAssembly
open scoped NumberField Classical

namespace ArtinGaloisProofs.GrunwaldWangCharacter
open CharactersWithLocalConditions (Fld Gal)
open IsDedekindDomain ArtinGaloisProofs.GrunwaldWangClassField

def ExistsTwoPrimeSplitCharacter : Prop := ∀ (p : ℕ) [Fact p.Prime] (U : Subgroup GQ), IsOpen (U : Set GQ) →
  ∀ (S : Set QPlace) (vu vl : QPlace) (n : ℕ),
  (∀ σ ∈ U, ∀ v ∈ S, σ • v ∈ S) → (∀ v : QPlace, v.char = p → v ∈ S) →
  (∀ v : QPlace, v.char ≠ p → v ∉ S → ∃ y, IsSIntegerPrimeGenerator U S v y) →
  vu.char ≠ p → vu ∉ S → 0 < n → vl ∉ S → vl ∉ orb U vu →
  (∀ σ ∈ U, σ ∈ vu.D → ∀ ζ : Qb, ζ ^ p ^ n = 1 → σ ζ = ζ) →
  (∀ y : Qb, IsFixedSUnit U S (y ^ p ^ n) → (∀ σ ∈ U, σ ∈ vl.D → σ y = y) → ∀ σ ∈ U, σ ∈ vu.D → σ y = y) →
  ∃ χ : U →* Multiplicative (ZMod (p ^ n)), IsOpen (χ.ker : Set U) ∧
    (∀ v ∈ S, ∀ g : U, (g : GQ) ∈ v.D → χ g = 1) ∧ (∀ a, ∃ g : U, (g : GQ) ∈ vu.I ∧ χ g = a)

section Dict
variable {k : Fld} [NumberField k]

theorem orb_iff (v w : QPlace) : w ∈ orb (Gal k) v ↔ primeUnderPlace k w = primeUnderPlace k v := by
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact ArtinSoluble.Brauer.Artin.pt_smul hσ v
  · intro h
    exact ArtinSoluble.Brauer.Artin.pt_inj v w h.symm

theorem exp_eq_of_bounds {a : WithZero (Multiplicative ℤ)} (h1 : WithZero.exp (-1 : ℤ) ≤ a) (h2 : a < 1) :
    a = WithZero.exp (-1 : ℤ) := by
  have ha : a ≠ 0 := fun h => by rw [h] at h1; exact WithZero.exp_ne_zero (le_antisymm h1 zero_le)
  rw [← WithZero.exp_log ha] at h1 h2 ⊢
  rw [WithZero.exp_le_exp] at h1
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h2
  congr 1
  omega

omit [NumberField k] in
theorem fix_of_mem {y : Qb} (hy : y ∈ k) : IsGaloisFixed₂ (Gal k) y := fun _ hg => CharactersWithLocalConditions.mem_Gal.1 hg y hy

theorem genOf {S : Set QPlace} {v : QPlace} {y : Qb} (hy : IsSIntegerPrimeGenerator (Gal k) S v y) :
    ∃ yk : kˣ, ((yk : k) : Qb) = y ∧ IsGenAt {q | ∃ w ∈ S, primeUnderPlace k w = q} (primeUnderPlace k v) yk := by
  obtain ⟨⟨hfix, h0, hunit⟩, hgen⟩ := hy
  have hyk : y ∈ k := CharactersWithLocalConditions.mem_of_fixed hfix
  have hy0 : (⟨y, hyk⟩ : k) ≠ 0 := fun h => h0 (congrArg Subtype.val h)
  refine ⟨Units.mk0 _ hy0, rfl, ⟨?_, fun q hq hqv => ?_⟩⟩
  · obtain ⟨h1, h2, h3⟩ := hgen v ⟨1, one_mem _, one_smul _ _⟩
    have hle := (intAt_iff v ⟨y, hyk⟩).1 h1
    have hne : (primeUnderPlace k v).valuation k ⟨y, hyk⟩ ≠ 1 := fun h => h2 ((unitAt_iff v ⟨y, hyk⟩).2 ⟨hy0, h⟩)
    obtain ⟨π, hπ⟩ := (primeUnderPlace k v).valuation_exists_uniformizer k
    have hπi : IntAt v ((π : k) : Qb) := (intAt_iff v π).2 (by rw [hπ, ← WithZero.exp_zero, WithZero.exp_le_exp]; norm_num)
    have hπu : ¬ UnitAt v ((π : k) : Qb) := fun h => by
      have := ((unitAt_iff v π).1 h).2
      rw [hπ] at this
      exact absurd this (by simp)
    have h4 := h3 _ (fix_of_mem π.2) hπi hπu
    rw [show ((π : k) : Qb) / y = (((π / ⟨y, hyk⟩ : k)) : Qb) by simp] at h4
    have h5 := (intAt_iff v _).1 h4
    rw [map_div₀, hπ, div_le_one₀ (lt_of_le_of_ne zero_le (fun h => hy0
      (((primeUnderPlace k v).valuation k).zero_iff.1 h.symm)))] at h5
    exact exp_eq_of_bounds h5 (lt_of_le_of_ne hle hne)
  · obtain ⟨w, rfl⟩ := ArtinSoluble.Brauer.Artin.pt_surj (k := k) q
    have hwS : w ∉ S := fun h => hq ⟨w, h, rfl⟩
    have hwo : w ∉ orb (Gal k) v := fun h => hqv ((orb_iff v w).1 h)
    have := hunit w (by rintro (h | h); exacts [hwS h, hwo h])
    exact ((unitAt_iff w ⟨y, hyk⟩).1 this).2

theorem isSUnit_of_valuation_eq_one {S : Set QPlace} {c : kˣ} (hc : ∀ v, v ∉ S → (primeUnderPlace k v).valuation k c = 1) {y : Qb}
    (hy : y = ((c : k) : Qb)) : IsFixedSUnit (Gal k) S y := by
  subst hy
  refine ⟨fix_of_mem (c : k).2, fun h => c.ne_zero (Subtype.ext h), fun v hv => ?_⟩
  exact (unitAt_iff v (c : k)).2 ⟨c.ne_zero, hc v hv⟩

theorem val_natCast_eq_one {l : QPlace} {p : ℕ} (hp : p.Prime) (hl : l.char ≠ p) :
    Valued.v (((p : ℕ)) : (primeUnderPlace k l).adicCompletion k) = 1 := by
  have e1 : (((p : ℕ)) : (primeUnderPlace k l).adicCompletion k) = algebraMap k _ (algebraMap (𝓞 k) k (p : ℕ)) := by
    simp
  rw [e1]
  refine (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (primeUnderPlace k l) (algebraMap (𝓞 k) k (p : ℕ))).trans ?_
  rw [HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro h
  have h' : ((p : ℕ) : AlgebraicIntegers₃) ∈ l.ideal := by
    have := (mem_primeUnderPlace_iff l _).1 h
    simpa using this
  rw [QPlace.natCast_mem_iff] at h'
  exact hl ((Nat.prime_dvd_prime_iff_eq l.char_prime hp).1 h')

theorem fixed_root_of_pow_mem (v : QPlace) {m : ℕ} (hm : 0 < m) {x : kˣ}
    (h : ArtinGaloisProofs.GrunwaldWangClassField.gl (primeUnderPlace k v) x ∈ CompletionPowers (primeUnderPlace k v) m) :
    ∃ b : Qb, b ^ m = ((x : k) : Qb) ∧ ∀ σ ∈ CharactersWithLocalConditions.Dec v.ideal ⊓ Gal k, σ b = b := by
  obtain ⟨z, hz⟩ := h
  have hz' : (z : (primeUnderPlace k v).adicCompletion k) ^ m = algebraMap k _ (x : k) := by
    have := congrArg Units.val hz
    simpa using this
  obtain ⟨b, hb, hbx⟩ := ArtinSoluble.Brauer.Artin.hensel (L := k) (n := m) hm ⟨le_rfl, rfl⟩ (isExt_id v) x
    (z : (primeUnderPlace k v).adicCompletion k) hz'
  refine ⟨b.val, ?_, fun σ hσ => ?_⟩
  · have := congrArg ArtinSoluble.Brauer.Gm.val hbx
    simpa using this
  · have := congrArg ArtinSoluble.Brauer.Gm.val (hb σ hσ)
    simpa using this

end Dict

theorem existsTwoPrimeSplitCharacter_holds : ExistsTwoPrimeSplitCharacter := by
  intro p _ U hU S vu vl n hst hpS hcl vuc vuS hn vlS vlo hμ hkum
  obtain ⟨k, _, rfl⟩ := ArtinSoluble.Brauer.Artin.field hU
  set Sk : Set (HeightOneSpectrum (𝓞 k)) := {q | ∃ w ∈ S, primeUnderPlace k w = q} with hSk
  have memSk : ∀ v, primeUnderPlace k v ∈ Sk ↔ v ∈ S := fun v =>
    ⟨fun ⟨w, hw, e⟩ => by
      obtain ⟨g, hg, rfl⟩ := ArtinSoluble.Brauer.Artin.pt_inj w v e
      exact hst g hg w hw, fun h => ⟨v, h, rfl⟩⟩
  have hm0 : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos _
  have hD : ∀ (v : QPlace) (g : GQ), g ∈ v.D ↔ g ∈ CharactersWithLocalConditions.Dec v.ideal := fun v g => by
    rw [ArtinSoluble.Brauer.Artin.D_eq]
  have hgens : ∀ q, q ∉ Sk → ∃ y, IsGenAt Sk q y := fun q hq => by
    obtain ⟨w, rfl⟩ := ArtinSoluble.Brauer.Artin.pt_surj (k := k) q
    have hwS : w ∉ S := fun h => hq ((memSk w).2 h)
    have hwp : w.char ≠ p := fun h => hwS (hpS w h)
    obtain ⟨y, hy⟩ := hcl w hwp hwS
    obtain ⟨yk, -, hyk⟩ := genOf hy
    exact ⟨yk, hyk⟩
  have hl : primeUnderPlace k vl ∉ Sk := fun h => vlS ((memSk vl).1 h)
  have hu : primeUnderPlace k vu ∉ Sk := fun h => vuS ((memSk vu).1 h)
  have hul : primeUnderPlace k vu ≠ primeUnderPlace k vl := fun h => vlo ((orb_iff vu vl).2 h.symm)
  have hSu : ∀ c : kˣ, c ∈ SU Sk → gl (primeUnderPlace k vl) c ∈ CompletionPowers (primeUnderPlace k vl) (p ^ n) →
      gl (primeUnderPlace k vu) c ∈ CompletionPowers (primeUnderPlace k vu) (p ^ n) := by
    intro c hc hcl'
    obtain ⟨b, hb, hbf⟩ := fixed_root_of_pow_mem vl hm0 hcl'
    have hbs : IsFixedSUnit (Gal k) S (b ^ p ^ n) :=
      isSUnit_of_valuation_eq_one (fun v hv => hc _ fun h => hv ((memSk v).1 h)) hb
    refine pow_mem_of_fixed vu hm0 hb fun g hg => ?_
    exact hkum b hbs (fun σ hσ hσD => hbf σ ⟨(hD vl σ).1 hσD, hσ⟩) g hg.2 ((hD vu g).2 hg.1)
  have : NeZero (p ^ n) := ⟨hm0.ne'⟩
  obtain ⟨ζ, hζ⟩ := primitive_local (k := k) vu (ArtinSoluble.Qb.zeta_prim (p ^ n)) fun g hg =>
    hμ g hg.2 ((hD vu g).2 hg.1) _ (ArtinSoluble.Qb.zeta_prim (p ^ n)).pow_eq_one
  have hmv := val_natCast_eq_one (k := k) (Fact.out : p.Prime) vuc
  obtain ⟨χ, hopen, hsplit, hIu⟩ := exists_character_split_inertia_surjective hn Sk (primeUnderPlace k vu) (primeUnderPlace k vl) hu hl hul hgens hSu ⟨ζ, hζ⟩ hmv
  refine ⟨χ, hopen, fun v hv g hg => ?_, fun a => ?_⟩
  · exact hsplit (primeUnderPlace k v) v.ideal v.isMaximal rfl ((memSk v).2 hv) g ((hD v g).1 hg)
  · obtain ⟨g, hgI, hg⟩ := hIu vu.ideal vu.isMaximal rfl a
    exact ⟨g, hgI, hg⟩

end ArtinGaloisProofs.GrunwaldWangCharacter
