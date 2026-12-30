import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.RayClassCharacters.CharacterConstruction
set_option autoImplicit false
noncomputable section
open ArtinSoluble ArtinGalois.ReciprocityTheoremAssembly
open scoped NumberField Classical

namespace ArtinGaloisProofs.RayClassCharacter
open CharactersWithLocalConditions (Fld Gal)
open IsDedekindDomain

section Dict
variable {k : Fld} [NumberField k]

theorem orb_iff (v w : QPlace) : w ∈ orb (Gal k) v ↔ rayClassPrimeUnderPlace k w = rayClassPrimeUnderPlace k v := by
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
theorem fix_of_mem {y : Qb} (hy : y ∈ k) : IsFixedBySubgroup₂ (Gal k) y := fun _ hg => CharactersWithLocalConditions.mem_Gal.1 hg y hy

theorem genOf {S : Set QPlace} {v : QPlace} {y : Qb} (hy : GeneratesPrimeInSIntegers (Gal k) S v y) :
    ∃ yk : kˣ, ((yk : k) : Qb) = y ∧
      IsGenAt {q | ∃ w ∈ S, rayClassPrimeUnderPlace k w = q} (rayClassPrimeUnderPlace k v) yk ∧ True := by
  obtain ⟨⟨hfix, h0, hunit⟩, hgen⟩ := hy
  have hyk : y ∈ k := CharactersWithLocalConditions.mem_of_fixed hfix
  have hy0 : (⟨y, hyk⟩ : k) ≠ 0 := fun h => h0 (congrArg Subtype.val h)
  refine ⟨Units.mk0 _ hy0, rfl, ⟨?_, fun q hq hqv => ?_⟩, trivial⟩
  · obtain ⟨h1, h2, h3⟩ := hgen v ⟨1, one_mem _, one_smul _ _⟩
    have hle := (intAt_iff v ⟨y, hyk⟩).1 h1
    have hne : (rayClassPrimeUnderPlace k v).valuation k ⟨y, hyk⟩ ≠ 1 := fun h => h2 ((unitAt_iff v ⟨y, hyk⟩).2 ⟨hy0, h⟩)
    obtain ⟨π, hπ⟩ := (rayClassPrimeUnderPlace k v).valuation_exists_uniformizer k
    have hπ0 : π ≠ 0 := fun h => by rw [h, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
    have hπi : IntAt v ((π : k) : Qb) := (intAt_iff v π).2 (by rw [hπ, ← WithZero.exp_zero, WithZero.exp_le_exp]; norm_num)
    have hπu : ¬ UnitAt v ((π : k) : Qb) := fun h => by
      have := ((unitAt_iff v π).1 h).2
      rw [hπ] at this
      exact absurd this (by simp)
    have h4 := h3 _ (fix_of_mem π.2) hπi hπu
    rw [show ((π : k) : Qb) / y = (((π / ⟨y, hyk⟩ : k)) : Qb) by simp] at h4
    have h5 := (intAt_iff v _).1 h4
    rw [map_div₀, hπ, div_le_one₀ (lt_of_le_of_ne zero_le (fun h => hy0
      (((rayClassPrimeUnderPlace k v).valuation k).zero_iff.1 h.symm)))] at h5
    exact exp_eq_of_bounds h5 (lt_of_le_of_ne hle hne)
  · obtain ⟨w, rfl⟩ := ArtinSoluble.Brauer.Artin.pt_surj (k := k) q
    have hwS : w ∉ S := fun h => hq ⟨w, h, rfl⟩
    have hwo : w ∉ orb (Gal k) v := fun h => hqv ((orb_iff v w).1 h)
    have := hunit w (by rintro (h | h); exacts [hwS h, hwo h])
    exact ((unitAt_iff w ⟨y, hyk⟩).1 this).2

theorem isSUnit_of_valuation_eq_one {S : Set QPlace} {c : kˣ} (hc : ∀ v, v ∉ S → (rayClassPrimeUnderPlace k v).valuation k c = 1) {y : Qb}
    (hy : y = ((c : k) : Qb)) : IsFixedSUnit (Gal k) S y := by
  subst hy
  refine ⟨fix_of_mem (c : k).2, fun h => c.ne_zero (Subtype.ext h), fun v hv => ?_⟩
  exact (unitAt_iff v (c : k)).2 ⟨c.ne_zero, hc v hv⟩

theorem val_natCast_eq_one {l : QPlace} {p n : ℕ} (hp : p.Prime) (hl : l.char ≠ p) :
    Valued.v (((p ^ n : ℕ)) : (rayClassPrimeUnderPlace k l).adicCompletion k) = 1 := by
  have e1 : (((p ^ n : ℕ)) : (rayClassPrimeUnderPlace k l).adicCompletion k) = algebraMap k _ (algebraMap (𝓞 k) k (p ^ n : ℕ)) := by
    simp
  rw [e1]
  refine (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (rayClassPrimeUnderPlace k l) (algebraMap (𝓞 k) k (p ^ n : ℕ))).trans ?_
  rw [HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro h
  have h' : ((p ^ n : ℕ) : AlgebraicIntegers₃) ∈ l.ideal := by
    have := (mem_placeUnder_asIdeal_iff l _).1 h
    simpa using this
  rw [QPlace.natCast_mem_iff] at h'
  exact hl ((Nat.prime_dvd_prime_iff_eq l.char_prime hp).1 (l.char_prime.dvd_of_dvd_pow h'))

end Dict
theorem existsRayClassCharacter_holds : ExistsRayClassCharacter := by
  intro p _ hp2 U hU S vu vl x n hst hfin hpS hcl vuc vuS hgen hn vlc vlS vlo hfix hmov
  obtain ⟨k, _, rfl⟩ := ArtinSoluble.Brauer.Artin.field hU
  set Sk : Set (HeightOneSpectrum (𝓞 k)) := {q | ∃ w ∈ S, rayClassPrimeUnderPlace k w = q} with hSk
  have memSk : ∀ v, rayClassPrimeUnderPlace k v ∈ Sk ↔ v ∈ S := fun v =>
    ⟨fun ⟨w, hw, e⟩ => by
      obtain ⟨g, hg, rfl⟩ := ArtinSoluble.Brauer.Artin.pt_inj w v e
      exact hst g hg w hw, fun h => ⟨v, h, rfl⟩⟩
  have hm0 : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos _
  have hD : ∀ (v : QPlace) (g : GQ), g ∈ v.D ↔ g ∈ CharactersWithLocalConditions.Dec v.ideal := fun v g => by
    rw [ArtinSoluble.Brauer.Artin.D_eq]
  obtain ⟨xk, hxk, hxu, -⟩ := genOf hgen
  have hgens : ∀ q, q ∉ Sk → ∃ y, IsGenAt Sk q y := fun q hq => by
    obtain ⟨w, rfl⟩ := ArtinSoluble.Brauer.Artin.pt_surj (k := k) q
    have hwS : w ∉ S := fun h => hq ((memSk w).2 h)
    have hwp : w.char ≠ p := fun h => hwS (hpS w h)
    obtain ⟨y, hy⟩ := hcl w hwp hwS
    obtain ⟨yk, -, hyk, -⟩ := genOf hy
    exact ⟨yk, hyk⟩
  have hl : rayClassPrimeUnderPlace k vl ∉ Sk := fun h => vlS ((memSk vl).1 h)
  have hu : rayClassPrimeUnderPlace k vu ∉ Sk := fun h => vuS ((memSk vu).1 h)
  have hul : rayClassPrimeUnderPlace k vu ≠ rayClassPrimeUnderPlace k vl := fun h => vlo ((orb_iff vu vl).2 h.symm)
  have hfixD : ∀ g ∈ CharactersWithLocalConditions.Dec vl.ideal ⊓ Gal k, ∀ y : Qb, IsFixedSUnit (Gal k) S (y ^ p ^ n) → g y = y :=
    fun g hg y hy => hfix g hg.2 ((hD vl g).2 hg.1) y hy
  have one_su : IsFixedSUnit (Gal k) S 1 := by
    refine isSUnit_of_valuation_eq_one (c := 1) (fun v _ => ?_) (by simp)
    simp
  have hSu : ∀ c : kˣ, (∀ v, v ∉ Sk → v.valuation k c = 1) → gl (rayClassPrimeUnderPlace k vl) c ∈ LocalPowerSubgroup (rayClassPrimeUnderPlace k vl) (p ^ n) := by
    intro c hc
    obtain ⟨y0, hy0⟩ := IsAlgClosed.exists_pow_nat_eq (((c : k) : Qb)) hm0
    refine pow_mem_of_fixed vl hm0 hy0 fun g hg => hfixD g hg y0 ?_
    exact isSUnit_of_valuation_eq_one (fun v hv => hc _ fun h => hv ((memSk v).1 h)) hy0
  have : NeZero (p ^ n) := ⟨hm0.ne'⟩
  obtain ⟨ζ, hζ⟩ := primitive_local (k := k) vl (ArtinSoluble.Qb.zeta_prim (p ^ n)) fun g hg =>
    hfixD g hg _ (by rw [(ArtinSoluble.Qb.zeta_prim (p ^ n)).pow_eq_one]; exact one_su)
  have hxp : gl (rayClassPrimeUnderPlace k vl) xk ∉ LocalPowerSubgroup (rayClassPrimeUnderPlace k vl) p := by
    refine not_pow_of_moved vl (Fact.out : p.Prime) ?_ fun σ hσ ζ' hζ' => hfixD σ hσ ζ' ?_
    · obtain ⟨σ, hσ, hσD, y, hy, hne⟩ := hmov
      exact ⟨σ, ⟨(hD vl σ).1 hσD, hσ⟩, y, by rw [hy, hxk], hne⟩
    · have e : p ^ n = p * p ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
      rw [e, pow_mul, hζ', one_pow]
      exact one_su
  have hmv := val_natCast_eq_one (k := k) (n := n) (Fact.out : p.Prime) vlc
  obtain ⟨χ, hopen, hsplit, hunr, hDu, hIl⟩ :=
    exists_rayClass_character_split hn Sk (rayClassPrimeUnderPlace k vl) (rayClassPrimeUnderPlace k vu) hl hu hul xk hxu hgens hSu ⟨ζ, hζ⟩ hxp hmv
  have Ssplit : ∀ v ∈ S, ∀ g : Gal k, (g : GQ) ∈ v.D → χ g = 1 := fun v hv g hg =>
    hsplit (rayClassPrimeUnderPlace k v) v.ideal v.isMaximal rfl ((memSk v).2 hv) g ((hD v g).1 hg)
  refine ⟨χ, fun a => ?_, hopen, Ssplit, fun g hg => hunr (rayClassPrimeUnderPlace k vu) vu.ideal vu.isMaximal rfl hu hul g hg,
    fun a => ?_, fun a => ?_, fun v hv g hg => ?_⟩
  · obtain ⟨g, -, hg⟩ := hIl vl.ideal vl.isMaximal rfl a
    exact ⟨g, hg⟩
  · obtain ⟨g, hgD, hg⟩ := hDu vu.ideal vu.isMaximal rfl a
    exact ⟨g, (hD vu g).2 hgD, hg⟩
  · obtain ⟨g, hgI, hg⟩ := hIl vl.ideal vl.isMaximal rfl a
    exact ⟨g, hgI, hg⟩
  · have hvl : rayClassPrimeUnderPlace k v ≠ rayClassPrimeUnderPlace k vl := fun h => hv ((orb_iff vl v).2 h)
    by_cases hvS : rayClassPrimeUnderPlace k v ∈ Sk
    · exact Ssplit v ((memSk v).1 hvS) g (QPlace.I_le_D v hg)
    · exact hunr (rayClassPrimeUnderPlace k v) v.ideal v.isMaximal rfl hvS hvl g hg

end ArtinGaloisProofs.RayClassCharacter
