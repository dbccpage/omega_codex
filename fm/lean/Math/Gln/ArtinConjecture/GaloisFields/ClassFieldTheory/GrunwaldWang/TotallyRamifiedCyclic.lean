import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.GrunwaldWang.TwoPrimeAbsoluteGalois
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.GrunwaldWang.InertiaFixesRoots
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.KummerExtensions.SUnitRoots
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.KummerExtensions.ChebotarevFixedPlaces
set_option autoImplicit false
noncomputable section
open ArtinSoluble ArtinGalois.ReciprocityTheoremAssembly

namespace ArtinGaloisProofs.GrunwaldWangCharacter

variable {p : ℕ}

def PointStabilizer (p : ℕ) (y : Qb) : Subgroup (𝔾 p) := (MulAction.stabilizer GQ y).comap (toAbsoluteGalois p).toMonoidHom

theorem mem_pointStabilizer₂ {y : Qb} {g : 𝔾 p} : g ∈ PointStabilizer p y ↔ toAbsoluteGalois p g y = y := by
  show toAbsoluteGalois p g • y = y ↔ _
  rfl

theorem isClosed_pointStabilizer₂ (y : Qb) : IsClosed (PointStabilizer p y : Set (𝔾 p)) := by
  have h := ((ArtinSoluble.GQ.isLocallyConstant_apply y).comp_continuous (toAbsoluteGalois p).continuous).isClosed_fiber y
  convert h using 1
  ext g
  rw [SetLike.mem_coe, mem_pointStabilizer₂]
  rfl

theorem fix_mu [Fact p.Prime] {n : ℕ} (g : 𝔾 p) (hg : (p : ℤ_[p]) ^ n ∣ ((eps p g : ℤ_[p]ˣ) : ℤ_[p]) - 1)
    (ζ : Qb) (hζ : ζ ^ p ^ n = 1) : toAbsoluteGalois p g ζ = ζ :=
  fix_of_cyc p n (toAbsoluteGalois p g) hg ζ hζ

theorem grunwaldWang_exists_totallyRamified_split_zero {F : LimitField p} (u : Place p) :
    ∃ C : Cyc F (p ^ 0), C.TotRam u ∧ ∀ v ∈ pPlaces p, C.Split v := by
  have hs : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
  have h1 : ∀ a : Multiplicative (ZMod (p ^ 0)), a = 1 := fun a =>
    Multiplicative.toAdd.injective (Subsingleton.elim _ _)
  refine ⟨⟨1, fun a => ⟨1, (h1 a).symm⟩, ?_, fun _ _ => rfl⟩, fun a => ⟨1, one_mem _, (h1 a).symm⟩,
    fun _ _ _ _ => rfl⟩
  rw [MonoidHom.ker_one]
  exact isOpen_univ

theorem grunwaldWang_exists_totallyRamified_split_pos [Fact p.Prime] (hin : SIn) {F : LimitField p} (hFfix : IsFixedField F.toSubgroup)
    {u : Place p} (hu : Tame u) {n : ℕ} (hn : 0 < n) (hdiv : (p : ℤ_[p]) ^ n ∣ u.norm F - 1) :
    ∃ C : Cyc F (p ^ n), C.TotRam u ∧ ∀ v ∈ pPlaces p, C.Split v := by
  have hsu := ArtinGalois.ReciprocityTheoremAssembly.r11_2S_holds hin p F hFfix
  obtain ⟨S, hS, -, huS⟩ := hsu.1 u ∅ hu ⟨fun _ _ _ h => h.elim, by simp⟩ (fun _ h => h.elim)
    (Set.notMem_empty u)
  obtain ⟨M, hMfix, hMroots⟩ := hsu.2 S hS.1.toIsPrimeSet hS.2.1 n
  obtain ⟨φu, hφu⟩ := Place.exists_isFrob F u
  have hfin' : (Place.char '' (S ∪ u.prime F)).Finite := by
    rw [Set.image_union]
    refine hS.1.finite.union ((Set.finite_singleton u.char).subset ?_)
    rintro _ ⟨w, ⟨g, -, rfl⟩, rfl⟩
    simp [Place.char_smul]
  obtain ⟨l, φl, hlT, hlS', -, hφl, hMφ⟩ :=
    ArtinGalois.ReciprocityTheoremAssembly.chebFix_holds hin p F M hFfix hMfix φu hφu.mem (S ∪ u.prime F) hfin'
  obtain ⟨U, hU, eU⟩ := ArtinSoluble.R.Setting.Aux.exists_comap (U := F) hFfix
  have hF : ∀ g, g ∈ F ↔ toAbsoluteGalois p g ∈ U := fun g => (SetLike.ext_iff.1 eU g).symm
  have hF1 : ∀ g, toAbsoluteGalois p g = 1 → g ∈ F := fun g h => (hF g).2 (by rw [h]; exact one_mem _)
  have hst := hS.1.stable
  have hpP := hS.1.pPlaces_subset
  have hSfix := hS.2.1
  have hcl := hS.2.2
  let SQ : Set QPlace := {v | Place.ofQ p v ∈ S}
  have heps : (p : ℤ_[p]) ^ n ∣ ((eps p φu : ℤ_[p]ˣ) : ℤ_[p]) - 1 := by
    have h := hφu.eps_mul_norm hu.2
    obtain ⟨c, hc⟩ := hdiv
    refine ⟨-(((eps p φu : ℤ_[p]ˣ) : ℤ_[p]) * c), ?_⟩
    have e : ((eps p φu : ℤ_[p]ˣ) : ℤ_[p]) - 1 = -(((eps p φu : ℤ_[p]ˣ) : ℤ_[p]) * (u.norm F - 1)) := by
      linear_combination h
    rw [e, hc]; ring
  have hIeps : ∀ h ∈ u.I, eps p h = 1 := fun h hh => Place.eps_eq_one_of_mem_I hu.2 hh
  have hDfix : ∀ y : Qb, (∀ h ∈ u.I ⊓ F.toSubgroup, toAbsoluteGalois p h y = y) → toAbsoluteGalois p φu y = y →
      ∀ g ∈ u.D ⊓ F.toSubgroup, toAbsoluteGalois p g y = y := fun y hI hφ g hg =>
    mem_pointStabilizer₂.1 (hφu.D_le (isClosed_pointStabilizer₂ y) (fun h hh => mem_pointStabilizer₂.2 (hI h hh)) (mem_pointStabilizer₂.2 hφ) hg)
  obtain ⟨vu, hvu, ⟨gu, hgu1, rfl⟩, hDu, hIu, -⟩ := hin.Place_IsFixed_exists_qPlace hu.1
  obtain ⟨vl, hvl, ⟨gL, hgL1, rfl⟩, hDl, hIl, -⟩ := hin.Place_IsFixed_exists_qPlace hlT.1
  have inF : ∀ y, InF F y ↔ ArtinGaloisProofs.GrunwaldWangClassField.IsGaloisFixed₂ U y := fun y =>
    ⟨fun h σ hσ => by simpa using h (ofAbsGaloisRat p σ) ((hF _).2 (by simpa using hσ)),
     fun h g hg => h _ ((hF g).1 hg)⟩
  have sunit : ∀ (T : Set (Place p)) (TQ : Set QPlace), (∀ v, Place.ofQ p v ∈ T ↔ v ∈ TQ) →
      ∀ y, IsSUnit₂ F T y ↔ ArtinGaloisProofs.GrunwaldWangClassField.IsFixedSUnit U TQ y := fun T TQ hT y =>
    ⟨fun ⟨a, b, c⟩ => ⟨(inF y).1 a, b, fun v hv => c v (mt (hT v).1 hv)⟩,
     fun ⟨a, b, c⟩ => ⟨(inF y).2 a, b, fun v hv => c v (mt (hT v).2 hv)⟩⟩
  have gen : ∀ g0 : 𝔾 p, toAbsoluteGalois p g0 = 1 → ∀ v y, Gen F S (g0 • Place.ofQ p v) y →
      ArtinGaloisProofs.GrunwaldWangClassField.IsSIntegerPrimeGenerator U SQ v y := by
    intro g0 h0 v y hy
    refine ⟨(sunit _ _ (fun w => or_congr Iff.rfl (ArtinGaloisProofs.GrunwaldWangClassField.mem_prime_iff hF h0 v w)) y).1 hy.1,
      fun w hw => ?_⟩
    obtain ⟨a, b, c⟩ := hy.2 w ((ArtinGaloisProofs.GrunwaldWangClassField.mem_prime_iff hF h0 v w).2 hw)
    exact ⟨a, b, fun z hz => c z ((inF z).2 hz)⟩
  have stableQ : ∀ σ ∈ U, ∀ v ∈ SQ, σ • v ∈ SQ := fun σ hσ v hv => by
    show Place.ofQ p (σ • v) ∈ S
    rw [← ArtinGaloisProofs.GrunwaldWangClassField.smul_ofQ]
    exact hst _ ((hF _).2 (by simpa using hσ)) _ hv
  have pQ : ∀ v : QPlace, v.char = p → v ∈ SQ := fun v h =>
    hpP (show (Place.ofQ p v).char = _ by rw [ArtinGaloisProofs.GrunwaldWangClassField.char_ofQ, h])
  have clQ : ∀ v : QPlace, v.char ≠ p → v ∉ SQ → ∃ y, ArtinGaloisProofs.GrunwaldWangClassField.IsSIntegerPrimeGenerator U SQ v y := fun v hvp hv => by
    obtain ⟨y, hy⟩ := hcl (Place.ofQ p v) ⟨⟨v.char, ArtinGaloisProofs.GrunwaldWangClassField.char_ofQ v⟩,
      fun h => hvp (ArtinGaloisProofs.GrunwaldWangClassField.const_inj ((ArtinGaloisProofs.GrunwaldWangClassField.char_ofQ v).symm.trans h))⟩ hv
    exact ⟨y, gen 1 (map_one _) v y (by rwa [one_smul])⟩
  have vuc : vu.char ≠ p := fun h => hu.2 (show (gu • Place.ofQ p vu).char = _ by rw [hvu, h])
  have vuS : vu ∉ SQ := fun h => huS (hst gu (hF1 gu hgu1) _ h)
  have vlS : vl ∉ SQ := fun h => hlS' (Or.inl (hst gL (hF1 gL hgL1) _ h))
  have vlo : vl ∉ ArtinGaloisProofs.GrunwaldWangClassField.orb U vu := fun h => by
    obtain ⟨g, hg, e⟩ := (ArtinGaloisProofs.GrunwaldWangClassField.mem_prime_iff hF hgu1 vu vl).2 h
    exact hlS' (Or.inr ⟨gL * g, mul_mem (hF1 gL hgL1) hg, by rw [mul_smul, e]⟩)
  have hμ : ∀ σ ∈ U, σ ∈ vu.D → ∀ ζ : Qb, ζ ^ p ^ n = 1 → σ ζ = ζ := by
    intro σ hσ hσD ζ hζ
    obtain ⟨g, hgD, rfl⟩ := hDu.surjOn hσD
    exact hDfix ζ (fun h hh => fix_mu h (by rw [hIeps h hh.1]; simp) ζ hζ) (fix_mu φu heps ζ hζ) g
      ⟨hgD, (hF g).2 hσ⟩
  have hkum : ∀ y : Qb, ArtinGaloisProofs.GrunwaldWangClassField.IsFixedSUnit U SQ (y ^ p ^ n) → (∀ σ ∈ U, σ ∈ vl.D → σ y = y) →
      ∀ σ ∈ U, σ ∈ vu.D → σ y = y := by
    intro y hy hl' σ hσ hσD
    have hyS : IsSUnit₂ F S (y ^ p ^ n) := (sunit S SQ (fun _ => Iff.rfl) _).2 hy
    have hMy : ∀ g ∈ M, toAbsoluteGalois p g y = y := fun g hg => hMroots g hg y hyS
    obtain ⟨g, hgD, rfl⟩ := hDu.surjOn hσD
    refine hDfix y (fun h hh => ?_) ?_ g ⟨hgD, (hF g).2 hσ⟩
    · exact inertia_fix_root (Fact.out : p.Prime) vuc (hIu.mapsTo hh.1) rfl
        (hy.1 _ ((hF h).1 hh.2)) (hy.2.2 vu vuS)
    · have e : φu = φl * (φu⁻¹ * φl)⁻¹ := by group
      have h1 : toAbsoluteGalois p ((φu⁻¹ * φl)⁻¹) y = y := hMy _ (inv_mem hMφ)
      have h2 : toAbsoluteGalois p φl y = y := hl' _ ((hF φl).1 hφl.mem) (hDl.mapsTo hφl.mem_D)
      rw [e, map_mul, AlgEquiv.mul_apply, h1, h2]
  obtain ⟨χ, hopen, hsplit, hIuχ⟩ :=
    existsTwoPrimeSplitCharacter_holds p U hU SQ vu vl n stableQ pQ clQ vuc vuS hn vlS vlo hμ hkum
  let r : F.toSubgroup →* U :=
    ((toAbsoluteGalois p).toMonoidHom.comp F.toSubgroup.subtype).codRestrict U (fun g => (hF g).1 g.2)
  have hrc : Continuous r := Continuous.subtype_mk ((toAbsoluteGalois p).continuous.comp continuous_subtype_val) _
  have lift : ∀ σ : U, ∀ g : 𝔾 p, toAbsoluteGalois p g = σ → ∃ g' : F.toSubgroup, (g' : 𝔾 p) = g ∧ r g' = σ :=
    fun σ g hg => ⟨⟨g, (hF g).2 (hg ▸ σ.2)⟩, rfl, Subtype.ext hg⟩
  have r1 : ∀ g : F.toSubgroup, toAbsoluteGalois p g = 1 → χ (r g) = 1 := fun g h => by
    rw [show r g = 1 from Subtype.ext h, map_one]
  have tot : ∀ a, ∃ g : F.toSubgroup, (g : 𝔾 p) ∈ (gu • Place.ofQ p vu).I ∧ χ (r g) = a := by
    intro a
    obtain ⟨σ, hσI, hσa⟩ := hIuχ a
    obtain ⟨g, hgI, hg⟩ := hIu.surjOn hσI
    obtain ⟨g', rfl, e⟩ := lift σ g hg
    exact ⟨g', hgI, by rw [e, hσa]⟩
  refine ⟨⟨χ.comp r, fun a => ?_, ?_, r1⟩, tot, ?_⟩
  · obtain ⟨g, -, hg⟩ := tot a
    exact ⟨g, hg⟩
  · rw [← MonoidHom.comap_ker]
    exact hopen.preimage hrc
  · intro w hw g hg
    obtain ⟨v', -, ⟨g0, h0, rfl⟩, hD, -, -⟩ := hin.Place_IsFixed_exists_qPlace (hSfix _ (hpP hw))
    have hv' : v' ∈ SQ := by
      have := hst g0⁻¹ (hF1 _ (by simp [h0])) _ (hpP hw)
      rwa [inv_smul_smul] at this
    exact hsplit v' hv' (r g) (hD.mapsTo hg)

end ArtinGaloisProofs.GrunwaldWangCharacter
