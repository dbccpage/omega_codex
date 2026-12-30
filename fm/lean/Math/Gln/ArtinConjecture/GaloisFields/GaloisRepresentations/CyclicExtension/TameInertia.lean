import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.GaloisSide
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R ArtinGalois.ReciprocityTheoremAssembly Filter Topology
noncomputable section
namespace ArtinGaloisProofs.r14_0
variable {p : ℕ} [Fact p.Prime] {w : Place p}

theorem fix_roots (hS : SIn) (hw : w.IsFixed) : ∃ v : QPlace, w.char = Germ.const v.char ∧
    Set.MapsTo (toAbsoluteGalois p) w.I v.I ∧
    ∀ g, w.tame g = 0 → ∀ k, toAbsoluteGalois p g (Qb.root p v.char k) = Qb.root p v.char k := by
  obtain ⟨v, hv, ⟨a, ha, rfl⟩, -, hI, -⟩ := hS.Place_IsFixed_exists_qPlace hw
  refine ⟨v, hv, hI.mapsTo, fun g hg k => ?_⟩
  obtain ⟨hc, hs⟩ := Qb.limFun_kummer_spec (p := p) (fun _ => v.char) fun _ => v.char_prime
  set f := limFun p fun _ => Qb.kummer p v.char with hf
  have e : (a • Place.ofQ p v).tame = f := Place.Aux.tame_eq a _
  rw [e] at hg
  have key : toAbsoluteGalois p g (Qb.root p v.char k) =
      Qb.zeta (p ^ k) ^ (PadicInt.toZModPow k (f g)).val * Qb.root p v.char k := by
    refine (denseRange_ofSeq p).induction_on (p := fun g => toAbsoluteGalois p g (Qb.root p v.char k) =
      Qb.zeta (p ^ k) ^ (PadicInt.toZModPow k (f g)).val * Qb.root p v.char k) g ?_ fun s => ?_
    · have h1 : IsLocallyConstant fun g : 𝔾 p => toAbsoluteGalois p g (Qb.root p v.char k) :=
        (GQ.isLocallyConstant_apply _).comp_continuous (toAbsoluteGalois p).continuous
      have h2 : IsLocallyConstant fun g : 𝔾 p =>
          Qb.zeta (p ^ k) ^ (PadicInt.toZModPow k (f g)).val * Qb.root p v.char k :=
        ((Qb.isLocallyConstant_toZModPow k).comp_continuous hc).comp
          fun b => Qb.zeta (p ^ k) ^ b.val * Qb.root p v.char k
      exact isOpen_compl_iff.1 ((h1.prodMk h2) {x | x.1 = x.2}ᶜ)
    · obtain ⟨m, h3, h4⟩ := ((eventually_apply_ultralimit (GQ.isLocallyConstant_apply (Qb.root p v.char k)) s).and
        (eventually_apply_ultralimit (Qb.isLocallyConstant_toZModPow k) fun m => Qb.kummer p v.char (s m))).exists
      rw [toAbsGaloisRat_ofSeq, hs, ← h3, ← h4]
      exact Qb.kummer_spec _ _ _
  simpa [hg] using key

theorem pi_eq_one (hS : SIn) (hw : Tame w) {F : LimitField p} {n : ℕ} (C : Cyc F (p ^ n)) (σ : F.toSubgroup)
    (hI : (σ : 𝔾 p) ∈ w.I) (h0 : w.tame σ = 0) : C.π σ = 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨v, hv, hm, hfix⟩ := fix_roots hS hw.1
  have hl : v.char ≠ p := fun e => hw.2 (by show w.char = _; rw [hv, e])
  set S : Subgroup (𝔾 p) := C.π.ker.map F.toSubgroup.subtype with hS
  have hSo : IsOpen (S : Set (𝔾 p)) := by
    rw [hS, Subgroup.coe_map]; exact F.isOpen.isOpenMap_subtype_val _ C.opn
  set M : Subgroup GQ := S.map (toAbsoluteGalois p).toMonoidHom with hM
  have hMo : IsOpen (M : Set GQ) := by
    have hq := S.quotient_finite_of_isOpen hSo
    have : M.FiniteIndex := ⟨fun h => Subgroup.index_ne_zero_of_finite (H := S)
      (Nat.eq_zero_of_zero_dvd
        (h ▸ Subgroup.index_map_dvd S (f := (toAbsoluteGalois p).toMonoidHom) toAbsGaloisRat_surjective))⟩
    refine Subgroup.isOpen_of_isClosed_of_finiteIndex _ ?_
    exact ((Subgroup.isClosed_of_isOpen S hSo).isCompact.image (toAbsoluteGalois p).continuous).isClosed
  obtain ⟨N, hN, eN⟩ := GQ.exists_field hMo
  obtain ⟨e, he, H⟩ := FrobeniusInertiaGalois₂.wild v.isMaximal v.char_prime v.char_mem N
  have e0 : e ≠ 0 := fun h => v.char_prime.ne_one (by simpa [h] using he)
  obtain ⟨k, e', hc, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd e0 p hp.ne_one
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (v.char : Qb) (Nat.pos_of_ne_zero e0)
  set g := toAbsoluteGalois p (σ : 𝔾 p) with hg
  have gI : g ∈ v.I := hm hI
  have hr : g (Qb.root p v.char k) = Qb.root p v.char k := hfix _ h0 k
  have r0 : Qb.root p v.char k ≠ 0 := Qb.root_ne_zero v.char_prime.ne_zero k
  have z0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow e0] at hz
    exact v.char_prime.ne_zero (by exact_mod_cast hz.symm)
  have hy : (z ^ e' / Qb.root p v.char k) ^ p ^ k = 1 := by
    rw [div_pow, ← pow_mul, mul_comm e', hz, Qb.root_pow,
      div_self (by exact_mod_cast v.char_prime.ne_zero)]
  have hgy : g (z ^ e') = z ^ e' := by
    have := QPlace.apply_root_of_mem_I gI
      (((Nat.coprime_primes hp v.char_prime).2 (Ne.symm hl)).pow_left k) hy
    rw [map_div₀, hr, div_left_inj' r0] at this
    exact this
  have hgz : (g ^ e') z = z := by
    rw [QPlace.pow_apply_of_mem_I gI he hz, div_pow, ← map_pow, hgy,
      div_self (pow_ne_zero _ z0), one_mul]
  obtain ⟨b, hb⟩ := H z hz _ (pow_mem gI e') hgz
  rw [eN, hM, hg, ← map_pow, ← map_pow] at hb
  obtain ⟨s, hs, hse⟩ := hb
  obtain ⟨s, hs1, rfl⟩ := hs
  have hpow : C.π σ ^ (e' * v.char ^ b) = 1 := by
    have h1 : C.π (s⁻¹ * σ ^ (e' * v.char ^ b)) = 1 := C.fixed _ (by
      change toAbsoluteGalois p (s : 𝔾 p) = _ at hse
      simp [map_mul, map_inv, hse, pow_mul])
    rw [map_mul, map_inv, MonoidHom.mem_ker.1 hs1, inv_one, one_mul, map_pow] at h1
    exact h1
  have hcard : C.π σ ^ p ^ n = 1 := by
    have := pow_card_eq_one' (x := C.π σ)
    simpa using this
  refine (pow_eq_one_iff_of_coprime ?_).1 ⟨hpow, hcard⟩
  exact ((((Nat.Prime.coprime_iff_not_dvd hp).2 hc).symm).mul_left
    (((Nat.coprime_primes v.char_prime hp).2 hl).pow_left b)).pow_right n

theorem exists_tau (hS : SIn) {D : Setting p} {n : ℕ} (hn : 0 < n) (C : Cyc D.F (p ^ n)) (hs : Spl D w)
    (hT : C.TotRam w) :
    ∃ τ : D.GK, w.IsTau D.K τ ∧ C.π ⟨τ, D.K_le_F τ.2⟩ = .ofAdd 1 := by
  have hw : w ∉ pPlaces p := hs.1.2
  have hp : p.Prime := Fact.out
  obtain ⟨g, hgI, hg⟩ := hT (.ofAdd 1)
  have hgK : (g : 𝔾 p) ∈ D.K := D.K1_le_K (hs.2 ⟨w.I_le_D hgI, g.2⟩)
  obtain ⟨t, ht⟩ := Place.exists_isTau D.K hw
  obtain ⟨a, ha⟩ := ht.2 g ⟨hgI, hgK⟩
  let tF : D.F.toSubgroup := ⟨t, D.K_le_F ht.1.2⟩
  let T : Subgroup (𝔾 p) := ((Subgroup.zpowers (C.π tF)).comap C.π).map D.F.toSubgroup.subtype
  have hTo : IsOpen (T : Set (𝔾 p)) := by
    have : IsOpen (((Subgroup.zpowers (C.π tF)).comap C.π : Subgroup D.F.toSubgroup) : Set D.F.toSubgroup) :=
      Subgroup.isOpen_mono (fun x hx => by
        simp [Subgroup.mem_comap, MonoidHom.mem_ker.1 hx]) C.opn
    simp only [T, Subgroup.coe_map]
    exact D.F.isOpen.isOpenMap_subtype_val _ this
  obtain ⟨s, ⟨hsI, hsT⟩, hse⟩ := Cheb.exists_tame_eq_mul (τ := t) w (Place.eps_eq_one_of_mem_I hw ht.1.1)
    (H := w.I ⊓ T) (w.isClosed_I.inter (Subgroup.isClosed_of_isOpen T hTo))
    ⟨ht.1.1, tF, Subgroup.mem_zpowers _, rfl⟩ a
  obtain ⟨sF, hsF, rfl⟩ := hsT
  have h0 : w.tame ((sF⁻¹ * g : D.F.toSubgroup) : 𝔾 p) = 0 := by
    have h := w.tame_mul (sF : 𝔾 p) ((sF : 𝔾 p)⁻¹ * g)
    have hsI' : (sF : 𝔾 p) ∈ w.I := hsI
    rw [mul_inv_cancel_left, Place.eps_eq_one_of_mem_I hw hsI'] at h
    change w.tame (sF : 𝔾 p) = _ at hse
    rw [hse, ha, mul_comm a] at h
    simpa using h
  have h1 := pi_eq_one hS hs.1 C (sF⁻¹ * g) (w.I.mul_mem (w.I.inv_mem hsI) hgI) h0
  rw [map_mul, map_inv, inv_mul_eq_one] at h1
  have hmem : C.π g ∈ Submonoid.powers (C.π tF) := mem_powers_iff_mem_zpowers.2 (h1 ▸ hsF)
  obtain ⟨u, hu⟩ := hmem
  rw [hg] at hu
  have hu' : IsUnit (u : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff]
    refine (PadicInt.norm_le_one _).eq_of_not_lt fun h => ?_
    obtain ⟨j, rfl⟩ : p ∣ u := by
      have := (PadicInt.norm_int_lt_one_iff_dvd (p := p) (u : ℤ)).1 (by simpa using h)
      exact_mod_cast this
    have e1 : ((p * j : ℕ) : ZMod (p ^ n)) * (C.π tF).toAdd = 1 := by
      have := congrArg Multiplicative.toAdd hu
      simpa [toAdd_pow, nsmul_eq_mul] using this
    have e2 := congrArg (ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p)) e1
    rw [map_mul, map_natCast, map_one, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul] at e2
    exact zero_ne_one e2
  refine ⟨⟨t ^ u, D.K.toSubgroup.pow_mem ht.1.2 u⟩, ⟨⟨w.I.pow_mem ht.1.1 u, D.K.toSubgroup.pow_mem ht.1.2 u⟩,
    fun σ hσ => ?_⟩, ?_⟩
  · change w.tame (t ^ u) ∣ _
    rw [Cheb.tame_pow w (Place.eps_eq_one_of_mem_I hw ht.1.1) u]
    exact hu'.mul_left_dvd.2 (ht.2 σ hσ)
  · rw [← hu]
    exact map_pow C.π tF u

end ArtinGaloisProofs.r14_0
