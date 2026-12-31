import Gln.ArtinConjecture.AllFieldsProofs.EveryField.GrunwaldWang.CharacterExtension
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.GrunwaldWangOddPrime
open ArtinSoluble ArtinSoluble.PoitouTate₃

variable {p : ℕ} [hp : Fact p.Prime]

theorem epsMod_inv_of {x : GQ} (h : epsMod p x = 1) : epsMod p x⁻¹ = 1 := by
  calc epsMod p x⁻¹ = epsMod p x⁻¹ * epsMod p x := by rw [h, mul_one]
    _ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]

theorem grunwald_wang_totallyComplex (hp2 : p ≠ 2) {U : Subgroup GQ} (hU : IsOpen (U : Set GQ)) (hc : ∀ g : GQ, g * Qb.conj * g⁻¹ ∉ U)
    (P : Set QPlace) (hPf : (QPlace.char '' P).Finite) (hPs : ∀ u ∈ U, ∀ v ∈ P, u • v ∈ P)
    (x : QPlace → GQ → ZMod (p ^ 1)) (hx : ∀ v ∈ P, Z1 (triv p) (v.D ⊓ U) (x v))
    (hconj : ∀ v ∈ P, ∀ u ∈ U, ∀ a ∈ v.D ⊓ U, x (u • v) (u * a * u⁻¹) = x v a) :
    ∃ h : GQ → ZMod (p ^ 1), Z1 (triv p) U h ∧ ∀ v ∈ P, ∀ a ∈ v.D ⊓ U, h a = x v a := by
  classical
  obtain ⟨inv, I⟩ := ClassicalResults.poitouTate p
  let Lp : Finset ℕ := insert p hPf.toFinset
  have hLp : ∀ ℓ ∈ Lp, ℓ.Prime := by
    intro ℓ h
    rcases Finset.mem_insert.1 h with rfl | h
    · exact hp.out
    · obtain ⟨v, -, rfl⟩ := hPf.mem_toFinset.1 h; exact v.char_prime
  have hPL : ∀ v ∈ P, v.char ∈ Lp := fun v hv => Finset.mem_insert_of_mem (hPf.mem_toFinset.2 ⟨v, hv, rfl⟩)
  have hpL : p ∈ Lp := Finset.mem_insert_self _ _
  obtain ⟨κ0, _, f0, -, hf0⟩ := exists_reps U hU Lp hLp
  have out0 : ∀ j ∈ InertiaOutsidePlaces U f0, ratCyclotomicCharacter p j = 1 := by
    rintro j ⟨-, w, hw, hj⟩
    refine Cheb.padicCyclotomicCharacter_inertia (v := w) (fun e => ?_) hj
    obtain ⟨k, u, hu, e'⟩ := hf0 w (by rw [e]; exact hpL)
    exact hw k u hu e'
  have : Finite (UnramifiedOutsideCocycles p U f0) := PoitouTate₃.GreenbergWiles₃.finite_Z hU (PoitouTate₃.GreenbergWiles₃.mod_res (isDual U).right (triv_of out0) torsion_zmod_prime_pow_one_smul_eq_zero)
  have ev : ∀ᶠ j in PoitouTate₃.GreenbergWiles₃.fil U (InertiaOutsidePlaces U f0), ∀ z : UnramifiedOutsideCocycles p U f0, z.1 j = 0 :=
    Filter.eventually_all.2 fun z => z.2.2
  obtain ⟨⟨N1, hN1⟩, -⟩ := PoitouTate₃.GreenbergWiles₃.ev_fil.1 ev
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    ((N1.isOpen.inter (kerEps p).isOpen).inter hU) ⟨⟨N1.one_mem, (kerEps p).one_mem⟩, U.one_mem⟩
  have hWU : ∀ {j}, j ∈ W → j ∈ U := fun hj => (hW hj).2
  have hWe : ∀ {j}, j ∈ W → epsMod p j = 1 := fun hj => (hW hj).1.2
  have hWN : ∀ {j}, j ∈ W → j ∈ N1 := fun hj => (hW hj).1.1
  choose σ hσB _hσI hσF using fun q : GQ ⧸ W.toSubgroup => GQ.chebotarev (U := W.toSubgroup) W.isOpen q.out (Lp.sup id)
  obtain ⟨ι, _, v, -, hv2, hv3⟩ := exists_orbit_representatives_places U (Sum.elim f0 σ)
  have hL : QLevel p U v := ⟨hU, hc, hv3, fun w hw => by
    obtain ⟨k, u, hu, e⟩ := hf0 w (by rw [hw]; exact hpL)
    obtain ⟨i, u', hu', e'⟩ := hv2 (Sum.inl k)
    have e'' : u' • v i = f0 k := e'
    exact ⟨i, u * u', U.mul_mem hu hu', by rw [mul_smul, e'']; exact e⟩⟩
  have K : ∀ Y : GQ → ZMod (p ^ 1), Z1 (tw (ratCyclotomicCharacter p) (ZMod (p ^ 1))) U Y → (∀ j ∈ InertiaOutsidePlaces U v, Y j = 0) →
      (∀ i, ¬ (v i ∈ P) → OneCoboundary (tw (ratCyclotomicCharacter p) (ZMod (p ^ 1))) ((v i).D ⊓ U) Y) →
      OneCoboundary (tw (ratCyclotomicCharacter p) (ZMod (p ^ 1))) U Y := by
    intro Y hY hQ hB
    have h0 : ∀ j ∈ InertiaOutsidePlaces U f0, Y j = 0 := by
      rintro j ⟨hjU, w, hw, hj⟩
      by_cases hS : ∃ i, ∃ g ∈ U, g • v i = w
      · obtain ⟨i, g, hg, rfl⟩ := hS
        have hcL : (v i).char ∉ Lp := fun hm => by
          obtain ⟨k, u, hu, e⟩ := hf0 (g • v i) (by rw [QPlace.char_smul]; exact hm)
          exact hw k u hu e
        obtain ⟨m, hm⟩ := hB i fun h => hcL (hPL _ h)
        have hj' : g⁻¹ * j * g ∈ (v i).I := QPlace.mem_I_smul.1 hj
        have hne : (v i).char ≠ p := fun e => hcL (e ▸ hpL)
        have he : epsMod p (g⁻¹ * j * g) = 1 := epsMod_of (Cheb.padicCyclotomicCharacter_inertia hne hj')
        have hb : g⁻¹ * j * g ∈ (v i).D ⊓ U :=
          ⟨(v i).I_le_D hj', U.mul_mem (U.mul_mem (U.inv_mem hg) hjU) hg⟩
        have y0 : Y (g⁻¹ * j * g) = 0 := by rw [hm _ hb, mu_apply, he, one_mul, sub_self]
        have := conj_zero hY hg hb.2 he y0
        simpa [mul_assoc] using this
      · exact hQ j ⟨hjU, w, fun i g hg e => hS ⟨i, g, hg, e⟩, hj⟩
    have zY : PoitouTate₃.GreenbergWiles₃.res U Y ∈ UnramifiedOutsideCocycles p U f0 := PoitouTate₃.GreenbergWiles₃.res_mem (fun m => by rw [mu_apply, map_one, one_mul]) hY h0
    have inv0 : ∀ a ∈ U, ∀ j ∈ W, Y (a * j) = Y a := fun a ha j hj => by
      have yj : Y j = 0 := hN1 ⟨j, hWU hj⟩ (hWN hj) ⟨_, zY⟩
      rw [hY.cyc a ha j (hWU hj), yj, map_zero, add_zero]
    have van : ∀ g ∈ U, epsMod p g = 1 → Y g = 0 := by
      intro g hg he
      obtain ⟨w0, e⟩ := QuotientGroup.mk_out_eq_mul W.toSubgroup g
      obtain ⟨φ, hφ⟩ := (σ (g : GQ ⧸ W.toSubgroup)).exists_isFrob
      have h1 : φ⁻¹ * (g : GQ ⧸ W.toSubgroup).out ∈ W := hσF _ φ hφ
      obtain ⟨i, u, hu, eu⟩ := hv2 (Sum.inr (g : GQ ⧸ W.toSubgroup))
      have eu' : u • v i = σ (g : GQ ⧸ W.toSubgroup) := eu
      have hch : Lp.sup id < (v i).char := by
        rw [← QPlace.char_smul u (v i), eu']; exact hσB _
      have hTi : v i ∉ P := fun h => absurd hch (not_lt.2 (Finset.le_sup (f := id) (hPL _ h)))
      obtain ⟨m, hm⟩ := hB i hTi
      rw [e] at h1
      have hw0 : (w0 : GQ) ∈ W := w0.2
      have hφ' : φ = g * w0 * (φ⁻¹ * (g * w0))⁻¹ := by group
      have hφU : φ ∈ U := by
        rw [hφ']; exact U.mul_mem (U.mul_mem hg (hWU hw0)) (U.inv_mem (hWU h1))
      have hφe : epsMod p φ = 1 := by
        rw [hφ', map_mul, map_mul, he, hWe hw0, epsMod_inv_of (hWe h1), one_mul, one_mul]
      have hφD : φ ∈ (σ (g : GQ ⧸ W.toSubgroup)).D := hφ.mem_D
      rw [← eu'] at hφD
      have hbD : u⁻¹ * φ * u ∈ (v i).D ⊓ U := by
        refine ⟨?_, U.mul_mem (U.mul_mem (U.inv_mem hu) hφU) hu⟩
        have := QPlace.mem_D_smul.1 hφD
        exact this
      have hbe : epsMod p (u⁻¹ * φ * u) = 1 := by
        rw [map_mul, map_mul, hφe, mul_one, ← map_mul, inv_mul_cancel, map_one]
      have yb : Y (u⁻¹ * φ * u) = 0 := by rw [hm _ hbD, mu_apply, hbe, one_mul, sub_self]
      have yφ : Y φ = 0 := by simpa [mul_assoc] using conj_zero hY hu hbD.2 hbe yb
      have hj' : φ⁻¹ * g ∈ W := by
        have : φ⁻¹ * g = (φ⁻¹ * (g * w0)) * (w0 : GQ)⁻¹ := by group
        rw [this]; exact W.mul_mem h1 (W.inv_mem hw0)
      rw [show g = φ * (φ⁻¹ * g) by group, inv0 φ hφU _ hj', yφ]
    let χU : U →* ZMod (p ^ 1) := (epsMod p).comp U.subtype
    obtain ⟨m, hm⟩ := Aux.coboundary_of_vanish hp2 χU (h := fun a : U => Y a)
      (fun a b => by simpa [mu_apply, χU] using hY.cyc a a.2 b b.2) (fun g hg => van g g.2 hg)
    exact ⟨m, fun a ha => by rw [mu_apply]; exact hm ⟨a, ha⟩⟩
  let xT : ι → GQ → ZMod (p ^ 1) := fun i => if v i ∈ P then x (v i) else 0
  have hxT : ∀ i, Z1 (triv p) ((v i).D ⊓ U) (xT i) := fun i => by
    by_cases h : v i ∈ P
    · simp only [xT, if_pos h]; exact hx _ h
    · simp only [xT, if_neg h]; exact Z1.zero
  obtain ⟨h, hz, hh⟩ := solve I hU hL (fun i => v i ∈ P) xT hxT K
  refine ⟨h, hz, fun w hw a ha => ?_⟩
  obtain ⟨k, u, hu, e⟩ := hf0 w (hPL w hw)
  obtain ⟨i, u', hu', e'⟩ := hv2 (Sum.inl k)
  have e'' : u' • v i = f0 k := e'
  obtain ⟨g, hgU, hgv⟩ : ∃ g ∈ U, g • v i = w := ⟨u * u', U.mul_mem hu hu', by rw [mul_smul, e'']; exact e⟩
  have hvi : v i ∈ P := by
    have := hPs g⁻¹ (U.inv_mem hgU) w hw
    rwa [← hgv, inv_smul_smul] at this
  have hb : g⁻¹ * a * g ∈ (v i).D ⊓ U := by
    refine ⟨?_, U.mul_mem (U.mul_mem (U.inv_mem hgU) ha.2) hgU⟩
    have h1 := ha.1
    rw [← hgv] at h1
    exact QPlace.mem_D_smul.1 h1
  have h2 := hh i hvi _ hb
  simp only [xT, if_pos hvi] at h2
  have c1 := conj_triv hz hgU hb.2
  rw [show g * (g⁻¹ * a * g) * g⁻¹ = a by group] at c1
  rw [c1, h2, ← hconj _ hvi g hgU _ hb, hgv, show g * (g⁻¹ * a * g) * g⁻¹ = a by group]

end ArtinAllFieldsProofs.GrunwaldWangOddPrime
