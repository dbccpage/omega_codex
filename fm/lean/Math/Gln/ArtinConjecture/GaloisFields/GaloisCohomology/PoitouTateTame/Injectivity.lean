import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.PoitouTateTame.DualModulePairing
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open CharactersWithLocalConditions AutomorphyLiftingStatement ArtinGalois.Newton ArtinGaloisProofs.TamePoitouTateDuality
open scoped Pointwise NumberField
noncomputable section

theorem ArtinGalois.Newton.tamePoitouTateOfParts_holds : ArtinGalois.Newton.TamePoitouTateOfParts := by
  unfold TamePoitouTateOfParts PTTame
  intro ha hb p _ m β F X _ _ a ι _ Q E h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨ha p m β F X a ι Q E h1 h2 h3 h4 h5 h6 h7 h8 h9, hb p m β F X a ι Q E h1 h2 h3 h4 h5 h6 h7 h8 h9⟩

theorem ArtinGalois.Newton.tameShaPartOfShaTwoDuality_holds : ArtinGalois.Newton.TameShaPartOfShaTwoDuality := by
  unfold TameShaPartOfShaTwoDuality PTa ForallTamePoitouTateData
  intro hSha p _ m β F X _ _ a ι _ Q E hp2 hF hX ha1 hamul haC hQ hE hY c hc hloc
  have : FiniteDimensional ℚ F := hF
  obtain ⟨Na, ⟨fNa, -, haI⟩, haF⟩ := haC
  obtain ⟨hcz, Nc, ⟨fNc, -, hcI⟩, hcF⟩ := hc
  have : FiniteDimensional ℚ Na := fNa
  have : FiniteDimensional ℚ Nc := fNc
  have hpm : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have : FiniteDimensional ℚ (AutomorphyLiftingStatement.cyc (p ^ m)) := AutomorphyLiftingStatement.fd_cyc hpm
  obtain ⟨K, hK⟩ := exists_K (U := (Gal F : Set G) ∩ Gal Na ∩ Gal Nc ∩ Gal (AutomorphyLiftingStatement.cyc (p ^ m)))
    ((((ArtinSoluble.FrobeniusInertiaGalois₂.isOpen_Gal F).inter (ArtinSoluble.FrobeniusInertiaGalois₂.isOpen_Gal Na)).inter (ArtinSoluble.FrobeniusInertiaGalois₂.isOpen_Gal Nc)).inter
      (ArtinSoluble.FrobeniusInertiaGalois₂.isOpen_Gal _)) ⟨⟨⟨(Gal F).one_mem, (Gal Na).one_mem⟩, (Gal Nc).one_mem⟩, (Gal _).one_mem⟩
  set U : Subgroup G := Gal F with hU
  have hKU : ∀ k ∈ K, k ∈ U := fun k hk => (hK hk).1.1.1
  have haK : ∀ g ∈ U, ∀ k ∈ K, a (g * k) = a g := fun g hg k hk => haF g hg k ⟨hKU k hk, (hK hk).1.1.2⟩
  have hKe : ∀ k ∈ K, epm p m k = 1 := fun k hk => ArtinGaloisProofs.FiniteOrderAnnihilation.one_of_fix (hK hk).2
  have hcK : ∀ k ∈ K, k ∈ Gal Nc := fun k hk => (hK hk).1.2
  have hmax : ∀ i, (Q.P i).IsMaximal := fun i => (hQ.max i).1
  have := finite_placesAboveP p F
  let _ : Fintype (PlacesOfResidueChar p F ⊕ ι) := Fintype.ofFinite _
  set v := vv (p := p) (F := F) Q hmax with hvd
  have hv : NumberFieldLevel p U v := isLevel_of_primes_injective Q hmax (fun i => (hQ.max i).2) hQ.inj
  set ρ := ext1 U K.toSubgroup a with hρ
  set ρ' := ext1 U K.toSubgroup (dual p m a) with hρ'
  have hdual := isDual m U K a ha1 hamul haK hKe hX
  have eρ : ∀ g ∈ U, ρ g = a g := fun g hg => rho_eq U K a haK hg
  have eρ' : ∀ g ∈ U, ρ' g = dual p m a g := fun g hg => rho'_eq m U K a haK hKe hg
  have haI1 : ∀ P : Ideal CharactersWithLocalConditions.Zb, P.IsMaximal → (p : CharactersWithLocalConditions.Zb) ∉ P → ∀ t ∈ Ine P, t ∈ U → a t = a 1 := by
    intro P hPm hpP t ht htU
    have := haF 1 U.one_mem t ⟨htU, haI P hPm hpP ⟨ht, htU⟩⟩
    rwa [one_mul] at this
  have hTriv : ArtinSoluble.PoitouTate₃.Triv ρ (ArtinSoluble.PoitouTate₃.InertiaOutsidePlaces U v) := by
    intro j hj x
    obtain ⟨P, hPm, hpP, hjI, hjU⟩ := exists_inertia_of_mem_outsideInertia hv hj
    rw [eρ j hjU, haI1 P hPm hpP j hjI hjU, ha1]
  have hρ'I : ∀ P : Ideal CharactersWithLocalConditions.Zb, P.IsMaximal → (p : CharactersWithLocalConditions.Zb) ∉ P → ∀ t ∈ Ine P, t ∈ U → ∀ z, ρ' t z = z := by
    intro P hPm hpP t ht htU z
    rw [eρ' t htU]
    ext x
    rw [dual_apply, epm_eq_one_of_mem_inertia m hpP ht, one_mul,
      haI1 P hPm hpP t⁻¹ ((Ine P).inv_mem ht) (U.inv_mem htU), ha1]
  have hSel : ∀ h' ∈ ArtinSoluble.PoitouTate₃.SelmerCocycles₃ ρ' U (ArtinSoluble.PoitouTate₃.InertiaOutsidePlaces U v) (fun i => (v i).D ⊓ U) Finset.univ,
      ArtinSoluble.PoitouTate₃.OneCoboundary ρ' U (β • h') := by
    rintro y ⟨hyZ, hyJ, hyloc⟩
    obtain ⟨Ky, hyK⟩ := hyZ.sm
    have hcoc := hyZ.cyc
    have act := hdual.right.act
    have hy1 : y 1 = 0 := by
      have := hcoc 1 U.one_mem 1 U.one_mem
      rw [one_mul, act.one] at this
      exact left_eq_add.1 this
    have hZ1d : Z1d p m U (fun g => a g) y := fun g hg h hh x => by
      rw [hcoc g hg h hh, AddMonoidHom.add_apply, eρ' g hg, dual_apply]
    let T : Set G := {t | t ∈ U ∧ y t = 0 ∧ ∀ z, ρ' t z = z}
    have hTc : ∀ g ∈ U, ∀ t ∈ T, g * t * g⁻¹ ∈ T := by
      rintro g hg t ⟨htU, hyt, hρt⟩
      have hgi := U.inv_mem hg
      refine ⟨U.mul_mem (U.mul_mem hg htU) hgi, ?_, fun z => ?_⟩
      · rw [hcoc _ (U.mul_mem hg htU) _ hgi, hcoc _ hg _ htU, hyt, map_zero, add_zero, act.mul _ hg _ htU, hρt,
          ← hcoc _ hg _ hgi, mul_inv_cancel, hy1]
      · rw [act.mul _ (U.mul_mem hg htU) _ hgi, act.mul _ hg _ htU, hρt, ← act.mul _ hg _ hgi, mul_inv_cancel, act.one]
    have hTf : ∀ g ∈ U, ∀ t ∈ T, y (g * t) = y g := by
      rintro g hg t ⟨htU, hyt, -⟩
      rw [hcoc _ hg _ htU, hyt, map_zero, add_zero]
    have hIT : ∀ P : Ideal CharactersWithLocalConditions.Zb, P.IsMaximal → (p : CharactersWithLocalConditions.Zb) ∉ P → ((Ine P ⊓ U : Subgroup G) : Set G) ⊆ T := by
      intro P hPm hpP t ⟨ht, htU⟩
      by_cases hw : ∃ i, ∃ g ∈ U, g • v i = ⟨P, hPm⟩
      · obtain ⟨i, g, hg, e⟩ := hw
        have ht' : g⁻¹ * t * g ∈ (v i).I := by
          rw [← ArtinSoluble.QPlace.mem_I_smul, e]; exact ht
        have hpi : (p : CharactersWithLocalConditions.Zb) ∉ (v i).ideal := fun h => by
          have h1 := ArtinSoluble.QPlace.char_eq_of_mem (v := v i) (Fact.out : p.Prime) h
          rw [← ArtinSoluble.QPlace.char_smul g, e] at h1
          exact hpP (char_p_mem h1)
        have ht'U : g⁻¹ * t * g ∈ U := U.mul_mem (U.mul_mem (U.inv_mem hg) htU) hg
        have hρt' := hρ'I (v i).ideal (v i).isMaximal hpi _ ht' ht'U
        obtain ⟨m0, hm0⟩ := hyloc i (Finset.mem_univ _)
        have hyt' : y (g⁻¹ * t * g) = 0 := by
          rw [hm0 _ ⟨(v i).I_le_D ht', ht'U⟩, hρt', sub_self]
        have := hTc g hg _ ⟨ht'U, hyt', hρt'⟩
        have e2 : g * (g⁻¹ * t * g) * g⁻¹ = t := by group
        rwa [e2] at this
      · push Not at hw
        refine ⟨htU, hyJ t ⟨htU, ⟨P, hPm⟩, hw, ht⟩, hρ'I P hPm hpP t ht htU⟩
    have hC1S : C1S F (fun P => (p : CharactersWithLocalConditions.Zb) ∈ P) y :=
      unramifiedCochain_of_conj_stable F _ y Ky (fun g hg k hk => hyK g k hk) T (fun t ht => ht.1) hTc hTf
        (fun P hPm hS => hIT P hPm hS)
    have hφ : ∀ i, ∀ x ∈ E i, y (Q.φ i) x = 0 := by
      intro i x hx
      have := hmax i
      obtain ⟨hdec, he⟩ := frob_facts m (hQ.max i).2 (hQ.frob i) (hQ.norm i)
      have hφU : Q.φ i ∈ U := by simpa using U.inv_mem (hQ.frob i).1
      have hφD : Q.φ i ∈ Dec (Q.P i) := by simpa using (Dec (Q.P i)).inv_mem hdec
      have heps : epm p m (Q.φ i) = 1 := by
        have h1 := ArtinGaloisProofs.FiniteOrderAnnihilation.cyclotomicCharModPow_mul (p := p) m (Q.φ i) (Q.φ i)⁻¹
        rwa [mul_inv_cancel, he, mul_one, cyclotomicMod_one, eq_comm] at h1
      obtain ⟨m0, hm0⟩ := hyloc (Sum.inr i) (Finset.mem_univ _)
      have hmem : Q.φ i ∈ (v (Sum.inr i)).D ⊓ U := ⟨by rw [ArtinSoluble.QPlace.D_eq]; exact hφD, hφU⟩
      rw [hm0 _ hmem, AddMonoidHom.sub_apply, eρ' _ hφU, dual_apply, heps, one_mul,
        hE i x hx _ ⟨hdec, (hQ.frob i).1⟩, sub_self]
    obtain ⟨f, hf⟩ := hY y hZ1d hC1S hφ
    refine ⟨f, fun g hg => ?_⟩
    ext x
    rw [Pi.smul_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul, hf g hg x, AddMonoidHom.sub_apply, eρ' g hg, dual_apply]
  have hcf1 : ∀ g ∈ U, ∀ k ∈ U ⊓ K.toSubgroup, ∀ h ∈ U, c (g * k) h = c g h := fun g hg k hk h hh => by
    have := hcF g hg h hh k ⟨hk.1, hcK k hk.2⟩ 1 ⟨U.one_mem, (Gal Nc).one_mem⟩
    rwa [mul_one] at this
  have hcf2 : ∀ g ∈ U, ∀ h ∈ U, ∀ k ∈ U ⊓ K.toSubgroup, c g (h * k) = c g h := fun g hg h hh k hk => by
    have := hcF g hg h hh 1 ⟨U.one_mem, (Gal Nc).one_mem⟩ k ⟨hk.1, hcK k hk.2⟩
    rwa [mul_one] at this
  have houter : ∀ g ∈ U, ∀ k ∈ U ⊓ K.toSubgroup,
      ext1 U K.toSubgroup (c (g * k)) = ext1 U K.toSubgroup (c g) := fun g hg k hk =>
    ext1_congr U K.toSubgroup fun h hh => hcf1 g hg k hk h hh
  set c' : G → G → X := ext1 U K.toSubgroup (fun g => ext1 U K.toSubgroup (c g)) with hc'
  have hc'eq : ∀ g ∈ U, ∀ h ∈ U, c' g h = c g h := fun g hg h hh => by
    rw [hc', ext1_eq houter hg, ext1_eq (hcf2 g hg) hh]
  have hZ2 : ArtinSoluble.PoitouTate₃.Z2 ρ U c' := by
    refine ⟨⟨K, ext1_fac houter, fun g => ?_⟩, fun g hg h hh k hk => ?_⟩
    · obtain ⟨d, hd, e⟩ := ext1_mem U K.toSubgroup (fun g => ext1 U K.toSubgroup (c g)) g
      rw [hc', e]
      exact ext1_fac (hcf2 d hd)
    · have := hcz g hg h hh k hk
      simp only [ArtinSoluble.PoitouTate₃.d2]
      rw [eρ g hg, hc'eq h hh k hk, hc'eq _ (U.mul_mem hg hh) k hk, hc'eq g hg _ (U.mul_mem hh hk), hc'eq g hg h hh]
      calc (a g) (c h k) - c (g * h) k + c g (h * k) - c g h
          = ((a g) (c h k) + c g (h * k)) - (c (g * h) k + c g h) := by abel
        _ = 0 := by rw [this, sub_self]
  have hqS : ∀ j ∈ ArtinSoluble.PoitouTate₃.InertiaOutsidePlaces U v, j ∈ Gal Nc := by
    rintro j ⟨hjU, w, hw, hjI⟩
    refine hcI w.ideal w.isMaximal (fun hS => ?_) ⟨hjI, hjU⟩
    rcases hS with h | ⟨i, g, hg, e⟩
    · obtain ⟨i, g, hg, e⟩ := hv.over_p w (ArtinSoluble.QPlace.char_eq_of_mem (Fact.out : p.Prime) h)
      exact hw i g hg e
    · exact hw (Sum.inr i) g hg (ArtinSoluble.QPlace.ext e.symm)
  have hIsRightInvariantTwoCochainOn : ArtinSoluble.PoitouTate₃.IsRightInvariantTwoCochainOn U (ArtinSoluble.PoitouTate₃.InertiaOutsidePlaces U v) c' := by
    intro g hg h hh j hj
    have hjU : j ∈ U := hj.1
    rw [hc'eq _ (U.mul_mem hg hjU) h hh, hc'eq g hg _ (U.mul_mem hh hjU), hc'eq g hg h hh]
    have e1 := hcF g hg h hh j ⟨hjU, hqS j hj⟩ 1 ⟨U.one_mem, (Gal Nc).one_mem⟩
    have e2 := hcF g hg h hh 1 ⟨U.one_mem, (Gal Nc).one_mem⟩ j ⟨hjU, hqS j hj⟩
    rw [mul_one] at e1 e2
    exact ⟨e1, e2⟩
  have hBd2 : ∀ i, ArtinSoluble.PoitouTate₃.IsContinuousCoboundary2 ρ ((v i).D ⊓ U) c' := by
    intro i
    obtain ⟨z, ⟨Nz, fNz, hzF⟩, hz⟩ := hloc (v i).ideal (v i).isMaximal (S_vv_holds Q hmax i)
    have : FiniteDimensional ℚ Nz := fNz
    obtain ⟨Kz, hKz⟩ := exists_K (ArtinSoluble.FrobeniusInertiaGalois₂.isOpen_Gal Nz) (Gal Nz).one_mem
    have hzf : ∀ g ∈ AutomorphyLiftingStatement.loc F (v i).ideal, ∀ k ∈ AutomorphyLiftingStatement.loc F (v i).ideal ⊓ Kz.toSubgroup, z (g * k) = z g :=
      fun g hg k hk => hzF g hg k ⟨hk.1, hKz hk.2⟩
    have hDl : ∀ g, g ∈ (v i).D ⊓ U → g ∈ AutomorphyLiftingStatement.loc F (v i).ideal := fun g hg =>
      ⟨MulAction.mem_stabilizer_iff.2 (congrArg ArtinSoluble.QPlace.ideal (MulAction.mem_stabilizer_iff.1 hg.1)), hg.2⟩
    refine ⟨ext1 (AutomorphyLiftingStatement.loc F (v i).ideal) Kz.toSubgroup z, ⟨Kz, ext1_fac hzf⟩, fun g hg h hh => ?_⟩
    rw [hc'eq g hg.2 h hh.2, hz g (hDl g hg) h (hDl h hh), ArtinSoluble.PoitouTate₃.d1, eρ g hg.2, ext1_eq hzf (hDl g hg),
      ext1_eq hzf (hDl h hh), ext1_eq hzf (hDl _ (((v i).D ⊓ U).mul_mem hg hh)), d1]
  obtain ⟨u, husm, hulev, hueq⟩ := hSha p X (X →+ ZMod (p ^ m)) (ZMod (p ^ m)) ρ ρ' (pair p m X) U
    (PlacesOfResidueChar p F ⊕ ι) v β hp2 hv hdual hTriv hSel c' hZ2 hIsRightInvariantTwoCochainOn hBd2
  obtain ⟨Ku, hKu⟩ := husm
  refine ⟨u, unramifiedCochain_of_conj_stable F (Q.S p F) u Ku (fun g _ k hk => hKu g k hk) (ArtinSoluble.PoitouTate₃.InertiaOutsidePlaces U v) (fun t ht => ht.1)
    (fun g hg t ht => conj_mem_outsideInertia₂ hg ht) (fun g hg t ht => hulev g hg t ht)
    (fun P hPm hS => inertia_subset_outsideInertia Q hmax hPm hS), fun g hg h hh => ?_⟩
  have := hueq g hg h hh
  rwa [hc'eq g hg h hh, ArtinSoluble.PoitouTate₃.d1, eρ g hg] at this
