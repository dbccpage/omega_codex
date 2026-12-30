import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.EquationCountInvariants.LiftExistence

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinAllFieldsProofs.CandidateLiftErased
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFieldsProofs.ErasingExistenceDerivation ArtinAllFieldsProofs.LocalErasingSmoothness ArtinAllFieldsProofs.ErasingSubstitution

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ}

theorem ker_le_of_small {R T : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing T] (π : R →+* T)
    (S : Ideal R) (h : ∀ y, π y = 0 → Ideal.Quotient.mk (maximalIdeal R * RingHom.ker π) y ∈
      S.map (Ideal.Quotient.mk (maximalIdeal R * RingHom.ker π))) : RingHom.ker π ≤ S := by
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal R) (IsNoetherian.noetherian _)
    (le_of_eq (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm) fun y hy => ?_
  have h' := Ideal.mem_comap.2 (h y hy)
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at h'
  rwa [smul_eq_mul]

theorem countGoal (O : Type) [CommRing O] [IsScal p O] : ArtinAllFieldsProofs.ErasingExistenceDerivation.CountGoalSym (E := E) (F := F) (n := n) O := by
  classical
  intro L 𝔠 hv hS _ Z hZ 𝔭 hq hcl _ hle a var π hC hX
  let cl := conditionLocalIdeal O (n := n) { 𝔠 with cut := 𝔠.cut ⊔ Z }
  let A := 𝕃 O F n ⧸ cl
  let T := 𝕃 O F n ⧸ conditionLocalIdeal O 𝔠
  have : IsCNL T := isCNL_quotient_cloc hcl hq
  have : IsCNL A := isCNL_quotient_cloc (hle.trans (Ideal.comap_mono hcl)) (hq.comap _)
  have : AnalyticLocalRing O T := anal_quotient_of_completeNoetherianLocal
  have : AnalyticLocalRing O A := anal_quotient_of_completeNoetherianLocal
  have lA := AnalyticLocalRing.loc (O := O) (B := A)
  have fT : Fact (conditionLocalIdeal O (n := n) 𝔠 ≠ ⊤) := ⟨Ideal.Quotient.nontrivial_iff.1 (inferInstanceAs (Nontrivial T))⟩
  have fA : Fact (cl ≠ ⊤) := ⟨Ideal.Quotient.nontrivial_iff.1 (inferInstanceAs (Nontrivial A))⟩
  let PS := MvPowerSeries (Fin a) A
  have : IsCNL PS := Smo.isCNL_ps₂
  have su : Function.Surjective π := pi_surjective L 𝔠 hv Z hZ 𝔭 hq hcl hle a var π hC hX
  let J : Ideal PS := maximalIdeal PS * RingHom.ker π
  have hJ : J ≤ RingHom.ker π := Ideal.mul_le_right
  have : Nontrivial (PS ⧸ J) := Ideal.Quotient.nontrivial_iff.2 fun e =>
    RingHom.ker_ne_top π (top_le_iff.1 (e ▸ hJ))
  let B := PS ⧸ J
  have : IsCNL B := isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have : IsLocalHom (algebraMap O B) := ⟨fun c hu => by
    have := IsLocalHom.of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    have h' : IsUnit (algebraMap O PS c) := IsUnit.of_map (Ideal.Quotient.mk J) _ hu
    rw [MvPowerSeries.algebraMap_apply] at h'
    have h := h'.map (MvPowerSeries.constantCoeff (R := A))
    rw [MvPowerSeries.constantCoeff_C] at h
    exact (isUnit_map_iff (algebraMap O A) c).1 h⟩
  have : AnalyticLocalRing O B := AnalyticLocalRing.of_isCNL
  let f : B →+* T := Ideal.Quotient.lift J π fun x hx => hJ hx
  have fmk (x : PS) : f (Ideal.Quotient.mk J x) = π x := rfl
  have fsu : Function.Surjective f := fun u => (su u).elim fun x hx => ⟨_, (fmk x).trans hx⟩
  have fl : IsLocalHom f := local_of_surj fsu
  have small (b : B) (hb : ¬ IsUnit b) (x : B) (hx : f x = 0) : b * x = 0 := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_mul (fun u => hb (u.map _)) hx
  let Cₐ : A →ₐ[O] PS := { toRingHom := MvPowerSeries.C, commutes' := fun c => (MvPowerSeries.algebraMap_apply).symm }
  let gc : 𝕃 O F n →ₐ[O] B := (Ideal.Quotient.mkₐ O J).comp (Cₐ.comp (Ideal.Quotient.mkₐ O cl))
  let gT : 𝕃 O F n →ₐ[O] T := Ideal.Quotient.mkₐ O (conditionLocalIdeal O 𝔠)
  have lT : IsLocalHom gT := ⟨fun x u => (Rep.localMk (K := conditionLocalIdeal O (n := n) 𝔠)).1 x u⟩
  have lc : IsLocalHom gc := (Ser.isLocalHom_iff gc).2 fun i u => by
    have := IsLocalHom.of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    have h := (IsUnit.of_map (Ideal.Quotient.mk J) (MvPowerSeries.C (Ideal.Quotient.mk cl (Ser.X O i))) u).map
      (MvPowerSeries.constantCoeff (R := A))
    rw [MvPowerSeries.constantCoeff_C] at h
    exact Ser.X_mem i ((Rep.localMk (K := cl)).1 _ h)
  let Pc := (uL O F n).map gc
  let P := (uL O F n).map gT
  have forgetConfiguration (x : 𝕃 O F n) : f (gc x) = gT ((eraseLoc O n Z).hom O x) := by
    show π (MvPowerSeries.C (Ideal.Quotient.mk cl x)) = _
    rw [hC]; rfl
  have coc (b) : Pc.co b = gc (Ser.X O b) := coord_map_universalLocal gc b
  have coT (b) : P.co b = gT (Ser.X O b) := coord_map_universalLocal gT b
  have fco (b) : f (Pc.co b) = gT ((eraseLoc O n Z).co b) := by rw [coc, forgetConfiguration, erase_X]
  have mP (b) : P.co b ∈ maximalIdeal T := coT b ▸ Rep.X_mem gT b
  have mPc (b) : Pc.co b ∈ maximalIdeal B := coc b ▸ Rep.X_mem gc b
  have kc : cl ≤ RingHom.ker gc := fun x hx => by
    show Ideal.Quotient.mk J (MvPowerSeries.C (Ideal.Quotient.mk cl x)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero, map_zero]
  have kT : conditionLocalIdeal O 𝔠 ≤ RingHom.ker gT := fun x hx => Ideal.Quotient.eq_zero_iff_mem.2 hx
  have ey (v : WildPrime F) (g) (i k : Fin (n + 1)) (hA : ¬ Across (Z v) i.1 k.1) :
      f ((Pc.c v g).y i k) = (P.c v g).y i k := by
    have h := (fco (.c v g (.y i k))).trans (show _ = P.co (.c v g (.y i k)) by rw [eraseLoc_co_y, if_neg hA, coT])
    change f (((Pc.c v g).y - 1) i k) = ((P.c v g).y - 1) i k at h
    simpa [Matrix.one_apply, apply_ite f] using h
  have base : Base O 𝔠 Z f Pc P :=
    { odd := fun v t => (hv.tie v t).1
      sym := hS
      hZ := hZ
      surj := fsu
      small := small
      baseCandidateIsLoc := (locs_le_ker_iff_isLoc gc).1 ((locs_le_cloc_cond _).trans kc)
      loc := (locs_le_ker_iff_isLoc gT).1 ((locs_le_cloc_cond _).trans kT)
      equation_eq_zero₂ := fun r hr => by
        have h : r ∈ Cond.ideal O ({ 𝔠 with cut := 𝔠.cut ⊔ Z } : Cond F) Pc := Ideal.subset_span hr
        rw [← Cond.map_ideal, (Ideal.map_eq_bot_iff_le_ker _).2 (le_sup_right.trans kc)] at h
        exact h
      eqn := fun r hr => by
        have h : r ∈ Cond.ideal O 𝔠 P := Ideal.subset_span hr
        rw [← Cond.map_ideal, (Ideal.map_eq_bot_iff_le_ker _).2 (le_sup_right.trans kT)] at h
        exact h
      t := fun j => (fco (.t j)).trans (by rw [eraseLoc_co_of_ne Z _ (by simp), ← coT]; rfl)
      e := fun v g j => (fco (.c v g (.e j))).trans (by rw [eraseLoc_co_of_ne Z _ (by simp), ← coT]; rfl)
      y := ey }
  obtain ⟨o, fo, ho⟩ := base.exists_lift (p_mem O) mPc mP L
  choose oy hoy using fun x => Ideal.Quotient.mk_surjective (o x)
  let eq : Pos n 𝔠 Z ≃ Fin (nPos (n := n) 𝔠 Z) := Finite.equivFin _
  let ee : Fin (nPos (n := n) 𝔠 Z) → PS := fun j => oy (eq.symm j)
  refine ⟨_, ee, le_rfl, fun j => ?_, ?_⟩
  · rw [← fmk, hoy]; exact fo _
  refine le_trans ?_ fun r hr => Ideal.subset_span ⟨1, ?_, by rwa [one_mul]⟩
  swap
  · rw [Ideal.mem_comap, map_one, ← Ideal.eq_top_iff_one]
    have hq' : (𝔭.map (Ideal.Quotient.mk (conditionLocalIdeal O (n := n) 𝔠))).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
    exact hq'.ne_top
  refine ker_le_of_small π _ fun y hy => ?_
  let S : Ideal B := (Ideal.span (Set.range ee)).map (Ideal.Quotient.mk J)
  have hSf : S ≤ RingHom.ker f := Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => by
    show f (Ideal.Quotient.mk J (ee j)) = 0
    rw [hoy]; exact fo _))
  have : Nontrivial (B ⧸ S) := Ideal.Quotient.nontrivial_iff.2 fun e =>
    RingHom.ker_ne_top f (top_le_iff.1 (e ▸ hSf))
  let C := B ⧸ S
  have fS : Fact (S ≠ ⊤) := ⟨Ideal.Quotient.nontrivial_iff.1 inferInstance⟩
  have : IsCNL C := isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk S) Ideal.Quotient.mk_surjective
  let φ : B →ₐ[O] C := Ideal.Quotient.mkₐ O S
  have lφ : IsLocalHom φ := ⟨fun x u => (Rep.localMk (K := S)).1 x u⟩
  have : IsLocalHom (algebraMap O C) := ⟨fun c hu => by
    rw [← φ.commutes] at hu
    exact IsUnit.of_map (algebraMap O B) c (IsUnit.of_map φ _ hu)⟩
  have : AnalyticLocalRing O C := AnalyticLocalRing.of_isCNL
  have φo (x) : φ.toRingHom (o x) = 0 := by
    show Ideal.Quotient.mk S (o x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hoy x]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨eq x, congrArg oy (eq.symm_apply_apply x)⟩)
  let pv (x : Pos n 𝔠 Z) (g : Dec x.1.1.1) (hg : g = (L x.1.1).s ∨ ∃ j, g = (L x.1.1).g j) : B :=
    Ideal.Quotient.mk J (MvPowerSeries.X (var.symm ⟨.c x.1.1 g (.y x.1.2.1 x.1.2.2), ⟨_, g, _, _, rfl, x.2, hg⟩⟩))
  have fpv (x : Pos n 𝔠 Z) (g) (hg) : f (pv x g hg) = (P.c x.1.1 g).y x.1.2.1 x.1.2.2 := by
    show π _ = gT (((uL O F n).c x.1.1 g).y x.1.2.1 x.1.2.2)
    rw [hX, univLocal_offDiagonal_entry_eq_X x.1.1 g x.2.1, Equiv.apply_symm_apply]; rfl
  obtain ⟨ℓ, hloc, hco, hval⟩ := ho (fun x => pv x _ (.inl rfl)) (fun x j => pv x _ (.inr ⟨j, rfl⟩))
    (fun x => fpv x _ (.inl rfl)) (fun x j => fpv x _ (.inr ⟨j, rfl⟩)) φ.toRingHom Ideal.Quotient.mk_surjective φo
  let Q := (cand Pc ℓ).map φ
  have coQ (b) : Q.co b = φ ((cand Pc ℓ).co b) := by
    show ((cand Pc ℓ).map φ).co b = _
    conv_lhs => rw [← Rep.loc_of_co (cand Pc ℓ), Rep.loc_map_of, Rep.loc_co_of]
  have mQ (b) : Q.co b ∈ maximalIdeal C := by rw [coQ]; exact fun u => hco b (IsUnit.of_map φ _ u)
  let h : 𝕃 O F n →ₐ[O] C := Q.hom O
  have hX' (b) : h (Ser.X O b) = φ ((cand Pc ℓ).co b) := by rw [← coQ]; exact Ser.ev_X mQ b
  have lh : IsLocalHom h := (Ser.isLocalHom_iff h).2 fun b => by rw [hX', ← coQ]; exact mQ b
  have mh : (uL O F n).map h = Q := Loc.map_hom mQ
  have kh : conditionLocalIdeal O 𝔠 ≤ RingHom.ker h := by
    refine sup_le ((locs_le_ker_iff_isLoc h).2 (mh ▸ hloc)) ((Ideal.map_eq_bot_iff_le_ker _).1 ?_)
    rw [Cond.map_ideal, mh, ← Cond.map_ideal, show 𝔠.ideal O (cand Pc ℓ) = ⊥ from
      (Ideal.span_eq_bot.2 fun r hr => base.eq_zero_of_eqn_candidate r hr), Ideal.map_bot]
  let hbar : T →+* C := Ideal.Quotient.lift (conditionLocalIdeal O 𝔠) h.toRingHom fun x hx => kh hx
  let ψ : PS →+* C := φ.toRingHom.comp (Ideal.Quotient.mk J)
  have key : φ.comp gc = h.comp ((eraseLoc O n Z).hom O) := by
    have : IsLocalHom (φ.comp gc) := Rep.local_comp _ _
    refine Ser.hom_ext _ _ fun b => ?_
    show φ (gc (Ser.X O b)) = h ((eraseLoc O n Z).hom O (Ser.X O b))
    rw [← coc, erase_X]
    rcases b with b | j | ⟨v, g, ⟨i, k⟩ | j⟩
    · rw [eraseLoc_co_of_ne Z _ (by simp), hX']; rfl
    · rw [eraseLoc_co_of_ne Z _ (by simp), hX']; rfl
    · rw [eraseLoc_co_y]
      split_ifs with hA
      · have ne : i ≠ k := fun e => not_across_self _ i.1 (by subst e; exact hA)
        rw [map_zero]
        show φ (((Pc.c v g).y - 1) i k) = 0
        rw [Matrix.sub_apply, base.c_erased hA, Matrix.one_apply_ne ne, sub_zero, map_zero]
      · rw [hX']
        show φ (((Pc.c v g).y - 1) i k) = φ ((mat Pc ℓ v g - 1) i k)
        rw [Matrix.sub_apply, Matrix.sub_apply, base.mat_keep hA]
    · rw [eraseLoc_co_of_ne Z _ (by simp), hX']; rfl
  have eC (x : A) : ψ (MvPowerSeries.C x) = hbar (π (MvPowerSeries.C x)) := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hC]
    exact congrArg (fun F : 𝕃 O F n →ₐ[O] C => F x) key
  have eX (i : Fin a) : ψ (MvPowerSeries.X i) = hbar (π (MvPowerSeries.X i)) := by
    obtain ⟨v, g, j, k, e, hF, hg⟩ := (var i).2
    rw [hX]
    show φ (Ideal.Quotient.mk J (MvPowerSeries.X i)) = h (Ser.X O (var i).1)
    have ev : pv ⟨(v, j, k), hF⟩ g hg = Ideal.Quotient.mk J (MvPowerSeries.X i) :=
      congrArg (fun x => Ideal.Quotient.mk J (MvPowerSeries.X x)) ((Equiv.symm_apply_eq var).2 (Subtype.ext e.symm))
    rw [e, hX']
    show φ _ = φ ((mat Pc ℓ v g - 1) j k)
    rw [Matrix.sub_apply, Matrix.one_apply_ne hF.1, sub_zero, ent_free (x := ⟨(v, j, k), hF⟩), ← ev]
    rcases hg with rfl | ⟨r, rfl⟩
    · rw [(hval ⟨(v, j, k), hF⟩).1]
    · rw [(hval ⟨(v, j, k), hF⟩).2 r]
  have mX (i : Fin a) : ψ (MvPowerSeries.X i) ∈ maximalIdeal C := by
    intro u0
    have u : IsUnit (Ideal.Quotient.mk J (MvPowerSeries.X i)) := IsUnit.of_map φ _ u0
    have := IsLocalHom.of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    have := (IsUnit.of_map (Ideal.Quotient.mk J) (MvPowerSeries.X i) u).map (MvPowerSeries.constantCoeff (R := A))
    simp at this
  have := Smo.ps_ext ψ (hbar.comp π) mX eC eX y
  change φ (Ideal.Quotient.mk J y) = hbar (π y) at this
  rw [hy, map_zero] at this
  exact Ideal.Quotient.eq_zero_iff_mem.1 this

end ArtinAllFieldsProofs.CandidateLiftErased
