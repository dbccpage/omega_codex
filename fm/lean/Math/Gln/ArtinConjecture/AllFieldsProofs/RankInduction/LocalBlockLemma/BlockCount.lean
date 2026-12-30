import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalBlockLemma.LiftExistence
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalBlockLemma.FromCountAndTangent

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinAllFieldsProofs.BlockCountTangentBound
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFieldsProofs.ErasingExistenceDerivation ArtinAllFieldsProofs.LocalErasingSmoothness ArtinAllFieldsProofs.ErasingSubstitution ArtinAllFieldsProofs.LocalBlockTriangular ArtinAllFieldsProofs.CandidateLiftErased


theorem ker_le_of_small {R T : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing T] (π : R →+* T)
    (S : Ideal R) (h : ∀ y, π y = 0 → Ideal.Quotient.mk (maximalIdeal R * RingHom.ker π) y ∈
      S.map (Ideal.Quotient.mk (maximalIdeal R * RingHom.ker π))) : RingHom.ker π ≤ S := by
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal R) (IsNoetherian.noetherian _)
    (le_of_eq (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm) fun y hy => ?_
  have h' := Ideal.mem_comap.2 (h y hy)
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at h'
  rwa [smul_eq_mul]

theorem blockCountGoal : ArtinAllFieldsProofs.LocalBlockLemma.BlockCountGoal := by
  classical
  intro p _ O _ _ D n b hb L Zt 𝔭 Pq hle a var π hC hX
  have hq := Pq.prime
  have hcl := Pq.le
  let cl := ArtinAllFieldsProofs.LocalBlockTriangular.K0 O D n b Zt
  let A := 𝕃 O D.K n ⧸ cl
  let T := 𝕃 O D.K n ⧸ (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt)
  have : IsCNL T := Smo.isCompleteNoetherianLocal_quotient_of_le le_sup_left hcl hq
  have : IsCNL A := Smo.isCompleteNoetherianLocal_quotient_of_le (le_sup_left.trans le_sup_left) (hle.trans (Ideal.comap_mono hcl)) (hq.comap _)
  have : AnalyticLocalRing O T := anal_quotient_of_completeNoetherianLocal
  have : AnalyticLocalRing O A := anal_quotient_of_completeNoetherianLocal
  have lA := AnalyticLocalRing.loc (O := O) (B := A)
  have fT : Fact ((locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt) ≠ ⊤) := ⟨Ideal.Quotient.nontrivial_iff.1 (inferInstanceAs (Nontrivial T))⟩
  have fA : Fact (cl ≠ ⊤) := ⟨Ideal.Quotient.nontrivial_iff.1 (inferInstanceAs (Nontrivial A))⟩
  let PS := MvPowerSeries (Fin a) A
  have : IsCNL PS := Smo.isCNL_ps₂
  have su : Function.Surjective π := pi_surjective_blk L Zt 𝔭 Pq hle a var π hC hX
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
  let gc : 𝕃 O D.K n →ₐ[O] B := (Ideal.Quotient.mkₐ O J).comp (Cₐ.comp (Ideal.Quotient.mkₐ O cl))
  let gT : 𝕃 O D.K n →ₐ[O] T := Ideal.Quotient.mkₐ O ((locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt))
  have lT : IsLocalHom gT := ⟨fun x u => (Rep.localMk (K := (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt))).1 x u⟩
  have lc : IsLocalHom gc := (Ser.isLocalHom_iff gc).2 fun i u => by
    have := IsLocalHom.of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    have h := (IsUnit.of_map (Ideal.Quotient.mk J) (MvPowerSeries.C (Ideal.Quotient.mk cl (Ser.X O i))) u).map
      (MvPowerSeries.constantCoeff (R := A))
    rw [MvPowerSeries.constantCoeff_C] at h
    exact Ser.X_mem i ((Rep.localMk (K := cl)).1 _ h)
  let Pc := (uL O D.K n).map gc
  let P := (uL O D.K n).map gT
  have forgetConfiguration (x : 𝕃 O D.K n) : f (gc x) = gT ((eraseLoc O n (Zer D b)).hom O x) := by
    show π (MvPowerSeries.C (Ideal.Quotient.mk cl x)) = _
    rw [hC]; rfl
  have coc (c) : Pc.co c = gc (Ser.X O c) := coord_map_universalLocal gc c
  have coT (c) : P.co c = gT (Ser.X O c) := coord_map_universalLocal gT c
  have fco (c) : f (Pc.co c) = gT ((eraseLoc O n (Zer D b)).co c) := by rw [coc, forgetConfiguration, erase_X]
  have mP (c) : P.co c ∈ maximalIdeal T := coT c ▸ Rep.X_mem gT c
  have mPc (c) : Pc.co c ∈ maximalIdeal B := coc c ▸ Rep.X_mem gc c
  have kc : cl ≤ RingHom.ker gc := fun x hx => by
    show Ideal.Quotient.mk J (MvPowerSeries.C (Ideal.Quotient.mk cl x)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero, map_zero]
  have kT : (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt) ≤ RingHom.ker gT := fun x hx => Ideal.Quotient.eq_zero_iff_mem.2 hx
  have ey (v : WildPrime D.K) (g) (i k : Fin (n + 1)) (hA : ¬ Across (Zer D b v) i.1 k.1) :
      f ((Pc.c v g).y i k) = (P.c v g).y i k := by
    have h := (fco (.c v g (.y i k))).trans (show _ = P.co (.c v g (.y i k)) by rw [eraseLoc_co_y, if_neg hA, coT])
    change f (((Pc.c v g).y - 1) i k) = ((P.c v g).y - 1) i k at h
    simpa [Matrix.one_apply, apply_ite f] using h
  have inK (x : 𝕃 O D.K n) (hx : x ∈ (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt)) (hx' : x ∈ ArtinAllFieldsProofs.LocalBlockTriangular.K0 O D n b Zt) : gc x = 0 := kc hx'
  have base : BlockCandidateLiftData D n b f Pc P :=
    { surj := fsu
      small := small
      candidateIsLoc := (locs_le_ker_iff_isLoc gc).1 ((le_sup_left.trans le_sup_left : locs O D.K n ≤ cl).trans kc)
      loc := (locs_le_ker_iff_isLoc gT).1 ((le_sup_left : locs O D.K n ≤ (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt)).trans kT)
      ce := fun v g i k hA => by
        show gc (((uL O D.K n).c v g).y i k) = 0
        exact kc ((le_sup_right : ArtinAllFieldsProofs.LocalBlockTriangular.acrossL O D n b ≤ cl) (Ideal.subset_span ⟨v, g, i, k, hA, rfl⟩))
      pz := fun v g i k o hA => by
        show gT (((uL O D.K n).c v g).y i k) = 0
        exact kT ((le_sup_left.trans (le_sup_left.trans le_sup_right) : blockTriIdeal O D n b ≤ (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt))
          (Ideal.subset_span (BlockTri.tri v g i k o (wt_none hA))))
      equation_eq_zero₂ := fun r hr => by
        have h : r ∈ Ideal.span {r | BlockTri D b Pc r} := Ideal.subset_span hr
        rw [← map_blockTri (uL O D.K n) gc, (Ideal.map_eq_bot_iff_le_ker _).2
          (show Ideal.span {r | BlockTri D b (uL O D.K n) r} ≤ RingHom.ker gc from
            (le_sup_left.trans (le_sup_left.trans (le_sup_right.trans le_sup_left)) : blockTriIdeal O D n b ≤ cl).trans kc)] at h
        exact h
      t := fun j => (fco (.t j)).trans (by rw [eraseLoc_co_of_ne (Zer D b) _ (by simp), ← coT]; rfl)
      e := fun v g j => (fco (.c v g (.e j))).trans (by rw [eraseLoc_co_of_ne (Zer D b) _ (by simp), ← coT]; rfl)
      y := ey }
  obtain ⟨o, fo, ho⟩ := base.exists_lift (p_mem O) mPc mP L
  choose oy hoy using fun x => Ideal.Quotient.mk_surjective (o x)
  let eq : Pos D n b ≃ Fin (nPos (n := n) (blk D b) (Zer D b)) := Finite.equivFin _
  let ee : Fin (nPos (n := n) (blk D b) (Zer D b)) → PS := fun j => oy (eq.symm j)
  refine ⟨_, ee, le_rfl, fun j => ?_, ?_⟩
  · rw [← fmk, hoy]; exact fo _
  refine le_trans ?_ fun r hr => Ideal.subset_span ⟨1, ?_, by rwa [one_mul]⟩
  swap
  · rw [Ideal.mem_comap, map_one, ← Ideal.eq_top_iff_one]
    have hq' : (𝔭.map (Ideal.Quotient.mk ((locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt)))).IsPrime :=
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
  let pv (x : Pos D n b) (g : Dec x.1.1.1) (hg : g = (L x.1.1).s ∨ ∃ j, g = (L x.1.1).g j) : B :=
    Ideal.Quotient.mk J (MvPowerSeries.X (var.symm ⟨.c x.1.1 g (.y x.1.2.1 x.1.2.2), ⟨_, g, _, _, rfl, x.2, hg⟩⟩))
  have fpv (x : Pos D n b) (g) (hg) : f (pv x g hg) = (P.c x.1.1 g).y x.1.2.1 x.1.2.2 := by
    show π _ = gT (((uL O D.K n).c x.1.1 g).y x.1.2.1 x.1.2.2)
    rw [hX, univLocal_offDiagonal_entry_eq_X x.1.1 g x.2.1, Equiv.apply_symm_apply]; rfl
  obtain ⟨ℓ, hloc, hco, hval⟩ := ho (fun x => pv x _ (.inl rfl)) (fun x j => pv x _ (.inr ⟨j, rfl⟩))
    (fun x => fpv x _ (.inl rfl)) (fun x j => fpv x _ (.inr ⟨j, rfl⟩)) φ.toRingHom Ideal.Quotient.mk_surjective φo
  let Q := (cand Pc ℓ).map φ
  have coQ (c) : Q.co c = φ ((cand Pc ℓ).co c) := by
    show ((cand Pc ℓ).map φ).co c = _
    conv_lhs => rw [← Rep.loc_of_co (cand Pc ℓ), Rep.loc_map_of, Rep.loc_co_of]
  have mQ (c) : Q.co c ∈ maximalIdeal C := by rw [coQ]; exact fun u => hco c (IsUnit.of_map φ _ u)
  let h : 𝕃 O D.K n →ₐ[O] C := Q.hom O
  have hX' (c) : h (Ser.X O c) = φ ((cand Pc ℓ).co c) := by rw [← coQ]; exact Ser.ev_X mQ c
  have lh : IsLocalHom h := (Ser.isLocalHom_iff h).2 fun c => by rw [hX', ← coQ]; exact mQ c
  have mh : (uL O D.K n).map h = Q := Loc.map_hom mQ
  have cb : (cand Pc ℓ).block D b = Pc.block D b := by
    ext v g i k
    · rfl
    · rfl
    · simp only [Loc.block]
      split_ifs
      · simp only [toMat_apply, Matrix.submatrix_apply, cand, mat_keep (across_blk hb v _ _)]
      · simp only [Matrix.transpose_apply, toMat_apply, Matrix.submatrix_apply, cand, mat_keep (across_blk hb v _ _)]
  have kG : (blks O D).map (gL O D n b) ≤ RingHom.ker h := by
    have : IsLocalHom (φ.comp gc) := Rep.local_comp _ _
    have : IsLocalHom (gL O D n b) := (Ser.isLocalHom_iff _).2 fun a => by
      rw [gL_X hb]; exact Rep.block_mem D univLocal_coord_mem_maximalIdeal hb a
    have : IsLocalHom (h.comp (gL O D n b)) := Rep.local_comp _ _
    have : IsLocalHom ((φ.comp gc).comp (gL O D n b)) := Rep.local_comp _ _
    have e : h.comp (gL O D n b) = (φ.comp gc).comp (gL O D n b) := by
      refine Ser.hom_ext _ _ fun a => ?_
      rw [AlgHom.comp_apply, AlgHom.comp_apply, gL_X hb, ← Rep.blk_co_map, ← Rep.blk_co_map]
      have e1 := block_map (b := b) (uL O D.K n) h.toRingHom
      have e2 := block_map (b := b) (uL O D.K n) (φ.comp gc).toRingHom
      have e3 := block_map (b := b) (cand Pc ℓ) φ.toRingHom
      have e4 := block_map (b := b) Pc φ.toRingHom
      change (((uL O D.K n).block D b).map h.toRingHom).co a = (((uL O D.K n).block D b).map (φ.comp gc).toRingHom).co a
      rw [← e1, ← e2]
      change (((uL O D.K n).map h).block D b).co a = ((Pc.map φ).block D b).co a
      rw [mh]
      change (((cand Pc ℓ).map φ.toRingHom).block D b).co a = ((Pc.map φ.toRingHom).block D b).co a
      rw [e3, e4, cb]
    refine Ideal.map_le_iff_le_comap.2 fun x hx => ?_
    show h (gL O D n b x) = 0
    have := DFunLike.congr_fun e x
    simp only [AlgHom.comp_apply] at this
    rw [this, kc ((le_sup_right.trans le_sup_left : (blks O D).map (gL O D n b) ≤ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt).trans
      (le_sup_right.trans le_sup_left) (Ideal.mem_map_of_mem _ hx)), map_zero]
  have kB : blockTriIdeal O D n b ≤ RingHom.ker h := by
    rw [← Ideal.map_eq_bot_iff_le_ker, blockTriIdeal, map_blockTri (uL O D.K n) h, mh, ← map_blockTri (cand Pc ℓ) φ,
      show Ideal.span {r | BlockTri D b (cand Pc ℓ) r} = ⊥ from Ideal.span_eq_bot.2 fun r hr => base.eq_zero_of_blockTri_candidate r hr,
      Ideal.map_bot]
  have kt : localParameterIdeal O D n Zt ≤ RingHom.ker h := Ideal.span_le.2 (by
    rintro _ ⟨j, hj, rfl⟩
    show h ((uL O D.K n).t j) = 0
    have e : h ((uL O D.K n).t j) = φ (gc ((uL O D.K n).t j)) := congrArg (fun P : Loc D.K n C => P.t j) mh
    rw [e, kc ((le_sup_right.trans (le_sup_right.trans le_sup_left) : localParameterIdeal O D n Zt ≤ cl) (Ideal.subset_span ⟨j, hj, rfl⟩)),
      map_zero])
  have kh : (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt) ≤ RingHom.ker h :=
    sup_le ((locs_le_ker_iff_isLoc h).2 (mh ▸ hloc)) (sup_le (sup_le kB kG) kt)
  let hbar : T →+* C := Ideal.Quotient.lift ((locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt)) h.toRingHom fun x hx => kh hx
  let ψ : PS →+* C := φ.toRingHom.comp (Ideal.Quotient.mk J)
  have key : φ.comp gc = h.comp ((eraseLoc O n (Zer D b)).hom O) := by
    have : IsLocalHom (φ.comp gc) := Rep.local_comp _ _
    refine Ser.hom_ext _ _ fun c => ?_
    show φ (gc (Ser.X O c)) = h ((eraseLoc O n (Zer D b)).hom O (Ser.X O c))
    rw [← coc, erase_X]
    rcases c with c | j | ⟨v, g, ⟨i, k⟩ | j⟩
    · rw [eraseLoc_co_of_ne (Zer D b) _ (by simp), hX']; rfl
    · rw [eraseLoc_co_of_ne (Zer D b) _ (by simp), hX']; rfl
    · rw [eraseLoc_co_y]
      split_ifs with hA
      · have ne : i ≠ k := fun e => CandidateLiftErased.not_across_self _ i.1 (by subst e; exact hA)
        rw [map_zero]
        show φ (((Pc.c v g).y - 1) i k) = 0
        rw [Matrix.sub_apply, base.ce v g i k hA, Matrix.one_apply_ne ne, sub_zero, map_zero]
      · rw [hX']
        show φ (((Pc.c v g).y - 1) i k) = φ ((mat Pc ℓ v g - 1) i k)
        rw [Matrix.sub_apply, Matrix.sub_apply, mat_keep hA]
    · rw [eraseLoc_co_of_ne (Zer D b) _ (by simp), hX']; rfl
  have eC (x : A) : ψ (MvPowerSeries.C x) = hbar (π (MvPowerSeries.C x)) := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hC]
    exact congrArg (fun F : 𝕃 O D.K n →ₐ[O] C => F x) key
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

end ArtinAllFieldsProofs.BlockCountTangentBound
