import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.BlockDiagonalSmooth.LastExtension
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.BlockDiagonalSmooth.ErasedPoint
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.BlockDiagonalSmooth.SquareZeroPassage
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BlockDiagonalPoints
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal IsLocalRing Matrix Finset ArtinAllFieldsProofs.DecompositionCharFormalGroup ArtinAllFieldsProofs.LocalBlockTriangular

section
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n b : ℕ}

theorem local_of_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (f : S →+* T) (g : R →+* S)
    [IsLocalHom (f.comp g)] : IsLocalHom g :=
  ⟨fun a ha => IsUnit.of_map (f.comp g) a (ha.map f)⟩

theorem block_c (h : b + 2 * D.b ≤ n) {R : Type} [CommRing R] (P : Loc D.K n R) (v : DistinguishedWildPrimes D) (g : Dec v.1.1) (i k) :
    (P.block D b).c v g i k = W P.t (up v.1.1) (sh b i) (sh b k) * (P.c v.1 g).y (sh b i) (sh b k) := by
  rw [← triangleWeightedMatrix_apply]
  simp only [Loc.block, tm]
  split_ifs
  · exact congrFun₂ (Summands₂.toMat_sub h _) i k
  · exact congrFun₂ (Summands₂.toMat_sub h (P.c v.1 g).yᵀ) k i

theorem blk_one {A : Type} [CommRing A] [IsLocalRing A] {B : Blk D A} (hm : ∀ a, B.co a ∈ maximalIdeal A)
    (mul : ∀ (v : DistinguishedWildPrimes D) (g g' : Dec v.1.1), B.c v (g * g') = B.c v g * B.c v g') (v : DistinguishedWildPrimes D) : B.c v 1 = 1 := by
  have e : (residue A).mapMatrix (B.c v 1) = 1 := by
    ext i k
    have := (residue_eq_zero_iff _).2 (hm (.c v 1 i k))
    simp only [Blk.co, Matrix.sub_apply, map_sub, sub_eq_zero] at this
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, this, Matrix.one_apply, apply_ite (residue A), map_one, map_zero]
  have u : IsUnit (B.c v 1) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    refine IsUnit.of_map (residue A) _ ?_
    rw [RingHom.map_det, e, det_one]; exact isUnit_one
  exact u.mul_eq_left.1 (by rw [← mul, one_mul])

theorem natCast_ne_zero {R : Type} [CommRing R] [IsLocalRing R] [IsDomain R] (hp : (p : R) ∈ maximalIdeal R) (p0 : (p : R) ≠ 0)
    {m : ℕ} (hm : m ≠ 0) : (m : R) ≠ 0 := by
  obtain ⟨k, m', hd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p (Fact.out : p.Prime).ne_one
  rw [Nat.cast_mul, Nat.cast_pow]
  refine mul_ne_zero (pow_ne_zero _ p0) fun h0 => ?_
  have e := Nat.gcd_eq_gcd_ab p m'
  rw [((Fact.out : p.Prime).coprime_iff_not_dvd.2 hd).gcd_eq_one] at e
  have e' := congrArg (Int.cast : ℤ → R) e
  push_cast at e'
  rw [h0, zero_mul, add_zero] at e'
  exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 (e' ▸ Ideal.mul_mem_right _ _ hp))
end

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n b : ℕ}

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem blockDiagonalSmoothOverBlocks_of_le (h : b + 2 * D.b ≤ n) : BlockDiagonalSmoothOverBlocks O D n b := by
  intro Zt 𝔮 hq
  classical
  have q := hq.prime.comap (erase O n (Zer D b))
  have m := ErasedPointMembership.le_comap h hq
  set 𝔭 := 𝔮.comap (erase O n (Zer D b)) with h𝔭
  set K := K0 O D n b Zt with hK
  have lK : locs O D.K n ≤ K := le_sup_left.trans le_sup_left
  have jK : blockTriangularLocalIdeal O D n b Zt ≤ K := le_sup_right.trans le_sup_left
  have aK : acrossL O D n b ≤ K := le_sup_right
  have bK : blockTriIdeal O D n b ≤ K := (le_sup_left.trans le_sup_left).trans jK
  have tK : localParameterIdeal O D n Zt ≤ K := le_sup_right.trans jK
  have l : blks O D ≤ K.comap (gL O D n b) := Ideal.map_le_iff_le_comap.1 ((le_sup_right.trans le_sup_left).trans jK)
  have : IsCNL (𝕃 O D.K n ⧸ K) := Smo.isCompleteNoetherianLocal_quotient_of_le lK m q
  obtain ⟨N, π, sπ, hπ⟩ := Smo.pres (f := gL O D n b) l
  refine Smo.of_pres q m l π sπ hπ fun l' hl => ?_
  have : 𝔭.IsPrime := q
  have : IsDomain (𝕃 O D.K n ⧸ 𝔭) := Ideal.Quotient.isDomain 𝔭
  have : IsCNL (𝕃 O D.K n ⧸ 𝔭) := Smo.isCompleteNoetherianLocal_quotient_of_le (lK.trans m) le_rfl q
  set φ := Ideal.Quotient.factor m
  have sφ : Function.Surjective φ := Ideal.Quotient.factor_surjective m
  set mk := Ideal.Quotient.mkₐ O K
  have smk : Function.Surjective mk := Ideal.Quotient.mk_surjective
  have lmk : IsLocalHom mk := ⟨(IsLocalHom.of_surjective mk.toRingHom smk).1⟩
  set mkA := Ideal.Quotient.mkₐ O (blks O D)
  have smA : Function.Surjective mkA := Ideal.Quotient.mk_surjective
  have lmA : IsLocalHom mkA := ⟨(IsLocalHom.of_surjective mkA.toRingHom smA).1⟩
  set P := (uL O D.K n).map mk with hPdef
  set Bk := (uB O D).map mkA
  have hm (a : LCo D.K n) : P.co a ∈ maximalIdeal (𝕃 O D.K n ⧸ K) := by
    rw [hPdef, Rep.loc_co_map]
    exact fun u => (mem_maximalIdeal _).1 (univLocal_coord_mem_maximalIdeal a) (IsUnit.of_map mk _ u)
  have hP : IsLoc P := (locs_le_ker_iff_isLoc mk).1 fun x hx => Ideal.Quotient.eq_zero_iff_mem.2 (lK hx)
  have hB : IsBlk O Bk := (blks_le_ker_iff_isBlk mkA).1 fun x hx => Ideal.Quotient.eq_zero_iff_mem.2 hx
  have hBm (a : BlockCoordinate D) : Bk.co a ∈ maximalIdeal (𝔹 O D ⧸ blks O D) := by
    rw [Rep.blk_co_map, uB, Rep.blk_co_of]
    exact fun u => (mem_maximalIdeal _).1 (Ser.X_mem a) (IsUnit.of_map mkA _ u)
  have et (j : Fin n) : φ (P.t j) = Ideal.Quotient.mk 𝔭 ((uL O D.K n).t j) := rfl
  set c := ∏ j : Fin n, if b ≤ j.1 ∧ j.1 < b + 2 * D.b then φ (P.t j) else 1 with hc
  have c0 : c ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => by
    split_ifs with hj
    · rw [et, ne_eq, Ideal.Quotient.eq_zero_iff_mem, h𝔭, Ideal.mem_comap]
      rw [show erase O n (Zer D b) ((uL O D.K n).t j) = (uL O D.K n).t j from
        congrArg (fun L => L.t j) (ErasedPointMembership.erase_map (O := O) (D := D) (n := n) (b := b))]
      exact hq.whole j hj.1 hj.2
    · exact one_ne_zero
  obtain ⟨d, hd⟩ := (sφ.comp sπ) c
  simp only [Function.comp_apply] at hd
  let σ₁ := Step.σ (1 : 𝕃 O D.K n ⧸ 𝔭) hl d (c' := c) (by rw [one_mul, hd])
  let σ₂ := Step.σ c hl d (c' := c * c) (by rw [hd])
  have C₁ : IsCNL (Ext.SquareZeroExtensionRing (1 : 𝕃 O D.K n ⧸ 𝔭) hl) := Ext.extension_isCompleteNoetherianLocal
  have C₂ : IsCNL (Ext.SquareZeroExtensionRing c hl) := Ext.extension_isCompleteNoetherianLocal
  have C₃ : IsCNL (Ext.SquareZeroExtensionRing (c * c) hl) := Ext.extension_isCompleteNoetherianLocal
  have hπO : ∀ r : O, π (algebraMap O _ r) = algebraMap O (𝕃 O D.K n ⧸ K) r := fun r => by
    rw [MvPowerSeries.algebraMap_apply]
    exact (hπ (algebraMap O _ r)).trans (congrArg (Ideal.Quotient.mk K) ((gL O D n b).commutes r))
  let ρ₁ := Ext.ρₐ (u := (1 : 𝕃 O D.K n ⧸ 𝔭)) (hl := hl) O hπO
  have locU : IsLocalHom (algebraMap O (𝕃 O D.K n ⧸ K)) := ⟨fun a ha => by
    have := IsUnit.of_map mk (algebraMap O (𝕃 O D.K n) a) (by rwa [AlgHom.commutes])
    exact (ArtinAllFieldsProofs.DecompositionCharFormalGroup.local_L (O := O)).map_nonunit a this⟩
  have := ArtinAllFieldsProofs.DecompositionCharFormalGroup.local_L (O := O) (F := D.K) (n := n)
  have locE {u : 𝕃 O D.K n ⧸ 𝔭} : IsLocalHom (algebraMap O (Ext.SquareZeroExtensionRing u hl)) := ⟨fun a ha =>
    IsUnit.of_map (algebraMap O (𝕃 O D.K n ⧸ K)) a (by
      rw [← (Ext.ρₐ (u := u) (hl := hl) O hπO).commutes a]; exact ha.map _)⟩
  let c₁ : (𝔹 O D ⧸ blks O D) →+* Ext.SquareZeroExtensionRing (1 : 𝕃 O D.K n ⧸ 𝔭) hl := (Ext.ι 1 hl).comp MvPowerSeries.C
  have ec₁ (x : 𝔹 O D) : ρ₁ (c₁ (mkA x)) = mk (gL O D n b x) := (Ext.ρ_ι (1 : 𝕃 O D.K n ⧸ 𝔭) hl (MvPowerSeries.C (mkA x))).trans (hπ x)
  have lc : IsLocalHom ((ρ₁ : Ext.SquareZeroExtensionRing (1 : 𝕃 O D.K n ⧸ 𝔭) hl →+* (𝕃 O D.K n ⧸ K)).comp c₁) := ⟨fun a ha => by
    obtain ⟨x, rfl⟩ := smA a
    have ha : IsUnit (ρ₁ (c₁ (mkA x))) := ha
    rw [ec₁] at ha
    have : IsLocalHom (gL O D n b) := (Ser.isLocalHom_iff _).2 fun a => by rw [gL_X h]; exact Rep.block_mem D univLocal_coord_mem_maximalIdeal h a
    exact (IsUnit.of_map (gL O D n b) x (IsUnit.of_map mk _ ha)).map mkA⟩
  have hS : Shape b Zt P ((ρ₁ : Ext.SquareZeroExtensionRing (1 : 𝕃 O D.K n ⧸ 𝔭) hl →+* (𝕃 O D.K n ⧸ K)).comp c₁) Bk := by
    have X (a) : (uB O D).co a = Ser.X O a := by rw [uB, Rep.blk_co_of]
    have eB : (uB O D).map (gL O D n b) = (uL O D.K n).block D b := Blk.map_hom (Rep.block_mem D univLocal_coord_mem_maximalIdeal h)
    have z {r : 𝕃 O D.K n} (hr : r ∈ K) : mk r = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hr
    refine ⟨?_, fun v g i => ?_, fun v g i k => ?_, fun v g i k ne o => ?_, fun v g i o => ?_, fun v g j hg o => ?_, fun j hj => ?_⟩
    · refine Eq.trans ?_ (ec₁ _).symm
      exact congrArg mk (congrArg (fun B => B.w) eB).symm
    · refine Eq.trans ?_ (ec₁ _).symm
      exact congrArg mk (congrArg (fun B => B.δ v g i) eB).symm
    · refine Eq.trans ?_ (ec₁ _).symm
      show _ = mk (((uB O D).map (gL O D n b)).c v g i k)
      rw [eB, block_c h, map_mul]
      exact congrArg (· * _) (map_W (uL O D.K n).t mk.toRingHom _ _ _).symm
    · exact z (aK (Ideal.subset_span ⟨v, g, i, k, across_iff.2 ⟨ne, o⟩, rfl⟩))
    · exact sub_eq_zero.1 ((map_sub mk _ _).symm.trans (z (bK (Ideal.subset_span (.chr v g i (wt_none_iff.2 o))))))
    · exact z (bK (Ideal.subset_span (.tors v g j hg (edge_iff.2 o))))
    · exact z (tK (Ideal.subset_span ⟨j, hj, rfl⟩))
  have m0 {k : ℕ} (hk : k ≠ 0) : (k : 𝕃 O D.K n ⧸ 𝔭) ≠ 0 := by
    refine natCast_ne_zero (p := p) ?_ ?_ hk
    · rw [← map_natCast (algebraMap O (𝕃 O D.K n ⧸ 𝔭)) p]
      intro u
      rw [IsScalarTower.algebraMap_apply O (𝕃 O D.K n) (𝕃 O D.K n ⧸ 𝔭)] at u
      have := (IsLocalHom.of_surjective (algebraMap (𝕃 O D.K n) (𝕃 O D.K n ⧸ 𝔭)) Ideal.Quotient.mk_surjective).map_nonunit _ u
      exact (mem_maximalIdeal _).1 (IsScal.p_mem (p := p) (O := O)) (IsUnit.of_map _ _ this)
    · rw [← map_natCast (Ideal.Quotient.mk 𝔭) p, ne_eq, Ideal.Quotient.eq_zero_iff_mem, h𝔭, Ideal.mem_comap, map_natCast]
      exact hq.h0
  have sys (u : 𝕃 O D.K n ⧸ 𝔭) : Sys φ (Ext.ρ u hl) :=
    ⟨Step.ρ_surj sπ, fun w hw e he h0 => Step.inj sφ sπ hw e he h0, fun e h1 k hk e' => Step.one_of_pow sφ sπ h1 e' (m0 hk)⟩
  have hp : (p : Ext.SquareZeroExtensionRing (c * c) hl) ∈ maximalIdeal _ := fun u => by
    have := u.map (Ext.ρₐ (u := c * c) (hl := hl) O hπO)
    rw [map_natCast, ← map_natCast (algebraMap O (𝕃 O D.K n ⧸ K))] at this
    exact (mem_maximalIdeal _).1 (IsScal.p_mem (p := p) (O := O)) (IsUnit.of_map _ _ this)
  obtain ⟨Q, hQ, hQl, hQS⟩ := solve h D.f1 φ ρ₁ (Ext.ρ c hl) (Ext.ρ (c * c) hl) σ₁ σ₂
    (fun x => Step.ρ_σ x) (fun x => Step.ρ_σ x) c₁ hm hP hS (sys 1) (sys c) (sys (c * c)) hc c0
    (fun w a y hy hd' => Step.div sφ sπ hy (by rw [hd]; exact hd')) (fun w a y hy hd' => Step.div sφ sπ hy (by rw [hd]; exact hd')) hp
    hB.mul (blk_one hBm hB.mul) (fun v i k => isCont_iff_continuous.1 (hB.cont v i k)) hB.chr
  let ρ₃ := Ext.ρₐ (u := c * c) (hl := hl) O hπO
  have hQm (a : LCo D.K n) : Q.co a ∈ maximalIdeal (Ext.SquareZeroExtensionRing (c * c) hl) := fun u => by
    have := u.map ρ₃
    rw [← Rep.loc_co_map ρ₃ Q a, show Q.map ρ₃ = P from hQ] at this
    exact (mem_maximalIdeal _).1 (hm a) this
  set s₀ := Q.hom O
  have eQ : (uL O D.K n).map s₀ = Q := Loc.map_hom hQm
  have ls : IsLocalHom s₀ := (Ser.isLocalHom_iff _).2 fun a => by
    have := Rep.loc_co_map s₀ (uL O D.K n) a
    rw [eQ, uL, Rep.loc_co_of] at this
    exact this ▸ hQm a
  have : IsLocalHom (ρ₃.comp s₀) := (Ser.isLocalHom_iff _).2 fun a => fun u => by
    have := Rep.loc_co_map s₀ (uL O D.K n) a
    rw [eQ, uL, Rep.loc_co_of] at this
    rw [AlgHom.comp_apply, ← this, ← Rep.loc_co_map ρ₃ Q a, show Q.map ρ₃ = P from hQ] at u
    exact (mem_maximalIdeal _).1 (hm a) u
  have hρs : ρ₃.comp s₀ = mk := Ser.hom_ext _ _ fun a => by
    have := Rep.loc_co_map s₀ (uL O D.K n) a
    rw [eQ, uL, Rep.loc_co_of] at this
    rw [AlgHom.comp_apply, ← this, ← Rep.loc_co_map ρ₃ Q a, show Q.map ρ₃ = P from hQ, hPdef, Rep.loc_co_map, uL, Rep.loc_co_of]
  have g3c (r : O) : Ext.ι (c * c) hl (MvPowerSeries.C (Ideal.Quotient.mk (blks O D) (algebraMap O (𝔹 O D) r))) =
      algebraMap O (Ext.SquareZeroExtensionRing (c * c) hl) r := by
    refine congrArg (Ext.ι (c * c) hl) ?_
    rw [MvPowerSeries.algebraMap_apply]; rfl
  let g₃ : 𝔹 O D →ₐ[O] Ext.SquareZeroExtensionRing (c * c) hl :=
    { ((Ext.ι (c * c) hl).comp MvPowerSeries.C).comp (Ideal.Quotient.mk (blks O D)) with commutes' := g3c }
  have eC (x : 𝔹 O D ⧸ blks O D) : ((σ₂.comp σ₁).comp c₁) x = Ext.ι (c * c) hl (MvPowerSeries.C x) := by
    show σ₂ (σ₁ (Ext.ι 1 hl (MvPowerSeries.C x))) = _
    rw [Step.σ_ι, Step.σ_ι]
  have eG (x : 𝔹 O D) : s₀ (gL O D n b x) = g₃ x := by
    have : IsLocalHom (gL O D n b) := (Ser.isLocalHom_iff _).2 fun a => by rw [gL_X h]; exact Rep.block_mem D univLocal_coord_mem_maximalIdeal h a
    have : IsLocalHom (s₀.comp (gL O D n b)) := ⟨fun a ha => IsUnit.of_map (gL O D n b) a (IsUnit.of_map s₀ _ ha)⟩
    have : IsLocalHom g₃ := ⟨fun a ha => by
      have ha : IsUnit (ρ₃ (Ext.ι (c * c) hl (MvPowerSeries.C (mkA a)))) := (show IsUnit (Ext.ι (c * c) hl (MvPowerSeries.C (mkA a))) from ha).map ρ₃
      rw [show ρ₃ (Ext.ι (c * c) hl (MvPowerSeries.C (mkA a))) = mk (gL O D n b a) from
        (Ext.ρ_ι (c * c) hl (MvPowerSeries.C (mkA a))).trans (hπ a)] at ha
      exact IsUnit.of_map (gL O D n b) a (IsUnit.of_map mk _ ha)⟩
    refine AlgHom.congr_fun (φ₁ := s₀.comp (gL O D n b)) (φ₂ := g₃) (Ser.hom_ext _ _ fun a => ?_) x
    have eb : Q.block D b = (uB O D).map g₃ := by
      ext v g i k
      · exact hQS.w.trans (eC _)
      · exact (hQS.δ v g i).trans (eC _)
      · rw [block_c h]; exact (hQS.c v g i k).trans (eC _)
    rw [AlgHom.comp_apply, gL_X h, ← Rep.blk_co_map]
    show (((uL O D.K n).block D b).map s₀.toRingHom).co a = _
    rw [← block_map]
    show (((uL O D.K n).map s₀).block D b).co a = _
    rw [eQ, eb, Rep.blk_co_map, uB, Rep.blk_co_of]
  have kill : K ≤ RingHom.ker s₀ := by
    refine sup_le (sup_le ((locs_le_ker_iff_isLoc s₀).2 (eQ.symm ▸ hQl)) (sup_le (sup_le ?_ ?_) ?_)) ?_
    · refine Ideal.span_le.2 fun r hr => ?_
      show s₀ r = 0
      have hQb {r' : Ext.SquareZeroExtensionRing (c * c) hl} (hr' : BlockTri D b Q r') : r' = 0 := by
        cases hr' with
        | tri v g i k o w =>
          refine hQS.isZeroOffBlockDiag₂ v g i k ?_ fun a => ?_
          · rintro rfl; revert o; unfold Out; split_ifs <;> simp
          · rcases w with w | w
            · exact wt_none_iff.1 w a.1
            · exact wt_none_iff.1 w a.2
        | chr v g i o => exact sub_eq_zero.2 (hQS.chr v g i (wt_none_iff.1 o))
        | tors v g j hg o => exact hQS.tors v g j hg (edge_iff.1 o)
      have := Ideal.mem_map_of_mem s₀ (Ideal.subset_span hr : r ∈ Ideal.span {r | BlockTri D b (uL O D.K n) r})
      rw [map_blockTri, eQ] at this
      exact Ideal.mem_bot.1 (Ideal.span_le.2 (fun r' hr' => Ideal.mem_bot.2 (hQb hr')) this)
    · refine Ideal.map_le_iff_le_comap.2 fun x hx => ?_
      show s₀ (gL O D n b x) = 0
      rw [eG]
      show Ext.ι (c * c) hl (MvPowerSeries.C (Ideal.Quotient.mk (blks O D) x)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero, map_zero]
    · refine Ideal.span_le.2 ?_
      rintro r ⟨j, hj, rfl⟩
      exact (congrArg (fun L => L.t j) eQ).trans (hQS.zero j hj)
    · refine Ideal.span_le.2 ?_
      rintro r ⟨v, g, i, k, a, rfl⟩
      exact (congrArg (fun L => (L.c v g).y i k) eQ).trans (hQS.isZeroOffBlockDiag₂ v g i k (across_iff.1 a).1 (across_iff.1 a).2)
  let s := Ideal.Quotient.lift K s₀.toRingHom kill
  obtain ⟨dd, hdd, hdC, hdl⟩ := Ext.extract (c * c) hl sφ sπ s
    (fun y => by obtain ⟨x, rfl⟩ := smk y; exact AlgHom.congr_fun hρs x)
    (fun a => by
      obtain ⟨x, rfl⟩ := smA a
      rw [show π (MvPowerSeries.C (mkA x)) = _ from hπ x]
      exact eG x)
  exact ⟨-(c * c), neg_ne_zero.2 (mul_ne_zero c0 c0), dd, hdd, hdC, hdl⟩

end ArtinAllFieldsProofs.BlockDiagonalPoints
