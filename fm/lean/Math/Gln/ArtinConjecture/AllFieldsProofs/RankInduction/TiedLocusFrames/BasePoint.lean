import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TiedLocusFrames.Gluing
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.TiedLocalLift.GluedLocalLift
open ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Ideal.Quotient
open ArtinAllFields.Gal

section Seed2
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {S : D.K.Lev} {k b : ℕ}

theorem out_sh {n c : ℕ} (hc : c + k ≤ n) {up : Bool} (i l : Fin (k + 1)) : Out up (sh c i : Fin (n + 1)) (sh c l) ↔ Out up i l := by
  cases up <;> simp only [Out, Bool.false_eq_true, if_false, if_true, Fin.lt_def, Summands₂.sh_val hc, Nat.add_lt_add_iff_left]

set_option maxHeartbeats 1600000 in
theorem seed {𝔏 : Ideal (𝒰 O D.K (k + k + 1))} [IsCNL (𝒰 O D.K (k + k + 1) ⧸ 𝔏)] [Nontrivial (𝒰 O D.K (k + k + 1) ⧸ 𝔏)]
    (h : b + 2 * D.b ≤ k)
    (hS : sols O (k + k + 1) S ≤ 𝔏) (hC : Cond.ideal O (tied₀ D b k) (uS O D.K (k + k + 1)).toLoc ≤ 𝔏)
    (hloc : (tied₀ D b k).loc O (k + k + 1) ≤ 𝔏.comap (toLoc O D.K (k + k + 1)))
    {d₁ : 𝒰 O D.K k →ₗ[O] 𝒰 O D.K (k + k + 1) ⧸ 𝔏}
    (hd : d₁ ∈ Tan ((mkₐ O 𝔏).comp (subMap O _ _ 0 k)) (summand 𝔏 0 k))
    (hv : ∀ v ∈ DistinguishedWildPrimes D, ∀ g i l, d₁ (((uS O _ k).c v g).y i l) = 0) :
    ∃ d ∈ Tan (((mkₐ O 𝔏).comp (toLoc O D.K (k + k + 1))).comp (erase O (k + k + 1) (fun _ : WildPrime D.K => {k})))
        ((Cond.loc O (k + k + 1) { tied₀ D b k with cut := (tied₀ D b k).cut ⊔ fun _ : WildPrime D.K => {k} } : Ideal _) : Set _),
      (∀ a, d (Loc.hom O ((uL O D.K (k + k + 1)).sub 0 k) a) = d₁ (toLoc O D.K k a)) ∧
      ∀ a, d (Loc.hom O ((uL O D.K (k + k + 1)).sub (k + 1) k) a) = 0 := by
  have hk : k < k + k + 1 := by omega
  have h0 : 0 + k ≤ k + k + 1 := by omega
  have h1 : k + 1 + k ≤ k + k + 1 := by omega
  have ht : (uS O D.K (k + k + 1)).t ⟨k, hk⟩ ∈ 𝔏 := hC (Cond.Eqn.zero ⟨k, hk⟩ (Set.mem_singleton k)).mem
  have : IsLocalHom (mkₐ O 𝔏) := FlaggedLoci.local_mk 𝔏
  have lg : (tied₀ D b k).loc O (k + k + 1) ≤ RingHom.ker ((mkₐ O 𝔏).comp (toLoc O D.K (k + k + 1))) :=
    fun r m => eq_zero_iff_mem.2 (hloc m)
  have : IsLocalHom ((mkₐ O 𝔏).comp (toLoc O D.K (k + k + 1))) := Rep.local_comp _ _
  have := FlaggedLoci.analyticLocalRing_of_isLocalHom ((mkₐ O 𝔏).comp (toLoc O D.K (k + k + 1)))
  have := FlaggedLoci.isCNL_dualNumber (B := 𝒰 O D.K (k + k + 1) ⧸ 𝔏)
  have : IsLocalRing (DualNumber (𝒰 O D.K (k + k + 1) ⧸ 𝔏)) := IsCNL.isLocalRing
  have : IsLocalHom ((mkₐ O 𝔏).comp (subMap O D.K _ 0 k)) := Rep.local_comp _ _
  obtain ⟨Φ, lΦ, Φ1, Φ2⟩ := FlaggedLoci.exists_dual hd
  have := FlaggedLoci.analyticLocalRing_of_isLocalHom Φ
  have kill (r) (hr : r ∈ summand 𝔏 0 k) : Φ r = 0 :=
    TrivSqZeroExt.ext (by rw [Φ1]; exact eq_zero_iff_mem.2 hr) (by rw [Φ2]; exact hd.2 r hr)
  let ι : (𝒰 O D.K (k + k + 1) ⧸ 𝔏) →ₐ[O] DualNumber (𝒰 O D.K (k + k + 1) ⧸ 𝔏) := TrivSqZeroExt.inlAlgHom O _ _
  have lι : IsLocalHom ι := ⟨fun _ u => TrivSqZeroExt.isUnit_iff_isUnit_fst.1 u⟩

  have yS (c) (hc : c + k ≤ k + k + 1) (v g i l) :
      subMap O D.K (k + k + 1) c k (((uS O D.K k).c v g).y i l) = ((uS O D.K (k + k + 1)).c v g).y (sh c i) (sh c l) := by
    have := congrArg (fun P : Sol D.K k _ => (P.c v g).y i l) (map_subMap (O := O) (D := D) hc)
    simpa [Sol.sub, Loc.sub, submatrixElement] using this
  have δS (c) (hc : c + k ≤ k + k + 1) (v g i) :
      subMap O D.K (k + k + 1) c k ((uS O D.K k).δ v g i) = (uS O D.K (k + k + 1)).δ v g (sh c i) := by
    have := congrArg (fun P : Sol D.K k _ => P.δ v g i) (map_subMap (O := O) (D := D) hc)
    simpa [Sol.sub, Loc.sub, Par.sub] using this
  have wS (c) (hc : c + k ≤ k + k + 1) : subMap O D.K (k + k + 1) c k (uS O D.K k).w = (uS O D.K (k + k + 1)).w := by
    have := congrArg (fun P : Sol D.K k _ => P.w) (map_subMap (O := O) (D := D) hc)
    simpa [Sol.sub, Loc.sub, Par.sub] using this
  have eS (c) (hc : c + k ≤ k + k + 1) (v g j) : subMap O D.K (k + k + 1) c k (((uS O D.K k).c v g).e j) =
      blockParameter₂ c k ((uS O D.K (k + k + 1)).c v g).e j * (if h : c + k < k + k + 1 then
        Ring.inverse (minor (uS O D.K (k + k + 1)).t ⟨c + k, h⟩ ((uS O D.K (k + k + 1)).c v g).y) else 1) := by
    have := congrArg (fun P : Sol D.K k _ => (P.c v g).e j) (map_subMap (O := O) (D := D) hc)
    simpa [Sol.sub, Loc.sub, submatrixElement] using this

  let P : Loc D.K (k + k + 1) (𝒰 O D.K (k + k + 1) ⧸ 𝔏) := (uL O D.K (k + k + 1)).map ((mkₐ O 𝔏).comp (toLoc O D.K (k + k + 1)))
  have eP : P = (uS O D.K (k + k + 1)).toLoc.map (mkₐ O 𝔏) := by
    rw [← map_toLoc (O := O)]; rfl
  have hP : IsLoc P := FlaggedLoci.isLoc lg
  have tP : ∀ v g, (P.c v g).y ∈ tri (k + k + 1) _ (up v.1) := FlaggedLoci.y_tri lg
  have tP0 : P.t ⟨k, hk⟩ = 0 := FlaggedLoci.eqn lg (.zero ⟨k, hk⟩ (Set.mem_singleton k))
  have uP : ∀ v g, IsUnit (minor P.t ⟨k, hk⟩ (P.c v g).y) := fun v g =>
    Summands₂.isUnit_mn (j := k) fun a => by
      have := Rep.X_mem ((mkₐ O 𝔏).comp (toLoc O D.K (k + k + 1))) (.c v g a)
      rwa [← FlaggedLoci.co_map] at this
  let A := (uS O D.K k).toLoc.map Φ
  have hA : IsLoc A := ((sols_le_ker Φ).1 fun r hr => kill r (summand_le hS ht 0 (.inl rfl) hr)).toIsLoc
  have tA : ∀ v g, (A.c v g).y ∈ tri k _ (up v.1) := fun v g i l o => by
    show Φ (((uS O D.K k).c v g).y i l) = 0
    exact kill _ (by rw [summand, Ideal.mem_comap, yS 0 h0]; exact hC (Cond.Eqn.tri v g _ _ ((out_sh h0 i l).2 o)).mem)
  have eA : A.map (TrivSqZeroExt.fstHom O _ _) = P.sub 0 k := by
    rw [eP, ← sub_mk h0, loc_map_map]
    congr 1; funext r; exact Φ1 r
  let B := (P.sub (k + 1) k).map ι
  have hB : IsLoc B := by
    have : IsLocalHom ((mkₐ O 𝔏).comp (subMap O D.K (k + k + 1) (k + 1) k)) := Rep.local_comp _ _
    have : IsLocalHom (ι.comp ((mkₐ O 𝔏).comp (subMap O D.K (k + k + 1) (k + 1) k))) := Rep.local_comp _ _
    have := ((sols_le_ker (ι.comp ((mkₐ O 𝔏).comp (subMap O D.K (k + k + 1) (k + 1) k)))).1 fun r hr => by
      show ι ((mkₐ O 𝔏) (subMap O D.K (k + k + 1) (k + 1) k r)) = 0
      rw [Ideal.Quotient.mkₐ_eq_mk, eq_zero_iff_mem.2 (Ideal.mem_comap.1 (summand_le hS ht (k + 1) (.inr rfl) hr)), map_zero]).toIsLoc
    rwa [Sol.map_toLoc, AlgHom.coe_comp, ← loc_map_map, sub_mk h1, ← eP] at this
  have tB : ∀ v g, (B.c v g).y ∈ tri k _ (up v.1) := fun v g i l o => by
    show ι ((P.c v g).y (sh (k + 1) i) (sh (k + 1) l)) = 0
    rw [tP v g _ _ ((out_sh h1 i l).2 o), map_zero]
  have eB : B.map (TrivSqZeroExt.fstHom O _ _) = P.sub (k + 1) k := by
    rw [loc_map_map]; exact Loc.ext rfl rfl rfl (funext₂ fun v g => El.ext (by ext; simp [ι]) (by ext; simp [ι]))

  let ε : ∀ v : WildPrime D.K, Dec v.1 → DualNumber (𝒰 O D.K (k + k + 1) ⧸ 𝔏) := fun v g => ι ((P.c v g).e ⟨k, hk⟩)
  have mBB : ∀ v g, mB B v g = ι (minor P.t ⟨k, hk⟩ (P.c v g).y) := fun v g => by
    rw [← mB_sub_eq_minor tP]; simp [mB, B, map_prod]
  have ε1 : ∀ v, ε v 1 = 0 := fun v => by simp [ε, (hP.comp v).one]
  have εm : ∀ v g h, ε v (g * h) = mB B v g * ε v h + ε v g * mB B v h := fun v g h => by
    have := congrArg (fun x : El _ _ => x.e ⟨k, hk⟩) ((hP.comp v).mul g h)
    simp only [groupLaw₂, defect_tri _ (tP v g) (tP v h), tP0] at this
    rw [show ε v (g * h) = ι ((P.c v (g * h)).e ⟨k, hk⟩) from rfl, this, mBB, mBB]
    simp only [ε, map_add, map_sub, map_mul, map_zero]; ring
  have εc : ∀ v, IsCont _ (ε v) := fun v => (((hP.comp v).cont (.e ⟨k, hk⟩)).localHom (ι : _ →+* _)).congr fun g => rfl
  have uB : ∀ v g, IsUnit (mB B v g) := fun v g => by rw [mBB]; exact (uP v g).map ι
  have hw : A.w = B.w := by
    show Φ (uS O D.K k).w = ι ((mkₐ O 𝔏).comp (toLoc O D.K (k + k + 1)) (uL O D.K (k + k + 1)).w)
    rw [FlaggedLoci.eqn lg .w, map_zero]
    exact kill _ (by rw [summand, Ideal.mem_comap, wS 0 h0]; exact hC (Cond.Eqn.w).mem)
  have Qfst : (glue A B ε).map (TrivSqZeroExt.fstHom O _ _) =
      (eraseLoc (O := O) (k + k + 1) (fun _ : WildPrime D.K => {k})).map ((mkₐ O 𝔏).comp (toLoc O D.K (k + k + 1))) := by
    rw [glue_map, eA, eB, erase_map, cut_glue tP tP0 uP]
    congr 1
  have wA : A.w = 0 := by
    rw [hw]; show ι ((mkₐ O 𝔏).comp (toLoc O D.K (k + k + 1)) (uL O D.K (k + k + 1)).w) = 0
    rw [FlaggedLoci.eqn lg .w, map_zero]
  have chrA : ∀ v g i, (A.c v g).y i i = A.δ v g i := fun v g i => by
    show Φ (((uS O D.K k).c v g).y i i) = Φ ((uS O D.K k).δ v g i)
    rw [← sub_eq_zero, ← map_sub]
    exact kill _ (by rw [summand, Ideal.mem_comap, map_sub, yS 0 h0, δS 0 h0]; exact hC (Cond.Eqn.chr v g _).mem)
  have chrB : ∀ v g i, (B.c v g).y i i = B.δ v g i := fun v g i => by
    show ι ((mkₐ O 𝔏).comp (toLoc O D.K (k + k + 1)) (((uL O D.K (k + k + 1)).c v g).y (sh (k + 1) i) (sh (k + 1) i))) =
      ι ((mkₐ O 𝔏).comp (toLoc O D.K (k + k + 1)) ((uL O D.K (k + k + 1)).δ v g (sh (k + 1) i)))
    rw [FlaggedLoci.y_diag lg]
  have torsA : ∀ v g j, ↑g ∈ Tors v.1 → (A.c v g).e j = 0 := fun v g j hg => by
    show Φ (((uS O D.K k).c v g).e j) = 0
    exact kill _ (by
      rw [summand, Ideal.mem_comap, eS 0 h0, Summands₂.blockParameter_eq h0]
      exact Ideal.mul_mem_right _ _ (hC (Cond.Eqn.tors v g _ hg).mem))
  have torsB : ∀ v g j, ↑g ∈ Tors v.1 → (B.c v g).e j = 0 := fun v g j hg => by
    show ι ((submatrixElement (k + 1) k P.t (P.c v g)).e j) = 0
    simp only [submatrixElement, Summands₂.blockParameter_eq h1, dif_neg (show ¬ (k + 1 + k < k + k + 1) by omega), mul_one]
    show ι ((mkₐ O 𝔏).comp (toLoc O D.K (k + k + 1)) (((uL O D.K (k + k + 1)).c v g).e (Summands₂.ed h1 j))) = 0
    rw [FlaggedLoci.eqn lg (.tors v g _ hg), map_zero]
  have torsε : ∀ v g, ↑g ∈ Tors v.1 → ε v g = 0 := fun v g hg => by
    show ι ((mkₐ O 𝔏).comp (toLoc O D.K (k + k + 1)) (((uL O D.K (k + k + 1)).c v g).e ⟨k, hk⟩)) = 0
    rw [FlaggedLoci.eqn lg (.tors v g _ hg), map_zero]
  have wtA : ∀ v g (i : Fin (k + 1)) x, (tied₀ D b k).wt v i = some x → ↑↑g ∈ v.1.place.I → A.δ v g i = epow O g.1 x :=
    fun v g i x hx hg => by
    show Φ ((uS O D.K k).δ v g i) = epow O g.1 x
    rw [← sub_eq_zero, ← FlaggedLoci.map_epow Φ, ← map_sub]
    refine kill _ ?_
    rw [summand, Ideal.mem_comap, map_sub, δS 0 h0, FlaggedLoci.map_epow]
    exact hC (Cond.Eqn.wt v g _ x (by rwa [Summands₂.sh_val h0, zero_add]) hg).mem
  have tie : ∀ v ∈ DistinguishedWildPrimes D, ∀ g, (A.c v g).y = (B.c v g).y := fun v hvv g => by
    have hn : (k + k + 1) / 2 = k := by omega
    ext x y
    · show (Φ (((uS O D.K k).c v g).y x y)).fst =
        (ι ((mkₐ O 𝔏).comp (toLoc O D.K (k + k + 1)) (((uL O D.K (k + k + 1)).c v g).y (sh (k + 1) x) (sh (k + 1) y)))).fst
      rw [Φ1, AlgHom.comp_apply, yS 0 h0, AlgHom.comp_apply, FlaggedLoci.toLoc_y]
      show _ = (mkₐ O 𝔏) (((uS O D.K (k + k + 1)).c v g).y (sh (k + 1) x) (sh (k + 1) y))
      rw [← sub_eq_zero, ← map_sub]
      have e1 (x : Fin (k + 1)) : (sh ((k + k + 1) / 2 + 1) (⟨x.1, x.2.trans_eq (by rw [hn])⟩ : Fin ((k + k + 1) / 2 + 1)) :
          Fin (k + k + 1 + 1)) = sh (k + 1) x := by
        apply Fin.ext
        rw [Summands₂.sh_val (show (k + k + 1) / 2 + 1 + (k + k + 1) / 2 ≤ k + k + 1 by rw [hn]; omega), Summands₂.sh_val h1]
        show (k + k + 1) / 2 + 1 + x.1 = k + 1 + x.1
        exact congrArg (fun m => m + 1 + x.1) hn
      have := hC (Cond.Eqn.tie v g ⟨x.1, x.2.trans_eq (by rw [hn])⟩ ⟨y.1, y.2.trans_eq (by rw [hn])⟩ hvv).mem
      rw [e1, e1] at this
      exact eq_zero_iff_mem.2 this
    · show (Φ (((uS O D.K k).c v g).y x y)).snd = (ι _).snd
      rw [Φ2, hv v hvv g x y]; rfl
  have mPe : ∀ a, ((eraseLoc (O := O) (k + k + 1) (fun _ : WildPrime D.K => {k})).map
      ((mkₐ O 𝔏).comp (toLoc O D.K (k + k + 1)))).co a ∈ maximalIdeal (𝒰 O D.K (k + k + 1) ⧸ 𝔏) := fun a => by
    rw [loc_co_map]
    exact (mem_maximalIdeal _).2 (mem_nonunits_iff.2 fun u =>
      (mem_nonunits_iff.1 ((mem_maximalIdeal _).1 (eraseLoc_mem _ _ a))) (IsUnit.of_map _ _ u))
  obtain ⟨d, hd0, hsub⟩ := tan_of_loc (isLoc_glue hA hB tA tB ε1 εm εc) Qfst mPe
    (glue_eqn h wA tA tB chrA chrB torsA torsB torsε wtA tie)
  have hG : Loc.hom O ((eraseLoc (O := O) (k + k + 1) (fun _ : WildPrime D.K => {k})).map
      ((mkₐ O 𝔏).comp (toLoc O D.K (k + k + 1)))) = ((mkₐ O 𝔏).comp (toLoc O D.K (k + k + 1))).comp (erase O (k + k + 1) (fun _ : WildPrime D.K => {k})) := by
    rw [erase_eq, hom_comp _ (eraseLoc_mem _ _)]
  have mP : ∀ a, P.co a ∈ maximalIdeal (𝒰 O D.K (k + k + 1) ⧸ 𝔏) := fun a => by
    rw [FlaggedLoci.co_map]; exact Rep.X_mem _ a
  refine ⟨d, hG ▸ hd0, fun a => ?_, fun a => ?_⟩
  · rw [hsub 0 k h0 a, glue_sub_zero tA tB uB]
    have := congrArg (fun φ : 𝕃 O D.K k →ₐ[O] DualNumber _ => φ a) (hom_comp Φ (fun a => Rep.universalSolution_coord_mem_maximalIdeal (O := O) (F := D.K) (n := k) (.loc a)))
    simp only [AlgHom.comp_apply] at this
    rw [← this, Φ2]; rfl
  · rw [hsub (k + 1) k h1 a, glue_sub_succ hw]
    have := congrArg (fun φ : 𝕃 O D.K k →ₐ[O] DualNumber _ => φ a)
      (hom_comp ι (P := P.sub (k + 1) k) (fun a => Summands₂.sub_mem (P := solOf P) (solOf_mem mP) h1 (.loc a)))
    simp only [AlgHom.comp_apply] at this
    rw [← this]; rfl
end Seed2

end ArtinAllFieldsProofs.TiedLocalLift.GluedLocalLift
