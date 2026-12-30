import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.BaseChange
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.W
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing Smo

variable {p : ℕ} [Fact p.Prime] (O : Type) [CommRing O] [IsScal p O] {D : Setting p} (k : ℕ)

theorem smoothAt_localToLocusCoordHom_centre {𝔶 : Ideal (𝒰 O D.K (k + k + 1))} {S : D.K.Lev} (U : IsUnobstructed₃ 𝔶 S) {b b₀ : ℕ} (hb : b + 2 * D.b ≤ k)
    (hb₀ : b₀ = b ∨ b₀ = k + 1 + b)
    (HL : SmoothAt (gL O k) ⊥ (wLoc O k b₀)
      ((((tied D b₀).locus 𝔶 S).comap (toLoc O D.K (k + k + 1))).comap (restrL O k))) :
    SmoothAt (LocalToLocusCoordHom O k) (wLoc O k b₀) (wAll O k S b₀) (centre O k 𝔶 S b₀) := by
  have hAt : (tied D b₀).At 𝔶 := U.at_of_std (tied_std hb hb₀)
  have N := U.nice hAt
  set L := (tied D b₀).locus 𝔶 S with hL
  have hLp : L.IsPrime := N.prime
  have solsL : sols O (k + k + 1) S ≤ L := le_sup_left.trans N.ge
  have h₀ : SmoothAt (toLoc O D.K (k + k + 1)) (locs O D.K (k + k + 1)) (sols O (k + k + 1) S) L :=
    U.smooth.mono N.prime solsL N.le
  have cnlL : IsCNL (𝒰 O D.K (k + k + 1) ⧸ L) := U.isCompleteNoetherianLocal_locus hAt
  have cnlA : IsCNL (Ser O (LocusLocalCoord D k) ⧸ wLoc O k b₀) := HL.isCompleteNoetherianLocal_quotient₄
  obtain ⟨a, -, π₀, -, -, s₀, hc₀, -, -, -⟩ := h₀.jac
  have hc₀' : ∀ x, π₀ (MvPowerSeries.C (Ideal.Quotient.mk _ x)) = Ideal.Quotient.mk _ (toLoc O D.K (k + k + 1) x) :=
    fun x => congrArg (fun f => f (Ideal.Quotient.mk _ x)) hc₀
  have locsW : locs O D.K (k + k + 1) ≤ (wLoc O k b₀ (D := D)).comap (ιL O k) :=
    (localIdeal_le_comap_wLocCore O k).trans (Ideal.comap_mono le_sup_left)
  set A₁ := Ser O (LocusLocalCoord D k) ⧸ wLoc O k b₀ (D := D)
  let ιL' : 𝕃 O D.K (k + k + 1) ⧸ locs O D.K (k + k + 1) →+* A₁ := Ideal.quotientMap _ (ιL O k).toRingHom locsW
  let mι : MvPowerSeries (Fin a) (𝕃 O D.K (k + k + 1) ⧸ locs O D.K (k + k + 1)) →+* MvPowerSeries (Fin a) A₁ :=
    MvPowerSeries.map ιL'
  set K : Ideal (MvPowerSeries (Fin a) A₁) := (RingHom.ker π₀).map mι
  have hwL : wLoc O k b₀ ≤ RingHom.ker ((Ideal.Quotient.mk L).comp ((toLoc O D.K (k + k + 1)).comp (restrL O k)).toRingHom) :=
    fun x hx => Ideal.Quotient.eq_zero_iff_mem.2 (HL.mem hx)
  let aL : A₁ →+* 𝒰 O D.K (k + k + 1) ⧸ L := Ideal.Quotient.lift _ _ hwL
  let ω : 𝒰 O D.K (k + k + 1) ⧸ sols O (k + k + 1) S →+* 𝒰 O D.K (k + k + 1) ⧸ L := Ideal.Quotient.factor solsL
  have ωl : IsLocalHom ω := .of_surjective _ (Ideal.Quotient.factor_surjective solsL)
  have memX : ∀ i, ω (π₀ (MvPowerSeries.X i)) ∈ maximalIdeal (𝒰 O D.K (k + k + 1) ⧸ L) :=
    fun i => map_nonunit ω _ (Smo.X_mem s₀ i)
  obtain ⟨σ', σc, σx⟩ := Smo.ev aL (maximalIdeal _) (fun i => ω (π₀ (MvPowerSeries.X i))) memX
  have aLι : ∀ c, aL (ιL' c) = ω (Ideal.quotientMap _ (toLoc O D.K (k + k + 1)).toRingHom h₀.le c) := by
    refine Ideal.Quotient.mk_surjective.forall.2 fun x => ?_
    show aL (Ideal.Quotient.mk _ (ιL O k x)) = ω (Ideal.Quotient.mk _ (toLoc O D.K (k + k + 1) x))
    rw [show aL (Ideal.Quotient.mk _ (ιL O k x)) = Ideal.Quotient.mk L (toLoc O D.K (k + k + 1) (restrL O k (ιL O k x)))
      from Ideal.Quotient.lift_mk _ _ _, restrL_ιL]
    rfl
  have E0 : ∀ y, σ' (mι y) = ω (π₀ y) := Smo.ps_ext (σ'.comp mι) (ω.comp π₀)
    (fun i => by simpa [mι, σx] using memX i)
    (fun c => by
      simp only [mι, RingHom.comp_apply, MvPowerSeries.map_C, σc, aLι]
      rw [← RingHom.comp_apply π₀ MvPowerSeries.C, hc₀])
    (fun i => by simp [mι, σx])
  have hK : K ≤ RingHom.ker σ' := Ideal.map_le_iff_le_comap.2 fun y hy => by
    rw [Ideal.mem_comap, RingHom.mem_ker, E0, RingHom.mem_ker.1 hy, map_zero]
  have cnlPS : IsCNL (MvPowerSeries (Fin a) A₁) := {}
  have ntQ : Nontrivial (MvPowerSeries (Fin a) A₁ ⧸ K) := Ideal.Quotient.nontrivial_iff.2 fun h => by
    have := hK (h ▸ Submodule.mem_top : (1 : MvPowerSeries (Fin a) A₁) ∈ K)
    rw [RingHom.mem_ker, map_one] at this
    exact one_ne_zero this
  have cnlQ : IsCNL (MvPowerSeries (Fin a) A₁ ⧸ K) := isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk K) Ideal.Quotient.mk_surjective
  let σ : MvPowerSeries (Fin a) A₁ ⧸ K →+* 𝒰 O D.K (k + k + 1) ⧸ L := Ideal.Quotient.lift K σ' hK
  let χ : 𝒰 O D.K (k + k + 1) ⧸ sols O (k + k + 1) S →+* MvPowerSeries (Fin a) A₁ ⧸ K :=
    (Ideal.Quotient.lift (RingHom.ker π₀) ((Ideal.Quotient.mk K).comp mι)
      (fun y hy => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hy))).comp
      (RingHom.quotientKerEquivOfSurjective s₀).symm.toRingHom
  have χπ : ∀ y, χ (π₀ y) = Ideal.Quotient.mk K (mι y) := fun y => by
    have : (RingHom.quotientKerEquivOfSurjective s₀).symm (π₀ y) = Ideal.Quotient.mk _ y :=
      (RingEquiv.symm_apply_eq _).2 rfl
    simp only [χ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, this, Ideal.Quotient.lift_mk,
      RingHom.comp_apply]
  have locL : IsLocalHom (algebraMap O (𝒰 O D.K (k + k + 1) ⧸ L)) := by
    have h1 : IsLocalHom (algebraMap O (𝒰 O D.K (k + k + 1))) := AnalyticLocalRing.loc
    have h2 : IsLocalHom (Ideal.Quotient.mk L) := .of_surjective _ Ideal.Quotient.mk_surjective
    rw [IsScalarTower.algebraMap_eq O (𝒰 O D.K (k + k + 1)) (𝒰 O D.K (k + k + 1) ⧸ L)]
    exact RingHom.isLocalHom_comp _ _
  have σalg : σ.comp (algebraMap O (MvPowerSeries (Fin a) A₁ ⧸ K)) = algebraMap O (𝒰 O D.K (k + k + 1) ⧸ L) := by
    ext r
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply O (MvPowerSeries (Fin a) A₁) (MvPowerSeries (Fin a) A₁ ⧸ K),
      Ideal.Quotient.algebraMap_eq, MvPowerSeries.algebraMap_apply]
    show σ' (MvPowerSeries.C (algebraMap O A₁ r)) = _
    rw [σc, IsScalarTower.algebraMap_apply O (Ser O (LocusLocalCoord D k)) A₁, Ideal.Quotient.algebraMap_eq]
    show Ideal.Quotient.mk L (toLoc O D.K (k + k + 1) (restrL O k (algebraMap O _ r))) = _
    rw [AlgHom.commutes, AlgHom.commutes]; rfl
  have locQ : IsLocalHom (algebraMap O (MvPowerSeries (Fin a) A₁ ⧸ K)) := by
    have : IsLocalHom (σ.comp (algebraMap O (MvPowerSeries (Fin a) A₁ ⧸ K))) := by rw [σalg]; exact locL
    exact isLocalHom_of_comp _ σ
  have analQ : AnalyticLocalRing O (MvPowerSeries (Fin a) A₁ ⧸ K) := AnalyticLocalRing.of_isCNL
  have mkLl : IsLocalHom (Ideal.Quotient.mk L) := .of_surjective _ Ideal.Quotient.mk_surjective
  have σχ : ∀ u, σ (χ u) = ω u := s₀.forall.2 fun y => by
    rw [χπ]; exact (Ideal.Quotient.lift_mk _ _ _).trans (E0 y)
  have σmk : ∀ y, σ (Ideal.Quotient.mk K y) = σ' y := fun y => Ideal.Quotient.lift_mk _ _ _
  let v : WCo D k → MvPowerSeries (Fin a) A₁ ⧸ K := Sum.elim
    (fun s => χ (Ideal.Quotient.mk _ (Ser.X O s)))
    (fun x => Ideal.Quotient.mk K (MvPowerSeries.C (Ideal.Quotient.mk _ (Ser.X O (Sum.inr x)))))
  have vmem : ∀ i, v i ∈ maximalIdeal (MvPowerSeries (Fin a) A₁ ⧸ K) := fun i hu => by
    have hu' := hu.map σ
    rcases i with s | x
    · change IsUnit (σ (χ _)) at hu'
      rw [σχ] at hu'
      exact (map_nonunit (Ideal.Quotient.mk L) _ (Ser.X_mem s)) hu'
    · change IsUnit (σ (Ideal.Quotient.mk K _)) at hu'
      rw [σmk, σc] at hu'
      change IsUnit (Ideal.Quotient.mk L (toLoc O D.K (k + k + 1) (restrL O k (Ser.X O (Sum.inr x))))) at hu'
      rw [restrL_inr, map_zero, map_zero] at hu'
      exact not_isUnit_zero hu'
  let ψt : Ser O (WCo D k) →ₐ[O] MvPowerSeries (Fin a) A₁ ⧸ K := Ser.ev O v
  have ψX : ∀ i, ψt (Ser.X O i) = v i := Ser.ev_X vmem
  have χl : IsLocalHom χ := by
    have : IsLocalHom (σ.comp χ) := by
      rw [show σ.comp χ = ω from RingHom.ext σχ]; exact ωl
    exact isLocalHom_of_comp χ σ
  have KI : ∀ a, χ (Ideal.Quotient.mk _ (Ser.X O (SCo.loc a))) =
      Ideal.Quotient.mk K (MvPowerSeries.C (Ideal.Quotient.mk _ (Ser.X O (Sum.inl a)))) := fun a => by
    rw [← toLoc_X, ← hc₀', χπ]
    simp only [mι, MvPowerSeries.map_C]
    rw [show ιL' (Ideal.Quotient.mk _ (Ser.X O a)) = Ideal.Quotient.mk _ (ιL O k (Ser.X O a)) from
      Ideal.quotientMap_mk .., ιL_X]
  have solQ : IsSol S (Sol.of fun s => χ (Ideal.Quotient.mk (sols O (k + k + 1) S) (Ser.X O s))) := by
    have : IsLocalHom (Ideal.Quotient.mkₐ O (sols O (k + k + 1) S)) :=
      ⟨(IsLocalHom.of_surjective (Ideal.Quotient.mk (sols O (k + k + 1) S)) Ideal.Quotient.mk_surjective).1⟩
    have h1 : IsSol S ((uS O D.K (k + k + 1)).map (Ideal.Quotient.mkₐ O (sols O (k + k + 1) S))) :=
      (sols_le_ker (Ideal.Quotient.mkₐ O (sols O (k + k + 1) S))).1 (fun x hx => Ideal.Quotient.eq_zero_iff_mem.2 hx)
    have h2 := IsSol.map h1 χ
    rw [uS, Rep.sol_map_of, Rep.sol_map_of] at h2
    exact h2
  have Cl : IsLocalHom (MvPowerSeries.C (σ := Fin a) (R := A₁)) := ⟨fun c h => by simpa using h.map MvPowerSeries.constantCoeff⟩
  have isCompleteNoetherianLocal_W : IsCNL (Ser O (LocusLocalCoord D k) ⧸ Rep.ideal (ΦL k O (D := D))) := (Rep.IsProblem.universal (problem_localDescMorphism k O (D := D))).1
  have cw : Rep.ideal (ΦL k O (D := D)) ≤ wLoc O k b₀ := le_sup_left
  let g : Ser O (LocusLocalCoord D k) ⧸ Rep.ideal (ΦL k O (D := D)) →+* MvPowerSeries (Fin a) A₁ ⧸ K :=
    ((Ideal.Quotient.mk K).comp MvPowerSeries.C).comp (Ideal.Quotient.factor cw)
  have gl : IsLocalHom g := by
    have : IsLocalHom (Ideal.Quotient.factor cw) := .of_surjective _ (Ideal.Quotient.factor_surjective cw)
    have : IsLocalHom (Ideal.Quotient.mk K) := .of_surjective _ Ideal.Quotient.mk_surjective
    exact RingHom.isLocalHom_comp _ _
  have gmk : ∀ x, g (Ideal.Quotient.mkₐ O _ x) = Ideal.Quotient.mk K (MvPowerSeries.C (Ideal.Quotient.mk _ x)) := fun x => rfl
  have hu := (Rep.IsProblem.universal (problem_localDescMorphism k O (D := D))).2
  have hu' := (wLocPt_iff k _ _ _ _).1 hu
  have hm := hu'.2.map k g
  have eLoc : (Sol.of fun s => ψt (Ser.X O (Sum.inl s))).toLoc =
      (Loc.of fun s => Ideal.Quotient.mkₐ O (Rep.ideal (ΦL k O (D := D))) (Ser.X O (Sum.inl s))).map g := by
    rw [Rep.loc_map_of]
    show Loc.of (fun a => ψt (Ser.X O (Sum.inl (SCo.loc a)))) = _
    congr 1; funext a; rw [ψX]; exact (KI a).trans (gmk _).symm
  have WQ : ΦW k O S _ ψt := by
    rw [ΦW, wPt_iff]
    refine ⟨?_, ?_⟩
    · have : (Sol.of fun s => ψt (Ser.X O (Sum.inl s))) =
          Sol.of fun s => χ (Ideal.Quotient.mk (sols O (k + k + 1) S) (Ser.X O s)) := by
        congr 1; funext s; rw [ψX]; rfl
      rw [this]; exact solQ
    · have ec : (Sol.of fun s => ψt (Ser.X O (Sum.inl s))).c =
          fun v x => ((Loc.of fun s => Ideal.Quotient.mkₐ O (Rep.ideal (ΦL k O (D := D))) (Ser.X O (Sum.inl s))).c v x).map g := by
        show (Sol.of fun s => ψt (Ser.X O (Sum.inl s))).toLoc.c = _
        rw [eLoc]; rfl
      rw [ec, ψX, ψX]
      convert hm using 2 <;> first | rfl | (funext w x; ext i l; rw [Matrix.of_apply, ψX]; rfl)
  have ψl : IsLocalHom ψt := (Ser.isLocalHom_iff ψt).2 fun i => by rw [ψX]; exact vmem i
  let ν₀ : Ser O (LocusLocalCoord D k) →+* MvPowerSeries (Fin a) A₁ ⧸ K :=
    (Ideal.Quotient.mk K).comp (MvPowerSeries.C.comp (Ideal.Quotient.mk (wLoc O k b₀)))
  have ν₀c : ∀ r : O, ν₀ (algebraMap O _ r) = algebraMap O (MvPowerSeries (Fin a) A₁ ⧸ K) r := fun r => by
    rw [IsScalarTower.algebraMap_apply O (MvPowerSeries (Fin a) A₁) (MvPowerSeries (Fin a) A₁ ⧸ K),
      Ideal.Quotient.algebraMap_eq, MvPowerSeries.algebraMap_apply]
    rfl
  let νA : Ser O (LocusLocalCoord D k) →ₐ[O] MvPowerSeries (Fin a) A₁ ⧸ K := { ν₀ with commutes' := ν₀c }
  have := Rep.local_comp ψt (LocalToLocusCoordHom O k (D := D))
  have νFW : ψt.comp (LocalToLocusCoordHom O k) = νA := Ser.hom_ext _ _ fun i => by
    rcases i with s | x
    · rw [AlgHom.comp_apply, FW_X_inl, ψX]; exact KI s
    · rw [AlgHom.comp_apply, FW_X_inr, ψX]; rfl
  have e1 : (RankInduction₂.blk D b₀).ideal O (tautologicalSolution₂ O k).toLoc = ((RankInduction₂.blk D b₀).ideal O (tautologicalLocalData O k)).map (LocalToLocusCoordHom O k) := by
    rw [Cond.map_ideal]; congr 1; rw [tautologicalLocalData, Rep.loc_map_of]; simp only [FW_X_inl]; rfl
  have e2 : ((RankInduction₂.blk D b₀).ideal O (tautologicalLocalData O k)).map νA ≤ ⊥ := Ideal.map_le_iff_le_comap.2 fun y hy => by
    show ν₀ y ∈ (⊥ : Ideal (MvPowerSeries (Fin a) A₁ ⧸ K))
    have : Ideal.Quotient.mk (wLoc O k b₀) y = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right hy)
    simp [ν₀, this]
  have wAllψ : wAll O k S b₀ ≤ RingHom.ker ψt := by
    refine sup_le (Rep.ideal_le (Φ := ΦW k O S) ψt WQ) fun x hx => ?_
    rw [e1] at hx
    have h3 : ((RankInduction₂.blk D b₀).ideal O (tautologicalLocalData O k)).map (LocalToLocusCoordHom O k) ≤
        (((RankInduction₂.blk D b₀).ideal O (tautologicalLocalData O k)).map νA).comap ψt :=
      Ideal.map_le_iff_le_comap.2 fun y hy => by
        show ψt (LocalToLocusCoordHom O k y) ∈ ((RankInduction₂.blk D b₀).ideal O (tautologicalLocalData O k)).map νA
        rw [← AlgHom.comp_apply, νFW]; exact Ideal.mem_map_of_mem _ hy
    exact e2 (h3 hx)
  let σA : (MvPowerSeries (Fin a) A₁ ⧸ K) →ₐ[O] 𝒰 O D.K (k + k + 1) ⧸ L :=
    { σ with commutes' := fun r => RingHom.congr_fun σalg r }
  have mkLA : IsLocalHom (Ideal.Quotient.mkₐ O L) := ⟨mkLl.1⟩
  have := Rep.local_comp (Ideal.Quotient.mkₐ O L) (restrW O k (D := D))
  have hσψ : (Ideal.Quotient.mkₐ O L).comp (restrW O k (D := D)) = σA.comp ψt := Ser.hom_ext _ _ fun i => by
    rcases i with s | x
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, restrW_inl, ψX]
      show Ideal.Quotient.mk L (Ser.X O s) = σ (χ _)
      rw [σχ]; rfl
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, restrW_inr, ψX, map_zero]
      show (0 : 𝒰 O D.K (k + k + 1) ⧸ L) = σ (Ideal.Quotient.mk K _)
      rw [σmk, σc]
      show (0 : 𝒰 O D.K (k + k + 1) ⧸ L) = Ideal.Quotient.mk L (toLoc O D.K (k + k + 1) (restrL O k (Ser.X O (Sum.inr x))))
      rw [restrL_inr, map_zero, map_zero]
  have wc : wAll O k S b₀ ≤ centre O k 𝔶 S b₀ := fun x hx => by
    show restrW O k x ∈ L
    have h2 := congrArg (fun f => f x) hσψ
    simp only [AlgHom.comp_apply] at h2
    have h1 : ψt x = 0 := wAllψ hx
    rw [h1, map_zero] at h2
    exact Ideal.Quotient.eq_zero_iff_mem.1 h2
  have cprime : (centre O k 𝔶 S b₀).IsPrime := Ideal.comap_isPrime _ _
  have cnlCore : IsCNL (Ser O (WCo D k) ⧸ wCore O k S) := by
    rw [wCore_eq]; exact (Rep.IsProblem.universal (problem_w k O S (D := D))).1
  have cnlU : IsCNL (Ser O (WCo D k) ⧸ wAll O k S b₀) := Smo.isCompleteNoetherianLocal_quotient_of_le le_sup_left wc cprime
  set U₁ := Ser O (WCo D k) ⧸ wAll O k S b₀
  let j₁ : A₁ →+* U₁ := Ideal.quotientMap _ (LocalToLocusCoordHom O k).toRingHom (wLoc_le O k S b₀)
  let ιU' : 𝒰 O D.K (k + k + 1) ⧸ sols O (k + k + 1) S →+* U₁ :=
    Ideal.quotientMap _ (solutionInclusion O k).toRingHom ((sols_le O k S).trans (Ideal.comap_mono le_sup_left))
  let τU : U₁ →+* 𝒰 O D.K (k + k + 1) ⧸ L := Ideal.Quotient.lift _ ((Ideal.Quotient.mk L).comp (restrW O k).toRingHom)
    (fun x hx => Ideal.Quotient.eq_zero_iff_mem.2 (wc hx))
  have τι : τU.comp ιU' = ω := by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun x => ?_)
    show Ideal.Quotient.mk L (restrW O k (solutionInclusion O k x)) = Ideal.Quotient.mk L x
    rw [restriction_solutionInclusion_eq]
  have ιUl : IsLocalHom ιU' := by
    have : IsLocalHom (τU.comp ιU') := by rw [τι]; exact ωl
    exact isLocalHom_of_comp ιU' τU
  have mem₁ : ∀ i, ιU' (π₀ (MvPowerSeries.X i)) ∈ maximalIdeal U₁ := fun i => map_nonunit ιU' _ (Smo.X_mem s₀ i)
  obtain ⟨π₁, π₁c, π₁x⟩ := Smo.ev j₁ (maximalIdeal U₁) (fun i => ιU' (π₀ (MvPowerSeries.X i))) mem₁
  have jι : ∀ c, j₁ (ιL' c) = ιU' (Ideal.quotientMap _ (toLoc O D.K (k + k + 1)).toRingHom h₀.le c) := by
    refine Ideal.Quotient.mk_surjective.forall.2 fun x => ?_
    show Ideal.Quotient.mk _ (LocalToLocusCoordHom O k (ιL O k x)) = Ideal.Quotient.mk _ (solutionInclusion O k (toLoc O D.K (k + k + 1) x))
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, comm]
  have E1 : ∀ y, π₁ (mι y) = ιU' (π₀ y) := Smo.ps_ext (π₁.comp mι) (ιU'.comp π₀)
    (fun i => by simpa [mι, π₁x] using mem₁ i)
    (fun c => by
      simp only [mι, RingHom.comp_apply, MvPowerSeries.map_C, π₁c, jι]
      rw [← RingHom.comp_apply π₀ MvPowerSeries.C, hc₀])
    (fun i => by simp [mι, π₁x])
  let ψ : U₁ →+* MvPowerSeries (Fin a) A₁ ⧸ K := Ideal.Quotient.lift _ ψt.toRingHom wAllψ
  have ψmk : ∀ x, ψ (Ideal.Quotient.mk _ x) = ψt x := fun x => Ideal.Quotient.lift_mk _ _ _
  have χc : ∀ r : O, χ (algebraMap O _ r) = algebraMap O (MvPowerSeries (Fin a) A₁ ⧸ K) r := fun r => by
    rw [IsScalarTower.algebraMap_apply O (𝒰 O D.K (k + k + 1)) (𝒰 O D.K (k + k + 1) ⧸ sols O (k + k + 1) S),
      Ideal.Quotient.algebraMap_eq, ← AlgHom.commutes (toLoc O D.K (k + k + 1)), ← hc₀', χπ, ← ν₀c]
    simp only [mι, MvPowerSeries.map_C]
    rw [show ιL' (Ideal.Quotient.mk _ (algebraMap O _ r)) = Ideal.Quotient.mk _ (ιL O k (algebraMap O _ r)) from
      Ideal.quotientMap_mk .., AlgHom.commutes]
    rfl
  have χAc : ∀ r : O, (χ.comp (Ideal.Quotient.mk (sols O (k + k + 1) S))) (algebraMap O _ r) =
      algebraMap O (MvPowerSeries (Fin a) A₁ ⧸ K) r := fun r => by
    rw [RingHom.comp_apply, ← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply, χc]
  let χA : 𝒰 O D.K (k + k + 1) →ₐ[O] MvPowerSeries (Fin a) A₁ ⧸ K :=
    { χ.comp (Ideal.Quotient.mk _) with commutes' := χAc }
  have mkSl : IsLocalHom (Ideal.Quotient.mk (sols O (k + k + 1) S)) := .of_surjective _ Ideal.Quotient.mk_surjective
  have χAl : IsLocalHom χA := by
    have h := RingHom.isLocalHom_comp χ (Ideal.Quotient.mk (sols O (k + k + 1) S))
    exact ⟨h.1⟩
  have E2' : χA = ψt.comp (solutionInclusion O k) := Ser.hom_ext _ _ fun s => by
    rw [AlgHom.comp_apply, solutionInclusion_X_eq_inl, ψX]; rfl
  have E2 : ∀ u, ψ (ιU' u) = χ u := Ideal.Quotient.mk_surjective.forall.2 fun x => by
    show ψ (Ideal.Quotient.mk _ (solutionInclusion O k x)) = χ (Ideal.Quotient.mk _ x)
    rw [ψmk, ← AlgHom.comp_apply, ← E2']; rfl
  have mkKl : IsLocalHom (Ideal.Quotient.mk K) := .of_surjective _ Ideal.Quotient.mk_surjective
  have hψπ : ∀ y, ψ (π₁ y) = Ideal.Quotient.mk K y := Smo.ps_ext (ψ.comp π₁) (Ideal.Quotient.mk K)
    (fun i => by
      rw [RingHom.comp_apply, π₁x, E2, χπ]; simp only [mι, MvPowerSeries.map_X]
      exact map_nonunit (Ideal.Quotient.mk K) _ (fun h => by simpa using h.map (MvPowerSeries.constantCoeff (σ := Fin a) (R := A₁))))
    (fun c => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective c
      rw [RingHom.comp_apply, π₁c]
      show ψ (Ideal.Quotient.mk _ (LocalToLocusCoordHom O k x)) = _
      rw [ψmk, ← AlgHom.comp_apply, νFW]; rfl)
    (fun i => by rw [RingHom.comp_apply, π₁x, E2, χπ]; simp only [mι, MvPowerSeries.map_X])
  have kerle : RingHom.ker π₁ ≤ K := fun y hy => by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hψπ, RingHom.mem_ker.1 hy, map_zero]
  have Kle : K ≤ RingHom.ker π₁ := Ideal.map_le_iff_le_comap.2 fun y hy => by
    rw [Ideal.mem_comap, RingHom.mem_ker, E1, RingHom.mem_ker.1 hy, map_zero]
  let ρ : MvPowerSeries (Fin a) A₁ ⧸ K →+* U₁ := Ideal.Quotient.lift K π₁ Kle
  have ρχ : ∀ u, ρ (χ u) = ιU' u := s₀.forall.2 fun y => by
    rw [χπ]; exact (Ideal.Quotient.lift_mk _ _ _).trans (E1 y)
  have ρc : ∀ r : O, ρ (algebraMap O _ r) = algebraMap O U₁ r := fun r => by
    rw [← ν₀c]
    show π₁ (MvPowerSeries.C _) = _
    rw [π₁c]
    show Ideal.Quotient.mk _ (LocalToLocusCoordHom O k (algebraMap O _ r)) = _
    rw [AlgHom.commutes]; rfl
  let ρA : (MvPowerSeries (Fin a) A₁ ⧸ K) →ₐ[O] U₁ := { ρ with commutes' := ρc }
  have locU : IsLocalHom (algebraMap O U₁) := by
    rw [IsScalarTower.algebraMap_eq O (Ser O (WCo D k)) U₁]
    have : IsLocalHom (algebraMap O (Ser O (WCo D k))) := AnalyticLocalRing.loc
    have : IsLocalHom (Ideal.Quotient.mk (wAll O k S b₀)) := .of_surjective _ Ideal.Quotient.mk_surjective
    exact RingHom.isLocalHom_comp _ _
  have analU : AnalyticLocalRing O U₁ := AnalyticLocalRing.of_isCNL
  have mkUl : IsLocalHom (Ideal.Quotient.mkₐ O (wAll O k S b₀)) :=
    ⟨(IsLocalHom.of_surjective (Ideal.Quotient.mk (wAll O k S b₀)) Ideal.Quotient.mk_surjective).1⟩
  have ρψ' : Ideal.Quotient.mkₐ O (wAll O k S b₀) = ρA.comp ψt := Ser.hom_ext _ _ fun i => by
    rcases i with s | x
    · rw [AlgHom.comp_apply, ψX]
      show _ = ρ (χ _)
      rw [ρχ]
      show _ = Ideal.Quotient.mk _ (solutionInclusion O k (Ser.X O s))
      rw [solutionInclusion_X_eq_inl]; rfl
    · rw [AlgHom.comp_apply, ψX]
      show _ = π₁ (MvPowerSeries.C _)
      rw [π₁c]
      show _ = Ideal.Quotient.mk _ (LocalToLocusCoordHom O k (Ser.X O (Sum.inr x)))
      rw [FW_X_inr]; rfl
  have surj : Function.Surjective π₁ := Ideal.Quotient.mk_surjective.forall.2 fun x => by
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (ψ (Ideal.Quotient.mk _ x))
    refine ⟨y, ?_⟩
    have : ρ (Ideal.Quotient.mk K y) = π₁ y := Ideal.Quotient.lift_mk _ _ _
    rw [← this, hy, ψmk]
    exact (congrArg (fun f => f x) ρψ').symm
  have cnlD : IsCNL (Ser O (WCo D k) ⧸ centre O k 𝔶 S b₀) := Smo.isCompleteNoetherianLocal_quotient_of_le wc le_rfl cprime
  refine Smo.of_pres cprime wc (wLoc_le O k S b₀) π₁ surj (fun x => π₁c _) ?_
  intro l hl
  let φ₀ : 𝒰 O D.K (k + k + 1) ⧸ sols O (k + k + 1) S →+* Ser O (WCo D k) ⧸ centre O k 𝔶 S b₀ :=
    (Ideal.Quotient.factor wc).comp ιU'
  have fl : IsLocalHom (Ideal.Quotient.factor wc) := .of_surjective _ (Ideal.Quotient.factor_surjective wc)
  have φ₀l : IsLocalHom φ₀ := RingHom.isLocalHom_comp _ _
  have hker : ∀ x, φ₀ (Ideal.Quotient.mk _ x) = 0 → x ∈ L := fun x hx => by
    have h1 : solutionInclusion O k x ∈ centre O k 𝔶 S b₀ := Ideal.Quotient.eq_zero_iff_mem.1 hx
    have h2 : restrW O k (solutionInclusion O k x) ∈ L := h1
    rwa [restriction_solutionInclusion_eq] at h2
  obtain ⟨u, hu, st⟩ := h₀.strong φ₀ hker
  have hl₀ : Smo.Fn (φ₀.comp π₀) (RingHom.ker π₀) fun y => l (mι y) :=
    hl.comp mι (fun y => by simp only [RingHom.comp_apply, E1]; rfl)
      (fun y hy => by rw [RingHom.mem_ker, E1, RingHom.mem_ker.1 hy, map_zero])
  obtain ⟨d₀, hd₀, d₀c, d₀k⟩ := Smo.Strong.weak st MvPowerSeries.C π₀ s₀ (fun c => RingHom.congr_fun hc₀ c) hl₀
  set φ₁ := (Ideal.Quotient.factor wc).comp π₁
  let d₁ : MvPowerSeries (Fin a) A₁ → Ser O (WCo D k) ⧸ centre O k 𝔶 S b₀ :=
    fun y => ∑ i, φ₁ (CompatibilityTheory.MvPowerSeries.pderiv A₁ i y) * d₀ (MvPowerSeries.X i)
  have hd₁ : Smo.Der φ₁ d₁ := ⟨fun x y => by simp only [d₁, map_add, add_mul, Finset.sum_add_distrib], fun x y => by
    show ∑ i, φ₁ (CompatibilityTheory.MvPowerSeries.pderiv A₁ i (x * y)) * d₀ (MvPowerSeries.X i) =
      φ₁ x * ∑ i, φ₁ (CompatibilityTheory.MvPowerSeries.pderiv A₁ i y) * d₀ (MvPowerSeries.X i) +
        φ₁ y * ∑ i, φ₁ (CompatibilityTheory.MvPowerSeries.pderiv A₁ i x) * d₀ (MvPowerSeries.X i)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]; ring⟩
  have d₁C : ∀ c, d₁ (MvPowerSeries.C c) = 0 := fun c => by simp [d₁, MvPowerSeries.pderiv_C]
  have d₁X : ∀ j, d₁ (MvPowerSeries.X j) = d₀ (MvPowerSeries.X j) := fun j => by
    simp [d₁, MvPowerSeries.pderiv_X, Pi.single_apply]
  have d₁ι : ∀ y, d₁ (mι y) = d₀ y := Smo.Der.ext (φ := φ₀.comp π₀)
    (fun i => map_nonunit φ₀ _ (Smo.X_mem s₀ i))
    (hd₁.comp mι (fun y => by simp only [φ₁, RingHom.comp_apply, E1]; rfl)) hd₀
    (fun c => by simp only [mι, MvPowerSeries.map_C, d₁C, d₀c])
    (fun i => by simp only [mι, MvPowerSeries.map_X, d₁X])
  refine ⟨u, hu, d₁, hd₁, d₁C, fun x hx => ?_⟩
  have F := (hl.smul u).sub hd₁
  have hKF : K ≤ F.ker := Ideal.map_le_iff_le_comap.2 fun y hy =>
    ⟨by rw [RingHom.mem_ker, E1, RingHom.mem_ker.1 hy, map_zero], by
      show u * l (mι y) - d₁ (mι y) = 0
      rw [d₁ι, d₀k y hy, sub_self]⟩
  exact (sub_eq_zero.1 (hKF (kerle hx)).2).symm

theorem wReg_of_localDescMorphism (HW : WLocHead O D k) : WRegHead O D k :=
  wReg_of_loc O k HW fun _ _ U _ _ hb hb₀ HL => smoothAt_localToLocusCoordHom_centre O k U hb hb₀ HL

end ArtinAllFieldsProofs.TwoFlagLocus.W
