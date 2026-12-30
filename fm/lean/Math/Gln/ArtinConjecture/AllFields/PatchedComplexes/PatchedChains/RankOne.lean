import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Units
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.VanishingOrder
import Gln.ArtinConjecture.AllFields.PatchedComplexes.RankOne.PatchedResolution
import Gln.ArtinConjecture.AllFields.PatchedComplexes.RankOne.ResolutionDomination
import Gln.ArtinConjecture.AllFields.PatchedComplexes.RankOne.DegreeZeroOperators
import Gln.ArtinConjecture.AllFields.PatchedComplexes.RingTheory.UnitBases
import Gln.ArtinConjecture.AllFields.PatchedComplexes.RingTheory.DirectFactor
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
noncomputable section
open scoped Classical
namespace ArtinAllFields.Pat
open CategoryTheory ArtinSoluble Iwasawa Filter ArtinAllFields.CyclicPatchedModules Fld.Lev
open ArtinAllFields.Cx (IsClassFn part princ unif IsSUnit)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {W Γ Δ : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ] (κ : KroneckerClassFamily E W)

theorem RankOne₂.glob_congr (h : S.HasSplitArtinAndInjectiveUnits) (δ : S.Tor N →ₜ* Γ) (k) (x : ∀ i, StageIdeles F i) :
    (lim W Γ fun i => chr W δ i k (part (S.st i.2) (x i)) - chrCl W (δ.comp (S.glob k)) i (part (S.st i.2) (x i))) ∈ (S.GlobalCharacterIdeal (OO W) k).map (push _ δ) := by
  let y (i : StageIndex₂) : StageIdeles F i := part (S.st i.2) (x i)
  have e : limCl S y = S.art (ideleLimit S y) := by
    refine Tendsto.limUnder_eq (((S.art.continuous.tendsto _).comp (tendsto_nhds_limUnder ⟨_, (NatHyperfilter.map _).le_nhds_lim⟩)).congr fun j => ?_)
    exact (S.isRecCl.unram _ (.of_forall fun m v hv => (ArtinAllFields.Cx.Lc.valuation_part ..).trans (if_neg hv))).symm
  change lim W Γ ((fun i => (chr W δ i k (y i)).1) - fun i => (chrCl W _ i (y i)).1) ∈ _
  rw [map_sub, lim_chr, (approx_chrCl W _).lim, e]
  generalize ideleLimit S y = a
  have : of (OO W) (S.emb k (a / S.sec (S.art a))) - 1 ∈ S.GlobalCharacterIdeal (OO W) k := of_sub_one_mem_augIdeal ⟨_, S.mem_U.2 (by simp [h.artin_section]), rfl⟩
  have := Ideal.mem_map_of_mem (push _ δ) (Ideal.mul_mem_right (of _ (S.emb k (S.sec (S.art a)))) _ this)
  rwa [sub_mul, one_mul, ← map_mul, ← map_mul, div_mul_cancel, map_sub, push_of, push_of] at this

theorem RankOne₂.wd_pi {G H : ℕ → Type} [∀ m, CommGroup (G m)] [∀ m, CommGroup (H m)] (f : ∀ m, G m →* H m) {q r} (u : ∀ m, Fin (r + 1) → G m)
    (g : CyclicTimesLatticeGroup q r) (m) : wd (fun a m => f m (u m a)) g m = f m (wd (u m) g) := by simp [wd]

set_option maxHeartbeats 500000 in
variable (W) in
theorem RankOne₂.exists_model (h : S.HasSplitArtinAndInjectiveUnits) (B : UBasis S) (δ : S.Tor 1 →ₜ* Γ) (par : IsPar δ) (𝒮) :
    ∃ (P : ∀ i : StageIndex₂, CyclicPatchedModules.Cx (StageRing W Γ i.1)) (n : ℤ → ℕ) (_ : ∀ (i : StageIndex₂) k, Module.Basis (Fin (n k)) (StageRing W Γ i.1) ((P i).X k))
      (ε : (pat (lim W Γ) P).X 0 →ₗ[Iwasawa (OO W) Γ] _ ⧸ (S.GlobalCharacterIdeal (OO W) 0).map (push (OO W) δ)),
      IsRes _ ε ∧ n 0 = 1 ∧ ∀ᶠ i in StageUltrafilter₃, Dom (P i) (stY W δ 𝒮 i) := by
  have := CyclicPatchedModules.LocalRingTheory.q_ne F
  have : IsNoetherianRing (MonoidAlgebra ℤ (CyclicTimesLatticeGroup F.q B.r)) := Algebra.FiniteType.isNoetherianRing ℤ _
  obtain ⟨P, n, b, ε, n0, res⟩ := exists_res (groupRingAugmentationIdeal (CyclicTimesLatticeGroup F.q B.r))
  choose! ι hι using fun m => exists_wd (q := F.q) (B.u m)
  have (i : StageIndex₂) : ∃ f : MonoidAlgebra ℤ (CyclicTimesLatticeGroup F.q B.r) →+* StageRing W Γ i.1, ∀ g, f (.of ℤ _ g) = chr W δ i 0 (princ (ι i.2 g)) :=
    ⟨(MonoidAlgebra.lift ℤ _ _ ((Units.coeHom _).comp ((chr W δ i 0).comp (princ.comp (ι i.2))))).toRingHom, fun _ => MonoidAlgebra.lift_of _ _⟩
  choose f hf using this
  choose c hc using fun i => tens_basis (f i) b
  obtain ⟨c', hc'⟩ := exists_basis_toMatrix_pL (lim W Γ) c
  obtain ⟨j, dense, pure, hj⟩ := exists_dense B.basis
  have : IsFiniteZpModule p S.U := .subgroup _ (isClosed_singleton.preimage S.art.continuous)
  obtain ⟨g, fl, hg⟩ := flat_lattice (OO W) j dense pure
  obtain ⟨ρ, hρ⟩ := par
  obtain ⟨σ, hσ⟩ := CyclicPatchedModules.LocalRingTheory.exists_retraction h
  obtain ⟨u, hu⟩ : ∃ u : S.U →ₜ* Γ, ∀ a, u a = δ (S.emb 0 a) := ⟨(δ.comp (S.emb 0)).comp ⟨S.U.subtype, continuous_subtype_val⟩, fun _ => rfl⟩
  have e : (push (OO W) u).toRingHom.comp g = (lim W Γ).comp (RingHom.pi f) := MonoidAlgebra.ringHom_ext' (RingHom.ext_int _ _) (MonoidHom.ext fun a => by
    change push _ u (g (.of ℤ _ a)) = lim W Γ fun i => f i (.of ℤ _ a)
    rw [hg, push_of, hu, hj, ← map_wd S.localArtinSymbol, ← ideleLimit_const, ← lim_chr]
    refine (isLim W Γ).congr (StageUltrafilter₃.of_forall fun k => B.stage.mono fun m s => ?_)
    rw [hf, hι m s.root]
    exact congrArg (fun x => (chr W δ (k, m) 0 x).1)
      (wd_pi (G := fun m => (F.StageField m)ˣ) (H := fun m => (ArtinAllFields.Cx.Af (F.StageField m))ˣ) (fun m => princ (K := F.StageField m)) B.u a m :))
  have I : (S.GlobalCharacterIdeal (OO W) 0).map (push (OO W) δ) = (groupRingAugmentationIdeal _).map ((push (OO W) u).toRingHom.comp g) := by
    have : (groupRingAugmentationIdeal _).map g = augIdeal (OO W) (Set.range j) := by
      simp only [augIdeal, Ideal.map_span, ← Set.range_comp, Function.comp_def, map_sub, hg, map_one]
    rw [← Ideal.map_map, this, ← augIdeal_topologicalClosure (Set.range j), Subgroup.topologicalClosure_coe, (Dense.mono Subgroup.subset_closure dense).closure_eq]
    simp only [Fld.Lev.GlobalCharacterIdeal, augIdeal, Ideal.map_span, Set.image_image]
    congr 1; ext; simp [hu]
  obtain ⟨ε', r⟩ := res.flat (fl.comp (CyclicPatchedModules.LocalRingTheory.flat_push u (σ.comp ((Pi.evalMonoidHom _ 0).comp ρ.toMonoidHom)) fun a => by
    change σ (ρ (u a) 0) = a
    rw [hu, hρ]; exact hσ a)) b c' fun k l => Matrix.ext fun s t =>
      (hc' k l (fun i => coefficientEntry (OperatorCalculus.tens (f i)) (dif P k l)) s t).trans (by simp only [hc, e]; rfl)
  rw [I]
  exact ⟨_, n, c, ε', r, n0, StageUltrafilter₃.of_forall fun k => B.stage.mono fun m s => dom_one (F.side m) s (hι m s.root)
    ⟨S.isLev_st m, StageRing.nil, fun _ => (isChar W δ (k, m)).smooth 0⟩ (fun g => (hf (k, m) g).trans (congrArg Units.val (chr_part δ (k, m) 0 _).symm))
    res (ord_one _ _ _ _) _⟩

open RankOne₂ in
theorem real_one (h : S.Ample) (δ : S.Tor 1 →ₜ* Γ) (par : IsPar δ) (e) : (real κ).One δ (S.ends e 1) := by
  obtain ⟨B⟩ := exists_uBasis h
  have L := isLim W Γ
  obtain ⟨P, n, b, ε, res, n0, dom⟩ := exists_model W (Fld.Lev.Ample.hypU h) B δ par (S.ends e 1)
  obtain ⟨𝔞, le, eq⟩ : ∃ 𝔞, Into (lim W Γ) 𝔞 ((S.GlobalCharacterIdeal (OO W) 0).map (push _ δ)) ∧ ∀ (i : StageIndex₂) (x : StageIdeles F i),
      (chr W δ i 0 (part (S.st i.2) x)).1 - chrCl W (δ.comp (S.glob 0)) i (part (S.st i.2) x) ∈ 𝔞 i := by
    refine ⟨_, ?_, fun i x => Ideal.subset_span (Set.mem_range_self x)⟩
    refine L.into_span (fun _ => Set.range_nonempty _) fun a m => ?_
    choose x e using m
    rw [← funext e]; exact glob_congr (Fld.Lev.Ample.hypU h) δ 0 x
  choose m cl one Z T pol using fun i : StageIndex₂ => RankOne₂.exists_mass (F.side i.2) (κ.kr F Γ i) ⟨S.isLev_st _, StageRing.nil, fun _ => (isChar W δ i).smooth 0⟩
    (isClassFn_chrCl W _ i) (eq i) (ord_one _ _ (chr W δ i) (supp (S.ends e 1) i.2)) (isDG_ordinaryChains _ _ _ _) (κ.zetaKernel_eq_ker i)
  obtain ⟨ι, π, id, sc, ker⟩ := exists_piece L b res n0 dom (fun i => LinearMap.ext fun _ => (cx_pos _ (by omega)).elim _ _) le m cl one
  obtain ⟨c, -⟩ := exists_basis_toMatrix_pL (lim W Γ) b
  refine ⟨_, ι, π, fun k => ⟨.of_basis (c k), .of_basis (c k)⟩, res.isLine, res.pos, id, fun T le => ⟨1, fun l hl => ?_⟩, fun w hw φ fr => ?_, fun l kl => ?_⟩
  · have a := ((approx_spec hl).down κ hl le (δ.comp (S.glob 0))).lim fun _ => 1
    rw [show limCl T (fun _ => 1) = 1 from (limCl_const 1).trans (map_one _)] at a
    conv_rhs at a => simp only [CyclicPatchedModules.conv, one_mul, mul_one]
    rw [Units.val_one, one_smul, ← a]
    exact sc (stZ κ δ _ T (approx l)) _ (.of_forall fun i => Z i _ (S.st_mono T le _) (T.isLev_st _) _ ((approx_spec hl).cls i))
  · have := sc (stT W δ _ (F.prime w) 1) (-fun i : StageIndex₂ => (chrCl W (δ.comp (S.glob 0)) i (unif ((F.prime w).st i.2))).1)
      (StageUltrafilter₃.of_forall fun k => (S.mem_st (F.prime w)).mono fun m e => T (k, m) _ (e.not.2 (by simpa using hw)))
    rwa [map_neg, (approx_chrCl W _).lim, limCl_const fun m => unif ((F.prime w).st m), S.isRecCl.frob w hw φ fr, neg_smul, sub_neg_eq_add] at this
  generalize (S.GlobalCharacterIdeal (OO W) 0).map (push (OO W) δ) = I at le kl ⊢
  obtain ⟨r, u, rfl⟩ : ∃ (r : ℕ) (u : Fin (r + 1) → _), CyclicPatchedModules.ParameterIdeal (lim W Γ ∘ u) = I := by
    obtain ⟨r, v, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian I)
    obtain ⟨u, e : _ ∘ u = _⟩ := L.surj.comp_left (Fin.cons 0 v : Fin (r + 1) → _)
    exact ⟨r, u, by rw [e]; simp [CyclicPatchedModules.ParameterIdeal]⟩
  obtain ⟨la, ap, k⟩ := exists_stKills u kl
  have lu : Into (lim W Γ) (fun i => spanPSupIU p (u · i)) (spanPSupIU p (lim W Γ ∘ u)) := fun a m =>
    (map_span_prime_sup_parameterIdeal _ p u).le (Ideal.mem_map_of_mem _ ((FrameProduct.mem_iff FrameProduct.isProd_spanPSupIU).2 m))
  rw [ap.Z_eq κ le_rfl]
  exact (ker (stZ κ δ _ S la) _ _ (RankOne₂.into_sup lu le) (StageUltrafilter₃.of_forall fun j => B.stage.mono fun m s =>
    pol (j, m) _ _ s.pic (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)) (k _).1 (k _).2)).mono (sup_le le_rfl le_sup_right)

end ArtinAllFields.Pat
