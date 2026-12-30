import Gln.Functoriality.SmallRank.PadicGroups.GenericRepresentations.JacquetModules
import Gln.Functoriality.SmallRank.PadicGroups.GenericRepresentations.ShalikaGenericity
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.OpenCell
import Gln.Functoriality.SmallRank.PadicGroups.GenericRepresentations.GelfandKazhdan
import Gln.Functoriality.SmallRank.PadicGroups.Decompositions.GindikinKarpelevichPositivity
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.BernsteinZelevinskyTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G2 SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red AutomorphicRepresentationsGL.Lc LB PiTensorProduct
open LocalHarmonicAnalysis.Jac hiding act AA
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {V : Type} [AddCommGroup V] [Module ℂ V]
def IsGLWhittakerFunctional {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (ψ : AddChar (Fv F v) Circle)
    (π : Representation ℂ (GLv ι v) V) (l : V →ₗ[ℂ] ℂ) : Prop :=
  ∀ u, WhittakerFunctionals.IsUpperUnitriangular₄ u → ∀ y, l (π u y) = (ψ (supA u.val) : ℂ) * l y
theorem bigN : Big (UpperUnipotentGroup n v) := big_of isClosed_unitriangularGroup (by rw [upperUnipotentGroup_eq_comap_siegelLevi]; exact G2.exh isClosedEmbedding_mSH _)
theorem exists_whittakerFunctional_extend_of_subrepresentation (hc : Continuous ψ) {π : Representation ℂ (GLv (Fin n) v) V} (hs : Smooth π) {A} (hA : Inv π A)
    {l} (hl : IsGLWhittakerFunctional ψ (sub π A hA) l) : ∃ L, IsGLWhittakerFunctional ψ π L ∧ ∀ y : A, L y = l y := by
  obtain ⟨κ, hκ, eκ⟩ := exists_kappa (n := n) hc
  let χ : UpperUnipotentGroup n v →* ℂˣ := MonoidHom.toHomUnits ⟨⟨fun u => κ u, hκ.one⟩, fun a b => hκ.mul _ a.2 _ b.2⟩
  let π' : Representation ℂ (UpperUnipotentGroup n v) V := tw (π.comp (UpperUnipotentGroup n v).subtype) χ
  have e : ∀ u y, π' u y = κ u • π u y := fun _ _ => rfl
  have s' : Smooth π' := smooth_iff.2 fun y => by
    filter_upwards [continuous_subtype_val.continuousAt.eventually (show ∀ᶠ g in 𝓝 (1 : UpperUnipotentGroup n v).1, π g y = y ∧ κ g = κ 1 from
      (smooth_iff.1 hs y).and (hκ.lc.eventually_eq 1))] with u h
    rw [e, h.1, h.2, hκ.one, one_smul]
  have ex : Jac.IsExhaustedByCompactSubgroups (⊤ : Subgroup (UpperUnipotentGroup n v)) := fun S _ => by
    obtain ⟨J, a, b⟩ := bigN (n := n) (v := v) _ (S.finite_toSet.image Subtype.val).isCompact (by rintro _ ⟨x, -, rfl⟩; exact x.2)
    exact ⟨J.subgroupOf _, le_top, (show IsClosed (UpperUnipotentGroup n v : Set (GLv (Fin n) v)) from isClosed_unitriangularGroup).isClosedEmbedding_subtypeVal.isCompact_preimage a.2.1,
      fun x hx => b ⟨x, hx, rfl⟩⟩
  obtain ⟨T, hT⟩ := LinearMap.exists_extend l
  have hT : ∀ y : A, T y = l y := LinearMap.congr_fun hT
  obtain ⟨R, hR⟩ := exists_fac ((cv π' ⊤).mkQ ∘ₗ A.subtype) l fun y hy => (hT y).symm.trans
    (ex.kill s' (A := A) (fun u _ x hx => A.smul_mem _ (hA _ x hx)) T (fun u _ x hx => by
      rw [e, map_smul, hT ⟨_, hA _ x hx⟩, hT ⟨x, hx⟩, eκ _ u.2, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ (Circle.coe_ne_zero _)]
      exact hl u u.2 ⟨x, hx⟩) y.2 ((Submodule.Quotient.mk_eq_zero _).1 hy))
  refine ⟨R ∘ₗ (cv π' ⊤).mkQ, fun u hu y => ?_, hR⟩
  have := congrArg R ((Submodule.Quotient.eq _).2 (action_sub_mem_coinvariantsKer (π := π') (A := ⊤) (a := ⟨u, hu⟩) trivial y))
  rw [e, Submodule.Quotient.mk_smul, map_smul, eκ _ hu, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ (Circle.coe_ne_zero _)] at this
  exact this
variable (β : Blocks n)
abbrev PB (v : Pl F) (β : Blocks n) := (glD v (Fin n)).P (mu β)
theorem mem_blockParabolic_iff₂ {p} : p ∈ PB v β ↔ ∀ a b, β.blk b < β.blk a → p.val a b = 0 :=
  forall₂_congr fun a b => by simp [mu]; rfl
theorem good_bad {w : GL (Fin n) (Fv F v)} {π ε} (h : IsMonomialMatrix w π ε) (c : Fv F v) : w * (blockPermutationMatrix₃ β v)⁻¹ ∈ PB v β ∨
    ∃ r ∈ UpperUnipotentGroup n v, β.HasLeviComponent (fun _ => 1) (w * r * w⁻¹) ∧ supA r.val = c := by
  by_cases H : ∃ i j, i ⋖ j ∧ β.blk (π.symm i) < β.blk (π.symm j)
  · obtain ⟨i, j, hc, hb⟩ := H
    refine .inr ⟨tv hc.ne c, fun a b e => ?_, Blocks.hasLeviComponent_one_iff.2 (mem_unipotentRadicalGL.2 fun a b e => ?_), ?_⟩
    · rw [transvectionGL_val_apply, if_neg, add_zero]; rintro ⟨rfl, rfl⟩; exact hc.lt.not_ge e
    · rw [h.conj, transvectionGL_val_apply, if_neg, add_zero]
      · by_cases e : a = b
        · subst e; simp [h.1]
        · simp [one_apply_ne e, one_apply_ne (π.injective.ne e)]
      · rintro ⟨rfl, rfl⟩
        simp only [Equiv.symm_apply_apply, neg_le_neg_iff, Nat.cast_le, Fin.val_fin_le] at hb e
        exact hb.not_ge e
    · unfold supA
      rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
      · simp [hc, transvectionGL_val_apply, one_apply_ne hc.ne]
      · intro b _ e; split_ifs with k
        · simp [transvectionGL_val_apply, one_apply_ne k.ne, e.symm]
        · rfl
      · simp
      · intro a _ e
        refine Finset.sum_eq_zero fun b _ => ?_
        split_ifs with k
        · simp [transvectionGL_val_apply, one_apply_ne k.ne, e.symm]
        · rfl
      · simp
  · push Not at H
    have a1 : Antitone (β.blk ∘ π.symm) := (antitone_iff_forall_covBy _).2 fun _ _ k => H _ _ k
    have a2 : Antitone (β.blk ∘ (pi0 β).symm) := antitone_iff_forall_lt.2 fun a b k => by
      have := (pi0_lt β ((pi0 β).symm a) ((pi0 β).symm b)).1 (by simpa using k)
      exact this.elim le_of_lt fun x => x.1.ge
    have e := Tuple.unique_antitone a1 a2
    refine .inl ((mem_blockParabolic_iff₂ β).2 fun a b k => ?_)
    have e1 : (w * (blockPermutationMatrix₃ β v)⁻¹).val * (blockPermutationMatrix₃ β v).val = w.val := congrArg Units.val (inv_mul_cancel_right w _)
    have := congrFun (congrFun e1 a) (pi0 β b)
    simp only [mul_apply (M := (w * (blockPermutationMatrix₃ β v)⁻¹).val), (MW_wQ_pi0 _).2, h.2] at this
    rw [if_neg fun x => k.ne (by have := congrFun e (π a); nth_rw 2 [← x] at this; simpa using this.symm)] at this
    simpa using this
theorem monomial_weylElement (s : Equiv.Perm (Fin n)) : IsMonomialMatrix ((glD v _).w s) s.symm fun _ => 1 := ⟨fun _ => one_ne_zero, fun a b => by
  have := mul_permGL s (1 : GL (Fin n) (Fv F v)) a b
  rw [one_mul, ← gt_gl.φ_w (v := v) (s := s) fun _ => rfl] at this
  refine this.trans ?_
  simp [one_apply, Equiv.eq_symm_apply, eq_comm]⟩
theorem cellsN : ∃ (N : ℕ) (s : Fin N → Equiv.Perm (Fin n)), Cells (PB v β) (UpperUnipotentGroup n v) fun j => (glD v _).w (s j) := by
  obtain ⟨N, s, -, c⟩ := gt_gl.cells (v := v) (mu β) (mu0 n)
  have e : ∀ j, (PB v β : Set _) * {(glD v _).w (s j)} * (UpperUnipotentGroup n v : Set (GLv (Fin n) v)) =
      (PB v β : Set _) * {(glD v _).w (s j)} * ((glD v _).P (mu0 n) : Set (GLv (Fin n) v)) := fun j => Set.ext fun x => by
    simp only [mem_Z]
    refine ⟨fun ⟨p, a, q, b, e⟩ => ⟨p, a, q, fun i j h => (b i j (strictAnti_regularWeight.lt_iff_gt.1 h).le).trans
      (one_apply_ne (strictAnti_regularWeight.lt_iff_gt.1 h).ne'), e⟩, fun ⟨p, a, q, b, e⟩ => ?_⟩
    obtain ⟨t, u, hu, rfl⟩ := borel_dec (mS_mem_parabolicSp_iff.2 b)
    refine ⟨p * ((glD v _).w (s j) * dg t * ((glD v _).w (s j))⁻¹), mul_mem a ((mem_blockParabolic_iff₂ β).2 fun a b c => ?_), u, hu, by
      rw [e]; group⟩
    rw [(monomial_weylElement _).conj, diagonalGL_val, diagonal_apply_ne _ ((s j).symm.injective.ne (by rintro rfl; simp at c))]; simp
  exact ⟨N, s, fun i j h => e j ▸ c.ne i j h, fun g => by simpa only [e] using c.cov g, fun j => by
    simpa only [OO, e] using c.op j⟩
theorem setup (hc : Continuous ψ) (hψ : ψ ≠ 1) :
    ∃ (ν ν₁ : Measure _) (κ : _) (N : ℕ) (w : Fin N → GL (Fin n) (Fv F v)) (j0 : Fin N),
      Setup (PB v β) (UpperUnipotentGroup n v) ν ν₁ κ w j0 ∧ w j0 = blockPermutationMatrix₃ β v ∧ (∀ a ∈ UpperUnipotentGroup n v, κ a = (ψ (supA a.val) : ℂ)⁻¹) ∧
      ∀ j ≠ j0, ∃ r ∈ UpperUnipotentGroup n v, β.HasLeviComponent (fun _ => 1) (w j * r * (w j)⁻¹) ∧ κ r ≠ 1 := by
  obtain ⟨κ, hκ, eκ⟩ := exists_kappa (n := n) hc
  obtain ⟨N, s, C⟩ := cellsN (v := v) β
  obtain ⟨j0, h0⟩ := C.cov (blockPermutationMatrix₃ β v)
  have cV : IsClosed (UpperUnipotentGroup n v : Set (GL (Fin n) (Fv F v))) := isClosed_unitriangularGroup
  have cP := (glD v (Fin n)).P_closed (mu β)
  have cW : IsClosed ((UpperUnipotentGroup n v ⊓ Pw (PB v β) (blockPermutationMatrix₃ β v) : Subgroup _) : Set (GL (Fin n) (Fv F v))) :=
    cV.inter (cP.preimage (f := fun x => blockPermutationMatrix₃ β v * x * (blockPermutationMatrix₃ β v)⁻¹) (by fun_prop))
  obtain ⟨ν, hν⟩ := exists_haarMeasure_of_closed_subgroup cV bigN
  obtain ⟨ν₁, hν₁⟩ := exists_haarMeasure_of_closed_subgroup cW (bigN.sub cW inf_le_left)
  obtain ⟨c, hc⟩ : ∃ c, ψ c ≠ 1 := by
    by_contra h; push Not at h; exact hψ (DFunLike.ext _ _ h)
  refine ⟨ν, ν₁, κ, N, Function.update (fun j => (glD v _).w (s j)) j0 (blockPermutationMatrix₃ β v), j0, ⟨bigN, hν, by simpa using hν₁, hκ, cP, cV,
    C.congr fun j => ?_⟩, by simp, eκ, fun j hj => ?_⟩
  · by_cases e : j = j0
    · subst e; simpa using h0
    · rw [Function.update_of_ne e]; exact self_mem_doubleCoset₂ _
  · rw [Function.update_of_ne hj]
    rcases good_bad β (monomial_weylElement (s j)) c with h | ⟨r, hr, a, b⟩
    · refine (C.ne j j0 hj ?_).elim
      rw [← doubleCoset_eq_of_mem₂ h0]; exact mem_Z.2 ⟨_, h, 1, one_mem _, by simp⟩
    · exact ⟨r, hr, a, by rw [eκ r hr, b]; simpa [Circle.coe_eq_one] using hc⟩
variable {β} (π : ∀ i, Rp (GLv (β.B i) v))
abbrev BlockInducingRepresentation : Representation ℂ (PB v β) (⨂[ℂ] i, (π i).Y) := (nT π).comp (lv β).pm
abbrev BlockInducedRepresentation := (AutomorphicComparison.rightInvariant_parabolicInducedSpace β π 0).rep
variable {π}
theorem diagonalBlocks_leviComponent (p : PB v β) : β.HasLeviComponent ((lv β).pm p) p := Blocks.hasLeviComponent_iff_mul_inv_mem.2 ((lv β).mul_inv_pm_mem_U p)
theorem EB_eq_act_of_inQ {l p} (h : β.HasLeviComponent l p) (hp) (y) : BlockInducingRepresentation π ⟨p, hp⟩ y = act β π 0 l y := by
  rw [h.unique (diagonalBlocks_leviComponent ⟨p, hp⟩), ← nT_eq_act_zero]; rfl
theorem mem_compactInduction_iff_mem_blockInduction {f} : f ∈ compactInductionSubmodule (BlockInducingRepresentation π) Set.univ ↔ f ∈ ParabolicInducedSpace β π 0 := by rw [← ind_eq, (lv β).mem_induced_iff_mem_compactInduction]
theorem blockAction_unitriangular_eq_tensor {l} (hl : ∀ i, WhittakerFunctionals.IsUpperUnitriangular₄ (l i)) (y) : act β π 0 l y = tensorBlockRep π l y := by
  simp [act, fun i => (hl i).det, tensorBlockRep_apply]
theorem bad {κ w} : (∃ r ∈ UpperUnipotentGroup n v, β.HasLeviComponent (fun _ => 1) (w * r * w⁻¹) ∧ κ r ≠ 1) → Bad (UpperUnipotentGroup n v) κ (BlockInducingRepresentation π) w :=
  fun ⟨r, hr, a, b⟩ => ⟨r, hr, (mem_blockParabolic_iff₂ β).2 a.1, LinearMap.ext fun y => (EB_eq_act_of_inQ a _ y).trans (act_one _ _ _ y), b⟩
def lT {ι : Type} [Fintype ι] {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)]
    (lam : ∀ i, Y i →ₗ[ℂ] ℂ) : (⨂[ℂ] i, Y i) →ₗ[ℂ] ℂ := lift ((MultilinearMap.mkPiAlgebra ℂ ι ℂ).compLinearMap lam)
theorem tensorFunctional_tprod₂ {ι : Type} [Fintype ι] {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)]
    (lam : ∀ i, Y i →ₗ[ℂ] ℂ) (x) : lT lam (tprod ℂ x) = ∏ i, lam i (x i) := by simp [lT]
variable {κ : GL (Fin n) (Fv F v) → ℂ} (hκ : ∀ a ∈ UpperUnipotentGroup n v, κ a = (ψ (supA a.val) : ℂ)⁻¹)
include hκ
theorem twistedWhittaker_tensorFunctional {lam} (h : ∀ i, IsGLWhittakerFunctional ψ (π i).π (lam i)) : TW (UpperUnipotentGroup n v) κ (BlockInducingRepresentation π) (blockPermutationMatrix₃ β v) (lT lam) := fun r hr hp y => by
  have hl := diagonalBlocks_leviComponent ⟨_, hp⟩
  obtain ⟨a, b⟩ := W1 hr hl
  rw [EB_eq_act_of_inQ hl, blockAction_unitriangular_eq_tensor a, hκ r hr, b, psi_sum, inv_mul_eq_iff_eq_mul₀ (Finset.prod_ne_zero_iff.2 fun i _ => Circle.coe_ne_zero _)]
  induction y using PiTensorProduct.induction_on with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, mul_add]
  | smul_tprod c x =>
    simp only [map_smul, tensorBlockRep_apply, map_tprod, tensorFunctional_tprod₂, fun i => h i _ (a i), Finset.prod_mul_distrib, smul_eq_mul]
    ring
theorem tw_slice {ℓ} (hℓ : TW (UpperUnipotentGroup n v) κ (BlockInducingRepresentation π) (blockPermutationMatrix₃ β v) ℓ) (x i) :
    IsGLWhittakerFunctional ψ (π i).π (ℓ ∘ₗ (tprod ℂ (s := fun j => (π j).Y)).toLinearMap x i) := fun u hu y => by
  have ut : ∀ j, WhittakerFunctionals.IsUpperUnitriangular₄ ((Pi.mulSingle i u : ∀ j, GLv (β.B j) v) j) := fun j => by
    by_cases k : j = i
    · subst k; rw [Pi.mulSingle_eq_same]; exact hu
    · rw [Pi.mulSingle_eq_of_ne k]; exact fun _ _ _ => rfl
  have hr := W2 ut
  have e1 : blockPermutationMatrix₃ β v * ((blockPermutationMatrix₃ β v)⁻¹ * β.levi (Pi.mulSingle i u) * blockPermutationMatrix₃ β v) * (blockPermutationMatrix₃ β v)⁻¹ =
    β.levi (Pi.mulSingle i u) := by group
  have hl : β.HasLeviComponent (Pi.mulSingle i u) _ := e1 ▸ Blocks.hasLeviComponent_levi _
  have := hℓ _ hr ((mem_blockParabolic_iff₂ β).2 hl.1) ((tprod ℂ (s := fun j => (π j).Y)).toLinearMap x i y)
  rw [EB_eq_act_of_inQ hl, blockAction_unitriangular_eq_tensor ut, hκ _ hr, (W1 hr hl).2, Finset.sum_eq_single i (fun j _ k => by
    rw [Pi.mulSingle_eq_of_ne k]; convert superdiagonalSum_one (A := Fv F v) (ι := β.B j)) (by simp),
    Pi.mulSingle_eq_same, inv_mul_eq_iff_eq_mul₀ (Circle.coe_ne_zero _)] at this
  exact (congrArg ℓ (emb_eq π x i u y trivial)).trans this
theorem isGLWhittakerFunctional_blockInduced_iff (Λ : (GLv (Fin n) v → _) →ₗ[ℂ] ℂ) : IsGLWhittakerFunctional ψ (BlockInducedRepresentation π) (Λ ∘ₗ Submodule.subtype _) ↔
    ∀ u ∈ UpperUnipotentGroup n v, ∀ f ∈ compactInductionSubmodule (BlockInducingRepresentation π) Set.univ, κ u * Λ (rt u f) = Λ f :=
  forall₂_congr fun u hu => by
    simp only [hκ u hu, inv_mul_eq_iff_eq_mul₀ (Circle.coe_ne_zero _), mem_compactInduction_iff_mem_blockInduction, Subtype.forall]; rfl
omit hκ
variable (hc : Continuous ψ) (h1 : ψ ≠ 1) (g : ∀ i, (π i).Good)
include hc h1 g
theorem exists_whittakerFunctional_factor_of_blockInduced {Λ} (h : IsGLWhittakerFunctional ψ (BlockInducedRepresentation π) Λ) (h0 : Λ ≠ 0) (i) : ∃ l ≠ 0, IsGLWhittakerFunctional ψ (π i).π l := by
  obtain ⟨ν, ν₁, κ, N, w, j0, S, e0, eκ, hb⟩ := setup β hc h1
  obtain ⟨L, rfl⟩ := LinearMap.exists_extend Λ
  by_contra! c
  refine h0 (LinearMap.ext fun f => (Submodule.span_le (p := LinearMap.ker L)).2 ?_
    (S.uniq (fun j hj => bad (hb j hj)) ((lv β).E_smooth (smooth_nS (smooth_ten g))) (lam := 0) (fun ℓ hℓ => ⟨0, ?_⟩)
      (mem_compactInduction_iff_mem_blockInduction.2 f.2) ((ev_mem S.big (one_mem _)).mono fun _ _ _ => by simp [WhittakerFunctionals.TwistedAverage])))
  · rintro _ ⟨u, hu, f, hf, rfl⟩
    simp [(isGLWhittakerFunctional_blockInduced_iff eκ L).1 h u hu f hf]
  · refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
    have := LinearMap.congr_fun (by_contra fun z => c _ z (tw_slice eκ (e0 ▸ hℓ) x i)) (x i)
    rw [LinearMap.comp_apply, emb_self] at this
    simpa using this
theorem exists_whittakerFunctional_blockInduced (h : ∀ i, ∃ l ≠ 0, IsGLWhittakerFunctional ψ (π i).π l) : ∃ Λ ≠ 0, IsGLWhittakerFunctional ψ (BlockInducedRepresentation π) Λ := by
  obtain ⟨ν, ν₁, κ, N, w, j0, S, e0, eκ, hb⟩ := setup β hc h1
  choose lam l0 l1 using h
  choose y hy using fun i => DFunLike.ne_iff.1 (l0 i)
  have hl := e0 ▸ twistedWhittaker_tensorFunctional eκ l1
  obtain ⟨Λ, hΛ⟩ := exists_Lam (P := PB v β) (ν₁ := ν₁) S.big S.hν S.ch (w j0) (lT lam)
  have ev : ∀ f ∈ compactInductionSubmodule (BlockInducingRepresentation π) Set.univ, EventuallyCompactOpen (UpperUnipotentGroup n v) fun J => AA (PB v β) (UpperUnipotentGroup n v) ν ν₁ κ (w j0) (lT lam) J f = Λ f :=
    fun f hf => by
      obtain ⟨J0, -, h⟩ := S.stab (fun j hj => bad (hb j hj)) hf
      have := h.mono fun J _ h => h _ hl
      rwa [hΛ f hf.1.isLocallyConstant _ this]
  obtain ⟨f0, hf0, n0⟩ := S.nonvan ((lv β).E_smooth (smooth_nS (smooth_ten g)))
    (fun s hs => let ⟨m, h⟩ := exists_principalCongruenceSubgroupGL hs; ⟨_, principalCongruenceSubgroupGL_open m, principalCongruenceSubgroupGL_compact m, h⟩) hl (y := tprod ℂ y)
    (by rw [tensorFunctional_tprod₂]; exact Finset.prod_ne_zero_iff.2 fun i _ => hy i)
  refine ⟨Λ ∘ₗ Submodule.subtype _, fun z => ?_, (isGLWhittakerFunctional_blockInduced_iff eκ Λ).2 fun u hu f hf => ?_⟩
  · obtain ⟨J, hJ, e⟩ := (ev f0 hf0).ex
    exact div_ne_zero (n0 J hJ) (by exact_mod_cast (S.hν₁.real_pos (hJ.inf S.cW inf_le_left)).ne')
      (e.trans (LinearMap.congr_fun z ⟨f0, mem_compactInduction_iff_mem_blockInduction.1 hf0⟩))
  · obtain ⟨J, hJ, ⟨a, b⟩, c⟩ := (((ev f hf).and S.big (ev _ (rt_mem_compactInductionSubmodule (q := u) hf fun _ _ => trivial))).and S.big
      (ev_mem S.big hu)).ex
    rw [← a, ← b, AA, AA, ← char_mul_II_translate S.hν S.ch hJ c _ f, mul_div_assoc]
theorem whittakerFunctional_blockInduced_unique (h : ∀ i l l', IsGLWhittakerFunctional ψ (π i).π l → IsGLWhittakerFunctional ψ (π i).π l' → l ≠ 0 → ∃ c : ℂ, l' = c • l) {Λ Λ'}
    (a : IsGLWhittakerFunctional ψ (BlockInducedRepresentation π) Λ) (a' : IsGLWhittakerFunctional ψ (BlockInducedRepresentation π) Λ') (h0 : Λ ≠ 0) : ∃ c : ℂ, Λ' = c • Λ := by
  obtain ⟨ν, ν₁, κ, N, w, j0, S, e0, eκ, hb⟩ := setup β hc h1
  choose lam l0 l1 using exists_whittakerFunctional_factor_of_blockInduced hc h1 g a h0
  have he : ∀ i, ∃ e, lam i e = 1 := fun i => by
    obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 (l0 i)
    exact ⟨(lam i y)⁻¹ • y, by simpa using inv_mul_cancel₀ hy⟩
  choose e he using he
  obtain ⟨L, hL⟩ := exists_Lam (P := PB v β) (ν₁ := ν₁) S.big S.hν S.ch (w j0) (lT lam)
  obtain ⟨-, -, c⟩ := S.main (fun j hj => bad (hb j hj)) ((lv β).E_smooth (smooth_nS (smooth_ten g)))
    (fun s hs => let ⟨m, h⟩ := exists_principalCongruenceSubgroupGL hs; ⟨_, principalCongruenceSubgroupGL_open m, principalCongruenceSubgroupGL_compact m, h⟩) (e0 ▸ twistedWhittaker_tensorFunctional eκ l1)
    (fun h => by simpa [tensorFunctional_tprod₂, he] using LinearMap.congr_fun h (tprod ℂ e))
    (fun ℓ hℓ => ⟨ℓ (tprod ℂ e), PiTensorProduct.ext (MultilinearMap.ext fun x => by
      simpa [tensorFunctional_tprod₂] using multi_uniq (ℓ.compMultilinearMap (tprod ℂ)) lam e he (fun x i =>
        let ⟨c, hc⟩ := h i _ _ (l1 i) (tw_slice eκ (e0 ▸ hℓ) x i) (l0 i)
        ⟨c, fun y => by simpa using LinearMap.congr_fun hc y⟩) x)⟩) hL
  obtain ⟨M, rfl⟩ := LinearMap.exists_extend Λ
  obtain ⟨M', rfl⟩ := LinearMap.exists_extend Λ'
  obtain ⟨x, hx⟩ := c M ((isGLWhittakerFunctional_blockInduced_iff eκ M).1 a)
  obtain ⟨x', hx'⟩ := c M' ((isGLWhittakerFunctional_blockInduced_iff eκ M').1 a')
  have x0 : x ≠ 0 := fun z => h0 (LinearMap.ext fun f => by simpa [z] using hx f (mem_compactInduction_iff_mem_blockInduction.2 f.2))
  exact ⟨x' / x, LinearMap.ext fun f => by
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, Submodule.subtype_apply, hx _ (mem_compactInduction_iff_mem_blockInduction.2 f.2), hx' _ (mem_compactInduction_iff_mem_blockInduction.2 f.2)]
    simp; field_simp⟩
end LocalHarmonicAnalysis.BernsteinZelevinskyTheory
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology MeasureTheory.Measure
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.BernsteinZelevinskyTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red AutomorphicRepresentationsGL.Lc LB PiTensorProduct
open LocalHarmonicAnalysis.Jac hiding act AA
section abs
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {P J : Subgroup G}
theorem cc3 (a b : G) : Continuous fun y => a * y * b := by fun_prop
theorem mod_mul (hV : IsClosed (P : Set G)) {p p' c c'} (h : IsMod P p c) (h' : IsMod P p' c') : IsMod P (p * p') (c * c') := by
  have := locallyCompactSpace_closed_subgroup hV
  refine ⟨haar, inferInstance, fun s hs => ?_⟩
  have := isMod_any h haar (s := (fun y => p'⁻¹ * y * p') ⁻¹' s)
    (((continuous_const.mul continuous_id).mul continuous_const).measurable hs)
  rw [ENNReal.coe_mul, mul_assoc, ← isMod_any h' haar hs]
  refine Eq.trans ?_ this
  congr 1; ext x; simp [mul_assoc]
theorem mod_J (hV : IsClosed (P : Set G)) (ho : IsOpen (J : Set G)) (hc : IsCompact (J : Set G)) {a b : ℝ≥0}
    [LocallyCompactSpace P] (e : a * haar {x : P | x.1 ∈ J} = b * haar {x : P | x.1 ∈ J}) : a = b :=
  ENNReal.coe_injective ((ENNReal.mul_left_inj ((ho.preimage continuous_subtype_val).measure_ne_zero _ ⟨1, J.one_mem⟩)
    (hV.isClosedEmbedding_subtypeVal.isCompact_preimage hc).measure_lt_top.ne).1 e)
theorem mod_cpt (hV : IsClosed (P : Set G)) (ho : IsOpen (J : Set G)) (hc : IsCompact (J : Set G)) {p c}
    (h : IsMod P p c) (hp : p ∈ J) : c = 1 := by
  have := locallyCompactSpace_closed_subgroup hV
  refine mod_J hV ho hc ((isMod_any h haar ho.measurableSet).symm.trans ?_)
  rw [ENNReal.coe_one, one_mul]; congr 1; ext x
  exact (J.mul_mem_cancel_right hp).trans (J.mul_mem_cancel_left (inv_mem hp))
theorem mod_opp {B : Subgroup G} (cP : IsClosed (P : Set G)) (cB : IsClosed (B : Set G)) (ho : IsOpen (J : Set G))
    (hJ : IsCompact (J : Set G)) (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (one : ∀ u ∈ B, u ∈ P → u = 1)
    (iw : ∀ j ∈ J, ∃ p ∈ P ⊓ J, ∃ u ∈ B ⊓ J, j = p * u) {t} (tP : t ∈ P) (tB : ∀ a, a ∈ B ↔ t⁻¹ * a * t ∈ B) {c d : ℝ≥0}
    (hc : IsMod P t c) (hd : (hm B).map (fun x => t⁻¹ * x * t) = d • hm B) : d * c = 1 := by
  have := locallyCompactSpace_closed_subgroup cB
  have := locallyCompactSpace_closed_subgroup cP
  have key : ∀ a ∈ P, ∀ b ∈ B, a * b⁻¹ ∈ J ↔ a ∈ J ∧ b ∈ J := fun a ha b hb =>
    ⟨fun h => by
      obtain ⟨p, hp, u, hu, e⟩ := iw _ h
      have e2 : u * b = p⁻¹ * a := by rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← e]; simp
      have := one _ (mul_mem hu.1 hb) (e2 ▸ mul_mem (inv_mem hp.1) ha)
      exact ⟨inv_mul_eq_one.1 (e2 ▸ this) ▸ hp.2, eq_inv_of_mul_eq_one_right this ▸ inv_mem hu.2⟩,
     fun h => mul_mem h.1 (inv_mem h.2)⟩
  obtain ⟨k, k0, k1, hk⟩ := inProdHaar _ P B μ haar (haarAny B) cP cB
    ((Set.Subsingleton.finite fun a ha b hb => (one a ha.2 ha.1).trans (one b hb.2 hb.1).symm).isCompact)
    (isOpen_iff_mem_nhds.2 (by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      filter_upwards [(ho.preimage (cc3 a⁻¹ b⁻¹)).mem_nhds (by simp)] with y hy
      obtain ⟨p, hp, u, hu, e⟩ := iw _ hy
      exact ⟨a * p, mul_mem ha hp.1, u * b, mul_mem hu.1 hb, by rw [mul_assoc, ← mul_assoc p, ← e]; group⟩))
    inferInstance inferInstance inferInstance inferInstance
  have ms : ∀ s : G, MeasurableSet {g | s⁻¹ * g * s ∈ J} := fun s => (ho.preimage (cc3 s⁻¹ s)).measurableSet
  have f : ∀ s ∈ P, (∀ a, a ∈ B ↔ s⁻¹ * a * s ∈ B) → μ J =
      k * (haar {a : P | s⁻¹ * a.1 * s ∈ J} * haarAny B {b | s⁻¹ * b.1 * s ∈ J}) := fun s l hB => by
    have := hk ({g | s⁻¹ * g * s ∈ J}.indicator 1) (measurable_one.indicator (ms s))
    rw [lintegral_indicator_one (ms s), Measure.restrict_apply (ms s), Set.inter_eq_left.2 fun g hg => by
      obtain ⟨p, hp, u, hu, e⟩ := iw _ hg
      exact ⟨s * p * s⁻¹, mul_mem (mul_mem l hp.1) (inv_mem l), s * u * s⁻¹, (hB _).2 (by simpa [mul_assoc] using hu.1), by
        rw [show g = s * (s⁻¹ * g * s) * s⁻¹ by group, show s⁻¹ * g * s = p * u from e]; group⟩] at this
    have m1 : MeasurableSet {a : P | s⁻¹ * a.1 * s ∈ J} := measurable_subtype_coe (ms s)
    have m2 : MeasurableSet {a : B | s⁻¹ * a.1 * s ∈ J} := measurable_subtype_coe (ms s)
    rw [← measure_preimage_mul_right _ s, ← measure_preimage_mul _ s⁻¹, ← lintegral_indicator_one m1,
      ← lintegral_mul_const _ (measurable_one.indicator m1)]
    refine this.trans ?_
    congr 2; funext a
    rw [← lintegral_indicator_one m2, ← lintegral_const_mul _ (measurable_one.indicator m2)]
    congr 1; funext b
    have := key _ (mul_mem (mul_mem (inv_mem l) a.2) l) _ ((hB _).1 b.2)
    rw [show s⁻¹ * a.1 * s * (s⁻¹ * b.1 * s)⁻¹ = s⁻¹ * (a.1 * b.1⁻¹) * s by group] at this
    by_cases h1 : s⁻¹ * a.1 * s ∈ J <;> by_cases h2 : s⁻¹ * b.1 * s ∈ J <;> simp [Set.indicator, h1, h2, this]
  have d3 : haarAny B {b | t⁻¹ * b.1 * t ∈ J} = d * haarAny B {b | b.1 ∈ J} := by
    have := congrArg (· (J : Set G)) hd
    simp only [hm, Measure.smul_apply] at this
    rw [Measure.map_apply (cc3 _ _).measurable ho.measurableSet] at this
    exact (Measure.map_apply measurable_subtype_coe (ms t)).symm.trans (this.trans
      (congrArg (_ * ·) (Measure.map_apply measurable_subtype_coe ho.measurableSet)))
  have := (f t tP tB).symm.trans (f 1 (one_mem _) (by simp))
  rw [d3, show haar {a : P | t⁻¹ * a.1 * t ∈ J} = _ from isMod_any hc haar ho.measurableSet, ENNReal.mul_right_inj k0 k1,
    mul_left_comm, ← mul_assoc, ← mul_assoc] at this
  simp only [inv_one, one_mul, mul_one] at this
  have hB : (haarAny B).IsHaarMeasure := inferInstance
  replace := (ENNReal.mul_left_inj ((ho.preimage continuous_subtype_val).measure_ne_zero (haarAny B) ⟨1, J.one_mem⟩)
    (cB.isClosedEmbedding_subtypeVal.isCompact_preimage hJ).measure_lt_top.ne).1 this
  exact mod_J cP ho hJ (by simpa using this)
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {π : Representation ℂ G V} {π' : Representation ℂ G V'} {B : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ}
theorem perf (sm : LocalHarmonicAnalysis.GelfandKazhdan.Small G) (hs : Smooth π) (ha : Admis π') (inv : ∀ g y y', B (π g y) (π' g y') = B y y')
    (nd : ∀ y, B y = 0 → y = 0) {C} (hC : Inv π C) (h : ∀ y', (∀ c ∈ C, B c y' = 0) → y' = 0) : C = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨J, a, b, c⟩ := sm _ (smooth_iff.1 hs y)
  have := fd_adm ha a
  let r : V →ₗ[ℂ] Module.Dual ℂ (fx π' J) := (fx π' J).subtype.dualMap ∘ₗ B
  have top : C.map r = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := C.map r), Submodule.dualAnnihilator_eq_top_iff, eq_bot_iff]
    exact fun x hx => Subtype.ext (h x.1 fun w hw => (Submodule.mem_dualCoannihilator _).1 hx _ ⟨w, hw, rfl⟩)
  obtain ⟨w, hw, e⟩ : r y ∈ C.map r := by simp [top]
  have av : r (ej hs b w) = r w := by
    rw [← sub_eq_zero, ← map_sub]
    exact coinvariantsKer_le₂ (S := LinearMap.ker r) (fun a ha ξ => LinearMap.ext fun x => by
      have := inv a ξ x.1
      rw [x.2 a ha] at this; simpa [r, sub_eq_zero] using this) (ej_sub_mem_cv hs b w)
  have f : ej hs b w - y ∈ fx π J := sub_mem (ej_mem_fx hs b w) c
  have : ej hs b w - y = 0 := nd _ (LinearMap.ext fun z => by
    rw [← dual_apply_ej_of_fixed ha.1 b (l := B _) fun j hj => LinearMap.ext fun x => by
      have := inv j (ej hs b w - y) (π' j⁻¹ x)
      rw [f j hj, pi_inv'] at this; exact this.symm]
    have := LinearMap.congr_fun (av.trans e) ⟨_, ej_mem_fx ha.1 b z⟩
    simpa [r, sub_eq_zero] using this)
  exact sub_eq_zero.1 this ▸ ej_mem_of_invariant hs b (fun j _ => hC j) hw
end abs
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
theorem exists_dual_quotient {ι : Type} [Fintype ι] [DecidableEq ι] {V' : Type} [AddCommGroup V'] [Module ℂ V'] {π' : Representation ℂ (GLv ι v) V'}
    (hs : Smooth π') {ρ : Rp (GLv ι v)} (g : ρ.Good) (B : ρ.Y →ₗ[ℂ] V' →ₗ[ℂ] ℂ) (inv : ∀ g y y', B (ρ.π g y) (π' g y') = B y y')
    (h0 : B ≠ 0) : ∃ ρ', Rp.Good ρ' ∧ AutomorphicRepresentationsGL.IsDual ρ ρ' ∧ ∃ T : V' →ₗ[ℂ] ρ'.Y, EqOn π' ρ'.π ⊤ T ∧
      (⊤ : Submodule ℂ V').map T = ⊤ ∧ ∀ y', (∀ y, B y y' = 0) → T y' = 0 := by
  have i := sd_irr LocalHarmonicAnalysis.GelfandKazhdan.small_GL (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL v ρ.π g.1 g.2) g.2
  have e : ∀ g y', ρ.π.dual g (B.flip y') = B.flip (π' g y') := fun g y' => LinearMap.ext fun y => by
    simpa [pi_inv', Module.Dual.transpose_apply] using (inv g (ρ.π g⁻¹ y) y').symm
  let T : V' →ₗ[ℂ] sd ρ.π := B.flip.codRestrict _ fun y' => (smooth_iff.1 hs y').mono fun g h => by rw [e, h]
  have eq : EqOn π' (sub ρ.π.dual _ (sd_inv ρ.π)) ⊤ T := fun g y _ => Subtype.ext (e g y).symm
  refine ⟨⟨_, sub ρ.π.dual _ (sd_inv ρ.π)⟩, ⟨sd_smooth _, i⟩, ⟨(sd ρ.π).subtype.flip, fun e => ?_, fun g y l => ?_⟩, T, eq,
    eq.surj i fun z => h0 (LinearMap.ext₂ fun y y' => LinearMap.congr_fun (congrArg Subtype.val (LinearMap.congr_fun z y')) y),
    fun y' h => Subtype.ext (LinearMap.ext h)⟩
  · obtain ⟨l, hl⟩ := @exists_ne _ i.1 0
    exact hl (Subtype.ext (LinearMap.ext fun y => LinearMap.congr_fun (LinearMap.congr_fun e y) l))
  · show l.1 (ρ.π g⁻¹ (ρ.π g y)) = l.1 y
    rw [pi_inv]
theorem parabolicModulus_torus (μ x : Fin n → ℤ) {c} (hc : IsMod ((glD v _).P μ) ((glD v _).t x) c) : (c : ℝ) = qv v ^ (-(SS' 0 μ 0 x : ℝ)) := by
  obtain ⟨d, d1, d2⟩ := gt_gl.mod_t (v := v) (-μ) 0 x
  set D := glD v (Fin n)
  rw [show D.U (-μ) ⊓ D.P 0 = D.U (-μ) from inf_eq_left.2 fun x _ a b e => by simp at e] at d2
  have := congrArg NNReal.toReal (mod_opp (D.P_closed μ) (D.U_closed _) (D.J_open 1) (D.J_cpt 1) (normalizedHaar _ (IntegralGLSubgroup v (Fin n)))
    (fun u a b => rad_opp a (by rwa [neg_neg])) (fun j hj => by
      obtain ⟨u, hu, p, hp, e⟩ := D.iwahori (μ := -μ) one_pos trivial (inv_mem hj)
      rw [neg_neg] at hp
      exact ⟨_, inv_mem hp, _, inv_mem hu, by rw [← _root_.mul_inv_rev, ← e, inv_inv]⟩) (D.L_le _ (D.t_L trivial _))
    (norm_iff (D.conj_mem_unipotentRadical₂ _) (D.L_le _ (D.t_L trivial _))) hc d2)
  rw [NNReal.coe_mul, d1, show SS' 0 (-μ) 0 x = -SS' 0 μ 0 x by
    rw [SS', SS', Finset.sum_comm, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun b _ => by simp; split_ifs <;> simp] at this
  rw [Real.rpow_neg (residueCard_pos₃ v).le]
  exact eq_inv_of_mul_eq_one_right (by simpa using this)
end LocalHarmonicAnalysis.BernsteinZelevinskyTheory
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.BernsteinZelevinskyTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {β : Blocks n}
theorem parabolicModulus_unipotent_eq_one {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (D : JD v (Fin n) G) {μ} (h : μ ∈ D.Λ) {u c} (hu : u ∈ D.U μ)
    (hc : IsMod (D.P μ) u c) : c = 1 := by
  obtain ⟨k, hk⟩ := D.shrink (isCompact_singleton (x := u)) (Set.singleton_subset_iff.2 hu) one_pos
  exact mod_cpt (J := (D.J 1).comap (MulAut.conj (D.t (k • μ))).toMonoidHom) (D.P_closed μ) ((D.J_open 1).preimage (cc3 _ _))
    (D.isCompact_conj_congruenceSubgroup _ 1) hc (hk _ (nsmul_mem h k) (D.gap_nsmul _ k) _ rfl)
theorem exists_parabolicModulus_eq_leviHalfSum {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {D : JD v (Fin n) G} {M : Type} [Group M] [TopologicalSpace M]
    [IsTopologicalGroup M] {DM : JD v (Fin n) M} {j0 : M →* G} {ν lam μ} (L : IsLeviIdentification D DM j0 ν lam μ)
    (H : ∀ x c, IsMod (D.P μ) (D.t x) c → (c : ℝ) = qv v ^ (-(SS' ν μ 0 x : ℝ))) (p : D.P μ) :
    ∃ d, IsMod (D.P μ) p d ∧ (d : ℝ) = (leviHalfSumRealCharacter DM ν μ (L.pm p) ^ 2)⁻¹ := by
  have cl := D.P_closed μ
  have := locallyCompactSpace_closed_subgroup cl
  choose A A0 hA using fun p : D.P μ => G4.exists_mod cl (t := p.1) fun x =>
    (((D.P μ).mul_mem_cancel_right (inv_mem p.2)).trans ((D.P μ).mul_mem_cancel_left p.2)).symm
  have mul : ∀ a b, A (a * b) = A a * A b := fun a b => mod_J cl (D.J_open 1) (D.J_cpt 1)
    ((isMod_any (hA _) _ (D.J_open 1).measurableSet).symm.trans
      (isMod_any (mod_mul cl (hA a) (hA b)) _ (D.J_open 1).measurableSet))
  let j : M →* D.P μ := j0.codRestrict _ fun m => D.L_le _ (L.mem m)
  have one : ∀ k ∈ DM.K, A (j k) = 1 := fun k hk => mod_cpt cl D.K_open D.K_cpt (hA _) (L.K.2 hk)
  have : ∀ m, (A (j m) : ℝ) * leviHalfSumRealCharacter DM ν μ m ^ 2 = 1 := char_ext L.gm ⟨⟨fun m => A (j m) * leviHalfSumRealCharacter DM ν μ m ^ 2, by
      simp only [one 1 (one_mem _), (leviHalfSumRealCharacter DM ν μ).map_one]; simp⟩,
    fun a b => by simp only [map_mul, mul, NNReal.coe_mul]; ring⟩
    (fun m => mul_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 (A0 _))) (pow_pos (leviRealCharacter_pos _ _ _) 2))
    (fun k hk => by simp [one k hk, leviHalfSumRealCharacter, realCharacter_eq_one_of_mem_normOne _ _ (DM.K_le_G0 hk)]) (fun x c => by
      have := H x (A (j (DM.t x))) (by rw [← L.t x]; exact hA (j _))
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, this, leviHalfSumRealCharacter, realCharacter_torus_eq_rpow _ _ (L.gm.all x) c, _root_.sq, ← Real.rpow_add (residueCard_pos₃ v)]
      rw [← Real.rpow_zero (qv v)]; congr 1; ring)
  have hu := L.mul_inv_pm_mem_U p
  have e : A ⟨_, D.U_le _ hu⟩ = 1 := parabolicModulus_unipotent_eq_one D (L.gt.all _) hu (hA ⟨_, D.U_le _ hu⟩)
  have e2 := mul ⟨_, D.U_le _ hu⟩ (j (L.pm p))
  rw [show ⟨_, D.U_le _ hu⟩ * j (L.pm p) = p from Subtype.ext (inv_mul_cancel_right p.1 (j0 (L.pm p))), e, one_mul] at e2
  exact ⟨A p, hA p, eq_inv_of_mul_eq_one_left (by rw [e2]; exact this _)⟩
theorem exists_blockParabolicModulus_eq_leviHalfSum (p : PB v β) : ∃ d, IsMod (PB v β) p d ∧ (d : ℝ) = (leviHalfSumRealCharacter (BlockJacquetDatum v β) 0 (mu β) ((lv β).pm p) ^ 2)⁻¹ :=
  exists_parabolicModulus_eq_leviHalfSum (lv β) (fun x _ => parabolicModulus_torus _ x) p
variable {π π' : ∀ i, Rp (GLv (β.B i) v)}
theorem admissible_IX_of_good (g : ∀ i, (π i).Good) : Admis (BlockInducedRepresentation π) := (glD v _).adm_iff.2 ⟨smooth_induced_rep, fun m _ => by
  set D := glD v (Fin n)
  obtain ⟨S, hS, hc⟩ := cover_cosets (D.J_open m) D.K_cpt
  have := fd_adm ((BlockJacquetDatum v β).irr_adm (smooth_nS (smooth_ten g)) (irr_tw (irred_ten g)) : Admis (nT π)) ((BlockJacquetDatum v β).J_open m)
  let E : fx (BlockInducedRepresentation π) (D.J m) →ₗ[ℂ] (S → fx (nT π) ((BlockJacquetDatum v β).J m)) := LinearMap.pi fun k =>
    LinearMap.codRestrict _ (LinearMap.proj k.1 ∘ₗ (ParabolicInducedSpace β π 0).subtype ∘ₗ Submodule.subtype _) fun f l hl => by
      have h1 := (mem_I.1 f.1.2).2 l _ k.1 (β.hasLeviComponent_levi l)
      have h2 := congrFun (congrArg Subtype.val (f.2 _ (D.J_conj (inv_mem (hS _ k.2)) ((lv β).J.2 hl)))) k.1
      exact (nT_eq_act_zero π l _).trans (h1.symm.trans (Eq.trans (congrArg f.1.1 (by simp [mul_assoc])) h2))
  refine FiniteDimensional.of_injective E ((injective_iff_map_eq_zero _).2 fun f hf => ?_)
  refine Subtype.ext (Subtype.ext (funext fun g => ?_))
  obtain ⟨p, k, hp, hk, rfl⟩ := D.iwa (mu β) trivial g
  obtain ⟨s, hs, hj⟩ := hc k hk
  have h2 := congrFun (congrArg Subtype.val (f.2 _ hj)) s
  have h3 : f.1.1 s = 0 := congrArg Subtype.val (congrFun hf ⟨s, hs⟩)
  have h4 : f.1.1 k = 0 := Eq.trans (congrArg f.1.1 (by simp)) (h2.trans h3)
  exact ((mem_I.1 f.1.2).2 _ p k (diagonalBlocks_leviComponent ⟨p, hp⟩)).trans (by rw [h4, map_zero]; rfl)⟩
theorem exists_invariant_pairing_tensor (g : ∀ i, (π i).Good) (g' : ∀ i, (π' i).Good) (d : ∀ i, AutomorphicRepresentationsGL.IsDual (π i) (π' i)) :
    ∃ B : (⨂[ℂ] i, (π i).Y) →ₗ[ℂ] (⨂[ℂ] i, (π' i).Y) →ₗ[ℂ] ℂ, (∀ l y y', B (tensorBlockRep π l y) (tensorBlockRep π' l y') = B y y') ∧
      (∀ y, B y = 0 → y = 0) ∧ ∀ y, B.flip y = 0 → y = 0 := by
  choose b b0 hb using d
  let B := (dualDistrib (R := ℂ) (M := fun i => (π' i).Y)) ∘ₗ map b
  have inv : ∀ l y y', B (tensorBlockRep π l y) (tensorBlockRep π' l y') = B y y' := fun l y y' => by
    induction y using PiTensorProduct.induction_on with
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | smul_tprod c x =>
      induction y' using PiTensorProduct.induction_on with
      | add x y hx hy => simp only [map_add, hx, hy]
      | smul_tprod c' x' => simp [B, tensorBlockRep_apply, hb]
  choose x hx using fun i => DFunLike.ne_iff.1 (b0 i)
  choose x' hx' using fun i => DFunLike.ne_iff.1 (hx i)
  have ne : B (tprod ℂ x) (tprod ℂ x') ≠ 0 := by
    simp only [B, LinearMap.comp_apply, map_tprod, dualDistrib_apply]
    exact Finset.prod_ne_zero_iff.2 (fun i _ => hx' i)
  refine ⟨B, inv, fun y hy => (((irred_ten g).2 (LinearMap.ker B) fun l y hy => LinearMap.ext fun y' => ?_).resolve_right
    fun z => ne (LinearMap.congr_fun (z.ge (Submodule.mem_top (x := tprod ℂ x))) _)).le hy,
    fun y hy => (((irred_ten g').2 (LinearMap.ker B.flip) fun l y hy => LinearMap.ext fun y' => ?_).resolve_right
    fun z => ne (LinearMap.congr_fun (z.ge (Submodule.mem_top (x := tprod ℂ x'))) (tprod ℂ x))).le hy⟩
  · rw [← pi_inv' (π := tensorBlockRep π') l y', inv, show B y = 0 from hy]; rfl
  · rw [← pi_inv' (π := tensorBlockRep π) l y', LinearMap.flip_apply, inv]; exact LinearMap.congr_fun hy _
theorem exists_invariant_pairing_blockInduced (g' : ∀ i, (π' i).Good) (b : (⨂[ℂ] i, (π i).Y) →ₗ[ℂ] (⨂[ℂ] i, (π' i).Y) →ₗ[ℂ] ℂ)
    (hb : ∀ l y y', b (tensorBlockRep π l y) (tensorBlockRep π' l y') = b y y') (nd : ∀ y, b y = 0 → y = 0) :
    ∃ B : ParabolicInducedSpace β π 0 →ₗ[ℂ] ParabolicInducedSpace β π' 0 →ₗ[ℂ] ℂ, (∀ f f', B f f' = ∫ x : IntegralGLSubgroup v (Fin n), b (f.1 x) (f'.1 x) ∂normalizedHaar _ Set.univ) ∧
      (∀ l y y', B (BlockInducedRepresentation π l y) (BlockInducedRepresentation π' l y') = B y y') ∧ ∀ y, B y = 0 → y = 0 := by
  set D := glD v (Fin n)
  have : CompactSpace (IntegralGLSubgroup v (Fin n)) := isCompact_iff_compactSpace.1 integralGLSubgroup_compact
  have ct : ∀ (f : ParabolicInducedSpace β π 0) (f' : ParabolicInducedSpace β π' 0), Continuous fun x => b (f.1 x) (f'.1 x) := fun f f' =>
    (((mem_I.1 f.2).1.isLocallyConstant.prodMk (mem_I.1 f'.2).1.isLocallyConstant).comp fun p => b p.1 p.2).continuous
  have it : ∀ (f : ParabolicInducedSpace β π 0) (f' : ParabolicInducedSpace β π' 0), Integrable (fun x : IntegralGLSubgroup v (Fin n) => b (f.1 x) (f'.1 x)) (normalizedHaar _ Set.univ) :=
    fun f f' => ((ct f f').comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have eE : ∀ (p : PB v β) y y', b (BlockInducingRepresentation π p y) (BlockInducingRepresentation π' p y') =
      ((leviHalfSumRealCharacter (BlockJacquetDatum v β) 0 (mu β) ((lv β).pm p) ^ 2)⁻¹ : ℝ) * b y y' := fun p y y' => by
    simp only [BlockInducingRepresentation, MonoidHom.comp_apply, tw_apply, map_smul, LinearMap.smul_apply, hb, MonoidHom.inv_apply,
      Units.val_inv_eq_inv_val, leviModulus_eq_leviHalfSumRealCharacter, smul_eq_mul]
    push_cast; ring
  have eK : ∀ (p : PB v β), p.1 ∈ D.K → ∀ y y', b (BlockInducingRepresentation π p y) (BlockInducingRepresentation π' p y') = b y y' := fun p hp y y' => by
    obtain ⟨d, d1, d2⟩ := exists_blockParabolicModulus_eq_leviHalfSum p
    rw [eE, ← d2, mod_cpt (D.P_closed _) D.K_open D.K_cpt d1 hp]; simp
  refine ⟨LinearMap.mk₂ ℂ (fun f f' => ∫ x : IntegralGLSubgroup v (Fin n), b (f.1 x) (f'.1 x) ∂normalizedHaar _ Set.univ)
    (fun f1 f2 f' => by simpa using integral_add (it f1 f') (it f2 f')) (fun c f f' => by simp [integral_const_mul])
    (fun f f1 f2 => by simpa using integral_add (it f f1) (it f f2)) (fun c f f' => by simp [integral_const_mul]),
    fun _ _ => rfl, fun x f f' => ?_, fun f hf => by_contra fun f0 => ?_⟩
  · refine integral_compact_mul_right_of_modulus (P := PB v β) (D.P_closed _) integralGLSubgroup_compact integralGLSubgroup_open (normalizedHaar _ (IntegralGLSubgroup v (Fin n))) haarGL_K
      (Set.eq_univ_of_forall fun g => ?_) (ct f f') (fun q hq h g => ?_) (fun p hp => ?_) x
    · obtain ⟨p, k, a, b, c⟩ := D.iwa (mu β) trivial g; exact ⟨p, a, k, b, c⟩
    · rw [(mem_compactInduction_iff_mem_blockInduction.2 f.2).2.1 ⟨q, hq⟩, (mem_compactInduction_iff_mem_blockInduction.2 f'.2).2.1 ⟨q, hq⟩, eK ⟨q, hq⟩ h]
    · obtain ⟨d, d1, d2⟩ := exists_blockParabolicModulus_eq_leviHalfSum ⟨p, hp⟩
      exact ⟨d, d1, fun g => by rw [(mem_compactInduction_iff_mem_blockInduction.2 f.2).2.1 ⟨p, hp⟩, (mem_compactInduction_iff_mem_blockInduction.2 f'.2).2.1 ⟨p, hp⟩, eE, d2]⟩
  obtain ⟨k, hk, k0⟩ : ∃ k ∈ D.K, f.1 k ≠ 0 := by
    by_contra! z
    refine f0 (Subtype.ext (funext fun g => ?_))
    obtain ⟨p, k, a, b, rfl⟩ := D.iwa (mu β) trivial g
    exact ((mem_compactInduction_iff_mem_blockInduction.2 f.2).2.1 ⟨p, a⟩ k).trans (by rw [z k b, map_zero]; rfl)
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 (mt (nd _) k0)
  obtain ⟨m0, hm0, h0⟩ := (BlockJacquetDatum v β).exists_mem_fixedVectors_congruence (smooth_nS (smooth_ten g') : Smooth (nT π')) y
  obtain ⟨m1, -, h1⟩ := D.exists_mem_fixedVectors_congruence (smooth_induced_rep : Smooth (BlockInducedRepresentation π)) f
  obtain ⟨f', f1, f2, f3⟩ := WhittakerFunctionals.exists_sec (E := BlockInducingRepresentation π') k y (D.J (m0 + m1)) (D.J_open _) (D.J_cpt _) fun p hp =>
    h0 _ ((lv β).pm_mem_J hm0 p (by simpa [mul_assoc] using D.J_conj hk (D.J_anti (Nat.le_add_right _ _) hp)))
  have two : ∀ x ∈ D.K, b (f.1 x) (f' x) = 0 ∨ b (f.1 x) (f' x) = b (f.1 k) y := fun x hx => by
    by_cases e : ∃ p : PB v β, k⁻¹ * (p : GLv (Fin n) v)⁻¹ * x ∈ D.J (m0 + m1)
    · obtain ⟨p, hp⟩ := e
      have e1 : x = p * k * (k⁻¹ * (p : GLv (Fin n) v)⁻¹ * x) := by group
      have e2 := congrFun (congrArg Subtype.val (h1 _ (D.J_anti (Nat.le_add_left _ _) hp))) (p * k)
      right
      rw [e1, f2 p _ hp, show f.1 _ = _ from e2, (mem_compactInduction_iff_mem_blockInduction.2 f.2).2.1 p, eK p (by
        simpa [mul_assoc] using mul_mem hx (inv_mem (mul_mem hk (D.J_le _ hp))))]
    · left; simp [f3 x e]
  let φ : IntegralGLSubgroup v (Fin n) → ℝ := fun x => (b (f.1 x) (f' x) / b (f.1 k) y).re
  have hy : b (f.1 k) y ≠ 0 := hy
  have := LinearMap.congr_fun hf ⟨f', mem_compactInduction_iff_mem_blockInduction.1 f1⟩
  rw [LinearMap.mk₂_apply, show (fun x : IntegralGLSubgroup v (Fin n) => b (f.1 x) (f' x)) = fun x => b (f.1 k) y * φ x from
    funext fun x => by rcases two x x.2 with e | e <;> simp [φ, e, hy], integral_const_mul, integral_complex_ofReal] at this
  refine (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := normalizedHaar _ Set.univ) (f := φ) (x := ⟨k, hk⟩)
    (Complex.continuous_re.comp (((ct f ⟨f', mem_compactInduction_iff_mem_blockInduction.1 f1⟩).comp continuous_subtype_val).div_const _))
    (HasCompactSupport.of_compactSpace _) (fun x => by rcases two x x.2 with e | e <;> simp [φ, e, hy]) ?_).ne'
    (by simpa [hy] using this)
  have := f2 1 1 (one_mem _)
  simp only [OneMemClass.coe_one, one_mul, mul_one, map_one, Module.End.one_apply] at this
  simp [φ, this, hy]
theorem ind_pair (g : ∀ i, (π i).Good) (g' : ∀ i, (π' i).Good) (d : ∀ i, AutomorphicRepresentationsGL.IsDual (π i) (π' i)) :
    ∃ B : ParabolicInducedSpace β π 0 →ₗ[ℂ] ParabolicInducedSpace β π' 0 →ₗ[ℂ] ℂ, (∀ l y y', B (BlockInducedRepresentation π l y) (BlockInducedRepresentation π' l y') = B y y') ∧
      (∀ y, B y = 0 → y = 0) ∧ ∀ y, B.flip y = 0 → y = 0 := by
  obtain ⟨b, hb, nd, nd'⟩ := exists_invariant_pairing_tensor g g' d
  obtain ⟨B, e, i, z⟩ := exists_invariant_pairing_blockInduced g' b hb nd
  obtain ⟨B', e', -, z'⟩ := exists_invariant_pairing_blockInduced g b.flip (fun l y y' => hb l y' y) nd'
  exact ⟨B, i, z, fun y hy => z' y (LinearMap.ext fun f => (e' y f).trans ((e f y).symm.trans (LinearMap.congr_fun hy f)))⟩
theorem quo_of {H X : Type} [Group H] [AddCommGroup X] [Module ℂ X] {P : Submodule ℂ (H → X)} (hP : IsRightInvariantSpace P) {ρ : Rp H}
    {T} (e : EqOn hP.rep ρ.π ⊤ T) (s : (⊤ : Submodule ℂ P).map T = ⊤) : Quo P ρ := by
  obtain ⟨T, rfl⟩ := LinearMap.exists_extend T
  exact ⟨T, by rw [← s, Submodule.map_comp]; simp, fun g f hf => e g ⟨f, hf⟩ trivial⟩
theorem emb_of {H X : Type} [Group H] [AddCommGroup X] [Module ℂ X] {P : Submodule ℂ (H → X)} (hP : IsRightInvariantSpace P) {ρ : Rp H} :
    Emb P ρ ↔ ∃ T, EqOn ρ.π hP.rep ⊤ T ∧ Function.Injective T :=
  ⟨fun ⟨T, a, b, c⟩ => ⟨T.codRestrict _ b, fun g y _ => Subtype.ext (c g y), fun _ _ e => a (congrArg Subtype.val e)⟩,
   fun ⟨T, a, b⟩ => ⟨P.subtype ∘ₗ T, P.subtype_injective.comp b, fun y => (T y).2, fun g y => congrArg Subtype.val (a g y trivial)⟩⟩
theorem sub_irr {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type} [AddCommGroup V] [Module ℂ V]
    {X : Representation ℂ (GLv ι v) V} (ha : Admis X) {A} (hA : Inv X A) (h0 : A ≠ ⊥) :
    ∃ ρ : Rp (GLv ι v), ρ.Good ∧ ∃ T, EqOn ρ.π X ⊤ T ∧ Function.Injective T ∧ ∀ y, T y ∈ A := by
  obtain ⟨x, hx, x0⟩ := (Submodule.ne_bot_iff A).1 h0
  obtain ⟨y, hy, y0, i⟩ := (glD v _).exists_generatesIrreducible_of_admissible x0 ((glD v _).admissible_of_subquotient ha (subquotient_subrepresentation _))
  exact ⟨⟨_, sub X _ (gen_inv {y})⟩, ⟨smooth_sub ha.1 (gen_inv {y}), i.irr y0⟩, _, eqOn_val (gen_inv {y}), Subtype.val_injective, fun z =>
    gen_le hA (by rintro _ rfl; exact gen_le hA (by rintro _ rfl; exact hx) hy) z.2⟩
theorem dual_symm {H : Type} [Group H] {ρ ρ' : Rp H} : AutomorphicRepresentationsGL.IsDual ρ ρ' → AutomorphicRepresentationsGL.IsDual ρ' ρ := fun ⟨B, a, b⟩ =>
  ⟨B.flip, fun z => a (LinearMap.ext₂ fun x y => LinearMap.congr_fun₂ z y x), fun g x y => b g y x⟩
theorem exists_sub (g : ∀ i, (π i).Good) : ∃ ρ, Rp.Good ρ ∧ Emb (ParabolicInducedSpace β π 0) ρ := by
  have := Submodule.nontrivial_iff_ne_bot.2 (ind_ne (z := 0) g)
  obtain ⟨ρ, a, T, b, c, -⟩ := sub_irr (admissible_IX_of_good g) inv_top top_ne_bot
  exact ⟨ρ, a, (emb_of _).2 ⟨T, b, c⟩⟩
variable (g : ∀ i, (π i).Good) (g' : ∀ i, (π' i).Good) (d : ∀ i, AutomorphicRepresentationsGL.IsDual (π i) (π' i))
include g g' d
theorem emb_dual {ρ} (h : Rp.Good ρ) (e : Emb (ParabolicInducedSpace β π 0) ρ) : ∃ ρ', Rp.Good ρ' ∧ AutomorphicRepresentationsGL.IsDual ρ ρ' ∧ Quo (ParabolicInducedSpace β π' 0) ρ' := by
  obtain ⟨B, inv, nd, -⟩ := ind_pair g g' d
  obtain ⟨T, a, b⟩ := (emb_of (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _)).1 e
  obtain ⟨ρ', x, y, S, s1, s2, -⟩ := exists_dual_quotient (π' := BlockInducedRepresentation π') smooth_induced_rep h (B ∘ₗ T) (fun k y y' => by simp [a k y trivial, inv]) fun z => by
    obtain ⟨y, hy⟩ := @exists_ne _ h.2.1 0
    exact hy (b ((nd _ (LinearMap.congr_fun z y)).trans (map_zero T).symm))
  exact ⟨ρ', x, y, quo_of _ s1 s2⟩
omit g' d in
theorem exists_quo {I} (hI : Inv (BlockInducedRepresentation π) I) (h : I ≠ ⊤) : ∃ ρ : Rp (GLv (Fin n) v), ρ.Good ∧ ∃ T, EqOn (BlockInducedRepresentation π) ρ.π ⊤ T ∧
    (⊤ : Submodule ℂ _).map T = ⊤ ∧ ∀ f ∈ I, T f = 0 := by
  choose π' g' d using fun i => exists_dual (g i)
  obtain ⟨B, inv, nd, nd'⟩ := ind_pair g g' d
  let A : Submodule ℂ (ParabolicInducedSpace β π' 0) := ⨅ c : I, LinearMap.ker (B c.1)
  have mA : ∀ y, y ∈ A ↔ ∀ c ∈ I, B c y = 0 := by simp [A]
  obtain ⟨ρ, a, T, b, c, e⟩ := sub_irr (admissible_IX_of_good g') (A := A) (fun k y hy => (mA _).2 fun c hc => by
    rw [← pi_inv' (π := BlockInducedRepresentation π) k c, inv, (mA _).1 hy _ (hI _ c hc)]) fun z =>
      h (perf LocalHarmonicAnalysis.GelfandKazhdan.small_GL smooth_induced_rep (admissible_IX_of_good g') inv nd hI fun y hy => z.le ((mA y).2 hy))
  obtain ⟨ρ', x, -, S, s1, s2, s3⟩ := exists_dual_quotient (π' := BlockInducedRepresentation π) smooth_induced_rep a (B.flip ∘ₗ T) (fun k y y' => by simp [b k y trivial, inv]) fun z => by
    obtain ⟨y, hy⟩ := @exists_ne _ a.2.1 0
    exact hy (c ((nd' _ (LinearMap.congr_fun z y)).trans (map_zero T).symm))
  exact ⟨ρ', x, S, s1, s2, fun f hf => s3 f fun y => (mA _).1 (e y) f hf⟩
end LocalHarmonicAnalysis.BernsteinZelevinskyTheory
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.BernsteinZelevinskyTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA
section abs
variable {G V Y A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup A] [Module ℂ A] {X : Representation ℂ G V} {Z : Representation ℂ G Y}
  {α : Representation ℂ G A}
theorem subquotient_of_equivariant_family (sm : LocalHarmonicAnalysis.GelfandKazhdan.Small G) (hs : Smooth X) (ha : Admis Z) (hi : Irred α) {I : Type} (T : I → V →ₗ[ℂ] Y)
    (hT : ∀ a, EqOn X Z ⊤ (T a)) {P : V →ₗ[ℂ] A} (hP : EqOn X α ⊤ P) (P0 : P ≠ 0)
    (h : ∀ y, (∀ a, T a y = 0) → P y = 0) : SubQ Z α := by
  classical
  have key : ∀ S : Finset I, ∀ C, Inv X C → (∀ y ∈ C, (∀ a ∈ S, T a y = 0) → P y = 0) → C.map P ≠ ⊥ → SubQ Z α := fun S => by
    induction S using Finset.induction_on with
    | empty => exact fun C _ h z => (z (eq_bot_iff.2 (by rintro _ ⟨y, hy, rfl⟩; exact h y hy (by simp)))).elim
    | insert a S _ ih =>
      intro C hC h z
      by_cases e : (C ⊓ LinearMap.ker (T a)).map P = ⊥
      · obtain ⟨R, hR⟩ := exists_fac (T a ∘ₗ C.subtype) (P ∘ₗ C.subtype) fun y hy => e.le ⟨y, ⟨y.2, hy⟩, rfl⟩
        have hR : ∀ y ∈ C, R (T a y) = P y := fun y hy => hR ⟨y, hy⟩
        refine ⟨C.map (T a), R, (hT a).map hC le_top, eq_top_iff.2 fun y _ => ?_, ?_⟩
        · obtain ⟨y, hy, rfl⟩ := ((hi.2 _ (hP.map hC le_top)).resolve_left z).ge (Submodule.mem_top (x := y))
          exact ⟨_, ⟨y, hy, rfl⟩, hR y hy⟩
        · rintro g _ ⟨y, hy, rfl⟩
          rw [← hT a g y trivial, hR y hy, hR _ (hC g y hy), hP g y trivial]
      · exact ih (C ⊓ LinearMap.ker (T a)) (fun g y hy => ⟨hC g y hy.1, by
          rw [SetLike.mem_coe, LinearMap.mem_ker, hT a g y trivial, show T a y = 0 from hy.2, map_zero]⟩)
          (fun y hy k => h y hy.1 (by simpa using ⟨hy.2, k⟩)) e
  obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 P0
  obtain ⟨J, a, -, c⟩ := sm _ (smooth_iff.1 hs w)
  have := fd_adm ha a
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun a => T a w)) := Submodule.finiteDimensional_of_le
    (S₂ := fx Z J) (Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩ j hj; rw [← hT a j w trivial, show X j w = w from c hj]))
  obtain ⟨S, hS⟩ : ∃ S : Finset I, ∀ b, T b w ∈ Submodule.span ℂ ((fun a => T a w) '' S) := by
    obtain ⟨t, t1, t2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (Module.Finite.iff_fg.1 this)
    obtain ⟨S, -, rfl⟩ := Finset.subset_set_image_iff.1 (Set.image_univ ▸ t1 : (t : Set Y) ⊆ (fun a => T a w) '' Set.univ)
    exact ⟨S, fun b => by rw [← Finset.coe_image, ← t2]; exact Submodule.subset_span ⟨b, rfl⟩⟩
  refine key S _ (gen_inv {w}) (fun y hy k => h y fun b => ?_) fun z => hw (z.le ⟨w, mem_gen' rfl, rfl⟩)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℂ).1 (hS b)
  have := gen_le' (A := LinearMap.ker (T b - ∑ a ∈ S, c a • T a)) (by
    rintro g _ rfl
    have : ∀ a w, T a (X g w) = Z g (T a w) := fun a w => hT a g w trivial
    simp [this, ← hc]) hy
  have z : ∑ a ∈ S, c a • T a y = 0 := Finset.sum_eq_zero fun a ha => by rw [k a ha, smul_zero]
  simpa [sub_eq_zero, z] using this
theorem fg_quo (h : IsFinitelyGeneratedRep X) {B} (hB : Inv X B) : IsFinitelyGeneratedRep (quo X B hB) := by
  classical
  obtain ⟨S, hS⟩ := h
  exact ⟨S.image B.mkQ, by rw [Finset.coe_image, ← (eqOn_mkQ hB).gen, hS]; simp⟩
theorem exists_tensor_contraction {ι : Type} [Fintype ι] [DecidableEq ι] {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)]
    (l : ∀ i, Y i →ₗ[ℂ] ℂ) (k) : ∃ p : (⨂[ℂ] i, Y i) →ₗ[ℂ] Y k, ∀ x, p (tprod ℂ x) = (∏ j ∈ Finset.univ.erase k, l j (x j)) • x k := by
  have u : ∀ [DecidableEq ι] (m : ∀ i, Y i) i a, i ≠ k → (∏ j ∈ Finset.univ.erase k, l j (Function.update m i a j)) •
      Function.update m i a k = (l i a * ∏ j ∈ (Finset.univ.erase k).erase i, l j (m j)) • m k := fun m i a e => by
    rw [← Finset.mul_prod_erase _ _ (show i ∈ _ by simp [e]), Function.update_self, Function.update_of_ne e.symm,
      Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  have u' : ∀ [DecidableEq ι] (m : ∀ i, Y i) a, (∏ j ∈ Finset.univ.erase k, l j (Function.update m k a j)) •
      Function.update m k a k = (∏ j ∈ Finset.univ.erase k, l j (m j)) • a := fun m a => by
    rw [Function.update_self, Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  exact ⟨lift (MultilinearMap.mk' (fun m => (∏ j ∈ Finset.univ.erase k, l j (m j)) • m k)
    (fun m i a b => by
      by_cases e : i = k
      · subst e; simp only [u', smul_add]
      · simp only [u _ _ _ e, map_add, add_mul, add_smul])
    (fun m i c a => by
      by_cases e : i = k
      · subst e; simp only [u', smul_comm c]
      · simp only [u _ _ _ e, map_smul, smul_smul, smul_eq_mul, mul_assoc])), fun x => by simp⟩
theorem exists_separating_tensor_contractions {ι : Type} [Fintype ι] [DecidableEq ι] (Y : ι → Type) [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)] (k) :
    ∃ p : (∀ i, Y i →ₗ[ℂ] ℂ) → (⨂[ℂ] i, Y i) →ₗ[ℂ] Y k, (∀ y, (∀ l, p l y = 0) → y = 0) ∧
      ∀ l (B : ∀ i, Module.End ℂ (Y i)), (∀ j ≠ k, B j = 1) → ∀ y, p l (map B y) = B k (p l y) := by
  choose p hp using fun l => exists_tensor_contraction (Y := Y) l k
  refine ⟨p, fun y h => ?_, fun l B hB y => ?_⟩
  · let b := fun i => Module.Basis.ofVectorSpace ℂ (Y i)
    refine (Basis.piTensorProduct b).forall_coord_eq_zero_iff.1 fun j => ?_
    have : ∀ y, (Basis.piTensorProduct b).coord j y = (b k).coord (j k) (p (fun i => (b i).coord (j i)) y) := fun y => by
      induction y using PiTensorProduct.induction_on with
      | smul_tprod c y => simp [hp, ← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [this, h, map_zero]
  · induction y using PiTensorProduct.induction_on with
    | smul_tprod c y =>
      simp only [map_smul, map_tprod, hp]
      rw [Finset.prod_congr rfl fun j hj => by rw [hB j (Finset.ne_of_mem_erase hj), Module.End.one_apply]]
    | add x y hx hy => simp only [map_add, hx, hy]
end abs
section
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {β : Blocks n}
theorem exists_irreducible_levi_quotient {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {D : JD v (Fin n) G} {M : Type} [Group M]
    [TopologicalSpace M] [IsTopologicalGroup M] {DM : JD v (Fin n) M} {j : M →* G} {ν lam μ} (L : IsLeviIdentification D DM j ν lam μ)
    {V Z : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z] {π : Representation ℂ G V} (hs : Smooth π)
    (hi : Irred π) {q0 : V →ₗ[ℂ] Z} (h0 : q0 ≠ 0) (hq : ∀ u ∈ D.U μ, ∀ y, q0 (π u y) = q0 y) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (τ : Representation ℂ M W) (q : V →ₗ[ℂ] W), Smooth τ ∧ Irred τ ∧
      Function.Surjective q ∧ IsLeviUnipotentMap π j (D.U μ) τ q ∧ ∀ y, (∀ l, q0 (π (j l) y) = 0) → q y = 0 := by
  let R : Submodule ℂ V := ⨅ l, LinearMap.ker (q0 ∘ₗ π (j l))
  have mR : ∀ y, y ∈ R ↔ ∀ l, q0 (π (j l) y) = 0 := by simp [R]
  have cR : cv π (D.U μ) ≤ R := coinvariantsKer_le₂ fun u hu y => (mR _).2 fun l => by
    rw [map_sub, map_sub, ← pi_mul, show j l * u = j l * u * (j l)⁻¹ * j l by group, pi_mul,
      hq _ (D.conj_mem_unipotentRadical₂ _ _ (D.L_le _ (L.mem l)) u hu), sub_self]
  have iR : Inv (D.jac π μ) (R.map (Submodule.mkQ _)) := by
    rintro l _ ⟨y, hy, rfl⟩
    obtain ⟨l, rfl⟩ := L.eM_surj l
    exact ⟨π (j l) y, (mR _).2 fun l' => by rw [← pi_mul, ← map_mul]; exact (mR _).1 hy _, rfl⟩
  have : Nontrivial ((V ⧸ cv π (D.U μ)) ⧸ R.map (Submodule.mkQ _)) := Submodule.Quotient.nontrivial_iff.2 fun z => by
    rw [Submodule.map_mkQ_eq_top, sup_eq_right.2 cR] at z
    exact h0 (LinearMap.ext fun y => by simpa using (mR y).1 (z.ge trivial) 1)
  obtain ⟨B, hB, hi⟩ := exists_max (fg_quo (D.jac_fg (L.gt.all μ) hs (irr_fg hi)) iR)
  refine ⟨_, _, _, (quo _ B hB).comp L.eM, B.mkQ ∘ₗ Submodule.mkQ _ ∘ₗ Submodule.mkQ _,
    smooth_comp (smooth_quo (smooth_quo (D.jac_smooth hs) iR) hB) _ (L.cont.subtype_mk _),
    ⟨hi.1, fun A hA => hi.2 A fun l => by obtain ⟨l, rfl⟩ := L.eM_surj l; exact hA l⟩, B.mkQ_surjective.comp
      ((Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _)), ⟨fun _ _ => rfl, fun u hu y =>
      congrArg (fun z => B.mkQ (Submodule.mkQ _ z)) (D.jac_pmap.2 u hu y)⟩, fun y hy => ?_⟩
  simp only [LinearMap.comp_apply]
  rw [show Submodule.mkQ (R.map (Submodule.mkQ _)) _ = 0 from (Submodule.Quotient.mk_eq_zero _).2 ⟨y, (mR y).2 hy, rfl⟩]; simp
theorem exists_tensor_factorization_of_irreducible {W : Type} [AddCommGroup W] [Module ℂ W] {τ : Representation ℂ (∀ i, GLv (β.B i) v) W} (hs : Smooth τ)
    (hi : Irred τ) : ∃ α : ∀ i, Rp (GLv (β.B i) v), (∀ i, (α i).Good) ∧ ∃ M : (⨂[ℂ] i, (α i).Y) ≃ₗ[ℂ] W,
      ∀ l y, M (tensorBlockRep α l y) = τ l (M y) := by
  classical
  have := hi.1
  have ad := (BlockJacquetDatum v β).irr_adm hs hi
  have sm : ∀ i, Smooth (res τ i) := fun i => smooth_comp hs _ (continuous_mulSingle (A := fun i => GLv (β.B i) v) i)
  obtain ⟨x, x0, hx⟩ := exists_generatesIrreducible_forall_factors (ρ := τ) fun i x x0 => (glD v _).exists_generatesIrreducible_of_admissible x0 ⟨smooth_sub (sm i) _, fun J hJ => by
    obtain ⟨m, -, hm⟩ := (BlockJacquetDatum v β).exists_J (s := {l | l i ∈ J ∧ τ (Function.update l i 1) x = x}) (inter_mem
      ((continuous_apply i).continuousAt.preimage_mem_nhds (hJ.mem_nhds J.one_mem))
      (((continuous_id.update i continuous_const).tendsto' (1 : ∀ i, GLv (β.B i) v) 1 (by simp)).eventually
        (smooth_iff.1 hs x)))
    have := fd_adm ad ((BlockJacquetDatum v β).J_open m)
    refine ⟨(fx τ ((BlockJacquetDatum v β).J m)).comap (Submodule.subtype _), FiniteDimensional.of_injective
      ((Submodule.subtype _).restrict fun _ h => h : _ →ₗ[ℂ] fx τ ((BlockJacquetDatum v β).J m)) (fun a b e => Subtype.ext (Subtype.ext (congrArg (fun z : fx τ ((BlockJacquetDatum v β).J m) => z.1) e))), fun z hz l hl => ?_⟩
    have c : ∀ g, Function.update l i 1 * Pi.mulSingle i g = Pi.mulSingle i g * Function.update l i 1 := fun g =>
      funext fun j => by by_cases e : j = i; (subst e; simp); simp [e]
    have h1 : τ (Function.update l i 1) z.1 = z.1 := sub_eq_zero.1 (LinearMap.mem_ker.1 <| gen_le' (A := LinearMap.ker (τ (Function.update l i 1) - 1)) (by
      rintro g _ rfl
      show τ _ (τ (Pi.mulSingle i g) _) - τ (Pi.mulSingle i g) _ = 0
      rw [← pi_mul, c, pi_mul, (hm l hl).2, sub_self]) z.2)
    rw [show l = Pi.mulSingle i (l i) * Function.update l i 1 from funext fun j => by
      by_cases e : j = i; (subst e; simp); simp [e], pi_mul]
    exact (congrArg _ h1).trans (congrArg Subtype.val (hz _ (hm l hl).1))⟩
  let α : ∀ i, Rp (GLv (β.B i) v) := fun i => ⟨_, sub (res τ i) _ (gen_inv {x})⟩
  have g : ∀ i, (α i).Good := fun i => ⟨smooth_sub (sm i) (gen_inv {x}), (hx i).irr x0⟩
  obtain ⟨m, m0, hm⟩ := exists_tensor (ρ := τ) x
  have eq : EqOn (tensorBlockRep α) τ ⊤ m := fun l y _ => hm l y
  have mn : m ≠ 0 := fun e => x0 (by rw [← m0, e]; rfl)
  exact ⟨α, g, LinearEquiv.ofBijective m ⟨eq.inj (irred_ten g) mn, fun y => by
    obtain ⟨x, -, h⟩ : y ∈ (⊤ : Submodule ℂ _).map m := by rw [eq.surj hi mn]; trivial
    exact ⟨x, h⟩⟩, hm⟩
end
variable {x : WeilDeligneTheory.Pt} {n : ℕ} {β : Blocks n}
theorem fac {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) {Z : Type} [AddCommGroup Z] [Module ℂ Z] {q0 : ρ.Y →ₗ[ℂ] Z} (h0 : q0 ≠ 0)
    (hq : ∀ u, β.HasLeviComponent (fun _ => 1) u → ∀ y, q0 (ρ.π u y) = q0 y) : ∃ α : ∀ i, Rp (GLv (β.B i) x.v), (∀ i, (α i).Good) ∧
      ∃ q : ρ.Y →ₗ[ℂ] ⨂[ℂ] i, (α i).Y, Function.Surjective q ∧ (∀ l p y, β.HasLeviComponent l p → q (ρ.π p y) = act β α 0 l (q y)) ∧
        ∀ y, (∀ l, q0 (ρ.π (β.levi l) y) = 0) → q y = 0 := by
  obtain ⟨Y, _, _, τ, q, a, b, c, d, e⟩ := exists_irreducible_levi_quotient (lv β) g.1 g.2 h0 fun u hu => hq u (Blocks.hasLeviComponent_one_iff.2 hu)
  obtain ⟨α, gα, M, hM⟩ := exists_tensor_factorization_of_irreducible a b
  refine ⟨fun i => (α i).tw (-β.rho i), fun i => good_tw (gα i) _, M.symm.toLinearMap ∘ₗ q, M.symm.surjective.comp c,
    fun l p y e => M.injective ?_, fun y hy => by simp [e y hy]⟩
  have a : act β (fun i => (α i).tw (-β.rho i)) 0 l = tensorBlockRep α l := by
    rw [act_eq, tensorBlockRep_apply]; congr 1; funext i
    show (‖(l i).val.det‖ : ℂ) ^ _ • ((‖(l i).val.det‖ : ℂ) ^ _ • (α i).π (l i)) = _
    rw [smul_smul, ← Complex.cpow_add _ _ (norm_det_ne_zero _)]; simp
  rw [a]
  refine (M.apply_symm_apply _).trans (Eq.trans ?_ ((hM _ _).trans (congrArg _ (M.apply_symm_apply _))).symm)
  rw [show p = p * (β.levi l)⁻¹ * β.levi l by simp, pi_mul, d.2 _ (Blocks.hasLeviComponent_iff_mul_inv_mem.1 e), d.1]
end LocalHarmonicAnalysis.BernsteinZelevinskyTheory
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.BernsteinZelevinskyTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA
section
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {β : Blocks n} {m : Fin β.r → ℕ}
structure Ref (e : ∀ i, Fin (m i) ≃o β.B i) (β' : ∀ i, Blocks (m i)) (γ : Blocks n) (o : Fin γ.r ≃ Σ i, Fin (β' i).r)
    (f : ∀ k, γ.B k ≃ (β' (o k).1).B (o k).2) : Prop where
  h1 : ∀ i a, o (γ.blk (e i a).1) = ⟨i, (β' i).blk a⟩
  h2 : ∀ k k', k < k' ↔ (o k).1 < (o k').1 ∨ (o k).1 = (o k').1 ∧ (o k).2.val < (o k').2.val
  hf : ∀ k a, (e _ (f k a).1).1 = a.1
theorem exists_blocks_refinement (e : ∀ i, Fin (m i) ≃o β.B i) (β' : ∀ i, Blocks (m i)) : ∃ γ o f, Ref e β' γ o f := by
  obtain ⟨γ, o, h1, h2⟩ := refine β e β'
  choose f hf using ex_f h1
  exact ⟨γ, o, f, h1, h2, hf⟩
variable {e : ∀ i, Fin (m i) ≃o β.B i} {β' : ∀ i, Blocks (m i)} {γ : Blocks n} {o : Fin γ.r ≃ Σ i, Fin (β' i).r}
  {f : ∀ k, γ.B k ≃ (β' (o k).1).B (o k).2} (σ : ∀ i j, Rp (GLv ((β' i).B j) v))
abbrev fl (f : ∀ k, γ.B k ≃ (β' (o k).1).B (o k).2) (σ : ∀ i j, Rp (GLv ((β' i).B j) v)) (k) : Rp (GLv (γ.B k) v) :=
  AutomorphicRepresentationsGL.reidx (f k) (σ (o k).1 (o k).2)
variable (R : Ref e β' γ o f)
include R
theorem Ref.o1 (a) : (o (γ.blk a)).1 = β.blk a := by obtain ⟨i, a, rfl⟩ := ex_e e a; rw [R.h1, (e i a).2]
theorem Ref.inQ {p : GLv (Fin n) v} {M} {L : ∀ i j, GLv ((β' i).B j) v} (hM : β.HasLeviComponent M p) (hL : ∀ i, (β' i).HasLeviComponent (L i) (rx (e i).toEquiv.symm (M i))) :
    ∃ l, γ.HasLeviComponent l p := γ.exists_hasLeviComponent fun a b h => by
  obtain ⟨i, a, rfl⟩ := ex_e e a; obtain ⟨j, b, rfl⟩ := ex_e e b
  rw [R.h2, R.h1, R.h1] at h
  rcases h with h | ⟨h, h'⟩
  · exact hM.1 _ _ (by rwa [(e i a).2, (e j b).2])
  · obtain rfl : j = i := h
    exact (hM.2 j _ _).trans ((hL j).1 a b h')
theorem Ref.blk {p : GLv (Fin n) v} {l} (hp : γ.HasLeviComponent l p) : ∃ M, ∃ L : ∀ i j, GLv ((β' i).B j) v, β.HasLeviComponent M p ∧
    ∀ i, (β' i).HasLeviComponent (L i) (rx (e i).toEquiv.symm (M i)) := by
  obtain ⟨M, hM⟩ := β.exists_hasLeviComponent (p := p) fun a b h => hp.1 a b ((R.h2 _ _).2 (.inl (by rwa [R.o1, R.o1])))
  choose L hL using fun i => (β' i).exists_hasLeviComponent (p := rx (e i).toEquiv.symm (M i)) fun a b h =>
    (hM.2 i (e i a) (e i b)).symm.trans (hp.1 _ _ (by rw [R.h2, R.h1, R.h1]; exact .inr ⟨rfl, h⟩))
  exact ⟨M, L, hM, hL⟩
theorem Ref.nest : ∃ N : (⨂[ℂ] i, ⨂[ℂ] j, (σ i j).Y) ≃ₗ[ℂ] ⨂[ℂ] k, (fl f σ k).Y, ∀ p l M (L : ∀ i j, GLv ((β' i).B j) v), γ.HasLeviComponent l p → β.HasLeviComponent M p →
    (∀ i, (β' i).HasLeviComponent (L i) (rx (e i).toEquiv.symm (M i))) → ∀ y,
    N (map (fun i => (‖(M i).val.det‖ : ℂ) ^ β.rho i • act (β' i) (σ i) 0 (L i)) y) = act γ (fl f σ) 0 l (N y) := by
  obtain ⟨N, hN⟩ := AutomorphicRepresentationsGL.Lc.nest (fun i j => (σ i j).Y) o
  refine ⟨N, fun p l M L hp hM hL y => ?_⟩
  have lk : ∀ k, rx (f k) (l k) = L (o k).1 (o k).2 := fun k => Units.ext (Matrix.ext fun a b => by
    rw [reindexGL_val₅, ← hp.2, ← R.hf, ← R.hf, ← (hL _).2, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hM.2 _ _ _)
  have e1 : ∀ i, (‖(M i).val.det‖ : ℂ) ^ β.rho i • act (β' i) (σ i) 0 (L i) =
      map (fun j => (‖(L i j).val.det‖ : ℂ) ^ (β.rho i + (β' i).rho j) • (σ i j).π (L i j)) := fun i => by
    rw [AutomorphicRepresentationsGL.Lc.map_smul', act, smul_smul, ← det_reindexGL₂ (e i).toEquiv.symm, (hL i).det, norm_prod,
      cpow_prod _ _ fun _ => norm_nonneg _, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun j _ => by rw [← Complex.cpow_add _ _ (norm_det_ne_zero _)]; simp
  simp only [e1]
  refine (hN _ _).trans ?_
  rw [act, ← AutomorphicRepresentationsGL.Lc.map_smul']
  congr 2; funext k
  rw [← lk, det_reindexGL₂, ← rho_split R.h1 R.h2]; simp; rfl
theorem Ref.stage {π : ∀ i, Rp (GLv (β.B i) v)} (hπ : ∀ i, (π i).Good)
    (h : ∀ i, Emb (ParabolicInducedSpace (β' i) (σ i) 0) (AutomorphicRepresentationsGL.reidx (e i).toEquiv (π i))) :
    ∃ Q : (⨂[ℂ] i, (π i).Y) →ₗ[ℂ] ⨂[ℂ] k, (fl f σ k).Y, Q ≠ 0 ∧ ∀ p l M, γ.HasLeviComponent l p → β.HasLeviComponent M p → ∀ y,
      Q (act β π 0 M y) = act γ (fl f σ) 0 l (Q y) := by
  choose q q0 hq using fun i => (emb_fr (good_reidx _ (hπ i))).1 (h i)
  obtain ⟨N, hN⟩ := R.nest σ
  let q' : ∀ i, (π i).Y →ₗ[ℂ] ⨂[ℂ] j, (σ i j).Y := q
  refine ⟨N.toLinearMap ∘ₗ map q', fun e => ?_, fun p l M hp hM y => ?_⟩
  · choose y hy using fun i => not_forall.1 fun e => (show q' i ≠ 0 from q0 i) (LinearMap.ext e)
    exact tprod_ne (y := fun i => q' i (y i)) hy (by rw [← map_tprod]; simpa using LinearMap.congr_fun e (tprod ℂ y))
  obtain ⟨M', L, hM', hL⟩ := R.blk hp
  obtain rfl := hM.unique hM'
  refine Eq.trans (congrArg N ?_) (hN p l M L hp hM hL _)
  rw [act, ← AutomorphicRepresentationsGL.Lc.map_smul', ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
  congr 2; funext i; ext y
  have : q' i ((π i).π (rx (e i).toEquiv _) y) = act (β' i) (σ i) 0 (L i) (q' i y) := hq i _ _ y (hL i)
  rw [rx_rx_symm (e i).toEquiv] at this
  simp [this]
theorem Ref.le {π : ∀ i, Rp (GLv (β.B i) v)} (hπ : ∀ i, (π i).Good) {τ : ∀ k, Rp (GLv (γ.B k) v)}
    {Q : (⨂[ℂ] i, (π i).Y) →ₗ[ℂ] ⨂[ℂ] k, (τ k).Y} (Q0 : Q ≠ 0) (hQ : ∀ p l M, γ.HasLeviComponent l p → β.HasLeviComponent M p → ∀ y,
      Q (act β π 0 M y) = act γ τ 0 l (Q y)) : ∃ S : ParabolicInducedSpace β π 0 →ₗ[ℂ] ParabolicInducedSpace γ τ 0, (∀ φ g, (S φ).1 g = Q (φ.1 g)) ∧
      EqOn (BlockInducedRepresentation π) (BlockInducedRepresentation τ) ⊤ S ∧ Function.Injective S := by
  refine ⟨(Q.compLeft _ ∘ₗ Submodule.subtype _).codRestrict _ fun φ => mem_I.2 ⟨(mem_I.1 φ.2).1.comp Q, fun l p g hp => ?_⟩,
    fun _ _ => rfl, fun _ _ _ => rfl, (injective_iff_map_eq_zero _).2 fun φ h0 => Subtype.ext (funext fun g => ?_)⟩
  · obtain ⟨M, L, hM, -⟩ := R.blk hp
    exact (congrArg Q ((mem_I.1 φ.2).2 M p g hM)).trans (hQ p l M hp hM _)
  · refine (((irred_ten hπ).2 (⨅ l, LinearMap.ker (Q ∘ₗ tensorBlockRep π l)) fun l y hy => ?_).resolve_right fun z => Q0 ?_).le ?_
    · simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply, ← pi_mul] at hy ⊢
      exact fun l' => hy _
    · exact LinearMap.ext fun y => by simpa using (Submodule.mem_iInf _).1 (z.ge (Submodule.mem_top (x := y))) 1
    refine (Submodule.mem_iInf _).2 fun l => ?_
    have : Q (φ.1 (β.levi l * g)) = 0 := congrFun (congrArg Subtype.val h0) _
    rw [(mem_I.1 φ.2).2 l _ g (Blocks.hasLeviComponent_levi l), act, LinearMap.smul_apply, map_smul] at this
    exact (smul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun i _ e =>
      norm_det_ne_zero _ ((Complex.cpow_eq_zero_iff _ _).1 e).1)
end
variable {x : WeilDeligneTheory.Pt} {n : ℕ} {β : Blocks n} {m : Fin β.r → ℕ}
  {e : ∀ i, Fin (m i) ≃o β.B i} {β' : ∀ i, Blocks (m i)} {γ : Blocks n} {o : Fin γ.r ≃ Σ i, Fin (β' i).r}
  {f : ∀ k, γ.B k ≃ (β' (o k).1).B (o k).2} {σ : ∀ i j, Rp (GLv ((β' i).B j) x.v)}
theorem act_single (π : ∀ i, Rp (GLv (β.B i) x.v)) (i h y) :
    act β π 0 (Pi.mulSingle i h) y = (‖h.val.det‖ : ℂ) ^ β.rho i • res (tensorBlockRep π) i h y := by
  rw [act, Finset.prod_eq_single i (fun j _ e => by simp [e]) (by simp)]; simp; rfl
theorem Ref.coarsen (R : Ref e β' γ o f) (gσ : ∀ i j, (σ i j).Good) {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good)
    (h : Emb (ParabolicInducedSpace γ (fl f σ) 0) ρ) : ∃ α : ∀ i, Rp (GLv (β.B i) x.v), (∀ i, (α i).Good) ∧ Emb (ParabolicInducedSpace β α 0) ρ ∧
      ∀ i, AutomorphicComparison.IsSubquotientRep (ParabolicInducedSpace (β' i) (σ i) 0) (AutomorphicRepresentationsGL.reidx (e i).toEquiv (α i)) := by
  classical
  obtain ⟨q1, q10, h1⟩ := (emb_fr g).1 h
  obtain ⟨N, hN⟩ := R.nest σ
  obtain ⟨α, gα, q, qs, hq, hk⟩ := fac g (β := β) (q0 := N.symm.toLinearMap ∘ₗ q1)
    (fun z => q10 (LinearMap.ext fun y => by simpa using LinearMap.congr_fun z y)) fun u hu y => by
      have : γ.HasLeviComponent (fun _ => 1) u := Blocks.hasLeviComponent_one_iff.2 (mem_unipotentRadicalGL.2 fun a b l =>
        mem_unipotentRadicalGL.1 (Blocks.hasLeviComponent_one_iff.1 hu) a b (by
          simp only [neg_le_neg_iff, Nat.cast_le, Fin.val_fin_le] at l ⊢
          exact not_lt.1 fun k => l.not_gt ((R.h2 _ _).2 (.inl (by rwa [R.o1, R.o1])))))
      simp only [LinearMap.comp_apply, h1 _ u y this]; exact congrArg _ (act_one _ _ _ _)
  have := (irred_ten gα).1
  have q0 : q ≠ 0 := fun z => by
    obtain ⟨y, hy⟩ := exists_ne (0 : ⨂[ℂ] i, (α i).Y)
    obtain ⟨y, rfl⟩ := qs y; exact hy (by simp [z])
  refine ⟨α, gα, (emb_fr g).2 ⟨q, q0, hq⟩, fun i => (sq_iff (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _)).2 ?_⟩
  let j : GLv (Fin (m i)) x.v →* GLv (Fin n) x.v := β.levi.comp ((MonoidHom.mulSingle _ i).comp (rx (e i).toEquiv))
  let X : Representation ℂ _ ρ.Y := ((⟨ρ.Y, ρ.π.comp j⟩ : Rp _).tw (-β.rho i)).π
  have eX : ∀ h y, X h y = (‖h.val.det‖ : ℂ) ^ (-β.rho i) • ρ.π (β.levi (Pi.mulSingle i (rx (e i).toEquiv h))) y :=
    fun _ _ => rfl
  have sX : Smooth X := smooth_iff.2 fun y => by
    filter_upwards [smooth_iff.1 (smooth_comp g.1 j ((lv β).cont.comp ((continuous_mulSingle
      (A := fun i => GLv (β.B i) x.v) i).comp (continuous_reindexGL₇ _)))) y, integralGLSubgroup_open.mem_nhds (one_mem _)] with h a b
    rw [eX, norm_det_integralGLSubgroup b]; simp only [Complex.ofReal_one, Complex.one_cpow, one_smul]; exact a
  obtain ⟨p, p0, hp⟩ := exists_separating_tensor_contractions (fun i => ⨂[ℂ] j, (σ i j).Y) i
  obtain ⟨c, c0, hc⟩ := contr gα i
  let r := fun (a : _ × ∀ i, GLv (β.B i) x.v) => p a.1 ∘ₗ N.symm.toLinearMap ∘ₗ q1 ∘ₗ ρ.π (β.levi (Function.update a.2 i 1))
  have cm : ∀ (l : ∀ i, GLv (β.B i) x.v) g, Function.update l i 1 * Pi.mulSingle i g = Pi.mulSingle i g * Function.update l i 1 :=
    fun l g => funext fun j => by by_cases e : j = i; (subst e; simp); simp [e]
  have hr : ∀ a L h y, (β' i).HasLeviComponent L h → r a (X h y) = act (β' i) (σ i) 0 L (r a y) := fun a L h y hL => by
    let L' : ∀ i j, GLv ((β' i).B j) x.v := Pi.mulSingle i L
    have hL' : ∀ k, (β' k).HasLeviComponent (L' k) (rx (e k).toEquiv.symm ((Pi.mulSingle i (rx (e i).toEquiv h) : ∀ i, GLv (β.B i) x.v) k)) :=
      fun k => by
        by_cases c : k = i
        · subst c; simp only [L', Pi.mulSingle_eq_same]; exact (rx_rx_symm (e k).toEquiv.symm h).symm ▸ hL
        · simp only [L', Pi.mulSingle_eq_of_ne c, map_one]; exact Blocks.HasLeviComponent.one
    obtain ⟨l, hl⟩ := R.inQ (β.hasLeviComponent_levi _) hL'
    simp only [r, eX, LinearMap.comp_apply, map_smul]
    rw [← pi_mul, ← map_mul, cm, map_mul, pi_mul, h1 l _ _ hl, ← N.apply_symm_apply (q1 _), ← hN _ l _ L' hl (β.hasLeviComponent_levi _) hL']
    simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [hp _ _ fun k c => LinearMap.ext fun y => by simpa [L', c] using act_one _ _ _ y]
    simp [L', det_reindexGL₂, smul_smul, ← Complex.cpow_add _ _ (norm_det_ne_zero _)]
  let T := fun a => (LinearMap.pi fun g => r a ∘ₗ X g).codRestrict (ParabolicInducedSpace (β' i) (σ i) 0) fun y =>
    mem_I.2 ⟨smooth_of_eventually_rightTranslate_eq ((smooth_iff.1 sX y).mono fun j hj => funext fun g => by simp [rt, hj]),
      fun l p g e => by simp [hr a l p _ e]⟩
  refine subquotient_of_equivariant_family LocalHarmonicAnalysis.GelfandKazhdan.small_GL sX (admissible_IX_of_good (gσ i)) (good_reidx _ (gα i)).2 T
    (fun a g y _ => Subtype.ext (funext fun h => by simp [T, rt])) (P := c ∘ₗ q) (fun h y _ => ?_)
    (fun z => c0 (LinearMap.ext fun y => by obtain ⟨y, rfl⟩ := qs y; exact LinearMap.congr_fun z y)) fun y hy => ?_
  · rw [LinearMap.comp_apply, eX, map_smul, hq _ _ _ (β.hasLeviComponent_levi _), act_single, smul_smul, det_reindexGL₂,
      ← Complex.cpow_add _ _ (norm_det_ne_zero _), neg_add_cancel, Complex.cpow_zero, one_smul]
    exact hc _ _ trivial
  · rw [LinearMap.comp_apply, hk y fun l => p0 _ fun a => ?_, map_zero]
    have := congrFun (congrArg Subtype.val (hy (a, l))) (rx (e i).toEquiv.symm (l i))
    simp only [T, LinearMap.codRestrict_apply, LinearMap.pi_apply, LinearMap.comp_apply, r, eX, map_smul, rx_rx_symm] at this
    rw [← pi_mul, ← map_mul, show Function.update l i 1 * Pi.mulSingle i (l i) = l from funext fun j => by
      by_cases e : j = i; (subst e; simp); simp [e]] at this
    exact (smul_eq_zero.1 this).resolve_left fun z => norm_det_ne_zero _ ((Complex.cpow_eq_zero_iff _ _).1 z).1
end LocalHarmonicAnalysis.BernsteinZelevinskyTheory
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.BernsteinZelevinskyTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA
open Polynomial
section
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {D : JD v (Fin n) G}
  {M : Type} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] {DM : JD v (Fin n) M} {j : M →* G}
  {μ μ' ν lam : Fin n → ℤ} {W : Type} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ M W}
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
theorem aeval_mem {T : Module.End ℂ W} {A : Submodule ℂ W} (h : ∀ y ∈ A, T y ∈ A) (p : ℂ[X]) {y} (hy : y ∈ A) :
    aeval T p y ∈ A := by
  have : ∀ k : ℕ, (T ^ k) y ∈ A := fun k => by
    induction k with
    | zero => exact hy
    | succ k ih => rw [pow_succ']; exact h _ ih
  rw [aeval_eq_sum_range, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun k _ => A.smul_mem _ (this k)
theorem exists_polynomial_leviInduced_mem_coinvariantKernel (L : IsLeviIdentification D DM j ν lam μ) (hs : Smooth σ) (hc : DM.Cusp σ) (hU : D.U μ' ≤ D.U μ) (hP : D.P μ ≤ D.P μ')
    {x : Fin n → ℤ} (hx : ∀ a b, μ' a = μ' b → x a = x b) (l0 : ℂ)
    (H : ∀ s : Equiv.Perm (Fin n), (∀ a b, ν a = ν b → μ (s a) = μ (s b) → μ' a = μ' b) → (∀ a, ν (s a) = ν a) →
      D.w s ∉ D.P μ' → ∃ c : ℂ, (∀ y, σ (DM.t (x ∘ s.symm)) y = c • y) ∧
        ((qv v ^ (-(SS' ν μ' 0 x : ℝ)) : ℝ) : ℂ) / (qv v ^ (-(SS' ν μ' (μ ∘ s) x : ℝ)) : ℝ) * c ≠ l0) :
    ∃ p : ℂ[X], p.eval l0 ≠ 0 ∧ ∀ f : leviInductionSpace j (D.U μ) σ, (∀ q ∈ D.P μ', f.1 q = 0) →
      aeval (leviInducedRepresentation j (D.U μ) σ (D.t x)) p f ∈ cv (leviInducedRepresentation j (D.U μ) σ) (D.U μ') := by
  obtain ⟨N, s, h1, c⟩ := L.gt.cells μ μ'
  set E : Representation ℂ (D.P μ) W := σ.comp L.pm
  set X := leviInducedRepresentation j (D.U μ) σ
  let O := WhittakerFunctionals.OO (D.P μ) (D.P μ') fun j => D.w (s j)
  let A : ℕ → Submodule ℂ (leviInductionSpace j (D.U μ) σ) := fun i => (compactInductionSubmodule E (O i)).comap (Submodule.subtype _)
  let K : Submodule ℂ (leviInductionSpace j (D.U μ) σ) := ⨅ q : D.P μ', LinearMap.ker (LinearMap.proj q.1 ∘ₗ Submodule.subtype _)
  have mK : ∀ f, f ∈ K ↔ ∀ q ∈ D.P μ', f.1 q = 0 := by simp [K]
  have hE := L.E_smooth hs
  have tP : D.t x ∈ D.P μ' := D.L_le _ (D.t_L (L.gt.all _) _)
  have tK : ∀ f ∈ K, X (D.t x) f ∈ K := fun f hf => (mK _).2 fun q hq => (mK _).1 hf _ (mul_mem hq tP)
  have tC : ∀ f ∈ cv X (D.U μ'), X (D.t x) f ∈ cv X (D.U μ') := fun f => action_mem_coinvariantsKer_of_conj (D.conj_mem_unipotentRadical₂ _ _ tP)
  have cK : cv X (D.U μ') ≤ K := coinvariantsKer_le₂ fun u hu f => (mK _).2 fun q hq => by
    have := f.2.2 1 _ (hU (D.conj_mem_unipotentRadical₂ _ q hq u hu)) q
    exact sub_eq_zero.2 (Eq.trans (congrArg f.1 (by simp)) (this.trans (by simp)))
  have up : ∀ {O'} {f}, f ∈ compactInductionSubmodule E O' → f ∈ leviInductionSpace j (D.U μ) σ := fun h => L.mem_induced_iff_mem_compactInduction.2 (WhittakerFunctionals.mem_compactInduction_univ h)
  have step : ∀ i : Fin N, ∃ p : ℂ[X], p.eval l0 ≠ 0 ∧ ∀ f ∈ A (i + 1) ⊓ K, aeval (X (D.t x)) p f ∈ A i ⊔ cv X (D.U μ') := fun i => by
    have ge := L.gt.geo h1 c i
    have pw := L.gt.Pw (μ := μ) (h1 i)
    have hA : ∀ f : leviInductionSpace j (D.U μ) σ, f ∈ A (i + 1) ↔ f.1 ∈ compactInductionSubmodule E (O i ∪ (D.P μ : Set G) * {D.w (s i)} * (D.P μ' : Set G)) :=
      fun f => by rw [← WhittakerFunctionals.OO_succ_eq_union_doubleCoset i]; rfl
    have tr : ∀ f : leviInductionSpace j (D.U μ) σ, f.1 ∈ compactInductionSubmodule E (O i) ⊔ Submodule.span ℂ {x | ∃ y ∈ D.U μ', ∃ h ∈ compactInductionSubmodule E
        (O i ∪ (D.P μ : Set G) * {D.w (s i)} * (D.P μ' : Set G)), x = rt y h - h} → f ∈ A i ⊔ cv X (D.U μ') := fun f hf => by
      have : f.1 ∈ (A i ⊔ cv X (D.U μ')).map (Submodule.subtype _) := by
        revert hf; generalize f.1 = z; revert z
        refine sup_le (a := compactInductionSubmodule E (O i)) (c := (A i ⊔ cv X (D.U μ')).map (Submodule.subtype _))
          (fun x hx => ⟨⟨x, up hx⟩, Submodule.mem_sup_left hx, rfl⟩) (Submodule.span_le.2 ?_)
        rintro _ ⟨y, hy, h, hh, rfl⟩
        exact ⟨_, Submodule.mem_sup_right (action_sub_mem_coinvariantsKer hy ⟨h, up hh⟩), rfl⟩
      obtain ⟨x, a, b⟩ := this; exact Subtype.ext b ▸ a
    by_cases cl : D.w (s i) ∈ D.P μ'
    · refine ⟨1, by simp, fun f hf => Submodule.mem_sup_left ?_⟩
      have h := (hA f).1 hf.1
      refine ⟨by simpa using h.1, by simpa using h.2.1, by simpa using h.2.2.1, fun g e => ?_⟩
      have e : f.1 g ≠ 0 := by simpa using e
      refine (h.2.2.2 g e).resolve_right fun k => e ?_
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_Z.1 k
      exact (mK f).1 hf.2 _ (mul_mem (mul_mem (hP ha) cl) hb)
    by_cases bad : ∃ a b, ν a = ν b ∧ μ (s i a) = μ (s i b) ∧ μ' a ≠ μ' b
    · refine ⟨1, by simp, fun f hf => ?_⟩
      rw [map_one, Module.End.one_apply]
      refine tr f (ge.sep hE ((hA f).1 hf.1) fun q _ J _ _ ℓ hℓ => ?_)
      obtain ⟨a, b, e1, e2, e3⟩ := bad
      have : ∀ y, ℓ y = 0 := fun y => coinvariantsKer_le₂ (S := LinearMap.ker ℓ) (fun m hm y => by
        have hp := D.L_le μ (L.mem m)
        have e : D.w (s i) * ((D.w (s i))⁻¹ * j m * D.w (s i)) * (D.w (s i))⁻¹ = j m := by group
        have h2 : (D.w (s i))⁻¹ * j m * D.w (s i) ∈ Pw (D.P μ) (D.w (s i)) := mem_conjSubgroup_iff_mul_mul_inv.2 (e.symm ▸ hp)
        have := hℓ _ ⟨by simpa [Function.comp_def] using (L.gt.weyl_conj_mem_unipotent_iff (μ := μ' ∘ (s i).symm) (h1 i)).1 (e.symm ▸ L.U.2 hm), h2⟩ y
        rw [rho_eq h2] at this
        simp only [e, E, MonoidHom.comp_apply, L.pm_apply_j] at this
        simpa [sub_eq_zero] using this) ((hc (μ' ∘ (s i).symm) (L.gm.all _) fun c => e3 (by
          simpa using L.cen.1 c (s i a) (s i b) ((L.e _ _).2 ⟨by rw [h1, h1, e1], e2⟩))).ge trivial)
      simp [this]
    have fine : ∀ a b, ν a = ν b → μ (s i a) = μ (s i b) → μ' a = μ' b := fun a b x y => by_contra fun z => bad ⟨a, b, x, y, z⟩
    have rU : ∀ r ∈ D.U (μ ∘ s i), ∀ y, rho E (D.w (s i)) r y = y := fun r hr y => by
      rw [rho_eq (pw.ge (D.U_le _ hr))]
      exact (congrArg (fun m => σ m y) (L.leviComponent_unipotent ((L.gt.weyl_conj_mem_unipotent_iff (h1 i)).2 hr) _)).trans (by simp)
    have tv : ∀ r ∈ D.U μ' ⊓ Pw (D.P μ) (D.w (s i)), ∀ y, rho E (D.w (s i)) r y = y := fun r hr => rU r (mem_unipotentRadicalGL.2 fun a b e => by
      by_cases c : ν a = ν b ∧ μ (s i a) = μ (s i b)
      · exact mem_unipotentRadicalGL.1 hr.1 a b (fine a b c.1 c.2).le
      · rw [one_apply_ne (by rintro rfl; simp at c)]
        by_cases c' : ν a = ν b
        · exact pw.le hr.2 a b (lt_of_le_of_ne e fun e' => c ⟨c', e'⟩)
        · exact D.blk r a b fun r => c' ((L.gt.r a b).1 r))
    obtain ⟨Φ, -, p2, p3, -, p5, -⟩ := ge.phi tv hE
    obtain ⟨c, hc, ne⟩ := H (s i) fine (h1 i) cl
    obtain ⟨a, a1, a2⟩ := L.gt.mod_t μ' 0 x
    obtain ⟨b, b1, b2⟩ := L.gt.mod_t μ' (μ ∘ s i) x
    rw [show D.U μ' ⊓ D.P 0 = D.U μ' from inf_eq_left.2 fun x _ a b e => by simp at e] at a2
    have tw : D.t x ∈ Pw (D.P μ) (D.w (s i)) := pw.ge (D.L_le _ (D.t_L (L.gt.all _) _))
    have e : D.w (s i) * D.t x * (D.w (s i))⁻¹ = j (DM.t (x ∘ (s i).symm)) := by
      have := L.gt.w_t (h1 i) (x ∘ (s i).symm)
      rw [show (x ∘ (s i).symm) ∘ s i = x by ext; simp] at this
      rw [L.t, ← this]; group
    refine ⟨Polynomial.X - C (((a : ℝ) : ℂ) / (b : ℝ) * c), by rw [a1, b1]; simpa [sub_eq_zero] using ne.symm, fun f hf => ?_⟩
    have h := (hA f).1 hf.1
    rw [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply]
    refine tr _ (p5 _ (sub_mem (ge.rt h tP) (Submodule.smul_mem _ _ h)) fun q hq => ?_)
    obtain ⟨u, hu, l, hl, rfl, -⟩ := D.dec (L.gt.all μ') hq
    have := p2 _ tP tw a b a2 b2 _ (ge.rt h hq)
    rw [rho_eq tw] at this
    simp only [e, E, MonoidHom.comp_apply, L.pm_apply_j, hc, smul_smul] at this
    rw [← p3 _ (mul_mem hu (D.conj_mem_unipotentRadical₂ _ _ tP _ (inv_mem hu))) _ (ge.rt (ge.rt h hq) tP), rightTranslate_rightTranslate, rightTranslate_rightTranslate,
      show u * (D.t x * u⁻¹ * (D.t x)⁻¹) * D.t x * (u * l) = u * l * D.t x by
        rw [mul_assoc u l, ← D.t_comm (L.gt.all x) (mem_weightLeviGL.2 fun a b e => mem_weightLeviGL.1 hl a b fun z => e (hx a b z))]; group,
      rightTranslate_mul₂, ← sub_eq_zero, ← map_smul, ← map_sub] at this
    exact this
  have : ∀ i ≤ N, ∃ p : ℂ[X], p.eval l0 ≠ 0 ∧ ∀ f ∈ A i ⊓ K, aeval (X (D.t x)) p f ∈ cv X (D.U μ') := fun i => by
    induction i with
    | zero => exact fun _ => ⟨1, by simp, fun f hf => by
        rw [show f = 0 from Subtype.ext (funext fun g => by_contra fun e => by simpa [O, WhittakerFunctionals.OO] using hf.1.2.2.2 g e)]; simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨p, p1, p2⟩ := ih (by omega)
      obtain ⟨q, q1, q2⟩ := step ⟨i, hi⟩
      refine ⟨p * q, by simp [p1, q1], fun f hf => ?_⟩
      obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 (q2 f hf)
      rw [map_mul, Module.End.mul_apply, ← e, map_add]
      exact add_mem (p2 a ⟨ha, (K.add_mem_iff_left (cK hb)).1 (e ▸ aeval_mem tK q hf.2)⟩) (aeval_mem tC p hb)
  obtain ⟨p, p1, p2⟩ := this N le_rfl
  exact ⟨p, p1, fun f hf => p2 f ⟨by simpa [A, O, c.top] using L.mem_induced_iff_mem_compactInduction.1 f.2, (mK f).2 hf⟩⟩
theorem iso_of_embeddings_of_no_retraction {X : Representation ℂ G W} {a b : Rp G} (ga : a.Good) (gb : b.Good)
    {T T'} (e : EqOn a.π X ⊤ T) (e' : EqOn b.π X ⊤ T') (i : Function.Injective T) (i' : Function.Injective T')
    (H : ∀ R : W →ₗ[ℂ] a.Y, (∀ y y', R (T y + T' y') = y) → False) : AutomorphicRepresentationsGL.IsIsomorphicRep a b := by
  by_cases h : ∃ y y', y ≠ 0 ∧ T y = T' y'
  · obtain ⟨y, y', y0, h⟩ := h
    have top := (ga.2.2 _ (e.comap (e'.map inv_top le_rfl))).resolve_left fun z => y0 (z.le ⟨y', trivial, h.symm⟩)
    obtain ⟨r, hr⟩ := T'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 i')
    have hr : ∀ z, r (T' z) = z := LinearMap.congr_fun hr
    refine repIso_of_intertwiner_ne_zero ga gb (T := r ∘ₗ T) (fun g z _ => ?_) fun z => y0 (i ?_)
    · obtain ⟨w, -, hw⟩ := top.ge (Submodule.mem_top (x := z))
      rw [LinearMap.comp_apply, LinearMap.comp_apply, e g z trivial, ← hw, ← e' g w trivial, hr, hr]
    · have := LinearMap.congr_fun z y
      rw [LinearMap.comp_apply, h, hr] at this
      rw [h, this]; simp
  push Not at h
  obtain ⟨R, hR⟩ := exists_fac (T.coprod T') (LinearMap.fst ℂ _ _) fun z hz => by_contra fun k =>
    h z.1 (-z.2) k (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left hz)
  exact (H R fun y y' => hR (y, y')).elim
end
end LocalHarmonicAnalysis.BernsteinZelevinskyTheory
end
end
