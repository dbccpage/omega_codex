import Gln.Functoriality.SmallRank.AutomorphicForms.GenuineSections.CoverSigns
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.E4
open AdelicSymplecticBasics GlobalWeilRepresentation AdelicThetaCover
theorem exists_lagrange_dual_expansion {X ι : Type} (g : ι → X → ℂ) [FiniteDimensional ℂ (Submodule.span ℂ (Set.range g))] :
    ∃ (m : ℕ) (t : Fin m → ι) (c : Fin m → X →₀ ℂ), ∀ f ∈ Submodule.span ℂ (Set.range g),
      f = ∑ j, ((c j).sum fun x a => a * f x) • g (t j) := by
  obtain ⟨b, hb, hs, hl⟩ := exists_linearIndependent ℂ (Set.range g)
  set V := Submodule.span ℂ (Set.range g)
  have hm : ∀ x : b, x.1 ∈ V := fun x => Submodule.subset_span (hb x.2)
  have hl' : LinearIndependent ℂ fun x : b => (⟨x.1, hm x⟩ : V) := LinearIndependent.of_comp V.subtype hl
  let B : Module.Basis b ℂ V := Module.Basis.mk hl' fun x _ => by
    have : x.1 ∈ Submodule.map V.subtype (Submodule.span ℂ (Set.range fun x : b => (⟨x.1, hm x⟩ : V))) := by
      rw [Submodule.map_span, ← Set.range_comp]
      have : Set.range (V.subtype ∘ fun x : b => (⟨x.1, hm x⟩ : V)) = b := Subtype.range_coe
      rw [this, hs]; exact x.2
    obtain ⟨y, hy, e⟩ := this
    exact (Subtype.ext e : y = x) ▸ hy
  have := Module.Finite.finite_basis B
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin b
  have := Fintype.ofFinite b
  choose t ht using fun x : b => hb x.2
  have hc : ∀ x : b, ∃ c : X →₀ ℂ, ∀ f : V, B.coord x f = c.sum fun x a => a * f.1 x := fun x => by
    have := FiniteDimensional.mem_span_of_iInf_ker_le_ker
      (L := fun y : X => (LinearMap.proj y : (X → ℂ) →ₗ[ℂ] ℂ).comp V.subtype) (K := B.coord x) fun f hf => by
        have : f = 0 := Subtype.ext (funext fun y => (Submodule.mem_iInf _).1 hf y)
        simp [this]
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 this
    exact ⟨c, fun f => by rw [← hc, Finsupp.sum, LinearMap.sum_apply]; rfl⟩
  choose c hc using hc
  refine ⟨m, fun j => t (e.symm j), fun j => c (e.symm j), fun f hf => ?_⟩
  have := congrArg Subtype.val (B.sum_repr ⟨f, hf⟩)
  rw [Submodule.coe_sum] at this
  refine this.symm.trans (Fintype.sum_equiv e _ _ fun x => ?_)
  dsimp only
  rw [e.symm_apply_apply, ← hc x ⟨f, hf⟩, ht]
  simp [B]
theorem lc_prod {X H Y : Type} [TopologicalSpace X] [TopologicalSpace H] [TopologicalSpace Y] [Group H]
    [ContinuousMul H] {W : X × H → Y} (h1 : ∀ h, Continuous fun x => W (x, h))
    (h2 : ∀ᶠ u in 𝓝 (1 : H), ∀ x h, W (x, h * u) = W (x, h)) : Continuous W := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  refine ((h1 p.2).comp continuous_fst).continuousAt.congr ?_
  have : Tendsto (fun q : X × H => p.2⁻¹ * q.2) (𝓝 p) (𝓝 1) := by
    rw [← inv_mul_cancel p.2]; exact ((continuous_const_mul _).comp continuous_snd).continuousAt
  filter_upwards [this h2] with q hq
  simpa using (hq q.1 p.2).symm
section fin
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {χ : AddChar (Fv F v) Circle} (N : Mp n v χ)
theorem ev_G {p : N.K' → Prop} (h : ∀ᶠ k in 𝓝 1, p k) : ∀ᶠ g in 𝓝 (1 : Sp n (Fv F v)), ∃ k : N.K', k.1 = g ∧ p k := by
  filter_upwards [N.K'_open.isOpenMap_subtype_val.image_mem_nhds h] with g ⟨k, a, b⟩ using ⟨k, b, a⟩
theorem ev_loc (x : N.G) {p : N.K' → Prop} (h : ∀ᶠ k in 𝓝 1, p k) : ∀ᶠ g in 𝓝 (1 : Sp n (Fv F v)),
    ∃ k' k : N.K', k'.1 = g ∧ θf N (N.s k') = 1 ∧ p k ∧ N.s k' * x = x * N.s k := by
  filter_upwards [ev_G N ((LA.ev_conj N x⁻¹ h).and (LA.ev_ω N (LA.oS n v)))] with g ⟨k', e, ⟨k, a, b⟩, c⟩
  refine ⟨k', k, e, by rw [θf, c, LA.oS_apply_zero], a, ?_⟩
  rw [inv_mul_eq_iff_eq_mul] at b; rw [b]; group
end fin
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
def IsOpenLevelFamily (J : ∀ v, Subgroup (M v).K') : Prop := (∀ v, IsOpen (J v : Set (M v).K')) ∧ ∀ᶠ v in cofinite, J v = ⊤
def MemLevelSubgroup (J : ∀ v, Subgroup (M v).K') (k : Ghf M) : Prop := ∀ v, ∃ j ∈ J v, k.1.2 v = (M v).s j
theorem IsOpenLevelFamily.inf {J J' : ∀ v, Subgroup (M v).K'} (h : IsOpenLevelFamily J) (h' : IsOpenLevelFamily J') : IsOpenLevelFamily fun v => J v ⊓ J' v :=
  ⟨fun v => (h.1 v).inter (h'.1 v), (h.2.and h'.2).mono fun v e => by simp [e.1, e.2]⟩
theorem MemLevelSubgroup.mono {J J' : ∀ v, Subgroup (M v).K'} {k} (h : MemLevelSubgroup J k) (hl : ∀ v, J v ≤ J' v) : MemLevelSubgroup J' k :=
  fun v => let ⟨j, a, b⟩ := h v; ⟨j, hl v a, b⟩
theorem GenFn.exists_level_of_genuine {f : AdelicMetaplecticGroup C M → ℂ} (h : GenFn C M f) :
    ∃ J, IsOpenLevelFamily J ∧ ∀ k, MemLevelSubgroup J k → ∀ x, f (x * (1, k)) = f x := by
  obtain ⟨J0, J, -, a, b, c⟩ := h.2.2
  exact ⟨J, ⟨a, b⟩, fun k hk x => congrFun (c (1, k) rfl (fun v => ⟨1, one_mem _, by simp⟩) hk) x⟩
theorem ev_glob (x : Ghf M) {J} (hJ : IsOpenLevelFamily J) : ∀ᶠ g in 𝓝 (1 : FiniteAdelicSymplecticGroup F S0 n),
    ∃ y k : Ghf M, y.1.1 = g ∧ ΘF y = 1 ∧ MemLevelSubgroup J k ∧ y * x = x * k := by
  obtain ⟨T, hT⟩ := ae_T ((ae_good ψ).and ((Ghf_ae x).and hJ.2))
  have h1 : ∀ᶠ g in 𝓝 (1 : FiniteAdelicSymplecticGroup F S0 n), ∀ v ∈ T, ∃ k' k : (M v).K', k'.1 = spMap (finiteAdeleEval v) g ∧
      θf _ ((M v).s k') = 1 ∧ k ∈ J v ∧ (M v).s k' * x.1.2 v = x.1.2 v * (M v).s k :=
    (eventually_all_finset T).2 fun v _ =>
      ((spMap_cont (continuous_finiteAdeleEval v)).tendsto' 1 1 (spMap_one _)).eventually
        (ev_loc (M v) (x.1.2 v) (p := (· ∈ J v)) ((hJ.1 v).mem_nhds (one_mem _)))
  filter_upwards [h1, Kf_open.mem_nhds (one_mem _)] with g h1 h2
  have : ∀ v, ∃ k' k : (M v).K', k'.1 = spMap (finiteAdeleEval v) g ∧
      θf _ ((M v).s k') = 1 ∧ k ∈ J v ∧ (M v).s k' * x.1.2 v = x.1.2 v * (M v).s k := fun v => by
    by_cases hv : v ∈ T
    · exact h1 v hv
    obtain ⟨a, ⟨κ, b⟩, c⟩ := hT v hv
    have : spMap (finiteAdeleEval v) g ∈ (M v).K' := by rw [((M v).good a).1]; exact mem_Kf.1 h2 v
    exact ⟨⟨_, this⟩, κ⁻¹ * ⟨_, this⟩ * κ, rfl, θf_s _ a _, by simp [c], by simp [b, mul_assoc]⟩
  choose k' k e1 e2 e3 e4 using this
  let y : Ghf M := ⟨(g, fun v => (M v).s (k' v)), mem_Ghf.2 ⟨fun v => by rw [Mp.projSection, e1], .of_forall fun v => ⟨_, rfl⟩⟩⟩
  refine ⟨y, x⁻¹ * y * x, rfl, finprod_eq_one_of_forall_eq_one e2, fun v => ⟨k v, e3 v, ?_⟩, by group⟩
  show (x.1.2 v)⁻¹ * (M v).s (k' v) * x.1.2 v = _
  rw [mul_assoc, e4]; simp
theorem continuous_adelicSiegelLevi : Continuous (mA : AdelicGL F S0 (Fin n) → GA F S0 n) :=
  ((continuous_pi fun w => continuous_siegelLevi₂.comp ((glMap_cont ((continuous_apply w).comp continuous_fst)).comp
    continuous_fst)).prodMk (continuous_pi fun w => continuous_siegelLevi₂.comp
      ((glMap_cont ((continuous_apply w).comp continuous_snd)).comp continuous_fst))).prodMk
    (continuous_siegelLevi₂.comp continuous_snd)
theorem mA_one_finite_eq (h : FiniteAdelicGL₅ F S0 n) : mA (1, h) = (1, mS h) :=
  Prod.ext (Prod.ext (funext fun _ => by simp [mA]) (funext fun _ => by simp [mA])) rfl
theorem semilocalCover_proj_one : C.pr 1 = 1 := Prod.ext (funext fun _ => map_one _) (funext fun _ => map_one _)
theorem absDet_eq_one_of_mem_finiteMaximalCompact {h : FiniteAdelicGL₅ F S0 n} (hh : h ∈ KfL S0 (Fin n) 0) : abDet ((1, h) : AdelicGL F S0 (Fin n)) = 1 := by
  rw [abDet_eq]
  simp only [map_one, Units.val_one, det_one, abs_one, norm_one, Finset.prod_const_one, one_mul]
  exact finprod_eq_one_of_forall_eq_one fun v => norm_det_integralGLSubgroup (mem_adelicCongruenceGL_zero_iff.1 hh v)
theorem finSmooth_of {Φ : AdelicGL F S0 (Fin n) → ℂ} (h : ∀ᶠ h in 𝓝 (1 : FiniteAdelicGL₅ F S0 n), rt (1, h) Φ = Φ) : FinSmooth Φ :=
  Subgroup.isOpen_of_mem_nhds ((stab Φ).comap (MonoidHom.inr (GL (Fin n) (RR F S0)) (FiniteAdelicGL₅ F S0 n))) (g := 1) h
theorem FinSmooth.ev {Φ : AdelicGL F S0 (Fin n) → ℂ} (h : FinSmooth Φ) : ∀ᶠ h in 𝓝 (1 : FiniteAdelicGL₅ F S0 n), rt (1, h) Φ = Φ :=
  IsOpen.mem_nhds h (rightTranslate_one₃ Φ)
theorem Psi_finSmooth {f : AdelicMetaplecticGroup C M → ℂ} (h : GenFn C M f) (hN : IsSiegelUnipotentInvariant f) (x) : FinSmooth (Psi f x) := by
  obtain ⟨J, hJ, hf⟩ := GenFn.exists_level_of_genuine h
  refine finSmooth_of ?_
  filter_upwards [continuous_siegelLevi₂.continuousAt.eventually (siegelLevi_one₂ (n := n) (A := Af F S0) ▸ ev_glob x.2 hJ),
    (isOpen_adelicCongruenceGL (m := 0) (.of_forall fun _ => rfl)).mem_nhds (one_mem _)] with a ⟨y, k, e1, e2, e3, e4⟩ ha
  have := Psi_P (p := (1, y)) (a := (1, a)) (g := 1) (GenFn.gen h) hN (one_mem _)
    (by rw [mul_one, mA_one_finite_eq, ← e1]; exact Prod.ext semilocalCover_proj_one rfl) (by simp [Θ, e2, ad, absDet_eq_one_of_mem_finiteMaximalCompact ha]) x
  rw [show ((1, y) : AdelicMetaplecticGroup C M) * x = x * (1, k) from Prod.ext (by simp) e4, ← Psi_rightTranslate,
    show rt ((1, k) : AdelicMetaplecticGroup C M) f = f from funext (hf k e3)] at this
  simpa [ad, absDet_eq_one_of_mem_finiteMaximalCompact ha] using this.symm
def IsSemilocalGenuine (h : C.G → ℂ) : Prop := (∀ z y, C.pr z = 1 → h (z * y) = eR z * h y) ∧
  (∀ y, Continuous fun t => h (t, y)) ∧ ∃ J0 : ∀ v : S0, Set (C.fin v).K', (∀ v, J0 v ∈ 𝓝 1) ∧
    ∀ j : ∀ v : S0, (C.fin v).K', (∀ v, j v ∈ J0 v) → ∀ y, h (y * (1, fun v => (C.fin v).s (j v))) = h y
theorem semilocalCover_proj_mul (x y : C.G) : C.pr (x * y) = C.pr x * C.pr y :=
  Prod.ext (funext fun _ => map_mul _ _ _) (funext fun _ => map_mul _ _ _)
theorem semilocalCover_proj_inv (x : C.G) : C.pr x⁻¹ = (C.pr x)⁻¹ :=
  Prod.ext (funext fun _ => map_inv _ _) (funext fun _ => map_inv _ _)
theorem IsSemilocalGenuine.mul_eq {f g : C.G → ℂ} (h : IsSemilocalGenuine f) (h' : IsSemilocalGenuine g) {x y : C.G} (hp : C.pr x = C.pr y) :
    f x * g x = f y * g y := by
  have hz : C.pr (x * y⁻¹) = 1 := by rw [semilocalCover_proj_mul, semilocalCover_proj_inv, hp, mul_inv_cancel]
  have a := h.1 _ y hz
  have b := h'.1 _ y hz
  rw [inv_mul_cancel_right] at a b
  rw [a, b, mul_mul_mul_comm, eR_mul_self_eq_one, one_mul]
theorem isOpenQuotientMap_realCover_pr : IsOpenQuotientMap (Pi.map fun w => ((C.re w).pr : (C.re w).G → Sp n ℝ)) :=
  .piMap fun w => ⟨(C.re w).surj, (C.re w).cov.continuous, (C.re w).cov.isOpenMap⟩
theorem continuous_mul_lift_of_semilocalGenuine {f g : C.G → ℂ} (h : IsSemilocalGenuine f) (h' : IsSemilocalGenuine g) : Continuous fun x => f (C.lift x) * g (C.lift x) := by
  refine lc_prod (fun u => ?_) ?_
  · rw [← isOpenQuotientMap_realCover_pr.continuous_comp_iff]
    refine ((h.2.1 (C.lift (1, u)).2).mul (h'.2.1 (C.lift (1, u)).2)).congr fun t => h.mul_eq h' ?_
    rw [semilocalCover_proj_lift]
    have := congrArg Prod.snd (semilocalCover_proj_lift (C := C) (1, u))
    exact Prod.ext rfl this
  · obtain ⟨J, a, b⟩ := h.2.2
    obtain ⟨J', a', b'⟩ := h'.2.2
    have : ∀ᶠ u in 𝓝 (1 : GS F S0 n), ∀ v, ∃ k : (C.fin v).K', k.1 = u v ∧ k ∈ J v ∧ k ∈ J' v :=
      eventually_all.2 fun v => ((show Continuous fun u : GS F S0 n => u v from continuous_apply v).tendsto' 1 1 rfl).eventually
        (p := fun g => ∃ k : (C.fin v).K', k.1 = g ∧ k ∈ J v ∧ k ∈ J' v)
        (ev_G (C.fin v) (p := fun k => k ∈ J v ∧ k ∈ J' v) (Eventually.and (a v) (a' v)))
    filter_upwards [this] with u hu x t
    choose k e1 e2 e3 using hu
    rw [← b k e2 (C.lift (x, t)), ← b' k e3 (C.lift (x, t))]
    refine h.mul_eq h' ?_
    rw [semilocalCover_proj_mul, semilocalCover_proj_lift, semilocalCover_proj_lift]
    exact Prod.ext (funext fun w => by simp [SemilocalMetaplecticCovers.pr]) (funext fun v => by simp [SemilocalMetaplecticCovers.pr, Mp.projSection, e1])
theorem ker_comm {z : AdelicMetaplecticGroup C M} (hz : prH C M z = 1) (x : AdelicMetaplecticGroup C M) : x * z = z * x := by
  refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) (Ghf_ext fun w => ?_)
  · rcases ((C.re w).ker (z.1.1 w)).1 (congrFun (congrArg (·.1.1) hz) w) with e | e
    · simp [e]
    · simp [e, (C.re w).central]
  · rcases ((C.fin w).ker (z.1.2 w)).1 (congrFun (congrArg (·.1.2) hz) w) with e | e
    · simp [e]
    · simp [e, (C.fin w).central]
  · rcases ker_F (z := z.2) (congrArg (·.2) hz) w with e | e
    · simp [e]
    · simp [e, (M w).central]
theorem GenFn.isSemilocalGenuine_restrict {f : AdelicMetaplecticGroup C M → ℂ} (h : GenFn C M f) (x : AdelicMetaplecticGroup C M) : IsSemilocalGenuine fun y => f (x * (y, 1)) := by
  refine ⟨fun z y hz => ?_, fun y => ?_, ?_⟩
  · have hz' : prH C M (z, 1) = 1 := Prod.ext hz rfl
    have := GenFn.gen h (z, 1) (x * (y, 1)) hz'
    rw [← mul_assoc, ← ker_comm hz', mul_assoc] at this
    simpa using this
  · refine (h.2.1 (x * ((1, y), 1))).congr fun t => ?_
    simp [mul_assoc]
  · obtain ⟨J0, J, a, -, -, c⟩ := h.2.2
    refine ⟨fun v => J0 v, fun v => (a v).mem_nhds (one_mem _), fun j hj y => ?_⟩
    have := congrFun (c ((1, fun v => (C.fin v).s (j v)), 1) rfl (fun v => ⟨_, hj v, rfl⟩)
      fun v => ⟨1, one_mem _, by simp⟩) (x * (y, 1))
    simpa [mul_assoc] using this
theorem isSemilocalGenuine_weil (Φ : C.S) (r) : IsSemilocalGenuine fun y => ωR C Φ y r := by
  refine ⟨fun z y hz => prod_odd_kernel_mul (g := fun w x => (C.re w).ω x (Φ.1 w) _)
    (g' := fun v x => ((C.fin v).ω x (Φ.2 v)).1 _) (fun w x => by simp [(C.re w).weilRep_central_eq_neg])
    (fun w x => by simp [(C.fin w).weilRep_central_eq_neg]) hz y, fun y => ?_,
    fun v => {k | (C.fin v).ω ((C.fin v).s k) (Φ.2 v) = Φ.2 v}, fun v => LA.ev_ω _ _, fun j hj y => ?_⟩
  · simp only [ωR]
    exact (continuous_finsetProd _ fun w _ => (ev_cont _).comp ((C.re w).ω_cont.comp
      ((continuous_apply w).prodMk continuous_const))).mul continuous_const
  · simp only [ωR, Prod.fst_mul, Prod.snd_mul, mul_one, Pi.mul_apply, LA.ω_mul]
    have : ∀ v, (C.fin v).ω ((C.fin v).s (j v)) (Φ.2 v) = Φ.2 v := hj
    simp [this]
theorem continuous_mul_lift_of_genuine {f g : AdelicMetaplecticGroup C M → ℂ} (h : GenFn C M f) (h' : GenFn C M g) :
    Continuous fun x => f (liftH C M x) * g (liftH C M x) := by
  refine lc_prod (fun u => ?_) ?_
  · obtain ⟨y, hy⟩ := exists_Ghf (M := M) u
    refine (continuous_mul_lift_of_semilocalGenuine (GenFn.isSemilocalGenuine_restrict h (1, y)) (GenFn.isSemilocalGenuine_restrict h' (1, y))).congr fun t => (GenFn.gen h).mul_eq (GenFn.gen h') ?_
    rw [metaplecticProjection_lift]
    exact Prod.ext (by simpa [prH] using semilocalCover_proj_lift t) (by simpa [prH] using hy)
  · obtain ⟨J, a, b⟩ := GenFn.exists_level_of_genuine h
    obtain ⟨J', a', b'⟩ := GenFn.exists_level_of_genuine h'
    filter_upwards [ev_glob 1 (a.inf a')] with u ⟨y, k, e1, _, e3, e4⟩ x t
    rw [← b k (e3.mono fun _ => inf_le_left) (liftH C M (x, t)), ← b' k (e3.mono fun _ => inf_le_right) (liftH C M (x, t))]
    refine (GenFn.gen h).mul_eq (GenFn.gen h') ?_
    rw [mul_one, one_mul] at e4
    rw [metaplecticProjection_mul, metaplecticProjection_lift, metaplecticProjection_lift, ← e4, ← e1]
    exact Prod.ext (by simp [prH, semilocalCover_proj_one]) rfl
theorem norm_cont {f : AdelicMetaplecticGroup C M → ℂ} (h : GenFn C M f) : Continuous fun x => ‖f (liftH C M x)‖ := by
  refine (continuous_mul_lift_of_genuine h h).norm.sqrt.congr fun x => ?_
  rw [norm_mul, Real.sqrt_mul_self (norm_nonneg _)]
theorem GenFn.bdd {f : AdelicMetaplecticGroup C M → ℂ} (h : GenFn C M f) {K : Set (GA F S0 n)} (hK : IsCompact K) :
    ∃ B, 0 ≤ B ∧ ∀ x, prH C M x ∈ K → ‖f x‖ ≤ B := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (norm_cont h).continuousOn
  refine ⟨|B|, abs_nonneg _, fun x hx => ?_⟩
  rw [(GenFn.gen h).norm_eq (metaplecticProjection_lift _).symm]
  exact (le_abs_self _).trans ((hB _ hx).trans (le_abs_self _))
theorem isCompact_adelicMaximalCompact : IsCompact (AdelicMaximalCompactSp S0 n : Set (GA F S0 n)) := by
  convert (((isCompact_univ_pi fun _ : InfinitePlace F => Kre_compact (n := n)).prod
    (isCompact_univ_pi fun v : S0 => isCompact_integralSp (n := n) (v := v.1))).prod (Kf_compact (S0 := S0) (n := n))) using 1
  ext g; simp [AdelicMaximalCompactSp, and_assoc]
end SymplecticTransfer.E4
