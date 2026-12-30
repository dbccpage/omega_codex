import Gln.Functoriality.SmallRank.AutomorphicForms.GenuineSections.DualWhittakerModels
import Gln.Functoriality.SmallRank.LFunctions.LocalSections.SphericalLine
import Gln.Functoriality.SmallRank.AutomorphicForms.GenuineSections.TorusLatticeDecay
import Gln.Functoriality.SmallRank.AutomorphicForms.GenuineSections.FinitenessAndBounds
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.E4
open AdelicSymplecticBasics GlobalWeilRepresentation AdelicThetaCover
section loc
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ} {v : Pl F} {χ : AddChar (Fv F v) Circle} {N : Mp n v χ}
  {P : Submodule ℂ (GL (Fin n) (Fv F v) → ℂ)} {f : N.G → GL (Fin n) (Fv F v) → ℂ}
def FixedLevelSections (N : Mp n v χ) (P : Submodule ℂ (GL (Fin n) (Fv F v) → ℂ)) (J : Subgroup N.K') :
    Submodule ℂ (N.G → GL (Fin n) (Fv F v) → ℂ) where
  carrier := {f | IsSec N P 0 f ∧ ∀ j ∈ J, ∀ x, f (x * N.s j) = f x}
  zero_mem' := ⟨IsSec.zero, fun _ _ _ => rfl⟩
  add_mem' a b := ⟨IsSec.add a.1 b.1, fun j h x => by simp [a.2 j h, b.2 j h]⟩
  smul_mem' c _ a := ⟨IsSec.smul a.1 c, fun j h x => by simp [a.2 j h]⟩
theorem finiteDimensional_fixedLevelSections (hP : IrrAdmFn P) {J : Subgroup N.K'} (hJ : IsOpen (J : Set N.K')) :
    FiniteDimensional ℂ (FixedLevelSections N P J) := by
  obtain ⟨T, -, hT⟩ := (isCompact_integralSp (n := n) (v := v)).elim_nhds_subcover
    (fun g => {g' | ∃ k : N.K', k.1 = g⁻¹ * g' ∧ k ∈ J}) fun g _ =>
      ((continuous_const_mul g⁻¹).tendsto' g 1 (inv_mul_cancel g)).eventually
        (p := fun g => ∃ k : N.K', k.1 = g ∧ k ∈ J) (ev_G N (p := (· ∈ J)) (hJ.mem_nhds (one_mem _)))
  have : ∀ r : N.G, ∃ V : Submodule ℂ _, FiniteDimensional ℂ V ∧ ∀ f ∈ FixedLevelSections N P J, f r ∈ V := fun r => by
    obtain ⟨V, a, b⟩ := hP.2.2.2.2 (⨅ f : FixedLevelSections N P J, stab (f.1 r)) (by
      refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
      filter_upwards [(continuous_siegelLevi₂.tendsto' 1 1 siegelLevi_one₂).eventually (ev_loc N r (p := (· ∈ J)) (hJ.mem_nhds (one_mem _))),
        integralGLSubgroup_open.mem_nhds (one_mem _)] with a ⟨k', k, e1, e2, e3, e4⟩ ha
      refine Subgroup.mem_iInf.2 fun f => mem_stab.2 ?_
      have h1 := sec_m f.2.1 a r
      have h2 := θf_m N a 1
      have h3 := LA.γ_ne N a
      rw [leviWeilFactor, norm_det_integralGLSubgroup ha] at h1
      rw [norm_det_integralGLSubgroup ha, θf_one, mul_one] at h2
      simp only [Real.one_rpow, Complex.ofReal_one, mul_one] at h1 h2
      rcases N.eq_or_eq_central_mul_of_proj_eq (x := N.mt a) (y := N.s k') (by rw [N.proj_auxMap_eq, N.projSection, e1]) with e | e
      · rw [e, e2, eq_comm, inv_eq_one] at h2
        rw [e, e4, f.2.2 k e3, h2, one_smul] at h1
        exact h1.symm
      · rw [e, finiteTheta_center_mul, e2, eq_comm, inv_eq_iff_eq_inv] at h2
        rw [e, mul_assoc, e4, f.2.1.2.1, f.2.2 k e3, h2] at h1
        simpa using h1.symm)
    exact ⟨V, a, fun f hf => b _ (hf.1.1 r) fun j hj => Subgroup.mem_iInf.1 hj ⟨f, hf⟩⟩
  choose V hV hV' using this
  refine FiniteDimensional.of_injective (LinearMap.pi fun g : T => LinearMap.codRestrict (V (N.lift g.1))
    ((LinearMap.proj (N.lift g.1)).comp (FixedLevelSections N P J).subtype) fun f => hV' _ _ f.2)
    ((injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext (funext fun x => ?_))
  obtain ⟨a, b, k, hk, e⟩ := iwasawa_Siegel (N.pr x)
  obtain ⟨g, hg, j, e', hj⟩ := Set.mem_iUnion₂.1 (hT hk)
  have h0 : f.1 (N.lift g) = 0 := congrArg Subtype.val (congrFun hf ⟨g, hg⟩)
  have h1 : f.1 (N.mt a * N.nt b * (N.lift g * N.s j)) = 0 := by rw [f.2.1.2.2.1, f.2.2 j hj, h0]; simp
  rcases N.eq_or_eq_central_mul_of_proj_eq (x := x) (y := N.mt a * N.nt b * (N.lift g * N.s j)) (by
    rw [LA.pr_mt_mul_nt_mul, map_mul, N.proj_lift₂, N.projSection, e', e]; simp) with h | h
  · rw [h, h1]; rfl
  · rw [h, f.2.1.2.1, h1]; simp
theorem fixedLevelSections_lagrange_expansion (hP : IrrAdmFn P) {J : Subgroup N.K'} (hJ : IsOpen (J : Set N.K')) :
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → FixedLevelSections N P J) (ξ : ι → N.G), ∀ σ ∈ FixedLevelSections N P J, ∀ η,
      σ η 1 = ∑ i, (e i).1 η 1 * σ (ξ i) 1 := by
  have := finiteDimensional_fixedLevelSections hP hJ
  let E : FixedLevelSections N P J →ₗ[ℂ] (N.G → ℂ) := ⟨⟨fun σ η => σ.1 η 1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range E)) := by
    rw [← LinearMap.coe_range, Submodule.span_eq]; infer_instance
  obtain ⟨m, t, c, h⟩ := exists_lagrange_dual_expansion E
  refine ⟨Σ j, (c j).support, inferInstance, fun i => c i.1 i.2 • t i.1, fun i => i.2, fun σ hσ η => ?_⟩
  refine (congrFun (h _ (Submodule.subset_span ⟨⟨σ, hσ⟩, rfl⟩)) η).trans ?_
  rw [Finset.sum_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, Finsupp.sum, Finset.sum_mul, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _
theorem sph_uniq (ho : OddUnram v χ) (hG : InGen n χ) (hS : InSupp n χ) (hI : ∀ 𝔣 : Fam n v, InJac 𝔣 χ ∧ InAdm 𝔣)
    (st : StSph N) (h : IrrAdmFn P) (hw : IsWhittakerSpace χ P) {W0 W} (h0 : W0 ∈ P) (s0 : IsNormalizedSphericalGL W0) (hW : W ∈ P)
    (hK : ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k W = W) : W = W 1 • W0 := by
  obtain ⟨𝔤, hU, z, hz⟩ := hS.2.1 P h ⟨W0, h0, fun e => by simpa [e] using s0.1, s0.2⟩
  obtain ⟨⟨Λ, hΛ⟩, hA⟩ := hI 𝔤
  obtain ⟨-, ξ, -, -, -, h4, -⟩ := (st ho).2 𝔤 hU hA
  have le := hG 𝔤 z P h hw hz
  obtain ⟨c, hc⟩ := LF.sph_line hΛ (h4 z) (le h0) s0
  obtain ⟨c', hc'⟩ := LF.sph_line hΛ (h4 z) (W := W + (1 - W 1) • W0) (le (P.add_mem hW (P.smul_mem _ h0)))
    ⟨by simp [s0.1], fun k hk => by rw [rightTranslate_add, rightTranslate_smul, hK k hk, s0.2 k hk]⟩
  have a := hc 1
  have b := hc' 1
  rw [s0.1] at a
  simp only [Pi.add_apply, Pi.smul_apply, s0.1, smul_eq_mul] at b
  have : c' = c := mul_right_cancel₀ (right_ne_zero_of_mul (a ▸ one_ne_zero)) (by rw [← a, ← b]; ring)
  funext x
  have := hc' x
  rw [‹c' = c›, ← hc x] at this
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
  linear_combination this
theorem sph_sec (ho : OddUnram v χ) (hG : InGen n χ) (hS : InSupp n χ) (hI : ∀ 𝔣 : Fam n v, InJac 𝔣 χ ∧ InAdm 𝔣)
    (st : StSph N) (h : IrrAdmFn P) (hw : IsWhittakerSpace χ P) (h0 : ∃ W ∈ P, IsNormalizedSphericalGL W) : ∃ f0 ∈ FixedLevelSections N P ⊤, IsNormalizedSphericalGL (f0 1) ∧
      ∀ σ ∈ FixedLevelSections N P ⊤, ∀ η, σ η 1 = f0 η 1 * σ 1 1 := by
  obtain ⟨W0, h0, s0⟩ := h0
  obtain ⟨f0, ⟨a, b, c⟩, -⟩ := (st ho).1 0 W0 s0.2
  refine ⟨f0, ⟨⟨fun x => ?_, a.2⟩, fun j _ x => c x j⟩, b ▸ s0, fun σ hσ η => ?_⟩
  · obtain ⟨p, q, k, hk, e⟩ := iwasawa_Siegel (N.pr x)
    have hk' : k ∈ N.K' := by rwa [(N.good ho).1]
    have h1 : f0 (N.mt p * N.nt q * (1 * N.s ⟨k, hk'⟩)) ∈ P := by
      rw [a.2.2.1, c, b]; exact P.smul_mem _ (h.1 _ _ h0)
    rcases N.eq_or_eq_central_mul_of_proj_eq (x := x) (y := N.mt p * N.nt q * (1 * N.s ⟨k, hk'⟩)) (by
      rw [LA.pr_mt_mul_nt_mul, one_mul, N.projSection, e]) with h | h
    · rwa [h]
    · rw [h, a.2.1]; exact P.neg_mem h1
  · have hK : ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k (σ 1) = σ 1 := fun k hk => by
      obtain ⟨j, e⟩ := exists_eq_of_mem_integralGL_of_oddUnramified N ho hk
      have := sec_m hσ.1 k 1
      rw [e, mul_one, ← one_mul (N.s j), hσ.2 j trivial, leviWeilFactor, (N.good ho).2.2.1 _ (norm_det_integralGLSubgroup hk),
        norm_det_integralGLSubgroup hk] at this
      simpa using this.symm
    have := ((st ho).1 0 (σ 1) hK).unique (y₁ := σ) (y₂ := σ 1 1 • f0)
      ⟨⟨fun _ => trivial, hσ.1.2⟩, rfl, fun x k => hσ.2 k trivial x⟩
      ⟨IsSec.smul a _, by rw [Pi.smul_apply, b, ← sph_uniq ho hG hS hI st h hw h0 s0 (hσ.1.1 1) hK],
        fun x k => by simp [c]⟩
    exact (congrFun (congrFun this η) 1).trans (mul_comm _ _)
end loc
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
  {l : LeviMeasureData F S0 n} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
open Classical in
def localCoverEmbedding (v : Pf F S0) (x : (M v).G) : Ghf M := ⟨(finitePlaceEmbeddingSp v ((M v).pr x), Pi.mulSingle v x), mem_Ghf.2 ⟨fun w => by
  by_cases h : w = v
  · subst h; simp [eval_finitePlaceEmbeddingSp_self]
  · simp [eval_finitePlaceEmbeddingSp_of_ne h, Pi.mulSingle_eq_of_ne h],
  (eventually_cofinite_ne v).mono fun w h => ⟨1, by simp [Pi.mulSingle_eq_of_ne h]⟩⟩⟩
@[simp] theorem localCoverEmbedding_self (v : Pf F S0) (x : (M v).G) : (localCoverEmbedding v x).1.2 v = x := by simp [localCoverEmbedding]
theorem localCoverEmbedding_of_ne {v w : Pf F S0} (h : w ≠ v) (x : (M v).G) : (localCoverEmbedding v x).1.2 w = 1 := by
  classical
  simp [localCoverEmbedding, Pi.mulSingle_eq_of_ne h]
theorem comp_mul (x y : Ghf M) (v) : (x * y).1.2 v = x.1.2 v * y.1.2 v := rfl
theorem comp_inv (x : Ghf M) (v) : (x⁻¹).1.2 v = (x.1.2 v)⁻¹ := rfl
theorem localCoverEmbedding_mul (v : Pf F S0) (x y : (M v).G) : localCoverEmbedding v (x * y) = localCoverEmbedding v x * localCoverEmbedding v y := Ghf_ext fun w => by
  by_cases h : w = v
  · subst h; simp [comp_mul]
  · simp [comp_mul, localCoverEmbedding_of_ne h]
theorem localCoverEmbedding_one (v : Pf F S0) : localCoverEmbedding (M := M) v 1 = 1 := Ghf_ext fun w => by simp [localCoverEmbedding]
theorem localCoverEmbedding_comm {v : Pf F S0} (x : (M v).G) {y : Ghf M} (h : y.1.2 v = 1) : localCoverEmbedding v x * y = y * localCoverEmbedding v x :=
  Ghf_ext fun w => by
    by_cases e : w = v
    · subst e; simp [comp_mul, h]
    · simp [comp_mul, localCoverEmbedding_of_ne e]
theorem fp_emb {v : Pf F S0} (x : (M v).G) (g : ∀ w, (M w).G → ℂ) (h : ∀ w, g w 1 = 1) :
    ∏ᶠ w, g w ((localCoverEmbedding v x).1.2 w) = g v x := by
  rw [finprod_eq_single _ v fun w e => by rw [localCoverEmbedding_of_ne e, h], localCoverEmbedding_self]
variable {𝒰 : PMs S0 n}
def localSection₃ (l : LeviMeasureData F S0 n) (f : AdelicMetaplecticGroup C M → ℂ) (v : Pf F S0) (X : AdelicMetaplecticGroup C M) (ξ : (M v).G) (a : GL (Fin n) (Fv F v.1)) : ℂ :=
  WL ψ l (Psi f ((1, localCoverEmbedding v ξ) * X)) (1, localToFiniteAdelicGL₂ v a)
theorem localSection_apply_one (v X ξ) : localSection₃ l f v X ξ 1 = Wh C M l f ((1, localCoverEmbedding v ξ) * X) := by
  rw [localSection₃, finitePlaceEmbeddingGL_one, sectionWhittakerValue_eq_leviWhittaker]; rfl
theorem localSection_mem_fixedLevelSections (hU : IsCompL ψ l ρ 𝒰) (h : Sec C M ρ false f) {J} (hJ : IsOpenLevelFamily J)
    (hf : ∀ k, MemLevelSubgroup J k → ∀ x, f (x * (1, k)) = f x) {v} {X : AdelicMetaplecticGroup C M} (hX : X.2.1.2 v = 1) :
    localSection₃ l f v X ∈ FixedLevelSections (M v) (𝒰 v) (J v) := by
  obtain ⟨h1, h2, h3, h4⟩ := sec_iff.1 h
  have g := GenFn.gen h1
  have sp : ∀ p q, ((1, localCoverEmbedding v (p * q)) * X : AdelicMetaplecticGroup C M) = (1, localCoverEmbedding v p) * ((1, localCoverEmbedding v q) * X) := fun p q => by
    simp [localCoverEmbedding_mul, ← mul_assoc]
  have lv : ∀ j ∈ J v, ∀ x, localSection₃ l f v X (x * (M v).s j) = localSection₃ l f v X x := fun j hj x => by
    funext a
    have : ((1, localCoverEmbedding v ((M v).s j)) * X : AdelicMetaplecticGroup C M) = X * (1, localCoverEmbedding v ((M v).s j)) :=
      Prod.ext (by simp) (localCoverEmbedding_comm _ hX)
    rw [localSection₃, sp, this, ← mul_assoc, ← Psi_rightTranslate, show rt ((1, localCoverEmbedding v ((M v).s j)) : AdelicMetaplecticGroup C M) f = f from
      funext (hf _ fun w => ?_), localSection₃]
    by_cases e : w = v
    · subst e; exact ⟨j, hj, localCoverEmbedding_self _ _⟩
    · exact ⟨1, one_mem _, by simp [localCoverEmbedding_of_ne e]⟩
  refine ⟨⟨fun ξ => ?_, fun ξ => funext fun a => ?_, fun a b ξ => funext fun c => ?_,
    (M v).open_of_le (hJ.1 v) lv⟩, lv⟩
  · obtain ⟨φ, a, e⟩ := mem_Aρ.1 (h4 ((1, localCoverEmbedding v ξ) * X))
    have := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ ℂ (localToFiniteAdelicGL₂ v))
      (hU.2.2 φ a (e ▸ Psi_finSmooth h1 h3 _) 1)
    rw [Submodule.map_span, e] at this
    refine Submodule.span_le.2 ?_ this
    rintro _ ⟨_, ⟨W, a, rfl⟩, rfl⟩
    have : LinearMap.funLeft ℂ ℂ (localToFiniteAdelicGL₂ v) (whittakerEulerProduct W) = (∏ᶠ (w) (_ : w ≠ v), W w 1) • W v := funext fun x => by
      rw [LinearMap.funLeft_apply, whittakerEulerProduct, ← mul_finprod_cond_ne v (finite_mulSupport_localFactors a.2 _), (finitePlaceEmbeddingGL_spec v x).1,
        Pi.smul_apply, smul_eq_mul, mul_comm]
      congr 1
      exact finprod_congr fun w => finprod_congr fun e => by rw [(finitePlaceEmbeddingGL_spec v x).2 w e]
    rw [this]; exact Submodule.smul_mem _ _ (a.1 v)
  · rw [localSection₃, sp, Psi_gen g (1, localCoverEmbedding v (M v).zz) _ (Prod.ext semilocalCover_proj_one (by simp [prH, localCoverEmbedding, Mp.metaplectic_pr_zz_eq_one])), leviWhittaker_smul, eF,
      fp_emb _ (fun _ => sg) fun _ => kernelSign_one]
    simp [sg, Mp.metaplectic_zz_ne_one, localSection₃]
  · have ad' (r) : ad r ((1, localToFiniteAdelicGL₂ v a) : AdelicGL F S0 (Fin n)) = (‖a.val.det‖ ^ r : ℝ) := by
      rw [ad_split, ← (fp_pow _ r).2, finprod_eq_single _ v fun w e => by
        rw [← det_map, (finitePlaceEmbeddingGL_spec v a).2 w e]; simp, ← det_map, (finitePlaceEmbeddingGL_spec v a).1]
      simp [semilocalAbs_one]
    rw [localSection₃, sp, Psi_P (a := (1, localToFiniteAdelicGL₂ v a)) (u := (1, finitePlaceEmbeddingSp v (nS b))) (g := (M v).γψ a.val.det) g h3
      (mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨fun _ => one_mem _, fun _ => one_mem _, embG_mem_unipotentRadicalSp (mem_siegelRadical_iff.2 ⟨_, rfl⟩)⟩) ?_ ?_,
      leviWhittaker_smul, leviWhittaker_rightTranslate, jv_eq_gamma_mul_norm_det_pow, ad']
    · simp [localSection₃, leviWeilFactor, finitePlaceEmbeddingGL_mul]
    · rw [mA_one_finite_eq]
      refine Prod.ext (by simp [prH, semilocalCover_proj_one]) (finiteAdelicSp_ext fun w => ?_)
      show spMap _ (finitePlaceEmbeddingSp v _) = spMap _ (mS _ * finitePlaceEmbeddingSp v _)
      rw [spMap_mul, spMap_siegelLevi]
      by_cases e : w = v
      · subst e; simp [spMap_mul, eval_finitePlaceEmbeddingSp_self, (finitePlaceEmbeddingGL_spec w a).1, Mp.proj_auxMap_eq, Mp.proj_unipotentLift]
      · simp [spMap_mul, eval_finitePlaceEmbeddingSp_of_ne e, (finitePlaceEmbeddingGL_spec v a).2 w e]
    · rw [Θ, ΘF, fp_emb _ (fun w => θf (M w)) fun _ => θf_one _, θf_m, ← mul_one ((M v).nt b), θf_n, θf_one, ad']
      simp [mul_inv_cancel_left₀ (LA.γ_ne _ a)]
end SymplecticTransfer.E4
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.E4
open AdelicSymplecticBasics GlobalWeilRepresentation AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
  {l : LeviMeasureData F S0 n} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
variable {𝒰 : PMs S0 n}
theorem split_T (hU : IsCompL ψ l ρ 𝒰) (h : Sec C M ρ false f) {J} (hJ : IsOpenLevelFamily J)
    (hf : ∀ k, MemLevelSubgroup J k → ∀ x, f (x * (1, k)) = f x) (T : Finset (Pf F S0)) :
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → LocalSectionTuple ψ M) (ξ : ι → Ghf M), (∀ i, ∀ v ∈ T, IsSec (M v) (𝒰 v) 0 (e i v)) ∧
      (∀ i, ∀ v ∉ T, (ξ i).1.2 v = 1) ∧ ∀ y (A Y : Ghf M), (∀ v ∉ T, A.1.2 v = 1) → (∀ v ∈ T, Y.1.2 v = 1) →
        Wh C M l f (y, A * Y) = ∑ i, (∏ v ∈ T, e i v (A.1.2 v) 1) * Wh C M l f (y, ξ i * Y) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨Unit, inferInstance, 0, 1, by simp, fun _ _ _ => rfl, fun y A Y hA _ => ?_⟩
    rw [show A = 1 from Ghf_ext fun v => hA v (by simp)]; simp
  | insert v T hv ih =>
    obtain ⟨ι, _, e, ξ, h1, h2, h3⟩ := ih
    obtain ⟨κ, _, e', ξ', h4⟩ := fixedLevelSections_lagrange_expansion (N := M v) (hU.1 v).1 (hJ.1 v)
    refine ⟨ι × κ, inferInstance, fun p => Function.update (e p.1) v (e' p.2).1,
      fun p => localCoverEmbedding v (ξ' p.2) * ξ p.1, fun p w hw => ?_, fun p w hw => ?_, fun y A Y hA hY => ?_⟩
    · by_cases a : w = v
      · subst a; simpa using (e' p.2).2.1
      · simpa [Function.update_of_ne a] using h1 p.1 w ((Finset.mem_insert.1 hw).resolve_left a)
    · rw [Finset.mem_insert, not_or] at hw
      rw [comp_mul, localCoverEmbedding_of_ne hw.1, h2 _ _ hw.2, one_mul]
    have ne : ∀ w ∈ T, w ≠ v := fun w a b => hv (b ▸ a)
    have hA' : ∀ w ∉ T, (A * (localCoverEmbedding v (A.1.2 v))⁻¹).1.2 w = 1 := fun w hw => by
      rw [comp_mul, comp_inv]
      by_cases a : w = v
      · subst a; simp
      · rw [localCoverEmbedding_of_ne a, hA w (by simp [a, hw])]; simp
    rw [show A * Y = A * (localCoverEmbedding v (A.1.2 v))⁻¹ * (localCoverEmbedding v (A.1.2 v) * Y) by group, h3 y _ _ hA' fun w hw => by
      rw [comp_mul, localCoverEmbedding_of_ne (ne w hw), hY w (by simp [hw]), one_mul], Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hX : ((y, ξ i * Y) : AdelicMetaplecticGroup C M).2.1.2 v = 1 := by
      rw [comp_mul, h2 i v hv, hY v (by simp), one_mul]
    have := h4 _ (localSection_mem_fixedLevelSections hU h hJ hf hX) (A.1.2 v)
    simp only [localSection_apply_one, Prod.mk_mul_mk, one_mul] at this
    rw [← mul_assoc (ξ i), ← localCoverEmbedding_comm _ (h2 i v hv), mul_assoc, this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [Finset.prod_insert hv, Function.update_self, mul_assoc (localCoverEmbedding v _), ← mul_assoc, mul_comm ((e' j).1 _ _) (∏ _ ∈ T, _)]
    congr 2
    refine Finset.prod_congr rfl fun w hw => ?_
    rw [Function.update_of_ne (ne w hw), comp_mul, comp_inv, localCoverEmbedding_of_ne (ne w hw)]; simp
theorem split_out (hU : IsCompL ψ l ρ 𝒰) (h : Sec C M ρ false f) {J} (hJ : IsOpenLevelFamily J)
    (hf : ∀ k, MemLevelSubgroup J k → ∀ x, f (x * (1, k)) = f x) {T : Finset (Pf F S0)} (hT : ∀ v ∉ T, J v = ⊤)
    {φ : ∀ v, (M v).G → ℂ} (h0 : ∀ v ∈ T, φ v 1 = 1)
    (hφ : ∀ v ∉ T, ∀ σ ∈ FixedLevelSections (M v) (𝒰 v) ⊤, ∀ η, σ η 1 = φ v η * σ 1 1) (y) {ξ : Ghf M}
    (hξ : ∀ v ∉ T, ξ.1.2 v = 1) (S : Finset (Pf F S0)) : ∀ Y : Ghf M, (∀ v ∈ T, Y.1.2 v = 1) →
      (∀ v ∉ S, ∃ k, Y.1.2 v = (M v).s k) →
      Wh C M l f (y, ξ * Y) = (∏ v ∈ S, φ v (Y.1.2 v)) * Wh C M l f (y, ξ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro Y h1 h2
    rw [Finset.prod_empty, one_mul, sectionWhittakerValue_eq_leviWhittaker, sectionWhittakerValue_eq_leviWhittaker, show ((y, ξ * Y) : AdelicMetaplecticGroup C M) = (y, ξ) * (1, Y) by simp, ← Psi_rightTranslate,
      show rt ((1, Y) : AdelicMetaplecticGroup C M) f = f from funext (hf _ fun v => ?_)]
    by_cases a : v ∈ T
    · exact ⟨1, one_mem _, by simp [h1 v a]⟩
    · obtain ⟨k, e⟩ := h2 v (by simp)
      exact ⟨k, by simp [hT v a], e⟩
  | insert v S hv ih =>
    intro Y h1 h2
    rw [Finset.prod_insert hv]
    by_cases a : v ∈ T
    · rw [h1 v a, h0 v a, one_mul]
      refine ih Y h1 fun w hw => ?_
      by_cases b : w = v
      · subst b; exact ⟨1, by simp [h1 w a]⟩
      · exact h2 w (by simp [b, hw])
    have c : ∀ w ≠ v, ((localCoverEmbedding v (Y.1.2 v))⁻¹ * Y).1.2 w = Y.1.2 w := fun w b => by
      rw [comp_mul, comp_inv, localCoverEmbedding_of_ne b]; simp
    have c' : ((localCoverEmbedding v (Y.1.2 v))⁻¹ * Y).1.2 v = 1 := by rw [comp_mul, comp_inv]; simp
    have hX : ((y, ξ * ((localCoverEmbedding v (Y.1.2 v))⁻¹ * Y)) : AdelicMetaplecticGroup C M).2.1.2 v = 1 := by
      rw [comp_mul, hξ v a, c', one_mul]
    have := hφ v a _ (hT v a ▸ localSection_mem_fixedLevelSections hU h hJ hf hX) (Y.1.2 v)
    simp only [localSection_apply_one, Prod.mk_mul_mk, one_mul, localCoverEmbedding_one] at this
    rw [← mul_assoc, localCoverEmbedding_comm _ (hξ v a), mul_assoc, mul_inv_cancel_left] at this
    rw [this, ih _ (fun w hw => by rw [c w fun b => a (b ▸ hw), h1 w hw]) fun w hw => ?_, mul_assoc]
    · congr 2
      exact Finset.prod_congr rfl fun w hw => by rw [c w fun b => hv (b ▸ hw)]
    · by_cases b : w = v
      · subst b; exact ⟨1, by rw [c', map_one]⟩
      · rw [c w b]; exact h2 w (by simp [b, hw])
theorem exists_part (x : Ghf M) (T : Finset (Pf F S0)) :
    ∃ A : Ghf M, (∀ v ∈ T, A.1.2 v = x.1.2 v) ∧ ∀ v ∉ T, A.1.2 v = 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, by simp, fun _ _ => rfl⟩
  | insert v T hv ih =>
    obtain ⟨A, a, b⟩ := ih
    refine ⟨localCoverEmbedding v (x.1.2 v) * A, fun w hw => ?_, fun w hw => ?_⟩
    · by_cases e : w = v
      · subst e; simp [comp_mul, b w hv]
      · rw [comp_mul, localCoverEmbedding_of_ne e, one_mul, a w ((Finset.mem_insert.1 hw).resolve_left e)]
    · rw [Finset.mem_insert, not_or] at hw
      rw [comp_mul, localCoverEmbedding_of_ne hw.1, b w hw.2, one_mul]
theorem sectionWhittakerValue_eq_sum_finprod (hU : IsCompL ψ l ρ 𝒰) (h : Sec C M ρ false f)
    (hs : ∀ᶠ v in cofinite, ∃ f0 ∈ FixedLevelSections (M v) (𝒰 v) ⊤, IsNormalizedSphericalGL (f0 1) ∧
      ∀ σ ∈ FixedLevelSections (M v) (𝒰 v) ⊤, ∀ η, σ η 1 = f0 η 1 * σ 1 1) :
    ∃ (k : ℕ) (fv : Fin k → LocalSectionTuple ψ M) (ξ : Fin k → Ghf M), (∀ i, LocSec ψ M 𝒰 false (fv i)) ∧
      ∀ x, Wh C M l f x = ∑ i, Wh C M l f (x.1, ξ i) * ∏ᶠ v, fv i v (x.2.1.2 v) 1 := by
  classical
  obtain ⟨J, hJ, hf⟩ := GenFn.exists_level_of_genuine h.1
  obtain ⟨T, hT⟩ := ae_T ((ae_good ψ).and (hJ.2.and hs))
  choose! f0 a1 a2 a3 using fun v hv => (hT v hv).2.2
  obtain ⟨ι, _, e, ξ, h1, h2, h3⟩ := split_T hU h hJ hf T
  let E := (Fintype.equivFin ι).symm
  refine ⟨_, fun i v => if v ∈ T then e (E i) v else f0 v, fun i => ξ (E i), fun i => ⟨fun v => ?_, ?_⟩, fun x => ?_⟩
  · by_cases a : v ∈ T
    · simpa [a] using h1 _ v a
    · simpa [a] using (a1 v a).1
  · filter_upwards [T.eventually_cofinite_notMem] with v a
    simp only [a, if_false]
    exact ⟨(hT v a).1, a2 v a, fun x k => (a1 v a).2 k trivial x⟩
  obtain ⟨A, b1, b2⟩ := exists_part x.2 T
  obtain ⟨S, hS⟩ := ae_T ((Ghf_ae x.2).and T.eventually_cofinite_notMem)
  have c1 : ∀ v ∈ T, (A⁻¹ * x.2).1.2 v = 1 := fun v a => by rw [comp_mul, comp_inv, b1 v a, inv_mul_cancel]
  have c2 : ∀ v ∉ T, (A⁻¹ * x.2).1.2 v = x.2.1.2 v := fun v a => by rw [comp_mul, comp_inv, b2 v a]; simp
  have := h3 x.1 A (A⁻¹ * x.2) b2 c1
  rw [mul_inv_cancel_left] at this
  rw [this, ← E.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [split_out hU h hJ hf (fun v a => (hT v a).2.1) (φ := fun v η => if v ∈ T then 1 else f0 v η 1)
    (fun v a => if_pos a) (fun v a σ b η => by rw [if_neg a]; exact a3 v a σ b η) x.1 (h2 _) S _ c1
    fun v a => by rw [c2 v (hS v a).2]; exact (hS v a).1, ← mul_assoc, mul_comm]
  congr 1
  have TS : T ⊆ S := fun v a => by_contra fun b => (hS v b).2 a
  rw [fp_eq S fun v a => ?_, Finset.prod_coe_sort S fun v => (if v ∈ T then e (E i) v else f0 v) (x.2.1.2 v) 1,
    ← Finset.inter_eq_right.2 TS, ← Finset.prod_ite_mem, Finset.inter_eq_right.2 TS, ← Finset.prod_mul_distrib]
  · refine Finset.prod_congr rfl fun v _ => ?_
    by_cases a : v ∈ T
    · simp [a, b1 v a]
    · simp only [a, if_false, one_mul, c2 v a]
  · obtain ⟨⟨k, b⟩, c⟩ := hS v a
    simp only [c, if_false]
    rw [b, ← one_mul ((M v).s k), (a1 v c).2 k trivial, (a2 v c).1]
theorem split (hn : 1 ≤ n) (I : InFourier ψ l) (I' : FlathUniquenessGL ψ l) (hρ : l.Cusp ρ) (hU : IsCompL ψ l ρ 𝒰)
    (hs : ∀ᶠ v in cofinite, ∃ f0 ∈ FixedLevelSections (M v) (𝒰 v) ⊤, IsNormalizedSphericalGL (f0 1) ∧
      ∀ σ ∈ FixedLevelSections (M v) (𝒰 v) ⊤, ∀ η, σ η 1 = f0 η 1 * σ 1 1) (h : Sec C M ρ false f) :
    ∃ (k : ℕ) (g : Fin k → AdelicMetaplecticGroup C M → ℂ), f = ∑ j, g j ∧ ∀ j, Sec C M ρ false (g j) ∧
      ∃ FR fv, SectionOccursIn ψ M C l ρ false FR ∧ LocSec ψ M 𝒰 false fv ∧ IsPureSection ψ M C l (g j) FR fv := by
  obtain ⟨k, fv, ξ, h1, h2⟩ := sectionWhittakerValue_eq_sum_finprod hU h hs
  have oc : ∀ i, SectionOccursIn ψ M C l ρ false fun y => Wh C M l f (y, ξ i) := fun i => ⟨f, h, ξ i, rfl⟩
  choose g a b using fun i => build hn I I' hρ hU (oc i) (h1 i)
  refine ⟨k, g, funext fun x => ?_, fun j => ⟨a j, _, _, oc j, h1 j, b j⟩⟩
  have key : ∀ {f : AdelicMetaplecticGroup C M → ℂ}, Sec C M ρ false f → ∀ c, Wh C M l f (mH C M c * x) =
      γH C M c * ad (rh n) c * WL ψ l (Psi f x) c := fun h c => by
    rw [sectionWhittakerValue_eq_leviWhittaker, Psi_leviLift_mul (GenFn.gen h.1) h.2.2.1, leviWhittaker_smul, leviWhittaker_rightTranslate, one_mul]
  have m := fun j => (sec_iff.1 (a j)).2.2.2 x
  have := eq_of_whittaker_eq hn I hρ ((sec_iff.1 h).2.2.2 x) (Submodule.sum_mem _ fun j (_ : j ∈ Finset.univ) => m j) fun c => by
    refine mul_left_cancel₀ (mul_ne_zero (γH_ne (C := C) (M := M) c) (ad_ne (rh n) c)) ?_
    rw [← key h, h2, whittaker_finset_sum _ fun j => Aρ_cont hn hρ (m j), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← key (a j), b j]
  rw [← Psi_one (GenFn.gen h.1), this, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => Psi_one (GenFn.gen (a j).1) x
end SymplecticTransfer.E4
end
end
section
noncomputable section
namespace SymplecticTransfer.E4
theorem tConvR' : SymplecticTransfer.TConvR := by
  intro F _ _ _ S0 n κ ψ m σ0 ℒ M C l ε hn P I _
  have : NeZero n := ⟨by omega⟩
  exact LatticeCoverIntegrals.conv_of P.1.meas P.1.bruhat I.bdd fun ρ du FR hρ h => ⟨sectionOccursIn_norm_le_leviWhittaker hn hρ h, fun ΦR => continuous_weil_mul_of_sectionOccursIn hn hρ h ΦR _⟩
end SymplecticTransfer.E4
end
end
section
open NumberField Filter
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics E4 E6
theorem globalSectionObligation_holds : GlobalSectionObligation := by
  intro F _ _ _ S0 n κ ψ m σ0 ℒ M C l ε hn P I hl _
  have key : ∀ ρ 𝒰, l.Cusp ρ → IsCompL ψ l ρ 𝒰 →
      (∀ FR fv, SectionOccursIn ψ M C l ρ false FR → LocSec ψ M 𝒰 false fv →
        ∃ f, Sec C M ρ false f ∧ IsPureSection ψ M C l f FR fv) ∧
      ∀ f, Sec C M ρ false f → ∃ (k : ℕ) (g : Fin k → AdelicMetaplecticGroup C M → ℂ), f = ∑ j, g j ∧ ∀ j, Sec C M ρ false (g j) ∧
        ∃ FR fv, SectionOccursIn ψ M C l ρ false FR ∧ LocSec ψ M 𝒰 false fv ∧ IsPureSection ψ M C l (g j) FR fv := fun ρ 𝒰 hρ hU =>
    ⟨fun FR fv => build hn I.four I.flath hρ hU, fun f => split hn I.four I.flath hρ hU (by
      filter_upwards [GlobalWeilRepresentation.ae_good ψ, hU.2.1] with v a b
      exact sph_sec a (I.loc v).2.2.1 (I.loc v).2.2.2.1 (fun 𝔣 => ⟨((P.2.2.1.2.2.2.2.2 v).2 𝔣).1,
        ((P.2.2.1.2.2.2.2.2 v).2 𝔣).2.1⟩) (hl v).1.2.1 (hU.1 v).1 (hU.1 v).2 b)⟩
  intro ρ 𝒰 du hρ hU
  cases du
  · exact key ρ 𝒰 hρ hU
  · have := key _ _ (star_cusp hρ) (isCompL_star hn hρ hU)
    simp only [SectionOccursIn, ← sec_star_iff hn] at this
    exact this
theorem tConvR : TConvR := E4.tConvR'
end SymplecticTransfer
end
end
