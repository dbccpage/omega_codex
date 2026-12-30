import Mathlib
import Gln.ForMathlib.Compatibility.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.BorelElements
section
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical
noncomputable section
namespace UniformisedCompactification
namespace UnitBalancingWeights

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

theorem mult_two (w : InfinitePlace F) : w.mult = 2 := by
  rw [mult, if_neg (not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w))]

theorem finrank_eq : Module.finrank ℚ F = 2 * Fintype.card (InfinitePlace F) := by
  rw [← sum_mult_eq]
  simp [mult_two, mul_comm, Finset.sum_const]

def ptOf (x : InfinitePlace F → ℝ) : mixedSpace F :=
  (fun w => x w.1, fun w => (x w.1 : ℂ))

theorem normAt_ptOf (x : InfinitePlace F → ℝ) (hx : ∀ w, 0 < x w) (w : InfinitePlace F) :
    normAtPlace w (ptOf x) = x w := by
  have hw := IsTotallyComplex.isComplex w
  rw [normAtPlace_apply_of_isComplex hw]
  simp [ptOf, abs_of_pos (hx w)]

theorem normAt_unit (u : (𝓞 F)ˣ) (y : mixedSpace F) (w : InfinitePlace F) :
    normAtPlace w (u • y) = w ((u : 𝓞 F) : F) * normAtPlace w y := by
  rw [unitSMul_smul, map_mul, normAtPlace_apply]

theorem unit_prod (u : (𝓞 F)ˣ) : ∏ w : InfinitePlace F, w ((u : 𝓞 F) : F) = 1 := by
  have h := norm_unit (K := F) u
  rw [mixedEmbedding.norm_apply] at h
  simp only [normAtPlace_apply, mult_two, Finset.prod_pow] at h
  exact (pow_eq_one_iff_of_nonneg (Finset.prod_nonneg fun w _ => apply_nonneg w _) two_ne_zero).mp h

theorem normAt_le_norm (w : InfinitePlace F) (y : mixedSpace F) : normAtPlace w y ≤ ‖y‖ := by
  classical
  rw [norm_eq_sup'_normAtPlace]
  exact Finset.le_sup' (fun w => normAtPlace w y) (Finset.mem_univ w)

theorem balance : ∃ B > 0, ∀ x : InfinitePlace F → ℝ, (∀ w, 0 < x w) →
    ∃ u : (𝓞 F)ˣ, ∀ w, w ((u : 𝓞 F) : F) * x w ≤
      B * (∏ w, x w) ^ ((Fintype.card (InfinitePlace F) : ℝ)⁻¹) := by
  obtain ⟨B, hB⟩ := (fundamentalCone.isBounded_normLeOne F).exists_norm_le
  refine ⟨max B 1, by positivity, fun x hx => ?_⟩
  set d := Fintype.card (InfinitePlace F) with hd
  have hd0 : d ≠ 0 := Fintype.card_ne_zero
  set N := ∏ w, x w with hN
  have hNp : 0 < N := Finset.prod_pos fun w _ => hx w
  set t := N ^ ((d : ℝ)⁻¹) with ht
  have htp : 0 < t := Real.rpow_pos_of_pos hNp _
  have htd : t ^ d = N := Real.rpow_inv_natCast_pow hNp.le hd0
  have hnorm : mixedEmbedding.norm (ptOf x) = N ^ 2 := by
    rw [mixedEmbedding.norm_apply]
    simp only [normAt_ptOf x hx, mult_two, Finset.prod_pow, hN]
  obtain ⟨u, hu⟩ := fundamentalCone.exists_unit_smul_mem (x := ptOf x)
    (by rw [hnorm]; positivity)
  refine ⟨u, fun w => ?_⟩
  have hy : t⁻¹ • (u • ptOf x) ∈ fundamentalCone F :=
    fundamentalCone.smul_mem_of_mem hu (inv_ne_zero htp.ne')
  have hn1 : mixedEmbedding.norm (t⁻¹ • (u • ptOf x)) = 1 := by
    rw [mixedEmbedding.norm_smul, norm_unit_smul, hnorm, finrank_eq,
      abs_of_pos (inv_pos.mpr htp), ← hd, pow_mul', ← htd, inv_pow, inv_pow]
    field_simp
  have hmem : t⁻¹ • (u • ptOf x) ∈ fundamentalCone.normLeOne F :=
    fundamentalCone.mem_normLeOne.mpr ⟨hy, hn1.le⟩
  have h1 := (normAt_le_norm w _).trans (hB _ hmem)
  rw [normAtPlace_smul, normAt_unit, normAt_ptOf x hx, abs_of_pos (inv_pos.mpr htp)] at h1
  have h2 : w ((u : 𝓞 F) : F) * x w ≤ B * t := by
    rw [inv_mul_le_iff₀ htp] at h1
    linarith
  calc _ ≤ B * t := h2
    _ ≤ max B 1 * t := by gcongr; exact le_max_left _ _

end UnitBalancingWeights
end UniformisedCompactification
end
end
section
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical
noncomputable section
namespace UniformisedCompactification
namespace UnitBalancingWeights

variable (F : Type) [Field F] [NumberField F]

abbrev SixfoldMixedSpace : Type := Fin 6 → mixedSpace F

def bas : Module.Basis (Σ _ : Fin 6, Module.Free.ChooseBasisIndex ℤ (𝓞 F)) ℝ (SixfoldMixedSpace F) :=
  Pi.basis fun _ => latticeBasis F

abbrev lat : Submodule ℤ (SixfoldMixedSpace F) := Submodule.span ℤ (Set.range (bas F))

theorem lat_rank : Module.finrank ℤ (lat F) = 6 * Module.finrank ℚ F := by
  rw [ZLattice.rank ℝ (lat F), Module.finrank_pi_fintype]
  simp only [mixedEmbedding.finrank, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

variable {F}

theorem single_mem (j : Fin 6) {y : mixedSpace F}
    (hy : y ∈ Submodule.span ℤ (Set.range (latticeBasis F))) :
    (Pi.single j y : SixfoldMixedSpace F) ∈ lat F := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine Submodule.subset_span ⟨⟨j, i⟩, ?_⟩
    simp [bas, Pi.basis_apply]
  | zero => simp
  | add a b _ _ ha hb => rw [Pi.single_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [Pi.single_smul]; exact Submodule.smul_mem _ c ha

def mixedEmbeddingSix (v : Fin 6 → 𝓞 F) : SixfoldMixedSpace F := fun j => mixedEmbedding F (v j : F)

theorem mixedEmbeddingSix_mem (v : Fin 6 → 𝓞 F) : mixedEmbeddingSix v ∈ lat F := by
  have e : mixedEmbeddingSix v = ∑ j, (Pi.single j (mixedEmbeddingSix v j) : SixfoldMixedSpace F) := (Finset.univ_sum_single _).symm
  rw [e]
  refine Submodule.sum_mem _ fun j _ => single_mem j ?_
  rw [mem_span_latticeBasis]
  exact ⟨v j, rfl⟩

theorem mixedEmbeddingSix_injective : Function.Injective (mixedEmbeddingSix (F := F)) := fun a b h => by
  funext j
  have := congrFun h j
  exact RingOfIntegers.ext (mixedEmbedding_injective F this)

theorem lat_sum (r : ℝ) (hr : r < -(6 * Module.finrank ℚ F : ℝ)) :
    Summable fun v : Fin 6 → 𝓞 F => ‖mixedEmbeddingSix v‖ ^ r := by
  have hr' : r < -(Module.finrank ℤ (lat F) : ℝ) := by rw [lat_rank]; push_cast; exact hr
  have h : Summable fun z : lat F => ‖z‖ ^ r := ZLattice.summable_norm_rpow (lat F) r hr'
  have hi : Function.Injective (fun v : Fin 6 → 𝓞 F => (⟨mixedEmbeddingSix v, mixedEmbeddingSix_mem v⟩ : lat F)) :=
    fun a b e => mixedEmbeddingSix_injective (congrArg Subtype.val e)
  have h2 := h.comp_injective hi
  refine h2.congr fun v => ?_
  simp only [Function.comp_apply, Submodule.coe_norm]

end UnitBalancingWeights
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace MonodromyMajorant
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def IsUniM (T : Matrix RankFourIndex RankFourIndex F) : Prop := (T.map (cmConj F))ᵀ * Sfm F * T = Sfm F

theorem int_small (x : 𝓞 F) (h : ∀ w : InfinitePlace F, w (x : F) < 1) : x = 0 := by
  by_contra hx
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  have := NumberField.InfinitePlace.one_le_of_lt_one (w := w) hx (fun z _ => h z)
  exact absurd (h w) (not_lt.mpr this)

def SchwarzMatrixBall (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (Zf : ℂ → Frame₃ F) (c : ℝ) (T : Matrix RankFourIndex RankFourIndex F), IsUniM T → IsArc Zf c T →
    ∀ u : ℂ, c + 1 ≤ u.im → ∀ w : InfinitePlace F,
      ‖w.embedding (trace T) - 4‖ ≤ 8 + (C₁ / (u.im - c)) ^ 2 ∧
      (trace T = 4 → ∀ v : RankFourIndex → ℂ,
        majorantNormSq₂ (Zf u w) ((T - 1).map w.embedding *ᵥ v) ≤ (C₁ / (u.im - c)) ^ 2 * majorantNormSq₂ (Zf u w) v)

def PTrInt (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Λ : Submodule (𝓞 F) (RankFourIndex → F)) (M : Matrix RankFourIndex RankFourIndex F), Λ.FG →
    Submodule.span F (Λ : Set (RankFourIndex → F)) = ⊤ → (∀ v ∈ Λ, M *ᵥ v ∈ Λ) → IsIntegral ℤ (trace M)

def MonodromyLogSquareZero (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Zf : ℂ → Frame₃ F) (c : ℝ) (T : Matrix RankFourIndex RankFourIndex F), IsUniM T → IsArc Zf c T → ∀ C₁ : ℝ,
    (∀ u : ℂ, c + 1 ≤ u.im → ∀ (w : InfinitePlace F) (v : RankFourIndex → ℂ),
      majorantNormSq₂ (Zf u w) ((T - 1).map w.embedding *ᵥ v) ≤ (C₁ / (u.im - c)) ^ 2 * majorantNormSq₂ (Zf u w) v) →
    (T - 1) * (T - 1) = 0

def UnipotentMonodromyPositive (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Zf : ℂ → Frame₃ F) (c : ℝ) (T : Matrix RankFourIndex RankFourIndex F), IsUniM T → IsArc Zf c T → T ≠ 1 →
    (T - 1) * (T - 1) = 0 → ∀ s : ℂ, 0 ≤ s.im → ∀ Z, IsNeg Z → IsNeg (complexFrameAction₂ (unipotentAtPlaces (T - 1) s) Z)

def TrivialMonodromyLimitFrame (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Zf : ℂ → Frame₃ F) (c : ℝ), IsArc Zf c 1 → ∃ (Z₀ : Frame₃ F) (h : ℂ → PlacewiseMatrixTwo F), IsNeg Z₀ ∧
    (∀ u, detProd (h u) ≠ 0) ∧ Tendsto (fun u => changeFrame₃ (Zf u) (h u)) (Filter.comap Complex.im atTop) (𝓝 Z₀)

theorem tr_four (hI : PTrInt F) {Γ : Subgroup (GL RankFourIndex F)} {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {n : ℕ}
    (hA : Arith Γ Λ n) (γ : Γ) (hsm : ∀ w : InfinitePlace F, ‖w.embedding (trace γ.1.val) - 4‖ < n) :
    trace γ.1.val = 4 := by
  have hn : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hA.ten; omega)
  set M : Matrix RankFourIndex RankFourIndex F := (n : F)⁻¹ • (γ.1.val - 1) with hM
  have hmap : ∀ v ∈ Λ, M *ᵥ v ∈ Λ := by
    intro v hv
    obtain ⟨v', hv', he⟩ := hA.lev γ.1 γ.2 v hv
    have : M *ᵥ v = v' := by
      rw [hM, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, he,
        ← Nat.cast_smul_eq_nsmul F, inv_smul_smul₀ hn]
    rw [this]; exact hv'
  have hint := hI Λ M hA.fg hA.span hmap
  have htr : trace M = (n : F)⁻¹ * (trace γ.1.val - 4) := by
    rw [hM, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one]
    simp
  let x : 𝓞 F := ⟨trace M, (mem_integralClosure_iff ℤ F).mpr hint⟩
  have hx : x = 0 := by
    apply int_small
    intro w
    rw [← NumberField.InfinitePlace.norm_embedding_eq]
    show ‖w.embedding (trace M)‖ < 1
    rw [htr, map_mul, map_inv₀, map_natCast, norm_mul, norm_inv, Complex.norm_natCast]
    have hnpos : (0 : ℝ) < n := by have := hA.ten; exact_mod_cast (show 0 < n by omega)
    rw [inv_mul_lt_iff₀ hnpos, mul_one, map_sub, map_ofNat]
    exact hsm w
  have h0 : trace M = 0 := by
    have := congrArg (fun y : 𝓞 F => (y : F)) hx
    simpa [x] using this
  rw [htr] at h0
  have := (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hn)
  exact sub_eq_zero.mp this

theorem discMonodromy_of_trace_integral (hS : SchwarzMatrixBall F) (hI : PTrInt F) (hN : MonodromyLogSquareZero F) (hP : UnipotentMonodromyPositive F) (hT : TrivialMonodromyLimitFrame F) : DiscMonodromyDichotomy₂ F := by
  obtain ⟨C₁, hC₁, hS⟩ := hS
  refine ⟨C₁, hC₁, fun Γ Λ n hA Zf c γ harc => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · have h1' : γ.1.val = 1 := by rw [h1]; rfl
    rw [h1'] at harc
    exact hT Zf c harc
  · have hU : IsUniM γ.1.val := hA.uni γ.1 γ.2
    have hne : γ.1.val ≠ 1 := by
      intro h; apply h1; apply Subtype.ext; exact Units.ext h
    set u : ℂ := ((c + 1 + C₁ : ℝ) : ℂ) * Complex.I with hu
    have huim : u.im = c + 1 + C₁ := by simp [hu]
    have hsm : ∀ w : InfinitePlace F, ‖w.embedding (trace γ.1.val) - 4‖ < n := by
      intro w
      have h := (hS Zf c _ hU harc u (by rw [huim]; linarith) w).1
      have hr : (C₁ / (u.im - c)) ^ 2 < 1 := by
        rw [huim, show c + 1 + C₁ - c = 1 + C₁ by ring]
        have : C₁ / (1 + C₁) < 1 := by rw [div_lt_one (by linarith)]; linarith
        have h0 : 0 ≤ C₁ / (1 + C₁) := div_nonneg hC₁.le (by linarith)
        nlinarith
      have hn : (10 : ℝ) ≤ n := by exact_mod_cast hA.ten
      linarith
    have htr := tr_four hI hA γ hsm
    have hb := fun u hu w v => (hS Zf c _ hU harc u hu w).2 htr v
    have hnil := hN Zf c _ hU harc C₁ hb
    exact ⟨⟨sub_ne_zero.mpr hne, hnil, hP Zf c _ hU harc hne hnil⟩, hb⟩

end MonodromyMajorant
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology Polynomial
noncomputable section
namespace UniformisedCompactification
namespace MonodromyMajorant
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem aeval_mulVec_eig {K : Type} [Field K] (A : Matrix RankFourIndex RankFourIndex K) (v : RankFourIndex → K) (μ : K)
    (h : A *ᵥ v = μ • v) (q : ℤ[X]) : aeval A q *ᵥ v = aeval μ q • v := by
  induction q using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [Matrix.add_mulVec, hp, hq, add_smul]
  | monomial k a ih =>
    have e : (C a * X ^ (k + 1) : ℤ[X]) = (C a * X ^ k) * X := by ring
    rw [e, map_mul (aeval A) (C a * X ^ k) X, map_mul (aeval μ) (C a * X ^ k) X, aeval_X, aeval_X,
      ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, mul_comm]

omit [NumberField F] [IsCMField F] in
theorem aeval_restrict (Λ : Submodule ℤ (RankFourIndex → F)) (M : Matrix RankFourIndex RankFourIndex F) (hM : ∀ v ∈ Λ, M *ᵥ v ∈ Λ)
    (q : ℤ[X]) (v : Λ) :
    ((aeval (((M.mulVecLin.restrictScalars ℤ).restrict hM : Λ →ₗ[ℤ] Λ)) q v : Λ) : RankFourIndex → F) =
      aeval M q *ᵥ (v : RankFourIndex → F) := by
  induction q using Polynomial.induction_on generalizing v with
  | C a => ext i; simp [zsmul_eq_mul]
  | add p q hp hq => simp [Matrix.add_mulVec, hp, hq]
  | monomial k a ih =>
    have e : (C a * X ^ (k + 1) : ℤ[X]) = (C a * X ^ k) * X := by ring
    rw [e, map_mul (aeval _) (C a * X ^ k) X, map_mul (aeval M) (C a * X ^ k) X, aeval_X, aeval_X,
      Module.End.mul_apply, ih, ← Matrix.mulVec_mulVec]
    rfl

theorem trInt (F : Type) [Field F] [NumberField F] [IsCMField F] : PTrInt F := by
  intro Λ M hfg hspan hmap
  set Λz : Submodule ℤ (RankFourIndex → F) := Λ.restrictScalars ℤ
  have hfz : Λz.FG := Submodule.FG.restrictScalars hfg
  have : Module.Finite ℤ Λz := Module.Finite.iff_fg.mpr hfz
  have hmz : ∀ v ∈ Λz, M *ᵥ v ∈ Λz := hmap
  obtain ⟨p, hpm, hp⟩ := LinearMap.exists_monic_and_aeval_eq_zero ℤ
    (((M.mulVecLin.restrictScalars ℤ).restrict hmz : Λz →ₗ[ℤ] Λz))
  have hzero : aeval M p = 0 := by
    have hker : Submodule.span F (Λ : Set (RankFourIndex → F)) ≤ LinearMap.ker (aeval M p).mulVecLin := by
      rw [Submodule.span_le]
      intro v hv
      have := aeval_restrict Λz M hmz p ⟨v, hv⟩
      rw [hp] at this
      simp only [LinearMap.zero_apply, ZeroMemClass.coe_zero] at this
      simp [← this]
    rw [hspan, top_le_iff, LinearMap.ker_eq_top] at hker
    ext i j
    have := congrArg (fun f : (RankFourIndex → F) →ₗ[F] (RankFourIndex → F) => f (Pi.single j 1) i) hker
    simpa [Matrix.mulVec_single_one] using this
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  set φ : F →+* ℂ := w.embedding
  set M' := M.map φ
  have hzero' : aeval M' p = 0 := by
    have := Polynomial.aeval_algHom_apply (RingHom.toIntAlgHom (RingHom.mapMatrix φ (m := RankFourIndex))) M p
    simp only [RingHom.toIntAlgHom_coe] at this
    rw [hzero, map_zero] at this
    exact this
  have heig : ∀ μ ∈ M'.charpoly.roots, IsIntegral ℤ μ := by
    intro μ hμ
    have hr := (Polynomial.mem_roots (Matrix.charpoly_monic M').ne_zero).mp hμ
    rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hr
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hr
    have hMv : M' *ᵥ v = μ • v := by
      rw [Matrix.sub_mulVec, sub_eq_zero] at hv
      rw [← hv]; simp [Matrix.scalar_apply]
    have := aeval_mulVec_eig M' v μ hMv p
    rw [hzero', Matrix.zero_mulVec] at this
    have hμp : aeval μ p = 0 := by
      by_contra hne
      exact hv0 (smul_eq_zero.mp this.symm |>.resolve_left hne)
    exact ⟨p, hpm, by rwa [← Polynomial.aeval_def]⟩
  have htr : IsIntegral ℤ (M'.trace) := by
    rw [Matrix.trace_eq_sum_roots_charpoly]
    exact IsIntegral.multiset_sum heig
  have hmap' : M'.trace = φ M.trace := by simp [M', Matrix.trace]
  rw [hmap'] at htr
  exact (isIntegral_algHom_iff (RingHom.toIntAlgHom φ) φ.injective).mp htr

end MonodromyMajorant
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace MonodromyMajorant
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def MonodromySignSemidefinite (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Zf : ℂ → Frame₃ F) (c : ℝ) (T : Matrix RankFourIndex RankFourIndex F), IsUniM T → IsArc Zf c T → T ≠ 1 →
    (T - 1) * (T - 1) = 0 → ∀ w : InfinitePlace F,
      ((-Complex.I) • (Sfm ℂ * (T - 1).map w.embedding)).PosSemidef

omit [NumberField F] in
theorem splitForm_map_embedding₂ (w : InfinitePlace F) : (Sfm F).map w.embedding = Sfm ℂ := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Sfm, Matrix.one_apply]

theorem uni_map {T : Matrix RankFourIndex RankFourIndex F} (hT : IsUniM T) (w : InfinitePlace F) :
    (T.map w.embedding)ᴴ * Sfm ℂ * T.map w.embedding = Sfm ℂ := by
  have h := congrArg (fun X => X.map w.embedding) hT
  simp only [Matrix.map_mul, splitForm_map_embedding₂] at h
  convert h using 3
  ext i j
  simp [Matrix.conjTranspose_apply, cmConj, IsCMField.complexEmbedding_complexConj]

theorem neg_step (S E : Matrix RankFourIndex RankFourIndex ℂ) (Z : Matrix RankFourIndex (Fin 2) ℂ) (hU : (1 + E)ᴴ * S * (1 + E) = S) (hsq : E * E = 0) (s : ℂ)
    (hs : 0 ≤ s.im) (hZ : (-(Zᴴ * S * Z)).PosDef)
    (hB : ((-Complex.I) • (S * E)).PosSemidef) :
    (-(((1 + s • E) * Z)ᴴ * S * ((1 + s • E) * Z))).PosDef := by
  have h1 : Eᴴ * S + S * E + Eᴴ * S * E = 0 := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one] at hU
    have e : Eᴴ * S + S * E + Eᴴ * S * E = (1 + Eᴴ) * S * (1 + E) - S := by noncomm_ring
    rw [e, hU, sub_self]
  have h2 : Eᴴ * S * E = 0 := by
    have e : Eᴴ * S * E = (Eᴴ * S + S * E + Eᴴ * S * E) * E - S * (E * E) - Eᴴ * S * (E * E) := by
      noncomm_ring
    rw [e, h1, hsq]; simp
  have h3 : Eᴴ * S = -(S * E) := by
    have e : Eᴴ * S = (Eᴴ * S + S * E + Eᴴ * S * E) - S * E - Eᴴ * S * E := by abel
    rw [e, h1, h2]; abel
  have h4 : S * E * E = 0 := by rw [Matrix.mul_assoc, hsq, Matrix.mul_zero]
  have inner : (1 + star s • Eᴴ) * S * (1 + s • E) = S + (s - star s) • (S * E) := by
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, h3, neg_mul, h4,
      neg_zero, smul_zero, add_zero, smul_neg]
    rw [sub_smul]; abel
  have hc : ((1 + s • E) * Z)ᴴ * S * ((1 + s • E) * Z) = Zᴴ * ((1 + star s • Eᴴ) * S * (1 + s • E)) * Z := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, Matrix.mul_assoc]
  have hsc : s - star s = -(((2 * s.im : ℝ) : ℂ) * (-Complex.I)) := by
    apply Complex.ext <;> simp <;> ring
  have hfin : -(Zᴴ * (S + (s - star s) • (S * E)) * Z) =
      -(Zᴴ * S * Z) + ((2 * s.im : ℝ) : ℂ) • (Zᴴ * ((-Complex.I) • (S * E)) * Z) := by
    have ea : Zᴴ * (S + (s - star s) • (S * E)) * Z = Zᴴ * S * Z + (s - star s) • (Zᴴ * (S * E) * Z) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    have eb : Zᴴ * ((-Complex.I) • (S * E)) * Z = (-Complex.I) • (Zᴴ * (S * E) * Z) := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [ea, eb, smul_smul, neg_add, ← neg_smul]
    congr 2
    rw [hsc, neg_neg]
  rw [hc, inner, hfin]
  refine hZ.add_posSemidef ((hB.conjTranspose_mul_mul_same Z).smul ?_)
  exact_mod_cast (by positivity : (0 : ℝ) ≤ 2 * s.im)

theorem pos_of_sign (hB : MonodromySignSemidefinite F) : UnipotentMonodromyPositive F := by
  intro Zf c T hU harc hne hnil s hs Z hZ w
  have hT' : T.map w.embedding = 1 + (T - 1).map w.embedding := by
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hU' := uni_map hU w
  rw [hT'] at hU'
  have hsq : (T - 1).map w.embedding * (T - 1).map w.embedding = 0 := by
    rw [← Matrix.map_mul, hnil]; simp
  exact neg_step (Sfm ℂ) _ (Z w) hU' hsq s hs (hZ w) (hB Zf c T hU harc hne hnil w)

end MonodromyMajorant

open MonodromyMajorant in
theorem MonodromyMajorant.discMonodromy_of_schwarzMatrixBall (F : Type) [Field F] [NumberField F] [IsCMField F] (hS : SchwarzMatrixBall F) (hN : MonodromyLogSquareZero F)
    (hB : MonodromySignSemidefinite F) (hT : TrivialMonodromyLimitFrame F) : DiscMonodromyDichotomy₂ F :=
  discMonodromy_of_trace_integral hS (trInt F) hN (pos_of_sign hB) hT

end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace MonodromyMajorant

theorem splitForm_mul_self₃ : Sfm ℂ * Sfm ℂ = 1 := by
  simp [Sfm, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]

theorem hermitian_splitForm_conjTranspose_eq : (Sfm ℂ)ᴴ = Sfm ℂ := by
  simp [Sfm, Matrix.fromBlocks_conjTranspose]

theorem hermitian_majorantMatrix_conjTranspose₂ (z : Matrix RankFourIndex (Fin 2) ℂ) : (majorantMatrix₂ z)ᴴ = majorantMatrix₂ z := by
  have hG : (zᴴ * Sfm ℂ * z)ᴴ = zᴴ * Sfm ℂ * z := by
    simp [Matrix.conjTranspose_mul, hermitian_splitForm_conjTranspose_eq, Matrix.mul_assoc]
  simp [majorantMatrix₂, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hermitian_splitForm_conjTranspose_eq,
    Matrix.conjTranspose_nonsing_inv, Matrix.mul_assoc]

theorem sig_sq (z : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) :
    Sfm ℂ * majorantMatrix₂ z * (Sfm ℂ * majorantMatrix₂ z) = 1 := by
  set S := Sfm ℂ
  set G := zᴴ * S * z with hGdef
  have hdet : IsUnit G.det := by
    have h := hz.det_pos
    rw [Matrix.det_neg] at h
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    rw [h0, mul_zero] at h
    exact lt_irrefl _ h
  have hG : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hdet
  set K := z * G⁻¹ * zᴴ * S with hK
  have hKK : K * K = K := by
    have : K * K = z * (G⁻¹ * G) * G⁻¹ * zᴴ * S := by simp only [hK, hGdef, Matrix.mul_assoc]
    rw [this, hG, Matrix.mul_one]
  have hsig : S * majorantMatrix₂ z = 1 - (K + K) := by
    have h2 : S * (S * z * G⁻¹ * zᴴ * S) = K := by
      simp only [hK, ← Matrix.mul_assoc, splitForm_mul_self₃, S, Matrix.one_mul]
    rw [majorantMatrix₂, Matrix.mul_sub, Matrix.mul_smul, ← hGdef, h2, splitForm_mul_self₃, two_smul]
  rw [hsig]
  have e : (1 - (K + K)) * (1 - (K + K)) = 1 + 4 • (K * K - K) := by noncomm_ring
  rw [e, hKK, sub_self, smul_zero, add_zero]


def negativePlaneReflection₂ (z : Matrix RankFourIndex (Fin 2) ℂ) : Matrix RankFourIndex RankFourIndex ℂ := Sfm ℂ * majorantMatrix₂ z
def twiceOffDiagonalPart₂ (z : Matrix RankFourIndex (Fin 2) ℂ) (X : Matrix RankFourIndex RankFourIndex ℂ) : Matrix RankFourIndex RankFourIndex ℂ := X - negativePlaneReflection₂ z * X * negativePlaneReflection₂ z
def frb (z : Matrix RankFourIndex (Fin 2) ℂ) (Y : Matrix RankFourIndex RankFourIndex ℂ) : ℂ := trace ((majorantMatrix₂ z)⁻¹ * Yᴴ * majorantMatrix₂ z * Y)

section
variable (z : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef)
include hz

theorem psp : majorantMatrix₂ z * Sfm ℂ * majorantMatrix₂ z = Sfm ℂ := by
  have h := sig_sq z hz
  have : majorantMatrix₂ z * Sfm ℂ * majorantMatrix₂ z = Sfm ℂ * (Sfm ℂ * majorantMatrix₂ z * (Sfm ℂ * majorantMatrix₂ z)) := by
    simp only [← Matrix.mul_assoc, splitForm_mul_self₃, Matrix.one_mul]
  rw [this, h, Matrix.mul_one]

theorem majorantMatrix_inv₂ : (majorantMatrix₂ z)⁻¹ = Sfm ℂ * majorantMatrix₂ z * Sfm ℂ := by
  apply Matrix.inv_eq_left_inv
  have h := sig_sq z hz
  simpa only [Matrix.mul_assoc] using h

theorem frobeniusForm_twiceOffDiagonalPart₂ (X : Matrix RankFourIndex RankFourIndex ℂ) (hX : Xᴴ * Sfm ℂ * X = Sfm ℂ) :
    frb z (twiceOffDiagonalPart₂ z X) = 2 * trace ((majorantMatrix₂ z)⁻¹ * Xᴴ * majorantMatrix₂ z * X) - 8 := by
  unfold frb twiceOffDiagonalPart₂ negativePlaneReflection₂
  rw [majorantMatrix_inv₂ z hz]
  set S := Sfm ℂ
  set P := majorantMatrix₂ z
  have hpsp : P * S * P = S := psp z hz
  have hprojSandwichMul : ∀ W : Matrix RankFourIndex RankFourIndex ℂ, P * (S * (P * W)) = S * W := fun W => by
    simp only [← Matrix.mul_assoc, hpsp]
  have hprojSandwich : P * (S * P) = S := by rw [← Matrix.mul_assoc, hpsp]
  have rU : ∀ W : Matrix RankFourIndex RankFourIndex ℂ, Xᴴ * (S * (X * W)) = S * W := fun W => by
    simp only [← Matrix.mul_assoc, hX]
  have rSS : ∀ W : Matrix RankFourIndex RankFourIndex ℂ, S * (S * W) = W := fun W => by
    rw [← Matrix.mul_assoc, splitForm_mul_self₃, Matrix.one_mul]
  have tSP : S * (P * (S * P)) = 1 := by
    have := sig_sq z hz; simpa only [Matrix.mul_assoc] using this
  have hPh : Pᴴ = P := hermitian_majorantMatrix_conjTranspose₂ z
  have hSh : Sᴴ = S := hermitian_splitForm_conjTranspose_eq
  have hcyc : trace (S * (Xᴴ * (P * (X * (S * P))))) = trace (S * (P * (S * (Xᴴ * (P * X))))) := by
    rw [← Matrix.mul_assoc S P, Matrix.trace_mul_comm (S * P)]
    simp only [Matrix.mul_assoc]
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hPh, hSh, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_assoc, hprojSandwichMul, hprojSandwich, rU, rSS, Matrix.trace_sub]
  have tU : Xᴴ * (S * X) = S := by rw [← Matrix.mul_assoc, hX]
  have tSS : S * S = 1 := splitForm_mul_self₃
  rw [tU, tSS, hcyc, Matrix.trace_one]
  simp
  ring

theorem frobeniusForm_sub_smul_one₂ (X : Matrix RankFourIndex RankFourIndex ℂ) (l : ℂ) :
    frb z (X - l • 1) = trace ((majorantMatrix₂ z)⁻¹ * Xᴴ * majorantMatrix₂ z * X) - l * star (trace X) - star l * trace X +
      4 * (star l * l) := by
  have h1 : (majorantMatrix₂ z)⁻¹ * majorantMatrix₂ z = 1 := by
    rw [majorantMatrix_inv₂ z hz]; have := sig_sq z hz; simpa only [Matrix.mul_assoc] using this
  have h2 : majorantMatrix₂ z * (majorantMatrix₂ z)⁻¹ = 1 := by
    rw [majorantMatrix_inv₂ z hz]; simp only [← Matrix.mul_assoc]; rw [psp z hz, splitForm_mul_self₃]
  have e1 : trace ((majorantMatrix₂ z)⁻¹ * Xᴴ * majorantMatrix₂ z) = star (trace X) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h2, Matrix.one_mul, Matrix.trace_conjTranspose]
  unfold frb
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    e1, h1, Matrix.trace_one]
  simp
  ring

end

end MonodromyMajorant
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace EpsteinCosetSum

theorem posSemidef_of_re_nonneg₂ {n : Type} [Fintype n] {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (h : ∀ x, 0 ≤ (star x ⬝ᵥ (A *ᵥ x)).re) : A.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg hA fun x =>
    Complex.nonneg_iff.mpr ⟨h x, by simpa using (hA.im_star_dotProduct_mulVec_self x).symm⟩

theorem posSemidef_fin_two_entries {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.PosSemidef) :
    0 ≤ (A 0 0).re ∧ 0 ≤ (A 1 1).re ∧ (A 0 0).im = 0 ∧ (A 1 1).im = 0 ∧ A 1 0 = star (A 0 1) ∧
    (A 0 1).re ^ 2 + (A 0 1).im ^ 2 ≤ (A 0 0).re * (A 1 1).re := by
  have h00 := Complex.nonneg_iff.mp (hA.diag_nonneg (i := 0))
  have h11 := Complex.nonneg_iff.mp (hA.diag_nonneg (i := 1))
  have hd := Complex.nonneg_iff.mp hA.det_nonneg
  have h10 : A 1 0 = star (A 0 1) := (hA.1.apply 1 0).symm
  refine ⟨h00.1, h11.1, h00.2.symm, h11.2.symm, h10, ?_⟩
  have := hd.1
  rw [det_fin_two, h10] at this
  simp only [Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im] at this
  rw [← h00.2, ← h11.2] at this
  nlinarith

theorem real_mono (x y u v p q r s : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hA : p ^ 2 + q ^ 2 ≤ x * y) (hD : r ^ 2 + s ^ 2 ≤ u * v) :
    x * y - (p ^ 2 + q ^ 2) ≤ (x + u) * (y + v) - ((p + r) ^ 2 + (q + s) ^ 2) := by
  have h1 : (p * r + q * s) ^ 2 ≤ (p ^ 2 + q ^ 2) * (r ^ 2 + s ^ 2) := by
    nlinarith [sq_nonneg (p * s - q * r)]
  have h2 : (p ^ 2 + q ^ 2) * (r ^ 2 + s ^ 2) ≤ (x * y) * (u * v) :=
    mul_le_mul hA hD (by positivity) (by positivity)
  have h3 : 0 ≤ x * v + u * y := by positivity
  have h4 : 2 * (p * r + q * s) ≤ x * v + u * y := by
    by_contra hc
    push Not at hc
    nlinarith [sq_nonneg (x * v - u * y)]
  nlinarith

theorem det_mono {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.PosSemidef) (hD : (B - A).PosSemidef) :
    A.det.re ≤ B.det.re := by
  obtain ⟨a0, a1, ai0, ai1, ha, hac⟩ := posSemidef_fin_two_entries hA
  obtain ⟨d0, d1, di0, di1, hd, hdc⟩ := posSemidef_fin_two_entries hD
  have hB : B = A + (B - A) := by abel
  have key := real_mono _ _ _ _ _ _ _ _ a0 a1 d0 d1 hac hdc
  rw [hB]
  set D := B - A
  rw [det_fin_two, det_fin_two]
  simp only [Matrix.add_apply, ha, hd, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, ai0, ai1, di0, di1]
  nlinarith [key]

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem quad_gram (L : Matrix RankFourIndex (Fin 2) ℂ) (M : Matrix RankFourIndex RankFourIndex ℂ) (x : Fin 2 → ℂ) :
    star x ⬝ᵥ ((Lᴴ * M * L) *ᵥ x) = star (L *ᵥ x) ⬝ᵥ (M *ᵥ (L *ᵥ x)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]

theorem majorantMatrix_posSemidef₂ (z : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) : (majorantMatrix₂ z).PosSemidef :=
  posSemidef_of_re_nonneg₂ (MonodromyMajorant.hermitian_majorantMatrix_conjTranspose₂ z) fun x => MajorantFiniteness.majorantNormSq_nonneg₃ z hz x

theorem majorantGram_posSemidef (z : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (L : Matrix RankFourIndex (Fin 2) ℂ) :
    (Lᴴ * majorantMatrix₂ z * L).PosSemidef := (majorantMatrix_posSemidef₂ z hz).conjTranspose_mul_mul_same L

theorem gram_mono (z₀ z : Matrix RankFourIndex (Fin 2) ℂ) (h0 : (-(z₀ᴴ * Sfm ℂ * z₀)).PosDef)
    (h : (-(zᴴ * Sfm ℂ * z)).PosDef) (ρ : ℝ) (hρ : 0 ≤ ρ) (hm : ∀ v, majorantNormSq₂ z₀ v ≤ ρ * majorantNormSq₂ z v)
    (L : Matrix RankFourIndex (Fin 2) ℂ) :
    (Lᴴ * majorantMatrix₂ z₀ * L).det.re ≤ ρ ^ 2 * (Lᴴ * majorantMatrix₂ z * L).det.re := by
  have hA := majorantGram_posSemidef z₀ h0 L
  have hX := majorantGram_posSemidef z h L
  have hD : ((ρ : ℂ) • (Lᴴ * majorantMatrix₂ z * L) - Lᴴ * majorantMatrix₂ z₀ * L).PosSemidef := by
    refine posSemidef_of_re_nonneg₂ ((hX.smul (by exact_mod_cast hρ)).1.sub hA.1) fun x => ?_
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, quad_gram, quad_gram]
    have := hm (L *ᵥ x)
    simp only [majorantNormSq₂] at this
    simp only [Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul]
    linarith
  have := det_mono (B := (ρ : ℂ) • (Lᴴ * majorantMatrix₂ z * L)) hA hD
  rw [Matrix.det_smul, Fintype.card_fin] at this
  simpa [← Complex.ofReal_pow, Complex.re_ofReal_mul] using this

theorem gramDet_nonneg₃ (Z : Frame₃ F) (hZ : IsNeg Z) (L : Matrix RankFourIndex (Fin 2) F) : 0 ≤ gdet Z L :=
  Finset.prod_nonneg fun w _ => (Complex.nonneg_iff.mp (majorantGram_posSemidef (Z w) (hZ w) _).det_nonneg).1

end EpsteinCosetSum

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem gramDeterminantMonotone_holds : GramDeterminantMonotone F := by
  intro Z₀ Z ρ h0 h hρ hmaj L _
  unfold gdet
  have hn : ρ ^ (2 * Fintype.card (InfinitePlace F)) = ∏ _w : InfinitePlace F, ρ ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, pow_mul]
  rw [hn, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun w _ => ?_) (fun w _ => ?_)
  · exact (Complex.nonneg_iff.mp (EpsteinCosetSum.majorantGram_posSemidef (Z₀ w) (h0 w) _).det_nonneg).1
  · exact EpsteinCosetSum.gram_mono (Z₀ w) (Z w) (h0 w) (h w) ρ (by linarith) (hmaj w) _

end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace EpsteinCosetSum

section Loc
variable (z : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef)
include hz

theorem form_unit : IsUnit (zᴴ * Sfm ℂ * z).det := by
  have h := hz.isUnit
  have : IsUnit (zᴴ * Sfm ℂ * z) := by simpa using h.neg
  exact (Matrix.isUnit_iff_isUnit_det _).mp this

theorem majorantMatrix_mul_self_frame : majorantMatrix₂ z * z = -(Sfm ℂ * z) := by
  have hQ : (zᴴ * Sfm ℂ * z)⁻¹ * (zᴴ * Sfm ℂ * z) = 1 := Matrix.nonsing_inv_mul _ (form_unit z hz)
  have h1 : Sfm ℂ * z * (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ * z = Sfm ℂ * z := by
    calc _ = Sfm ℂ * z * ((zᴴ * Sfm ℂ * z)⁻¹ * (zᴴ * Sfm ℂ * z)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQ, Matrix.mul_one]
  rw [majorantMatrix₂, Matrix.sub_mul, Matrix.smul_mul, h1, two_smul]
  abel

theorem frame_conjTranspose_mul_majorantMatrix : zᴴ * majorantMatrix₂ z = -(zᴴ * Sfm ℂ) := by
  calc zᴴ * majorantMatrix₂ z = (majorantMatrix₂ z * z)ᴴ := by rw [conjTranspose_mul, MonodromyMajorant.hermitian_majorantMatrix_conjTranspose₂]
    _ = _ := by rw [majorantMatrix_mul_self_frame z hz, conjTranspose_neg, conjTranspose_mul, MonodromyMajorant.hermitian_splitForm_conjTranspose_eq]

theorem inv_negQ : (-(zᴴ * Sfm ℂ * z))⁻¹ = -(zᴴ * Sfm ℂ * z)⁻¹ :=
  Matrix.inv_eq_left_inv (by rw [neg_mul_neg, Matrix.nonsing_inv_mul _ (form_unit z hz)])

theorem norm_det_majorantMatrix₂ : ‖(majorantMatrix₂ z).det‖ = 1 := by
  have h1 := congrArg Matrix.det (MonodromyMajorant.sig_sq z hz)
  have h2 := congrArg Matrix.det MonodromyMajorant.splitForm_mul_self₃
  simp only [det_mul, det_one] at h1 h2
  have h3 : ((majorantMatrix₂ z).det) ^ 2 = 1 := by
    have : (Sfm ℂ).det * (Sfm ℂ).det * ((majorantMatrix₂ z).det ^ 2) = 1 := by rw [← h1]; ring
    rwa [h2, one_mul] at this
  have h4 : ‖(majorantMatrix₂ z).det‖ ^ 2 = 1 := by rw [← norm_pow, h3, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h4

end Loc

section Loc2
variable (z l : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef)
include hz

theorem gram_blocks : (fromCols l z)ᴴ * majorantMatrix₂ z * fromCols l z =
    fromBlocks (lᴴ * majorantMatrix₂ z * l) (-(lᴴ * (Sfm ℂ * z))) (-(zᴴ * Sfm ℂ * l)) (-(zᴴ * Sfm ℂ * z)) := by
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mul_fromCols,
    frame_conjTranspose_mul_majorantMatrix z hz, Matrix.mul_assoc lᴴ (majorantMatrix₂ z) z, majorantMatrix_mul_self_frame z hz]
  simp [Matrix.neg_mul, Matrix.mul_neg]

theorem gram_majorantMat : lᴴ * majorantMatrix₂ z * l = lᴴ * Sfm ℂ * l -
    (2 : ℂ) • (lᴴ * Sfm ℂ * z * (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ * l) := by
  simp only [majorantMatrix₂, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

theorem gram_schur : ((fromCols l z)ᴴ * majorantMatrix₂ z * fromCols l z).det =
    (-(zᴴ * Sfm ℂ * z)).det * (lᴴ * Sfm ℂ * l - lᴴ * Sfm ℂ * z * (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ * l).det := by
  let _ : Invertible (-(zᴴ * Sfm ℂ * z)) := (-(zᴴ * Sfm ℂ * z)).invertibleOfIsUnitDet (hz.isUnit.map Matrix.detMonoidHom)
  rw [gram_blocks z l hz, det_fromBlocks₂₂, invOf_eq_nonsing_inv, inv_negQ z hz, gram_majorantMat z l hz]
  congr 2
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc, two_smul]
  abel

theorem neg_projectionGram_posSemidef : (-(lᴴ * Sfm ℂ * z * (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ * l)).PosSemidef := by
  have h := hz.inv.posSemidef.conjTranspose_mul_mul_same (zᴴ * Sfm ℂ * l)
  rw [inv_negQ z hz] at h
  have e : -(lᴴ * Sfm ℂ * z * (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ * l) =
      (zᴴ * Sfm ℂ * l)ᴴ * -(zᴴ * Sfm ℂ * z)⁻¹ * (zᴴ * Sfm ℂ * l) := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, MonodromyMajorant.hermitian_splitForm_conjTranspose_eq, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_assoc]
  rw [e]; exact h

theorem gram_pair (hl : (lᴴ * Sfm ℂ * l).PosSemidef) :
    (lᴴ * majorantMatrix₂ z * l).det.re * (-(zᴴ * Sfm ℂ * z)).det.re ≤ 4 * ‖(fromCols l z).det‖ ^ 2 := by
  set X := lᴴ * Sfm ℂ * z * (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ * l
  set T := lᴴ * Sfm ℂ * l
  have hK := neg_projectionGram_posSemidef z l hz
  have hTK : (T - X).PosSemidef := by simpa [sub_eq_add_neg] using hl.add hK
  have hA : (T - (2 : ℂ) • X).PosSemidef := by rw [← gram_majorantMat z l hz]; exact majorantGram_posSemidef z hz l
  have hmono := det_mono (B := (2 : ℂ) • (T - X)) hA (by
    have : (2 : ℂ) • (T - X) - (T - (2 : ℂ) • X) = T := by rw [two_smul, two_smul]; abel
    rw [this]; exact hl)
  rw [Matrix.det_smul, Fintype.card_fin] at hmono
  have hP := Complex.nonneg_iff.mp hz.posSemidef.det_nonneg
  have hS := Complex.nonneg_iff.mp hTK.det_nonneg
  have hsch := gram_schur z l hz
  have hnorm : ‖((fromCols l z)ᴴ * majorantMatrix₂ z * fromCols l z).det‖ = ‖(fromCols l z).det‖ ^ 2 := by
    rw [det_mul, det_mul, det_conjTranspose, norm_mul, norm_mul, norm_star, norm_det_majorantMatrix₂ z hz]; ring
  have hre : (-(zᴴ * Sfm ℂ * z)).det.re * (T - X).det.re ≤ ‖(fromCols l z).det‖ ^ 2 := by
    rw [← hnorm, hsch]
    have : ((-(zᴴ * Sfm ℂ * z)).det * (T - X).det).re = (-(zᴴ * Sfm ℂ * z)).det.re * (T - X).det.re := by
      rw [Complex.mul_re, ← hP.2, ← hS.2]; ring
    rw [← this]; exact Complex.re_le_norm _
  rw [gram_majorantMat z l hz]
  have h4 : ((2 : ℂ) ^ 2 * (T - X).det).re = 4 * (T - X).det.re := by
    rw [Complex.mul_re]; norm_num
  rw [h4] at hmono
  nlinarith [hP.1, hS.1]

end Loc2

end EpsteinCosetSum

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem termGeGramDeterminant_holds : TermGeGramDeterminant F := by
  refine ⟨(1 / 4) ^ Fintype.card (InfinitePlace F), by positivity, fun Z hZ L hL => ?_⟩
  unfold gdet petF planeFramePairing₂
  rw [norm_prod, ← Finset.prod_pow]
  have hc : ((1 : ℝ) / 4) ^ Fintype.card (InfinitePlace F) = ∏ _w : InfinitePlace F, (1 : ℝ) / 4 := by
    rw [Finset.prod_const, Finset.card_univ]
  rw [hc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun w _ => ?_) (fun w _ => ?_)
  · have h1 := (Complex.nonneg_iff.mp (EpsteinCosetSum.majorantGram_posSemidef (Z w) (hZ w) (L.map w.embedding)).det_nonneg).1
    have h2 := (Complex.nonneg_iff.mp (hZ w).posSemidef.det_nonneg).1
    positivity
  · have := EpsteinCosetSum.gram_pair (Z w) (L.map w.embedding) (hZ w) (hL.2 w)
    linarith

end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace EpsteinCosetSum

def rowMinorTwo {K : Type} [CommRing K] (l : Matrix RankFourIndex (Fin 2) K) (i j : RankFourIndex) : K := l i 0 * l j 1 - l j 0 * l i 1

def projectionDatum : Fin 6 → RankFourIndex × RankFourIndex := ![(Sum.inl 0, Sum.inl 1), (Sum.inl 0, Sum.inr 0), (Sum.inl 0, Sum.inr 1),
  (Sum.inl 1, Sum.inr 0), (Sum.inl 1, Sum.inr 1), (Sum.inr 0, Sum.inr 1)]

def pluckerVector {K : Type} [CommRing K] (l : Matrix RankFourIndex (Fin 2) K) (j : Fin 6) : K := rowMinorTwo l (projectionDatum j).1 (projectionDatum j).2

theorem lagrange (l : Matrix RankFourIndex (Fin 2) ℂ) : (lᴴ * l).det = ∑ j, star (pluckerVector l j) * pluckerVector l j := by
  simp [det_fin_two, mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_succ, pluckerVector, projectionDatum, rowMinorTwo]
  ring

theorem of_pl6 {K : Type} [CommRing K] {A B : Matrix RankFourIndex (Fin 2) K} {t : K}
    (h : ∀ j, pluckerVector A j = t * pluckerVector B j) (i k : RankFourIndex) : rowMinorTwo A i k = t * rowMinorTwo B i k := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5
  simp [pluckerVector, projectionDatum, rowMinorTwo] at h0 h1 h2 h3 h4 h5
  match i, k with
  | .inl 0, .inl 0 => simp only [rowMinorTwo]; ring1
  | .inl 0, .inl 1 => simp only [rowMinorTwo]; linear_combination h0
  | .inl 0, .inr 0 => simp only [rowMinorTwo]; linear_combination h1
  | .inl 0, .inr 1 => simp only [rowMinorTwo]; linear_combination h2
  | .inl 1, .inl 0 => simp only [rowMinorTwo]; linear_combination -h0
  | .inl 1, .inl 1 => simp only [rowMinorTwo]; ring1
  | .inl 1, .inr 0 => simp only [rowMinorTwo]; linear_combination h3
  | .inl 1, .inr 1 => simp only [rowMinorTwo]; linear_combination h4
  | .inr 0, .inl 0 => simp only [rowMinorTwo]; linear_combination -h1
  | .inr 0, .inl 1 => simp only [rowMinorTwo]; linear_combination -h3
  | .inr 0, .inr 0 => simp only [rowMinorTwo]; ring1
  | .inr 0, .inr 1 => simp only [rowMinorTwo]; linear_combination h5
  | .inr 1, .inl 0 => simp only [rowMinorTwo]; linear_combination -h2
  | .inr 1, .inl 1 => simp only [rowMinorTwo]; linear_combination -h4
  | .inr 1, .inr 0 => simp only [rowMinorTwo]; linear_combination -h5
  | .inr 1, .inr 1 => simp only [rowMinorTwo]; ring1

section Fld
variable {K : Type} [Field K]

theorem pluckerVector_ne_zero (l : Matrix RankFourIndex (Fin 2) K) (hl : Function.Injective l.mulVec) : pluckerVector l ≠ 0 := by
  intro h0
  have hm : ∀ i k, rowMinorTwo l i k = 0 := fun i k => by
    simpa using of_pl6 (A := l) (B := l) (t := 0) (fun j => by simp [congrFun h0 j]) i k
  by_cases hc : ∀ i, l i 0 = 0
  · have : l *ᵥ Pi.single 0 1 = l *ᵥ 0 := by
      funext r; simp [mulVec, dotProduct, Fin.sum_univ_two, hc r]
    exact one_ne_zero (congrFun (hl this) 0)
  · push Not at hc
    obtain ⟨i, hi⟩ := hc
    have : l *ᵥ ![l i 1, -l i 0] = l *ᵥ 0 := by
      funext r
      have := hm i r
      simp [mulVec, dotProduct, Fin.sum_univ_two, rowMinorTwo] at this ⊢
      linear_combination -this
    exact hi (by simpa using congrFun (hl this) 1)

theorem exists_minor_ne_zero₂ (l : Matrix RankFourIndex (Fin 2) K) (hl : Function.Injective l.mulVec) : ∃ i j, rowMinorTwo l i j ≠ 0 := by
  by_contra h
  push Not at h
  exact pluckerVector_ne_zero l hl (funext fun j => h _ _)

theorem col_span {A B : Matrix RankFourIndex (Fin 2) K} {t : K} (ht : t ≠ 0) (hB : Function.Injective B.mulVec)
    (h : ∀ j, pluckerVector A j = t * pluckerVector B j) (x : Fin 2 → K) : ∃ y, A *ᵥ x = B *ᵥ y := by
  obtain ⟨i, j, hδ⟩ := exists_minor_ne_zero₂ B hB
  have hm := of_pl6 h
  have col : ∀ c : Fin 2, B *ᵥ ![(A i c * B j 1 - A j c * B i 1) / rowMinorTwo B i j,
      (B i 0 * A j c - B j 0 * A i c) / rowMinorTwo B i j] = fun r => A r c := by
    intro c; funext k
    have e1 : A i c * rowMinorTwo A j k - A j c * rowMinorTwo A i k + A k c * rowMinorTwo A i j = 0 := by
      fin_cases c <;> simp [rowMinorTwo] <;> ring
    rw [hm, hm, hm] at e1
    have e2 : A i c * rowMinorTwo B j k - A j c * rowMinorTwo B i k + A k c * rowMinorTwo B i j = 0 := by
      have := mul_eq_zero.mp (show t * (A i c * rowMinorTwo B j k - A j c * rowMinorTwo B i k + A k c * rowMinorTwo B i j) = 0 by
        linear_combination e1)
      exact this.resolve_left ht
    simp only [mulVec, dotProduct, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    simp only [rowMinorTwo] at e2 ⊢
    linear_combination -e2
  refine ⟨x 0 • ![(A i 0 * B j 1 - A j 0 * B i 1) / rowMinorTwo B i j, (B i 0 * A j 0 - B j 0 * A i 0) / rowMinorTwo B i j] +
    x 1 • ![(A i 1 * B j 1 - A j 1 * B i 1) / rowMinorTwo B i j, (B i 0 * A j 1 - B j 0 * A i 1) / rowMinorTwo B i j], ?_⟩
  rw [mulVec_add, mulVec_smul, mulVec_smul, col 0, col 1]
  funext r
  simp [mulVec, dotProduct, Fin.sum_univ_two]
  ring

end Fld

end EpsteinCosetSum
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace EpsteinCosetSum

theorem majorantNormSq_real_smul₂ (z : Matrix RankFourIndex (Fin 2) ℂ) (c : ℝ) (u : RankFourIndex → ℂ) :
    majorantNormSq₂ z ((c : ℂ) • u) = c ^ 2 * majorantNormSq₂ z u := by
  simp only [majorantNormSq₂, Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct,
    Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
  rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]; ring

theorem exists_norm_sq_le_majorantNormSq (z : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) :
    ∃ μ > 0, ∀ v : RankFourIndex → ℂ, μ * ‖v‖ ^ 2 ≤ majorantNormSq₂ z v := by
  have hc : Continuous (majorantNormSq₂ z) := by unfold majorantNormSq₂; fun_prop
  obtain ⟨v₀, hv₀, hmin⟩ := (isCompact_sphere (0 : RankFourIndex → ℂ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
  have hne : v₀ ≠ 0 := by
    intro h; simp [h] at hv₀
  refine ⟨majorantNormSq₂ z v₀, MajorantFiniteness.majorantNormSq_pos₂ z hz hne, fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv, majorantNormSq₂]
  · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set u := ((‖v‖⁻¹ : ℝ) : ℂ) • v with hu_def
    have hu : u ∈ Metric.sphere (0 : RankFourIndex → ℂ) 1 := by
      simp [u, norm_smul, hn.ne']
    have h1 : majorantNormSq₂ z v₀ ≤ majorantNormSq₂ z u := hmin hu
    have hv' : v = ((‖v‖ : ℝ) : ℂ) • u := by
      rw [hu_def, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn.ne', Complex.ofReal_one, one_smul]
    clear_value u
    calc majorantNormSq₂ z v₀ * ‖v‖ ^ 2 ≤ majorantNormSq₂ z u * ‖v‖ ^ 2 := by gcongr
      _ = majorantNormSq₂ z v := by
        conv_rhs => rw [hv']
        rw [majorantNormSq_real_smul₂]; ring

theorem euclid_le (v : RankFourIndex → ℂ) : (star v ⬝ᵥ v).re ≤ 4 * ‖v‖ ^ 2 := by
  have h : (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul']
    simp [← Complex.ofReal_pow]
  rw [h]
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : RankFourIndex, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = 4 * ‖v‖ ^ 2 := by simp

theorem dotProduct_gram_mulVec₂ (l : Matrix RankFourIndex (Fin 2) ℂ) (x : Fin 2 → ℂ) :
    star x ⬝ᵥ ((lᴴ * l) *ᵥ x) = star (l *ᵥ x) ⬝ᵥ (l *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]

theorem norm_pluckerVector_sq_le_det (l : Matrix RankFourIndex (Fin 2) ℂ) : ‖pluckerVector l‖ ^ 2 ≤ (lᴴ * l).det.re := by
  have h : (lᴴ * l).det.re = ∑ j, ‖pluckerVector l j‖ ^ 2 := by
    rw [lagrange]
    simp only [Complex.re_sum, Complex.star_def, Complex.conj_mul']
    simp [← Complex.ofReal_pow]
  rw [h]
  have hs : ‖pluckerVector l‖ ≤ √(∑ j, ‖pluckerVector l j‖ ^ 2) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    fun j => by
      have := Real.abs_le_sqrt (Finset.single_le_sum (fun i _ => sq_nonneg ‖pluckerVector l i‖) (Finset.mem_univ j))
      rwa [abs_of_nonneg (norm_nonneg _)] at this
  calc ‖pluckerVector l‖ ^ 2 ≤ (√(∑ j, ‖pluckerVector l j‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
    _ = _ := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)

theorem gram_low (z : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) :
    ∃ μ > 0, ∀ l : Matrix RankFourIndex (Fin 2) ℂ, μ * ‖pluckerVector l‖ ^ 2 ≤ (lᴴ * majorantMatrix₂ z * l).det.re := by
  obtain ⟨μ, hμ, h⟩ := exists_norm_sq_le_majorantNormSq z hz
  have hq : ∀ v, μ / 4 * (star v ⬝ᵥ v).re ≤ majorantNormSq₂ z v := fun v => by
    nlinarith [h v, euclid_le v]
  refine ⟨(μ / 4) ^ 2, by positivity, fun l => ?_⟩
  have hA : ((((μ / 4 : ℝ)) : ℂ) • (lᴴ * l)).PosSemidef :=
    (posSemidef_conjTranspose_mul_self l).smul (by exact_mod_cast (by positivity : (0 : ℝ) ≤ μ / 4))
  have hD : (lᴴ * majorantMatrix₂ z * l - (((μ / 4 : ℝ)) : ℂ) • (lᴴ * l)).PosSemidef := by
    refine posSemidef_of_re_nonneg₂ ((majorantGram_posSemidef z hz l).1.sub hA.1) fun x => ?_
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, quad_gram, dotProduct_gram_mulVec₂]
    have := hq (l *ᵥ x)
    simp only [majorantNormSq₂] at this
    simp only [Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul]
    linarith
  have hm := det_mono hA (by simpa using hD)
  rw [Matrix.det_smul, Fintype.card_fin, ← Complex.ofReal_pow, Complex.re_ofReal_mul] at hm
  have := norm_pluckerVector_sq_le_det l
  nlinarith

theorem pluckerVector_map₂ {F : Type} [Field F] (σ : F →+* ℂ) (L : Matrix RankFourIndex (Fin 2) F) :
    pluckerVector (L.map σ) = fun j => σ (pluckerVector L j) := by
  funext j; simp [pluckerVector, rowMinorTwo]

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem prod_pluckerVector_le_gramDet (Z₀ : Frame₃ F) (hZ : IsNeg Z₀) : ∃ c > 0, ∀ L : Matrix RankFourIndex (Fin 2) F,
    c * ∏ w : InfinitePlace F, ‖fun j => w.embedding (pluckerVector L j)‖ ^ 2 ≤ gdet Z₀ L := by
  choose μ hμ hl using fun w => gram_low (Z₀ w) (hZ w)
  refine ⟨∏ w, μ w, Finset.prod_pos fun w _ => hμ w, fun L => ?_⟩
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun w _ => by have := hμ w; positivity) (fun w _ => ?_)
  have := hl w (L.map w.embedding)
  rwa [pluckerVector_map₂] at this

end EpsteinCosetSum
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace EpsteinCosetSum

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem den_exists (Λ : Submodule (𝓞 F) (RankFourIndex → F)) (hs : Submodule.span F (Λ : Set (RankFourIndex → F)) = ⊤)
    (v : RankFourIndex → F) : ∃ d : 𝓞 F, d ≠ 0 ∧ d • v ∈ Λ := by
  have hv : v ∈ Submodule.span F (Λ : Set (RankFourIndex → F)) := hs ▸ Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by simpa using hx⟩
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hax⟩ := hx
    obtain ⟨b, hb, hby⟩ := hy
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    have e : (a * b) • (x + y) = b • (a • x) + a • (b • y) := by
      rw [smul_add, ← mul_smul, ← mul_smul, mul_comm b a]
    rw [e]
    exact Λ.add_mem (Λ.smul_mem b hax) (Λ.smul_mem a hby)
  | smul c x _ hx =>
    obtain ⟨a, ha, hax⟩ := hx
    obtain ⟨p, q, hq, hpq⟩ := IsFractionRing.div_surjective (A := 𝓞 F) c
    have hq0 : algebraMap (𝓞 F) F q ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
    refine ⟨q * a, mul_ne_zero (nonZeroDivisors.ne_zero hq) ha, ?_⟩
    have e : (q * a) • (c • x) = p • (a • x) := by
      rw [← hpq]
      funext i
      simp only [Pi.smul_apply, Algebra.smul_def, map_mul, Pi.mul_apply, Pi.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
      field_simp
    rw [e]
    exact Λ.smul_mem p hax

theorem gam_pres {Γ : Subgroup (GL RankFourIndex F)} {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {n : ℕ} (hA : Arith Γ Λ n)
    {γ : GL RankFourIndex F} (hγ : γ ∈ Γ) {v : RankFourIndex → F} (hv : v ∈ Λ) : γ.val *ᵥ v ∈ Λ := by
  obtain ⟨v', hv', e⟩ := hA.lev γ hγ v hv
  have : γ.val *ᵥ v = v + n • v' := by rw [← e]; abel
  rw [this]
  exact Λ.add_mem hv (Λ.nsmul_mem hv' n)

theorem col_mul (g : Matrix RankFourIndex RankFourIndex F) (L : Matrix RankFourIndex (Fin 2) F) (c : Fin 2) :
    (fun r => (g * L) r c) = g *ᵥ (fun r => L r c) := by
  funext r; simp [mul_apply, mulVec, dotProduct]

theorem gl_inj (g : GL RankFourIndex F) : Function.Injective g.val.mulVec := fun a b h => by
  have := congrArg ((g⁻¹).val.mulVec) h
  simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using this

theorem coset_eq {Γ : Subgroup (GL RankFourIndex F)} {L : Matrix RankFourIndex (Fin 2) F} (q q' : Γ ⧸ subspaceStabilizer Γ (spanL L))
    (h1 : ∀ x, ∃ y, (q.out.1.val * L) *ᵥ x = (q'.out.1.val * L) *ᵥ y)
    (h2 : ∀ y, ∃ x, (q'.out.1.val * L) *ᵥ y = (q.out.1.val * L) *ᵥ x) : q = q' := by
  rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq]
  set a := q.out
  set b := q'.out
  intro v
  have hval : (a⁻¹ * b).1.val = (a.1⁻¹).val * b.1.val := by simp
  have hinv : ∀ u, (a.1⁻¹).val *ᵥ (a.1.val *ᵥ u) = u := fun u => by
    simp [Matrix.mulVec_mulVec, ← Units.val_mul]
  have hinv' : ∀ u, a.1.val *ᵥ ((a.1⁻¹).val *ᵥ u) = u := fun u => by
    simp [Matrix.mulVec_mulVec, ← Units.val_mul]
  simp only [spanL, LinearMap.mem_range, Matrix.mulVecLin_apply, hval]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := h1 x
    refine ⟨y, gl_inj b.1 ?_⟩
    calc b.1.val *ᵥ (L *ᵥ y) = (b.1.val * L) *ᵥ y := by rw [Matrix.mulVec_mulVec]
      _ = (a.1.val * L) *ᵥ x := hy.symm
      _ = a.1.val *ᵥ (L *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = a.1.val *ᵥ (((a.1⁻¹).val * b.1.val) *ᵥ v) := by rw [hx]
      _ = b.1.val *ᵥ v := by rw [← Matrix.mulVec_mulVec, hinv']
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := h2 y
    refine ⟨x, ?_⟩
    calc L *ᵥ x = (a.1⁻¹).val *ᵥ (a.1.val *ᵥ (L *ᵥ x)) := (hinv _).symm
      _ = (a.1⁻¹).val *ᵥ ((a.1.val * L) *ᵥ x) := by rw [Matrix.mulVec_mulVec x a.1.val L]
      _ = (a.1⁻¹).val *ᵥ ((b.1.val * L) *ᵥ y) := by rw [hx]
      _ = (a.1⁻¹).val *ᵥ (b.1.val *ᵥ v) := by rw [← Matrix.mulVec_mulVec, hy]
      _ = ((a.1⁻¹).val * b.1.val) *ᵥ v := by rw [Matrix.mulVec_mulVec]

end EpsteinCosetSum
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace EpsteinCosetSum

def EpsteinPluckerBound₂ (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (Λ : Submodule (𝓞 F) (RankFourIndex → F)), Λ.FG → ∀ {ι : Type} (A : ι → Matrix RankFourIndex (Fin 2) F),
    (∀ i c, (fun r => A i r c) ∈ Λ) → (∀ i, pluckerVector (A i) ≠ 0) →
    (∀ i i' (t : F), pluckerVector (A i) = t • pluckerVector (A i') → i = i') → ∀ k : ℕ, 12 < k →
    Summable fun i => ((∏ w : InfinitePlace F, ‖fun j => w.embedding (pluckerVector (A i) j)‖) ^ k)⁻¹

theorem pluckerVector_smul {K : Type} [CommRing K] (m : K) (X : Matrix RankFourIndex (Fin 2) K) :
    pluckerVector (m • X) = m ^ 2 • pluckerVector X := by
  funext j; simp [pluckerVector, rowMinorTwo]; ring

theorem emb_norm {F : Type} [Field F] (σ : F →+* ℂ) (m : F) (P : Fin 6 → F) :
    ‖fun j => σ ((m ^ 2 • P) j)‖ = ‖σ m‖ ^ 2 * ‖fun j => σ (P j)‖ := by
  have : (fun j => σ ((m ^ 2 • P) j)) = (σ m) ^ 2 • fun j => σ (P j) := by
    funext j; simp
  rw [this, norm_smul, norm_pow]

theorem emb_pos {F : Type} [Field F] (σ : F →+* ℂ) {P : Fin 6 → F} (hP : P ≠ 0) :
    0 < ‖fun j => σ (P j)‖ := by
  refine norm_pos_iff.mpr fun h => hP (funext fun j => ?_)
  have := congrFun h j
  simpa using this

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem epsteinOrbitSummability_of_epstein_bound (hE : EpsteinPluckerBound₂ F) : EpsteinOrbitSummability₂ F := by
  intro Γ Λ n hA L hL k hk Z₀ hZ
  obtain ⟨c, hc, hlow⟩ := prod_pluckerVector_le_gramDet Z₀ hZ
  obtain ⟨d0, hd0, h0⟩ := den_exists Λ hA.span (fun r => L r 0)
  obtain ⟨d1, hd1, h1⟩ := den_exists Λ hA.span (fun r => L r 1)
  set m : F := algebraMap (𝓞 F) F (d0 * d1) with hm_def
  have hm : m ≠ 0 := by
    rw [hm_def]; exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)).mpr (mul_ne_zero hd0 hd1)
  have hmL : ∀ c', (fun r => (m • L) r c') ∈ Λ := by
    intro c'
    have e : (fun r => (m • L) r c') = (d0 * d1) • (fun r => L r c') := by
      funext r; simp [hm_def, Algebra.smul_def]
    rw [e]
    fin_cases c'
    · rw [mul_comm, mul_smul]; exact Λ.smul_mem d1 h0
    · rw [mul_smul]; exact Λ.smul_mem d0 h1
  set A : Γ ⧸ subspaceStabilizer Γ (spanL L) → Matrix RankFourIndex (Fin 2) F := fun q => q.out.1.val * (m • L) with hA_def
  have hAΛ : ∀ q c', (fun r => A q r c') ∈ Λ := fun q c' => by
    rw [hA_def]; simp only
    rw [col_mul]; exact gam_pres hA q.out.2 (hmL c')
  have hinjL : ∀ q : Γ ⧸ subspaceStabilizer Γ (spanL L), Function.Injective (q.out.1.val * L).mulVec :=
    fun q a b h => hL.1 (gl_inj _ (by simpa [Matrix.mulVec_mulVec] using h))
  have hpA : ∀ q, pluckerVector (A q) = m ^ 2 • pluckerVector (q.out.1.val * L) := fun q => by
    rw [hA_def]; simp only; rw [Matrix.mul_smul, pluckerVector_smul]
  have hP0 : ∀ q : Γ ⧸ subspaceStabilizer Γ (spanL L), pluckerVector (q.out.1.val * L) ≠ 0 := fun q => pluckerVector_ne_zero _ (hinjL q)
  have hne : ∀ q, pluckerVector (A q) ≠ 0 := fun q => by
    rw [hpA]; exact smul_ne_zero (pow_ne_zero 2 hm) (hP0 q)
  have hprop : ∀ q q' (t : F), pluckerVector (A q) = t • pluckerVector (A q') → q = q' := by
    intro q q' t h
    rw [hpA, hpA, smul_comm] at h
    have h' : pluckerVector (q.out.1.val * L) = t • pluckerVector (q'.out.1.val * L) :=
      smul_right_injective _ (pow_ne_zero 2 hm) h
    have ht : t ≠ 0 := by rintro rfl; exact hP0 q (by simpa using h')
    refine coset_eq q q' (col_span ht (hinjL q') fun j => ?_) (col_span (inv_ne_zero ht) (hinjL q) fun j => ?_)
    · simpa using congrFun h' j
    · rw [congrFun h' j]; simp [ht]
  have hS := hE Λ hA.fg A hAΛ hne hprop k hk.2
  set N0 : Γ ⧸ subspaceStabilizer Γ (spanL L) → ℝ := fun q =>
    ∏ w : InfinitePlace F, ‖fun j => w.embedding (pluckerVector (q.out.1.val * L) j)‖ with hN0
  have hN0p : ∀ q, 0 < N0 q := fun q => Finset.prod_pos fun w _ => emb_pos _ (hP0 q)
  set K : ℝ := ∏ w : InfinitePlace F, ‖w.embedding m‖ ^ 2 with hK
  have hKp : 0 < K := Finset.prod_pos fun w _ => by
    have : w.embedding m ≠ 0 := (map_ne_zero _).mpr hm
    positivity
  have hN : ∀ q, ∏ w : InfinitePlace F, ‖fun j => w.embedding (pluckerVector (A q) j)‖ = K * N0 q := fun q => by
    simp only [hpA, emb_norm, Finset.prod_mul_distrib, hK, hN0]
  have hg : ∀ q, c * N0 q ^ 2 ≤ gdet Z₀ (q.out.1.val * L) := fun q => by
    have := hlow (q.out.1.val * L)
    rw [hN0]; simp only; rw [← Finset.prod_pow]; exact this
  refine ⟨fun q => lt_of_lt_of_le (by have := hN0p q; positivity) (hg q), ?_⟩
  obtain ⟨h, hh⟩ := hk.1
  have hk2 : k / 2 = h := by omega
  rw [hk2]
  refine Summable.of_nonneg_of_le (fun q => ?_) (fun q => ?_) (hS.mul_left ((c ^ h)⁻¹ * K ^ k))
  · have := hN0p q; have := hg q
    exact inv_nonneg.mpr (pow_nonneg (by nlinarith) h)
  · have h1 := hN0p q
    have h2 : (gdet Z₀ (q.out.1.val * L) ^ h)⁻¹ ≤ ((c * N0 q ^ 2) ^ h)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (hg q) h)
    refine h2.trans (le_of_eq ?_)
    rw [hN q, hh]
    field_simp
    ring

end EpsteinCosetSum
end UniformisedCompactification
end
end
section
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical
noncomputable section
namespace UniformisedCompactification
namespace UnitBalancingWeights

section Sum
variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

def placeSupNormProduct (P : Fin 6 → F) : ℝ := ∏ w : InfinitePlace F, ‖fun j => w.embedding (P j)‖

theorem sup_unit (w : InfinitePlace F) (a : F) (P : Fin 6 → F) :
    ‖fun j => w.embedding (a * P j)‖ = w a * ‖fun j => w.embedding (P j)‖ := by
  have : (fun j => w.embedding (a * P j)) = w.embedding a • fun j => w.embedding (P j) := by
    funext j; simp
  rw [this, _root_.norm_smul, norm_embedding_eq]

theorem placeSupNormProduct_unit_mul (u : (𝓞 F)ˣ) (P : Fin 6 → F) : placeSupNormProduct (fun j => ((u : 𝓞 F) : F) * P j) = placeSupNormProduct P := by
  simp only [placeSupNormProduct, sup_unit, Finset.prod_mul_distrib, UnitBalancingWeights.unit_prod, one_mul]

theorem sup_pos (w : InfinitePlace F) {P : Fin 6 → F} (hP : P ≠ 0) :
    0 < ‖fun j => w.embedding (P j)‖ := EpsteinCosetSum.emb_pos w.embedding hP

theorem sum_int {ι : Type} (R : ι → Fin 6 → 𝓞 F) (hne : ∀ i, R i ≠ 0)
    (hinj : ∀ i i' (u u' : (𝓞 F)ˣ), (fun j => (u : 𝓞 F) * R i j) = (fun j => (u' : 𝓞 F) * R i' j) → i = i')
    (k : ℕ) (hk : 12 < k) :
    Summable fun i => ((placeSupNormProduct fun j => (R i j : F)) ^ k)⁻¹ := by
  obtain ⟨B, hB, hbal⟩ := balance (F := F)
  set d := Fintype.card (InfinitePlace F) with hd
  have hd0 : 0 < d := Fintype.card_pos
  have hP : ∀ i, (fun j => (R i j : F)) ≠ 0 := fun i h => hne i (funext fun j => by
    have := congrFun h j
    exact RingOfIntegers.ext (by simpa using this))
  choose u hu using fun i => hbal (fun w => ‖fun j => w.embedding ((R i j : 𝓞 F) : F)‖)
    (fun w => sup_pos w (hP i))
  set N : ι → ℝ := fun i => placeSupNormProduct fun j => (R i j : F) with hN
  have hNp : ∀ i, 0 < N i := fun i => Finset.prod_pos fun w _ => sup_pos w (hP i)
  set V : ι → Fin 6 → 𝓞 F := fun i j => (u i : 𝓞 F) * R i j with hV
  have hVinj : Function.Injective V := fun a b h => hinj a b (u a) (u b) h
  have hle : ∀ i, ‖mixedEmbeddingSix (V i)‖ ≤ B * N i ^ ((d : ℝ)⁻¹) := fun i => by
    refine (pi_norm_le_iff_of_nonneg (by have := hNp i; positivity)).mpr fun j => ?_
    rw [norm_eq_sup'_normAtPlace]
    refine Finset.sup'_le _ _ fun w _ => ?_
    rw [show mixedEmbeddingSix (V i) j = mixedEmbedding F (((u i : 𝓞 F) : F) * (R i j : F)) by simp [mixedEmbeddingSix, hV],
      normAtPlace_apply, map_mul]
    refine le_trans ?_ (hu i w)
    gcongr
    rw [← norm_embedding_eq w]
    exact norm_le_pi_norm (fun j => w.embedding ((R i j : 𝓞 F) : F)) j
  have hS := (lat_sum (F := F) (-(d * k : ℝ)) (by
    rw [finrank_eq]
    push_cast
    have : (12 : ℝ) < k := by exact_mod_cast hk
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
    nlinarith)).comp_injective hVinj
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) (hS.mul_left (B ^ (d * k)))
  · have := hNp i; positivity
  · have hz : 0 < ‖mixedEmbeddingSix (V i)‖ := by
      refine norm_pos_iff.mpr fun h0 => hne i (funext fun j => ?_)
      have h1 := congrFun h0 j
      have h2 : ((V i j : 𝓞 F) : F) = 0 := by
        exact (map_eq_zero_iff _ (mixedEmbedding_injective F)).mp h1
      have h3 : V i j = 0 := RingOfIntegers.ext (by simpa using h2)
      simpa [hV] using h3
    have h1 : ‖mixedEmbeddingSix (V i)‖ ^ (d * k) ≤ B ^ (d * k) * N i ^ k := by
      calc ‖mixedEmbeddingSix (V i)‖ ^ (d * k) ≤ (B * N i ^ ((d : ℝ)⁻¹)) ^ (d * k) :=
            pow_le_pow_left₀ hz.le (hle i) _
        _ = B ^ (d * k) * ((N i ^ ((d : ℝ)⁻¹)) ^ d) ^ k := by rw [mul_pow, pow_mul (N i ^ ((d : ℝ)⁻¹)) d k]
        _ = B ^ (d * k) * N i ^ k := by
            rw [Real.rpow_inv_natCast_pow (hNp i).le hd0.ne']
    have h2 : ‖mixedEmbeddingSix (V i)‖ ^ (-(d * k : ℝ)) = (‖mixedEmbeddingSix (V i)‖ ^ (d * k))⁻¹ := by
      rw [Real.rpow_neg hz.le]
      congr 1
      exact_mod_cast Real.rpow_natCast _ (d * k)
    simp only [Function.comp]
    rw [h2, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (pow_pos (hNp i) k)]
    linarith [h1, mul_comm (N i ^ k) (B ^ (d * k))]

end Sum

section Den
variable {F : Type} [Field F] [NumberField F]

theorem den_fg (Λ : Submodule (𝓞 F) (RankFourIndex → F)) (hfg : Λ.FG) : ∃ D : 𝓞 F, D ≠ 0 ∧
    ∀ v ∈ Λ, ∀ r, ∃ a : 𝓞 F, algebraMap (𝓞 F) F a = algebraMap (𝓞 F) F D * v r := by
  obtain ⟨S, hS⟩ := hfg
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (𝓞 F))
    (S.biUnion fun g => Finset.univ.image g)
  refine ⟨b, nonZeroDivisors.ne_zero b.2, fun v hv => ?_⟩
  rw [← hS] at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    intro r
    have hm : x r ∈ S.biUnion fun g => Finset.univ.image g :=
      Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩
    obtain ⟨a, ha⟩ := hb _ hm
    exact ⟨a, by rw [ha, Algebra.smul_def]⟩
  | zero => exact fun r => ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    intro r
    obtain ⟨a, ha⟩ := hx r
    obtain ⟨c, hc⟩ := hy r
    exact ⟨a + c, by rw [map_add, ha, hc, Pi.add_apply, mul_add]⟩
  | smul c x _ hx =>
    intro r
    obtain ⟨a, ha⟩ := hx r
    refine ⟨c * a, ?_⟩
    rw [map_mul, ha, Pi.smul_apply, Algebra.smul_def]
    ring

end Den

end UnitBalancingWeights

open UnitBalancingWeights in
variable {F : Type} [Field F] [NumberField F] [IsCMField F] in
theorem epsA : EpsteinCosetSum.EpsteinPluckerBound₂ F := by
  intro Λ hfg ι A hA hne hprop k hk
  obtain ⟨D, hD0, hD⟩ := den_fg Λ hfg
  set δ : F := algebraMap (𝓞 F) F D with hδ
  have hδ0 : δ ≠ 0 := by
    rw [hδ]; exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)).mpr hD0
  have hint : ∀ i j, ∃ a : 𝓞 F, algebraMap (𝓞 F) F a = δ ^ 2 * EpsteinCosetSum.pluckerVector (A i) j := fun i j => by
    obtain ⟨a, ha⟩ := hD _ (hA i 0) (EpsteinCosetSum.projectionDatum j).1
    obtain ⟨b, hb⟩ := hD _ (hA i 1) (EpsteinCosetSum.projectionDatum j).2
    obtain ⟨c, hc⟩ := hD _ (hA i 0) (EpsteinCosetSum.projectionDatum j).2
    obtain ⟨e, he⟩ := hD _ (hA i 1) (EpsteinCosetSum.projectionDatum j).1
    refine ⟨a * b - c * e, ?_⟩
    rw [map_sub, map_mul, map_mul, ha, hb, hc, he]
    simp only [EpsteinCosetSum.pluckerVector, EpsteinCosetSum.rowMinorTwo, hδ]
    ring
  choose R hR using hint
  have hR' : ∀ i j, ((R i j : 𝓞 F) : F) = δ ^ 2 * EpsteinCosetSum.pluckerVector (A i) j := hR
  have hne' : ∀ i, R i ≠ 0 := fun i h0 => hne i (funext fun j => by
    have h1 := hR' i j
    rw [h0] at h1
    have h2 : δ ^ 2 * EpsteinCosetSum.pluckerVector (A i) j = 0 := by simpa using h1.symm
    simpa [hδ0] using h2)
  have hinj : ∀ i i' (u u' : (𝓞 F)ˣ),
      (fun j => (u : 𝓞 F) * R i j) = (fun j => (u' : 𝓞 F) * R i' j) → i = i' := by
    intro i i' u u' h
    have hu0 : ((u : 𝓞 F) : F) ≠ 0 := by simp
    refine hprop i i' (((u' : 𝓞 F) : F) / ((u : 𝓞 F) : F)) (funext fun j => ?_)
    have h1 : ((u : 𝓞 F) : F) * ((R i j : 𝓞 F) : F) = ((u' : 𝓞 F) : F) * ((R i' j : 𝓞 F) : F) := by
      simpa using congrArg (fun a : 𝓞 F => (a : F)) (congrFun h j)
    rw [hR', hR'] at h1
    have h2 : δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ0
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    apply mul_left_cancel₀ h2
    linear_combination h1
  have hS := sum_int R hne' hinj k hk
  set K : ℝ := ∏ w : InfinitePlace F, w (δ ^ 2) with hK
  have hKp : 0 < K := Finset.prod_pos fun w _ => by
    have : δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ0
    exact w.pos_iff.mpr this
  have hN : ∀ i, placeSupNormProduct (fun j => ((R i j : 𝓞 F) : F)) = K * placeSupNormProduct (EpsteinCosetSum.pluckerVector (A i)) := fun i => by
    simp only [hR', placeSupNormProduct, sup_unit, Finset.prod_mul_distrib, hK]
  refine (hS.mul_left (K ^ k)).congr fun i => ?_
  rw [hN, mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rfl

theorem epsteinOrbitSummability_holds {F : Type} [Field F] [NumberField F] [IsCMField F] : EpsteinOrbitSummability₂ F := EpsteinCosetSum.epsteinOrbitSummability_of_epstein_bound epsA

end UniformisedCompactification
end
end
