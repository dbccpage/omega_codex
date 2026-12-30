import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.AnalyticData
import Gln.Functoriality.SmallRank.ModuliSpaces.PELDatum.Statements
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.ComplexStructure
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open NumberField Matrix Complex Multiplicative IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace MiddleDegreeVanishing
namespace UniformisationExists₃
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem chi_of (c : UnitarySimilitudeSetting F) : UnitaryShimuraModels.PELDatumExistence.IsChi c.χ := ⟨c.χ_rat, fun z hz => c.χ_int z hz⟩
theorem adele_eq_zero_of_divisible₂ {a : Ad F} (h : ∀ n : ℕ, 0 < n → ∃ r ∈ finiteIntegralAdeles F, a = n • r) : a = 0 := by
  refine FiniteAdeleRing.ext _ fun u => ?_
  by_contra c
  have p0 : 0 < Ideal.absNorm u.asIdeal := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 u.ne_bot)
  have p1 : Valued.v ((Ideal.absNorm u.asIdeal : ℕ) : Ew F u) < 1 := by
    rw [← map_natCast (algebraMap F (Ew F u)), v_alg, ← map_natCast (algebraMap (𝓞 F) F),
      HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact Ideal.absNorm_mem _
  obtain ⟨n, hn⟩ := exists_pow_lt₀ p1 (Units.mk0 (Valued.v (a u)) ((Valuation.ne_zero_iff _).2 c))
  obtain ⟨r, hr, rfl⟩ := h _ (pow_pos p0 n)
  refine hn.not_ge ?_
  rw [Units.val_mk0, ← ev_apply, map_nsmul, nsmul_eq_mul, map_mul, Nat.cast_pow, map_pow]
  exact mul_le_of_le_one_right' (hr u)
theorem chi_zero {χ : Ad F →+ UnitaryShimuraModels.RatModInt} (hχ : UnitaryShimuraModels.PELDatumExistence.IsChi χ) {x : Ad F}
    (h : ∀ a : F, χ (algebraMap F (Ad F) a * x) = 0) : x = 0 := by
  obtain ⟨D, hD, den⟩ := hχ.den
  have all : ∀ t : Ad F, (∀ a : F, χ (algebraMap F (Ad F) a * t) = 0) → ∀ z, χ (z * t) = 0 := fun t ht z => by
    obtain ⟨M, hM, hMt⟩ := den_ad t
    obtain ⟨a, w, hw, rfl⟩ := UnitaryShimuraModels.PELDatumExistence.approx z M hM
    rw [add_mul, map_add, ht, zero_add, smul_mul_assoc, ← mul_smul_comm]
    exact hχ.int _ (mul_mem hw hMt)
  have hD0 : D • x = 0 := adele_eq_zero_of_divisible₂ fun n hn => by
    have hn' : (n : F) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have hn1 : n • (algebraMap F (Ad F) (n : F)⁻¹ * x) = x := by
      rw [nsmul_eq_mul, ← mul_assoc, ← map_natCast (algebraMap F (Ad F)), ← map_mul, mul_inv_cancel₀ hn', map_one, one_mul]
    refine ⟨D • (algebraMap F (Ad F) (n : F)⁻¹ * x), den _ fun z _ => all _ (fun a => ?_) z, ?_⟩
    · rw [← mul_assoc, ← map_mul]; exact h _
    · rw [smul_comm, hn1]
  have e : x = algebraMap F (Ad F) (D : F)⁻¹ * (D • x) := by
    rw [nsmul_eq_mul, ← mul_assoc, ← map_natCast (algebraMap F (Ad F)), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 hD.ne'), map_one, one_mul]
  rw [e, hD0, mul_zero]
open UnitaryShimuraModels.Un in
theorem exists_rationalAdele_character_eq (c : UnitarySimilitudeSetting F) (ζ ζ' : Multiplicative UnitaryShimuraModels.RatModInt →* ℂˣ) (h : Function.Injective ζ) :
    ∃ ν ∈ UnitarySimilitudeShimura.RationalFiniteAdeles F, ∀ a, ζ (ofAdd (c.χ (ν * a))) = ζ' (ofAdd (c.χ a)) := by
  classical
  choose! n hn using fun (m : ℕ) (hm : 0 < m) => zeta_cmp ζ ζ' h hm
  obtain ⟨ν, h1, h2⟩ := lim (hat_cpt (E := F)) (fun m => (n m : Ad F)) fun m l hm hl => by
    have e := h ((hn (m * l) (Nat.mul_pos hm hl) _ (by rw [mul_comm, mul_smul, ratModInt_nsmul_inv hm, smul_zero])).trans
      (hn m hm _ (ratModInt_nsmul_inv hm)).symm)
    obtain ⟨d, hd⟩ := ratModInt_dvd_of_zsmul_inv_eq_zero hm (i := n (m * l) - n m) (by rw [sub_smul, ofAdd.injective e, sub_self])
    exact ⟨d, intCast_mem (finiteIntegralAdeles F) d, by rw [sub_eq_iff_eq_add'.1 hd]; simp⟩
  refine ⟨ν, closure_mono ?_ h1, fun a => ?_⟩
  · rintro _ ⟨m, rfl⟩; exact intCast_mem (RingHom.range _) _
  obtain ⟨m, hm, ha⟩ := den_ad a
  obtain ⟨r, hr, rfl⟩ := h2 m hm
  rw [← hn m hm _ (by rw [← map_nsmul]; exact c.χ_int _ ha), add_mul, map_add, smul_mul_assoc, ← mul_smul_comm,
    c.χ_int _ (mul_mem (show r ∈ finiteIntegralAdeles F from hr) ha), _root_.add_zero, ← zsmul_eq_mul, map_zsmul]
theorem col_dot (N : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (k l : UnitaryLift.EvenUnitaryIndex 2) (t : F) :
    star (rationalToAdelicVector₂ (Pi.single k (1 : F))) ⬝ᵥ (N *ᵥ rationalToAdelicVector₂ (Pi.single l t)) = N k l * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) t := by
  have a1 : star (rationalToAdelicVector₂ (Pi.single k (1 : F) : UnitaryLift.EvenUnitaryIndex 2 → F)) = Pi.single k 1 := by
    funext i; rcases eq_or_ne i k with rfl | hi <;> simp [rationalToAdelicVector₂, *]
  have a2 : rationalToAdelicVector₂ (Pi.single l t : UnitaryLift.EvenUnitaryIndex 2 → F) = Pi.single l (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) t) := by
    funext i; rcases eq_or_ne i l with rfl | hi <;> simp [rationalToAdelicVector₂, *]
  rw [a1, a2, single_one_dotProduct]
  simp [Matrix.mulVec_single]
theorem levelStructureIsSimilitude_holds : LevelStructureIsSimilitude := by
  intro F _ _ _ c p u β hβ hf
  have hχ := chi_of c
  obtain ⟨ζ', hζ', h'⟩ := UnitaryShimuraModels.Un.ex_std u.hs
  obtain ⟨ν, n1, h1⟩ := exists_rationalAdele_character_eq c u.ζ ζ' u.hζ
  obtain ⟨ν', n2, h2⟩ := exists_rationalAdele_character_eq c ζ' u.ζ hζ'
  have e1 : ν * ν' = 1 := by
    rw [← sub_eq_zero]
    refine chi_zero hχ fun a => ?_
    rw [mul_sub, map_sub, sub_eq_zero, mul_one, mul_comm _ (ν * ν'), mul_assoc]
    exact ofAdd.injective (u.hζ ((h1 _).trans (h2 _)))
  set M := u.Wᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * u.W with hM
  set Bm := β.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) with hBm
  have dot1 : ∀ v v' : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F,
      star (u.W *ᵥ v) ⬝ᵥ (UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) *ᵥ (u.W *ᵥ v')) = star v ⬝ᵥ (M *ᵥ v') := fun v v' => by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  have dot2 : ∀ y y' : UnitaryLift.EvenUnitaryIndex 2 → F, star (rationalToAdelicVector₂ y) ⬝ᵥ (Bm *ᵥ rationalToAdelicVector₂ y') =
      algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (star y ⬝ᵥ (β *ᵥ y')) := fun y y' => by
    simp only [dotProduct, mulVec, rationalToAdelicVector₂, Pi.star_apply, Bm, Matrix.map_apply, map_sum, map_mul, ArithmeticGroupCohomology.alg_star]
  have key : ∀ y y', c.χ (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) c.ξ * (star (rationalToAdelicVector₂ y) ⬝ᵥ ((M - ν • Bm) *ᵥ rationalToAdelicVector₂ y'))) = 0 := fun y y' => by
    have z1 : u.ζ (ofAdd (c.D.ψ (c.eV.symm (u.W *ᵥ rationalToAdelicVector₂ y)) (c.eV.symm (u.W *ᵥ rationalToAdelicVector₂ y')))) =
        ζ' (ofAdd ((trF c.ξ β y y' : ℚ) : UnitaryShimuraModels.RatModInt)) := Units.ext (by rw [u.weil, hf, h'])
    have z2 := h1 (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (c.ξ * (star y ⬝ᵥ (β *ᵥ y'))))
    rw [c.χ_rat] at z2
    have z3 := ofAdd.injective (u.hζ (z1.trans z2.symm))
    rw [c.ψ_eq, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, dot1] at z3
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, dot2, mul_sub, map_sub, z3,
      sub_eq_zero, map_mul (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))]
    congr 1; ring
  have h0 : c.ξ ≠ 0 := fun h => by
    have := c.ξ_im (Classical.arbitrary _)
    simp [h] at this
  have N0 : M - ν • Bm = 0 := by
    refine Matrix.ext fun k l => ?_
    show (M - ν • Bm) k l = 0
    refine chi_zero hχ fun a => ?_
    have := key (Pi.single k 1) (Pi.single l (c.ξ⁻¹ * a))
    rw [col_dot, mul_left_comm, ← map_mul, mul_inv_cancel_left₀ h0, mul_comm] at this
    exact this
  refine ⟨⟨⟨ν, n1⟩, ⟨ν', n2⟩, Subtype.ext e1, Subtype.ext (by rw [mul_comm]; exact e1)⟩, ?_⟩
  exact sub_eq_zero.1 N0
end UniformisationExists₃
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Complex
noncomputable section
namespace MiddleDegreeVanishing
namespace UniformisationExists₃
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem isC (w : InfinitePlace F) : w.IsComplex := IsTotallyComplex.isComplex w
theorem span_place : ⊤ ≤ Submodule.span ℝ
    (Set.range fun i => (fun w : InfinitePlace F => w.embedding (integralBasis F i))) := by
  let T : mixedEmbedding.mixedSpace F →ₗ[ℝ] (InfinitePlace F → ℂ) :=
    LinearMap.pi fun w => (LinearMap.proj ⟨w, isC w⟩) ∘ₗ (LinearMap.snd ℝ _ _)
  have hT : ∀ i, T (mixedEmbedding.latticeBasis F i) = fun w : InfinitePlace F => w.embedding (integralBasis F i) :=
    fun i => by
      funext w
      simp only [T, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.snd_apply,
        mixedEmbedding.latticeBasis_apply, mixedEmbedding.mixedEmbedding_apply_isComplex]
  have sT : Function.Surjective T := fun t => ⟨(0, fun w => t w.1), by funext w; rfl⟩
  have e : Submodule.span ℝ (Set.range fun i => (fun w : InfinitePlace F => w.embedding (integralBasis F i))) =
      (⊤ : Submodule ℝ _).map T := by
    rw [← (mixedEmbedding.latticeBasis F).span_eq, Submodule.map_span, ← Set.range_comp]
    congr 2; funext i; exact (hT i).symm
  rw [e, Submodule.map_top, LinearMap.range_eq_top.2 sT]
theorem card_places : 2 * Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
  have h0 : InfinitePlace.nrRealPlaces F = 0 := nrRealPlaces_eq_zero_iff.2 inferInstance
  have h1 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces F
  have := InfinitePlace.card_add_two_mul_card_eq_rank F
  rw [h0, zero_add] at h1 this
  rw [h1, this]
abbrev bq : Module.Basis (Σ _ : UnitaryLift.EvenUnitaryIndex 2, Module.Free.ChooseBasisIndex ℤ (𝓞 F)) ℚ (UnitaryLift.EvenUnitaryIndex 2 → F) :=
  Pi.basis fun _ => integralBasis F
theorem archimedeanEmbeddingVector_add (y y' : UnitaryLift.EvenUnitaryIndex 2 → F) : archimedeanEmbeddingVector₂ (y + y') = archimedeanEmbeddingVector₂ y + archimedeanEmbeddingVector₂ y' := by
  funext w i; simp [archimedeanEmbeddingVector₂]
theorem archimedeanEmbeddingVector_zero : archimedeanEmbeddingVector₂ (0 : UnitaryLift.EvenUnitaryIndex 2 → F) = 0 := by funext w i; simp [archimedeanEmbeddingVector₂]
theorem archimedeanEmbeddingVector_rat_smul (q : ℚ) (y : UnitaryLift.EvenUnitaryIndex 2 → F) : archimedeanEmbeddingVector₂ (q • y) = q • archimedeanEmbeddingVector₂ y := by
  funext w i; simp only [archimedeanEmbeddingVector₂, Pi.smul_apply]; exact map_rat_smul w.embedding q (y i)
theorem span_archimedeanEmbeddingVector_basis : ⊤ ≤ Submodule.span ℝ (Set.range fun x => archimedeanEmbeddingVector₂ (bq (F := F) x)) := by
  set S := Submodule.span ℝ (Set.range fun x => archimedeanEmbeddingVector₂ (bq (F := F) x))
  let L : UnitaryLift.EvenUnitaryIndex 2 → (InfinitePlace F → ℂ) →ₗ[ℝ] (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) := fun k =>
    LinearMap.pi fun w => (LinearMap.single ℝ (fun _ : UnitaryLift.EvenUnitaryIndex 2 => ℂ) k) ∘ₗ LinearMap.proj w
  have hL : ∀ k t, L k t ∈ S := fun k t => by
    have ht : t ∈ Submodule.span ℝ (Set.range fun i => (fun w : InfinitePlace F => w.embedding (integralBasis F i))) :=
      span_place trivial
    refine (Submodule.map_span_le (L k) _ S).2 ?_ ⟨t, ht, rfl⟩
    rintro _ ⟨i, rfl⟩
    refine Submodule.subset_span ⟨⟨k, i⟩, ?_⟩
    funext w l
    rcases eq_or_ne l k with rfl | hl <;> simp [L, archimedeanEmbeddingVector₂, bq, Pi.basis_apply, *]
  intro v _
  have e : v = ∑ k, L k (fun w => v w k) := by
    funext w l
    simp [L, Finset.sum_apply, Pi.single_apply]
  rw [e]
  exact S.sum_mem fun k _ => hL k _
theorem realIsomorphismExtension_holds : RealIsomorphismExtension := by
  intro F _ _ _ c p u
  have hg : c.D.g = 2 * Module.finrank ℚ F := by
    rw [← c.D.rk, ← RingOfIntegers.rank]; congr 1; exact c.eO.toAddEquiv.toIntLinearEquiv.finrank_eq
  have c4 : Fintype.card (UnitaryLift.EvenUnitaryIndex 2) = 4 := rfl
  have cκ : Fintype.card (Σ _ : UnitaryLift.EvenUnitaryIndex 2, Module.Free.ChooseBasisIndex ℤ (𝓞 F)) = 4 * Module.finrank ℚ F := by
    rw [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, ← Module.finrank_eq_card_chooseBasisIndex,
      RingOfIntegers.rank, smul_eq_mul, c4]
  have cP : Module.finrank ℝ (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) = 4 * Module.finrank ℚ F := by
    rw [Module.finrank_pi_fintype ℝ]
    simp only [Module.finrank_pi_fintype ℝ, Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, c4]
    rw [← card_places]; ring
  have cG : Module.finrank ℝ (Fin c.D.g → ℂ) = 4 * Module.finrank ℚ F := by
    rw [Module.finrank_pi_fintype ℝ]
    simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hg]; ring
  have top : ∀ y : UnitaryLift.EvenUnitaryIndex 2 → F, y ∈ Submodule.span ℚ (Set.range (bq (F := F))) := fun y => by
    rw [Module.Basis.span_eq]; trivial
  have spG : ⊤ ≤ Submodule.span ℝ (Set.range fun x => u.j (bq (F := F) x)) := by
    set S := Submodule.span ℝ (Set.range fun x => u.j (bq (F := F) x))
    have jy : ∀ y : UnitaryLift.EvenUnitaryIndex 2 → F, u.j y ∈ S := fun y => by
      induction top y using Submodule.span_induction with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; exact Submodule.subset_span ⟨i, rfl⟩
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
      | smul q x _ hx => rw [map_rat_smul]; exact S.smul_of_tower_mem q hx
    obtain ⟨b₀, hb⟩ := u.h.lat
    rw [← b₀.span_eq]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨y, hy⟩ := u.surj (b₀ i) (by rw [hb]; exact Submodule.subset_span ⟨i, rfl⟩)
    rw [← hy]; exact jy y
  let bP := basisOfTopLeSpanOfCardEqFinrank (fun x => archimedeanEmbeddingVector₂ (bq (F := F) x)) span_archimedeanEmbeddingVector_basis (by rw [cκ, cP])
  let bG := basisOfTopLeSpanOfCardEqFinrank (fun x => u.j (bq (F := F) x)) spG (by rw [cκ, cG])
  have hP : ∀ x, bP x = archimedeanEmbeddingVector₂ (bq (F := F) x) := fun x =>
    congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ _ _) x
  have hG : ∀ x, bG x = u.j (bq (F := F) x) := fun x =>
    congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ _ _) x
  refine ⟨bP.equiv bG (Equiv.refl _), fun y => ?_⟩
  induction top y using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [← hP, Module.Basis.equiv_apply, Equiv.refl_apply, hG]
  | zero => rw [archimedeanEmbeddingVector_zero]; simp
  | add x y _ _ hx hy => rw [archimedeanEmbeddingVector_add, map_add, map_add, hx, hy]
  | smul q x _ hx => rw [archimedeanEmbeddingVector_rat_smul, map_rat_smul, hx, map_rat_smul]
end UniformisationExists₃
end MiddleDegreeVanishing
end
end
section
noncomputable section
namespace MiddleDegreeVanishing
theorem uniformisationExists_of_landherr (land : LandherrRankFour) (un0 : _root_.UnitaryShimuraModels.DifferentialInducesHom) (un : UnitarySimilitudeShimura.AbelianUniformisation) (ent : MiddleDegreeVanishing.SG.Entry) : MiddleDegreeVanishing.UniformisationExists₃ :=
  UniformisationExists₃.uniformisationExists_of_steps land (UniformisationExists₃.pointAnalyticDataExists_of un0 un ent) UniformisationExists₃.riemannFormIsTraceForm_holds₂ UniformisationExists₃.levelStructureIsSimilitude_holds UniformisationExists₃.realIsomorphismExtension_holds UniformisationExists₃.kottwitzRiemannSignature_holds
end MiddleDegreeVanishing
end
end
