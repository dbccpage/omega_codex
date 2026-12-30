import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.SystemPieces
import Gln.ArtinConjecture.GaloisFields.Adeles.Conjugation.Involution
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.GaussIntegral
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter
open NumberField.InfinitePlace.Completion
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ComplexPlaceAdditiveCharacter
open DworkFamily.St ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGaloisProofs.a12_conj
variable {k : Fld} [NumberField k] [IsCMField k]
set_option linter.unusedSectionVars false

theorem infiniteAdeleInclusion_add (x y : InfiniteAdeleRing k) : inI (x + y) = inI x + inI y :=
  Prod.ext rfl (add_zero 0).symm
theorem finiteAdeleInclusion_add (x y : FiniteAdeleRing (𝓞 k) k) : inF (x + y) = inF x + inF y :=
  Prod.ext (add_zero 0).symm rfl

theorem exists_mult (ψ : AddChar (RamanujanSelberg.Ad k) Circle) (hc : Continuous ψ) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ q : 𝓞 k, ψ (inF (algebraMap k _ ((m : k) * q))) = 1 := by
  let F : AutomorphicRepresentationsGL.FiniteAdeles₄ k × AutomorphicRepresentationsGL.FiniteAdeles₄ k → ℂ := fun p => (ψ (inF (p.1 * p.2)) : ℂ)
  have hF : Continuous F := continuous_subtype_val.comp (hc.comp (continuous_finite_inclusion.comp continuous_mul))
  have hmem : {p : AutomorphicRepresentationsGL.FiniteAdeles₄ k × AutomorphicRepresentationsGL.FiniteAdeles₄ k | ‖F p - 1‖ < 1} ∈ nhdsSet (({0} : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ k)) ×ˢ (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ k : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ k))) := by
    refine (isOpen_lt (by fun_prop) continuous_const).mem_nhdsSet.2 ?_
    rintro ⟨a, z⟩ ⟨ha, -⟩
    rw [Set.mem_singleton_iff] at ha
    subst ha
    have h0 : inF (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ k) = 0 := rfl
    show ‖F (0, z) - 1‖ < 1
    simp only [F, zero_mul, h0, AddChar.map_zero_eq_one, Circle.coe_one, sub_self, norm_zero, zero_lt_one]
  obtain ⟨U, V, hU, hV, hU0, hV0, hUV⟩ := generalized_tube_lemma isCompact_singleton (AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄ (K := k))
    (isOpen_lt (by fun_prop : Continuous fun p => ‖F p - 1‖) continuous_const) (subset_of_mem_nhdsSet hmem)
  have hU0' : (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ k) ∈ U := hU0 rfl
  have htriv : ∀ y ∈ U, ∀ z ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ k, ψ (inF (y * z)) = 1 := fun y hy z hz => by
    refine Circle.ext (AdelicSymplecticBasics.no_small (Circle.norm_coe _) fun j => ?_)
    have h := hUV (Set.mk_mem_prod hy (hV0 (nsmul_mem hz j)))
    change ‖F (y, j • z) - 1‖ < 1 at h
    have e : inF (y * (j • z)) = j • inF (y * z) := by
      rw [mul_smul_comm]
      exact map_nsmul (AddMonoidHom.mk' inF finiteAdeleInclusion_add) j (y * z)
    simp only [F, e, AddChar.map_nsmul_eq_pow, Circle.coe_pow] at h
    exact h
  obtain ⟨W, hW, hWU⟩ : ∃ W ∈ 𝓝 (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ k), ∀ a ∈ W, ∀ b ∈ W, a - b ∈ U := by
    have : Tendsto (fun p : AutomorphicRepresentationsGL.FiniteAdeles₄ k × AutomorphicRepresentationsGL.FiniteAdeles₄ k => p.1 - p.2) (𝓝 (0, 0)) (𝓝 0) := by
      have := (continuous_sub (G := AutomorphicRepresentationsGL.FiniteAdeles₄ k)).tendsto (0, 0)
      simpa using this
    have h := this (hU.mem_nhds hU0')
    rw [nhds_prod_eq, Filter.mem_map, Filter.mem_prod_iff] at h
    obtain ⟨A, hA, B, hB, hAB⟩ := h
    exact ⟨A ∩ B, inter_mem hA hB, fun a ha b hb => hAB (Set.mk_mem_prod ha.1 hb.2)⟩
  obtain ⟨t, -, ht⟩ := (AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄ (K := k)).elim_nhds_subcover (fun x => {y | y - x ∈ W}) fun x _ =>
    ((continuous_sub_right x).tendsto x).eventually (by rw [sub_self]; exact hW)
  have hn : ∀ n : ℕ, ∃ x : t, (n : AutomorphicRepresentationsGL.FiniteAdeles₄ k) - x.1 ∈ W := fun n => by
    have h := ht (natCast_mem (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ k) n)
    simp only [Set.mem_iUnion] at h
    obtain ⟨x, hx, h⟩ := h
    exact ⟨⟨x, hx⟩, h⟩
  choose f hf using hn
  obtain ⟨a, b, hab, hfe⟩ := Finite.exists_ne_map_eq_of_infinite f
  refine ⟨(a : ℤ) - b, sub_ne_zero.2 (by exact_mod_cast hab), fun q => ?_⟩
  have hd := hWU _ (hf a) _ (hfe ▸ hf b)
  rw [sub_sub_sub_cancel_right] at hd
  have hq : algebraMap k (AutomorphicRepresentationsGL.FiniteAdeles₄ k) (q : k) ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ k := fun v => by
    rw [AutomorphicRepresentationsGL.ev_alg]; exact SymplecticTransfer.norm_toCompletion_integer_le_one q
  have := htriv _ hd _ hq
  rw [map_mul]
  simpa using this

theorem norm_alg (v : InfinitePlace k) (a : k) : ‖(algebraMap k (InfiniteAdeleRing k) a) v‖ = v a := by
  change ‖algebraMap k v.Completion a‖ = v a
  rw [← (isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _)]
  simp [InfinitePlace.norm_embedding_eq]

theorem single_ne (ψ : AddChar (RamanujanSelberg.Ad k) Circle) (hc : Continuous ψ) (hne : ψ ≠ 1)
    (htr : ∀ a : k, ψ (algebraMap k _ a) = 1) (w : InfinitePlace k) :
    ∃ x : w.Completion, ψ (inI (Pi.single w x)) ≠ 1 := by
  by_contra! hw
  apply hne
  obtain ⟨m, hm, hfin⟩ := exists_mult ψ hc
  have hsum : ∀ a : k, ψ (inI (algebraMap k _ a)) * ψ (inF (algebraMap k _ a)) = 1 := fun a => by
    rw [← AddChar.map_add_eq_mul]
    exact (congrArg ψ (split_eq (algebraMap k (RamanujanSelberg.Ad k) a))).symm.trans (htr a)
  have hlat : ∀ q : 𝓞 k, ψ (inI (algebraMap k _ ((m : k) * q))) = 1 := fun q => by
    have := hsum ((m : k) * q)
    rwa [hfin q, mul_one] at this
  obtain ⟨u, hu⟩ := NumberField.Units.dirichletUnitTheorem.exists_unit k w
  have hulog : ∀ v : InfinitePlace k, v ≠ w → v ((u : 𝓞 k) : k) < 1 := fun v hv =>
    (Real.log_neg_iff (InfinitePlace.pos_iff.2 (by simp))).1 (hu v hv)
  have hinf : ∀ a : k, ψ (inI (algebraMap k _ a)) = 1 := fun a => by
    let b := integralBasis k
    let U : k := ((u : 𝓞 k) : k)
    have hU : U ≠ 0 := by simp [U]
    let r : ℕ → Module.Free.ChooseBasisIndex ℤ (𝓞 k) → ℚ := fun n i => b.repr (a / U ^ n) i
    let q : ℕ → 𝓞 k := fun n => ∑ i, ⌊r n i / (m : ℚ)⌋ • RingOfIntegers.basis k i
    let e : ℕ → k := fun n => a / U ^ n - (m : k) * q n
    have hb : ∀ v : InfinitePlace k, ∀ n, v (e n) ≤ ∑ i, |(m : ℝ)| * v (b i) := fun v n => by
      have he : e n = ∑ i, (((r n i - m * (⌊r n i / (m : ℚ)⌋ : ℚ)) : ℚ) : k) * b i := by
        have h1 : a / U ^ n = ∑ i, ((r n i : ℚ) : k) * b i := by
          conv_lhs => rw [← b.sum_repr (a / U ^ n)]
          simp [r, Rat.smul_def]
        simp only [e, q]
        rw [h1, show (((∑ i, ⌊r n i / (m : ℚ)⌋ • RingOfIntegers.basis k i) : 𝓞 k) : k) =
          ∑ i, ((⌊r n i / (m : ℚ)⌋ • RingOfIntegers.basis k i : 𝓞 k) : k) from map_sum (algebraMap (𝓞 k) k) _ _,
          Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [b, integralBasis_apply, zsmul_eq_mul]
        ring
      rw [he, ← InfinitePlace.norm_embedding_eq, map_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [map_mul, norm_mul, InfinitePlace.norm_embedding_eq v (b i), map_ratCast]
      refine mul_le_mul_of_nonneg_right ?_ (apply_nonneg _ _)
      rw [Complex.norm_ratCast]
      have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm
      have key : |r n i - m * (⌊r n i / (m : ℚ)⌋ : ℚ)| ≤ |(m : ℚ)| := by
        have e1 : r n i - m * (⌊r n i / (m : ℚ)⌋ : ℚ) = m * Int.fract (r n i / m) := by
          rw [Int.fract, mul_sub, mul_div_cancel₀ _ hmq]
        rw [e1, abs_mul, Int.abs_fract]
        exact mul_le_of_le_one_right (abs_nonneg _) (Int.fract_lt_one _).le
      exact_mod_cast key
    let y : ℕ → InfiniteAdeleRing k := fun n => Function.update (algebraMap k _ (U ^ n * e n)) w 0
    have hy : Tendsto y atTop (𝓝 0) := by
      refine tendsto_pi_nhds.mpr fun v => ?_
      by_cases hv : v = w
      · subst hv
        simp only [y, Function.update_self]
        exact tendsto_const_nhds
      · simp only [y, Function.update_of_ne hv]
        refine squeeze_zero_norm (a := fun n => v U ^ n * ∑ i, |(m : ℝ)| * v (b i)) (fun n => ?_) ?_
        · change ‖(algebraMap k (InfiniteAdeleRing k) (U ^ n * e n)) v‖ ≤ _
          rw [norm_alg, map_mul, map_pow]
          exact mul_le_mul_of_nonneg_left (hb v n) (pow_nonneg (apply_nonneg _ _) _)
        · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (apply_nonneg v U) (hulog v hv)).mul_const _
    have hconst : ∀ n, ψ (inI (y n)) = ψ (inI (algebraMap k _ a)) := fun n => by
      have e1 : algebraMap k (InfiniteAdeleRing k) (U ^ n * e n) =
          y n + (show InfiniteAdeleRing k from Pi.single w ((algebraMap k (InfiniteAdeleRing k) (U ^ n * e n)) w)) := by
        funext v
        change _ = y n v + _
        by_cases hv : v = w
        · subst hv; simp [y]
        · change _ = _ + (Pi.single w _ : (j : InfinitePlace k) → j.Completion) v
          rw [Pi.single_eq_of_ne hv, add_zero]
          exact (Function.update_of_ne hv _ _).symm
      have e2 : a = U ^ n * e n + (m : k) * (((u : 𝓞 k) ^ n * q n : 𝓞 k) : k) := by
        simp only [e, U, map_mul, map_pow]
        field_simp
        ring
      conv_rhs => rw [e2, map_add, infiniteAdeleInclusion_add, AddChar.map_add_eq_mul, hlat, mul_one, e1, infiniteAdeleInclusion_add,
        AddChar.map_add_eq_mul, hw, mul_one]
    have h0 : inI (0 : InfiniteAdeleRing k) = 0 := Prod.ext rfl rfl
    have := ((hc.comp continuous_infinite_inclusion).tendsto 0).comp hy
    simp only [Function.comp_def, hconst, h0, AddChar.map_zero_eq_one] at this
    exact tendsto_nhds_unique tendsto_const_nhds this
  have hF : ∀ y, ψ (inF y) = 1 := fun y => congrFun
    (AutomorphicRepresentationsGL.strongApproximation_finiteAdeles.equalizer (hc.comp continuous_finite_inclusion) continuous_const (g := fun y => ψ (inF y)) (h := fun _ => 1)
      (funext fun a => by have := hsum a; rwa [hinf a, one_mul] at this)) y
  have hI : ∀ x, ψ (inI x) = 1 := fun x => congrFun
    ((InfiniteAdeleRing.denseRange_algebraMap k).equalizer (g := fun x => ψ (inI x)) (h := fun _ => 1)
      (hc.comp continuous_infinite_inclusion) continuous_const (funext hinf)) x
  ext x
  rw [split_eq x, AddChar.map_add_eq_mul, hI, hF, mul_one, AddChar.one_apply]

theorem tau_star (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : IsConj c) (v : InfinitePlace k)
    (x : InfiniteAdeleRing k) : extensionEmbedding v (tau c x v) = star (extensionEmbedding v (x v)) := by
  have hE : Continuous (extensionEmbedding v) := (isometry_extensionEmbedding v).continuous
  refine congrFun ((InfiniteAdeleRing.denseRange_algebraMap k).equalizer
    (g := fun x => extensionEmbedding v (tau c x v)) (h := fun x => star (extensionEmbedding v (x v)))
    (hE.comp ((continuous_apply v).comp (tau_cont c hc)))
    (continuous_star.comp (hE.comp (continuous_apply v))) (funext fun a => ?_)) x
  simp only [Function.comp_apply]
  rw [tau_alg c hc]
  change extensionEmbedding v (algebraMap k v.Completion _) = star (extensionEmbedding v (algebraMap k v.Completion a))
  simp [IsCMField.complexEmbedding_complexConj]

theorem complexComponent_continuous_ne_one_trivial_on_real (g : GlobalChoices k) (w : InfinitePlace k) :
    Continuous (ArtinGalois.AutomorphicHeckeAnalysis.Sx.complexPlaceAddChar g w) ∧ ArtinGalois.AutomorphicHeckeAnalysis.Sx.complexPlaceAddChar g w ≠ 1 ∧ ∀ x : ℝ, ArtinGalois.AutomorphicHeckeAnalysis.Sx.complexPlaceAddChar g w (x : ℂ) = 1 := by
  let E := ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
  have hW : ∀ z : ℂ, ArtinGalois.AutomorphicHeckeAnalysis.Sx.complexPlaceAddChar g w z = g.ψ (inI (Pi.single w (E.symm z))) := fun z => rfl
  have hcont : Continuous g.ψ := g.hψ.1 0 ▸ (g.Z 0).cont
  have hEc : Continuous E.symm :=
    (isometryEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm.continuous
  refine ⟨?_, ?_, fun x => ?_⟩
  · rw [show ⇑(ArtinGalois.AutomorphicHeckeAnalysis.Sx.complexPlaceAddChar g w) = fun z => g.ψ (inI (Pi.single w (E.symm z))) from funext hW]
    exact hcont.comp (continuous_infinite_inclusion.comp ((continuous_single w).comp hEc))
  · intro h
    obtain ⟨x, hx⟩ := single_ne g.ψ hcont (g.hψ.1 0 ▸ (g.Z 0).ne) (g.hψ.1 0 ▸ (g.Z 0).triv) w
    have := DFunLike.congr_fun h (E x)
    rw [hW, E.symm_apply_apply, AddChar.one_apply] at this
    exact hx this
  · rw [hW]
    refine g.hψ.2 _ ?_
    refine (map_inI g.c g.hc _).trans (congrArg inI ?_)
    funext v
    apply (extensionEmbedding v).injective
    refine (tau_star g.c g.hc v _).trans ?_
    by_cases hv : v = w
    · subst hv
      have h1 : extensionEmbedding v (E.symm (x : ℂ)) = (x : ℂ) := E.apply_symm_apply _
      simp [h1]
    · simp [Pi.single_eq_of_ne hv]

end ArtinGaloisProofs.ComplexPlaceAdditiveCharacter

theorem ArtinGalois.AutomorphicHeckeAnalysis.Sy.complexComponent_addChar_properties_holds : ArtinGalois.AutomorphicHeckeAnalysis.Sy.YPsiP := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Sy.YPsiP
  intro _ _ _ k _ _ _ g w
  exact ArtinGaloisProofs.ComplexPlaceAdditiveCharacter.complexComponent_continuous_ne_one_trivial_on_real g w
