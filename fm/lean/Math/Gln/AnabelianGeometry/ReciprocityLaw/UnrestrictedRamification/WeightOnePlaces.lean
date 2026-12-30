import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.WeightOneForm
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.CurvePlaceCompletion

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong.WeightOne
open Filter Topology Weights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal (padicAbsGaloisGroup padicAbsGalois_smul_algebraMap galoisExtendCompletion_continuous)
open AbsoluteGrothendieck.L0 (chi)

variable {K : Type} [Field K] {X : Extension K} {p : ℕ} [Fact p.Prime]
  {ι κ : AlgebraicClosure K →+* PadicAlgCl p}

open Polynomial in
theorem exists_conjugate [NumberField K] {v : Place K} (j j' : K →+* PadicAlgCl p)
    (h : ∀ x ∈ v.asIdeal, ‖j x‖ < 1) (h' : ∀ x ∈ v.asIdeal, ‖j' x‖ < 1) :
    ∃ t : padicAbsGaloisGroup p, ∀ x, t (j' x) = j x := by
  let i := IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]
  obtain ⟨J, hJ, hu⟩ := CurvePlace.exists_extension v (i.toRingHom.comp j) (by simpa [i] using h)
  obtain ⟨J', hJ', hu'⟩ := CurvePlace.exists_extension v (i.toRingHom.comp j') (by simpa [i] using h')
  have hc : IsClosed (Set.range (J.prod J')) := (IsUniformInducing.of_comp
    (hu.uniformContinuous.prodMk hu'.uniformContinuous) uniformContinuous_fst hu).isComplete_range.isClosed
  let A : Subalgebra ℚ_[p] (ℂ_[p] × ℂ_[p]) := ⟨(J.prod J').rangeS, fun c =>
    (Padic.denseRange_ratCast p).induction_on c (hc.preimage (continuous_algebraMap ℚ_[p] _))
      fun q => ⟨q, by simp only [RingHom.prod_apply, Prod.algebraMap_apply, map_ratCast]⟩⟩
  let b := Field.powerBasisOfFiniteOfSeparable ℚ K
  have hb : (i (j b.gen), i (j' b.gen)) ∈ A := ⟨_, Prod.ext (hJ _) (hJ' _)⟩
  obtain ⟨y, hy⟩ := Algebra.adjoin_singleton_le hb
    (aeval_mem_adjoin_singleton ℚ_[p] _ (p := minpoly ℚ_[p] (j b.gen)))
  simp only [aeval_prod_apply, aeval_algHom_apply, minpoly.aeval, map_zero, RingHom.prod_apply,
    Prod.mk.injEq, map_eq_zero] at hy
  obtain ⟨t, ht⟩ := minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic (j b.gen))
    ((map_eq_zero i).1 (hy.2.symm.trans (by rw [hy.1, map_zero])))
  exact ⟨t, AlgHom.congr_fun (b.algHom_ext (f := (t.toRingHom.comp j').toRatAlgHom)
    (g := j.toRatAlgHom) ht)⟩

theorem exists_conjugate_of_induces [NumberField K] {v : Place K} (hι : Induces ι v)
    (hκ : Induces κ v) : ∃ (σ : GaloisGroup K) (t : padicAbsGaloisGroup p), ∀ y, ι (σ y) = t (κ y) := by
  obtain ⟨t, ht⟩ := exists_conjugate (ι.comp (algebraMap K _)) (κ.comp (algebraMap K _)) hι hκ
  let _ := ι.toAlgebra
  let _ := (ι.comp (algebraMap K _)).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) (PadicAlgCl p) := .of_algebraMap_eq' rfl
  let f : AlgebraicClosure K →ₐ[K] PadicAlgCl p := ⟨t.toRingHom.comp κ, ht⟩
  exact ⟨f.restrictNormal' _, t, f.restrictNormal_commutes (AlgebraicClosure K)⟩

variable (Y : X.Level)

def toGeometric : Y.proj.ker →* X.Δ :=
  .mk' (fun x => ⟨x.1.1, (Y.mem_ker_proj _).1 x.2⟩) fun _ _ => rfl

theorem isOpenEmbedding_toGeometric : IsOpenEmbedding (toGeometric Y) := by
  have h : Set.range (toGeometric Y) = Subtype.val ⁻¹' (Y.R : Set X.E) := Set.ext fun x =>
    ⟨by rintro ⟨x, rfl⟩; exact x.1.2, fun h => ⟨⟨⟨x, h⟩, (Y.mem_ker_proj _).2 x.2⟩, rfl⟩⟩
  have : IsEmbedding fun x : Y.proj.ker => x.1.1 := IsEmbedding.subtypeVal.comp .subtypeVal
  exact ⟨IsEmbedding.subtypeVal.of_comp_iff.1 this, h ▸ Y.R.isOpen.preimage continuous_subtype_val⟩

variable (κ) in
structure IsWeightOneClass (ψ : Y.proj.ker → ℂ_[p]) : Prop where
  isClass : IsClass ∅ ψ
  ne_zero : ψ ≠ 0
  conj : ∀ (e : localGroup X κ) (he : e.1.1 ∈ Y.R) x,
    ψ (MulAut.conjNormal ⟨_, he⟩ x) = chi p e.1.2 * e.1.2 • ψ x

theorem exists_isWeightOneClass [NumberField K] {v : Place K} (hι : Induces ι v) (hκ : Induces κ v)
    (h : AbsoluteGrothendieck.CharacterOnH2FromWeights.W1E p (localProj X ι)) :
    ∃ R : OpenSubgroup X.E, ∀ Y : X.Level, Y.R ≤ R → ∃ ψ, IsWeightOneClass κ Y ψ := by
  obtain ⟨d, t, ht⟩ := X.surjective.exists.1 (exists_conjugate_of_induces hι hκ)
  obtain ⟨V, ψ, U, hV, hU, h0, hψ, h⟩ := h
  replace hψ : IsClass ∅ ψ := ⟨hψ.1, hψ.2, by simp⟩
  obtain ⟨W, hW, hWV⟩ := (mem_nhds_subtype _ _ _).1 (hV.mem_nhds V.one_mem)
  obtain ⟨R, hR⟩ := (eventually_localGroup X ι).1 (inter_mem hW (hU.mem_nhds U.one_mem))
  have hd : Continuous (MulAut.conj d) := IsTopologicalGroup.continuous_conj d
  refine ⟨R.comap (MulAut.conj d).toMonoidHom hd, fun Y hY => ?_⟩
  obtain ⟨k, hc, hk⟩ : ∃ k : Y.proj.ker →* V, Continuous k ∧ ∀ x, (k x).1.1.1.1 = d * x.1.1 * d⁻¹ :=
    ⟨((localKerEquiv X ι).symm.toMonoidHom.comp ((MulAut.conjNormal d).toMonoidHom.comp
      (toGeometric Y))).codRestrict V fun x => hWV (hR _ (by exact hY x.1.2)).1,
      ((localKerEquiv X ι).symm.continuous.comp ((hd.comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)).subtype_mk _, fun _ => rfl⟩
  refine ⟨fun x => t⁻¹ • ψ (k x), ⟨(galoisExtendCompletion_continuous t⁻¹).comp (hψ.1.comp hc),
    fun x y => by rw [map_mul, hψ.2]; exact smul_add t⁻¹ _ _, by simp⟩,
    fun e => h0 (funext fun u => ?_), fun e he x => ?_⟩
  · let x := MulAut.conjNormal d⁻¹ (localKerEquiv X ι u)
    obtain ⟨n, hn, -, hx⟩ :=
      Y.R.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite x.1
    obtain ⟨y, hy⟩ : ∃ y, k y = u ^ (n : ℤ) := ⟨⟨⟨_, hx⟩, (Y.mem_ker_proj _).2 (x ^ n).2⟩,
      Subtype.ext <| Subtype.ext <| localInclusion_injective X ι <| (hk _).trans <|
        conj_pow.symm.trans (by simp [x, mul_assoc])⟩
    have := (smul_eq_zero_iff_eq t⁻¹).1 (congrFun e y)
    rw [hy, hψ.map_zpow] at this
    simpa [hn.ne'] using this
  · let e' : localGroup X ι := ⟨(d * e.1.1 * d⁻¹, t * e.1.2 * t⁻¹),
      (X.proj d).surjective.forall.2 fun y => by simp [ht, e.2 y]⟩
    obtain ⟨_, h⟩ := h e' (hR e' (hY he)).2 (k x) (k (MulAut.conjNormal ⟨_, he⟩ x))
      (localInclusion_injective X ι (by simp [hk, e', mul_assoc]))
    have hχ : t⁻¹ • chi p (t * e.1.2 * t⁻¹) = chi p e.1.2 := by
      rw [chi, map_mul, map_mul, map_inv, mul_inv_cancel_comm]
      exact padicAbsGalois_smul_algebraMap t⁻¹ _
    refine (congrArg (t⁻¹ • ·) h).trans ((smul_mul' t⁻¹ _ _).trans (congrArg₂ (· * ·) hχ ?_))
    exact (smul_smul t⁻¹ _ _).trans <|
      (congrArg (· • ψ (k x)) (by simp [e', mul_assoc])).trans (mul_smul e.1.2 t⁻¹ _)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong.WeightOne
