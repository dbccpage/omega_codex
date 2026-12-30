import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.MultiplierForm
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Abelian
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.CuspForms
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Frobenius
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.HomologyCyclotomic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
open NumberField Filter Topology Matrix

variable {p : ℕ} [Fact p.Prime] {P : DeRhamRing p}

namespace Multiplier
variable {L : Type} [Field L] {η : GaloisGroup L →* ℚ_[p]} {e : AlgebraicClosure L →+* PadicAlgCl p}

variable (p L) in
def globalCyclotomic : GaloisGroup L →* ℚ_[p] :=
  (PadicInt.Coe.ringHom.toMonoidHom.comp (Units.coeHom _)).comp
    ((cyclotomicCharacter (AlgebraicClosure L) p).comp (MulSemiringAction.toRingAut _ _))

theorem globalCyclotomic_apply (σ : GaloisGroup L) :
    globalCyclotomic p L σ = ((cyclotomicCharacter _ p σ.toRingEquiv : ℤ_[p]) : ℚ_[p]) := rfl

theorem continuous_globalCyclotomic : Continuous (globalCyclotomic p L) :=
  (continuous_subtype_val : Continuous ((↑) : ℤ_[p] → ℚ_[p])).comp
    ((Units.continuous_val (M := ℤ_[p])).comp (cyclotomicCharacter.continuous p L _))

def ofCharacter (hη : Continuous η) : GaloisGroup L →ₜ* GL (Fin 1) ℚ_[p] where
  toMonoidHom := ((algebraMap ℚ_[p] (Matrix (Fin 1) (Fin 1) ℚ_[p])).toMonoidHom.comp η).toHomUnits
  continuous_toFun :=
    have h := (continuous_algebraMap ℚ_[p] (Matrix (Fin 1) (Fin 1) ℚ_[p])).comp hη
    Units.continuous_iff.2 ⟨h, h.comp continuous_inv⟩

@[simp] theorem ofCharacter_apply (hη : Continuous η) (σ : GaloisGroup L) (i j : Fin 1) :
    (ofCharacter hη σ).val i j = η σ := by
  obtain rfl := Subsingleton.elim i j
  exact diagonal_apply_eq _ i

variable [NumberField L]

theorem isDeRham_ofCharacter (tate : AxSenTate p) (lifting : Lifting P) (hη : Continuous η)
    (h : HasWeight η e 0) : P.IsDeRham (localRep (ofCharacter hη) e) := by
  obtain ⟨G, res, hres, -⟩ := exists_decomposition e
  refine (lifting.criterion _ G _ (isRep_localRep _ e fun g hg => ⟨_, hres ⟨g, hg⟩⟩)).2
    ⟨?_, fun z hz => ⟨0, ?_, by simp [DeRhamRing.action]⟩⟩
  · obtain ⟨z, hz, h⟩ := h
    refine Submodule.eq_top_iff'.2 fun x => Submodule.mem_sup_left ?_
    rw [show x = (x 0 / z) • fun _ => z by simp [funext_iff, hz]]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    filter_upwards [h, G.mem_nhds_one] with g h hg
    ext i
    simpa [action, localRep_eq _ (hres ⟨g, hg⟩)] using h _ (hres ⟨g, hg⟩)
  · suffices z 0 = 0 by simp [funext_iff, this]
    by_contra hz₀
    refine zero_ne_one (h.unique tate ⟨z 0, hz₀, ?_⟩)
    filter_upwards [G.mem_nhds_one] with g hg σ hσ
    simpa [action, localRep_eq _ hσ] using congrFun (hz g hg) 0

theorem scalar_or_isAbelianRep (fontaineMazur : FontaineMazur P)
    (subquotients : SubquotientsAreDeRham P) {n N : ℕ} {ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[p]}
    (hram : ∀ᶠ v in cofinite, UnramifiedAt ρ v) (hρ : ∀ e, P.IsDeRham (localRep ρ e))
    {t : AbelianCuspForms.Rep L p n} (hirr : AbelianCuspForms.Irreducible t)
    (ht : Galois.IsSubquotient t (Galois.extend ρ)) :
    (∃ U : Subgroup (GaloisGroup L), U.FiniteIndex ∧ ∃ w ≤ 1, ∀ σ ∈ U,
      (t σ).val = globalCyclotomic p L σ ^ (w : ℕ) • 1) ∨ Galois.IsAbelianRep t :=
  (subquotients L N n ρ t hρ ht).elim <| fontaineMazur L n t hirr <| hram.mono fun _ hv σ hσ =>
    Galois.Series.eq_one_of_isSubquotient ht (Units.ext (by simp [matrixOver, hv σ hσ]))

variable (η) in
structure IsWeightZero : Prop where
  continuous : Continuous η
  unramified : ∀ᶠ v : Place L in cofinite, ∀ σ, IsInertia v σ → η σ = 1
  weight : ∀ e, HasWeight η e 0

theorem IsWeightZero.inv (h : IsWeightZero η) : IsWeightZero (invMonoidHom.comp η) where
  continuous := (h.continuous.comp continuous_inv).congr (map_inv η)
  unramified := by simpa using h.unramified
  weight e := by
    obtain ⟨z, hz, h⟩ := h.weight e
    exact ⟨z⁻¹, inv_ne_zero hz, h.mono fun g h σ hσ => by
      simpa [smul_inv₀] using congrArg (·⁻¹) (h σ hσ)⟩

theorem IsWeightZero.finiteIndex_or (tate : AxSenTate p) (lifting : Lifting P)
    (fontaineMazur : FontaineMazur P) (subquotients : SubquotientsAreDeRham P)
    (pure : Step.AbelianPure) (h : IsWeightZero η) (ι : PadicAlgCl p →+* ℂ) :
    η.ker.FiniteIndex ∨
      ∀ᶠ v : Place L in cofinite, ∀ σ, IsFrobenius v σ → 1 < ‖ι (algebraMap _ _ (η σ))‖ := by
  have hq (v : Place L) : (1 : ℝ) < v.asIdeal.absNorm :=
    Nat.one_lt_cast.2 (NumberField.HeightOneSpectrum.one_lt_absNorm v)
  have : IsSimpleModule (PadicAlgCl p) (Fin 1 → PadicAlgCl p) :=
    isSimpleModule_iff_finrank_eq_one.2 (by simp)
  obtain ⟨U, hU, w, -, hw⟩ | hab := scalar_or_isAbelianRep fontaineMazur subquotients
    (ρ := ofCharacter h.continuous)
    (h.unramified.mono fun v hv σ hσ => by ext i j; simp [hv σ hσ, Subsingleton.elim i j])
    (fun e => isDeRham_ofCharacter tate lifting _ (h.weight e))
    ⟨one_pos, fun V _ => eq_bot_or_eq_top V⟩ (Galois.Series.isSubquotient_refl _)
  · replace hw (σ) (hσ : σ ∈ U) : η σ = globalCyclotomic p L σ ^ w :=
      (algebraMap ℚ_[p] (PadicAlgCl p)).injective <| by
        simpa only [Galois.extend_apply, matrixOver, map_apply, ofCharacter_apply,
          Matrix.smul_apply, one_apply_eq, Algebra.algebraMap_eq_smul_one]
          using congrFun₂ (hw σ hσ) 0 0
    obtain rfl | hw₀ := eq_or_ne w 0
    · exact .inl (Subgroup.finiteIndex_of_le (H := U) fun σ hσ => by simpa using hw σ hσ)
    refine .inr ((eventually_natCast_notMem L p).mono fun v hv σ hσ => ?_)
    obtain ⟨m, hm, -, hσU⟩ := U.exists_pow_mem_of_index_ne_zero hU.index_ne_zero σ
    have hχ : globalCyclotomic p L σ = v.asIdeal.absNorm := by
      rw [globalCyclotomic_apply, Reduction.Homology.cyclotomicCharacter_eq (θ := .id _) hv
        (s := σ.toRingEquiv) (fun _ => rfl) (.refl σ) hσ, PadicInt.coe_natCast]
    have hnorm := congrArg (fun x => ‖ι (algebraMap _ _ x)‖) (hw _ hσU)
    simp only [map_pow, norm_pow, hχ, map_natCast, Complex.norm_natCast] at hnorm
    rw [← one_lt_pow_iff_of_nonneg (norm_nonneg _) hm.ne', hnorm]
    exact one_lt_pow₀ (one_lt_pow₀ (hq v) hm.ne') hw₀
  · refine .inr ((pure L p 1 _ hab).mono fun v hv σ hσ => ?_)
    rw [(hv.2 σ hσ _ (by simp [charpoly, matrixOver])).2 ι]
    exact Real.lt_sqrt_of_sq_lt (by simpa only [one_pow] using hq v)

variable (L) in
private theorem infinite_place : Infinite (Place L) := by
  have (p : Nat.Primes) : ∃ v : Place L, Ideal.span {((p : ℕ) : ℤ)} = v.asIdeal.under ℤ := by
    have : Fact (p : ℕ).Prime := ⟨p.2⟩
    obtain ⟨v, hv, h⟩ :=
      Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) (.span {((p : ℕ) : ℤ)})
    exact ⟨⟨v, hv.isPrime, NeZero.ne v⟩, h.over⟩
  choose v hv using this
  refine .of_injective v fun p q h => Subtype.ext ?_
  have := hv p
  rw [h, ← hv, Ideal.span_singleton_eq_span_singleton] at this
  exact Int.associated_iff_natAbs.1 this

theorem IsWeightZero.finiteIndex (tate : AxSenTate p) (lifting : Lifting P)
    (fontaineMazur : FontaineMazur P) (subquotients : SubquotientsAreDeRham P)
    (pure : Step.AbelianPure) (h : IsWeightZero η) : η.ker.FiniteIndex := by
  obtain ⟨ι⟩ := Galois.nonempty_ringEquiv_complex p
  obtain h₁ | h₁ := h.finiteIndex_or tate lifting fontaineMazur subquotients pure ι
  · exact h₁
  obtain h₂ | h₂ := h.inv.finiteIndex_or tate lifting fontaineMazur subquotients pure ι
  · exact Subgroup.finiteIndex_of_le (H := (invMonoidHom.comp η).ker) fun σ => by simp
  have := infinite_place L
  obtain ⟨v, h₁, h₂⟩ := (h₁.and h₂).exists
  obtain ⟨σ, hσ⟩ := Galois.exists_isFrobenius v
  exact absurd (by simpa using h₂ σ hσ) (inv_lt_one_of_one_lt₀ (h₁ σ hσ)).not_gt

variable {n N : ℕ} {ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[p]}

theorem Duality.isWeightZero (D : Duality ρ) (hram : ∀ᶠ v in cofinite, UnramifiedAt ρ v)
    (h : ∀ e, HasWeight D.μ e 1) :
    IsWeightZero (invMonoidHom.comp (globalCyclotomic p L) * D.μ) where
  continuous := ((continuous_globalCyclotomic.comp continuous_inv).congr
    (map_inv (globalCyclotomic p L))).mul D.continuous
  unramified := by
    filter_upwards [hram, eventually_natCast_notMem L p] with v hv hp σ hσ
    change (globalCyclotomic p L σ)⁻¹ * D.μ σ = 1
    rw [D.eq_one σ (hv σ hσ), globalCyclotomic_apply, Reduction.Homology.cyclotomicCharacter_eq_one
      (θ := .id _) (s := σ.toRingEquiv) hp (fun _ => rfl) (.refl σ) hσ]
    simp
  weight e := by
    obtain ⟨z, hz, h⟩ := h e
    refine ⟨z, hz, h.mono fun g h σ hσ => ?_⟩
    have hχ : globalCyclotomic p L σ = cyclotomic g := (cyclotomic_eq hσ).symm
    simp [mul_smul, h σ hσ, hχ]

theorem exists_stable_lt {t : AbelianCuspForms.Rep L p n} (hn : 0 < n)
    (h : Galois.IsSubquotient t (Galois.extend ρ)) :
    ∃ W W' : Submodule (PadicAlgCl p) (Fin N → PadicAlgCl p), W < W' ∧
      (∀ σ, ∀ x ∈ W, matrixOver ρ _ σ *ᵥ x ∈ W) ∧ (∀ σ, ∀ x ∈ W', matrixOver ρ _ σ *ᵥ x ∈ W') ∧
      ∀ σ (c : ℚ_[p]), (t σ).val = c • 1 → ∀ x ∈ W', matrixOver ρ _ σ *ᵥ x - c • x ∈ W := by
  obtain ⟨V, π, hV, htop, hπ⟩ := h
  have : NeZero n := ⟨hn.ne'⟩
  simp only [Galois.extend_apply] at hπ
  refine ⟨V ⊓ LinearMap.ker π, V, ?_, fun σ x hx => ⟨hV σ x hx.1, ?_⟩, hV,
    fun σ c hc x hx => ⟨V.sub_mem (hV σ x hx) (V.smul_of_tower_mem c hx), ?_⟩⟩
  · rw [inf_lt_left, LinearMap.le_ker_iff_map, htop]
    exact top_ne_bot
  · simp [hπ σ x hx.1, LinearMap.mem_ker.1 hx.2]
  · simp [hπ σ x hx, hc, smul_mulVec]

end Multiplier

open Multiplier in
theorem abelianOfDeRham (tate : AxSenTate p) (lifting : Lifting P) (fontaineMazur : FontaineMazur P)
    (subquotients : SubquotientsAreDeRham P) (pure : Step.AbelianPure) : AbelianOfDeRham P := by
  intro L _ _ N ρ hram hdual hfinite hρ
  obtain ⟨r, n, s, hs, hprod⟩ := Galois.jordanHolder L p N (Galois.extend ρ)
  refine Galois.abelianProduct L p N r (Galois.extend ρ) n s (fun i => ?_) hprod
  refine (scalar_or_isAbelianRep fontaineMazur subquotients hram (fun e => (hρ e).1) (hs i).1
    (hs i).2).resolve_left fun ⟨U, hU, w, hw, hscalar⟩ => hfinite ?_
  obtain ⟨W, W', hlt, hW, hW', h⟩ := exists_stable_lt (hs i).1.1 (hs i).2
  obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 hw
  · exact ⟨W, W', U, hlt, hU, hW, hW', fun σ hσ => by simpa using h σ _ (hscalar σ hσ)⟩
  have : NeZero N := ⟨by rintro rfl; exact hlt.ne (Subsingleton.elim _ _)⟩
  obtain ⟨D⟩ := nonempty_duality hdual
  have hweight (e) : HasWeight D.μ e 1 := by
    obtain ⟨G, res, hres, -⟩ := exists_decomposition e
    exact D.hasWeight_one tate ((lifting.criterion N G _
      (isRep_localRep ρ e fun g hg => ⟨_, hres ⟨g, hg⟩⟩)).1 (hρ e).1).1 (hρ e).2
  have := (D.isWeightZero hram hweight).finiteIndex tate lifting fontaineMazur subquotients pure
  refine D.hasFiniteConstituent (U ⊓ (invMonoidHom.comp (globalCyclotomic p L) * D.μ).ker) hlt hW hW'
    fun σ hσ => h σ _ ?_
  rw [hscalar σ hσ.1, pow_one, eq_of_inv_mul_eq_one (a := globalCyclotomic p L σ) (b := D.μ σ) hσ.2]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
