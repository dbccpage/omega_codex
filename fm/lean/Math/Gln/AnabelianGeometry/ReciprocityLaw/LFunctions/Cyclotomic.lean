import Gln.AnabelianGeometry.ReciprocityLaw.LFunctions.Statements
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Composition
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Multiplier
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Pure

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LFunctions
open NumberField Filter Matrix DeRham DeRham.Multiplier

namespace Cyclotomic
open Polynomial
variable {L : Type} [Field L] [NumberField L] {p n N w : ℕ} [Fact p.Prime] {t : AbelianCuspForms.Rep L p n}
  {ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[p]}

variable (t w) in
def IsArtinTate : Prop :=
  ∃ U : Subgroup (GaloisGroup L), U.FiniteIndex ∧
    ∀ σ ∈ U, (t σ).val = globalCyclotomic p L σ ^ w • 1

theorem IsArtinTate.charpoly (h : IsArtinTate w t) : ∃ U : OpenSubgroup (GaloisGroup L), ∀ σ ∈ U,
    (t σ).val.charpoly = (X - C (algebraMap ℚ_[p] _ (globalCyclotomic p L σ)) ^ w) ^ n := by
  obtain ⟨U, _, h⟩ := h
  have := Subgroup.finiteIndex_of_le U.le_topologicalClosure
  refine ⟨⟨_, Subgroup.isOpen_of_isClosed_of_finiteIndex _ U.isClosed_topologicalClosure⟩,
    fun σ hσ => ?_⟩
  have : (t σ).val = globalCyclotomic p L σ ^ w • 1 :=
    Set.EqOn.closure (s := (U : Set (GaloisGroup L))) (f := fun σ => (t σ).val)
      (g := fun σ => globalCyclotomic p L σ ^ w • 1) h
      (Units.continuous_val.comp (map_continuous t))
      (by have := continuous_globalCyclotomic (p := p) (L := L); fun_prop) hσ
  rw [this, ← algebraMap_smul (PadicAlgCl p), smul_one_eq_diagonal, charpoly_diagonal]
  simp

theorem IsArtinTate.norm_eq (h : IsArtinTate w t) (ι : PadicAlgCl p →+* ℂ) {σ : GaloisGroup L}
    {q : ℕ} (hq : globalCyclotomic p L σ = q) {α : PadicAlgCl p}
    (hα : (t σ).val.charpoly.IsRoot α) : ‖ι α‖ = (q : ℝ) ^ w := by
  obtain ⟨U, hU⟩ := h.charpoly
  obtain ⟨m, hm, -, hσ⟩ :=
    U.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite σ
  have h := spectrum.pow_mem_pow _ m (mem_spectrum_iff_isRoot_charpoly.2 hα)
  rw [← Units.val_pow_eq_pow_val, ← map_pow, mem_spectrum_iff_isRoot_charpoly, hU _ hσ, map_pow, hq,
    IsRoot, eval_pow] at h
  have h : α ^ m = ((q : PadicAlgCl p) ^ m) ^ w := by
    simpa [sub_eq_zero] using eq_zero_of_pow_eq_zero h
  rw [← pow_left_inj₀ (norm_nonneg _) (by positivity) hm.ne', ← norm_pow, ← map_pow, h,
    pow_right_comm]
  simp

omit [NumberField L] in
theorem isRoot_div (D : Duality ρ) {σ : GaloisGroup L} {α : PadicAlgCl p} (h₀ : α ≠ 0)
    (h : (matrixOver ρ (PadicAlgCl p) σ).charpoly.IsRoot α) :
    (matrixOver ρ (PadicAlgCl p) σ).charpoly.IsRoot (algebraMap _ _ (D.μ σ) / α) := by
  rw [IsRoot, eval_charpoly] at h ⊢
  obtain ⟨x, hx₀, hx⟩ := exists_mulVec_eq_zero_iff.2 h
  have scalar (c : PadicAlgCl p) (y) : scalar (Fin N) c *ᵥ y = c • y := by simp
  rw [sub_mulVec, sub_eq_zero, scalar] at hx
  contrapose! hx₀
  refine (D.nondegenerate_form _).1 x fun y => ?_
  obtain ⟨y, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hx₀.isUnit) y
  have h := D.form_mulVec σ x y
  rw [← hx, map_smul, LinearMap.smul_apply, smul_eq_mul, Algebra.smul_def] at h
  rw [sub_mulVec, scalar, map_sub, map_smul, smul_eq_mul, div_mul_eq_mul_div, ← h,
    mul_div_cancel_left₀ _ h₀, sub_self]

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

section factors
variable {r : ℕ} {d : Fin r → ℕ} {s : ∀ i, AbelianCuspForms.Rep L p (d i)}
  (hprod : ∀ σ, (matrixOver ρ (PadicAlgCl p) σ).charpoly = ∏ i, (s i σ).val.charpoly)
  (hs : ∀ i, IsArtinTate 0 (s i) ∨ IsArtinTate 1 (s i) ∨ Galois.IsAbelianRep (s i))
include hprod hs

theorem exists_isArtinTate_one (weil : Galois.AbelianIffWeil) (D : Duality ρ)
    (hμ : (invMonoidHom.comp (globalCyclotomic p L) * D.μ).ker.FiniteIndex) {i : Fin r}
    (hd : 0 < d i) (hi : IsArtinTate 0 (s i)) : ∃ j, IsArtinTate 1 (s j) := by
  obtain ⟨ι⟩ := (Galois.nonempty_ringEquiv_complex p).map RingEquiv.toRingHom
  have pure (j) : ∀ᶠ v : Place L in cofinite, Galois.IsAbelianRep (s j) → ∀ σ, IsFrobenius v σ →
      ∀ α ∈ (s j σ).val.charpoly.roots, ‖ι α‖ = √(v.asIdeal.absNorm : ℝ) := by
    refine eventually_imp_distrib_left.2 fun h => ?_
    obtain ⟨t, -, he, ht⟩ := (weil L p _ _).1.1 h
    filter_upwards [Galois.Pure.eventually_pure ht] with v hv σ hσ α hα
      using (hv.2 σ hσ α (he σ ▸ hα)).2 ι
  have := infinite_place L
  obtain ⟨v, pure, hv⟩ := ((eventually_all.2 pure).and (eventually_natCast_notMem L p)).exists
  obtain ⟨σ, hσ⟩ := Galois.exists_isFrobenius v
  have hq : (1 : ℝ) < v.asIdeal.absNorm :=
    Nat.one_lt_cast.2 (NumberField.HeightOneSpectrum.one_lt_absNorm v)
  have hχ : globalCyclotomic p L σ = v.asIdeal.absNorm := by
    rw [globalCyclotomic_apply, Reduction.Homology.cyclotomicCharacter_eq (θ := .id _) hv
      (s := σ.toRingEquiv) (fun _ => rfl) (.refl σ) hσ, PadicInt.coe_natCast]
  have root (α) : (matrixOver ρ _ σ).charpoly.IsRoot α ↔ ∃ j, (s j σ).val.charpoly.IsRoot α := by
    simp only [hprod, isRoot_prod, Finset.mem_univ, true_and]
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (s i σ).val.charpoly (by simpa using hd.ne')
  have hα₁ : ‖ι α‖ = 1 := hi.norm_eq ι hχ hα
  have hβ : ‖ι (algebraMap _ _ (D.μ σ) / α)‖ = v.asIdeal.absNorm := by
    obtain ⟨m, hm, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hμ.index_ne_zero σ
    have h := congrArg (fun x => ‖ι (algebraMap _ _ x)‖)
      (eq_of_inv_mul_eq_one (a := globalCyclotomic p L (σ ^ m)) (b := D.μ (σ ^ m)) h)
    simp only [map_pow, norm_pow, hχ, map_natCast, Complex.norm_natCast] at h
    rw [map_div₀, norm_div, hα₁, div_one, ← pow_left_inj₀ (norm_nonneg _) (by positivity) hm.ne', h]
  obtain ⟨j, hj⟩ := (root _).1 (isRoot_div D (by rintro rfl; simp at hα₁) ((root α).2 ⟨i, hα⟩))
  obtain h | h | h := hs j
  · exact (hq.ne' (hβ.symm.trans (h.norm_eq ι hχ hj))).elim
  · exact ⟨j, h⟩
  · exact ((Real.sqrt_lt_self_iff.2 hq).ne'
      (hβ.symm.trans (pure j h σ hσ _ ((mem_roots (charpoly_monic _).ne_zero).2 hj)))).elim

theorem hasCyclotomicPart {j : Fin r} (hd : 0 < d j) (hj : IsArtinTate 1 (s j)) :
    HasCyclotomicPart ρ := by
  have zero : Galois.IsAbelianRep (1 : AbelianCuspForms.Rep L p 0) :=
    ⟨0, Fin.elim0, 0, 0, fun _ => 1, (·.elim0), by simp⟩
  have factor (i) : ∃ (U : OpenSubgroup (GaloisGroup L)) (a b n : ℕ) (t : AbelianCuspForms.Rep L p n),
      (IsArtinTate 1 (s i) → b = d i) ∧ Galois.IsAbelianRep t ∧ ∀ σ ∈ U, (s i σ).val.charpoly =
        (X - 1) ^ a * (X - C (algebraMap ℚ_[p] _ (globalCyclotomic p L σ))) ^ b *
          (t σ).val.charpoly := by
    by_cases h₁ : IsArtinTate 1 (s i)
    · obtain ⟨U, hU⟩ := h₁.charpoly
      exact ⟨U, 0, d i, 0, 1, fun _ => rfl, zero, by simpa using hU⟩
    obtain h | h := (hs i).imp_right (·.resolve_left h₁)
    · obtain ⟨U, hU⟩ := h.charpoly
      exact ⟨U, d i, 0, 0, 1, h₁.elim, zero, by simpa using hU⟩
    · exact ⟨⊤, 0, 0, _, s i, h₁.elim, h, by simp⟩
  choose U a b n t hb ht h using factor
  refine ⟨Finset.univ.inf U, ∑ i, a i, ∑ i, b i, r, n, t,
    Finset.sum_pos_iff.2 ⟨j, Finset.mem_univ j, hb j hj ▸ hd⟩, ht, fun σ hσ => ?_⟩
  simp only [hprod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i hi => h i σ (Finset.inf_le (f := U) hi hσ)

end factors

theorem isAbelian_or_hasCyclotomicPart {P : DeRhamRing p} (tate : AxSenTate p) (lifting : Lifting P)
    (fontaineMazur : FontaineMazur P) (subquotients : SubquotientsAreDeRham P)
    (pure : Step.AbelianPure) (weil : Galois.AbelianIffWeil) (D : Duality ρ)
    (hram : ∀ᶠ v in cofinite, UnramifiedAt ρ v)
    (hρ : ∀ e, P.IsDeRham (localRep ρ e) ∧ ∀ w ≤ 1, weightPart (localRep ρ e) w ≠ ⊥) :
    IsAbelian ρ ∨ HasCyclotomicPart ρ := by
  obtain ⟨r, n, s, hs, hprod⟩ := Galois.jordanHolder L p N (Galois.extend ρ)
  have kind (i) : IsArtinTate 0 (s i) ∨ IsArtinTate 1 (s i) ∨ Galois.IsAbelianRep (s i) := by
    obtain ⟨U, hU, w, hw, h⟩ | h := scalar_or_isAbelianRep fontaineMazur subquotients hram
      (fun e => (hρ e).1) (hs i).1 (hs i).2
    · interval_cases w
      exacts [.inl ⟨U, hU, h⟩, .inr (.inl ⟨U, hU, h⟩)]
    · exact .inr (.inr h)
  have hweight (e) : HasWeight D.μ e 1 := by
    obtain ⟨G, res, hres, -⟩ := exists_decomposition e
    exact D.hasWeight_one tate ((lifting.criterion N G _
      (isRep_localRep ρ e fun g hg => ⟨_, hres ⟨g, hg⟩⟩)).1 (hρ e).1).1 (hρ e).2
  have hμ := (D.isWeightZero hram hweight).finiteIndex tate lifting fontaineMazur subquotients pure
  by_cases h : ∃ j, IsArtinTate 1 (s j)
  · obtain ⟨j, hj⟩ := h
    exact .inr (hasCyclotomicPart hprod kind (hs j).1.1 hj)
  refine .inl (Galois.abelianProduct L p N r (Galois.extend ρ) n s (fun i => ?_) hprod)
  exact ((kind i).resolve_left
    (mt (exists_isArtinTate_one hprod kind weil D hμ (hs i).1.1) h)).resolve_left fun hi => h ⟨i, hi⟩

end Cyclotomic

theorem abelianOrCyclotomic_of (layers : Step.LayersExist) (pure : Step.AbelianPure)
    (weil : Galois.AbelianIffWeil) (fillings : Weights.FillingsExist)
    (filtration : FiltrationOfWeights) (duality : PoincareDuality) (approximation : Approximation)
    (homology : HomologyIsSum)
    (ring : ∀ (p : ℕ) [Fact p.Prime], AxSenTate p ∧ ∃ P : DeRhamRing p, Lifting P ∧
      SumsAreDeRham P ∧ LimitIsDeRham P ∧ FilteredIsDeRham P ∧ SubquotientsAreDeRham P ∧
      FontaineMazur P) : AbelianOrCyclotomic := by
  intro K _ _ X p _ hX hp R
  obtain ⟨tate, P, lifting, sums, limit, filtered, subquotients, fontaineMazur⟩ := ring p
  obtain ⟨Y, X', hR, ⟨F⟩, hX'⟩ := fillings K X hX R
  obtain ⟨V⟩ := (layers K X hX).2 Y p
  let V' : X'.topLevel.Layer p := Weights.Filling.topLayer F V
  obtain ⟨hN, hdual⟩ := duality Y.L X' p V' hp.odd hX'
  have : NeZero V.N := ⟨hN⟩
  obtain ⟨D⟩ := nonempty_duality (ρ := V.ρ) hdual
  refine ⟨Y, V, hR, Cyclotomic.isAbelian_or_hasCyclotomicPart tate lifting fontaineMazur
    subquotients pure weil D (hp.finitelyRamified Y V) fun e => ?_⟩
  obtain ⟨w, hpw, hw⟩ := exists_place e
  have hWw : X'.WeightsAt w := (Weights.fillingsInherit K X hX Y X' F).weights w
    ⟨w.under (𝓞 K), hp.above _ (by simpa using hpw), ⟨rfl⟩⟩
  obtain ⟨htop, h0, h1⟩ : HodgeTateZeroOne V.ρ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp e) :=
    hWw p X'.topLevel V' ((algebraMap (PadicAlgCl p) ℂ_[p]).comp e)
      (fun x hx => (PadicComplex.norm_extends p _).trans_lt (hw x hx)) hN
  have hle := hodgeTatePart_le V.ρ e
  obtain ⟨G, res, hres, -⟩ := exists_decomposition e
  refine ⟨isDeRham_of_filtration approximation homology sums limit filtered hp.odd
    (isRep_localRep V.ρ e fun g hg => ⟨_, hres ⟨g, hg⟩⟩)
    (top_unique (htop.ge.trans (sup_le_sup (hle 0) (hle 1))))
    (filtration Y.L X' p V' e w hp.odd hX' hw hWw), fun i hi => ?_⟩
  interval_cases i
  exacts [ne_bot_of_le_ne_bot h0 (hle 0), ne_bot_of_le_ne_bot h1 (hle 1)]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LFunctions
