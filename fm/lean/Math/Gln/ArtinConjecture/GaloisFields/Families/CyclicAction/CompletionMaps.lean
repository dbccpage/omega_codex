import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.GaloisNebentypus.SinglePlaceAdele
set_option autoImplicit false
open IsDedekindDomain NumberField UniformSpace
noncomputable section
namespace ArtinGaloisProofs.rk_cyc
variable {K : Type} [Field K] [NumberField K]

theorem withZero_eq_of_forall_le_exp_neg_iff {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : ∀ n : ℕ, a ≤ WithZero.exp (-(n : ℤ)) ↔ b ≤ WithZero.exp (-(n : ℤ))) : a = b := by
  have key : ∀ a b : WithZero (Multiplicative ℤ), a ≤ 1 → b ≤ 1 →
      (∀ n : ℕ, a ≤ WithZero.exp (-(n : ℤ)) → b ≤ WithZero.exp (-(n : ℤ))) → b ≤ a := by
    intro a b ha hb h
    rcases eq_or_ne a 0 with rfl | ha0
    · rcases eq_or_ne b 0 with rfl | hb0
      · exact le_rfl
      · exfalso
        obtain ⟨j, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb0
        have := h ((-(Multiplicative.toAdd j)).toNat + 1) (by exact zero_le)
        have h2 : ((j : WithZero (Multiplicative ℤ))) = WithZero.exp (Multiplicative.toAdd j) := rfl
        rw [h2, WithZero.exp_le_exp] at this
        omega
    · obtain ⟨i, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha0
      have h2 : ((i : WithZero (Multiplicative ℤ))) = WithZero.exp (Multiplicative.toAdd i) := rfl
      rw [h2] at ha h ⊢
      have hi : Multiplicative.toAdd i ≤ 0 := by
        rw [← WithZero.exp_zero, WithZero.exp_le_exp] at ha; exact ha
      have := h (-(Multiplicative.toAdd i)).toNat (by
        rw [WithZero.exp_le_exp]; omega)
      convert this using 2; omega
  exact le_antisymm (key b a hb ha fun n hn => (h n).2 hn) (key a b ha hb fun n hn => (h n).1 hn)

theorem intVal_map (g : K ≃+* K) (v v' : HeightOneSpectrum (𝓞 K))
    (hv : v'.asIdeal = v.asIdeal.map (RingOfIntegers.mapRingEquiv g)) (r : 𝓞 K) :
    v'.intValuation (RingOfIntegers.mapRingEquiv g r) = v.intValuation r := by
  apply withZero_eq_of_forall_le_exp_neg_iff (v'.intValuation_le_one _) (v.intValuation_le_one _)
  intro n
  rw [HeightOneSpectrum.intValuation_le_pow_iff_mem, HeightOneSpectrum.intValuation_le_pow_iff_mem, hv,
    ← Ideal.map_pow, Ideal.mem_map_of_equiv]
  constructor
  · rintro ⟨x, hx, e⟩
    rwa [(RingOfIntegers.mapRingEquiv g).injective e] at hx
  · intro h
    exact ⟨r, h, rfl⟩

theorem val_map (g : K ≃+* K) (v v' : HeightOneSpectrum (𝓞 K))
    (hv : v'.asIdeal = v.asIdeal.map (RingOfIntegers.mapRingEquiv g)) (x : K) :
    v'.valuation K (g x) = v.valuation K x := by
  obtain ⟨r, s, _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have e : ∀ t : 𝓞 K, g (algebraMap (𝓞 K) K t) = algebraMap (𝓞 K) K (RingOfIntegers.mapRingEquiv g t) :=
    fun t => rfl
  rw [map_div₀, map_div₀, map_div₀, e, e, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, intVal_map g v v' hv, intVal_map g v v' hv]

variable (g : K ≃+* K) (v v' : HeightOneSpectrum (𝓞 K))

def withValEquiv₂ : WithVal (v.valuation K) ≃+* WithVal (v'.valuation K) := WithVal.congr _ _ g

theorem continuous_wmap (hv : ∀ x, v'.valuation K (g x) = v.valuation K x) : Continuous (withValEquiv₂ g v v') := by
  apply continuous_of_continuousAt_zero (withValEquiv₂ g v v').toRingHom.toAddMonoidHom
  rw [ContinuousAt, map_zero]
  rw [(Valued.hasBasis_nhds_zero _ _).tendsto_iff (Valued.hasBasis_nhds_zero _ _)]
  intro γ' _
  have hc : MonoidWithZeroHom.ValueGroup₀.embedding γ'.1 ≠ 0 := by
    intro h
    apply γ'.ne_zero
    apply MonoidWithZeroHom.ValueGroup₀.embedding_injective
    rw [h, map_zero]
  obtain ⟨x1, hx1⟩ := HeightOneSpectrum.valuation_surjective K v (MonoidWithZeroHom.ValueGroup₀.embedding γ'.1)
  have h0 : MonoidWithZeroHom.ValueGroup₀.restrict₀ (MonoidWithZeroHom.ofClass
      (Valued.v (R := WithVal (v.valuation K)))) (WithVal.toVal _ x1) ≠ 0 := by
    rw [Ne, MonoidWithZeroHom.ValueGroup₀.restrict₀_eq_zero_iff]
    show v.valuation K x1 ≠ 0
    rw [hx1]; exact hc
  refine ⟨Units.mk0 _ h0, trivial, fun x hx => ?_⟩
  rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding] at hx ⊢
  have e1 : Valued.v ((withValEquiv₂ g v v').toRingHom.toAddMonoidHom x) = Valued.v x := hv (WithVal.equiv _ x)
  rw [e1]
  refine lt_of_lt_of_eq hx ?_
  rw [Units.val_mk0, MonoidWithZeroHom.ValueGroup₀.embedding_restrict₀]
  exact hx1

def adicCompletionMap (hv : ∀ x, v'.valuation K (g x) = v.valuation K x) : v.adicCompletion K →+* v'.adicCompletion K :=
  (HeightOneSpectrum.adicCompletion.equiv K v').symm.toRingHom.comp
    ((Completion.mapRingHom (withValEquiv₂ g v v').toRingHom (continuous_wmap g v v' hv)).comp
      (HeightOneSpectrum.adicCompletion.equiv K v).toRingHom)

theorem cmap_algebraMap (hv : ∀ x, v'.valuation K (g x) = v.valuation K x) (x : K) :
    adicCompletionMap g v v' hv (algebraMap K _ x) = algebraMap K _ (g x) := by
  apply HeightOneSpectrum.adicCompletion.ext
  exact Completion.mapRingHom_coe (continuous_wmap g v v' hv) _

theorem continuous_adicCompletionMap (hv : ∀ x, v'.valuation K (g x) = v.valuation K x) : Continuous (adicCompletionMap g v v' hv) := by
  rw [(HeightOneSpectrum.adicCompletion.isUniformInducing_toCompletion K v').isInducing.continuous_iff]
  exact (Completion.continuous_extension).comp
    (HeightOneSpectrum.adicCompletion.isUniformInducing_toCompletion K v).isInducing.continuous

theorem val_alg (w : HeightOneSpectrum (𝓞 K)) (x : K) :
    Valued.v (algebraMap K (w.adicCompletion K) x) = w.valuation K x :=
  HeightOneSpectrum.adicCompletion.valued_coe K w x

theorem valued_cmap_lt_one (hv : ∀ x, v'.valuation K (g x) = v.valuation K x) {y : v.adicCompletion K}
    (hy : Valued.v y < 1) : Valued.v (adicCompletionMap g v v' hv y) < 1 := by
  apply ArtinGaloisProofs.GaloisAdelicLocalComponents.lt_of_tendsto_pow
  have := ((continuous_adicCompletionMap g v v' hv).tendsto 0).comp (ArtinGaloisProofs.GaloisAdelicLocalComponents.tendsto_pow_of_lt hy)
  rw [map_zero] at this
  simpa [Function.comp_def, map_pow] using this

theorem valued_cmap_le_one (hv : ∀ x, v'.valuation K (g x) = v.valuation K x) {y : v.adicCompletion K}
    (hy : Valued.v y ≤ 1) : Valued.v (adicCompletionMap g v v' hv y) ≤ 1 := by
  rcases hy.lt_or_eq with hlt | heq
  · exact (valued_cmap_lt_one g v v' hv hlt).le
  · have hs : {z : v.adicCompletion K | Valued.v (z - y) < 1} ∈ nhds y := by
      rw [Valued.mem_nhds]
      refine ⟨1, fun z hz => ?_⟩
      rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding] at hz
      simpa using hz
    obtain ⟨x, hx⟩ := (HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 K) K v).mem_nhds hs
    simp only [Set.mem_ofPred_eq] at hx
    have e : adicCompletionMap g v v' hv y = algebraMap K _ (g x) - adicCompletionMap g v v' hv (algebraMap K _ x - y) := by
      rw [map_sub, cmap_algebraMap]; ring
    rw [e]
    have hx1 : Valued.v (algebraMap K (v.adicCompletion K) x) ≤ 1 := by
      have : algebraMap K (v.adicCompletion K) x = (algebraMap K _ x - y) + y := by ring
      rw [this]
      exact Valuation.map_add_le _ hx.le heq.le
    have h1 : Valued.v (algebraMap K (v'.adicCompletion K) (g x)) ≤ 1 := by
      rw [val_alg, hv, ← val_alg]; exact hx1
    exact Valuation.map_sub_le _ h1 (valued_cmap_lt_one g v v' hv hx).le

def imap (hv : ∀ x, v'.valuation K (g x) = v.valuation K x) :
    v.adicCompletionIntegers K →+* v'.adicCompletionIntegers K :=
  ((adicCompletionMap g v v' hv).comp (v.adicCompletionIntegers K).subtype).codRestrict _ (fun y => valued_cmap_le_one g v v' hv y.2)

theorem continuous_adicCompletionIntegersMap (hv : ∀ x, v'.valuation K (g x) = v.valuation K x) : Continuous (imap g v v' hv) :=
  ((continuous_adicCompletionMap g v v' hv).comp continuous_subtype_val).subtype_mk _

def umap (hv : ∀ x, v'.valuation K (g x) = v.valuation K x) :
    (v.adicCompletionIntegers K)ˣ →* (v'.adicCompletionIntegers K)ˣ :=
  Units.map (imap g v v' hv).toMonoidHom

theorem continuous_umap (hv : ∀ x, v'.valuation K (g x) = v.valuation K x) : Continuous (umap g v v' hv) :=
  Continuous.units_map _ (continuous_adicCompletionIntegersMap g v v' hv)

theorem coe_umap_eq_algebraMap (hv : ∀ x, v'.valuation K (g x) = v.valuation K x) (u : (v.adicCompletionIntegers K)ˣ) (x : K)
    (hu : ((u : v.adicCompletionIntegers K) : v.adicCompletion K) = algebraMap K _ x) :
    (((umap g v v' hv u : (v'.adicCompletionIntegers K)ˣ) : v'.adicCompletionIntegers K) : v'.adicCompletion K) =
      algebraMap K _ (g x) := by
  show adicCompletionMap g v v' hv ((u : v.adicCompletionIntegers K) : v.adicCompletion K) = _
  rw [hu, cmap_algebraMap]

end ArtinGaloisProofs.rk_cyc
