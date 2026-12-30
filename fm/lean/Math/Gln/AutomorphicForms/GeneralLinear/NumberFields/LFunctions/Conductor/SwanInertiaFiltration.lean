import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.SwanIntegrand
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.EmbeddingOrbits
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.PlaceOfEmbedding
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.LabelledFrobenius
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.InverseRootsTwistInduction

open NumberField Complex RamanujanSelberg MeasureTheory MulAction Set
open QuaternionForms QuaternionForms.Ram QuaternionForms.Local QuaternionForms.Local.Fields
open Automorphic (IsChar)
open scoped Classical

namespace GeneralLinearForms.EpsilonFactors₂.CondK
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top EmbeddingsAndPlaces₂
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}

theorem wild (cd : St_codim) (hb : HerbrandIntegralFormula) {J : Subgroup (WeilGroup p)} (hJ : Inertial J) {e : ℕ} (he : J.relIndex (WeilGroup.inertia p) = e) (e0 : 0 < e) {d} {F : LG p → ℂ}
    (hF : IsChar d fun τ : J => F (τ, 1)) {f : WeilGroup p → ℝ} (c : Continuous f) (on : ∀ τ ∈ J, f τ = (F 1 - F (τ, 1)).re) (off : ∀ τ ∈ WeilGroup.inertia p, τ ∉ J → f τ = 0) :
    0 ≤ swanIntegral J F ∧ ∫⁻ τ, .ofReal (f τ) ∂spread (WeilGroup.ramificationGroup p) (Ioi 1) = .ofReal (swanIntegral J F / e) := by
  obtain ⟨n, -, s, -⟩ := cd p J d F hJ hF
  have m := c.measurable.ennreal_ofReal
  refine ⟨integral_nonneg n, ?_⟩
  rw [(isFiltration_ram p).descends.lintegral_spread m, ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 e0), ENNReal.ofReal_natCast,
    ENNReal.eq_div_iff (Nat.cast_ne_zero.2 e0.ne') (by simp), ← he, (hb p J _ hJ m).2 fun τ a b => by simp [off τ a b], s]
  exact lintegral_congr fun r => lintegral_congr_ae ((ae_prob (hJ.filtration.compact r)).mono fun τ h => by simp only [on τ (up_le h)])

theorem mem_place {t : K →+* PadicAlgCl p} {v} (h : PlaceOf t v) : ((p : ℕ) : 𝓞 K) ∈ v.asIdeal :=
  (h _).2 (by simpa [← PadicAlgCl.norm_extends] using Padic.norm_p_lt_one (p := p))

theorem prime_eq {v : Pl K} {l : Nat.Primes} (h : ((p : ℕ) : 𝓞 K) ∈ v.asIdeal) (h' : ((l : ℕ) : 𝓞 K) ∈ v.asIdeal) : p = l := by_contra fun n => by
  obtain ⟨a, b, e⟩ := Nat.Coprime.cast (R := 𝓞 K) ((Nat.coprime_primes p.2 l.2).2 (mt Subtype.ext n))
  exact v.isPrime.one_notMem (e ▸ add_mem (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ h'))

variable (K p) in
theorem above : ∃ V : Finset (Pl K), (∀ v, v ∈ V ↔ ((p : ℕ) : 𝓞 K) ∈ v.asIdeal) ∧ (∀ v ∈ V, 0 < primeDegreeK v ∧ q v = (p : ℕ) ^ primeDegreeK v) ∧
    ∃ w : Pl ℚ, ((p : ℕ) : 𝓞 ℚ) ∈ w.asIdeal ∧ ∀ β : Sys K, down β p = inductionToRat β w ∧ (down β p).card = ∑ v ∈ V, primeDegreeK v * (β v).card := by
  have dg := s_deg (dirichletMeanRulesImplication_holds s_chr) K
  obtain ⟨e, he⟩ := rational_places_aux_one
  have hp : ((p : ℕ) : 𝓞 ℚ) ∈ (e p).asIdeal := ((he p).2 p).1.2 dvd_rfl
  obtain ⟨T, hT⟩ := LocalRootsTwistInduction.fib (K := K) (e p)
  have qv : ∀ v ∈ T, 0 < primeDegreeK v ∧ q v = (p : ℕ) ^ primeDegreeK v := fun v hv => by
    have := (numberFieldPlaces_aux_holds ℚ K).2.2 v
    rwa [← (dg.deg v).1, show v.under (𝓞 ℚ) = e p from hT.ge hv, q.eq_1 (e p), (he p).1] at this
  refine ⟨T, fun v => (Set.ext_iff.1 hT v).symm.trans (dg.mem p _ hp v).symm, qv, _, hp, fun β => ?_⟩
  have : {v : Pl ℚ | ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal} = {e p} := Set.ext <| e.surjective.forall.2 fun l =>
    ⟨fun h => congrArg e (prime_eq (((he l).2 l).1.2 dvd_rfl) h), fun h => by rw [h]; exact hp⟩
  rw [down, this, finsum_mem_singleton]
  simp only [WhittakerExponentBound.ind, hT, finsum_mem_coe_finset, ← (dg.deg _).1, Multiset.card_sum, Multiset.card_bind, true_and]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [Polynomial.nthRoots, IsAlgClosed.card_roots_eq_natDegree, mul_comm]

theorem ram_pos (t : K →+* PadicAlgCl p) : 0 < ram t := by
  rw [ram, index_stabilizer]; exact (Set.ncard_pos).2 ⟨t, mem_orbit_self t⟩

theorem le_sum {A : Finset (K →+* PadicAlgCl p)} {t : K →+* PadicAlgCl p} {f : ℕ} (hA : ∀ w : WeilGroup p, w • t ∈ A ∧ ram (w • t) = ram t)
    (hf : ∀ w : WeilGroup p, w • t = t → (f : ℤ) ∣ WeilGroup.deg w) : f ≤ ∑ s ∈ A, (ram s : ℝ)⁻¹ := by
  obtain ⟨Φ, hΦ⟩ := Local.deg_surjective (p := p) 1
  have c : f * ram t ≤ (A.filter (ram · = ram t)).card := by
    conv_lhs => rw [ram, index_stabilizer, Set.ncard_eq_toFinset_card', ← Finset.card_range f, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun x => Φ ^ x.1 • x.2) ?_ ?_
    · rintro ⟨i, s⟩ hs
      obtain ⟨τ, rfl⟩ := Set.mem_toFinset.1 (Finset.mem_product.1 hs).2
      exact Finset.mem_filter.2 (mul_smul (Φ ^ i) τ.1 t ▸ hA _ :)
    · rintro ⟨i, s⟩ hs ⟨j, s'⟩ hs' (e : Φ ^ i • s = Φ ^ j • s')
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range, Set.mem_toFinset] at hs hs'
      obtain ⟨hi, τ, rfl⟩ := hs
      obtain ⟨hj, τ', rfl⟩ := hs'
      have := hf ((Φ ^ j * τ'.1)⁻¹ * (Φ ^ i * τ.1)) (by rw [mul_smul, inv_smul_eq_iff, mul_smul, mul_smul]; exact e)
      simp only [EmbeddingsAndPlaces₂.deg_mul, EmbeddingsAndPlaces₂.deg_inv, deg_inertia, deg_pow, hΦ] at this
      obtain rfl : i = j := by have := Int.eq_zero_of_abs_lt_dvd this (abs_lt.2 (by omega)); omega
      exact Prod.ext rfl (smul_left_cancel _ e)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (ram · = ram t) A) fun _ _ _ => by positivity)
  rw [Finset.sum_eq_card_nsmul (b := (ram t : ℝ)⁻¹) fun _ h => by rw [(Finset.mem_filter.1 h).2], nsmul_eq_mul, le_mul_inv_iff₀ (Nat.cast_pos.2 (ram_pos t))]
  exact_mod_cast c

theorem orbits {M : Model} (r : M.Rules) (n : M.PlacesHaveEmbeddings) {V : Finset (Pl K)} (hV : ∀ v, v ∈ V ↔ ((p : ℕ) : 𝓞 K) ∈ v.asIdeal) :
    ∃ ν : (K →+* PadicAlgCl p) → Pl K, (∀ t v, PlaceOf t v ↔ ν t = v) ∧ (∀ v ∈ V, ∑ t with ν t = v, (ram t : ℝ)⁻¹ = primeDegreeK v) ∧
      ∀ s t, ν s = ν t → ram s = ram t ∧ ∃ w : WeilGroup p, w • t = s := by
  obtain ⟨api, -, tr, R⟩ := r K
  obtain ⟨lc, four⟩ := R p
  choose ν hν using fun t : K →+* PadicAlgCl p => PlaceOfEmbedding₆.place t
  have iff : ∀ t v, PlaceOf t v ↔ ν t = v := fun t v => ⟨fun h => IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x => (hν t x).trans (h x).symm), fun h => h ▸ hν t⟩
  have dvd := fun t => (((n K).2 p t).2 _ (hν t)).1.1
  have onto : ∀ v ∈ V, ∃ t, ν t = v := fun v hv => by
    obtain ⟨l, t, h⟩ := (n K).1 v
    obtain rfl := prime_eq (mem_place h) ((hV v).1 hv)
    exact ⟨t, (iff t v).1 h⟩
  obtain ⟨u, d, hd, du, hu⟩ : ∃ (u : LG p) (d : ℕ), 0 < d ∧ WeilGroup.deg u.1 = d ∧ ∀ t : K →+* PadicAlgCl p, u ∈ CompletionLanglandsSubgroup t := by
    obtain ⟨Φ, hΦ⟩ := Local.deg_surjective (p := p) 1
    obtain ⟨d, hd, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.index_iInf_ne_zero fun t => (lc.isOpen t).2.index_ne_zero) (Φ, 1)
    exact ⟨_, d, hd, by simp [deg_pow, hΦ], Subgroup.mem_iInf.1 h⟩
  have m1 : ∀ t, mean (M.loc t (1 : C(M.H K, ℂ))) u = (ram t : ℂ)⁻¹ := fun t =>
    eq_inv_of_mul_eq_one_right ((avg (lc.isOpen t).1 (hu t) (lc.off t _)).2 fun y hy => (lc.hom t).choose_spec _ ⟨y, hy⟩)
  have inv : ∀ t (w : WeilGroup p), w • t ∈ Finset.univ.filter (ν · = ν t) ∧ ram (w • t) = ram t := fun t w => by
    refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (iff _ _).1 fun x => (hν t x).trans (by rw [← norm_act w]; rfl)⟩, Nat.cast_injective (R := ℂ) (inv_injective ?_)⟩
    rw [← m1, ← m1, ← mean_conj (lc.cont _ _) w]
    exact congrArg (mean · u) (funext fun g => lc.conj t _ (w, 1) g fun _ _ => rfl)
  have sum : ∀ v ∈ V, (primeDegreeK v : ℝ) = ∑ t with ν t = v, (ram t : ℝ)⁻¹ := by
    refine (Finset.sum_eq_sum_iff_of_le fun v hv => ?_).1 ?_
    · obtain ⟨t, rfl⟩ := onto v hv
      exact le_sum (inv t) fun w h => dvd t (w, 1) (mem_embeddingStabilizer_iff_smul_eq.2 h)
    have := (four _ _ tr.one).2 u ⟨d, hd⟩ du
    rw [show {v : Pl K | ((p : ℕ) : 𝓞 K) ∈ v.asIdeal} = V from Set.ext fun v => (hV v).symm, finsum_mem_coe_finset, PlaceOfEmbedding₆.lr_one api,
      Finset.sum_congr rfl (s₁ := V) (g := fun v => (primeDegreeK v : ℂ)) fun v hv => ?_] at this
    · rw [Finset.sum_fiberwise_of_maps_to fun t _ => (hV _).2 (mem_place (hν t))]
      exact ofReal_injective (by simpa using this.symm.trans (Finset.sum_congr rfl fun t _ => m1 t))
    · obtain ⟨t, rfl⟩ := onto v hv
      simp [Int.natCast_dvd_natCast.1 (du ▸ dvd t u (hu t)), ch, sp, spinChar]
  refine ⟨ν, iff, fun v hv => (sum v hv).symm, fun s t h => ?_⟩
  obtain ⟨w, rfl⟩ := count (inv t) (fun w h => dvd t (w, 1) (mem_embeddingStabilizer_iff_smul_eq.2 h)) (sum _ ((hV _).2 (mem_place (hν t)))).symm s (by simp [h])
  exact ⟨(inv t w).2, w, rfl⟩

end GeneralLinearForms.EpsilonFactors₂.CondK
