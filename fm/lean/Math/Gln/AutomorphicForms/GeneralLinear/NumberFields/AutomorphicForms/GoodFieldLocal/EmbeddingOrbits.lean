import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.CharacterRestrictions
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.SwanInertiaFiltration

open NumberField Complex RamanujanSelberg MeasureTheory MulAction Set
open QuaternionForms QuaternionForms.Ram QuaternionForms.Local QuaternionForms.Local.Fields
open Automorphic (IsChar)
open scoped Classical

namespace GeneralLinearForms.GoodFieldModel.CondK
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top GeneralLinearForms.Local.EmbeddingsAndPlaces₂ GeneralLinearForms.EpsilonFactors₂ GeneralLinearForms.EpsilonFactors₂.CondK
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}

theorem orbits {M : Model} (r : M.Rules) (n : M.EmbeddingsMatchPlaces) {V : Finset (Pl K)} (hV : ∀ v, v ∈ V ↔ ((p : ℕ) : 𝓞 K) ∈ v.asIdeal) :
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

end GeneralLinearForms.GoodFieldModel.CondK
