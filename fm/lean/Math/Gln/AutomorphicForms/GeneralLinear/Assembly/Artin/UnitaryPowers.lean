import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.InfinitePlaces
import Gln.AutomorphicForms.GeneralLinear.Assembly.Theorems.AllNumberFields

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top

theorem cross_pow {d : ℕ} (U : unitaryGroup (Fin d) ℂ) (j : ℕ) : (U ^ j).val.charpoly.roots = U.val.charpoly.roots.map (· ^ j) := by
  refine vandermonde_moment_uniqueness.2 _ _ (fun h => ?_) fun i _ => ?_
  · rcases Multiset.mem_add.1 h with h | h
    · simpa using s_uni _ _ 0 h
    · obtain ⟨z, hz, e⟩ := Multiset.mem_map.1 h
      have := s_uni _ _ z hz
      rw [(pow_eq_zero_iff'.1 e).1] at this
      simp at this
  · rw [uni_pow, ← pow_mul, ← uni_pow, Multiset.map_map]
    simp only [Function.comp_def, pow_mul]

theorem cross_norm {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] (y : Pl E) :
    Ideal.absNorm y.asIdeal = Ideal.absNorm (y.under (𝓞 K)).asIdeal ^ y.asIdeal.inertiaDeg (𝓞 K) := by
  have := ((numberFieldPlaces_aux_holds K E).2.2 y).2
  unfold q at this
  exact_mod_cast this

theorem cross_two {K : Type} [Field K] [NumberField K] (v : Pl K) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have := (numberFieldPlaces_residueCard_holds K).1 v
  unfold q at this
  exact_mod_cast this

theorem cross_mem {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] (y : Pl E) (n : ℕ) :
    (n : 𝓞 K) ∈ (y.under (𝓞 K)).asIdeal ↔ (n : 𝓞 E) ∈ y.asIdeal := by
  rw [← map_natCast (algebraMap (𝓞 K) (𝓞 E))]
  rfl

theorem s_cross : St_cross := by
  intro fr dch rig K M _ _ _ _ _ _ c6 f S a hf d r fit Q k N g ζ hQ hk hN hg hζ hF
  let E := IntermediateField.fixedField (Subgroup.zpowers g)
  have fx : E.fixingSubgroup = Subgroup.zpowers g := IntermediateField.fixingSubgroup_fixedField _
  have uu : ∀ P : Pl M, (P.under (𝓞 E)).under (𝓞 K) = P.under (𝓞 K) := fun P => HeightOneSpectrum.ext (Ideal.under_under _)
  have A := fr K M
  have B := fr E M
  set n := Ideal.absNorm (Q.under (𝓞 K)).asIdeal with hn
  have n2 : 2 ≤ n := cross_two _
  have c2 : 2 ≤ n ^ k := Nat.one_lt_pow hk.ne' n2
  have c1 : 1 < (n ^ k) ^ N := Nat.one_lt_pow hN.ne' c2
  have m0 : (n ^ k) ^ N - 1 ≠ 0 := by omega
  have mQ : (((n ^ k) ^ N - 1 : ℕ) : 𝓞 M) ∉ Q.asIdeal := fun h => by
    have h1 : (n : 𝓞 M) ∈ Q.asIdeal := (cross_mem Q n).1 (Ideal.absNorm_mem _)
    have h2 := Q.asIdeal.sub_mem (Ideal.pow_mem_of_mem _ (Ideal.pow_mem_of_mem _ h1 k hk) N hN) h
    rw [Nat.cast_sub c1.le, Nat.cast_pow, Nat.cast_pow, Nat.cast_one, sub_sub_cancel] at h2
    exact Q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h2)
  choose! χ hχ using fun z (hz : z ^ N = 1) => dch (n ^ k) N z c2 hN hz
  replace hχ := fun z hz => hχ z ((ArtinRepresentations₂.pow_eq_one_iff _ hN).1 hg z hz)
  have key := rig K E (c6 E) f S a hf _ ((r g).val.charpoly.roots.map χ) m0 (by
    obtain ⟨T, hT⟩ := (numberFieldPlaces_aux_holds K E).1 (eventually_cofinite.1 fit).toFinset
    obtain ⟨T', hT', -⟩ := number_field_places_third_quadratic_statement E (((n ^ k) ^ N - 1 : ℕ) : 𝓞 E) (Nat.cast_ne_zero.2 m0)
    filter_upwards [T.eventually_cofinite_notMem, T'.eventually_cofinite_notMem] with y h1 h2
    have h1 : Fits r (y.under (𝓞 K)) (a (y.under (𝓞 K))) := by_contra fun h => h1 ((hT y).2 ((Set.Finite.mem_toFinset _).2 h))
    obtain ⟨P, rfl⟩ := B.onto y
    rw [hT', cross_mem] at h2
    obtain ⟨h, hh⟩ := B.ex P
    obtain ⟨i, hi⟩ : ∃ i : ℕ, g ^ i = h.restrictScalars K :=
      mem_powers_iff_mem_zpowers.2 (fx ▸ (E.fixingSubgroupEquiv.symm h).2)
    have hh : IsFr P (Ideal.absNorm (P.under (𝓞 E)).asIdeal) (g ^ i) := by rw [hi]; exact hh
    have e1 := (A.root P _ _ _ ζ hζ h2 hh).symm.trans (A.root Q _ _ _ ζ hζ mQ (A.pow Q _ g i (by omega) hF))
    rw [(hζ.isOfFinOrder m0).pow_eq_pow_iff_modEq, ← hζ.eq_orderOf, ← ZMod.natCast_eq_natCast_iff] at e1
    obtain ⟨σ, hσ⟩ := A.ex P
    have h3 := A.pow P _ σ ((P.under (𝓞 E)).asIdeal.inertiaDeg (𝓞 K)) (by have := cross_two (P.under (𝓞 K)); omega) hσ
    rw [← uu P] at hσ h3
    rw [← cross_norm] at h3
    have e2 := (h1 P (uu P).symm _).1 (A.div P _ _ _ hh h3)
    rw [map_mul, map_inv, mul_inv_eq_one, map_pow, map_pow] at e2
    rw [res, ← (h1 P (uu P).symm σ).2 hσ, ← cross_pow, ← e2, cross_pow, Multiset.map_map]
    refine Multiset.map_congr rfl fun z hz => ?_
    rw [Function.comp_apply, e1, Nat.cast_pow, map_pow, hχ z hz]) (Q.under (𝓞 E)) (uu Q ▸ hQ) (by rwa [cross_mem])
  have e := cross_norm (K := K) (Q.under (𝓞 E))
  rw [uu Q, ← hn] at e
  obtain ⟨j, hj⟩ := B.dvd Q (E.fixingSubgroupEquiv ⟨g, fx ▸ Subgroup.mem_zpowers g⟩) n _ k e hF
  have := congrArg (Multiset.map (· ^ j)) key
  rw [res, uu Q, Multiset.map_map, Multiset.map_map, Multiset.map_map] at this
  simp only [Function.comp_def, ← pow_mul, ← hj] at this
  rw [this]
  refine ((Multiset.map_congr rfl fun z hz => ?_).trans (Multiset.map_id' _)).symm
  rw [← map_pow, e, ← Nat.cast_pow, ← pow_mul n _ j, ← hj, hχ z hz]

end GeneralLinearForms.LanglandsGroupStatements
