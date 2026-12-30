import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.EmbeddingOrbits

open NumberField Filter Complex RamanujanSelberg MeasureTheory Set
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros LanglandsGroupTheory QuaternionForms QuaternionForms.Ram QuaternionForms.Local QuaternionForms.Local.Fields
open Automorphic Automorphic.Curve
open scoped Classical

namespace GeneralLinearForms.GoodFieldModel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Local.EmbeddingsAndPlaces₂ GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.EpsilonFactors₂.CondK hiding orbits
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes} {M : Model} {φ : C(M.H K, ℂ)} {d : ℕ}
namespace CondK

theorem char_ind (hd : IsChar d φ) : ∃ n, IsChar n (ind φ) := by
  have o := M.isOpen K
  have := finite_cosets o
  have := Subgroup.finiteIndex_of_finite_quotient (H := M.H K)
  obtain ⟨e, he, h⟩ := Forms.exists_split o hd
  obtain ⟨n, f, hf, h'⟩ := he.isSpectrum
  exact ⟨n, hf.of_eq rfl fun z => pow_one z ▸ (h' z 1).trans (h z 1).symm⟩

theorem swan_conductor_induced (cd : St_codim) (hb : HerbrandIntegralFormula) (r : M.Rules) (n : M.EmbeddingsMatchPlaces) (hd : IsChar d φ) {V : Finset (Pl K)} (hV : ∀ v, v ∈ V ↔ ((p : ℕ) : 𝓞 K) ∈ v.asIdeal) :
    ind φ (M.j p 1) = d * ind (1 : C(M.H K, ℂ)) (M.j p 1) ∧ ∃ A : Pl K → ℝ, 0 ≤ A ∧
      (∀ (t : K →+* PadicAlgCl p) v, PlaceOf t v → M.loc t φ 1 = d ∧ IntegrableOn (codim (inert t) (M.loc t φ)) (Ioi 1) ∧ A v = swanIntegral (inert t) (M.loc t φ)) ∧
      swanIntegral (WeilGroup.inertia p) (fun g => ind φ (M.j p g)) = d * swanIntegral (WeilGroup.inertia p) (fun g => ind (1 : C(M.H K, ℂ)) (M.j p g)) + ∑ v ∈ V, primeDegreeK v * A v := by
  obtain ⟨ν, hν, sum, orb⟩ := orbits r n hV
  have lc := ((r K).2.2.2 p).1
  obtain ⟨_, h1⟩ := (r K).2.2.1.one.1
  choose J hJ using lc.hom
  let i : WeilGroup p →* LG p := .inl _ _
  have ci : Continuous i := continuous_id.prodMk continuous_const
  have one : ∀ t (ψ : M.H K → ℂ), M.loc t ψ 1 = ψ 1 := fun t ψ => (hJ t ψ 1).trans (by rw [map_one])
  let f := fun (t : K →+* PadicAlgCl p) τ => (d * M.loc t (1 : C(M.H K, ℂ)) (i τ) - M.loc t φ (i τ)).re
  have cf : ∀ t, Continuous (f t) := fun t => by have := lc.cont t φ; have := lc.cont t 1; fun_prop
  have on : ∀ t τ (h : i τ ∈ CompletionLanglandsSubgroup t), f t τ = (d - φ (J t ⟨_, h⟩)).re := fun t τ h => by simp [f, hJ _ _ ⟨_, h⟩]
  have off : ∀ t τ, i τ ∉ CompletionLanglandsSubgroup t → f t τ = 0 := fun t τ h => by simp [f, lc.off t _ _ h]
  have f0 : ∀ t τ, 0 ≤ f t τ := fun t τ => if h : _ then by simpa [on t τ h] using (re_le_norm _).trans (hd.norm_le _) else (off t τ h).ge
  have hI : ∀ t : K →+* PadicAlgCl p, Inertial (inert t) := fun t => ⟨isOpen_inertia.inter ((lc.isOpen t).1.preimage ci), inf_le_left⟩
  have hc : ∀ t : K →+* PadicAlgCl p, IsChar d fun τ : inert t => M.loc t φ (τ, 1) := fun t =>
    (hd.comp ((J t).toMonoidHom.comp ((i.comp (inert t).subtype).codRestrict _ fun τ => τ.2.2))
      ((J t).continuous.comp ((ci.comp continuous_subtype_val).subtype_mk _))).of_eq rfl fun τ => (hJ t φ ⟨_, τ.2.2⟩).symm
  have wt := fun t => wild cd hb (hI t) (e := ram t) (congrArg Subgroup.index (Subgroup.ext fun τ => (and_iff_right τ.2).trans (mem_embeddingStabilizer_iff_smul_eq (g := i τ) (t := t)))) (ram_pos t) (hc t) (cf t)
    (fun τ h => by rw [on t τ h.2, one, hd.map_one, ← hJ t φ]; rfl) fun τ a b => off t τ fun h => b ⟨a, h⟩
  have wi : ∀ {e} {ψ : C(M.H K, ℂ)}, IsChar e ψ → (∀ τ, 0 ≤ (ind ψ (M.j p 1) - ind ψ (M.j p (i τ))).re) ∧ _ := fun h =>
    let ⟨_, c⟩ := char_ind h
    ⟨fun τ => by simpa [c.map_one] using (re_le_norm _).trans (c.norm_le _), wild cd hb ⟨isOpen_inertia, le_rfl⟩ (Subgroup.relIndex_self _) one_pos (F := fun g => ind _ (M.j p g))
      (c.comp ((M.j p).toMonoidHom.comp (i.comp (Subgroup.subtype _))) ((M.j p).continuous.comp (ci.comp continuous_subtype_val)))
      (by have := c.continuous; fun_prop) (fun _ _ => rfl) fun _ a b => (b a).elim⟩
  have same : ∀ s t, ν s = ν t → swanIntegral (inert s) (M.loc s φ) = swanIntegral (inert t) (M.loc t φ) := fun s t h => by
    obtain ⟨e, w, rfl⟩ := orb s t h
    have m := fun t => (cf t).measurable.ennreal_ofReal
    refine (div_left_inj' (Nat.cast_ne_zero.2 (ram_pos t).ne')).1 ((ENNReal.ofReal_eq_ofReal_iff (div_nonneg (wt _).1 (by simp)) (div_nonneg (wt _).1 (by simp))).1 ?_)
    rw [← (wt t).2, ← e, ← (wt _).2, (isFiltration_ram p).descends.lintegral_spread (m _), (isFiltration_ram p).descends.lintegral_spread (m _)]
    refine lintegral_congr fun s => ((hb p _ _ (hI t) (m _)).1 w s).symm.trans (lintegral_congr fun τ => ?_)
    simp only [f, map_mul, map_inv, ← lc.conj t φ (i w) _ hd.map_conj, ← lc.conj t _ (i w) _ h1.map_conj]
    rfl
  let A : Pl K → ℝ := fun v => if h : ∃ t, ν t = v then swanIntegral (inert h.choose) (M.loc h.choose φ) else 0
  have hA : ∀ t, A (ν t) = swanIntegral (inert t) (M.loc t φ) := fun t => (dite_eq_left ⟨t, rfl⟩).trans (same _ _ (Exists.choose_spec (p := fun s => ν s = ν t) _))
  refine ⟨by simp [lc.ind _ _ hd.map_conj, lc.ind _ _ h1.map_conj, one, hd.map_one, mul_comm, -map_one, -ContinuousMap.coe_one], A, fun v => ?_,
    fun t v h => ⟨(one ..).trans hd.map_one, (cd p _ d _ (hI t) (hc t)).2.1, (hν t v).1 h ▸ hA t⟩, ?_⟩
  · simp only [A]; split_ifs; exacts [(wt _).1, le_rfl]
  obtain ⟨-, a, b⟩ := wi hd
  obtain ⟨z, a', b'⟩ := wi h1
  have e : ∀ τ, (ind φ (M.j p 1) - ind φ (M.j p (τ, 1))).re = d * (ind (1 : C(M.H K, ℂ)) (M.j p 1) - ind (1 : C(M.H K, ℂ)) (M.j p (i τ))).re + ∑ t, f t τ := fun τ => by
    simp [lc.ind _ _ hd.map_conj, lc.ind _ _ h1.map_conj, one, hd.map_one, f, i, ← Finset.mul_sum, -map_one, -ContinuousMap.coe_one]; ring
  have s : ∑ v ∈ V, primeDegreeK v * A v = ∑ t : K →+* PadicAlgCl p, swanIntegral (inert t) (M.loc t φ) / ram t := by
    rw [← Finset.sum_fiberwise_of_maps_to fun t _ => (hV _).2 (mem_place ((hν t _).2 rfl))]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [← sum v hv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t ht => by rw [← (Finset.mem_filter.1 ht).2, hA, inv_mul_eq_div]
  have n := fun t (_ : t ∈ Finset.univ) => div_nonneg (wt t).1 (ram t).cast_nonneg
  simp only [e, ENNReal.ofReal_add (mul_nonneg d.cast_nonneg (z _)) (Finset.sum_nonneg fun t _ => f0 t _), ENNReal.ofReal_mul d.cast_nonneg,
    ENNReal.ofReal_sum_of_nonneg fun t _ => f0 t _] at b
  rw [lintegral_add_right _ (Finset.measurable_sum _ fun t _ => (cf t).measurable.ennreal_ofReal), lintegral_const_mul' _ _ (by simp),
    lintegral_finsetSum _ fun t _ => (cf t).measurable.ennreal_ofReal] at b
  rw [s, ← ENNReal.ofReal_eq_ofReal_iff a (add_nonneg (by positivity) (Finset.sum_nonneg n)), ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg n),
    ENNReal.ofReal_mul d.cast_nonneg, ENNReal.ofReal_sum_of_nonneg n]
  simp only [Nat.cast_one, div_one, (wt _).2] at b b'
  rw [← b, ← b']; rfl

end CondK
open GeneralLinearForms.GoodFieldModel.CondK

theorem conductor_of_goodField (E : FunctionalEquationRules) (cd : St_codim) (ms : Mass) (zt : St_zeta) (hb : HerbrandIntegralFormula) (M : Model) {ι} (cq : RationalConductorFormula ι M.j) (r : M.Rules) (n : M.EmbeddingsMatchPlaces) (wl : M.Well)
    (gK : GoodField K) : Conductor K M.fam := by
  intro γ Y hY
  obtain ⟨api, -, tr, R⟩ := r K
  choose V hV qv w hw dn using above K
  have pl : ∀ v : Pl K, ∃ p, v ∈ V p := fun v => let ⟨p, _, h⟩ := (n K).1 v; ⟨p, (hV p v).2 (mem_place h)⟩
  choose π hπ using pl
  have mem : ∀ {p v}, v ∈ V p → π v = p := fun h => prime_eq ((hV _ _).1 (hπ _)) ((hV _ _).1 h)
  have q1 : ∀ v : Pl K, 1 ≤ q v := fun v => (qv _ v (hπ v)).2 ▸ one_le_pow₀ (Nat.one_le_cast.2 (π v).2.pos)
  have key : ∀ φ (γ : Sys K), M.Tr φ γ → ∃ μ ε, ∃ a : Nat.Primes →₀ ℝ, HasRationalFunctionalEquation (down (lr γ)) μ (a.prod fun p x => ((p : ℕ) : ℝ) ^ x) ε ∧
      ∀ p, a p = artin (WeilGroup.inertia p) (fun g => ind φ (M.j p g)) (down (lr γ) p) := fun φ γ h => by
    obtain ⟨e, c⟩ := char_ind h.1.choose_spec
    obtain ⟨β, μ, ε, a, eq, -, ha⟩ := cq e _ c
    obtain rfl : down (lr γ) = β := funext fun p => (ms p e _ _ (c.comp (M.j p).toMonoidHom (M.j p).continuous) (ha p).1).1 _ ((dn p _).1 ▸ M.means K φ γ h p _ (hw p))
    exact ⟨μ, ε, a, eq, fun p => (ha p).2⟩
  have wa := (api.sat Y γ hY).1
  obtain ⟨φ, h⟩ := (M.aut K γ).1 ⟨wa, .inl gK⟩
  obtain ⟨hd, d1⟩ := tr.dim φ γ Y h hY
  obtain ⟨Y', hY', le⟩ := api.full γ wa
  rw [Nat.cast_injective ((tr.dim φ γ Y' h hY').2.symm.trans d1)] at le
  have rt : ∃ D, ∀ v, (lr γ v).card ≤ D ∧ ∀ z ∈ lr γ v, z ≠ 0 ∧ ‖z‖ ≤ 1 := ⟨_, fun v => ⟨(le v).1, fun z hz => by
    obtain ⟨k, e⟩ := ((R (π v)).2 φ γ h).1 v ((hV _ _).1 (hπ v)) z hz
    rw [← norm_pos_iff, e]
    exact ⟨Real.rpow_pos_of_pos (one_pos.trans_le (q1 v)) _, Real.rpow_le_one_of_one_le_of_nonpos (q1 v) (by linarith [k.cast_nonneg (α := ℝ)])⟩⟩⟩
  obtain ⟨μ, ε, a, eq, ha⟩ := key φ γ h
  obtain ⟨_, _, b, eq1, hb1⟩ := key _ _ tr.one
  rw [PlaceOfEmbedding₆.lr_one api] at eq1 hb1
  obtain ⟨_, _, z⟩ := zt K
  choose i1 A A0 hA sw using fun p => swan_conductor_induced cd hb r n hd (hV p)
  let c : Pl K → ℝ := fun v => Y.rank - (lr γ v).card + A (π v) v
  have c0 : ∀ v, 0 ≤ c v := fun v => add_nonneg (sub_nonneg.2 (Nat.cast_le.2 (le v).1)) (A0 _ v)
  have ab : ∀ p, a p = b p * Y.rank + ∑ v ∈ V p, primeDegreeK v * c v := fun p => by
    rw [ha, hb1, artin, artin, sw, i1, (dn p _).2, (dn p _).2, Finset.sum_congr rfl (f := fun v => _ * c v) fun v hv => by simp only [c, mem hv]; rfl]
    simp [ch, mul_add, mul_sub, Finset.sum_add_distrib, ← Finset.sum_mul]; ring
  let S := a.support ∪ b.support
  have sup : ∀ v, c v ≠ 0 → v ∈ S.biUnion V := fun v hv => Finset.mem_biUnion.2 ⟨_, by_contra fun m => by
    have := ab (π v)
    simp only [S, Finset.mem_union, not_or, Finsupp.notMem_support_iff] at m
    rw [m.1, m.2, zero_mul, zero_add, eq_comm, Finset.sum_eq_zero_iff_of_nonneg fun u _ => mul_nonneg (Nat.cast_nonneg _) (c0 u)] at this
    exact mul_ne_zero (Nat.cast_ne_zero.2 (qv _ v (hπ v)).1.ne') hv (this v (hπ v)), hπ v⟩
  have N : (a.prod fun p x => ((p : ℕ) : ℝ) ^ x) = |(discr K : ℝ)| ^ Y.rank * (Finsupp.onFinset _ c sup).prod fun v x => q v ^ x := by
    rw [(E.uniq ((E.down K _ _ _ _ z.1).1 z) eq1 .rfl).2.2.1, Finsupp.onFinset_prod _ fun _ => Real.rpow_zero _,
      a.prod_of_support_subset (s := S) Finset.subset_union_left _ fun _ _ => Real.rpow_zero _, b.prod_of_support_subset (s := S) Finset.subset_union_right _ fun _ _ => Real.rpow_zero _,
      Finset.prod_biUnion fun p _ l _ ne => Finset.disjoint_left.2 fun v x y => ne ((mem x).symm.trans (mem y)), ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    have p0 : (0 : ℝ) < (p : ℕ) := Nat.cast_pos.2 p.2.pos
    rw [ab, Real.rpow_add p0, Real.rpow_mul_natCast p0.le, Real.rpow_sum_of_pos p0]
    exact congrArg _ (Finset.prod_congr rfl fun v hv => by rw [(qv p v hv).2, Real.rpow_natCast_mul p0.le])
  have un : ∀ μ' N' ε', HasFunctionalEquation q (lr γ) μ' N' ε' ↔ μ' = μ ∧ N' = _ ∧ ε' = ε := fun μ' N' ε' =>
    (E.down K _ _ _ _ rt).trans ⟨fun x => (E.uniq x eq .rfl).2, fun ⟨x, y, z⟩ => x ▸ y ▸ z ▸ eq⟩
  refine ⟨_, c0, fun p t v hv => ?_, μ, ε, N ▸ un, fun l T ⟨_, μ', N', ε', Λ, m, s, n0, e1, df, fe, _, pr⟩ => ?_⟩
  · obtain ⟨x, y, z⟩ := hA p t v hv
    obtain rfl := mem ((hV p v).2 (mem_place hv))
    simp only [wl K φ γ h, artin, x, ← z]
    exact ⟨y, rfl⟩
  · exact ((un ..).1 ⟨rt, s, n0, e1, T, Λ, df, fe, fun s hs => pr s (one_lt_two.trans hs)⟩).1 ▸ m

end GeneralLinearForms.GoodFieldModel
