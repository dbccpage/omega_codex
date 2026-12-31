import Gln.AutomorphicForms.GeneralLinear.Proofs.EulerProductPoles.UnitaryTwistLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped ComplexConjugate NNReal ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.TwistFiniteness
open GeneralLinearForms.SatakeSystemBackground

theorem main : GeneralLinearForms.NumberFieldPlaces.St_q1 → GeneralLinearForms.EulerProductPoles.ClosedFamilyProductTerms → GeneralLinearForms.EulerProductPoles.St_lev → GeneralLinearForms.EulerProductPoles.St_term → GeneralLinearForms.EulerProductPoles.St_ord →
    GeneralLinearForms.EulerProductPoles.TwistingCharactersFinite := by
  intro _ _ hlev hterm hord Θ F _ _ S C hok c d
  classical
  have hApi := hok.api F
  obtain ⟨m, hm⟩ := C.prods d (C.dual c)
  refine ⟨(m.map Prod.snd).toFinset, ?_⟩
  intro T e he hAE
  obtain ⟨l, η, -, hl12, -, hlv, -⟩ := hlev Θ F S C hApi d
  obtain ⟨l', -, -, -, -, hlv', -⟩ := hlev Θ F S C hApi (C.dual c)
  have hterm' := hterm Θ F S C hok d (C.dual c) m l l' hm hlv hlv'
  have hfin : {v | ¬ (tw (C.sys c) e v = C.sys d v)}.Finite := Filter.eventually_cofinite.mp hAE
  set S' : Finset (Pl F) := S ∪ T ∪ hfin.toFinset with hS'
  have hSS : S ⊆ S' := fun v hv => by simp [hS', hv]
  have hTS : T ⊆ S' := fun v hv => by simp [hS', hv]
  have hEq : ∀ v ∉ S', tw (C.sys c) e v = C.sys d v := by
    intro v hv; by_contra h; exact hv (by simp [hS', h])
  set ce : Pl F → ℂ := fun v => conj (e v) with hce
  have hcusp_e : Θ.Cusp S' (ch e) := hApi.mono T S' (ch e) hTS he
  have hcusp_ce : Θ.Cusp S' (ch ce) := by
    have h := hApi.cj S' (ch e) hcusp_e
    have : cj (ch e) = ch ce := by funext v; simp [cj, ch, hce]
    rwa [this] at h
  have hnorm : ∀ v ∉ S', ‖e v‖ = 1 := by
    intro v hv
    have := (hApi.nrm T (ch e) he v (fun h => hv (hTS h))).1
    simpa [ch] using this
  obtain ⟨o, ho1, ho2⟩ := hord Θ F S' hok
  set m3 := (m.map fun x => (x.1, C.sys x.2)).map fun x => (x.1, tw x.2 ce) with hm3
  have hT3 : Terms S' (C.sys d) (cj (tw (C.sys c) e)) m3 := by
    intro v hv
    have hvS : v ∉ S := fun h => hv (hSS h)
    have h1 := terms_tw S (C.sys d) (C.sys (C.dual c)) (m.map fun x => (x.1, C.sys x.2)) ce hm v hvS
    rw [conj_twist_apply, ← C.dual_eq c v hvS]
    exact h1
  have hcusp_d : Θ.Cusp S' (C.sys d) := hApi.mono S S' _ hSS (C.cusp d)
  have hcusp_b : Θ.Cusp S' (tw (C.sys c) e) :=
    hApi.tw S' _ e (hApi.mono S S' _ hSS (C.cusp c)) hcusp_e
  have hm3c : ∀ x ∈ m3, Θ.Cusp S' x.2 ∧ |x.1| < 1 / 2 := by
    intro x hx
    rw [hm3, Multiset.map_map, Multiset.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨hApi.tw S' _ ce (hApi.mono S S' _ hSS (C.cusp y.2)) hcusp_ce, ?_⟩
    have := (hterm' y hy).1
    simp only [Function.comp]
    linarith
  obtain ⟨h0, -, -⟩ := ho2 (C.sys d) (tw (C.sys c) e) m3 hcusp_d hcusp_b hT3 hm3c 0
  have hEO : EqOff S' (C.sys d) (tw (C.sys c) e) := fun v hv => (hEq v hv).symm
  have hsum := h0 rfl
  rw [if_pos hEO] at hsum
  have hex : ∃ x ∈ m3, 0 < o (0 - x.1) x.2 := by
    by_contra hne
    push Not at hne
    have h3 : (m3.map fun x => o (0 - x.1) x.2).sum ≤ (m3.map fun _ => (0 : ℤ)).sum :=
      Multiset.sum_map_le_sum_map _ _ (fun x hx => hne x hx)
    simp only [Multiset.map_const', Multiset.sum_replicate, smul_zero] at h3
    linarith
  obtain ⟨x, hx, hpos⟩ := hex
  have hx' := hx
  rw [hm3, Multiset.map_map, Multiset.mem_map] at hx'
  obtain ⟨y, hy, rfl⟩ := hx'
  obtain ⟨-, hone⟩ := ho1 _ _ (hm3c _ hx).1 hpos
  refine ⟨y.2, Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hy), ?_⟩
  refine Filter.eventually_cofinite.mpr ((S'.finite_toSet).subset ?_)
  intro v hv
  by_contra hvS
  apply hv
  have := hone v hvS
  simp only [Function.comp, tw, one] at this
  simp only [ch]
  exact eq_of_tw_one _ _ (hnorm v hvS) this

end GeneralLinearForms.Proofs₂.TwistFiniteness
