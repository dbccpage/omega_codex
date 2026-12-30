import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.Uniqueness
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.IwasawaDecomposition

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

namespace GeneralLinearForms.Proofs₂.HeightParameterBounds
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

theorem dd2 : dd ℂ = 2 := Complex.finrank_real_complex
theorem rA_complex_apply (x : CharacterEntry) : rA ℂ x = x.2 + (x.1 : ℂ) / 2 := by unfold rA; rw [dd2]; push_cast; ring
theorem rB_complex_apply (x : CharacterEntry) : rB ℂ x = x.2 - (x.1 : ℂ) / 2 := by unfold rB; rw [dd2]; push_cast; ring

theorem mapA_neg (Φ : Multiset CharacterEntry) : (Φ.map fun x => -x).map (rA ℂ) = (Φ.map (rA ℂ)).map fun z => -z := by
  rw [Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun x _ => ?_
  simp only [Function.comp, rA_complex_apply, Prod.snd_neg, Prod.fst_neg]; push_cast; ring
theorem map_neg_map_rB (Φ : Multiset CharacterEntry) : (Φ.map fun x => -x).map (rB ℂ) = (Φ.map (rB ℂ)).map fun z => -z := by
  rw [Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun x _ => ?_
  simp only [Function.comp, rB_complex_apply, Prod.snd_neg, Prod.fst_neg]; push_cast; ring
theorem sum_map_rA (Φ : Multiset CharacterEntry) : (Φ.map (rA ℂ)).sum = rA ℂ Φ.sum := by
  induction Φ using Multiset.induction_on with
  | empty => simp [rA_complex_apply]
  | cons a s ih => rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, ih]; simp only [rA_complex_apply, Prod.snd_add, Prod.fst_add]; push_cast; ring
theorem sum_map_rB (Φ : Multiset CharacterEntry) : (Φ.map (rB ℂ)).sum = rB ℂ Φ.sum := by
  induction Φ using Multiset.induction_on with
  | empty => simp [rB_complex_apply]
  | cons a s ih => rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, ih]; simp only [rB_complex_apply, Prod.snd_add, Prod.fst_add]; push_cast; ring
theorem inj (x y : CharacterEntry) (h1 : rA ℂ x = rA ℂ y) (h2 : rB ℂ x = rB ℂ y) : x = y := by
  rw [rA_complex_apply, rA_complex_apply] at h1; rw [rB_complex_apply, rB_complex_apply] at h2
  have e2 : x.2 = y.2 := by linear_combination (h1 + h2) / 2
  have e1 : (x.1 : ℂ) = y.1 := by linear_combination h1 - h2
  exact Prod.ext (by exact_mod_cast e1) e2

theorem eig_par {k : Type} [Field k] [NumberField k] {f : Form k} (h : Eigen f) : ∃ (S : Finset (Pl k)) (a : Sys k), Par f S a := by
  have hfin : {v : Pl k | ¬ ∃ a, Sat v f.φ a}.Finite := h
  refine ⟨hfin.toFinset, fun v => if e : ∃ a, Sat v f.φ a then e.choose else 0, fun v hv => ?_⟩
  have e : ∃ a, Sat v f.φ a := by
    by_contra hn; exact hv (hfin.mem_toFinset.2 hn)
  simp only [dif_pos e]; exact e.choose_spec

theorem main : BasicComplexParametersExist → ArchimedeanModels.PrincipalSeriesModelExists → St_cs → ModelWhittakerSquareIntegrability → HeightBoundOfSquareIntegrability → ArchimedeanExponentsOfDual → ArchimedeanListsOfTwist → ArchimedeanExponentsOfCentralCharacter → ComplexExponentsNegativeConjugate → UnlinkedRearrangementSymmetries → ArchimedeanWhittaker.UnlinkedRearrangementUnique → ArchimedeanRankinSelberg.ExistsUnitaryProbabilityMeasure → ComplexPlaceParametersExist := by
  intro hphB _ hcs hun hhtL hilD hilW hilT hilC hsrt hunl hnuk k _ _ _ _ ι _ A μ hμ
  obtain ⟨Φ, hB⟩ := hphB k ι A μ hμ
  let T : Form k → ι → List CharacterEntry := fun f w => (Φ f w).toList
  have hT : ∀ f w, (T f w : Multiset CharacterEntry) = Φ f w := fun f w => Multiset.coe_toList _
  have hIs : ∀ f, Eigen f → IsArchimedeanParameterList μ A f (T f) := fun f hf => (hB.mdl f (T f) hf (hT f)).1
  have hSr : ∀ f, Eigen f → ∀ w, IsUnlinkedRearrangement (T f w) (Φ f w) := fun f hf w => hB.chr f (T f) hf (hIs f hf) w
  have hz : ∀ f w, ∀ x ∈ Φ f w, Eigen f := by
    intro f w x hx
    by_contra hn
    rw [hB.zero f hn] at hx; exact absurd hx (Multiset.notMem_zero x)
  have hmir : ∀ f w, (Φ f w).map (fun x => (x.1, -conj x.2)) = Φ f w := by
    intro f w
    by_cases hf : Eigen f
    · exact hunl _ _ _ (hsrt.2.2.1 _ _ (hSr f hf w) (hilC k ι A μ f (T f) hμ hf (hIs f hf) w)) (hSr f hf w)
    · rw [hB.zero f hf]; rfl
  have hlow : ∀ f w, ∀ x ∈ Φ f w, -1 / 2 < x.2.re := by
    intro f w x hx
    have hf := hz f w x hx
    obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem hx
    let L : ι → List CharacterEntry := Function.update (T f) w (rest.toList ++ [x])
    have hLw : L w = rest.toList ++ [x] := by simp only [L, Function.update_self]
    have hL : ∀ j, (L j : Multiset CharacterEntry) = Φ f j := by
      intro j
      by_cases e : j = w
      · subst e
        rw [hLw, ← Multiset.coe_add, Multiset.coe_toList, hrest, Multiset.coe_singleton, add_comm, Multiset.singleton_add]
      · simp only [L, Function.update_of_ne e]; exact hT f j
    obtain ⟨S, a, hpar⟩ := eig_par hf
    obtain ⟨M, 𝒰, _, hCS, hne, _⟩ := hcs k f S a hpar
    obtain ⟨hisl, hmdl⟩ := hB.mdl f L hf hL
    obtain ⟨ν, hν⟩ := hnuk ℂ f.n
    have hU := hun k ℂ ι A μ hμ f ν M 𝒰 L 1 hν hCS (Or.inl rfl) (hmdl 1 M 𝒰 (Or.inl rfl) hCS hne) w
    rw [hLw] at hU
    refine hhtL ℂ μ hμ f.n ν 1 rest.toList x hν one_ne_zero (by rw [← hLw]; exact hisl.1 w) fun φ hφ => ?_
    have := (hU φ hφ).1
    rwa [Int.cast_one] at this
  refine ⟨Φ, hB.same, ?_, ?_, ?_, hmir, ?_, ?_, ?_, hB.mdl⟩
  · intro f w hf
    rw [← (hIs f hf).1 w, Multiset.length_toList]
  · intro f w x hx
    have l1 := hlow f w x hx
    have hx' : (x.1, -conj x.2) ∈ Φ f w := by rw [← hmir f w]; exact Multiset.mem_map_of_mem _ hx
    have l2 := hlow f w _ hx'
    simp only [Complex.neg_re, Complex.conj_re] at l2
    rw [abs_lt]; constructor <;> linarith
  · intro f w x hx
    exact (hSr f (hz f w x hx) w).2.2 x hx
  · intro f g w h
    have hf : Eigen f := h.mono fun v ⟨a, ha, _⟩ => ⟨a, ha⟩
    have hg : Eigen g := h.mono fun v ⟨a, _, ha⟩ => ⟨_, ha⟩
    have e := hilD k ℂ ι A μ f g (T f) (T g) hμ (hIs f hf) (hIs g hg) h w
    rw [hT f w] at e
    refine hunl _ _ _ (hSr g hg w) ⟨?_, ?_, (hsrt.1 _ _ (hSr f hf w)).2.2⟩
    · rw [mapA_neg, e.1]
    · rw [map_neg_map_rB, e.2]
  · intro f g w h
    have hf : Eigen f := h.mono fun v ⟨a, ha, _⟩ => ⟨a, ha⟩
    have hg : Eigen g := h.mono fun v ⟨a, _, ha⟩ => ⟨_, ha⟩
    have e := hilT k ℂ ι A μ f g (T f) (T g) hμ (hIs f hf) (hIs g hg) h w
    rw [hT f w, hT g w, sum_map_rA, sum_map_rB] at e
    obtain ⟨x, hx, hxa⟩ := Multiset.map_eq_singleton.1 e.1
    rw [hx] at e
    simp only [Multiset.map_singleton, Multiset.singleton_inj] at e
    rw [hx, inj x _ e.1 e.2]
  · intro f g χ w hχ h
    have hf : Eigen f := h.mono fun v ⟨a, e, ha, _, _⟩ => ⟨a, ha⟩
    have hc : Eigen χ := h.mono fun v ⟨a, e, _, ha, _⟩ => ⟨_, ha⟩
    have hg : Eigen g := h.mono fun v ⟨a, e, _, _, ha⟩ => ⟨_, ha⟩
    have h1 : ∀ j, ∃ x, T χ j = [x] := fun j => List.length_eq_one_iff.1 (by rw [(hIs χ hc).1 j, hχ])
    choose x hx using h1
    have hTχ : T χ = fun j => [x j] := funext hx
    have i1 := hIs χ hc
    rw [hTχ] at i1
    have i2 := hilW k ℂ ι A μ f g χ (T f) x hμ (hIs f hf) i1 h
    have s1 := hB.chr g _ hg i2 w
    have s2 := hsrt.2.1 _ _ (x w) (hSr f hf w)
    rw [hunl _ _ _ s1 s2, ← hT χ w, hx w]
    unfold tR
    simp only [Multiset.coe_singleton, Multiset.map_singleton, Multiset.bind_singleton]

end GeneralLinearForms.Proofs₂.HeightParameterBounds
