import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.SphericalFunction.OnePlace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalFunctionProduct
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.MirabolicFactorization

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem step {v : Pl k} (hq : 2 ≤ q v) (huq : PieriFunctionUniqueness) (hsh : ShintaniFormula₂) (hi : LocalIwasawaDecomposition₃) (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n)
    (hp1 : ∀ x y : Ad k, psi (x + y) = psi x * psi y) (hp0 : psi (0 : Ad k) = 1) {S : Finset (Pl k)} (hU : IsUnramifiedCharacterOff (1 : k) S)
    {D : (Ad k)ˣ} (hD : IsDif D) {a : Sys k} {sh : G k n → ℂ} (H : IsSphericalWhittakerOff 1 S a sh) (hv : v ∉ S)
    (x : GL (Fin n) (v.adicCompletion k)) (g : G k n) (hg : gv v g ∈ KO v n) : sh (finitePlaceEmbedding v x * g) = sh (finitePlaceEmbedding v x) * sh g := by
  obtain ⟨ϖ, hϖ⟩ := ux v
  have q0 : 0 < q v := by linarith
  have ha : (a v).prod ≠ 0 := Multiset.prod_ne_zero fun h0 => by
    have := ((H.sat v hv).2 0 h0).1
    rw [norm_zero] at this
    linarith [inv_pos.2 (pow_pos q0 2)]
  have hQ : ∀ l : Fin n → ℤ, (√(q v) : ℂ) ^ twoRhoPairing l ≠ 0 := fun l => by
    apply zpow_ne_zero
    have : 0 < √(q v) := Real.sqrt_pos.2 q0
    exact_mod_cast this.ne'
  have A : ∀ (l : Fin n → ℤ) (g : G k n), gv v g ∈ KO v n →
      sh (finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g) * (√(q v) : ℂ) ^ twoRhoPairing l = sh g * sel n (a v) l := by
    intro l g hg
    have hP := loc' hq hsh hb hc hp1 hp0 sh 1 D ϖ (a v) hD hϖ ha (H.sat v hv).1 (spherical_unipotent_equivariant hc H hv) (fun _ => 1) g
      (fun i hi => (GeneralLinearForms.Proofs₂.EisensteinShintaniFormula.base_one hU hD i).2.2 hi v (by simpa using hv)) hg
    have hs := (pieri_normalised_spec huq hP).2 l
    have h0 : (dg fun j : Fin n => ϖ ^ (0 : Fin n → ℤ) j) = 1 := by
      rw [← diagonalUnits_one₃]; congr 1
    have hr : twoRhoPairing (0 : Fin n → ℤ) = 0 := by simp [twoRhoPairing]
    simp only [h0, hr, map_one, mul_one, one_mul, zpow_zero, GeneralLinearForms.Proofs₂.EisensteinShintaniFormula.diagonal_const_one] at hs
    exact hs
  obtain ⟨l, y, κ, hy, hκ, rfl⟩ := (hi k v n ϖ hϖ x).exists
  have B : ∀ g : G k n, gv v g ∈ KO v n → sh (finitePlaceEmbedding v (y * dg (fun j => ϖ ^ l j) * κ) * g) =
      psi (ev v (sup 0 y)) * (sel n (a v) l / (√(q v) : ℂ) ^ twoRhoPairing l) * sh g := by
    intro g hg
    rw [map_mul, map_mul, mul_assoc, mul_assoc, spherical_unipotent_equivariant_local hc H hv y _ hy]
    have hg' : gv v (finitePlaceEmbedding v κ * g) ∈ KO v n := by
      rw [map_mul, (hc.jF v κ).2.1]; exact mul_mem hκ hg
    have e1 := A l _ hg'
    have e2 : sh (finitePlaceEmbedding v κ * g) = sh g := by
      have := key2 hc v (fun _ => 1) g κ
      rw [GeneralLinearForms.Proofs₂.EisensteinShintaniFormula.diagonal_const_one, one_mul, one_mul] at this
      rw [this]
      exact (H.sat v hv).1.2.1 _ (mul_mem (mul_mem (inv_mem hg) hκ) hg) g
    rw [e2] at e1
    have := hQ l
    field_simp
    linear_combination psi (ev v (sup 0 y)) * e1
  have h1 := B 1 (by rw [map_one]; exact one_mem _)
  rw [mul_one, H.one, mul_one] at h1
  rw [B g hg, h1]

theorem glob (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) {S : Finset (Pl k)} {a : Sys k} {sh : G k n → ℂ} (H : IsSphericalWhittakerOff 1 S a sh)
    (st : ∀ v ∉ S, ∀ (x : GL (Fin n) (v.adicCompletion k)) (g : G k n), gv v g ∈ KO v n → sh (finitePlaceEmbedding v x * g) = sh (finitePlaceEmbedding v x) * sh g)
    (T : Finset {v // v ∉ S}) : ∀ g : G k n, (∀ v : {v // v ∉ S}, v ∉ T → gv v.1 g ∈ KO v.1 n) →
      sh g = ∏ v ∈ T, sh (finitePlaceEmbedding v.1 (gv v.1 g)) := by
  induction T using Finset.induction_on with
  | empty =>
    intro g hg
    obtain ⟨x, hx1, hx2⟩ := hc.ex 1 (fun v => if v ∈ S then 1 else gv v g)
      ((hc.ae g).mono fun v hv => by
        show (if v ∈ S then 1 else gv v g) ∈ KO v n
        split_ifs
        · exact one_mem _
        · exact hv)
    rw [H.dep g x fun v hv => by rw [hx2, if_neg hv]]
    have := spherical_invariant_maximalCompact hb hc H hx1 (fun v hv => by rw [hx2, if_pos hv]) (fun v => by
      rw [hx2]; split_ifs with h
      · exact one_mem _
      · exact hg ⟨v, h⟩ (by simp)) 1
    rw [one_mul, H.one] at this
    simpa using this
  | insert v T hvT ih =>
    intro g hg
    have e : g = finitePlaceEmbedding v.1 (gv v.1 g) * (finitePlaceEmbedding v.1 (gv v.1 g)⁻¹ * g) := by
      rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
    have c1 : gv v.1 (finitePlaceEmbedding v.1 (gv v.1 g)⁻¹ * g) = 1 := by
      rw [map_mul, (hc.jF v.1 _).2.1, inv_mul_cancel]
    have c2 : ∀ w, w ≠ v.1 → gv w (finitePlaceEmbedding v.1 (gv v.1 g)⁻¹ * g) = gv w g := fun w hw => by
      rw [map_mul, (hc.jF v.1 _).2.2 w hw, one_mul]
    rw [Finset.prod_insert hvT]
    conv_lhs => rw [e]
    rw [st v.1 v.2 _ _ (by rw [c1]; exact one_mem _), ih (finitePlaceEmbedding v.1 (gv v.1 g)⁻¹ * g) fun w hw => ?_]
    · congr 1
      refine Finset.prod_congr rfl fun w hw => ?_
      rw [c2 w.1 fun h => hvT (by rwa [← Subtype.ext h])]
    · by_cases h : w = v
      · subst h; rw [c1]; exact one_mem _
      · rw [c2 w.1 fun h' => h (Subtype.ext h')]
        exact hg w (by simp [h, hw])

theorem main : NumberFieldPlaces.St_q1 → SymmetricFunctions.PieriFunctionUniqueness → SymmetricFunctions.ShintaniFormula₂ → SymmetricFunctions.LocalIwasawaDecomposition₃ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_dif → SphericalWhittakerFactorisation := by
  intro hq huq hsh hi hb hc hpsi hdif k _ _ n S a sh hU H
  obtain ⟨D, hD⟩ := hdif k
  have hp0 : psi (0 : Ad k) = 1 := by
    have := (hpsi k).2.2.2.1 0
    rwa [map_zero] at this
  refine ⟨fun v x => sh (finitePlaceEmbedding v x), fun v hv => ⟨⟨⟨D, hD, ?_⟩, fun y g hy => ?_, fun x hx g => ?_, fun ϖ hϖ i hi g => ?_⟩,
    by beta_reduce; rw [map_one]; exact H.one⟩, fun g => ?_⟩
  · have := hU.2 D hD v (by simpa using hv)
    rw [map_one, map_one, norm_one] at this
    exact this.symm
  · beta_reduce; rw [map_mul]; exact spherical_unipotent_equivariant_local (hc k n) H hv y _ hy
  · beta_reduce; rw [map_mul]; exact (H.sat v hv).1.2.1 x hx _
  · have := (H.sat v hv).1.2.2 ϖ hϖ i hi (finitePlaceEmbedding v g)
    simp only [map_mul]
    exact this
  · have fin : {v : {v // v ∉ S} | gv v.1 g ∉ KO v.1 n}.Finite :=
      (Filter.eventually_cofinite.1 ((hc k n).ae g)).preimage Subtype.val_injective.injOn
    rw [finprod_eq_prod_of_mulSupport_subset (fun v : {v // v ∉ S} => sh (finitePlaceEmbedding v.1 (gv v.1 g))) (s := fin.toFinset) ?_]
    · exact glob (hb k) (hc k n) H (fun v hv x g hg =>
        step ((hq k).1 v) huq hsh hi (hb k) (hc k n) (hpsi k).1 hp0 hU hD H hv x g hg) fin.toFinset g
        (fun v hv => by simpa using hv)
    · intro v hv
      simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
      intro hk
      apply hv
      have := (H.sat v.1 v.2).1.2.1 _ hk 1
      rw [one_mul, H.one] at this
      exact this

end GeneralLinearForms.Proofs₂.SphericalFunctionProduct
