import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.SphericalWhittaker.LastRowsMinor

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Least
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂

theorem s_low (h2 : St_proj) (h3 : St_mul) (h5 : St_sph) : St_low := by
  intro μ n k L hμ hk hL
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [add_le_add_iff_right] at hL
  have cl := fun {M} {f f' : GL (Fin (j + k)) ℝ → ℂ} => s_JacquetFunctionals_St_k1d ℝ _ M f f'
  have val : ∀ {k'} {S : Fam (GL (Fin (j + k)) ℝ) (j + k) k'}, IsFam (MonoidHom.id _) S → (∀ x, S x ∈ NormalisedPrincipalSeries L) → S ≠ 0 →
      ∃ σ : Fin k' ≃ Fin k, S ((fun b => Pi.single (Fin.natAdd j b) 1) ∘ σ) 1 ≠ 0 := fun hS mem h0 => by
    obtain ⟨I, hI, r, ne⟩ := fam_value hS mem h0
    have e : Set.range I = Set.range (Fin.natAdd j) := Set.ext fun a => by
      rw [r, (hL a a.2).2]
      exact ⟨fun h => ⟨⟨a - j, by omega⟩, Fin.ext (by simp; omega)⟩, by rintro ⟨b, rfl⟩; simp⟩
    refine ⟨(Equiv.ofInjective I hI).trans ((Equiv.subtypeEquivRight (Set.ext_iff.1 e)).trans (Equiv.ofInjective _ (Fin.natAdd_injective _ j)).symm), ?_⟩
    convert ne using 3 with b
    simp [Equiv.apply_ofInjective_symm]
  refine ⟨fun k' hk' S hS => by_contra fun h0 => hk' (Fin.equiv_iff_eq.1 ⟨(val hS.1 hS.2 h0).choose⟩), ?_⟩
  let L' : List CharacterEntry := List.ofFn fun i : Fin (j + k) => L.getD i 0 - if j ≤ i then tau ℝ else 0
  have hL' : ∀ i < j + k, L'.getD i 0 = L.getD i 0 - if j ≤ i then tau ℝ else 0 := fun i hi => LastPlaceShiftOperator.getD_ofFn _ i hi
  obtain ⟨s, hs, us⟩ := h2.1 (j + k) L' 0 fun i hi => by
    have := (hL i hi).2
    rw [Int.odd_iff] at this
    rw [hL' i hi]; split_ifs <;> simp only [tau, Prod.fst_sub, Prod.fst_zero] <;> omega
  have inv : ∀ o, IsUnitaryGL o → ∀ g, s (g * o) = s g := fun o ho => congrFun (us (fun g => s (g * o)) ⟨(cl hs.1 hs.1).2.2.2.2 o, fun o' ho' => by
    simpa using hs.2 _ ((s_JacquetFunctionals_St_k2 ℝ _).2.1 o' o ho' ho).2.2⟩)
  have mem : ∀ x, ∀ f ∈ NormalisedPrincipalSeries L', Del x * f ∈ NormalisedPrincipalSeries L := fun x f hf => ⟨SmoothFunctionsOnGL.smooth_mul_of_smooth (lastRowsMinor_smooth x) hf.1, fun y t g hy => by
    have : ∀ i : Fin (j + k), ArchimedeanWhittaker.ch (L.getD i 0) (t i) = (if j ≤ i then ((t i).val : ℂ) else 1) * ArchimedeanWhittaker.ch (L'.getD i 0) (t i) := fun i => by
      rw [← sub_add_cancel (L.getD i 0) (if j ≤ i then tau ℝ else 0), ← hL' i i.2, mul_comm]
      split_ifs
      · rw [LastPlaceShiftOperator.character_add₄, LastPlaceShiftOperator.character_tau_apply]; simp [cc]
      · simp
    have p : ∏ i : Fin (j + k), (if j ≤ i then ((t i).val : ℂ) else 1) = ∏ b, ((t (Fin.natAdd j b)).val : ℂ) := by
      simp [Fin.prod_univ_add, fun c : Fin j => c.2.not_ge]
    rw [Pi.mul_apply, Pi.mul_apply, Del_left x y t g hy, hf.2 y t g hy]
    simp only [this, Finset.prod_mul_distrib, p]; ring⟩
  let S : Fam (GL (Fin (j + k)) ℝ) (j + k) k := AlternatingMap.pi fun g => ((minor j k).compLinearMap g.val.mulVecLin).smulRight (s g)
  have hS : ∀ x, S x = Del x * s := fun x => funext fun g => real_smul
  have fam : IsFam (MonoidHom.id _) S := fun o x g ho => by simp [hS, Del_mul, inv o ho]
  refine ⟨S, ⟨fam, fun x => hS x ▸ mem x s hs.1⟩, ?_, fun S' hS' => ?_⟩
  · obtain ⟨g, hg⟩ := Function.ne_iff.1 (h5 μ _ L' 0 s hμ hs fun A b hb a ha e => by
      have := congrArg re e
      rw [add_re, hL' a (by omega), hL' b hb, Prod.snd_sub, Prod.snd_sub, sub_re, sub_re, (hL a (by omega)).1, (hL b hb).1] at this
      have A0 := A.cast_nonneg (α := ℝ)
      split_ifs at this
      · simp at this; linarith
      · omega
      · simp [tau, dd] at this; linarith
      · simp at this; linarith)
    refine ⟨fun a => g⁻¹.val *ᵥ fst j k a, fun h0 => hg ?_⟩
    have := h3 μ _ L L' _ hμ (lastRowsMinor_smooth _) Del_right (mem _) _ ((cl hs.1 hs.1).2.2.2.2 g)
    rw [lastRowsMinor_longWeyl, one_mul] at this
    refine this.symm.trans (Eq.trans (congrArg _ (funext fun x => ?_)) (congrFun h0 g))
    simp [hS, Del_mul]
  · set e : Fin k → Fin (j + k) → ℝ := fun b => Pi.single (Fin.natAdd j b) 1
    have one : S e 1 = 1 := by
      have : (Matrix.of fun a b => e a (Fin.natAdd j b)) = 1 := by ext a b; simp [e, one_apply, Pi.single_apply, eq_comm]
      simp [hS, Del, minor_apply, this, hs.2 1 (by simp [IsUnitaryGL])]
    refine ⟨S' e 1, eq_of_sub_eq_zero (by_contra fun h0 => ?_)⟩
    obtain ⟨σ, hσ⟩ := val (fun o x g ho => by simp only [AlternatingMap.sub_apply, AlternatingMap.smul_apply, Pi.sub_apply, Pi.smul_apply, fam o x g ho, hS'.1 o x g ho])
      (fun x => by convert (cl (hS x ▸ mem x s hs.1) (hS'.2 x)).1 (-S' e 1) using 1; simp [sub_eq_neg_add]) h0
    exact hσ (by rw [AlternatingMap.map_perm]; simp [one])

end GeneralLinearForms.Least
