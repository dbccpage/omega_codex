import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.TrivialCharacters
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriPrincipalSeriesEmbedding
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity

theorem prod_div_telescope (d : ℕ → ℂ) (hd : ∀ j, d j ≠ 0) : ∀ i : ℕ, ((List.range i).map fun j => d (j + 1) / d j).prod = d i / d 0 := by
  intro i
  induction i with
  | zero => simp [hd 0]
  | succ i ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have := hd i; have := hd 0
    field_simp

theorem norm_unit {k : Type} [Field k] [NumberField k] (v : Pl k) (x : (v.adicCompletion k)ˣ) (h : Valued.v x.val = 1) : ‖x.val‖ = 1 := by
  have h1 : ‖x.val‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.mpr h.le
  have h2 : ‖x.val⁻¹‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.mpr (by rw [map_inv₀, h, inv_one])
  rw [norm_inv] at h2
  have h0 : 0 < ‖x.val‖ := norm_pos_iff.mpr x.ne_zero
  have h3 : 1 ≤ ‖x.val‖ := by rwa [inv_le_one₀ h0] at h2
  linarith

set_option maxHeartbeats 1000000 in
theorem main : NumberFieldPlaces.St_q1 → ClassAdmissibility.ClassInnerProductProperties → ExistsTriangularEigenvectorOfLevel → CharacterAgreesOnUnits → IwahoriCharacterEigenform → IwahoriCharacterTorusAction → PrincipalSeriesOfTorusActions → St_embX → PrincipalSeriesOfRamifiedExponents := by
  intro hq hipT hxe1 hxe2 hes1 hes2 hes3 hemb k _ _ _ _ v ϖ f r ξ α hϖ hX
  obtain ⟨r', ξ', ψ₀, c, hξ', hCh, hCl, hIw, hU⟩ := hxe1 k v ϖ f r ξ α hϖ hX
  set t : v.adicCompletion k := ϖ.val ^ r' with ht
  have hL : IsUniformiserAndLevel v ϖ t := ⟨hϖ, hCh.1, hCh.2.1⟩
  have hαl : α.length = f.n := hX.2.1
  have hα0 : (0 : ℂ) ∉ α := hX.2.2.1
  have hq0 : 0 < q v := by have := (hq k).1 v; linarith
  have hs0 : 0 < √(q v) := Real.sqrt_pos.mpr hq0
  have hsc : ((√(q v) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have htk : ∀ i, (α.take i).prod ≠ 0 := fun i => List.prod_ne_zero fun h0 => hα0 (List.mem_of_mem_take h0)
  have hc0 : ∀ i, 0 < i → i ≤ f.n → c i ≠ 0 := by
    intro i hi hi' h0
    have := (hU i hi hi').2
    rw [h0, norm_zero] at this
    exact (mul_pos (pow_pos hs0 _) (norm_pos_iff.mpr (htk i))).ne this
  obtain ⟨ζ, hζs, hClζ, hIwζ, hadj⟩ := hes1 k v ϖ t ξ' f ψ₀ c hϖ hCh hCl hIw fun i hi hi' => (hU i hi hi').1
  obtain ⟨F, hF1, hF2, hF3, hF4, hF5⟩ := hes2 k v ϖ t ξ' f ψ₀ ζ c hϖ hCh hCl hζs hClζ hIwζ hc0 hadj
  choose lab hlab using fun a : ℕ => hxe2 k v ϖ t (ξ' a) hL (hCh.2.2.1 a)
  set d : ℕ → ℂ := fun i => if 0 < i ∧ i ≤ f.n then c i / ((√(q v) : ℝ) : ℂ) ^ (i * (f.n - i)) else 1 with hd
  have hd0 : ∀ j, d j ≠ 0 := by
    intro j; simp only [hd]
    split_ifs with hj
    · exact div_ne_zero (hc0 j hj.1 hj.2) (pow_ne_zero _ hsc)
    · exact one_ne_zero
  have hd00 : d 0 = 1 := by simp [hd]
  set L : List (CharactersOfLevelTrivialAt v ϖ t × ℂ) := (List.range f.n).map fun j => (lab j, d (j + 1) / d j) with hLd
  have hLl : L.length = f.n := by simp [hLd]
  have hLn : ∀ x ∈ L, x.2 ≠ 0 := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    exact div_ne_zero (hd0 _) (hd0 _)
  have hget : ∀ a < f.n, L.getD a (1, 1) = (lab a, d (a + 1) / d a) := by
    intro a ha
    rw [List.getD_eq_getElem _ _ (by rw [hLl]; exact ha)]
    simp [hLd]
  have htake : ∀ i ≤ f.n, ((L.map Prod.snd).take i).prod = d i := by
    intro i hi
    rw [hLd, List.map_map, ← List.map_take, List.take_range, min_eq_left hi]
    have := prod_div_telescope d hd0 i
    rw [hd00, div_one] at this
    exact this
  have hInd : Ind (chL L) F := by
    refine hes3 k v ϖ t f.n L F hL hLl hLn hF1 (fun dd g hdd => ?_) (fun i hi hi' g => ?_)
    · rw [hF2 dd g hdd, Units.coe_prod]
      congr 1
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [hget a a.isLt, hlab a (dd a) (hdd a)]
    · rw [hF3 i hi hi' g, htake i hi']
      simp only [hd, if_pos (And.intro hi hi')]
      have hp : ((√(q v) : ℝ) : ℂ) ^ (i * (f.n - i)) ≠ 0 := pow_ne_zero _ hsc
      push_cast
      field_simp
  have hone : ∀ (Φ : GL (Fin f.n) (v.adicCompletion k) → ℂ) (x : GL (Fin f.n) (v.adicCompletion k)), (Finsupp.single x (1 : ℂ)).sum (fun y a => a * Φ y) = Φ x := fun Φ x => by
    rw [Finsupp.sum_single_index (by ring), one_mul]
  have hFne : F ≠ 0 := by
    intro h0
    have e1 : (fun g => (Finsupp.single (1 : GL (Fin f.n) (v.adicCompletion k)) (1 : ℂ)).sum fun x a => a * ζ (g * finitePlaceEmbedding v x)) = ζ := by
      funext g; rw [hone fun x => ζ (g * finitePlaceEmbedding v x)]; simp
    have h1 := hF5 (Finsupp.single 1 1) (by rw [e1]; exact hIwζ)
    rw [e1, hone F, h0] at h1
    exact (hipT k f ζ ζ hClζ hClζ).2.2 h1.symm
  have hconv : ∀ m : GL (Fin f.n) (v.adicCompletion k) →₀ ℂ, LocalZetaFunction.aJ v m ζ = 0 → act m F = 0 := by
    intro m hm
    funext g
    have h2 : ∀ g', (m.mapDomain fun x => g * x).sum (fun x a => a * ζ (g' * finitePlaceEmbedding v x)) = 0 := by
      intro g'
      rw [Finsupp.sum_mapDomain_index (fun x => by ring) (fun x a b => by ring)]
      have h3 := congrFun hm (g' * finitePlaceEmbedding v g)
      rw [LocalZetaFunction.aJ, act, Finsupp.sum_mapDomain_index (fun x => by ring) (fun x a b => by ring)] at h3
      simp only [map_mul, ← mul_assoc]
      exact h3
    have h4 := hF4 _ h2
    rw [Finsupp.sum_mapDomain_index (fun x => by ring) (fun x a b => by ring)] at h4
    exact h4
  have hfixK : ∀ κ ∈ LocalZetaFunction.PrincipalCongruenceSubgroup₉ v f.n t, ∀ y, ζ (y * finitePlaceEmbedding v κ) = ζ y := by
    intro κ hκ y
    have hdiag : ∀ a, ‖κ.val a a - 1‖ ≤ ‖t‖ := fun a => by
      have := hκ.2 a a
      rwa [Matrix.sub_apply, Matrix.one_apply_eq] at this
    have hne : ∀ a, κ.val a a ≠ 0 := fun a h0 => by
      have := hdiag a
      rw [h0, zero_sub, norm_neg, norm_one] at this
      linarith [hCh.2.1]
    rw [hIwζ κ hκ.1 (fun a => Units.mk0 _ (hne a)) (fun a => rfl) (fun a b hab => by
      have := hκ.2 a b
      rwa [Matrix.sub_apply, Matrix.one_apply_ne hab.ne', sub_zero] at this) y]
    have : (∏ a : Fin f.n, ξ' a (Units.mk0 _ (hne a)) : ℂˣ) = 1 := Finset.prod_eq_one fun a _ => hCh.2.2.1 a _ (hdiag a)
    rw [this]; simp
  refine ⟨t, L, hL, ⟨hLl, hLn, ζ, F, hClζ, hFne, ⟨hInd, ⟨t, hCh.1, fun κ hκ g => ?_⟩, fun m hm => ?_⟩, hconv⟩, fun i hi => ⟨fun x hx => ?_, ?_⟩⟩
  · have h1 := hF4 (Finsupp.single (g * κ) 1 - Finsupp.single g 1) (fun g' => by
      rw [Finsupp.sum_sub_index (fun y a b => by ring), hone fun x => ζ (g' * finitePlaceEmbedding v x), hone fun x => ζ (g' * finitePlaceEmbedding v x), map_mul, ← mul_assoc, hfixK κ hκ, sub_self])
    rw [Finsupp.sum_sub_index (fun y a b => by ring), hone F, hone F] at h1
    exact sub_eq_zero.mp h1
  · funext g
    have h1 := hemb k v t ξ' f ζ F hCh hClζ hIwζ hF5 m (fun g => congrFun hm g) g
    rw [LocalZetaFunction.aJ, act, Finsupp.sum_mapDomain_index (fun x => by ring) (fun x a b => by ring)]
    exact h1
  · rw [hget i hi, hlab i x (norm_unit v x hx), hξ' i hi]
  · rw [hget i hi]
    have hnd : ∀ j ≤ f.n, ‖d j‖ = ‖(α.take j).prod‖ := by
      intro j hj
      by_cases hj0 : j = 0
      · subst hj0; rw [hd00]; simp
      · have hj1 : 0 < j := Nat.pos_of_ne_zero hj0
        simp only [hd, if_pos (And.intro hj1 hj)]
        rw [norm_div, (hU j hj1 hj).2, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs0.le]
        exact mul_div_cancel_left₀ _ (pow_pos hs0 _).ne'
    show ‖d (i + 1) / d i‖ = _
    have hil : i < α.length := by rw [hαl]; exact hi
    rw [norm_div, hnd (i + 1) hi, hnd i hi.le, List.prod_take_succ _ _ hil, norm_mul, List.getD_eq_getElem _ _ hil]
    exact mul_div_cancel_left₀ _ (norm_pos_iff.mpr (htk i)).ne'

end GeneralLinearForms.Proofs₂.IwahoriPrincipalSeriesEmbedding
