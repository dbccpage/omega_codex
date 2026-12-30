import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.HeckeCharacterWeights
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.Main
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.CellExtension
import Gln.Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.ShintaniFormula
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.EqualRankDuality
section
open NumberField Complex
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.HeckeCharacterWeights₂
open AutomorphicRepresentationsGL
section
variable {W : Type} [Fintype W] {n : ℕ}
theorem Fs_eq (l : W → Fin n → ℤ) (z : W → Fin n → ℂ) (T : W → ℕ) (y : W → ℝ) (s : ℂ) :
    IndexedFactorProduct (LL l T) (ZZ z y) s = ∏ w, ∏ i, iC (l w i + T w) (s + (z w i + y w * I)) := Fintype.prod_prod_type _
theorem dualIndexedFactorProduct_eq_prod (l : W → Fin n → ℤ) (z : W → Fin n → ℂ) (T : W → ℕ) (y : W → ℝ) (s : ℂ) :
    Fv (LL l T) (ZZ z y) s = ∏ w, ∏ i, iC (l w i + T w) (1 - s - (z w i + y w * I)) := Fintype.prod_prod_type _
variable {I' : Type} [Fintype I']
theorem Fs_diff (L : I' → ℤ) (Z : I' → ℂ) : Differentiable ℂ (IndexedFactorProduct L Z) := by
  unfold IndexedFactorProduct
  refine Differentiable.fun_finsetProd fun x _ => ?_
  exact differentiable_Gammaℂ_inv.comp (by fun_prop)
theorem differentiable_dualIndexedFactorProduct (L : I' → ℤ) (Z : I' → ℂ) : Differentiable ℂ (Fv L Z) := by
  unfold Fv
  refine Differentiable.fun_finsetProd fun x _ => ?_
  exact differentiable_Gammaℂ_inv.comp (by fun_prop)
theorem bdd (f : W → Fin n → ℝ) : ∃ M : ℕ, ∀ w i, |f w i| ≤ M := ⟨⌈∑ w, ∑ i, |f w i|⌉₊, fun w i =>
  ((Finset.single_le_sum (f := fun i => |f w i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun w => ∑ i, |f w i|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ w))).trans (Nat.le_ceil _)⟩
end
theorem cancel {a b a' b' F V F' V' : ℂ → ℂ} {c₁ c₂ c₃ : ℂ} (da' : Differentiable ℂ a') (db : Differentiable ℂ b)
    (dF : Differentiable ℂ F) (dV : Differentiable ℂ V) (dF' : Differentiable ℂ F') (dV' : Differentiable ℂ V')
    (ha' : a' ≠ 0) (hb : b ≠ 0) (h1 : c₁ ≠ 0) (e1 : ∀ s, a s * V s = c₁ * b s * F s)
    (e2 : ∀ s, a' s * V' s = c₂ * b' s * F' s) (e3 : ∀ s, a s * b' s = c₃ * a' s * b s) (s : ℂ) :
    F s * V' s = (c₂ * c₃ / c₁) * (V s * F' s) := by
  have an : ∀ {f : ℂ → ℂ}, Differentiable ℂ f → AnalyticOnNhd ℂ f Set.univ := fun h =>
    h.differentiableOn.analyticOnNhd isOpen_univ
  have z : ∀ s ∈ Set.univ, (a' * b) s * ((fun y => c₁ * (F * V') y) - fun y => c₂ * c₃ * (V * F') y) s = 0 := fun s _ => by
    simp only [Pi.mul_apply, Pi.sub_apply]
    linear_combination (c₁ * b s * F s) * e2 s - (c₂ * b' s * F' s) * e1 s + (c₂ * V s * F' s) * e3 s
  have m : ¬∀ z ∈ Set.univ, (a' * b) z = 0 := fun h => by
    rcases (an da').eq_zero_or_eq_zero_of_mul_eq_zero (an db) h isPreconnected_univ with h | h
    · exact ha' (funext fun z => h z trivial)
    · exact hb (funext fun z => h z trivial)
  rcases (an (da'.mul db)).eq_zero_or_eq_zero_of_mul_eq_zero (an (((dF.mul dV').const_mul c₁).sub
    ((dV.mul dF').const_mul (c₂ * c₃)))) z isPreconnected_univ with h | h
  · exact absurd h m
  · have := h s trivial
    simp only [Pi.mul_apply, Pi.sub_apply] at this
    field_simp
    linear_combination this
variable {k : Type} [Field k] [NumberField k] {n : ℕ}
theorem ind_par [IsTotallyComplex k] (π : Cusp k (Fin n)) : ∃ (l : CP k → Fin n → ℤ) (z : CP k → Fin n → ℂ),
    (∀ w, π.parC w = Finset.univ.val.map fun i => (l w i, z w i)) ∧ ∀ e u, Ind π e u l z := by
  have : IsEmpty (RP k) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  choose a a1 ea ma using fun w => (LocalHarmonicAnalysis.parC_jC_iff_eq π w _).2 rfl
  exact ⟨fun w i => (a w i).1, fun w i => (a w i).2, ea, fun e u =>
    ⟨fun w => isEmptyElim w, fun w => ⟨_, le_rfl, Loc.isGK_span_prin, ma w⟩⟩⟩
end RankinSelbergTheory.HeckeCharacterWeights₂
namespace RankinSelbergTheory
open AutomorphicRepresentationsGL
theorem HeckeCharacterWeights₂.h3 (hG : GodementJacquetGammaFactor) (hF : GlobalFunctionalEquation₂) (hH : H2) : H3 := by
  intro k _ _ n π π' hn u₁ u₂ hyp
  have hE : IsEmpty (RP k) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  obtain ⟨l₁, z₁, p₁, i₁⟩ := HeckeCharacterWeights₂.ind_par π
  obtain ⟨l₂, z₂, p₂, i₂⟩ := HeckeCharacterWeights₂.ind_par π'
  obtain ⟨A₁, a₁⟩ := HeckeCharacterWeights₂.bdd fun w i => (l₁ w i : ℝ)
  obtain ⟨A₂, a₂⟩ := HeckeCharacterWeights₂.bdd fun w i => (l₂ w i : ℝ)
  obtain ⟨B₁, b₁⟩ := HeckeCharacterWeights₂.bdd fun w i => (z₁ w i).re
  obtain ⟨B₂, b₂⟩ := HeckeCharacterWeights₂.bdd fun w i => (z₂ w i).re
  let M : ℕ := A₁ + A₂ + B₁ + B₂
  have up : ∀ {x : ℝ} {A : ℕ}, A ≤ M → x ≤ A → x ≤ M := fun h h' => h'.trans (by exact_mod_cast h)
  obtain ⟨N, hN, hχ⟩ := HeckeCharacterWeights₂.exists_char (K := k)
  let e := Fintype.equivFin (CP k)
  let R : ℕ := 8 * M + 1
  let T : CP k → ℕ := fun w => N * (R * ((e w : ℕ) + 1))
  have tR : ∀ w, R ≤ T w := fun w => by
    calc R = 1 * (R * 1) := by ring
      _ ≤ _ := Nat.mul_le_mul hN (Nat.mul_le_mul_left _ (by omega))
  have sp : ∀ w w', (e w : ℕ) < e w' → T w + R ≤ T w' := fun w w' h => by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h
    have : T w' = T w + N * (R * (d + 1)) := by
      simp only [T]; rw [hd]; ring
    rw [this]
    have : R ≤ N * (R * (d + 1)) := by
      calc R = 1 * (R * 1) := by ring
        _ ≤ _ := Nat.mul_le_mul hN (Nat.mul_le_mul_left _ (by omega))
    omega
  have h1 : ∀ w, (4 * M : ℝ) < T w := fun w => by
    have : 4 * M < T w := by have := tR w; omega
    exact_mod_cast this
  have h2 : ∀ w w', w ≠ w' → (8 * M : ℝ) < |(T w : ℝ) - T w'| := fun w w' ne => by
    have hR : (R : ℝ) = 8 * M + 1 := by simp only [R]; push_cast; ring
    have ne' : (e w : ℕ) ≠ e w' := fun h => ne (e.injective (Fin.ext h))
    rcases Nat.lt_or_gt_of_ne ne' with h | h
    · have : ((T w + R : ℕ) : ℝ) ≤ T w' := by exact_mod_cast sp _ _ h
      push_cast at this
      exact lt_abs.2 (.inr (by linarith))
    · have : ((T w' + R : ℕ) : ℝ) ≤ T w := by exact_mod_cast sp _ _ h
      push_cast at this
      exact lt_abs.2 (.inl (by linarith))
  obtain ⟨χ, t, hU, hc⟩ := hχ fun w => ((R * ((e w : ℕ) + 1) : ℕ) : ℤ)
  have pc : ∀ w, χ.cusp.parC w = {((T w : ℤ), t w * Complex.I)} := fun w =>
    Hecke.complexParam_cusp_eq LocalCoefficients.locInf χ w _ _ fun z => (hc w z).trans (by simp only [T]; push_cast; rfl)
  obtain ⟨l', z', p', i'⟩ := HeckeCharacterWeights₂.ind_par χ.cusp
  have lz : ∀ w, l' w 0 = T w ∧ z' w 0 = t w * Complex.I := fun w => by
    have := (p' w).symm.trans (pc w)
    have e' : (Finset.univ.val.map fun i : Fin 1 => (l' w i, z' w i)) = {(l' w 0, z' w 0)} := rfl
    rw [e'] at this
    simpa using this
  obtain ⟨a, b, hab⟩ := hF k n 1 π χ.cusp hn one_pos u₁ hU
  obtain ⟨a', b', hab'⟩ := hF k n 1 π' χ.cusp hn one_pos u₂ hU
  have g := hab π χ.cusp u₁ hU (WhittakerModels.same_self π) (WhittakerModels.same_self _)
  have g' := hab' π' χ.cusp u₂ hU (WhittakerModels.same_self π') (WhittakerModels.same_self _)
  obtain ⟨c₃, h3, e3⟩ := hyp χ.cusp a b a' b' hU g g'
  obtain ⟨c₁, c₁0, e1⟩ := hG k n π χ.cusp _ _ l₁ z₁ _ _ l' z' a b hn u₁ hU (i₁ (fun _ _ => 0) 0) (i' (fun _ _ => 0) 0) g
  obtain ⟨c₂, c₂0, e2⟩ := hG k n π' χ.cusp _ _ l₂ z₂ _ _ l' z' a' b' hn u₂ hU (i₂ (fun _ _ => 0) 0) (i' (fun _ _ => 0) 0) g'
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, (lz _).1, (lz _).2] at e1 e2
  simp only [← HeckeCharacterWeights₂.Fs_eq l₁ z₁ T t, ← HeckeCharacterWeights₂.dualIndexedFactorProduct_eq_prod l₁ z₁ T t, ← HeckeCharacterWeights₂.Fs_eq l₂ z₂ T t, ← HeckeCharacterWeights₂.dualIndexedFactorProduct_eq_prod l₂ z₂ T t] at e1 e2
  have E := HeckeCharacterWeights₂.cancel g'.1 g.2.1 (HeckeCharacterWeights₂.Fs_diff (HeckeCharacterWeights₂.LL l₁ T) (HeckeCharacterWeights₂.ZZ z₁ t)) (HeckeCharacterWeights₂.differentiable_dualIndexedFactorProduct (HeckeCharacterWeights₂.LL l₁ T) (HeckeCharacterWeights₂.ZZ z₁ t))
    (HeckeCharacterWeights₂.Fs_diff (HeckeCharacterWeights₂.LL l₂ T) (HeckeCharacterWeights₂.ZZ z₂ t)) (HeckeCharacterWeights₂.differentiable_dualIndexedFactorProduct (HeckeCharacterWeights₂.LL l₂ T) (HeckeCharacterWeights₂.ZZ z₂ t)) g'.2.2.1 g.2.2.2.1 c₁0 e1 e2
    (fun s => by linear_combination e3 s)
  have Q := HeckeCharacterWeights₂.exponent_multisets_eq_at_place (M := M) (fun w i => (a₁ w i).trans (by exact_mod_cast (by omega : A₁ ≤ M)))
    (fun w i => (a₂ w i).trans (by exact_mod_cast (by omega : A₂ ≤ M)))
    (fun w i => (b₁ w i).trans (by exact_mod_cast (by omega : B₁ ≤ M)))
    (fun w i => (b₂ w i).trans (by exact_mod_cast (by omega : B₂ ≤ M))) h1 h2
    (div_ne_zero (mul_ne_zero c₂0 h3) c₁0) E
  have hp : ∀ w, pz (π.parC w) = pz (π'.parC w) := fun w => by
    rw [p₁, p₂, pz, pz, Multiset.map_map, Multiset.map_map]
    exact (Q w).1
  have hq : ∀ w, antiholomorphicExponents (π.parC w) = antiholomorphicExponents (π'.parC w) := fun w => by
    rw [p₁, p₂, antiholomorphicExponents, antiholomorphicExponents, Multiset.map_map, Multiset.map_map]
    exact (Q w).2
  refine hH k n π π' u₁ u₂ fun τ => ?_
  have hr : ¬ (InfinitePlace.mk τ).IsReal := InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _)
  unfold Cusp.inf
  rw [dif_neg hr, dif_neg hr]
  split_ifs
  · exact hp _
  · exact hq _
end RankinSelbergTheory
end
end
section
namespace RankinSelbergTheory.Main
theorem ms : ArchimedeanComponentProperty := H.MS_holds
theorem h0 : H0 := UnitaryExponents.h0'
theorem h1 : H1 := UnitaryExponents.h1 ms
theorem h2 : H2 := UnitaryExponents.h2 ms
theorem genDualE : GenDualE := EqualRankIntegral.genDualE A1.kirillovKernelEqualRank_holds facEx A2.decay C2.chain Eu.euler
theorem h3_of (g : GodementJacquetGammaFactor) : H3 := HeckeCharacterWeights₂.h3 g fe h2
theorem pole_of (b : MaassFixedVectorBesselFactorisation) : Pole' := Core1.pole sc A1.kirillovKernelEqualRank_holds b
theorem archMultiplicativityGLnGL2_of_maassFactorisation (b : MaassFixedVectorBesselFactorisation) : ArchMultiplicativityGLnGL2 := Core1.archMultiplicativityGLnGL2_of_eisenstein sc A1.kirillovKernelEqualRank_holds b EisensteinWhittakerGL2.eisenstein_property_holds
theorem multiplicativityGL2GL2_of_maassFactorisation (b : MaassWhittakerBesselFactorisation) : BaseChangeAndInduction.Mul22 := Core1.multiplicativityGL2GL2_of_eisenstein sc A1.kirillovKernelEqualRank_holds genDualE b EisensteinWhittakerGL2.eisenstein_property_holds
end RankinSelbergTheory.Main
end
