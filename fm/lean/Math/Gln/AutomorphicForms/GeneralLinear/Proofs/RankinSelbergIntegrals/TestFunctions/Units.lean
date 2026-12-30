import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.UnitsLevel
import Gln.AutomorphicForms.GeneralLinear.NumberFieldPlaces.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestFunctionUnits
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

section two
variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] {m n : ℕ}

theorem level_of_integral_div (X : Dat k k') (h : m ≤ n) (hX : ExtensionEmbeddingProperties X.toExt h) (S : Set (Pl k')) (M M₁ : (Ad k)ˣ) (hle : IsIntegralAdele₂ (M * M₁⁻¹).val)
    (w : G k' n → ℂ) (hw : Lev Set.univ (X.ιu M₁) w) : Lev S (X.ιu M) w := by
  intro y g hy
  refine hw y g ⟨hy.1, fun v hv => absurd (Set.mem_univ v) hv, fun v => ⟨(hy.2.2 v).1, fun a b => ((hy.2.2 v).2 a b).trans ?_⟩⟩
  refine (hX.le v M.val M₁.val).2 (norm_localPart_le_of_norm_inv_mul_le_one _ M₁ _ ?_)
  have := hle (v.under (𝓞 k))
  rwa [Units.val_mul, mul_comm] at this

theorem tauOff (hM : MatApi (Ad k') n) (c : k') (D' : (Ad k')ˣ) (S : Set (Pl k')) (t' : Fin n → (Ad k')ˣ) (hB : Base c D' S t') :
    (∀ w ∈ S, gv w (tau m t') = 1) ∧ glInfiniteComponent (tau m t') = 1 := by
  constructor
  · intro w hw
    have := (hM.map _ (pv w)).2.2.1 (fun i => if i.val < m then 1 else t' i)
    refine this.trans (Eq.trans ?_ diagonalGL_const_one_eq_one)
    congr 1
    funext i
    apply Units.ext
    by_cases hi : i.val < m
    · simp [hi]
    · simpa [hi] using (hB i).2.1 w hw
  · have := (hM.map _ pinf).2.2.1 (fun i => if i.val < m then 1 else t' i)
    refine this.trans (Eq.trans ?_ diagonalGL_const_one_eq_one)
    congr 1
    funext i
    apply Units.ext
    by_cases hi : i.val < m
    · simp [hi]
    · simpa [hi] using (hB i).1

theorem jOff (X : Ext k k') (h : m ≤ n) (hX : ExtensionEmbeddingProperties X h) (S : Set (Pl k)) (x : G k m) (h1 : glInfiniteComponent x = 1) (h2 : ∀ v ∈ S, gv v x = 1) :
    (∀ w ∈ placesOver₉ k' S, gv w (X.j h x) = 1) ∧ glInfiniteComponent (X.j h x) = 1 := by
  constructor
  · intro w hw
    rw [hX.fin w _ rfl, h2 _ hw, map_one, map_one]
  · rw [hX.inf, h1, map_one, map_one]

theorem mirabolic_of_local_lastRow_eq (hb : AdeleComponentProperties k) (hM : MatApi (Ad k) m) (hm : 0 < m) (y : G k m) (h1 : glInfiniteComponent y = 1)
    (h2 : ∀ v, lastRow₄ (gv v y) = lastRow₄ 1) : IsUnipotentFromRow (m - 1) y := by
  rw [(hM.z0 y).2.2.2.2.2.1 hm]
  funext b
  refine hb.ext _ _ ?_ fun v => ?_
  · have e1 := ((hM.map _ pinf).2.2.2 y).1
    have e2 := ((hM.map _ pinf).2.2.2 1).1
    have : GeneralLinearGroup.map pinf y = GeneralLinearGroup.map pinf (1 : G k m) := by rw [map_one]; exact h1
    rw [this, e2] at e1
    exact (congrFun e1 b).symm
  · have e1 := ((hM.map _ (pv v)).2.2.2 y).1
    have e2 := ((hM.map _ (pv v)).2.2.2 1).1
    rw [map_one] at e2
    have e3 : lastRow₄ (GeneralLinearGroup.map (pv v) y) = lastRow₄ 1 := h2 v
    rw [e3, e2] at e1
    exact (congrFun e1 b).symm
end two

theorem main : GeneralLinearForms.NumberFieldPlaces.St_up → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → SmoothVectors₃.AllRightTranslationProperties → ExtensionEmbeddingPropertiesHold → TranslateMeanProperties → WhittakerSupportOfMean → St_fUnit := by
  intro _ hbas hcmp hmat hco _ hext _ hfmS k k' _ _ _ _ _ _ _ m n X h η S₁ A M₁ φ V ε v t t' D D' S r M e l T P hs hS g hg u hu
  have hX := hext k k' X.toExt m n h
  have hm := hs.pos
  have hP : P (lastRow₄ g) := by
    by_contra hP
    exact hg (by simp [cutoffFirstFactor, hP])
  have hne : co X.c 0 (T (v (pinf ∘ lastRow₄ g))) (X.j h g * tau m t') ≠ 0 := by simpa [cutoffFirstFactor, hP] using hg
  obtain ⟨g₁, x₁, e0, e1, e2, e3, e4, e5⟩ := split (hcmp k m) S g
  have hκ : ∃ κ, Near (S : Set (Pl k)) 0 (M ^ e) κ ∧ IsUnipotentFromRow l ((jE (glInfiniteComponent (g₁ * κ)))⁻¹ * (g₁ * κ)) := by
    rcases hS.cs with ⟨-, hl, hPc, -⟩ | ⟨-, hl, -⟩
    · have hl' : l = m - 1 := by omega
      rw [hPc] at hP
      have hlt : ∀ v ∈ S, ‖pv v (M ^ e).val‖ < 1 := by
        intro v hv
        rw [Units.val_pow_eq_pow_val, map_pow, norm_pow]
        refine pow_lt_one₀ (norm_nonneg _) ((hS.compatibleData.lt v hv).trans_le ?_) hS.pos.ne'
        exact pow_le_one₀ (norm_nonneg _) (norm_natCast_adic_le_one (hbas k) v r)
      obtain ⟨κ, k1, k2⟩ := exists_near_lastRow_mul_eq_lastRow_one (hbas k) (hcmp k m) (hmat _ m) hm S (M ^ e) hlt g hP
      refine ⟨κ, k1, ?_⟩
      rw [hl']
      refine mirabolic_of_local_lastRow_eq (hbas k) (hmat _ m) hm _ ?_ fun w => ?_
      · rw [map_mul, map_inv, ((hcmp k m).jE _).1]; group
      · rw [map_mul, map_inv, ((hcmp k m).jE _).2 w, inv_one, one_mul, map_mul]
        by_cases hw : w ∈ S
        · rw [e2 w hw]; exact k2 w hw
        · rw [e3 w hw, k1.2.1 w hw, one_mul]
    · refine ⟨1, near_one _ _, ?_⟩
      rw [hl]
      exact ((hmat _ m).z0 _).2.2.2.2.1
  obtain ⟨κ, k1, k2⟩ := hκ
  have hV : ∀ w ∈ V, IsInvariantRationalUnipotentFromRow n w ∧ Lev (placesOver₉ k' (S : Set (Pl k))) (X.ιu M) w := by
    intro w hw
    have := (hs.mem w).1 hw
    exact ⟨this.1.1.1, level_of_integral_div X h hX _ M M₁ hS.compatibleData.le w this.2⟩
  have hw := (hs.ki.mem (pinf ∘ lastRow₄ g)).1
  have lev := (hS.kf.2 _ (hV _ hw).1 (hV _ hw).2).1
  have t1 := tauOff (m := m) (hmat _ n) X.c D' _ t' hS.base
  have j1 := jOff X.toExt h hX (S : Set (Pl k)) x₁ e4 e5
  have hx1 : Off (S : Set (Pl k)) (X.j h x₁ * tau m t') := fun w hw => by rw [map_mul, j1.1 w hw, t1.1 w hw, one_mul]
  have hx2 : glInfiniteComponent (X.j h x₁ * tau m t') = 1 := by rw [map_mul, j1.2, t1.2, one_mul]
  have kn := hX.near _ _ _ _ k1
  have eq : co X.c 0 (T (v (pinf ∘ lastRow₄ g))) (X.j h g * tau m t') =
      co X.c 0 (T (v (pinf ∘ lastRow₄ g))) (X.j h (g₁ * κ) * (X.j h x₁ * tau m t')) := by
    rw [← coeff_mul_eq_of_level (hco k' n X.c) 0 lev kn, e0, map_mul, map_mul, mul_assoc, mul_assoc, mul_assoc,
      ← mul_assoc (X.j h x₁), comm (hcmp k' n) kn hx1]
  have hat : IsTrivialOff (S : Set (Pl k)) (g₁ * κ) := fun w hw => by rw [map_mul, e3 w hw, k1.2.1 w hw, one_mul]
  have hrow : lastRow₄ (glInfiniteComponent (g₁ * κ)) = pinf ∘ lastRow₄ g := by
    rw [map_mul, near_inf k1, mul_one, e1]
    exact (((hmat _ m).map _ pinf).2.2.2 g).1
  rcases hfmS k k' m n X h V φ ε v S M e l T hs.eps hs.ki hS.kf hV (g₁ * κ) hat k2 with h0 | ⟨uu, σ, r', hU, hN, hg1, -, -⟩
  · have := h0 _ hx1 hx2
    rw [hrow, ← eq] at this
    exact absurd this hne
  · refine ⟨(gv u uu)⁻¹, uni_inv (hmat _ m) u (hmat _ m) hU, ?_⟩
    have e6 : gv u g₁ * gv u κ = gv u uu * gv u σ := by rw [← map_mul, ← map_mul, hg1]
    have e7 : (gv u uu)⁻¹ * gv u g = gv u σ * (gv u κ)⁻¹ := by
      rw [← e2 u hu, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e6]; group
    rw [e7]
    exact mul_mem (hN.2.2 u).1 (inv_mem (k1.2.2 u).1)

end GeneralLinearForms.Proofs₂.TestFunctionUnits
