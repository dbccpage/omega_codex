import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem norm_eq_one_of_mem_multisetTensorPow {s : Multiset ℂ} (h : ∀ a ∈ s, ‖a‖ = 1) : ∀ j, ∀ b ∈ multisetTensorPow s j, ‖b‖ = 1
  | 0, b, hb => by
    rw [multisetTensorPow, Multiset.mem_singleton] at hb; simp [hb]
  | j + 1, b, hb => by
    obtain ⟨a, ha, hb⟩ := Multiset.mem_bind.1 hb
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hb
    rw [norm_mul, h a ha, norm_eq_one_of_mem_multisetTensorPow h j c hc, one_mul]
theorem pow_mem {s : Multiset ℂ} {a : ℂ} (h : a ∈ s) : ∀ j, a ^ j ∈ multisetTensorPow s j
  | 0 => by simp [multisetTensorPow]
  | j + 1 => Multiset.mem_bind.2 ⟨a, h, Multiset.mem_map.2 ⟨_, pow_mem h j, by rw [pow_succ']⟩⟩
theorem pow_of (T : TensorMaassType) (P : ExistsTemperedSplitPlace) (I : In) (F : Fl) : Pow := by
  intro _ k _ _ π u₁ u₂ hb hM j
  have cc : ∀ v : Pl k, cv (cv v) = v := fun v => ((F.split k k k (le_refl k) (le_refl k)).2.2.2.2.1 v).1
  induction j with
  | zero => exact ⟨oneI k, isIsobaricTensorPower_zero I.glob π⟩
  | succ j ih =>
    obtain ⟨Y, uY, rY, sY⟩ := ih
    have inf : {u | Split u ∧ AllUnitaryChars (isobaricSupport Y u) ∧ AllUnitaryChars (supp (localComponentClass π u))}.Infinite := by
      intro hfin
      obtain ⟨u, hu, sp, s1, s2, ht⟩ := P k π hfin.toFinset hM.1
      obtain ⟨a, b⟩ := sY u s1 s2
      refine hu (hfin.mem_toFinset.2 ⟨sp, unitarySupport_isobaric_of_satake_norm_one I.glob a ?_, unitarySupport_of_satake_norm_one I.glob two_pos s1 ht⟩)
      rw [b]; exact norm_eq_one_of_mem_multisetTensorPow ht j
    have hs : ∀ v, Split v ∨ SphI Y v := fun v => by
      by_cases h : Split v
      · exact Or.inl h
      · right
        have e : cv v = v := not_not.1 h
        have s := (hM.2.2.2 v).resolve_left h
        exact (sY v s (by rw [e]; exact s)).1
    obtain ⟨B, uB, rB, sB⟩ := T k π u₁ u₂ Y hb hM uY hs inf
    refine ⟨B, uB, by rw [rB, rY]; ring, fun v s1 s2 => ?_⟩
    have a := sY v s1 s2
    have b := sY (cv v) s2 (by rwa [cc])
    obtain ⟨c, d⟩ := sB v s1 s2 a.1 b.1
    exact ⟨c, by rw [d, a.2]; rfl⟩
theorem le_one_of_pow {r q : ℝ} (h : ∀ j : ℕ, r ^ (2 * j) < q) : r ≤ 1 := by
  by_contra c
  have c1 : 1 < r := not_le.1 c
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt q c1
  have := h j
  have := pow_le_pow_right₀ c1.le (show j ≤ 2 * j by omega)
  linarith
theorem ramanujan_over_base_field [Fact CharCusp] (P : Pow) (I : In) : RamanujanOverBaseField := by
  intro k _ _ π u₁ u₂ hb hM v s1 s2 α hα
  have key : ∀ j : ℕ, ‖α‖ ^ (2 * j) < SymplecticTransfer.qv v ∧ ‖α⁻¹‖ ^ (2 * j) < SymplecticTransfer.qv v := fun j => by
    obtain ⟨A, uA, -, sA⟩ := P k π u₁ u₂ hb hM j
    obtain ⟨a, b⟩ := sA v s1 s2
    have m : α ^ j ∈ satI A v := b ▸ pow_mem hα j
    obtain ⟨ρ, hρ, hm⟩ := Multiset.mem_bind.1 m
    have := ((I.exp k ρ.rk ρ.f v ρ.2 (uA ρ hρ)).1 (a ρ hρ)).1 _ hm
    rw [norm_pow, ← inv_pow, norm_pow, ← pow_mul, ← pow_mul, mul_comm j] at this
    exact this
  have ne : α ≠ 0 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hs, -, -, -⟩ := I.glob k 2 π v two_pos
    obtain ⟨-, Z, hZ, -⟩ := hs s1
    rw [hZ] at hα
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hα
    intro e
    have q0 : ((SymplecticTransfer.qv v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith [one_lt_q v])
    exact q0 ((Complex.cpow_eq_zero_iff _ _).1 e).1
  have a := le_one_of_pow fun j => (key j).1
  have b := le_one_of_pow fun j => (key j).2
  rw [norm_inv] at b
  have n0 : 0 < ‖α‖ := norm_pos_iff.2 ne
  exact le_antisymm a ((inv_le_one₀ n0).1 b)
def MaassBC' : Prop := ∀ (π : Cusp MaassForm.RatAsTotallyRealField.K (Fin 2)) (e : ℕ) (u₁ u₂ : ℂ) (Q : Finset (AutomorphicTensorProduct.Pl MaassForm.RatAsTotallyRealField.K)), π.Unitary →
  RankinSelbergTheory.MaassInf π e u₁ u₂ → |(u₁ - u₂).re| < 1 → ∃ (k : Fld) (_ : NumberField k) (_ : IsCMField k) (π' : Cusp k (Fin 2)),
    Base k ∧ π'.Unitary ∧ (RankinSelbergTheory.MaassInf π' 0 u₁ u₂ ∨ RankinSelbergTheory.MaassInf π' 0 u₂ u₁) ∧ (∀ w, Split w ∨ (π'.loc w).Sph) ∧
    ∀ v ∈ Q, ∃ w : AutomorphicTensorProduct.Pl k, Split w ∧ SymplecticTransfer.qv w = SymplecticTransfer.qv v ∧ ∀ α, HeckeM (π.loc v) α → HeckeM (π'.loc w) α ∧ HeckeM (π'.loc (cv w)) α
theorem maassParameterBound_of_baseChange (B : MaassBC') (R : RamanujanOverBaseField) (S : SelbergOverBaseField) : MaassRamanujanSelberg := by
  intro π e u₁ u₂ un mi hs hd hc
  have hd' : |(u₂ - u₁).re| < 1 := by
    rw [Complex.sub_re, abs_sub_comm, ← Complex.sub_re]; exact hd
  have sel : (u₁ - u₂).re = 0 := by
    rcases hc with h | h
    · exact h
    obtain ⟨k, _, _, π', hb, un', mi', sp, -⟩ := B π e u₁ u₂ ∅ un mi hd
    rcases mi' with m | m
    · have := S k π' u₁ u₂ hb ⟨un', m, hd, sp⟩ hs h
      simp [this]
    · have := S k π' u₂ u₁ hb ⟨un', m, hd', sp⟩ (by rw [add_comm]; exact hs)
        (by rw [Complex.sub_im] at h ⊢; linarith)
      simp [this]
  refine ⟨sel, fun v α hα i => ?_⟩
  obtain ⟨k, _, _, π', hb, un', mi', sp, hq⟩ := B π e u₁ u₂ {v} un mi hd
  obtain ⟨w, hw, -, hH⟩ := hq v (by simp)
  obtain ⟨h1, h2⟩ := hH α hα
  have m : α i ∈ sat (π'.loc w) := by
    rw [sat_of_hecke h1]; exact Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, rfl⟩
  rcases mi' with m' | m'
  · exact R k π' u₁ u₂ hb ⟨un', m', hd, sp⟩ w h1.1 h2.1 _ m
  · exact R k π' u₂ u₁ hb ⟨un', m', hd', sp⟩ w h1.1 h2.1 _ m
end AutomorphicTensorProduct
