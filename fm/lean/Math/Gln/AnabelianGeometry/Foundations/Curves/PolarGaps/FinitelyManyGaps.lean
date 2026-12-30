import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PolarGaps.Defs
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RegularOffDiscs.Decomposition
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibrePoles.UniquePointOverDisc
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibrePoles.LocalParameter
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val)
namespace FinitenessOfGaps
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
variable {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {r : ℕ}

theorem mem_self (u : F) : u ∈ IntegralOverChart b u := by
  unfold IntegralOverChart
  exact isIntegral_algebraMap (x := (⟨u, Subring.subset_closure (Set.mem_insert _ _)⟩ :
    Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω)))))

theorem isRegularOffDiscs_of_mem_integralOverChart (h1 : M1) (h2 : M2) (X : DiscExpansionDatum M k τ r) {a : F} (ha : a ∈ IntegralOverChart b M.t) : IsRegularOffDiscs X a := by
  rw [isRegularOffDiscs_iff]
  intro P hP
  have hI := ((h1 l Ω κ F b M M.t (Or.inl rfl)).1 a).1 ha
  apply hI.2 P
  obtain ⟨w, hw⟩ := (h2 l Ω κ F b M).2.1 P
  by_cases ht : M.red w.1 M.t ∈ w.2.1
  · have hch : M.ch w = M.t := by unfold GaussModel.ch; rw [if_pos ht]
    obtain ⟨c, hc, -⟩ := hw M.t (by rw [hch]; exact mem_self _)
    exact LtL_D1_PtA.mem_of_val hc
  · obtain ⟨j, hj⟩ := (X.pl.2.2.1 w).1 ht
    exact absurd (hj ▸ hw) (hP j)

theorem shift (h0 : L0) (X : DiscExpansionDatum M k τ r) (j : Fin (r + 1)) (x : F) :
    ∀ n : ℕ, ∀ i : ℤ, X.e (X.ta j ^ n * x) j i = X.e x j (i - n)
  | 0 => by intro i; simp
  | n + 1 => by
    intro i
    rw [pow_succ', mul_assoc]
    have hs := hasSum_expansion_mul h0 (ul_padicComplex l) X (X.ta j) (X.ta j ^ n * x) j i
    rw [(X.pl.2.2.2 j).2.2.2] at hs
    have hf : (fun i' : ℤ => (Pi.single 1 1 : ℤ → ℂ_[l]) i' * X.e (X.ta j ^ n * x) j (i - i')) =
        fun i' => if i' = 1 then X.e (X.ta j ^ n * x) j (i - 1) else 0 := by
      funext i'
      by_cases h : i' = 1
      · subst h; simp
      · simp [h, Pi.single_apply]
    rw [hf] at hs
    rw [← (hasSum_ite_eq 1 _).unique hs, shift h0 X j x n]
    congr 1
    push_cast
    ring

theorem norm_eq_of_sub (x y : ℂ_[l]) (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have := (ul_padicComplex l).1
  have h1 : ‖x‖ ≤ max ‖x - y‖ ‖y‖ := by
    have := IsUltrametricDist.norm_add_le_max (x - y) y
    rwa [sub_add_cancel] at this
  have h2 : ‖y‖ ≤ max ‖y - x‖ ‖x‖ := by
    have := IsUltrametricDist.norm_add_le_max (y - x) x
    rwa [sub_add_cancel] at this
  rw [norm_sub_rev] at h2
  rcases le_total ‖x - y‖ ‖y‖ with hc | hc
  · rw [max_eq_right hc] at h1
    rcases le_total ‖x - y‖ ‖x‖ with hd | hd
    · rw [max_eq_right hd] at h2; exact le_antisymm h1 h2
    · rw [max_eq_left hd] at h2; exact absurd h2 (not_le.2 h)
  · exact absurd hc (not_le.2 h)

theorem unit_norm (c : b.O) (hc : b.r c ≠ 0) : ‖b.j c.1‖ = 1 := by
  have h1 : ‖b.j c.1‖ ≤ 1 := (b.ok.2.2.1 c.1).1 c.2
  rcases lt_or_eq_of_le h1 with h | h
  · exact absurd (LtL_D1_PtA.r_zero h) (by simpa using hc)
  · exact h

theorem red_mul (i : Fin M.n) {x y : F} (hx : x ∈ M.V i) (hy : y ∈ M.V i) :
    M.red i (x * y) = M.red i x * M.red i y := by
  unfold GaussModel.red
  rw [dif_pos hx, dif_pos hy, dif_pos (mul_mem hx hy), ← map_mul]
  rfl

theorem red_pow (i : Fin M.n) {x : F} (hx : x ∈ M.V i) : ∀ n : ℕ, M.red i (x ^ n) = M.red i x ^ n
  | 0 => by
    unfold GaussModel.red
    rw [pow_zero, dif_pos (one_mem _), pow_zero]
    exact map_one _
  | n + 1 => by rw [pow_succ, red_mul i (pow_mem hx n) hx, red_pow i hx n, pow_succ]

theorem core (h0 : L0) (h1 : M1) (h3 : M3) (X : DiscExpansionDatum M k τ r) (j : Fin (r + 1)) :
    ∃ n₀ : ℕ, ∀ N : ℕ, n₀ ≤ N → ∃ a ∈ IntegralOverChart b M.t, ‖X.e a j (-(N : ℤ))‖ = 1 ∧
      (∀ i' : ℤ, i' < -(N : ℤ) → ‖X.e a j i'‖ < 1) ∧ ∀ j', j' ≠ j → ∀ i' : ℤ, i' < 0 → ‖X.e a j' i'‖ < 1 := by
  rcases hwj : X.w j with ⟨i, P⟩
  haveI : IsAlgClosed κ := b.ok.1.2.1
  have hfun : IsFunField κ (M.Fb i) := (M.rd i).1
  obtain ⟨⟨g, hg⟩, hunif, hdiv, -, -, hdeg, -⟩ := PadicSections.V.CBaseT_base κ (M.Fb i) hfun
  have hwP : M.red i M.t ∉ P.1 := by
    have := (X.pl.2.2.1 (X.w j)).2 ⟨j, rfl⟩
    rw [hwj] at this
    exact this
  obtain ⟨hbad, m, hM3⟩ := h3 l Ω κ F b M
  have hBfin : {V : HPlace κ (M.Fb i) | ¬ M.Gd ⟨i, V⟩ ∧ M.red i M.t ∈ V.1}.Finite :=
    (hbad.preimage sigma_mk_injective.injOn).subset (fun V hV => hV.1)
  set Bf := hBfin.toFinset with hBf
  have hmemB : ∀ V, V ∈ Bf ↔ ¬ M.Gd ⟨i, V⟩ ∧ M.red i M.t ∈ V.1 := fun V => Set.Finite.mem_toFinset _
  have hPB : P ∉ Bf := fun h => hwP ((hmemB P).1 h).2
  refine ⟨2 * g + 1 + m * Bf.card, fun N hN => ?_⟩
  have hN' : ((2 * g + 1 + m * Bf.card : ℕ) : ℤ) ≤ N := by exact_mod_cast hN
  push_cast at hN'
  let D1 : HDiv κ (M.Fb i) := (N : ℤ) • Finsupp.single P 1 - ∑ V ∈ Bf, Finsupp.single V (m : ℤ)
  let D2 : HDiv κ (M.Fb i) := D1 - Finsupp.single P 1
  have hD1 : ∀ V : HPlace κ (M.Fb i), D1 V = (N : ℤ) * (if P = V then 1 else 0) - (if V ∈ Bf then (m : ℤ) else 0) := by
    intro V
    simp only [D1, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, smul_eq_mul]
    congr 1
    exact Finset.sum_ite_eq' Bf V (fun _ => (m : ℤ)) |>.trans (by simp)
  have hdS : ∀ (V : HPlace κ (M.Fb i)) (c : ℤ), HDiv.deg (Finsupp.single V c : HDiv κ (M.Fb i)) = c := by
    intro V c
    unfold HDiv.deg
    rw [Finsupp.sum_single_index (by simp), hdeg, Nat.cast_one, mul_one]
  have hdeg1 : HDiv.deg D1 = (N : ℤ) - m * Bf.card := by
    have e1 : HDiv.deg D1 = degHom κ (M.Fb i) D1 := rfl
    rw [e1]
    simp only [D1, map_sub, map_zsmul, map_sum]
    have e2 : ∀ (V : HPlace κ (M.Fb i)) (c : ℤ), degHom κ (M.Fb i) (Finsupp.single V c) = c := hdS
    simp only [e2, Finset.sum_const, smul_eq_mul, mul_one, nsmul_eq_mul]
    ring
  have hdeg2 : HDiv.deg D2 = HDiv.deg D1 - 1 := by
    have e1 : HDiv.deg D2 = degHom κ (M.Fb i) D2 := rfl
    rw [e1]
    simp only [D2, map_sub]
    rw [show degHom κ (M.Fb i) (Finsupp.single P 1) = 1 from hdS P 1]
    rfl
  have hRR := PadicSections.K.riemann_roch_large_degree κ (M.Fb i) hfun g hg
  have hr1 := hRR D1 (by rw [hdeg1]; nlinarith)
  have hr2 := hRR D2 (by rw [hdeg2, hdeg1]; nlinarith)
  have hnle : ¬ LSp D1 ≤ LSp D2 := by
    intro hle
    haveI := (hg.1 D2).1
    have h1' := Submodule.finrank_mono hle
    have h2' : (Module.finrank κ (LSp D1) : ℤ) ≤ Module.finrank κ (LSp D2) := by exact_mod_cast h1'
    rw [hr1, hr2, hdeg2] at h2'
    linarith
  obtain ⟨h, hh1, hh2⟩ := SetLike.not_le_iff_exists.1 hnle
  have hI1 : InL D1 h := PadicSections.V.inL_of_mem_LSp₂ hh1
  have hI2 : ¬ InL D2 h := fun hI => hh2 (Submodule.subset_span hI)
  have hD1P : D1 P = N := by rw [hD1]; simp [hPB]
  have hD1B : ∀ V : HPlace κ (M.Fb i), V ∈ Bf → D1 V = -(m : ℤ) := by
    intro V hV
    have h2' : P ≠ V := fun h => hPB (h ▸ hV)
    rw [hD1]; simp [h2', hV]
  have hD1o : ∀ V : HPlace κ (M.Fb i), V ≠ P → D1 V ≤ 0 := by
    intro V hV
    rw [hD1]
    have h1' : P ≠ V := fun h => hV h.symm
    simp only [h1', if_false, mul_zero, zero_sub]
    split_ifs <;> simp
  have hle1 : ∀ (V : HPlace κ (M.Fb i)) (s : M.Fb i), IsUnif V s → ∀ n : ℕ, V.1.valuation s ^ (n : ℤ) ≤ 1 := by
    intro V s hs n
    rw [zpow_natCast]
    exact pow_le_one₀ zero_le hs.1.le
  have hreg : ∀ V : HPlace κ (M.Fb i), V ≠ P → h ∈ V.1 := by
    intro V hV
    obtain ⟨s, hs⟩ := hunif V
    have h1' := hI1 V s hs
    obtain ⟨n, hn⟩ : ∃ n : ℕ, -(D1 V) = n := ⟨(-(D1 V)).toNat, by have := hD1o V hV; omega⟩
    rw [hn] at h1'
    exact (ValuationSubring.valuation_le_one_iff _ _).1 (h1'.trans (hle1 V s hs n))

  let G : ∀ i', M.Fb i' := Pi.single i h
  have hcond : ∀ w' : M.SpecialFibrePlace, M.red w'.1 M.t ∈ w'.2.1 → G w'.1 ∈ w'.2.1 ∧
      (¬ M.Gd w' → ∀ s, IsUnif w'.2 s → w'.2.1.valuation (G w'.1) ≤ w'.2.1.valuation s ^ m) := by
    rintro ⟨i', V⟩ hV
    by_cases hi : i' = i
    · subst hi
      dsimp only at hV ⊢
      simp only [G, Pi.single_eq_same]
      have hVP : V ≠ P := fun h' => hwP (h' ▸ hV)
      refine ⟨hreg V hVP, fun hbV s hs => ?_⟩
      have hVB : V ∈ Bf := (hmemB V).2 ⟨hbV, hV⟩
      have h1' := hI1 V s hs
      rw [hD1B V hVB, neg_neg, zpow_natCast] at h1'
      exact h1'
    · dsimp only
      simp only [G, Pi.single_eq_of_ne hi]
      exact ⟨V.1.zero_mem, fun _ s _ => by rw [map_zero]; exact zero_le⟩
  obtain ⟨a, haI, hared⟩ := hM3 M.t (Or.inl rfl) G hcond
  have hNm : M.IsIntegralOnAllComponents a := (((h1 l Ω κ F b M M.t (Or.inl rfl)).1 a).1 haI).1
  have hh0 : h ≠ 0 := fun h0' => hI2 (by rw [h0']; intro V t _; rw [map_zero]; exact zero_le)
  obtain ⟨E, hE⟩ := hdiv h hh0
  obtain ⟨s, hs⟩ := hunif P
  have hvh := hE P s hs
  have hup : -(N : ℤ) ≤ E P := by
    have h1' := hI1 P s hs
    rw [hD1P, hvh] at h1'
    exact (PadicSections.G.PrincipalDivisorDegreeZero₃.valuation_unif_zpow_le_zpow_iff hs _ _).1 h1'
  have hlo : E P < -(N : ℤ) + 1 := by
    by_contra hc
    apply hI2
    intro V t ht
    by_cases hVP : V = P
    · rw [hVP] at ht ⊢
      have hts : P.1.valuation t = P.1.valuation s := le_antisymm (hs.2 t ht.1) (ht.2 s hs.1)
      have hD2 : D2 P = (N : ℤ) - 1 := by
        simp only [D2, Finsupp.sub_apply, Finsupp.single_eq_same, hD1P]
      rw [hD2, hts, hvh]
      exact (PadicSections.G.PrincipalDivisorDegreeZero₃.valuation_unif_zpow_le_zpow_iff hs _ _).2 (by omega)
    · have hD2 : D2 V = D1 V := by simp [D2, Finsupp.single_apply, Ne.symm hVP]
      rw [hD2]
      exact hI1 V t ht
  have hEP : E P = -(N : ℤ) := by omega
  have hta : X.ta j ∈ IntegralOverChart b M.t⁻¹ := (X.pl.2.2.2 j).2.1
  have htaU : IsUnif P (M.red i (X.ta j)) := by
    have := (X.pl.2.2.2 j).2.2.1
    rw [hwj] at this
    exact this
  have htaV : X.ta j ∈ M.V i := LtL_D1_PtA.nm h1 hta i
  have hyV : X.ta j ^ N * a ∈ M.V i := mul_mem (pow_mem htaV N) (hNm i)
  have hredy : M.red i (X.ta j ^ N * a) = M.red i (X.ta j) ^ N * h := by
    rw [red_mul i (pow_mem htaV N) (hNm i), red_pow i htaV, hared i]
    simp [G]
  have hvs : P.1.valuation (M.red i (X.ta j)) = P.1.valuation s := le_antisymm (hs.2 _ htaU.1) (htaU.2 _ hs.1)
  have hs0 : P.1.valuation s ≠ 0 := Voc_unif_ne_zero P hs
  have hval1 : P.1.valuation (M.red i (X.ta j ^ N * a)) = 1 := by
    rw [hredy, map_mul, map_pow, hvs, hvh, hEP, zpow_neg, zpow_natCast]
    exact mul_inv_cancel₀ (pow_ne_zero _ hs0)
  obtain ⟨c, hc⟩ := PadicSections.V.exists_value_of_deg_eq_one P (hdeg P) (le_of_eq hval1)
  have hc0 : c ≠ 0 := by
    intro h0'
    have : P.1.valuation (M.red i (X.ta j ^ N * a) - algebraMap κ (M.Fb i) c) < 1 := hc
    rw [h0', map_zero, sub_zero, hval1] at this
    exact lt_irrefl _ this
  obtain ⟨c', hc'⟩ := b.ok.2.1 c
  have hx := ((X.xp.2 (X.ta j ^ N * a)).2.2 j).2.2
  rw [hwj] at hx
  have hv := (hx hyV c').1 (by rw [hc']; exact hc)
  have hsh := shift h0 X j a N
  refine ⟨a, haI, ?_, fun i' hi' => ?_, fun j' hj' i' hi' => ?_⟩
  · have := hsh 0
    rw [zero_sub] at this
    rw [← this]
    exact (norm_eq_of_sub (X.e (X.ta j ^ N * a) j 0) (b.j c'.1) (by rw [unit_norm c' (by rw [hc']; exact hc0)]; exact hv.1)).trans
      (unit_norm c' (by rw [hc']; exact hc0))
  · have := hsh (i' + N)
    rw [add_sub_cancel_right] at this
    rw [← this]
    exact hv.2 _ (by omega)
  · rcases hwj' : X.w j' with ⟨i'', V⟩
    have hne : X.w j' ≠ X.w j := fun h' => hj' (X.pl.2.1 h')
    rw [hwj, hwj'] at hne
    have hmem : M.red i'' a ∈ V.1 := by
      rw [hared i'']
      by_cases hi : i'' = i
      · subst hi
        have hVP : V ≠ P := fun h' => hne (by rw [h'])
        simp only [G, Pi.single_eq_same]
        exact hreg V hVP
      · simp only [G, Pi.single_eq_of_ne hi]
        exact V.1.zero_mem
    obtain ⟨-, -, -, -, -, hdeg', -⟩ := PadicSections.V.CBaseT_base κ (M.Fb i'') (M.rd i'').1
    obtain ⟨c0, hc0'⟩ := PadicSections.V.exists_value_of_deg_eq_one V (hdeg' V) ((V.1.valuation_le_one_iff _).2 hmem)
    obtain ⟨c1, hc1⟩ := b.ok.2.1 c0
    have hx' := ((X.xp.2 a).2.2 j').2.2
    rw [hwj'] at hx'
    exact ((hx' (hNm i'') c1).1 (by rw [hc1]; exact hc0')).2 i' hi'

end FinitenessOfGaps

theorem finitelyManyGaps_holds (h0 : L0) (h1 : M1) (h2 : M2) (h3 : M3) : FinitelyManyGaps := by
  intro l _ Ω κ F _ _ _ _ b M k τ hG r X
  have hc := fun j => FinitenessOfGaps.core h0 h1 h3 X j
  choose n₀ hn₀ using hc
  let B : ℕ := Finset.univ.sup n₀ + 1
  have hmem : ∀ p : PolarIndex r, B ≤ p.2 + 1 → p ∈ PivotSet X := by
    intro p hp
    have hle : n₀ p.1 ≤ p.2 + 1 := le_trans (le_trans (Finset.le_sup (Finset.mem_univ p.1)) (Nat.le_succ _)) hp
    obtain ⟨a, haI, ha1, ha2, ha3⟩ := hn₀ p.1 (p.2 + 1) hle
    have hNm : M.IsIntegralOnAllComponents a := (((h1 l Ω κ F b M M.t (Or.inl rfl)).1 a).1 haI).1
    refine ⟨a, FinitenessOfGaps.isRegularOffDiscs_of_mem_integralOverChart h1 h2 X haI, fun j n => ((X.xp.2 a).2.2 j).1.1 (hNm _) n, ?_, fun p' hp' => ?_⟩
    · unfold po
      have : (-((p.2 : ℤ) + 1)) = -(((p.2 + 1 : ℕ)) : ℤ) := by push_cast; ring
      rw [this]
      exact ha1
    · unfold po
      by_cases hj : p'.1 = p.1
      · rw [hj]
        apply ha2
        have h' : p.2 < p'.2 := by
          by_contra hc
          push_neg at hc
          unfold PolarIndexOrder at hp'
          rw [hj] at hp'
          have := Nat.mul_le_mul_right (r + 1) hc
          omega
        push_cast
        omega
      · exact ha3 p'.1 hj _ (by omega)
  apply (Set.Finite.subset (Set.toFinite (Finset.univ ×ˢ Finset.range B : Finset (PolarIndex r)))) 
  intro p hp
  simp only [Finset.coe_product, Finset.coe_univ, Finset.coe_range, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Iio]
  by_contra hc
  push_neg at hc
  exact hp (hmem p (by omega))
end PadicSections.G.LocalCurveModels
