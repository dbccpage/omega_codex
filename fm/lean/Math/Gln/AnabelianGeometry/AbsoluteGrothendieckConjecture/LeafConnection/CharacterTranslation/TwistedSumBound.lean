import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CharacterTranslation.SmallVectorComponents

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.Tr
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CharZero CC] {m h : ℕ} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {R : Fin (m + 1) → ℝ}

def tr_j (p : ℕ) [Fact p.Prime] (h : ℕ) : (Fin h → ℤ) →+ (Fin h → ℤ_[p]) where
  toFun a := fun l => (a l : ℤ_[p])
  map_zero' := by funext l; simp
  map_add' a b := by funext l; simp

theorem sum_C_mul_bracket_mem_characterSumFunctions (hR : ∀ i, 0 < R i) {ι : Type} (S : Finset ι) (u : ι → Fin h → ℤ_[p]) (x : ι → CC) :
    ∑ i ∈ S, MvPowerSeries.C (x i) * br β (u i) ∈ CharacterSumFunctions β Set.univ R := by
  simp only [mul_comm (MvPowerSeries.C _)]
  exact ⟨∑ i ∈ S, ‖x i‖, DLe_sum_bracket_mul hR S u _ (by positivity) fun i hi => gaussLe_mono (gaussLe_C _)
    (single_le_sum (f := fun i => ‖x i‖) (fun _ _ => norm_nonneg _) hi)⟩

def tr_Core (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (R : Fin (m + 1) → ℝ) (C : Subring CC)
    (χ : (Fin h → ℤ) → CC) : Prop :=
  ∀ (S : Finset (Fin h → ℤ)) (n : (Fin h → ℤ) → Fin h → ℤ) (x : (Fin h → ℤ) → CC) (K : ℝ),
    (∀ a ∈ S, x a ∈ C) → (∀ a ∈ S, ∀ i, R i * ‖β i (tr_j p h (n a))‖ < expConvergenceRadius p) →
    HasGaussNormLe R (∑ a ∈ S, MvPowerSeries.C (x a) * br β (tr_j p h (n a))) K →
    HasGaussNormLe R (∑ a ∈ S, MvPowerSeries.C (χ (n a) * x a) * br β (tr_j p h (n a))) K

theorem tr_bound (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (hR : ∀ i, 0 < R i) (hG : Gen β R)
    (hI : tr_IndAt p CC R) {ν : PS m CC → ℝ} (hν : IsMultiplicativeSpectralNorm β R ν) {C : Subring CC} {χ : (Fin h → ℤ) → CC}
    (hχ : ∀ a b, χ (a + b) = χ a * χ b) (hχ1 : ∀ a, ‖χ a‖ ≤ 1) (hC : tr_Core β R C χ) :
    ∃ c : ℝ, ∀ (T : Finset (Fin h → ℤ)) (x : (Fin h → ℤ) → CC), (∀ a ∈ T, x a ∈ C) →
      ν (∑ a ∈ T, MvPowerSeries.C (χ a * x a) * br β (tr_j p h a)) ≤
        c * ν (∑ a ∈ T, MvPowerSeries.C (x a) * br β (tr_j p h a)) := by
  classical
  obtain ⟨h1, h2, c, h3⟩ := hν
  refine ⟨max c 0, fun T x hx => ?_⟩
  have hf := sum_C_mul_bracket_mem_characterSumFunctions (β := β) hR T (tr_j p h) x
  set K := max c 0 * ν (∑ a ∈ T, MvPowerSeries.C (x a) * br β (tr_j p h a))
  have hK : 0 ≤ K := mul_nonneg (le_max_right _ _) (h1 _ hf).1
  have hD : DLe β Set.univ R (∑ a ∈ T, MvPowerSeries.C (x a) * br β (tr_j p h a)) K := by
    obtain ⟨T', f, e1, e2, e3⟩ := h3 _ hf
    exact ⟨T', f, e1, e2, fun a ha => gaussLe_mono (e3 a ha)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (h1 _ hf).1)⟩
  set L := (tr_L hβ hR).comap (tr_j p h)
  let π : (Fin h → ℤ) → (Fin h → ℤ) ⧸ L := QuotientAddGroup.mk
  have hπ : ∀ a q, π a = q ↔ tr_j p h a - tr_j p h q.out ∈ tr_L hβ hR := fun a q => by
    rw [← map_sub, ← AddSubgroup.mem_comap, ← QuotientAddGroup.eq_iff_sub_mem, QuotientAddGroup.out_eq']
  refine h2 _ K hK ?_
  have hD' := DLe_sum_bracket_mul (β := β) hR (T.image π) (fun q => tr_j p h q.out)
    (fun q => MvPowerSeries.C (χ q.out) *
      ∑ a ∈ T with π a = q, MvPowerSeries.C (χ (a - q.out) * x a) * br β (tr_j p h (a - q.out))) hK
    fun q _ => ?_
  · convert hD' using 1
    rw [← sum_fiberwise_of_maps_to (g := π) (t := T.image π) fun i hi => mem_image_of_mem π hi]
    refine sum_congr rfl fun q _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    have e1 : χ a = χ q.out * χ (a - q.out) := by rw [← hχ, add_sub_cancel]
    have e2 : br β (tr_j p h a) = br β (tr_j p h q.out) * br β (tr_j p h (a - q.out)) := by
      rw [← bracket_add₂ hβ, ← map_add, add_sub_cancel]
    rw [e1, e2, map_mul, map_mul, map_mul]
    ring
  · have h4 := tr_comp_le hβ hR hG hI T (tr_j p h) x hK hD (tr_j p h q.out)
    simp only [← hπ] at h4
    simp only [← map_sub] at h4
    have h5 := hC (T.filter fun a => π a = q) (fun a => a - q.out) x K (fun a ha => hx a (mem_filter.1 ha).1)
      (fun a ha => by rw [map_sub]; exact (hπ a q).1 (mem_filter.1 ha).2) (by convert h4)
    exact gaussLe_mono (gaussLe_mul (fun i => (hR i).le) (gaussLe_C _) h5) (mul_le_of_le_one_left hK (hχ1 _))

def tr_Phi (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (C : Subring CC) (χ : (Fin h → ℤ) → CC)
    (hχ : ∀ a b, χ (a + b) = χ a * χ b) (hχ0 : χ 0 = 1) : AddMonoidAlgebra C (Fin h → ℤ) →+* PS m CC :=
  AddMonoidAlgebra.liftNCRingHom ((MvPowerSeries.C : CC →+* PS m CC).comp C.subtype)
    { toFun := fun a => MvPowerSeries.C (χ a.toAdd) * br β (tr_j p h a.toAdd)
      map_one' := by
        have : (fun i => β i 0) = 0 := funext fun i => (AddMonoidHom.mk' (β i) (hβ i)).map_zero
        simp [hχ0, br, this, expSeries_zero₂]
      map_mul' := fun a b => by
        rw [toAdd_mul, hχ, map_add, bracket_add₂ hβ, map_mul]; ring }
    fun _ _ => Commute.all _ _

theorem tr_Phi_single (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (C : Subring CC) (χ : (Fin h → ℤ) → CC)
    (hχ : ∀ a b, χ (a + b) = χ a * χ b) (hχ0 : χ 0 = 1) (a : Fin h → ℤ) (c : C) :
    tr_Phi hβ C χ hχ hχ0 (AddMonoidAlgebra.single a c) = MvPowerSeries.C (χ a * c) * br β (tr_j p h a) := by
  unfold tr_Phi
  rw [AddMonoidAlgebra.liftNCRingHom_single]
  simp [map_mul]
  ring

theorem tr_sum_single (C : Subring CC) (X : AddMonoidAlgebra C (Fin h → ℤ)) :
    ∃ (T : Finset (Fin h → ℤ)) (x : (Fin h → ℤ) → C), X = ∑ a ∈ T, AddMonoidAlgebra.single a (x a) :=
  ⟨_, _, (AddMonoidAlgebra.sum_coeff_single X).symm⟩

theorem tr_le (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (hR : ∀ i, 0 < R i) (hG : Gen β R)
    (hI : tr_IndAt p CC R) {ν : PS m CC → ℝ} (hν : IsMultiplicativeSpectralNorm β R ν) {C : Subring CC} {χ : (Fin h → ℤ) → CC}
    (hχ : ∀ a b, χ (a + b) = χ a * χ b) (hχ0 : χ 0 = 1) (hχ1 : ∀ a, ‖χ a‖ ≤ 1) (hC : tr_Core β R C χ)
    (T : Finset (Fin h → ℤ)) (x : (Fin h → ℤ) → CC) (hx : ∀ a ∈ T, x a ∈ C) :
    ν (∑ a ∈ T, MvPowerSeries.C (χ a * x a) * br β (tr_j p h a)) ≤
      ν (∑ a ∈ T, MvPowerSeries.C (x a) * br β (tr_j p h a)) := by
  classical
  obtain ⟨c, hc⟩ := tr_bound hβ hR hG hI hν hχ hχ1 hC
  set Φ := tr_Phi hβ C χ hχ hχ0
  set Ψ := tr_Phi hβ C (fun _ => 1) (fun _ _ => (one_mul _).symm) rfl
  have hrep : ∀ (T : Finset (Fin h → ℤ)) (x : (Fin h → ℤ) → C),
      Φ (∑ a ∈ T, AddMonoidAlgebra.single a (x a)) =
        ∑ a ∈ T, MvPowerSeries.C (χ a * x a) * br β (tr_j p h a) ∧
      Ψ (∑ a ∈ T, AddMonoidAlgebra.single a (x a)) =
        ∑ a ∈ T, MvPowerSeries.C (x a : CC) * br β (tr_j p h a) := fun T x => by
    simp only [Φ, Ψ, map_sum, tr_Phi_single, one_mul, and_self]
  have hall : ∀ X, Φ X ∈ CharacterSumFunctions β Set.univ R ∧ Ψ X ∈ CharacterSumFunctions β Set.univ R ∧ ν (Φ X) ≤ c * ν (Ψ X) := fun X => by
    obtain ⟨T, x, rfl⟩ := tr_sum_single C X
    rw [(hrep T x).1, (hrep T x).2]
    exact ⟨sum_C_mul_bracket_mem_characterSumFunctions hR _ _ _, sum_C_mul_bracket_mem_characterSumFunctions hR _ _ _, hc T (fun a => x a) fun a _ => (x a).2⟩
  have hpow : ∀ (F : AddMonoidAlgebra C (Fin h → ℤ) →+* PS m CC), (∀ X, F X ∈ CharacterSumFunctions β Set.univ R) →
      ∀ X (N : ℕ), ν (F (X ^ (N + 1))) = ν (F X) ^ (N + 1) := fun F hF X N => by
    induction N with
    | zero => simp
    | succ N ih => rw [pow_succ, map_mul, ((hν.1 _ (hF _)).2 _ (hF _)).1, ih, ← pow_succ]
  set X : AddMonoidAlgebra C (Fin h → ℤ) :=
    ∑ a ∈ T, AddMonoidAlgebra.single a (if ha : a ∈ T then ⟨x a, hx a ha⟩ else 0)
  have e1 : Φ X = ∑ a ∈ T, MvPowerSeries.C (χ a * x a) * br β (tr_j p h a) :=
    (hrep T _).1.trans (sum_congr rfl fun a ha => by rw [dif_pos ha])
  have e2 : Ψ X = ∑ a ∈ T, MvPowerSeries.C (x a) * br β (tr_j p h a) :=
    (hrep T _).2.trans (sum_congr rfl fun a ha => by rw [dif_pos ha])
  rw [← e1, ← e2]
  have hN : ∀ N : ℕ, ν (Φ X) ^ (N + 1) ≤ c * ν (Ψ X) ^ (N + 1) := fun N => by
    rw [← hpow Φ (fun X => (hall X).1), ← hpow Ψ (fun X => (hall X).2.1)]
    exact (hall _).2.2
  have hb := (hν.1 _ (hall X).2.1).1
  generalize ν (Φ X) = s at hN ⊢
  generalize ν (Ψ X) = t at hN hb ⊢
  by_contra hlt
  have hlt : t < s := not_le.1 hlt
  have hs : 0 < s := hb.trans_lt hlt
  have hq : t / s < 1 := (div_lt_one hs).2 hlt
  have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb hs.le) hq).comp
    (Filter.tendsto_add_atTop_nat 1)).const_mul c
  rw [mul_zero] at hlim
  have : (1 : ℝ) ≤ 0 := ge_of_tendsto' hlim fun N => by
    simp only [Function.comp, div_pow]
    rw [← mul_div_assoc, one_le_div (pow_pos hs _)]
    exact hN N
  linarith

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.Tr
