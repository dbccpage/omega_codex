import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.LimitClass
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.NormalisesCuspGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.TwistedDifferences


namespace AbsoluteGrothendieck.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M M' : ModAtEveryPrime X}

theorem limit_class_eq_cusp_class₂_atEveryPrime (htw : TwistedActionFiniteOrbitEqZeroAtEveryPrime₂ p) (descentField1 : CentraliserPropertiesAtEveryPrime p) (T : PreAtEveryPrime A) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z')
    (hle : M'.V ≤ M.V) {μ0 C : ℝ} (h0 : 0 < μ0) (𝒰 : Ultrafilter ℕ)
    (hF : ∀ μ, 0 < μ → μ ≤ μ0 → ∀ᶠ N in (𝒰 : Filter ℕ), (s.scale N).Fine μ C)
    {O : Place (Qb p) T.KK} {c : Fin X.n} {t v ν y : X.F} {U : Subgroup X.F}
    (hy : Cyc y = Cyc (t * X.x c * t⁻¹) ⊓ U) (hVU : M'.V ≤ U) (hyV : y ∈ M'.V) (hv : v ∈ M'.V)
    (hν : ν ≠ 1) (hνV : ν ∈ M'.V) (hm : T.MapsPlaceTo₃ ν O O) (hI : ν ∈ Cyc (v * t * X.x c * (v * t)⁻¹))
    (α : Fin (M.d + 1) → ℂ_[p]) {H : Subgroup (padicInertiaSubgroup p)} (hH : z'.Grp H)
    (hα : ∀ σ : X.H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ v ∈ M.V, v * X.ρ σ y * v⁻¹ ∈ Cyc y → ∀ j,
      form (z.c j) (M.ab v) = α j - chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • α j)
    (io : ℕ → (T.KK →+* z'.G.CC))
    (hio : ∀ a, O.1.valuation a < 1 ↔ Tendsto (fun N => ‖io N a‖) 𝒰 (𝓝 0)) (B : Finset T.KK) (d : ℕ)
    (hd : ∀ᶠ N in (𝒰 : Filter ℕ), ∀ (σ : Fin (d + 1) → RingAut z'.G.CC) (u : Fin (d + 1) → padicInertiaSubgroup p),
      (∀ i, u i ∈ H ∧ z'.G.IsIsometricAutomorphismOver (σ i) (u i)) → ∃ i j, i ≠ j ∧ ∀ b ∈ B, σ i (io N b) = σ j (io N b))
    (x : ℕ → z'.G.CC) (κ0 : z.G.CC) (hx : Tendsto x 𝒰 (𝓝 (s.φ κ0)))
    (hsec : ∀ᶠ N in (𝒰 : Filter ℕ), ∀ (σ : RingAut z'.G.CC) (u : padicInertiaSubgroup p), u ∈ H → z'.G.IsIsometricAutomorphismOver σ u →
      (∀ b ∈ B, σ (io N b) = io N b) → ∃ e : T.E, (e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ M'.V ∧
        (((e : ArithSemidirectProduct₂AtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) = (u : padicAbsGaloisGroup p) ∧ (∀ a, σ (io N a) = io N (T.act e a)) ∧
        z'.G.io (chi p u) * σ (x N) - x N = - betaAtShiftedPointAtEveryPrime s N (M'.ab (e : ArithSemidirectProduct₂AtEveryPrime A).left)) :
    κ0 = ∑ j, z.G.θ j * z.G.io (α j) + z.β (M.ab v) := by
  have hp : 2 ≤ p := by
    have h1 := (Fact.out : p.Prime).two_le
    have h2 : 2 ≤ p := X.hyp.1.1
    omega
  set x1 := ∑ j, z.G.θ j * z.G.io (α j) + z.β (M.ab v) with hx1
  have key := htw hp _ z'.G H (s.φ κ0 - s.φ x1) d hH.1 fun σ u hσ => ?_
  · exact s.φ.injective (sub_eq_zero.mp key)
  have h1 : ∀ᶠ N in (𝒰 : Filter ℕ), ∃ ij ∈ (Set.univ : Set (Fin (d + 1) × Fin (d + 1))),
      ij.1 ≠ ij.2 ∧ ∀ b ∈ B, σ ij.1 (io N b) = σ ij.2 (io N b) := hd.mono fun N h => by
    obtain ⟨i, j, h⟩ := h σ u hσ
    exact ⟨(i, j), trivial, h⟩
  obtain ⟨⟨i, j⟩, -, hij⟩ := (Ultrafilter.eventually_exists_mem_iff Set.finite_univ).mp h1
  refine ⟨i, j, hij.exists.choose_spec.1, ?_⟩
  have hu : (u j)⁻¹ * u i ∈ H := H.mul_mem (H.inv_mem (hσ j).1) (hσ i).1
  have hov : z'.G.IsIsometricAutomorphismOver ((σ j)⁻¹ * σ i) (((u j)⁻¹ * u i : padicInertiaSubgroup p) : padicAbsGaloisGroup p) := ov_inv_mul z'.G (hσ i).2 (hσ j).2
  have hi : ∀ a, σ j (((σ j)⁻¹ * σ i) a) = σ i a := fun a => by rw [← RingAut.mul_apply, mul_inv_cancel_left]
  generalize (σ j)⁻¹ * σ i = τ at hov hi
  have huw : u i = u j * ((u j)⁻¹ * u i) := by group
  generalize (u j)⁻¹ * u i = w at hu hov huw
  let w0 : X.H0 := ⟨w, hH.2.1 hu⟩
  let w1 : A.G1 := ⟨w, (A.mem w).mp w0.2⟩
  have hρ : A.ρ1 w1 = X.ρ w0 := A.res w0 w1 rfl
  have h2 : ∀ᶠ N in (𝒰 : Filter ℕ), ∃ e : T.E, ((e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ M'.V ∧ (e : ArithSemidirectProduct₂AtEveryPrime A).right = w1 ∧
      ∀ a, τ (io N a) = io N (T.act e a)) ∧
      z'.G.io (chi p w) * τ (x N) - x N = - betaAtShiftedPointAtEveryPrime s N (M'.ab (e : ArithSemidirectProduct₂AtEveryPrime A).left) := by
    filter_upwards [hij, hsec] with N a b
    obtain ⟨e, e1, e2, e3, e4⟩ := b τ w hu hov fun b hb => (σ j).injective (by rw [hi]; exact a.2 b hb)
    exact ⟨e, ⟨e1, Subtype.ext e2, e3⟩, e4⟩
  obtain ⟨e, he⟩ := h2.choice
  obtain ⟨e0, a1, a2, a3, a4⟩ := exists_limit_element_preserving_place_atEveryPrime T.toPre0AtEveryPrime M'.ex.1 O 𝒰 io hio τ hov.1 w1 e (he.mono fun N h => h.1)
  have b1 := twisted_difference_limit_atEveryPrime s hle h0 𝒰 hF x _ _ hx τ hov.1 _ _ a3 a1 (he.mono fun N h => ⟨h.1.1, h.2⟩)
  have hk : ∀ a ∈ M'.V, A.ρ1 (e0 : ArithSemidirectProduct₂AtEveryPrime A).right a ∈ M'.V := fun a ha => by
    rw [a2, hρ]; exact (hH.2.2.1 w0 hu a).mpr ha
  have b2 := normalises_cuspGroup_of_preserves_place_atEveryPrime descentField1 T hy hVU hyV hv hν hνV hm hI e0 a4 a1 hk
  have b3 := hle (M'.V.mul_mem (M'.V.mul_mem (M'.V.inv_mem hv) a1) (hk v hv))
  rw [a2, hρ] at b2 b3
  have b4 := twisted_difference_moved_cusp_class_atEveryPrime s hle hH τ w0 hu hov α hv a1 (hα w0 hu _ b3 b2)
  have b5 : z'.G.io (chi p w) * τ (s.φ κ0 - s.φ x1) = s.φ κ0 - s.φ x1 := by
    rw [map_sub]
    linear_combination b1 - b4
  have b6 := congrArg (σ j) b5
  rw [map_mul, hi, (hσ j).2.2.1, smul_chi] at b6
  rw [← b6, huw, Subgroup.coe_mul, chi_mul₂, map_mul, mul_assoc]

end

end AbsoluteGrothendieck.TowerFormsPoints.KY
