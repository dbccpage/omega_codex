import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.NodalFibreConstruction
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup


noncomputable section

namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise Matrix

theorem exists_fibre_of_vertex_curves_atEveryPrime {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroupAtEveryPrime p} (Z : AcAtEveryPrime Y) (X : ClosedCurveField p) (t : X.Ω) (ht : Transcendental (Qb p) t) (r k : ℕ)
    (D E J : Fin (r + 1) → Type) [∀ v, Group (D v)] [∀ v, TopologicalSpace (D v)] [∀ v, Group (E v)] [∀ v, TopologicalSpace (E v)]
    (f : ∀ v, D v →* Y.Q) (m : ∀ v, E v →* Z.E) (ι : ∀ v, D v →* E v) (pr : ∀ v, E v →* padicAbsGaloisGroup p) (gv : Fin (r + 1) → ℕ) (u : Fin (r + 1) → ℤ_[p]ˣ)
    (η : Fin k × Bool → Σ v, J v) (y : ∀ v, J v → Multiplicative ℤ_[p] →* D v) (τ : Fin k → Y.Q)
    (hf : ∀ v, Continuous (f v) ∧ Function.Injective (f v)) (hm : ∀ v, Continuous (m v) ∧ (∀ d, m v (ι v d) = Z.j (f v d)) ∧ ∀ e, pr v e = Z.pr (m v e))
    (hη : Function.Bijective η) (hy : ∀ v c, Continuous (y v c) ∧ Function.Injective (y v c))
    (hV : ∀ v, ∃ L π P e, ∃ B : Finset (Qb p), B.card ≤ 4 * gv v + Nat.card (J v) ∧ relfinrank (Qb p)⟮t⟯ L ≤ gv v + 1 ∧ IsLocallyEquivariantOverGalois X L π (ι v) (pr v) ∧
      ∀ B' ⊇ (B : Set (Qb p)), IsVertexCurve X L t B' π (gv v) P e fun c => y v c (.ofAdd (u v : ℤ_[p])))
    (edge : ∀ i a, τ i * f _ (y _ (η (i, false)).2 a) * (τ i)⁻¹ * f _ (y _ (η (i, true)).2 a) = 1)
    (conn : ∀ φ : Fin (r + 1) → Y.Q → ZMod p, (∀ v, IsLocallyConstant (φ v)) → (∀ v q d, φ v (q * f v d) = φ v q) →
      (∀ i q, φ (η (i, false)).1 (q * τ i) = φ (η (i, true)).1 q) → ∀ v v' q q', φ v q = φ v' q')
    (cnt : ∑ v, gv v + k = Y.g + r) (stb : ∀ v, 3 ≤ 2 * gv v + Nat.card (J v))
    (sur : ∀ σ : Fin k → Y.Q → ZMod p, (∀ i, IsLocallyConstant (σ i)) → (∀ i q a, σ i (q * f _ (y _ (η (i, true)).2 a)) = σ i q) →
      ∃ φ : Fin (r + 1) → Y.Q → ZMod p, (∀ v, IsLocallyConstant (φ v)) ∧ (∀ v q d, φ v (q * f v d) = φ v q) ∧
        ∀ i q, φ (η (i, false)).1 (q * τ i) - φ (η (i, true)).1 q = σ i q) :
    ∃ S, Z.IsBoundedFibreOverLine ⊤ X t S ∧ S.k = k := by
  classical
  choose L π P e B hB hL hA hX using hV
  let B0 : Finset (Qb p) := insert 0 (Finset.univ.biUnion B)
  have hW := fun v => hX v (B0 : Set (Qb p)) (fun z hz => by
    simp only [B0, Finset.coe_insert, Finset.coe_biUnion]
    exact Or.inr (Set.mem_iUnion₂.2 ⟨v, by simp, hz⟩))
  have hJ : ∀ v, Nat.card {b // (η b).1 = v} = Nat.card (J v) := fun v =>
    Nat.card_congr (((Equiv.ofBijective η hη).subtypeEquiv fun _ => Iff.rfl).trans (Equiv.sigmaSubtype v))
  have hfin : Finite (Σ v, J v) := Finite.of_surjective η hη.2
  have hfJ : ∀ v, Finite (J v) := fun v => Finite.of_injective _ (sigma_mk_injective (β := J) (i := v))
  have hs : ∑ v, Nat.card (J v) = 2 * k := by
    rw [← Nat.card_sigma, ← Nat.card_congr (Equiv.ofBijective η hη)]
    simp [mul_comm]
  have h3 : 3 * (r + 1) ≤ 2 * ∑ v, gv v + 2 * k := by
    have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => stb v
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs] at this
    simpa [mul_comm] using this
  have h4 : B0.card ≤ 4 * ∑ v, gv v + 2 * k + 1 := by
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_biUnion_le.trans ?_))
    have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hB v
    rwa [Finset.sum_add_distrib, ← Finset.mul_sum, hs] at this
  have h5 : ∀ v, gv v ≤ ∑ v, gv v := fun v => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have hP : ∀ v (R : X.ValuationRings → Prop), (∀ b, (η b).1 = v → R (P _ (η b).2)) ↔ ∀ c, R (P v c) := by
    intro v R
    constructor
    · intro h c
      obtain ⟨b, hb⟩ := hη.2 ⟨v, c⟩
      have := h b (by rw [hb])
      rwa [hb] at this
    · rintro h b rfl
      exact h _
  have hS : ∀ c c' : Σ v, J v, c.1 = c'.1 → ∀ s ∈ X.PointwiseFixingSubgroup (L c.1), s • P _ c.2 = P _ c'.2 → c = c' := by
    rintro ⟨v, c⟩ ⟨v', c'⟩ h s hs h'
    obtain rfl : v = v' := h
    exact congrArg _ ((hW v).sep c c' s hs h')
  have hAr : ∀ v (U : OpenSubgroup Z.E), ∃ T : Set X.Ω, T.Finite ∧ ∀ s ∈ X.PointwiseFixingSubgroup T, ∃ a ∈ (⊤ : Subgroup Z.E), a ∈ U ∧ Z.pr a = X.res s ∧
      ∀ γ ∈ X.PointwiseFixingSubgroup (L v), s * γ * s⁻¹ ∈ X.PointwiseFixingSubgroup (L v) ∧ f v (π v (s * γ * s⁻¹)) = Z.κ a (f v (π v γ)) := by
    intro v U
    obtain ⟨T, hT, h⟩ := hA v (U.comap (m v) (hm v).1)
    refine ⟨T, hT, fun s hs => ?_⟩
    obtain ⟨a, ha, h1, h2⟩ := h s hs
    refine ⟨m v a, trivial, ha, ((hm v).2.2 a).symm.trans h1, fun γ hγ => ⟨(h2 γ hγ).1, Z.con.2.1 ?_⟩⟩
    have := congrArg (m v) (h2 γ hγ).2
    rw [map_mul, map_mul, map_inv, (hm v).2.1, (hm v).2.1] at this
    exact this.trans (Z.inn _ _).1.symm
  refine ⟨{
    X := X, t := t, B := B0, r := r, k := k, M := L, π := fun v s => f v (π v s), gv := gv, u := u
    vx := fun b => (η b).1, P := fun b => P _ (η b).2, e := fun b => e _ (η b).2
    y := fun b => (f _).comp (y _ (η b).2), τ := τ, tr := ht
    fin := ⟨B0.finite_toSet, ⟨0, by simp [B0]⟩⟩
    curveCondition := fun v => (hW v).curveCondition
    mul := fun v s hs s' hs' => by rw [(hW v).mul s hs s' hs', map_mul]
    con := fun v N => (hW v).con (N.comap (f v) (hf v).1)
    et := fun v => (hW v).et
    ker := fun v s => by
      rw [map_eq_one_iff _ (hf v).2, (hW v).ker s]
      exact forall_congr' fun N => imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_left <|
        forall_congr' fun V => imp_congr_right fun _ => imp_congr_left (hP v fun W => ∀ s ∈ X.PointwiseFixingSubgroup (L v), s • W ≠ V).symm
    sep := fun b b' h s hs h' => hη.1 (hS _ _ h s hs h')
    marking₂ := fun b => ⟨((hW _).marking₂ _).1, (hf _).1.comp (hy _ _).1, (hf _).2.comp (hy _ _).2, ((hW _).marking₂ _).2.1,
      fun s hs => congrArg (f _) (((hW _).marking₂ _).2.2 s hs)⟩
    edge := edge
    conn := fun φ h1 h2 h3 => conn φ h1 (fun v q d => by
      obtain ⟨s, hs, rfl⟩ := (hW v).ont d
      exact h2 v q s hs) h3
    cnt := cnt
    stb := fun v => by rw [hJ]; exact stb v
    sur := fun σ h1 h2 => by
      obtain ⟨φ, a1, a2, a3⟩ := sur σ h1 h2
      exact ⟨φ, a1, fun v q s _ => a2 v q _, a3⟩ }, ⟨rfl, hAr, ?_, ?_, ?_, fun v => ?_⟩, rfl⟩
  · show r ≤ _
    omega
  · show k ≤ _
    omega
  · show (B0 : Set (Qb p)).ncard ≤ _
    rw [Set.ncard_coe_finset]
    omega
  · show relfinrank (Qb p)⟮t⟯ (L v) ≤ _
    have := hL v
    have := h5 v
    omega

end ProPGrothendieck.SurfaceActionWeightCriterion
