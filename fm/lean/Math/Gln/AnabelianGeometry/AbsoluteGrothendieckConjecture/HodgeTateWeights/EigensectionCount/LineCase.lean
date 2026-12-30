import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.WeightVectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightLinearAlgebra.StableSubspaceBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.RankFormulas.SchreierFormula

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.EigensectionCount
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem dec_quo {X : R.Ctx p} {F : Type} [Group F] [TopologicalSpace F] (ρ : X.H0 →* MulAut F)
    (hρ : ∀ σ, Continuous (ρ σ)) (q : X.F →* F) (hq : Continuous q) (hs : Function.Surjective q) (U : Subgroup F)
    {H2 : Subgroup (padicInertiaSubgroup p)} (h2 : IsOpen (H2 : Set (padicInertiaSubgroup p)))
    (he : ∀ σ : X.H0, (σ : padicInertiaSubgroup p) ∈ H2 → ∃ u ∈ U, ∀ y, q (X.ρ σ y) = u * ρ σ (q y) * u⁻¹)
    [FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p (U.comap q))] (hV : HodgeTateWeightsLeOne (U.comap q)) :
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ X.H0 ∧ actionPreservesSubgroup p ρ H U ∧
      ∀ φ : U → ℂ_[p], isContinuousHomToCp p U φ → ∃ (n : ℕ) (c : Fin n → ℂ_[p]) (ψ : Fin n → U → ℂ_[p]) (k : Fin n → ℤ),
        (∀ i, isCyclotomicEigenHom p ρ U H (k i) (ψ i)) ∧ φ = fun u => ∑ i, c i * ψ i u := by
  obtain ⟨H1, h1, hle, hK, hsp⟩ := hV
  have hle' : H1 ⊓ H2 ≤ X.H0 := inf_le_left.trans hle
  have hK' : actionPreservesSubgroup p X.ρ (H1 ⊓ H2) (U.comap q) := fun σ hσ => hK σ hσ.1
  have hKU : actionPreservesSubgroup p ρ (H1 ⊓ H2) U := fun σ hσ y => by
    obtain ⟨y', rfl⟩ := hs y
    obtain ⟨u, hu, e⟩ := he σ hσ.2
    rw [← Subgroup.mem_comap, ← hK σ hσ.1, Subgroup.mem_comap, e, U.mul_mem_cancel_right (U.inv_mem hu),
      U.mul_mem_cancel_left hu]
  let r : U.comap q → U := fun y => ⟨q y, y.2⟩
  have hr : Function.Surjective r := fun y => by
    obtain ⟨y', e⟩ := hs y
    exact ⟨⟨y', show q y' ∈ U from e ▸ y.2⟩, Subtype.ext e⟩
  have hrc : Continuous r := (hq.comp continuous_subtype_val).subtype_mk _
  have hpull : ∀ ψ, isContinuousHomToCp p U ψ → isContinuousHomToCp p (U.comap q) (ψ ∘ r) := fun ψ hψ =>
    ⟨hψ.1.comp hrc, fun a b => (congrArg ψ (Subtype.ext (map_mul q _ _))).trans (hψ.2 (r a) (r b))⟩
  have hact : ∀ ψ, isContinuousHomToCp p U ψ → ∀ (σ : padicInertiaSubgroup p) (hσ : σ ∈ H1 ⊓ H2) (y : U.comap q),
      ψ (r (acW p X.ρ _ σ y)) = ψ ⟨ρ ⟨σ, hle' hσ⟩ (r y), (hKU _ hσ _).mpr (r y).2⟩ := fun ψ hψ σ hσ y => by
    obtain ⟨u, hu, e⟩ := he ⟨σ, hle' hσ⟩ hσ.2
    rw [restrictedAction_eq_of_mem p X.ρ (hle' hσ) y ((hK' ⟨σ, hle' hσ⟩ hσ _).mpr y.2)]
    have h3 : r ⟨_, (hK' ⟨σ, hle' hσ⟩ hσ _).mpr y.2⟩ * ⟨u, hu⟩ =
        ⟨u, hu⟩ * ⟨ρ ⟨σ, hle' hσ⟩ (r y), (hKU _ hσ _).mpr (r y).2⟩ := Subtype.ext (by simp [r, e])
    have h4 := congrArg ψ h3
    rw [hψ.2, hψ.2] at h4
    linear_combination h4
  let E := (ContinuousPadicComplexHoms p U).map (LinearMap.funLeft ℂ_[p] ℂ_[p] r)
  have hE : E ≤ ContinuousPadicComplexHoms p (U.comap q) := by
    rintro _ ⟨ψ, hψ, rfl⟩
    exact hpull ψ hψ
  obtain ⟨m, f, k, hf, -, hspan⟩ := WeightLinearAlgebra.stableSubspaceWeightBasis_holds p _ (acW p X.ρ (U.comap q)) (H1 ⊓ H2) Set.univ E
    (Submodule.finiteDimensional_of_le hE) (fun f hf => by
      obtain ⟨n, c, ψ, k, h5, rfl⟩ := hsp f (hE hf)
      have : (fun u => ∑ i, c i * ψ i u) = ∑ i, c i • ψ i := by
        funext u
        simp
      rw [this]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k i, trivial,
        weightVector_of_eigenvector p X.ρ hle' hK' ⟨(h5 i).2.1, fun σ hσ => (h5 i).2.2 σ hσ.1⟩⟩)) (by
      rintro σ hσ _ ⟨ψ, hψ, rfl⟩
      refine ⟨fun y => σ⁻¹ • ψ ⟨ρ ⟨σ, hle' hσ⟩ y, (hKU _ hσ _).mpr y.2⟩, ⟨?_, fun a b => ?_⟩,
        funext fun y => congrArg (σ⁻¹ • ·) (hact ψ hψ σ hσ y).symm⟩
      · exact (galoisExtendCompletion_continuous ((σ⁻¹ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)).comp
          (hψ.1.comp (((hρ _).comp continuous_subtype_val).subtype_mk _))
      · rw [← cl_smul_add, ← hψ.2]
        exact congrArg (fun t => σ⁻¹ • ψ t) (Subtype.ext (map_mul _ _ _)))
  choose ψ hψ hψf using fun i => show f i ∈ E from hspan ▸ Submodule.subset_span ⟨i, rfl⟩
  refine ⟨H1 ⊓ H2, h1.inter h2, hle', hKU, fun φ hφ => ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).mp
    (show φ ∘ r ∈ Submodule.span ℂ_[p] (Set.range f) from hspan ▸ ⟨φ, hφ, rfl⟩)
  refine ⟨m, c, ψ, k, fun i => ⟨hψ i, fun σ hσ y hy => ?_⟩, funext fun y => ?_⟩
  · obtain ⟨y', rfl⟩ := hr y
    have h6 := (hf i).2 σ hσ y'
    rw [← hψf i] at h6
    exact (hact _ (hψ i) σ hσ y').symm.trans h6
  · obtain ⟨y', rfl⟩ := hr y
    have h6 := congrFun hc y'
    simp only [← hψf, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h6
    exact h6.symm

theorem dec_pts {n : ℕ} (d : Fin n → Option (Qb p)) (hd : Function.Injective d) :
    ∃ (n' : ℕ) (d' : Fin n' → Option (Qb p)) (c0 c1 : Fin n') (k : ℕ), n ≤ n' ∧ Function.Injective d' ∧
      Set.range d ⊆ Set.range d' ∧ d' c0 = some (k : Qb p) ∧ d' c0 ∉ Set.range d ∧ d' c1 = none ∧
      ∀ c a, d' c = some a → a = k ∨ ∃ c', d c' = some a := by
  classical
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (Set.infinite_range_of_injective (f := fun k : ℕ => (some (k : Qb p) : Option (Qb p)))
    ((Option.some_injective _).comp Nat.cast_injective)).exists_notMem_finite (Set.finite_range d)
  let S : Finset (Option (Qb p)) := insert none (insert (some (k : Qb p)) (Finset.univ.image d))
  let e := S.equivFin.symm
  have hS : ∀ a ∈ S, ∃ c, (e c : Option (Qb p)) = a := fun a ha => ⟨e.symm ⟨a, ha⟩, by simp⟩
  obtain ⟨c0, h0⟩ := hS (some (k : Qb p)) (by simp [S])
  obtain ⟨c1, h1⟩ := hS none (by simp [S])
  refine ⟨S.card, fun c => e c, c0, c1, k, ?_, Subtype.val_injective.comp e.injective, ?_, h0, fun ⟨c, h⟩ => hk ⟨c, h.trans h0⟩, h1,
    fun c a ha => ?_⟩
  · calc n = (Finset.univ.image d).card := by rw [Finset.card_image_of_injective _ hd, Finset.card_fin]
      _ ≤ S.card := Finset.card_le_card fun a ha => by simp only [S, Finset.mem_insert]; exact Or.inr (Or.inr ha)
  · rintro _ ⟨c, rfl⟩
    exact hS _ (by simp [S])
  · have := (e c).2
    rw [show (e c : Option (Qb p)) = some a from ha] at this
    simpa [S] using this

theorem puncturedLineHomologyHodgeTate_of_exists_of_quotient (hC : CoreStatement₂ p) (hT : LT_Cut p) (hL : OpenSubgroupIsCurveGroup p) (hPi : PuncturedLineInertia.PuncturedLineGroupType p)
    (hEx : PuncturedLineInertia.PuncturedLineGroupExists p) (hQ : PuncturedLineInertia.PuncturedLineGroupQuotient p) : PuncturedLineInertia.PuncturedLineHomologyHodgeTate p := by
  intro hp G1 H0 F _ _ _ _ _ _ ρ1 ρ n x hn hA hI U hU
  obtain ⟨d, π, ε, hW⟩ := (PuncturedLineInertia.isLine1_iff p ρ1 x).mp hI
  obtain ⟨n', d', c0, c1, k, h1, h2, h3, h4, h5, h6, h7⟩ := dec_pts d hW.1.1
  obtain ⟨H0', F', _, _, _, _, _, _, ρ1', ρ', x', π', hA', hW'⟩ := hEx hp G1 n' d' ε hA.1 (hn.trans h1) h2
    (fun σ c a ha => (h7 c a ha).elim (fun e => e ▸ map_natCast _ k) fun ⟨c', e⟩ => (hW.2 σ).1 c' a e)
    hW.1.2.2.2.2.1
  obtain rfl : H0' = H0 := Subgroup.ext fun τ => (hA'.2.2.1 τ).trans (hA.2.2.1 τ).symm
  obtain ⟨hP, hF, x'', hx, hM⟩ := hPi F' n' Fin.elim0 Fin.elim0 x' d' π' ε (hn.trans h1) hW'.1
  have hW'' : PuncturedLineInertia.IsLineW p ρ1' x'' d' π' ε := ⟨⟨hW'.1.1, hW'.1.2.1, hW'.1.2.2.1, hW'.1.2.2.2.1, hW'.1.2.2.2.2.1,
    fun c => by
      obtain ⟨O, γ, a1, a2⟩ := hW'.1.2.2.2.2.2 c
      exact ⟨O, γ, a1, a2.trans (hx c)⟩⟩, hW'.2⟩
  let i : H0' → G1 := fun τ => ⟨_, (hA.2.2.1 τ).mp τ.2⟩
  have hi : Continuous i := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hH : IsOpen (H0' : Set (padicInertiaSubgroup p)) := by
    have := hA.1.preimage (continuous_subtype_val (p := (· ∈ padicInertiaSubgroup p)))
    convert this using 1
    exact Set.ext hA.2.2.1
  let X : R.Ctx p := ⟨H0', F', ρ', hp, hH, hP, (hA'.2.1.comp (hi.prodMap continuous_id)).congr fun z => by
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id, hA'.2.2.2 z.1 (i z.1) rfl]⟩
  let A : R.Arith X := ⟨G1, hA.1, ρ1', hA'.2.1, hA'.2.2.1, hA'.2.2.2⟩
  obtain ⟨T, j, t1, t2, t3⟩ := hT X A n' Fin.elim0 Fin.elim0 x'' d' π' ε (hn.trans h1) hW'' hM
  obtain ⟨q, q1, q2, q3, -, q4⟩ := hQ G1 F F' ρ1 ρ1' n n' x x'' d d' π π' ε ε hA.1 hA.2.1 hA'.2.1 hW hW'' h3
  obtain ⟨C, e1, e2⟩ := hL X A n' Fin.elim0 Fin.elim0 x'' d' π' ε T j c0 c1 (U.comap q) (hn.trans h1) hW''.1 hM hF
    t1 t2 t3 h6 (fun e => by rw [e, h6] at h4; cases h4) (hU.preimage q1) fun t => by
      obtain ⟨O, γ, a1, a2⟩ := hW''.1.2.2.2.2.2 c0
      have h8 : π γ = 1 := (hW.1.2.2.2.1 γ).mpr fun N _ _ _ hN => hN _ h5 O a1.1 γ a1.2.1
      have h9 : q (x'' c0) = 1 := isConj_one_right.mp (by simpa [q3, h8] using q.map_isConj a2)
      simp [Subgroup.mem_comap, h9]
  obtain ⟨H2, g1, g2⟩ := q4 U hU
  have hV := (hC X A C).2 e2
  have hfd : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p C.V) := Module.finite_of_finrank_pos (by
    rw [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.RankFormulas.finrank_hc_eq_of_freeSys p C.V C.V_open C.b C.free]
    omega)
  rw [e1] at hV hfd
  exact dec_quo (X := X) ρ (fun σ => (hA.2.1.comp (Continuous.prodMk_right (i σ))).congr fun y => by
      simp only [Function.comp_apply, hA.2.2.2 σ (i σ) rfl]) q q1 q2 U
    (H2 := H2.comap (padicInertiaSubgroup p).subtype) (g1.preimage continuous_subtype_val) (fun σ hσ => by
      obtain ⟨u, hu, e⟩ := g2 (i σ) hσ
      rw [hA.2.2.2 σ (i σ) rfl, hA'.2.2.2 σ (i σ) rfl] at e
      exact ⟨u, hu, e⟩) hV

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.EigensectionCount
