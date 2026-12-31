import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeTransfer.Statements
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)
def TorsionBasisMatrixStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] (T : PicardTorsionBasis l Ω F) (φ : Pic Ω F →+ Pic Ω F) (v : Fin T.w → ℚ_[l]),
  φ (T.b v) = T.b (mq T φ v)
theorem sequence_lift_unique {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R Ω κ F : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} (X : ModelInDiscsAtInfinity M τ S.C) {y : ℕ → Pic Ω F} {z z' : S.Z}
    (h : X.PicardSequenceMapsTo y z) (h' : X.PicardSequenceMapsTo y z') : z = z' := by
  ext n
  obtain ⟨h1, e1⟩ := h n
  obtain ⟨h2, e2⟩ := h' n
  exact e1.trans e2.symm
theorem lift_map_eq_of_sequence_lift (hMq : TorsionBasisMatrixStatement) {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R Ω κ F : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} (X : ModelInDiscsAtInfinity M τ S.C) (T : PicardTorsionBasis l Ω F)
    {V : Submodule ℚ_[l] (Fin T.w → ℚ_[l])} (ι : V →ₗ[ℚ_[l]] S.Z) (h : CoverInclusionCondition X T ι) (φ : Pic Ω F →+ Pic Ω F) (u : Module.End ℚ_[l] V)
    (hu : ∀ v, (u v).1 = mq T φ v) (v : V) (z : S.Z) (hz : X.PicardSequenceMapsTo (φ ∘ fun n => T.b (((l : ℚ_[l]) ^ n)⁻¹ • v.1)) z) : ι (u v) = z := by
  refine sequence_lift_unique X (h (u v)) ?_
  have e : (fun n => T.b (((l : ℚ_[l]) ^ n)⁻¹ • (u v).1)) = (φ ∘ fun n => T.b (((l : ℚ_[l]) ^ n)⁻¹ • v.1)) := by
    funext n
    simp only [Function.comp, hu]
    rw [hMq l Ω F T φ, LinearMap.map_smul]
  rw [e]; exact hz

theorem isInSaturation_map_of_mem_closure {H H' : Type} [AddCommGroup H] [AddCommGroup H'] (L : AddSubgroup H') (G : Set H) (F : H →+ H')
    (hG : ∀ x ∈ G, IsInSaturation L (F x)) : ∀ x ∈ AddSubgroup.closure G, IsInSaturation L (F x) := by
  intro x hx
  induction hx using AddSubgroup.closure_induction with
  | mem x h => exact hG x h
  | zero => exact ⟨1, one_ne_zero, by simp [L.zero_mem]⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨N1, hN1, e1⟩ := h1
    obtain ⟨N2, hN2, e2⟩ := h2
    refine ⟨N1 * N2, mul_ne_zero hN1 hN2, ?_⟩
    rw [map_add, smul_add]
    refine L.add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact L.zsmul_mem e1 N2
    · rw [mul_smul]; exact L.zsmul_mem e2 N1
  | neg x _ h =>
    obtain ⟨N, hN, e⟩ := h
    exact ⟨N, hN, by rw [map_neg, smul_neg]; exact L.neg_mem e⟩
theorem isInSaturation_zero {H : Type} [AddCommGroup H] (L : AddSubgroup H) : IsInSaturation L 0 := ⟨1, one_ne_zero, by simp [L.zero_mem]⟩

theorem sequence_lift_map_comp (hMq : TorsionBasisMatrixStatement) {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R Ω κ F : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} (X : ModelInDiscsAtInfinity M τ S.C) (T : PicardTorsionBasis l Ω F)
    {V : Submodule ℚ_[l] (Fin T.w → ℚ_[l])} (ι : V →ₗ[ℚ_[l]] S.Z) (h : CoverInclusionCondition X T ι) (φ : Pic Ω F →+ Pic Ω F) (u : Module.End ℚ_[l] V)
    (hu : ∀ v, (u v).1 = mq T φ v) (v : V) : X.PicardSequenceMapsTo (φ ∘ fun n => T.b (((l : ℚ_[l]) ^ n)⁻¹ • v.1)) (ι (u v)) := by
  have e : (fun n => T.b (((l : ℚ_[l]) ^ n)⁻¹ • (u v).1)) = (φ ∘ fun n => T.b (((l : ℚ_[l]) ^ n)⁻¹ • v.1)) := by
    funext n
    simp only [Function.comp, hu]
    rw [hMq l Ω F T φ, LinearMap.map_smul]
  rw [← e]; exact h (u v)
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem latticeTransfer_of_dimensionCount (hCT : DimensionCount₃) (hDa : EquivariantMapCountData) (hMq : TorsionBasisMatrixStatement) (hLi : TransferLiftExists) (hPi : TransferLiftIsEigenvector) (hId : TransferLatticeIndependent) (hEq : PullbackMemLatticeSpan) : LatticeTransferStatement := by
  have key : ∀ (l n N : ℕ) [Fact l.Prime] (Z V W U : Type) [AddCommGroup Z] [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
      [Module ℚ_[l] Z] [Module ℚ_[l] V] [Module ℚ_[l] W] [Module ℚ_[l] U]
      (p : Polynomial ℤ) (g0 : Module.End ℚ_[l] V) (g0' : Module.End ℚ_[l] W) (gE : Fin 4 → (Module.End ℚ_[l] Z)ˣ)
      (s : Fin 4 → (Module.End ℚ_[l] V)ˣ) (L : AddSubgroup (V →ₗ[ℚ_[l]] Z)) (Tu : Fin 4 → (Module.End ℚ_[l] (V →ₗ[ℚ_[l]] Z))ˣ)
      (m n0 : ℤ) (A : AddSubgroup (U →ₗ[ℚ_[l]] Z)) (ι' : W →ₗ[ℚ_[l]] U) (L' : AddSubgroup (W →ₗ[ℚ_[l]] Z)) (ψ : Fin n → V →ₗ[ℚ_[l]] W),
      Irreducible (p.map (Int.castRingHom ℚ_[l])) → Polynomial.aeval g0 p = 0 →
      (∀ i j, (Tu i).1 j = (gE i).1 ∘ₗ j ∘ₗ (s i).1 ∧ Commute (s i).1 g0 ∧ (j ∈ L → IsInSaturation L ((Tu i).1 j) ∧ IsInSaturation L (j ∘ₗ g0))) → PreservesLinearIndependence l L →
      Module.rank ℚ_[l] (Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] Z))) ≤ 4 * p.natDegree → Tu 0 * Tu 1 = -(Tu 1 * Tu 0) →
      (Tu 0 ^ 2).1 = m → (Tu 1 ^ 2).1 = n0 → (∀ i < 2, ∀ j ≥ 2, Commute (Tu i) (Tu j)) →
      (∃ j ∈ L, (((Tu 2 * Tu 3 * (Tu 2)⁻¹ * (Tu 3)⁻¹).1 - 1) ^ 2 : Module.End ℚ_[l] (V →ₗ[ℚ_[l]] Z)) j ≠ 0) →
      L' = AddSubgroup.closure {j | ∃ j' ∈ A, j = j' ∘ₗ ι'} → N ≠ 0 → (∃ w : W, w ≠ 0) →
      ⨆ i, LinearMap.range (ψ i) = ⊤ → (∀ q, N • (ψ q ∘ₗ g0) = g0' ∘ₗ ψ q) →
      (∀ j ∈ A, ∃ j' ∈ A, ∃ N' ≠ (0 : ℤ), ∀ v, j' (ι' v) = N' • j (ι' (g0' v))) →
      (∀ i, ((s i).1 = 1 ∧ ∀ j ∈ A, IsInSaturation A ((gE i).1 ∘ₗ j)) ∨
        ∃ (u : Module.End ℚ_[l] V) (t : Module.End ℚ_[l] W) (s'' : Module.End ℚ_[l] U), (s i).1 = u ∧ (∀ q, ψ q ∘ₗ u = t ∘ₗ ψ q) ∧
          (∀ v, ι' (t v) = s'' (ι' v)) ∧ ∀ j ∈ A, IsInSaturation A ((gE i).1 ∘ₗ j ∘ₗ s'')) →
      PreservesLinearIndependence l L' → (∀ q, ∀ j ∈ A, j ∘ₗ ι' ∘ₗ ψ q ∈ Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] Z))) →
      ∃ c : Fin n → Polynomial ℚ_[l], ∑ q, ψ q ∘ₗ Polynomial.aeval g0 (c q) ≠ 0 ∧
        ∀ j ∈ A, IsInSaturation L (j ∘ₗ ι' ∘ₗ ∑ q, ψ q ∘ₗ Polynomial.aeval g0 (c q)) := by
    intro l n N _ Z V W U _ _ _ _ _ _ _ _ p g0 g0' gE s L Tu m n0 A ι' L' ψ hirr haev hT hIdL hrk hac hm hn hcm hcomm' hL' hN hne hsup hψ hLa hpin hId' hEq'
    have hgen : ∀ j ∈ A, j ∘ₗ ι' ∈ L' := fun j hj => by
      rw [hL']; exact AddSubgroup.subset_closure ⟨j, hj, rfl⟩
    by_cases hbot : L' = ⊥
    · have hψ0 : ∃ q, ψ q ≠ 0 := by
        by_contra hc
        push Not at hc
        obtain ⟨w, hw⟩ := hne
        apply hw
        have h0 : (⨆ i, LinearMap.range (ψ i)) = ⊥ := by simp [hc]
        rw [hsup] at h0
        have h1 : w ∈ (⊥ : Submodule ℚ_[l] W) := h0 ▸ Submodule.mem_top
        simpa using h1
      obtain ⟨q0, hq0⟩ := hψ0
      refine ⟨Pi.single q0 1, ?_, ?_⟩
      · rw [Finset.sum_eq_single q0 (fun q _ hq => by simp [hq]) (by simp)]
        simpa [Module.End.one_eq_id, LinearMap.comp_id] using hq0
      · intro j hj
        have h0 : j ∘ₗ ι' = 0 := by
          have h1 := hgen j hj
          rw [hbot] at h1
          exact (AddSubgroup.mem_bot).1 h1
        rw [← LinearMap.comp_assoc, h0, LinearMap.zero_comp]
        exact isInSaturation_zero _
    · have hs' : ∀ i, ∃ s'i : Module.End ℚ_[l] W, (∀ q, ψ q ∘ₗ (s i).1 = s'i ∘ₗ ψ q) ∧
          ∀ j ∈ A, IsInSaturation L' ((gE i).1 ∘ₗ (j ∘ₗ ι') ∘ₗ s'i) := by
        intro i
        rcases hpin i with ⟨h1, hc1⟩ | ⟨u, t, s'', h1, hu, hcm2, hc⟩
        · refine ⟨1, fun q => by rw [h1]; ext v; simp, fun j hj => ?_⟩
          obtain ⟨M0, hM0, hmem⟩ := hc1 j hj
          refine ⟨M0, hM0, ?_⟩
          have e : M0 • ((gE i).1 ∘ₗ (j ∘ₗ ι') ∘ₗ 1) = (M0 • ((gE i).1 ∘ₗ j)) ∘ₗ ι' := by
            ext v; simp
          rw [e]; exact hgen _ hmem
        · refine ⟨t, fun q => by rw [h1]; exact hu q, fun j hj => ?_⟩
          obtain ⟨M0, hM0, hmem⟩ := hc j hj
          refine ⟨M0, hM0, ?_⟩
          have e : M0 • ((gE i).1 ∘ₗ (j ∘ₗ ι') ∘ₗ t) = (M0 • ((gE i).1 ∘ₗ j ∘ₗ s'')) ∘ₗ ι' := by
            ext v; simp [hcm2]
          rw [e]; exact hgen _ hmem
      choose s' hs'1 hs'2 using hs'
      let a' : Module.End ℚ_[l] W := ((N : ℚ_[l])⁻¹) • g0'
      have hNq : (N : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 hN
      have hSa : ∀ j ∈ L', IsInSaturation L' (j ∘ₗ a') ∧ ∀ i, IsInSaturation L' ((gE i).1 ∘ₗ j ∘ₗ s' i) := by
        intro j hj
        rw [hL'] at hj
        refine ⟨?_, fun i => ?_⟩
        · refine isInSaturation_map_of_mem_closure L' _ ⟨⟨fun j => j ∘ₗ a', by simp⟩, fun x y => by simp [LinearMap.add_comp]⟩ ?_ j hj
          rintro x ⟨j0, hj0, rfl⟩
          obtain ⟨j', hj', N', hN', hrel⟩ := hLa j0 hj0
          refine ⟨(N : ℤ) * N', mul_ne_zero (Int.natCast_ne_zero.2 hN) hN', ?_⟩
          have e : ((N : ℤ) * N') • ((j0 ∘ₗ ι') ∘ₗ a') = j' ∘ₗ ι' := by
            ext v
            have h2 := hrel v
            simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearMap.smul_apply, LinearMap.coe_comp, Function.comp_apply, a', map_smul]
            rw [h2, ← Int.cast_smul_eq_zsmul ℚ_[l], ← Int.cast_smul_eq_zsmul ℚ_[l] N', smul_smul]
            congr 1
            push_cast
            field_simp
          show ((N : ℤ) * N') • ((j0 ∘ₗ ι') ∘ₗ a') ∈ L'
          rw [e]; exact hgen _ hj'
        · refine isInSaturation_map_of_mem_closure L' _ ⟨⟨fun j => (gE i).1 ∘ₗ j ∘ₗ s' i, by simp⟩, fun x y => by simp [LinearMap.add_comp, LinearMap.comp_add]⟩ ?_ j hj
          rintro x ⟨j0, hj0, rfl⟩
          exact hs'2 i j0 hj0
      have hcomp : ∀ q, ψ q ∘ₗ g0 = a' ∘ₗ ψ q ∧ (∀ i, ψ q ∘ₗ (s i).1 = s' i ∘ₗ ψ q) ∧
          ∀ j ∈ L', j ∘ₗ ψ q ∈ Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] Z)) := by
        intro q
        refine ⟨?_, fun i => hs'1 i q, fun j hj => ?_⟩
        · simp only [a']
          rw [LinearMap.smul_comp, ← hψ q, ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul, inv_mul_cancel₀ hNq, one_smul]
        · rw [hL'] at hj
          induction hj using AddSubgroup.closure_induction with
          | mem x h =>
            obtain ⟨j0, hj0, rfl⟩ := h
            exact hEq' q j0 hj0
          | zero => simp
          | add x y _ _ h1 h2 => rw [LinearMap.add_comp]; exact Submodule.add_mem _ h1 h2
          | neg x _ h1 => rw [LinearMap.neg_comp]; exact Submodule.neg_mem _ h1
      obtain ⟨c, hc0, hcL⟩ := (hCT l n Z V W p g0 a' gE s s' L Tu m n0
        hirr haev hT hIdL hrk hac hm hn hcm hcomm').2.2.2 L' ψ hId' hbot hsup hSa hcomp
      refine ⟨c, hc0, fun j hj => ?_⟩
      have h1 := hcL _ (hgen j hj)
      rwa [LinearMap.comp_assoc] at h1
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR ι hι F' _ _ M' τ' r' S' X' T' φ' N n g' ψ hG' hN hR' hne hdis hcomm hsup hψ hLa
  obtain ⟨ι', hι'⟩ := hLi l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR ι hι F' M' τ' r' S' X' T' φ' N n g' ψ hG' hN hR' hne hdis hcomm hsup hψ hLa
  have hπ := hPi l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR ι hι F' M' τ' r' S' X' T' φ' N n g' ψ hG' hN hR' hne hdis hcomm hsup hψ hLa ι' hι'
  obtain ⟨p, gE, s, Tu, m, n0, -, hirr, haev, hT, hIdL, hrk, hac, hm, hn, hcm, hcomm', hpin⟩ :=
    latticeHypotheses_of_mapCountData hDa l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR ι hι
  refine Exists.elim (@key l n N _ E.toSv.Z (Vp T φ θ) (Vp T' φ' (N * θ)) S'.Z _ _ _ _ E.toSv.md _ _ S'.md p (g none) (g' none) gE s (MapSubgroupAlongEmbedding X E ι) Tu m n0
    (InducedHomLattice X' E) ι' (MapSubgroupAlongEmbedding X' E ι') ψ hirr haev hT hIdL hrk hac hm hn hcm hcomm' rfl hN
    (Exists.elim ((Submodule.ne_bot_iff _).1 hne) fun x hx => ⟨⟨x, hx.1⟩, fun h => hx.2 (congrArg Subtype.val h)⟩)
    hsup (fun q => (hψ q).1) (fun j hj => ?_) (fun i => ?_)
    (hId l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR ι hι F' M' τ' r' S' X' T' φ' N n g' ψ hG' hN hR' hne hdis hcomm hsup hψ hLa ι' hι')
    (hEq l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR ι hι F' M' τ' r' S' X' T' φ' N n g' ψ hG' hN hR' hne hdis hcomm hsup hψ hLa ι' hι'))
    fun c hc => ⟨ι', c, hι', hπ, hc.1, hc.2⟩
  · exact Exists.elim (hLa j hj) fun j' h => Exists.elim h.2 fun N' h' =>
      ⟨j', h.1, N', h'.1, fun v => h'.2 _ _ _ (hι' v) (sequence_lift_map_comp hMq X' T' ι' hι' φ' (g' none) (fun v => (hR' v).1) v)⟩
  · refine Or.elim (hpin i) (fun h => Or.inl ⟨h.1, h.2 F' M' τ' r' S' X' hG'⟩) fun h => Exists.elim h fun σ h => ?_
    refine Exists.elim (h.2.2 F' M' τ' r' S' X' hG') fun s'' h' => Or.inr ⟨g (some σ), g' (some σ), s'', h.2.1, fun q => (hψ q).2 σ h.1, fun v => ?_, h'.2⟩
    exact lift_map_eq_of_sequence_lift hMq X' T' ι' hι' (Pic.push (τ' σ)) (g' (some σ)) (fun v => ((hR' v).2 σ h.1)) v _ (h'.1 _ _ (hι' v))
end PadicSections.G.LocalCurveModels
