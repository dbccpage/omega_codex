import Gln.Functoriality.SmallRank.GaloisRepresentations.ShimuraCurve.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertModularForms.NormalisedTrace
import Gln.Functoriality.SmallRank.GaloisRepresentations.ShimuraCurve.SquareRootFiniteness
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.ChebotarevDegreeOne
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineSemisimplification.BrauerNesbitt
open scoped NumberField TensorProduct Matrix Classical
open NumberField IsDedekindDomain Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
open UnitarySimilitudeShimura (SplitE Over qw CrisBox)
open UnitarySimilitudeShimura.Cr (genHom gal_of)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
variable {l n : ℕ} [Fact l.Prime] {k E₀ : Fld} [NumberField k] [IsCMField k]

theorem at_frob (ι : Ql l ≃+* ℂ) (hn : 0 < n) {r : Rep n (Ol l)} {g : G} {b₀ b₁ : ℂ}
    (h : (gen r g).val.charpoly.map ι.toRingHom ^ 2 = ((X - C b₀) * (X - C b₁)) ^ n) :
    mT (gen r g).val = ι.symm b₀ + ι.symm b₁ ∧ halfSquareDifference (gen r g).val = ι.symm b₀ * ι.symm b₁ ∧ mQ (gen r g).val := by
  refine mT_mD_mQ_of_charpoly_sq hn _ _ _ (Polynomial.map_injective ι.toRingHom ι.injective ?_)
  simpa [Polynomial.map_pow, Polynomial.map_mul] using h

theorem summand {H : Type} [Group H] {m : ℕ} (hm : 0 < m) {K : Type} [Field K] (ρ : H →* GL (Fin n) K)
    (r : H →* GL (Fin 2) K) (e : (Fin n → K) ≃ₗ[K] (Fin m → Fin 2 → K))
    (h : ∀ g x i, e ((ρ g).val.mulVec x) i = (r g).val.mulVec (e x i)) :
    ∃ (A : Matrix (Fin 2) (Fin n) K) (B : Matrix (Fin n) (Fin 2) K), A * B = 1 ∧
      (∀ g, (ρ g).val * B = B * (r g).val) ∧ ∀ g, A * (ρ g).val = (r g).val * A := by
  let i₀ : Fin m := ⟨0, hm⟩
  let p : (Fin n → K) →ₗ[K] (Fin 2 → K) := LinearMap.proj i₀ ∘ₗ e.toLinearMap
  let q : (Fin 2 → K) →ₗ[K] (Fin n → K) := e.symm.toLinearMap ∘ₗ LinearMap.single K (fun _ : Fin m => Fin 2 → K) i₀
  have pq : p ∘ₗ q = LinearMap.id := LinearMap.ext fun y => by simp [p, q]
  refine ⟨LinearMap.toMatrix' p, LinearMap.toMatrix' q, ?_, fun g => ?_, fun g => ?_⟩
  · rw [← LinearMap.toMatrix'_comp, pq, LinearMap.toMatrix'_id]
  · refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    apply e.injective
    funext i
    rw [h]
    by_cases hi : i = i₀
    · subst hi; simp [q]
    · simp [q, hi]
  · refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    simp [p, h]

theorem x3 (_ : UnitarySimilitudeShimura.CrystallineSemisimplificationTwist) : X3 := by
  intro k E₀ _ _ l n _ ι r β R M e hb hn hr hS hM he H
  have hom := genHom hr.1
  let f : G → Matrix (Fin n) (Fin n) (Ql l) := fun g => (gen r g).val
  have hf : ContinuousOn f (Gal k) := hr.2
  let D : Finset ℕ → Set G := fun Bp => {x : G | ∃ (w : Pl k) (v : Over k w) (φ : G), w ∉ R ∧ SplitE E₀ w ∧
    (∀ p ∈ Bp, (p : Zb) ∉ v.P) ∧ IsFrob k v.P φ ∧ x = φ⁻¹ ∧ (qw w).Prime ∧ ((qw w : ℕ) : Zb) ∈ v.P}
  have Dsub : ∀ Bp, D Bp ⊆ Gal k := fun Bp x hx => by
    obtain ⟨w, v, φ, -, -, -, hφ, rfl, -⟩ := hx
    exact inv_mem hφ.1
  have lim : ∀ Bp : Finset ℕ, (∀ p ∈ Bp, p.Prime) → ∀ S : Set (Matrix (Fin n) (Fin n) (Ql l)), IsClosed S →
      (∀ x ∈ D Bp, f x ∈ S) → ∀ g ∈ Gal k, f g ∈ S := fun Bp hBp S hc hD g hg => by
    have h1 : g ∈ closure (D Bp) := densF1 k E₀ hb R Bp hBp g hg
    exact closure_minimal (Set.image_subset_iff.2 hD) hc (((hf g hg).mono (Dsub Bp)).mem_closure_image h1)
  have frob : ∀ (w : Pl k) (v : Over k w) (φ : G), w ∉ R → SplitE E₀ w → (l : Zb) ∉ v.P → IsFrob k v.P φ →
      mT (f φ⁻¹) = ι.symm (β w 0) + ι.symm (β w 1) ∧ halfSquareDifference (f φ⁻¹) = ι.symm (β w 0) * ι.symm (β w 1) ∧ mQ (f φ⁻¹) :=
    fun w v φ hw hs hl hφ => at_frob ι hn ((H w hw hs).2.2 v hl φ hφ)
  have hid : ∀ g ∈ Gal k, mQ (f g) := lim {l} (by simpa using (Fact.out : l.Prime)) _ isClosed_setOf_mQ fun x hx => by
    obtain ⟨w, v, φ, hw, hs, hB, hφ, rfl, -⟩ := hx
    exact (frob w v φ hw hs (hB l (by simp)) hφ).2.2
  let ρ : Gal k →* GL (Fin n) (Ql l) :=
    { toFun := fun g => gen r g.1, map_one' := hom.one, map_mul' := fun a b => hom a.1 a.2 b.1 b.2 }
  let t : Gal k → Ql l := fun g => mT (f g)
  let d : Gal k → Ql l := fun g => halfSquareDifference (f g)
  have g0 : ∃ g α β', t g = α + β' ∧ d g = α * β' ∧ ∀ j : ℕ, 0 < j → α ^ j ≠ β' ^ j := by
    by_contra hno
    push Not at hno
    let A₀ : Set ℕ := {p | p.Prime ∧ ∃ (w : Pl k) (v : Over k w) (φ : G), w ∉ R ∧ SplitE E₀ w ∧ (l : Zb) ∉ v.P ∧
      IsFrob k v.P φ ∧ qw w = p ∧ β w 0 + β w 1 ≠ 0}
    have hfin : A₀.Finite := fin_ratio M he fun p hp => by
      obtain ⟨pp, w, v, φ, hw, hs, hl, hφ, hq, hb0⟩ := hp
      have F := frob w v φ hw hs hl hφ
      obtain ⟨j, hj, ej⟩ := hno ⟨φ⁻¹, inv_mem hφ.1⟩ _ _ F.1 F.2.1
      exact ⟨pp, β w 0, β w 1, (H w hw hs).1, hb0, by rw [← hq]; exact (H w hw hs).2.1, j, hj,
        ι.symm.injective (by simpa using ej)⟩
    have hBp : ∀ p ∈ hfin.toFinset ∪ {l}, p.Prime := fun p hp => by
      rcases Finset.mem_union.1 hp with h | h
      · exact ((hfin.mem_toFinset).1 h).1
      · rw [Finset.mem_singleton.1 h]; exact Fact.out
    have := lim _ hBp {A | mT A = 0} (isClosed_eq continuous_mT₂ continuous_const) (fun x hx => by
      obtain ⟨w, v, φ, hw, hs, hB, hφ, rfl, hq, hqP⟩ := hx
      have hl : (l : Zb) ∉ v.P := hB l (by simp)
      have F := frob w v φ hw hs hl hφ
      have hz : β w 0 + β w 1 = 0 := by
        by_contra h0
        exact hB (qw w) (Finset.mem_union_left _ ((hfin.mem_toFinset).2
          ⟨hq, w, v, φ, hw, hs, hl, hφ, rfl, h0⟩)) hqP
      show mT (f φ⁻¹) = 0
      rw [F.1, ← map_add, hz, map_zero]) 1 (one_mem _)
    have e1 : f 1 = 1 := by simp only [f, hom.one]; rfl
    have hN : (n : Ql l) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have e2 : mT (f 1) = 0 := this
    rw [e1, mT, Matrix.trace_one, Fintype.card_fin, mul_div_assoc, div_self hN] at e2
    simp at e2
  have hss : HasStableComplements ρ := fun p hp => by
    obtain ⟨V, h1, h2⟩ := hS p fun g hg v hv => hp ⟨g, hg⟩ v hv
    exact ⟨V, fun g x hx => h1 g g.2 x hx, h2⟩
  obtain ⟨m, r₁, ee, hnm, hss₁, htd, hint⟩ := rm' (Ql l) (Gal k) n ρ t d hn hss (fun g => hid g g.2) g0
  obtain ⟨A, B, hAB, hB, hA⟩ := summand (by omega : 0 < m) ρ r₁ ee hint
  have hr₁ : ∀ g, (r₁ g).val = A * f g * B := fun g => by
    show _ = A * (ρ g).val * B
    rw [hA, Matrix.mul_assoc, hAB, Matrix.mul_one]
  let Rw : Rep 2 (Ql l) := fun g => if h : g ∈ Gal k then r₁ ⟨g, h⟩ else 1
  have hRw : ∀ g (h : g ∈ Gal k), Rw g = r₁ ⟨g, h⟩ := fun g h => dif_pos h
  have hrep : AutomorphicRepresentationsGL.IsRepQ (Gal k) Rw := ⟨fun a ha b hb => by
    rw [hRw _ (mul_mem ha hb), hRw a ha, hRw b hb, ← map_mul]; rfl, by
    have c : Continuous fun Y : Matrix (Fin n) (Fin n) (Ql l) => A * Y * B :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    exact (c.comp_continuousOn hf).congr fun g hg => by rw [hRw g hg, hr₁]; rfl⟩
  obtain ⟨r', hr', X, hX⟩ := UnitarySimilitudeShimura.IdempotentLifting₂.lat (R := Rw) hrep
  have hSS : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) Rw := fun V hV => by
    obtain ⟨V', h1, h2⟩ := hss₁ V fun x v hv => by
      have := hV x.1 x.2 v hv
      rwa [hRw x.1 x.2] at this
    exact ⟨V', fun g hg v hv => by rw [hRw g hg]; exact h1 ⟨g, hg⟩ v hv, h2⟩
  have hv : ∀ g (hg : g ∈ Gal k), (gen r' g).val = X.val * (r₁ ⟨g, hg⟩).val * X⁻¹.val := fun g hg => by
    rw [hX g hg, hRw g hg]; rfl
  refine ⟨r', hr', UnitarySimilitudeShimura.IdempotentLifting₂.semisimple_of_iso ⟨X, hX⟩ hSS, fun g hg => ⟨?_, fun h1 => ?_⟩, fun P b hc => ?_⟩
  · rw [hv g hg, Matrix.coe_units_inv, Matrix.charpoly_units_conj, Matrix.charpoly_fin_two, (htd ⟨g, hg⟩).1, (htd ⟨g, hg⟩).2]
    exact hid g hg
  · have e1 : f g = 1 := by simp only [f, gen, h1, map_one]; rfl
    have e2 : (gen r' g).val = 1 := by
      rw [hv g hg, hr₁, e1, Matrix.mul_one, hAB, Matrix.mul_one, ← Units.val_mul, mul_inv_cancel]; rfl
    refine Units.ext (Matrix.ext fun i j => Subtype.ext ?_)
    have := congrFun (congrFun e2 i) j
    show (((r' g).val i j : Ol l) : Ql l) = (((1 : Matrix (Fin 2) (Fin 2) (Ol l)) i j : Ol l) : Ql l)
    by_cases h : i = j <;> simpa [gen, Matrix.one_apply, h] using this
  · have hl := hc.1.1
    have hl' : PadicHodge.Loc l k P r' := ⟨hl.1, hl.2.1, hl.2.2.1, fun a ha b hb => hr'.1 a (UnitarySimilitudeShimura.Cr.loc_le ha) b (UnitarySimilitudeShimura.Cr.loc_le hb),
      hr'.2.mono UnitarySimilitudeShimura.Cr.loc_le⟩
    refine UnitarySimilitudeShimura.Cr.boxOf hl' fun j hj => ?_
    refine PerfectRingCohomology.PhiModuleAlgebra.isCrystallineWithWeights_subrep (ι := B * X⁻¹.val) (l := X.val * A) ?_ (fun γ hγ => ?_) (UnitarySimilitudeShimura.Cr.crystallineWeights_at_embedding hc hj)
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, hAB, Matrix.one_mul, ← Units.val_mul, mul_inv_cancel]; rfl
    · have hg := gal_of hγ
      show (gen r (PadicHodge.res j γ)).val * (B * X⁻¹.val) = B * X⁻¹.val * (gen r' (PadicHodge.res j γ)).val
      rw [hv _ hg, ← Matrix.mul_assoc, show (gen r (PadicHodge.res j γ)).val * B = B * (r₁ ⟨_, hg⟩).val from hB ⟨_, hg⟩]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc X⁻¹.val X.val, show X⁻¹.val * X.val = 1 by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one], Matrix.one_mul]

end HilbertGaloisRepresentation
