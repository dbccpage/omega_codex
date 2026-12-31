import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.LeibnizRule.EquivariantMap

namespace AbsoluteGrothendieck.TruncatedMagnusSeries.MagnusLeibnizRule

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra Filter Topology Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def truncationMatrix (R n n' : ℕ) : W0 R n → W0 R n' → ℤ_[p] := fun w w' => if w'.1 = w.1 then 1 else 0

theorem sum_truncationMatrix_mul {A : Type} [CommRing A] (φ : ℤ_[p] →+* A) {R n n' : ℕ} (h : n ≤ n')
    (g : W0 R n' → A) (w : W0 R n) :
    ∑ w', φ (truncationMatrix p R n n' w w') * g w' = g ⟨w.1, w.2.trans h⟩ := by
  classical
  rw [Finset.sum_eq_single (⟨w.1, w.2.trans h⟩ : W0 R n')]
  · simp [truncationMatrix]
  · intro b _ hb
    have : b.1 ≠ w.1 := fun e => hb (Subtype.ext e)
    simp [truncationMatrix, this]
  · simp

theorem truncationMatrix_apply_complexPadic {R n n' : ℕ} (h : n ≤ n') (u : W0 R n' → ℂ_[p]) :
    linZ p (truncationMatrix p R n n') u = fun w => u ⟨w.1, w.2.trans h⟩ := by
  funext w
  exact sum_truncationMatrix_mul p (rankOneBaseCp p).ι h u w

theorem leib_trunc (hS : SpanningStatement p) {H : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V]
    [TopologicalSpace V] (ρ : H →* MulAut V) {R : ℕ} (b : Fin R → (⊤ : Subgroup V))
    (μ : V → List (Fin R) → ℤ_[p]) (hμ : IsMagnusSeries₂ p b μ) {n n' : ℕ} (h : n ≤ n') (f f' : H → V)
    (Θ : W0 R n → W0 R n → ℂ_[p]) (Θ' : W0 R n' → W0 R n' → ℂ_[p]) (hD : Der p ρ μ n f f' Θ)
    (hD' : Der p ρ μ n' f f' Θ') (u : W0 R n' → ℂ_[p]) :
    infiniteMatrixMulVec p Θ (fun w => u ⟨w.1, w.2.trans h⟩) =
      fun w => infiniteMatrixMulVec p Θ' u ⟨w.1, w.2.trans h⟩ := by
  have hN : HoldsNearOnePair p H H (fun σ σ' => ∀ v, id (f σ' * ρ σ' v * (f' σ')⁻¹) =
      f σ * ρ σ (id v) * (f' σ)⁻¹) := by
    obtain ⟨H1, -, h1o, h1H, -⟩ := hD
    refine ⟨H1, h1o, h1H, h1H, fun σ σ' e _ v => ?_⟩
    have : σ = σ' := Subtype.ext e
    subst this
    rfl
  have := leib_trans_of p hS H V ρ R b μ hμ H V ρ R μ id n n' (truncationMatrix p R n n')
    (fun v w => (sum_truncationMatrix_mul p (RingHom.id _) h (fun w' => μ v w'.1) w).symm) f f' f f' Θ Θ' hN hD hD' u
  rw [truncationMatrix_apply_complexPadic p h, truncationMatrix_apply_complexPadic p h] at this
  exact this

theorem leib_uniq (hS : SpanningStatement p) {H : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V]
    [TopologicalSpace V] (ρ : H →* MulAut V) {R : ℕ} (b : Fin R → (⊤ : Subgroup V))
    (μ : V → List (Fin R) → ℤ_[p]) (hμ : IsMagnusSeries₂ p b μ) {n : ℕ} (f f' : H → V)
    (Θ Θ' : W0 R n → W0 R n → ℂ_[p]) (hD : Der p ρ μ n f f' Θ)
    (hD' : Der p ρ μ n f f' Θ') : Θ = Θ' := by
  classical
  funext w w'
  have := congrFun (leib_trunc p hS ρ b μ hμ le_rfl f f' Θ Θ' hD hD' (Pi.single w' 1)) w
  simpa [app_eq, Pi.single_apply] using this

theorem leib_fixed {I : Type} [Fintype I] (H H2 : Subgroup (padicInertiaSubgroup p))
    (B : padicInertiaSubgroup p → Matrix I I ℤ_[p]) (hHo : IsOpen (H2 : Set (padicInertiaSubgroup p))) (h2 : H2 ≤ H)
    (z : I → ℤ_[p]) (hz : ∀ σ ∈ H2, ∀ i, ∑ j, B σ i j * z j = z i) :
    hasSenDerivAt p H (repMatrixComplexPadic p B) (fun i => padicIntToComplexPadic p (z i)) 0 := by
  have hr : ∀ σ ∈ H2, semilinearMatrixAction p (repMatrixComplexPadic p B) σ (fun i => padicIntToComplexPadic p (z i)) =
      fun i => padicIntToComplexPadic p (z i) := by
    intro σ hσ
    funext i
    have hf : ∀ x : ℤ_[p], σ • padicIntToComplexPadic p x = padicIntToComplexPadic p x := fun x =>
      AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix (rankOneBaseCp p) σ x
    simp only [semilinearMatrixAction, tsum_fintype, hf, repMatrixComplexPadic]
    rw [← hz σ hσ i]
    simp only [map_sum, map_mul]
  refine ⟨tendsto_cofinite_zero_of_finite p _, H2, hHo, h2, fun σ hσ _ => hr σ hσ, ?_⟩
  refine (tendsto_vectorSupNorm_sub_iff p (fun σ => fun i => (cyclotomicCharCp p σ - 1)⁻¹ *
    (semilinearMatrixAction p (repMatrixComplexPadic p B) σ (fun i => padicIntToComplexPadic p (z i)) i - padicIntToComplexPadic p (z i))) 0).2
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun σ hσ => ?_))
  funext i
  have e := congrFun (hr σ hσ.1) i
  simp only [e, sub_self, mul_zero, Pi.zero_apply]

def leib_sc (I : Type) [DecidableEq I] : I → Unit → I → ℤ := fun k _ j => if k = j then 1 else 0

theorem leib_sc_bil {I : Type} [Fintype I] [DecidableEq I] (a : Unit → ℂ_[p]) (u : I → ℂ_[p]) :
    leib_bil p (leib_sc I) a u = a () • u := by
  funext k
  simp [leib_bil, leib_sc]

theorem leib_row {I : Type} [Fintype I] [DecidableEq I] (H : Subgroup (padicInertiaSubgroup p))
    (B : padicInertiaSubgroup p → Matrix I I ℤ_[p]) (Θ : I → I → ℂ_[p]) (hHo : IsOpen (H : Set (padicInertiaSubgroup p)))
    (hD : isSenDerivMatrix p H (repMatrixComplexPadic p B) Θ) (i0 : I)
    (hrow : ∀ σ ∈ H, ∀ j, padicIntToComplexPadic p (B σ i0 j) = if j = i0 then 1 else 0) (j : I) :
    Θ i0 j = 0 := by
  let T : padicInertiaSubgroup p → Unit → Unit → ℂ_[p] := fun _ _ _ => 1
  let L : Unit → I → ℤ_[p] := fun _ w => if w = i0 then 1 else 0
  have hLv : ∀ u : I → ℂ_[p], AbsoluteGrothendieck.MagnusFoxCusps.DerivativeNaturality.padicIntMatrixToComplexPadic p L *ᵥ u = fun _ => u i0 := by
    intro u
    funext _
    simp [AbsoluteGrothendieck.MagnusFoxCusps.DerivativeNaturality.padicIntMatrixToComplexPadic, Matrix.mulVec, dotProduct, L]
  have hL : ∀ σ ∈ H, ∀ (j : Unit) (i : I), ∑ i', padicIntToComplexPadic p (L j i') * repMatrixComplexPadic p B σ i' i =
      ∑ j', T σ j j' * padicIntToComplexPadic p (L j' i) := by
    intro σ hσ _ i
    simp only [L, T, repMatrixComplexPadic, Finset.univ_unique, Finset.sum_singleton, one_mul]
    rw [Finset.sum_eq_single i0]
    · rw [hrow σ hσ i]; simp
    · intro b _ hb; simp [hb]
    · simp
  have hM : ∀ σ ∈ H, ∀ (x : Unit → ℂ_[p]) (y : I → ℂ_[p]),
      infiniteMatrixMulVec p (repMatrixComplexPadic p B σ) (leib_bil p (leib_sc I) x y) =
      leib_bil p (leib_sc I) (infiniteMatrixMulVec p (T σ) x) (infiniteMatrixMulVec p (repMatrixComplexPadic p B σ) y) := by
    intro σ _ x y
    rw [leib_sc_bil, leib_sc_bil, app_smul]
    congr 1
    simp [app_eq, T]
  refine covector_eq_zero_of_vanish_on_differentiable p H (repMatrixComplexPadic p B) Θ hD (Θ i0) (fun u d hu => ?_) j
  have hd := hD.1 u d (tendsto_cofinite_zero_of_finite p u) hu
  have h1 : hasSenDerivAt p H T (fun _ => u i0) (fun _ => d i0) := by
    have := AbsoluteGrothendieck.MagnusFoxCusps.DerivativeNaturality.nat_diff (H2 := H) (V' := T) (L := L) hHo le_rfl hL hu
    rwa [hLv, hLv] at this
  have h2 := hD.1 _ _ (tendsto_cofinite_zero_of_finite p _)
    (leib_diff p H H H H T (repMatrixComplexPadic p B) (repMatrixComplexPadic p B) (leib_sc I) hHo le_rfl hM h1 hu)
  rw [leib_sc_bil, leib_sc_bil, leib_sc_bil, app_smul, ← hd, add_eq_right] at h2
  have h3 : d i0 = 0 := by
    by_contra hne
    have hu0 : u = 0 := (smul_eq_zero.1 h2).resolve_left hne
    apply hne
    rw [hd, hu0, app_zero]
    rfl
  rw [← app_eq, ← hd, h3]

theorem leib_bas_of (hS : SpanningStatement p) : BasicProperties₂ p := by
  intro H V _ _ ρ R b μ hμ
  refine ⟨fun n f f' Θ Θ' hD hD' => leib_uniq p hS ρ b μ hμ f f' Θ Θ' hD hD', ?_, ?_,
    fun f f' Θ3 Θ2 hD3 hD2 u => leib_trunc p hS ρ b μ hμ (by norm_num) f f' Θ2 Θ3 hD2 hD3 u⟩
  · intro n f f' Θ hD u
    obtain ⟨H1, B, h1o, h1H, hB, -, hBD⟩ := hD
    have hrow : ∀ σ ∈ H1, ∀ j, padicIntToComplexPadic p (B σ emptyWord j) = if j = emptyWord then 1 else 0 := by
      intro σ hσ j
      have := padicInt_coeff_eq_of_magnus_sum_eq p μ n (hS V R b μ hμ n) (B σ emptyWord) (fun j => if j = emptyWord then 1 else 0)
        (fun v => by
          rw [← hB ⟨σ, h1H hσ⟩ hσ v emptyWord]
          simp [hμ.2.1]) j
      rw [this]
      split_ifs <;> simp
    rw [app_eq]
    exact Finset.sum_eq_zero fun j _ => by
      rw [leib_row p H1 B Θ h1o hBD emptyWord hrow j, zero_mul]
  · intro n f f' Θ hD v hv
    obtain ⟨H1, B, h1o, h1H, hB, -, hBD⟩ := hD
    obtain ⟨H2, h2o, h2H, hfix⟩ := hv
    have hHo : IsOpen ((H1 ⊓ H2 : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
      rw [Subgroup.coe_inf]
      exact h1o.inter h2o
    have := leib_fixed p H1 (H1 ⊓ H2) B hHo inf_le_left (fun w => μ v w.1) (fun σ hσ i => by
      obtain ⟨hσ1, hσ2⟩ := Subgroup.mem_inf.1 hσ
      rw [← hB ⟨σ, h1H hσ1⟩ hσ1 v i, hfix ⟨σ, h1H hσ1⟩ hσ2])
    exact (hBD.1 _ _ (tendsto_cofinite_zero_of_finite p _) this).symm

end

end AbsoluteGrothendieck.TruncatedMagnusSeries.MagnusLeibnizRule
