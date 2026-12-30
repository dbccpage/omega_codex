import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.PositiveSemidefiniteForms
import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.RankInduction.DeepChamber
import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Holes
set_option autoImplicit false
open Filter Topology MonoidAlgebra
open scoped Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity
open ChamberAlternants N.BasedRingsWithPoints.PointedBasedRing
variable {n : ℕ}
theorem E.deepChamber_antitone {σ : CoordinatePermutations n} {g g' : ℤ} (h : g ≤ g') : DeepChamber σ g' ⊆ DeepChamber σ g := fun _ p i j o => le_trans (by omega) (p i j o)
theorem basedRingFarCase_holds : BasedRingFarCase := fun n D L R h => by
  choose g hg using h
  have sa : ∀ i j : Fin n, i < j → rho n j + 1 ≤ rho n i := fun i j o => by simp only [rho, Fin.val_rev]; omega
  have ch : ∀ (w : CoordinatePermutations n) (κ : WeightLattice n) (g : ℤ), ∀ᶠ m : ℕ in atTop, (m • rho n) ∘ w.symm + κ ∈ DeepChamber w g := fun w κ g =>
    (eventually_all.2 fun p : Fin n × Fin n => tendsto_natCast_atTop_atTop.eventually_ge_atTop (κ (w p.2) + g - κ (w p.1))).mono fun m o i j q => by
      have := o (i, j); have := mul_le_mul_of_nonneg_left (sa i j q) (Nat.cast_nonneg m); simp at *; linarith
  have nj : ∀ (w : CoordinatePermutations n) (κ : WeightLattice n), Tendsto (fun m : ℕ => R.N1 (L.J ((m • rho n) ∘ w.symm + κ)) (L.J ((m • rho n) ∘ w.symm + κ))) atTop (𝓝 0) := fun w κ =>
    tendsto_order.2 ⟨fun e p => .of_forall fun _ => p.trans_le (R.pN.2 _), fun e p => let ⟨k, F⟩ := R.far (half_pos p)
      ((ch w κ k).and (ch w κ (g w))).mono fun _ q => (F.N (hg w q.2) q.1).trans_lt (half_lt_self p)⟩
  have id1 : ∀ x : WeightLattice n, x ∘ (1 : CoordinatePermutations n).symm + 0 = x := fun x => add_zero x
  have int : ∀ w κ, R.u w κ ∈ Set.range ((↑) : ℤ → ℝ) := fun w κ => by
    have t1 : Tendsto (fun m : ℕ => R.N1 (L.J ((m • rho n) ∘ w.1.symm + κ)) (L.J (m • rho n))) atTop (𝓝 0) :=
      squeeze_zero_norm (fun m => by rw [id1]; exact (le_mul_of_one_le_left (abs_nonneg _) one_le_two).trans (R.pN.am _ _)) (add_zero (0 : ℝ) ▸ (nj w κ).add (nj 1 0))
    have t2 : Tendsto (fun m : ℕ => ∑ v : L.W, R.u v ((m • rho n) ∘ w.1.symm + κ - (m • rho n) ∘ v.1.symm)) atTop (𝓝 (∑ v, if v = w then R.u w κ else 0)) := tendsto_finsetSum _ fun v _ => by
      split_ifs with e
      · simp [e]
      · refine (R.u0 v).comp (Nat.cofinite_eq_atTop ▸ Function.Injective.tendsto_cofinite fun a b q => by_contra fun o => e (Subtype.ext (Equiv.symm_bijective.1 (Equiv.ext fun i => ?_))))
        have := congrFun q i; simp at this
        exact StrictAnti.injective (f := rho n) sa (mul_left_cancel₀ (sub_ne_zero.2 (Nat.cast_injective (R := ℤ).ne o)) (by linarith))
    refine Int.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto (by simpa using t1.add t2) (((ch w κ (g w)).and (ch 1 0 (g 1))).mono fun m q => ⟨D.ip (L.J ((m • rho n) ∘ w.1.symm + κ)) (L.J (m • rho n)), ?_⟩)
    have := R.N1_eq (L.J ((m • rho n) ∘ w.1.symm + κ)) (L.J (m • rho n))
    rw [Br.Lat.pJ (hg _ q.1), Br.Lat.pJ (hg _ (id1 _ ▸ q.2)), R.G_eq, R.gram] at this
    simpa using (eq_sub_iff_add_eq.1 this).symm
  choose k hk using int
  obtain ⟨g', F⟩ := R.far (half_pos one_pos)
  obtain ⟨M, hM⟩ := (Set.finite_range g).bddAbove
  refine ⟨max g' M, fun σ a m => ?_⟩
  have b := hg σ (E.deepChamber_antitone ((hM ⟨σ, rfl⟩).trans (le_max_right _ _)) m)
  have := F σ a (E.deepChamber_antitone (le_max_left _ _) m) a (E.deepChamber_antitone (le_max_left _ _) m)
  refine ⟨L.J a, Br.Lat.pJ b, ?_⟩
  rw [map_mul, L.gn.2.1, Br.Lat.pJ b, Br.Lat.inner_blockElement_self b, R.gram]
  rw [if_pos rfl, R.G_eq, R.gram] at this
  simp only [← hk, ← Int.cast_sum] at this ⊢
  have : |(∑ w : L.W, k w (a - a ∘ w.1.symm)) - 1| < 1 := by exact_mod_cast this.trans_lt (half_lt_self one_pos)
  rw [sub_eq_zero.1 (Int.abs_lt_one_iff.1 this)]
theorem core_of (lat : BasedRingLatticeStatement) (de : BasedRingDensityStatement) (om : BasedRingOmegaStatement) (rh : BasedRingRhoStatement) (lp : BasedRingSecondStatement) (wa : BasedRingWallCase) (fi : BasedRingFinitenessStatement) : BasedRingMainStatement := fun n D Φ gn hyp => by
  obtain ⟨L⟩ := lat n _ Φ gn
  have δ := de n _ L
  have ω := om n D L δ
  obtain ⟨R⟩ := rh n D L δ
  have b1 : L.Big 1 := fun r g => (deep0.all (L.val.and (deep_chamber n g)) (Fintype.piFinset fun _ => Finset.Icc (-r : ℤ) r)).exists.imp fun z p a m => by
    have := p (a - z) (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (m i)))
    rw [add_sub_cancel] at this; exact ⟨⟨_, .inl this.1⟩, this.2⟩
  have bg : ∀ σ, L.Big σ := fun σ => by
    cases n with
    | zero => exact Subsingleton.elim 1 σ ▸ b1
    | succ n => exact Submonoid.induction_of_closure_eq_top_right (Equiv.Perm.mclosure_swap_castSucc_succ n) σ b1 fun σ _ ⟨i, e⟩ q => e ▸ let ⟨g, t⟩ := lp _ D L R ω σ q; wa _ D L R ω σ g t _ _ (by simp)
  obtain ⟨g, hg⟩ := basedRingFarCase_holds n D L R fun σ => lp _ D L R ω σ (bg σ)
  have la : ∀ r, R.ρ (L.Ψ (r * D.s r)) = D.ip r r ↔ R.N1 r r ≤ 0 := fun r => by
    have := R.pN.2 r; rw [R.N1_eq', ← D.basedInner_eq_trace] at this ⊢; exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  refine fi n D L R (hole n _ g hg fun a i ⟨r, p, q⟩ h => ?_) (hyp.imp_right fun h => (injective_iff_map_eq_zero _).2 fun r z => by_contra fun o => ?_)
  · choose! t t1 t2 using h
    refine ⟨D.x * r - ∑ k ∈ Finset.univ.erase i, t k, ?_, (la _).2 ?_⟩
    · rw [map_sub, map_mul, p, L.jx, map_sum, Finset.sum_congr rfl fun k m => t1 k (Finset.ne_of_mem_erase m), ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_right]
    · have := R.pN.sum (s := Finset.univ.erase i) fun k m => (la _).1 (t2 k (Finset.ne_of_mem_erase m))
      have := mul_le_mul_of_nonneg_left ((la _).1 q) (sq_nonneg (n : ℝ))
      linarith [R.pN.sub (D.x * r) (∑ k ∈ Finset.univ.erase i, t k), R.N1_x r]
  · obtain ⟨Φ', a, b⟩ := h r o
    obtain ⟨w, e⟩ := L.all Φ' a
    exact b (by rw [e, z, map_zero])
end UnramifiedPlaces.BasedRingRigidity
