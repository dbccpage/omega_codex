import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Transfer.EigenspaceDimension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Transfer.SumOfConjugates

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise
theorem kernelDimension_of (hP : ProPGrothendieck.HyperbolicCurves.CharactersCocyclesFromValues ∧ ProPGrothendieck.HyperbolicCurves.RingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.FX ∧ ProPGrothendieck.HyperbolicCurves.SmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.FreeLineConnected ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.RestrictionCompositionFormRules ∧ ProPGrothendieck.HyperbolicCurves.InfiniteZerosVanishing ∧ ProPGrothendieck.HyperbolicCurves.OrderOfZeroOfForms ∧ ProPGrothendieck.HyperbolicCurves.F1 ∧ ProPGrothendieck.HyperbolicCurves.F3 ∧ ProPGrothendieck.HyperbolicCurves.FZ ∧ ProPGrothendieck.HyperbolicCurves.ExistsUnramifiedContinuousMap ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers)
    (we : ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂) : ProPGrothendieck.HyperbolicCurves.KernelDimension := by
  obtain ⟨ec', -, -, -, -, -, -, co, -, -, -, -, -, -, ga⟩ := hP
  intro p _ X hp Q _ _ _ _ _ _ A O r x r1 fr g n a b y ⟨ζ, z, z0⟩ m e tg _ mc ⟨M, hM⟩ _ he
  obtain ⟨O, rfl⟩ : ∃ U : OpenSubgroup Q, U.toSubgroup = O := ⟨⟨O, fr.1⟩, rfl⟩
  dsimp only at hM he ⊢
  have E := fun w => (ec' p Q _ r x hp r1 fr).2.2.2.1 ζ w z
  have C := fun N => (co p X hp _ _ _ Q _ A.mp N).2
  have ij : Function.Injective (algebraMap (Qb p) ℂ_[p]) := RingHom.injective _
  have hM' : ∀ u ∈ O, ζ u ^ p ^ (m + M) = 1 := fun u hu => by rw [add_comm, pow_add, pow_mul, hM u hu, one_pow]
  have := NeZero.mk (prime_pow_ne_zero₂ (p := p) (m + M))
  have : ∀ u, ∃ c : Qb p, u ∈ O → algebraMap _ ℂ_[p] c = ζ u := fun u => by
    by_cases hu : u ∈ O
    · obtain ⟨i, -, k⟩ := ((X.ep (m + M)).1.map_of_injective ij).eq_pow_of_pow_eq_one (hM' u hu)
      exact ⟨_ ^ i, fun _ => (map_pow _ _ _).trans k⟩
    · exact ⟨0, fun h => (hu h).elim⟩
  choose η hη using this
  have ηm : ∀ a ∈ O, ∀ b ∈ O, η (a * b) = η a * η b := fun a ha b hb => ij (by rw [map_mul, hη _ ha, hη _ hb, hη _ (mul_mem ha hb), (z.2.2.2 a ha b hb).1])
  have ηM : ∀ u ∈ O, η u ^ p ^ (m + M) = 1 := fun u hu => ij (by rw [map_pow, hη _ hu, hM' u hu, map_one])
  obtain ⟨N, hN⟩ := d1_ker O z hM
  have ηN : ∀ u ∈ N, η u = 1 := fun u hu => ij (by rw [hη _ (hN u hu).1, (hN u hu).2, map_one])
  have := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  have : N.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨ι, _, _, q, σ, hq, σ1, hσ⟩ := exists_transversal_perm_action O.toSubgroup N.toSubgroup inferInstance
  choose s sJ sq using fun i => (ga p X hp Q A tg).1 (q i)
  obtain rfl : q = fun i => A.π (s i) := funext fun i => (sq i).symm
  have hs : ∀ i, s i ∈ A.LayerAutomorphismSet O.toSubgroup := fun i => ⟨sJ i, hq i⟩
  obtain ⟨Y, y1, Y0⟩ := exists_resolvent_ne_zero₃ hs hσ hp σ1 (η := η) fun u hu o => by simpa [o, zero_pow (prime_pow_ne_zero₂ _)] using ηM u hu
  obtain ⟨d, G, li, hG, dm⟩ := eigenspace_forms_dimension hp O mc (ηN 1 (one_mem _)) ηM (ε := fun k => p ^ M * e k) (fun k => ⟨by
    rw [add_comm, pow_add]; exact Nat.mul_lt_mul_of_pos_left (he k).1 (Nat.pos_of_ne_zero (prime_pow_ne_zero₂ M)), ij (by
    rw [pow_mul, zeta_add_pow_prime_pow, map_mul, hη _ (by_contra fun o => by simpa [z0 _ o] using (he k).2), map_pow, map_one]; exact (he k).2)⟩) Y0 fun γ => resolvent_eigenvector hs hσ ηm ηN y1
  have gG := fun j => (hG (G j)).2 (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨m', n', e0, l, H, -, w1, w2, w3, w4⟩ := we p X hp Q A tg N
  have gH := fun j => (w1 (H j)).2 (Submodule.subset_span ⟨j, rfl⟩)
  have rs : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ζ c → NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 c ∧ A.bz 1 c = A.bz ζ c := fun c h => by
    have := d1_mono (ψ' := 1) (fun u hu => (hN u hu).1) h fun u hu => (hN u hu).2.symm
    exact ⟨this, (C N.toOpenSubgroup 1 c this).1 ζ c (fun u hu => (hN u hu).2.symm) fun _ _ => rfl⟩
  have uq : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ζ c → A.bz ζ (ec O.toSubgroup x ζ (c ∘ x)) = A.bz ζ c := fun c h =>
    ((C O ζ c h).1 _ _ (fun _ _ => rfl) ((E _).2.2.2 ζ c h rfl rfl).2).symm
  have lin : ∀ (u : ℂ_[p]) α β, A.bz ζ (ec O.toSubgroup x ζ (u • α + β)) = u • A.bz ζ (ec O.toSubgroup x ζ α) + A.bz ζ (ec O.toSubgroup x ζ β) := fun u α β => by
    rw [← (C O ζ _ (E α).1).2.1 u _ (E β).1]
    refine Eq.trans ?_ (uq _ (d1_lin u (E α).1 (E β).1))
    rw [Pi.add_comp, Pi.smul_comp, (E α).2.1, (E β).2.1]
  have b0 : A.bz ζ (ec O.toSubgroup x ζ 0) = 0 := by simpa using lin 1 0 0
  let Φ : (Fin (r + 1) → ℂ_[p]) →ₗ[ℂ_[p]] (A.P → ℂ_[p]) :=
    { toFun := fun α => A.bz ζ (ec O.toSubgroup x ζ α)
      map_add' := fun α β => by simpa using lin 1 α β
      map_smul' := fun u α => by simpa [b0] using lin u α 0 }
  have cd : (Fintype.card ι : ℂ_[p]) ≠ 0 := by simp
  have pj : ∀ f, cwR A f → ∀ W : A.P, ∑ i, ζ (A.π (s i)) * X.ev (cwT (sJ i) W) f = X.ev W (∑ i, X.c (η (A.π (s i))) * s i f) := fun f h W => by
    rw [eval_sum_const_mul W.2.1 _ fun i => (simplePolesAtCusps_apply (sJ i) h).1 W]
    simp only [eval_translate_place _ W h, PadicComplex.coe_eq, map_sum, map_mul, hη _ (hq _)]
  have rg : LinearMap.range Φ = Submodule.span ℂ_[p] (Set.range fun j (V : A.P) => (X.ev V (G j) : ℂ_[p])) := by
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨w, rfl⟩
      obtain ⟨c, hc⟩ : ∃ c, c = ec O.toSubgroup x ζ w := ⟨_, rfl⟩
      have zc : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ζ c := hc ▸ (E w).1
      obtain ⟨zn, en⟩ := rs c zc
      obtain ⟨⟨a1, a2⟩, ha, -⟩ := w4 c zn
      obtain ⟨s1, s2⟩ := cocycle_sum_smul_and_form_sum (A := A) hp N.toOpenSubgroup Finset.univ a1 fun i => (w2 i).1.1
      obtain ⟨s3, s4⟩ := cocycle_sum_smul_and_form_sum (A := A) hp N.toOpenSubgroup Finset.univ a2 fun i => (w3 i).1.1
      have k1 : ∀ W, A.bz 1 c W = ∑ k, a2 k * X.ev W (H k) := fun W => by
        have := (C N.toOpenSubgroup 1 c zn).1 1 ((1 : ℂ_[p]) • ∑ i, a1 i • e0 i + ∑ i, a2 i • l i) (fun _ _ => rfl) fun u hu => by simpa using ha u hu
        rw [(C N.toOpenSubgroup 1 _ s1).2.1 _ _ s3] at this
        unfold Cu.bz at *
        rw [this, s2, s4]
        simp [(w2 _).2, (w3 _).2]
      have k2 := bz_eq_sum_of_eq_sum_conj hp N sJ (fun i => (Fintype.card ι : ℂ_[p])⁻¹ * ζ (A.π (s i))) (c := c) zn fun u hu => by
        have : ∀ i, ζ (A.π (s i)) * ζ (A.π (s i))⁻¹ = 1 := fun i => by rw [← (z.2.2.2 _ (hq i) _ (inv_mem (hq i))).1, mul_inv_cancel, z.2.2.1]
        rw [Finset.sum_congr (g := fun _ => (Fintype.card ι : ℂ_[p])⁻¹ * c u) rfl fun i _ => by
          rw [d1_conj zc (hs i).2 (hN u hu).1 (hN u hu).2, mul_assoc, ← mul_assoc (ζ _), this, one_mul]]
        simp [cd]
      have k3 : Φ w = ∑ k, ((Fintype.card ι : ℂ_[p])⁻¹ * a2 k) • fun W : A.P => (X.ev W (∑ i, X.c (η (A.π (s i))) * s i (H k)) : ℂ_[p]) := funext fun W => by
        change A.bz ζ (ec O.toSubgroup x ζ w) W = _
        rw [← hc, ← en, k2]
        simp only [k1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← pj _ (gH _).2, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
      rw [k3]
      refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
      obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((hG _).1 ⟨fun γ => resolvent_eigenvector hs hσ ηm ηN (gH k).1, ((w1 _).2
        (Submodule.sum_mem _ fun i _ => by rw [c_eq_algebraMap₂, ← Algebra.smul_def]; exact Submodule.smul_mem _ _ ((w1 _).1 (lw_map_of_mem_J (sJ i) (gH k))))).2⟩)
      refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun j => v j, funext fun W => ?_⟩
      simp only [Algebra.smul_def, ← c_eq_algebraMap₂] at hv
      rw [← hv, eval_sum_const_mul W.2.1 _ fun j => (gG j).2.1 W]
      simp only [PadicComplex.coe_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    · rintro _ ⟨j, rfl⟩
      obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((w1 (G j)).1 ⟨fun γ h => by
        simpa [ηN _ h.2] using (gG j).1 γ ⟨h.1, (hN _ h.2).1⟩, (gG j).2⟩)
      obtain ⟨s3, s4⟩ := cocycle_sum_smul_and_form_sum (A := A) hp N.toOpenSubgroup Finset.univ (fun k => v k) fun i => (w3 i).1.1
      have k1 : ∀ W, A.bz 1 (∑ k, (v k : ℂ_[p]) • l k) W = X.ev W (G j) := fun W => by
        simp only [Algebra.smul_def, ← c_eq_algebraMap₂] at hv
        rw [s4, ← hv, eval_sum_const_mul W.2.1 _ fun j => (gH j).2.1 W]
        simp only [(w3 _).2, PadicComplex.coe_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
      obtain ⟨c, zc, hc⟩ := exists_cocycle_twisted_transfer N z hN hq hσ s3
      refine ⟨(Fintype.card ι : ℂ_[p])⁻¹ • c ∘ x, funext fun W => ?_⟩
      rw [map_smul]
      change _ * A.bz ζ _ W = _
      rw [uq c zc, ← (rs c zc).2, bz_eq_sum_of_eq_sum_conj hp N sJ _ s3 hc]
      simp only [k1, pj _ (gG j).2, (gG j).1 _ (hs _)]
      rw [place_ev_sum W.2.1 _ _ fun _ _ => (gG j).2.1 W]
      simp only [PadicComplex.coe_eq, map_sum]
      simp [cd]
  have f := Φ.finrank_range_add_finrank_ker
  rw [rg, finrank_span_eq_card (linearIndependent_ev_of_linearIndependent hp li fun j => (gG j).2.1), Module.finrank_fin_fun, Fintype.card_fin] at f
  replace f := f.trans (isFreeProPOn_rank_unique fr mc.1.1)
  rw [show A.Fi O.toSubgroup x ζ = LinearMap.ker Φ from Submodule.span_eq Φ.ker]
  rw [← Finset.mul_sum, add_comm m, pow_add, mul_assoc, mul_assoc, ← mul_add, mul_right_inj' (prime_pow_ne_zero₂ M)] at dm
  have := congrArg (p ^ m * ·) f
  simp only [mul_add] at this dm
  omega
end ProPGrothendieck.HyperbolicCurves
