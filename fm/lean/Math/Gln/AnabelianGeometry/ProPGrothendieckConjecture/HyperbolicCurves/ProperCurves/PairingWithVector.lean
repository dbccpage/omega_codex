import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.EigenspaceDimension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Transfer.SumOfConjugates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Pointwise
def pairingWithVector {K : Type} [Field K] {h : ℕ} (v : Ix h → K) : (Ix h → K) →ₗ[K] K where
  toFun := sy v
  map_add' a b := by simp only [sy, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  map_smul' a b := by simp only [sy, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
theorem finrank_ker_pairingWithVector {K : Type} [Field K] {h : ℕ} (v : Ix h → K) : (v = 0 → Module.finrank K (pairingWithVector v).ker = h + h) ∧ (v ≠ 0 → Module.finrank K (pairingWithVector v).ker + 1 = h + h) := by
  classical
  refine ⟨?_, fun n => ?_⟩
  · rintro rfl
    rw [show pairingWithVector (0 : Ix h → K) = 0 from LinearMap.ext fun w => by simp [pairingWithVector, sy], LinearMap.ker_zero, finrank_top]
    simp
  · rw [Module.Dual.finrank_ker_add_one_of_ne_zero fun e => n (funext fun i => ?_)]
    · simp
    · have := LinearMap.congr_fun e (Pi.single i.swap 1)
      rcases i with i | i <;> simpa [pairingWithVector, sy, Pi.single_apply] using this
theorem finrank_kernel_and_image_of_character (ga : GaloisActionAndLayers) (we : WeightsZeroAndOne₂) {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    {A : Cu X Q} (tg : A.IsProPGroupOfCurve₂) (nc : ∀ V, ¬ A.IsCuspPlace V) (O : OpenSubgroup Q) {h : ℕ} (mc : ∃ L : IntermediateField (Qb p) X.Ω, L = A.LayerFunctionSet O.toSubgroup ∧ IsFunctionFieldOfGenus (Qb p) L h) {x : Ix h → Q}
    {ζ : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ζ 0) {M : ℕ} (hM : ∀ u ∈ O.toSubgroup, ζ u ^ p ^ M = 1) (Z : Submodule ℂ_[p] (Ix h → ℂ_[p]))
    (hZ : ∀ w, (∃ c, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ζ c ∧ c ∘ x = w) ↔ w ∈ Z) (un : ∀ c c', NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ζ c → NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ζ c' → c ∘ x = c' ∘ x → Set.EqOn c c' O) :
    ∃ d, d + Module.finrank ℂ_[p] (A.KernelCocycleValues O.toSubgroup x ζ) = Module.finrank ℂ_[p] Z ∧ ((∀ u ∈ O, ζ u = 1) → d = h) ∧ ((∃ u ∈ O, ζ u ≠ 1) → d + 1 = h) := by
  choose ec E1 E2 using fun w : Z => (hZ w).2 w.2
  have E := fun w => And.intro (E1 w) (E2 w)
  have mz : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ζ c → c ∘ x ∈ Z := fun c zc => (hZ _).1 ⟨c, zc, rfl⟩
  have C := fun N => (co_holds p X hp _ _ _ Q _ A.mp N).2
  have ij : Function.Injective (algebraMap (Qb p) ℂ_[p]) := RingHom.injective _
  have := NeZero.mk (prime_pow_ne_zero₂ (p := p) M)
  have : ∀ u, ∃ c : Qb p, u ∈ O → algebraMap _ ℂ_[p] c = ζ u := fun u => by
    by_cases hu : u ∈ O
    · obtain ⟨i, -, k⟩ := ((X.ep M).1.map_of_injective ij).eq_pow_of_pow_eq_one (hM u hu)
      exact ⟨_ ^ i, fun _ => (map_pow _ _ _).trans k⟩
    · exact ⟨0, fun h => (hu h).elim⟩
  choose η hη using this
  have ηm : ∀ a ∈ O, ∀ b ∈ O, η (a * b) = η a * η b := fun a ha b hb => ij (by rw [map_mul, hη _ ha, hη _ hb, hη _ (mul_mem ha hb), (z.2.2.2 a ha b hb).1])
  have ηM : ∀ u ∈ O, η u ^ p ^ M = 1 := fun u hu => ij (by rw [map_pow, hη _ hu, hM u hu, map_one])
  obtain ⟨N, hN⟩ := d1_ker O z hM
  have ηN : ∀ u ∈ N, η u = 1 := fun u hu => ij (by rw [hη _ (hN u hu).1, (hN u hu).2, map_one])
  have := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  have : N.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨ι, _, _, q, σ, hq, σ1, hσ⟩ := exists_transversal_perm_action O.toSubgroup N.toSubgroup inferInstance
  choose s sJ sq using fun i => (ga p X hp _ A tg).1 (q i)
  obtain rfl : q = fun i => A.π (s i) := funext fun i => (sq i).symm
  have hs : ∀ i, s i ∈ A.LayerAutomorphismSet O.toSubgroup := fun i => ⟨sJ i, hq i⟩
  obtain ⟨Y, y1, Y0⟩ := exists_resolvent_ne_zero₃ hs hσ hp σ1 (η := η) fun u hu o => by simpa [o, zero_pow (prime_pow_ne_zero₂ _)] using ηM u hu
  obtain ⟨d, G, li, hG, dm⟩ := exists_basis_eigenforms_dim_eq_genus_or_pred hp nc O mc (ηN 1 (one_mem _)) ηM Y0 fun γ => resolvent_eigenvector hs hσ ηm ηN y1
  have gG := fun j => (hG (G j)).2 (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨m', n', e0, l, H, -, w1, w2, w3, w4⟩ := we p X hp _ A tg N
  have gH := fun j => (w1 (H j)).2 (Submodule.subset_span ⟨j, rfl⟩)
  have rs : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ζ c → NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 c ∧ A.bz 1 c = A.bz ζ c := fun c h => by
    have := d1_mono (ψ' := 1) (fun u hu => (hN u hu).1) h fun u hu => (hN u hu).2.symm
    exact ⟨this, (C N.toOpenSubgroup 1 c this).1 ζ c (fun u hu => (hN u hu).2.symm) fun _ _ => rfl⟩
  have uq : ∀ w c, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ζ c → c ∘ x = w.1 → A.bz ζ (ec w) = A.bz ζ c := fun w c h e =>
    ((C O ζ c h).1 _ _ (fun _ _ => rfl) (un c _ h (E w).1 (e.trans (E w).2.symm))).symm
  have lin : ∀ (u : ℂ_[p]) α β, A.bz ζ (ec (u • α + β)) = u • A.bz ζ (ec α) + A.bz ζ (ec β) := fun u α β => by
    rw [← (C O ζ _ (E α).1).2.1 u _ (E β).1]
    refine uq _ _ (d1_lin u (E α).1 (E β).1) ?_
    rw [Pi.add_comp, Pi.smul_comp, (E α).2, (E β).2]
    rfl
  have b0 : A.bz ζ (ec 0) = 0 := by simpa using lin 1 0 0
  let Φ : Z →ₗ[ℂ_[p]] (A.P → ℂ_[p]) :=
    { toFun := fun α => A.bz ζ (ec α)
      map_add' := fun α β => by simpa using lin 1 α β
      map_smul' := fun u α => by simpa [b0] using lin u α 0 }
  have cd : (Fintype.card ι : ℂ_[p]) ≠ 0 := by simp
  have pj : ∀ f, cwR A f → ∀ W : A.P, ∑ i, ζ (A.π (s i)) * X.ev (cwT (sJ i) W) f = X.ev W (∑ i, X.c (η (A.π (s i))) * s i f) := fun f h W => by
    rw [eval_sum_const_mul W.2.1 _ fun i => (simplePolesAtCusps_apply (sJ i) h).1 W]
    simp only [eval_translate_place _ W h, PadicComplex.coe_eq, map_sum, map_mul, hη _ (hq _)]
  have rg : LinearMap.range Φ = Submodule.span ℂ_[p] (Set.range fun j (V : A.P) => (X.ev V (G j) : ℂ_[p])) := by
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨w, rfl⟩
      obtain ⟨c, hc⟩ : ∃ c, c = ec w := ⟨_, rfl⟩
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
        change A.bz ζ (ec w) W = _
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
      refine ⟨(Fintype.card ι : ℂ_[p])⁻¹ • ⟨c ∘ x, mz c zc⟩, funext fun W => ?_⟩
      rw [map_smul]
      change _ * A.bz ζ _ W = _
      rw [uq _ c zc rfl, ← (rs c zc).2, bz_eq_sum_of_eq_sum_conj hp N sJ _ s3 hc]
      simp only [k1, pj _ (gG j).2, (gG j).1 _ (hs _)]
      rw [place_ev_sum W.2.1 _ _ fun _ _ => (gG j).2.1 W]
      simp only [PadicComplex.coe_eq, map_sum]
      simp [cd]
  have f := Φ.finrank_range_add_finrank_ker
  rw [rg, finrank_span_eq_card (linearIndependent_ev_of_linearIndependent hp li fun j => (gG j).2.1), Fintype.card_fin] at f
  have fj : A.KernelCocycleValues O.toSubgroup x ζ = Φ.ker.map (Submodule.subtype _) := by
    refine .trans (congrArg (Submodule.span ℂ_[p]) (Set.ext fun w => ⟨?_, ?_⟩)) (Submodule.span_eq _)
    · rintro ⟨c, zc, rfl, e⟩
      exact ⟨⟨_, mz c zc⟩, (uq _ c zc rfl).trans e, rfl⟩
    · rintro ⟨w, e, rfl⟩
      exact ⟨_, (E w).1, (E w).2, e⟩
  rw [fj, Submodule.finrank_map_subtype_eq]
  refine ⟨d, f, fun o => dm.1 fun u hu => ij (by rw [hη _ hu, map_one, o u hu]), fun ⟨u, hu, n⟩ => ?_⟩
  obtain ⟨γ, m, rfl⟩ := (ga p X hp _ A tg).1 u
  exact dm.2 ⟨γ, ⟨m, hu⟩, fun k => n (by rw [← hη _ hu, k, map_one])⟩
theorem kernelValuesFinrank_of (hB : ProPGrothendieck.HyperbolicCurves.CharacterDiscOfFreeGroup ∧ ProPGrothendieck.HyperbolicCurves.ProperRingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.ProperSmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.AnalyticAlgebraDomainProperties ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers ∧ ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂) : ProPGrothendieck.HyperbolicCurves.KernelValuesFinrank := by
  obtain ⟨qe, -, -, -, -, -, ga, we⟩ := hB
  intro p _ Y S O h x sy' ch X A tg nc ⟨ζ, z, z0⟩ ⟨M, hM⟩
  have : O.Normal := ⟨fun u m q => (ch (MulAut.conj q) (show Continuous fun u => q * u * q⁻¹ by fun_prop) u).2 m⟩
  have mc := sy'.2.elim fun _ k => exists_layer_field_genus_of_isProPSurfaceGroup tg nc sy'.1 k.2
  have xO : ∀ i, x i ∈ O := sy'.2.elim fun y k i => k.1 i ▸ (y i).2
  obtain ⟨-, ex, un, -⟩ := (weightCriterion_sy_holds p Y O).2 h x sy'
  obtain ⟨d, f, d1, d2⟩ := finrank_kernel_and_image_of_character ga we Y.odd tg nc ⟨O, sy'.1⟩ mc (x := x) z hM (pairingWithVector (ζ ∘ x - 1)).ker (fun w => ⟨fun ⟨c, zc, e⟩ => (ex (ζ ∘ x) M (fun i => hM _ (xO i)) _).2 ⟨ζ, c, zc, rfl, e⟩,
    fun e => (((qe p Y S O h x sy' ch).2.2 ζ w z).2 e).imp fun c k => ⟨k.1, k.2.1⟩⟩) fun c c' a b => (un ζ c ζ c' a b rfl).2
  obtain ⟨k1, k2⟩ := finrank_ker_pairingWithVector (ζ ∘ x - 1)
  change d + Module.finrank _ (A.KernelCocycleValues O x ζ) = _ at f
  change Module.finrank _ (A.KernelCocycleValues O x ζ) = _
  by_cases o : ζ ∘ x - 1 = 0
  · have := d1 fun u hu => (un ζ 0 1 0 z (d1_zero _) (sub_eq_zero.1 o)).1 hu
    have := k1 o
    omega
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 o
    have := d2 ⟨_, xO i, sub_ne_zero.1 hi⟩
    have := k2 o
    omega
end ProPGrothendieck.HyperbolicCurves
