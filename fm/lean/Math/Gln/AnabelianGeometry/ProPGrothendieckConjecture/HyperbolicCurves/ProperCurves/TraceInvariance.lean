import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.FiniteOrderCharacter

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} {A : Cu X Y.Q} {O : Subgroup Y.Q} {N : OpenNormalSubgroup Y.Q} {ψ : Y.Q → ℂ_[p]} {d d' h : ℕ} {b : Fin d → Y.Q → ℂ_[p]} {f : Fin d' → Y.Q → ℂ_[p]}
  {x : Ix h → Y.Q} {κ : MulAut Y.Q}
variable (A O N ψ f) in
def P4F : Prop := (∀ j, NodalCurveWithGroup.IsCharacterCocyclePair O ψ (f j) ∧ A.bz ψ (f j) = 0) ∧ P4I N.toSubgroup f ∧ ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → A.bz ψ c = 0 → ∃ v : Fin d' → ℂ_[p], ∀ u ∈ N, c u = ∑ j, v j * f j u
variable (A O ψ κ) in
def P4K : Prop := Continuous κ ∧ ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → P4C O κ c ∧ (A.bz ψ c = 0 → NodalCurveWithGroup.IsCharacterCocyclePair O ψ (lg κ c) ∧ A.bz ψ (lg κ c) = 0)
theorem exists_relationMatrix_of_forall_eq_sum {N : Subgroup Y.Q} {ι J : Type} [Fintype ι] {b : ι → Y.Q → ℂ_[p]} {g : J → Y.Q → ℂ_[p]} (h : ∀ j, ∃ v : ι → ℂ_[p], ∀ u ∈ N, g j u = ∑ i, v i * b i u) : ∃ C, P4R N b g C :=
  let ⟨C, k⟩ := Classical.skolem.1 h; ⟨C, fun u hu => funext fun j => k j u hu⟩
variable (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) (hN : ∀ u ∈ N, u ∈ O ∧ ψ u = 1) (B : P4B O N ψ b) {W : Submodule ℂ_[p] (Fin d → ℂ_[p])} (hW : ∀ v, v ∈ W ↔ A.bz 1 (fun u => ∑ j, v j * b j u) = 0)
include z hN B hW
theorem p4_F : ∃ f : Fin (Module.finrank ℂ_[p] W) → Y.Q → ℂ_[p], P4F A O N ψ f := by
  let β := Module.finBasis ℂ_[p] W
  have k : ∀ (v : _ → ℂ_[p]) u, ∑ j, v j * ∑ i, (β j).1 i * b i u = ∑ i, (∑ j, v j • β j).1 i * b i u := fun v u => by
    simp only [Submodule.coe_sum, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm)
  obtain ⟨u, hu, d0⟩ := B.2.1
  refine ⟨fun j u => ∑ i, (β j).1 i * b i u, fun j => ⟨e1_sum z B.1 _, (p4_gm A hN (e1_sum z B.1 _) fun _ _ => rfl).trans ((hW _).1 (β j).2)⟩, p4_I fun v hv => funext
    (Fintype.linearIndependent_iff.1 β.linearIndependent v (Subtype.ext (Matrix.eq_zero_of_vecMul_eq_zero d0 (funext fun j => (k v _).symm.trans (hv _ (hu j)))))), fun c hc c0 => ?_⟩
  obtain ⟨a, ha⟩ := B.2.2 c hc
  exact ⟨β.repr ⟨a, (hW a).2 ((p4_gm A hN hc ha).symm.trans c0)⟩, fun u hu => by rw [k, β.sum_repr, ha u hu]⟩
variable (ch : SubgroupLayerCondition N.toSubgroup)
include ch
theorem p4_st (K : P4K A O ψ κ) (k : E1k O ψ κ) {M L} (r : P4R N.toSubgroup b (fun j => b j ∘ κ) M) (s : P4S M) (l : P4R N.toSubgroup b (fun j => lg κ (b j)) L) :
    ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → A.bz ψ c = 0 → A.bz ψ (c ∘ κ) = 0 := fun c hc c0 => by
  have m := ch κ K.1
  have cv : ∀ j, P4C N.toSubgroup κ (b j) := fun j u hu => (K.2 _ (B.1 j)).1 u (hN u hu).1
  obtain ⟨v, hv⟩ := B.2.2 c hc
  refine (p4_gm A hN (e1_comp hc k) fun u hu => ?_).trans ((hW _).1 (p4_keep Y.odd s (p4_L B.2.1 m cv r l) W (fun v hv => ?_) v ((hW v).2 ((p4_gm A hN hc hv).symm.trans c0))))
  · exact (hv _ ((m u).2 hu)).trans ((congrArg (v ⬝ᵥ ·) (r u hu)).trans (Matrix.dotProduct_mulVec _ _ _))
  · have s := e1_sum z B.1 v
    obtain ⟨a, e⟩ := (K.2 _ s).2 ((p4_gm A hN s fun _ _ => rfl).trans ((hW v).1 hv))
    refine (hW _).2 ((p4_gm A hN a fun u hu => ?_).symm.trans e)
    exact (congrFun (relationMatrix_log (g := fun _ : Unit => fun u => ∑ j, v j * b j u) (C := .of fun _ => v) m cv (fun _ _ => rfl) u hu) ()).trans
      ((congrArg (v ⬝ᵥ ·) (l u hu)).trans (Matrix.dotProduct_mulVec _ _ _))
theorem p4_net (F : P4F A O N ψ f) {T : Type} {𝓕 : Filter T} {k : T → MulAut Y.Q} {L : T → _} {L' : T → _} (hk : ∀ᶠ e in 𝓕, P4K A O ψ (k e) ∧ E1k O ψ (k e) ∧
      P4R N.toSubgroup b (fun j => lg (k e) (b j)) (L e) ∧ P4R N.toSubgroup f (fun j => lg (k e) (f j)) (L' e)) (t : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → ∀ u ∈ O, Tendsto (fun e => c (k e u)) 𝓕 (𝓝 (c u))) :
    ∀ᶠ e in 𝓕, (∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → A.bz ψ c = 0 → A.bz ψ (c ∘ k e) = 0) ∧ (∃ M, P4R N.toSubgroup b (fun j => b j ∘ k e) M ∧ ‖(L e).trace‖ ≤ (p : ℝ)⁻¹ ∧ exp (L e).trace = M.det) ∧
      ∃ M, P4R N.toSubgroup f (fun j => f j ∘ k e) M ∧ ‖(L' e).trace‖ ≤ (p : ℝ)⁻¹ ∧ exp (L' e).trace = M.det := by
  have h1 := p4_near B.2.1 (hk.mono fun e a => exists_relationMatrix_of_forall_eq_sum fun j => B.2.2 _ (e1_comp (B.1 j) a.2.1)) fun j u hu => t _ (B.1 j) u (hN u hu).1
  have h2 := (hk.and h1).mono fun e ⟨a, M, r, s, _⟩ => p4_st z hN B hW ch a.1 a.2.1 r s a.2.2.1
  have h3 := p4_near F.2.1 ((hk.and h2).mono fun e a => exists_relationMatrix_of_forall_eq_sum fun j => F.2.2 _ (e1_comp (F.1 j).1 a.1.2.1) (a.2 _ (F.1 j).1 (F.1 j).2)) fun j u hu => t _ (F.1 j).1 u (hN u hu).1
  filter_upwards [hk, h1, h2, h3] with e a ⟨M, r, _, s⟩ c ⟨M', r', _, s'⟩
  exact ⟨c, ⟨M, r, p4_det Y.odd s (p4_L B.2.1 (ch _ a.1.1) (fun j u hu => (a.1.2 _ (B.1 j)).1 u (hN u hu).1) r a.2.2.1)⟩,
    M', r', p4_det Y.odd s' (p4_L F.2.1 (ch _ a.1.1) (fun j u hu => (a.1.2 _ (F.1 j).1).1 u (hN u hu).1) r' a.2.2.2)⟩
omit z hN B hW ch in
theorem relationMatrix_linearCombination_log {N : Subgroup Y.Q} {ι : Type} [Fintype ι] {b : ι → Y.Q → ℂ_[p]} {𝒦 : Subgroup (MulAut Y.Q)} {L : 𝒦 → Matrix ι ι ℂ_[p]} (l : ∀ κ : 𝒦, P4R N b (fun j => lg κ.1 (b j)) (L κ)) (θ : 𝒦 →₀ ℂ_[p]) :
    P4R N b (fun j => lw (θ.mapDomain Subtype.val) (b j)) (Finsupp.linearCombination ℂ_[p] L θ) := fun u hu => by
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Matrix.sum_mulVec]
  funext j
  beta_reduce
  rw [lw, Finsupp.sum_mapDomain_index_inj Subtype.val_injective, Finsupp.sum, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun κ _ => by rw [Matrix.smul_mulVec, ← l κ u hu]; rfl
omit z hN B hW ch in
theorem p4_V (sy : Y.IsSurfaceSystemOf O x) (cO : SubgroupLayerCondition O) {y : Ix h → Y.Q → ℂ_[p]} (hy : ∀ i, NodalCurveWithGroup.IsCharacterCocyclePair O 1 (y i) ∧ y i ∘ x = Pi.single i 1 ∧ ∀ u ∈ O, ‖y i u‖ ≤ 1)
    {𝒦 : Subgroup (MulAut Y.Q)} (hK : ∀ κ : 𝒦, P4K A O ψ κ ∧ ActsTriviallyOnFrattiniQuotient p O κ.1 ∧ ∀ i, P4C O κ.1 (y i)) : ∃ V : 𝒦 → Matrix (Ix h) (Ix h) ℂ_[p],
    (∀ θ : 𝒦 →₀ ℂ_[p], Finsupp.linearCombination ℂ_[p] V θ = 0 → ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → ∀ u ∈ O, lw (θ.mapDomain Subtype.val) l u = 0) ∧
    ∀ n, ∃ T : Module.End ℂ_[p] _, (∀ κ, V (n * κ * n⁻¹) = T (V κ)) ∧ ∀ k v, (T ^ p ^ k) v = v → T v = v := by
  have xm : ∀ i, x i ∈ O := fun i => let ⟨y, e, _⟩ := sy.2; e i ▸ (y i).2
  have y1 : (Matrix.of fun j k => y j (x k)) = 1 := Matrix.ext fun j k => (congrFun (hy j).2.1 k).trans (by rw [Pi.single_apply, Matrix.one_apply]; simp only [eq_comm])
  have iy : P4I O y := ⟨x, xm, by simp [y1]⟩
  have ry : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → ∀ u ∈ O, l u = ∑ i, l (x i) * y i u := fun l hl => (((weightCriterion_sy_holds p Y O).2 h x sy).2.2.1 _ _ _ _ hl (e1_sum (d1_zero O) (fun i => (hy i).1) _) rfl).2
    (funext fun k => by simp [show ∀ i, y i (x k) = _ from fun i => congrFun (hy i).2.1 k, Pi.single_apply, -Fintype.sum_sum_type])
  have rk : ∀ κ : MulAut Y.Q, Continuous κ → P4R O y (fun j => y j ∘ κ) (.of fun j k => y j (κ (x k))) := fun κ k u hu => funext fun j => ry _ (cocycle_comp_continuous_mulAut k cO (hy j).1) u hu
  choose V hV using fun κ : 𝒦 => p4_ex iy (hK κ).2.2 (.of_forall fun n => ⟨_, rk _ (continuous_mulAut_pow₉ (hK κ).1.1 _)⟩)
  refine ⟨V, fun θ e l hl u hu => ?_, fun n => ?_⟩
  · have := congrArg ((fun i => l (x i)) ⬝ᵥ ·) (relationMatrix_linearCombination_log hV θ u hu)
    simp only [e, Matrix.zero_mulVec, dotProduct_zero] at this
    rw [← this]
    simp only [lw, Finsupp.sum_mapDomain_index_inj Subtype.val_injective]
    simp only [Finsupp.sum, dotProduct, Finset.sum_apply, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [show lg κ.1 l u = ∑ i, l (x i) * lg κ.1 (y i) u from congrFun (relationMatrix_log (g := fun _ : Unit => l) (C := .of fun _ i => l (x i)) (hK κ).2.1.2.1 (hK κ).2.2
      (fun u hu => funext fun _ => ry l hl u hu) u hu) (), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨M, hM⟩ : ∃ M, M = Matrix.of fun j k => y j (n.1 (x k)) := ⟨_, rfl⟩
  have rn := hM ▸ rk _ (hK n).1.1
  have un := p4_unit iy (hK n).2.1.2.1 rn
  have sm : P4S M := fun j k => by
    obtain ⟨v, hv, e⟩ := (hK n).2.1.2.2 _ (xm k)
    rw [hM, ← y1, Matrix.sub_apply, Matrix.of_apply, Matrix.of_apply, e _ (hy j).1, add_sub_cancel_left, norm_mul, ← map_natCast (zC p), e1_iso.norm_map_of_map_zero (map_zero _), PadicInt.norm_p]
    exact mul_le_of_le_one_right (by positivity) ((hy j).2.2 v hv)
  refine ⟨LinearMap.mulLeftRight ℂ_[p] (M, M⁻¹), fun κ => logMatrix_conj_eq iy (hK κ).2.1.2.1 (hK n).2.1.2.1 (hK κ).2.2 rn (hV κ) (hV (n * κ * n⁻¹)), fun k v e => ?_⟩
  have : ∀ q v, (LinearMap.mulLeftRight ℂ_[p] (M, M⁻¹) ^ q) v * M ^ q = M ^ q * v := fun q => by
    induction q with
    | zero => simp
    | succ q ih => exact fun v => by rw [pow_succ, Module.End.mul_apply, pow_succ, ← mul_assoc, ih, LinearMap.mulLeftRight_apply, mul_assoc, Matrix.nonsing_inv_mul_cancel_right _ _ un, mul_assoc]
  have := this (p ^ k) v
  rw [e] at this
  rw [LinearMap.mulLeftRight_apply, ← (p4_cm' Y.odd sm (prime_pow_ne_zero₂ k) this).eq, Matrix.mul_nonsing_inv_cancel_right _ _ un]
theorem p4_inv (F : P4F A O N ψ f) (sy : Y.IsSurfaceSystemOf O x) (cO : SubgroupLayerCondition O) {j : ℕ} (o : ∀ u ∈ O, ψ u ^ p ^ j = 1) {y : Ix h → Y.Q → ℂ_[p]} (hy : ∀ i, NodalCurveWithGroup.IsCharacterCocyclePair O 1 (y i) ∧ y i ∘ x = Pi.single i 1 ∧ ∀ u ∈ O, ‖y i u‖ ≤ 1)
    {𝒦 : Subgroup (MulAut Y.Q)} (hK : ∀ κ : 𝒦, P4K A O ψ κ ∧ ActsTriviallyOnFrattiniQuotient p O κ.1 ∧ ∀ i, P4C O κ.1 (y i))
    (sc : ∀ θ : 𝒦 →₀ ℂ_[p], (∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → ∀ u ∈ O, lw (θ.mapDomain Subtype.val) l u = 0) → ∃ a : ℂ_[p], ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → CharacterCochainCondition O ψ (lw (θ.mapDomain Subtype.val) c - a • c)) :
    ∃ (L : 𝒦 → Matrix _ _ ℂ_[p]) (L' : 𝒦 → Matrix _ _ ℂ_[p]), (∀ κ : 𝒦, P4R N.toSubgroup b (fun j => lg κ.1 (b j)) (L κ) ∧ P4R N.toSubgroup f (fun j => lg κ.1 (f j)) (L' κ)) ∧
      ∀ n κ : 𝒦, d • (L' (n * κ * n⁻¹)).trace + d' • (L κ).trace = d • (L' κ).trace + d' • (L (n * κ * n⁻¹)).trace := by
  have cv : ∀ (κ : 𝒦) c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → P4C N.toSubgroup κ.1 c := fun κ c hc u hu => ((hK κ).1.2 _ hc).1 u (hN u hu).1
  have fx := fun κ => p4_fix sy cO (hK κ).1.1 z o ((hK κ).1.2 _ (e1_bd z)).1
  choose L hL using fun κ : 𝒦 => p4_ex B.2.1 (fun j => cv κ _ (B.1 j)) ((fx κ).mono fun n a => exists_relationMatrix_of_forall_eq_sum fun j => B.2.2 _ (e1_comp (B.1 j) a))
  choose L' hL' using fun κ : 𝒦 => exists_relationMatrix_of_forall_eq_sum (g := fun j => lg κ.1 (f j)) fun j => (((hK κ).1.2 _ (F.1 j).1).2 (F.1 j).2).elim (F.2.2 _)
  refine ⟨L, L', fun κ => ⟨hL κ, hL' κ⟩, fun n κ => ?_⟩
  obtain ⟨V, hθ, hT⟩ := p4_V sy cO hy hK
  obtain ⟨T, t1, t2⟩ := hT n
  obtain ⟨k, -, ⟨M1, r1, -⟩, M2, r2, -⟩ := (p4_net z hN B hW ch F (𝓕 := atTop) (k := fun k => (n ^ p ^ k).1) (L := fun k => L (n ^ p ^ k)) (L' := fun k => L' (n ^ p ^ k))
    ((fx n).mono fun k a => ⟨(hK (n ^ p ^ k)).1, by rwa [Subgroup.coe_pow], hL (n ^ p ^ k), hL' (n ^ p ^ k)⟩) fun c hc => by
      simp only [Subgroup.coe_pow]; exact p4_to ((hK n).1.2 c hc).1).exists
  have it : ∀ q κ, (fun κ => n * κ * n⁻¹)^[q] κ = n ^ q * κ * (n ^ q)⁻¹ := fun q κ => by
    induction q with
    | zero => simp
    | succ q ih => rw [Function.iterate_succ_apply', ih]; group
  have m := fun κ => ch _ (hK κ).1.1
  have := p4_ad (fun κ => n * κ * n⁻¹) V (fun κ => d • (L' κ).trace - d' • (L κ).trace) T (q := p ^ k) (by exact_mod_cast prime_pow_ne_zero_padicComplex k)
    t1 (fun κ => by
      rw [it]
      generalize n ^ p ^ k = ν at r1 r2
      rw [logMatrix_conj_eq B.2.1 (m κ) (m ν) (fun j => cv κ _ (B.1 j)) r1 (hL κ) (hL (ν * κ * ν⁻¹)),
        logMatrix_conj_eq F.2.1 (m κ) (m ν) (fun j => cv κ _ (F.1 j).1) r2 (hL' κ) (hL' (ν * κ * ν⁻¹)),
        Matrix.trace_conj ((Matrix.isUnit_iff_isUnit_det _).2 (p4_unit B.2.1 (m ν) r1)), Matrix.trace_conj ((Matrix.isUnit_iff_isUnit_det _).2 (p4_unit F.2.1 (m ν) r2))])
    (t2 k) (fun θ e => by
      obtain ⟨a, ha⟩ := sc θ (hθ θ e)
      have q : ∀ {r : ℕ} {g : Fin r → Y.Q → ℂ_[p]} {G : 𝒦 → _}, P4I N.toSubgroup g → (∀ j, NodalCurveWithGroup.IsCharacterCocyclePair O ψ (g j)) → (∀ κ : 𝒦, P4R N.toSubgroup g (fun j => lg κ.1 (g j)) (G κ)) →
          ∑ κ ∈ θ.support, θ κ * (G κ).trace = a * r := fun i zg l => by
        have := congrArg Matrix.trace (relationMatrix_unique_of_independent i (relationMatrix_linearCombination_log l θ) (C' := a • 1) fun u hu => funext fun j => by
          obtain ⟨β, hβ⟩ := ha _ (zg j)
          simpa [(hN u hu).2, sub_eq_zero, Matrix.smul_mulVec] using hβ u (hN u hu).1)
        simpa [Finsupp.linearCombination_apply, Finsupp.sum, Matrix.trace_sum] using this
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul, mul_sub, Finset.sum_sub_distrib, mul_left_comm (θ _), ← Finset.mul_sum,
        q B.2.1 B.1 hL, q F.2.1 (fun j => (F.1 j).1) hL']
      ring) κ
  linear_combination this
end ProPGrothendieck.HyperbolicCurves
