import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CharacterDisc.FormalCocycleModule

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Matrix
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (S : NodalCurveWithGroup p Y.Q Y.g) {h r : ℕ} {x : Ix h → Y.Q} {i : Ix h} {e : Fin r → Ix h} {l : Y.Q → ℂ_[p]} {κ : MulAut Y.Q} (hs : Y.IsSurfaceSystemOf ⊤ x) (ch : SubgroupLayerCondition (⊤ : Subgroup Y.Q)) (hl : IsBoundedHom ⊤ l)
include hl in
theorem t7_pt {z : ℂ_[p]} (o : ‖z‖ < (p : ℝ)⁻¹) : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ (fun a => NormedSpace.exp (z * l a)) 0 := by
  obtain ⟨ψ, a⟩ := exists_character_eq_exp_mul_boundedHom hl o
  exact (funext fun u => a u trivial : ψ.1 = _) ▸ ψ.2.1
include S hs ch hl
theorem t7_K (i j) : ∃ K ∈ formalCocycleSubmodule l, (∀ a, K (x a) = kv i j (ex ∘ l ∘ x - 1) a) ∧ ∀ a, (K a, fun z => kc ⊤ x i (fun a => NormedSpace.exp (z * l a)) j a) ∈ k2T p := by
  obtain ⟨w0, w1⟩ := (properRingLawsAndGerms_holds p Y S ⊤ h x hs ch).2 l hl
  let ζ : CharacterSpace₂ p (⊤ : Subgroup Y.Q) := ⟨1, cocycle_one_zero ⊤, fun u o => (o trivial).elim⟩
  choose K hK using fun a => ((w1 _ _ (w0 _ (kc_apply_mem_la characterDiscOfFreeGroup_holds S hs ch properRingLawsAndGerms_holds i j (u := a) trivial))).2.2 ζ ⟨0, fun _ _ => one_pow _⟩).1.exists
  have k : ∀ a, (K a, fun z => kc ⊤ x i (fun a => NormedSpace.exp (z * l a)) j a) ∈ k2T p := fun a =>
    ⟨(hK a).1, fun z o => ((hK a).2 z ⟨_, t7_pt hl o, fun u o => (o trivial).elim⟩ o fun u _ => (one_mul _).symm).symm⟩
  have q := fun z o => kc_cocycle_and_comp_eq_kv characterDiscOfFreeGroup_holds S hs ch (t7_pt hl (z := z) o) i j
  have E := fun a => exp_mem_seriesOnDisc (hl.2 a trivial)
  obtain ⟨ρ, r0, r1⟩ := NormedField.exists_norm_lt ℂ_[p] (k2_p0 (p := p))
  refine ⟨K, ⟨fun n => t7_cont r0 n 1 K (fun a => mp_max (k a).1.choose_spec r1 fun z o => ?_) fun z _ o => (continuousOn_univ.1 (q z (o.trans r1)).1.2.1).congr fun a => ((k a).2 z (o.trans r1)).symm,
    fun a b => seriesOnDisc_fst_eq (k _) (add_mem (k a) (mul_mem (E a) (k b))) fun z o => ((q z o).1.2.2.2 a trivial b trivial).2⟩, fun a => ?_, k⟩
  · exact ((k a).2 z (o.trans_lt r1)).symm ▸ norm_kc_le_one characterDiscOfFreeGroup_holds S hs ch ⟨_, t7_pt hl (o.trans_lt r1), fun u o => (o trivial).elim⟩ i j trivial
  · obtain ⟨a, rfl⟩ : ∃ b : Ix h, b.swap = a := ⟨a.swap, Sum.swap_swap a⟩
    have I : ∀ (c : Prop) [Decidable c] (m n : Ix h), (if c then ((ex (l (x m)), fun z => NormedSpace.exp (z * l (x m))) - 1) * (symplecticIndexSign n : ℤ) else 0) ∈ k2T p := fun c _ m n => by
      split_ifs
      exacts [mul_mem (sub_mem (E _) (one_mem _)) (intCast_mem _ _), zero_mem _]
    refine (seriesOnDisc_fst_eq (k _) (sub_mem (I (a = j) i j) (I (a = i) j i)) fun z o => (congrFun (q z o).2 _).trans ?_).trans ?_
    all_goals rw [kv_swap_eq_ite_sub_ite]; split_ifs <;> simp
theorem t7_tr (en : EnumeratesComplementOfPair₂ i e) (n : l (x i) ≠ 0) (t : IsTrivialOnHoms p ⊤ κ) (t' : IsTrivialOnHoms p ⊤ κ⁻¹) : ∃ L, t7F (LinearMap.funLeft _ _ ⇑κ⁻¹) (formalCocycleSubmodule l) (ex ∘ l - 1) (formalClassCoordinates₂ l x i e) L ((ex (l (x i)) - 1) ^ 2) ∧
    ((LinearMap.toMatrix' (formalClassCoordinates₂ l x i e ∘ₗ LinearMap.funLeft _ _ ⇑κ⁻¹ ∘ₗ L)).trace, fun z => (my ⊤ x i e κ fun a => NormedSpace.exp (z * l a)).trace) ∈ k2T p := by
  choose K k v w using t7_K S hs ch hl i
  have E := fun a => sub_mem (exp_mem_seriesOnDisc (hl.2 a trivial)) (one_mem _)
  refine ⟨_, t7_F hs hl.1 en n t' K k v, ?_⟩
  convert sum_mem (t := Finset.univ) fun j _ => mul_mem (intCast_mem (k2T p) (symplecticIndexSign (e j))) (sub_mem (mul_mem (E (x i)) (w (e j) (κ⁻¹ (x (e j).swap)))) (mul_mem (w (e j) (κ⁻¹ (x i))) (E (x (e j).swap)))) using 1
  refine Prod.ext ?_ (funext fun z => ?_)
  · simp [Matrix.trace, Prod.fst_sum, formalClassCoordinates₂, LinearMap.funLeft_apply]
  · have : (fun a => NormedSpace.exp (z * l a)) ∘ κ = fun a => NormedSpace.exp (z * l a) := funext fun a => by simp [t.2 l hl.1 a trivial]
    simp [Matrix.trace, Prod.snd_sum, my_apply, signedCocycleCoordinates, this]
omit hl
theorem t7_wall (en : EnumeratesComplementOfPair₂ i e) {ψ : Y.Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ 0) (f : ψ ∘ κ = ψ) (n : ψ (x i) = 1) : (my ⊤ x i e κ ψ).trace = 0 := by
  have U := (analyticCocycleFamilyData_of_analytic_koszulCocycle S characterDiscOfFreeGroup_holds properRingLawsAndGerms_holds properSmallGrowthVanishing_holds qc_holds hs ch (fun i j _ => kc_apply_mem_la characterDiscOfFreeGroup_holds S hs ch properRingLawsAndGerms_holds i j) i).U
  have := cocycle_eq_sum_sign_mul_koszulCocycle U i (dp_bd z) (u := κ.symm (x i)) trivial
  rw [← Fintype.sum_of_injective e en.1 (fun k => -my ⊤ x i e κ ψ k k) _ (fun k a => ?_) fun k => by simp [my_apply, signedCocycleCoordinates, f, n]; ring] at this
  · simpa [n, Matrix.trace] using this
  rw [en.2, not_and_or, not_not, not_not] at a
  rcases a with rfl | rfl
  · rw [U.ex (U.k z k k) z (fun a => by simp [U.v z, kv]) trivial, Pi.zero_apply, mul_zero]
  · simp [n]
end
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {l m : Y.Q → ℂ_[p]} {β : (Y.Q → ℂ_[p]⟦X⟧) →ₗ[ℂ_[p]⟦X⟧] Y.Q → ℂ_[p]⟦X⟧} {κ κ' : MulAut Y.Q} {a a' : ℂ_[p]}
variable (l m β κ a) in
def CommutesUpToScalarAndBoundary : Prop := IsTrivialOnHoms p ⊤ κ ∧ ∀ c, IsFormalCocycle l c → ∃ b : ℂ_[p]⟦X⟧, β (c ∘ κ) = ex a • β c ∘ κ + b • (ex ∘ m - 1)
theorem commutesUpToScalarAndBoundary_one : CommutesUpToScalarAndBoundary l m β 1 0 := ⟨⟨continuous_id, fun _ _ _ _ => rfl⟩, fun c _ => ⟨0, by rw [expSeries_zero₃, one_smul, zero_smul, add_zero]; rfl⟩⟩
variable (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (z' : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m)
include z z'
theorem commutesUpToScalarAndBoundary_mul (s : CommutesUpToScalarAndBoundary l m β κ a) (t : CommutesUpToScalarAndBoundary l m β κ' a') : CommutesUpToScalarAndBoundary l m β (κ * κ') (a + a') := by
  refine ⟨⟨s.1.1.comp t.1.1, fun n o u _ => (s.1.2 n o _ trivial).trans (t.1.2 n o u trivial)⟩, fun c o => ?_⟩
  obtain ⟨b, e⟩ := s.2 c o
  obtain ⟨b', e'⟩ := t.2 _ (comp_mem_formalCocycleSubmodule z s.1 o)
  refine ⟨ex a' * b + b', e'.trans (funext fun u => ?_)⟩
  simp only [e, expSeries_add₂, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, Function.comp_apply, smul_eq_mul, MulAut.mul_apply, t.1.2 m z' u trivial]
  ring
theorem commutesUpToScalarAndBoundary_inv (s : CommutesUpToScalarAndBoundary l m β κ a) : CommutesUpToScalarAndBoundary l m β κ⁻¹ (-a) := by
  have t : IsTrivialOnHoms p ⊤ κ⁻¹ := ⟨dp_sym s.1.1, fun n o u _ => by simpa using (s.1.2 n o (κ⁻¹ u) trivial).symm⟩
  refine ⟨t, fun c o => ?_⟩
  obtain ⟨b, e⟩ := s.2 _ (comp_mem_formalCocycleSubmodule z t o)
  rw [show (c ∘ ⇑κ⁻¹) ∘ κ = c by ext1; simp] at e
  refine ⟨-(ex (-a) * b), funext fun u => ?_⟩
  have f := congrFun e (κ⁻¹ u)
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, Function.comp_apply, smul_eq_mul, t.2 m z' u trivial, MulAut.apply_inv_self] at f ⊢
  rw [f]
  linear_combination -β (c ∘ ⇑κ⁻¹) u * expSeries_neg_mul a
theorem commutesUpToScalarAndBoundary_of_mem_commutator {G : Set (MulAut Y.Q)} (g : ∀ κ ∈ G, ∃ a, CommutesUpToScalarAndBoundary l m β κ a) (o : κ ∈ ⁅Subgroup.closure G, Subgroup.closure G⁆) : CommutesUpToScalarAndBoundary l m β κ 0 := by
  have c : ∀ κ ∈ Subgroup.closure G, ∃ a, CommutesUpToScalarAndBoundary l m β κ a := fun κ o =>
    Subgroup.closure_induction g ⟨_, commutesUpToScalarAndBoundary_one⟩ (fun _ _ _ _ ⟨_, s⟩ ⟨_, t⟩ => ⟨_, commutesUpToScalarAndBoundary_mul z z' s t⟩) (fun _ _ ⟨_, s⟩ => ⟨_, commutesUpToScalarAndBoundary_inv z z' s⟩) o
  refine Subgroup.closure_induction (p := fun κ _ => CommutesUpToScalarAndBoundary l m β κ 0) ?_ commutesUpToScalarAndBoundary_one (fun _ _ _ _ s t => by simpa using commutesUpToScalarAndBoundary_mul z z' s t) (fun _ _ s => by simpa using commutesUpToScalarAndBoundary_inv z z' s) o
  rintro _ ⟨x, s, y, t, rfl⟩
  obtain ⟨a, s⟩ := c x s
  obtain ⟨b, t⟩ := c y t
  simpa [commutatorElement_def] using commutesUpToScalarAndBoundary_mul z z' (commutesUpToScalarAndBoundary_mul z z' (commutesUpToScalarAndBoundary_mul z z' s t) (commutesUpToScalarAndBoundary_inv z z' s)) (commutesUpToScalarAndBoundary_inv z z' t)
end
theorem t7_holds : ProPGrothendieck.HyperbolicCurves.T7 := by
  rintro p _ Y S _ h x hs ch X A - - rfl u r i e en uq ⟨T, fin, ub⟩
  refine ⟨T, fin, fun l z hl hm o N hN κ k => ?_⟩
  obtain ⟨β, b1, b2, b3⟩ := ub l hl.1
  have R := commutesUpToScalarAndBoundary_of_mem_commutator (β := β) (G := {κ ∈ A.GaloisInducedAutomorphisms T | IsTrivialOnHoms p ⊤ κ}) hl.1 hm.1 (fun κ ⟨⟨s, a, b⟩, t⟩ => (b3 s a κ κ b b t).imp fun _ c => ⟨t, c⟩) (hN ▸ k)
  have R' := commutesUpToScalarAndBoundary_inv hl.1 hm.1 R
  have W : ∀ {l}, IsBoundedHom ⊤ l → l (x i) = 0 → (my ⊤ x i e κ fun a => NormedSpace.exp (z * l a)).trace = 0 := fun {l} hl n =>
    t7_wall S hs ch en (t7_pt hl o) (funext fun a => by simp [R.1.2 l hl.1 a trivial]) (by simp [n])
  by_cases n : l (x i) = 0
  · simp [W hl n, n]
  by_cases n' : u l (x i) = 0
  · simp [W hm n', n']
  obtain ⟨L, F, G⟩ := t7_tr S hs ch hl en n R.1 R'.1
  obtain ⟨L', F', G'⟩ := t7_tr S hs ch hm en n' R.1 R'.1
  have y := t7_alg F F' (fun c m => (b1 c m).1) b2 (t7_inj β fun c m o => congrFun ((uq.1 _ (t7_c0 m)).2.1 (by rw [← (b1 c m).2, o]; ext; simp))) fun c m =>
    (R'.2 c m).imp fun b f => f.trans (by rw [neg_zero, expSeries_zero₃, one_smul]; rfl)
  exact ((mul_mem G (pow_mem (sub_mem (exp_mem_seriesOnDisc (hm.2 (x i) trivial)) (one_mem _)) 2)).2 z o).symm.trans
    ((congrArg (sv · z) y).trans ((mul_mem G' (pow_mem (sub_mem (exp_mem_seriesOnDisc (hl.2 (x i) trivial)) (one_mem _)) 2)).2 z o))
end ProPGrothendieck.HyperbolicCurves
