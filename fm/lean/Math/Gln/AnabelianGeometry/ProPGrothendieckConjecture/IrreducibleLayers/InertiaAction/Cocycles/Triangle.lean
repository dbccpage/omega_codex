import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Cocycles.EigenclassLift

noncomputable section
namespace ProPGrothendieck.IR.J2
open Topology Module LinearMap
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension)
open ProPGrothendieck.CuspidalExtension (KernelConj)
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {X : HyperbolicMarkedExtension p g n} {ζ : (X.E → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} {O O' : OpenSubgroup X.F} {W K Q : Type} [AddCommGroup W] [Module ℂ_[p] W] [AddCommGroup K] [Module ℂ_[p] K] [AddCommGroup Q] [Module ℂ_[p] Q]
  {ρ : X.F → End ℂ_[p] W} {σ : X.F → End ℂ_[p] K} {τ : X.F → End ℂ_[p] Q} {z : (End ℂ_[p] W)ˣ} {u : (End ℂ_[p] K)ˣ} {t : (End ℂ_[p] Q)ˣ} {c c' d d' : X.F → W} {i : K →ₗ[ℂ_[p]] W} {π : W →ₗ[ℂ_[p]] Q}
theorem s3_ex (L : W →ₗ[ℂ_[p]] Q) (c : X.F → W) (a : X.F →₀ ℂ_[p]) : L (ex c a) = ex (fun y => L (c y)) a := Finsupp.apply_linearCombination _ L c a
theorem linearExtension_prodMk (c : X.F → W) (e : X.F → Q) (a : X.F →₀ ℂ_[p]) : ex (fun y => (c y, e y)) a = (ex c a, ex e a) :=
  Prod.ext (s3_ex (fst ℂ_[p] W Q) (fun y => (c y, e y)) a) (s3_ex (snd ℂ_[p] W Q) (fun y => (c y, e y)) a)
theorem s3_kl (h : IsAdmissibleRepresentation₂ O ρ) {v : X.F → Dual ℂ_[p] W} (cy : IsAdmissibleCocycle O (hm ρ o1) v) {a} (k : KillsModuleAndUnit O ρ a) {x} (m : x ∈ O) : ∃ a', KillsModuleAndUnit O ρ a' ∧ ∀ w, ex (fun y => v y ∘ₗ ρ y) a' w = ex (fun y => v y ∘ₗ ρ y) a (ρ x w) := by
  classical
  have e : ∀ {A : Type} [AddCommGroup A] [Module ℂ_[p] A] (f f' : X.F → A), (∀ y ∈ O, f (y * x) = f' y) → ex f (a.mapDomain (· * x)) = ex f' a := fun f f' q =>
    (Finsupp.linearCombination_mapDomain _ _ a).trans (Finset.sum_congr rfl fun y o => congrArg (a y • ·) (q y (k.1 y o)))
  refine ⟨a.mapDomain (· * x), ⟨fun y o => ?_, ?_, (e _ _ fun _ _ => rfl).trans k.2.2⟩, fun w => ?_⟩
  · obtain ⟨y, o', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support o)
    exact mul_mem (k.1 y o') m
  · rw [e _ (fun y => mulRight ℂ_[p] (ρ x) (ρ y)) fun y o => h.2.2 y o x m, ← s3_ex, k.2.1, map_zero]
  rw [e _ (fun y => ((lcomp ℂ_[p] _ (ρ x)).coprod (toSpanSingleton ℂ_[p] _ (v x ∘ₗ ρ x))) (v y ∘ₗ ρ y, (1 : X.F → ℂ_[p]) y)) fun y o => LinearMap.ext fun w => by
    simp [cy.2 y o x m, h.2.2 y o x m, hm, s3_inv' h o], ← s3_ex, coprod_apply]
  rw [linearExtension_prodMk (fun y => v y ∘ₗ ρ y) (1 : X.F → ℂ_[p]), k.2.2, map_zero, add_zero]
  rfl
theorem s3_mk (hp : p ≠ 2) (k3 : ProPGrothendieck.IR.J2.K3) (k4 : ProPGrothendieck.IR.J2.K4) (pz : IsSemisimplePoint ζ) (s1 : IsSimpleOnOpenSubgroups O σ) (s2 : IsSimpleOnOpenSubgroups O τ) (P : IsSemisimpleConjugatingPair ζ O σ u) (P' : IsSemisimpleConjugatingPair ζ O τ t) {d : X.F → Q →ₗ[ℂ_[p]] K} {b : ℂ_[p]} (b0 : b ≠ 0) (d1 : IsAdmissibleCocycle O (hm τ σ) d)
    (d2 : Tr ζ O d fun y => b • (hz t u).1 (d y)) : ∃ (Z : (End ℂ_[p] (K × Q))ˣ) (μ : _), IsSemisimpleConjugatingPair ζ O μ Z ∧ (∀ w, Z.1 w = (b • u.1 w.1, t.1 w.2)) ∧ (∀ w, Z.inv w = (b⁻¹ • u.inv w.1, t.inv w.2)) ∧
      ∀ y w, μ y w = (σ y w.1 + d y (τ y w.2), τ y w.2) := by
  have := finite_of_module_finite_end s1.2.1.1.1
  have := finite_of_module_finite_end s2.2.1.1.1
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : End ℂ_[p] K × (Q →ₗ[ℂ_[p]] K) × End ℂ_[p] Q →ₗ[ℂ_[p]] End ℂ_[p] (K × Q), ∀ x w, Φ x w = (x.1 w.1 + x.2.1 w.2, x.2.2 w.2) :=
    ⟨⟨⟨fun x => (x.1.coprod x.2.1).prod (x.2.2 ∘ₗ snd _ _ _), fun _ _ => by ext <;> simp⟩, fun _ _ => by ext <;> simp⟩, fun _ _ => rfl⟩
  obtain ⟨Z, Z0, Z1, Z2⟩ : ∃ Z : (End ℂ_[p] (K × Q))ˣ, Z.1.IsSemisimple ∧ (∀ w, Z.1 w = (b • u.1 w.1, t.1 w.2)) ∧ ∀ w, Z.inv w = (b⁻¹ • u.inv w.1, t.inv w.2) :=
    ⟨⟨(b • u.1).prodMap t.1, (b⁻¹ • u.inv).prodMap t.inv, LinearMap.ext fun w => by simp [-Units.inv_eq_val_inv, unit_end_val_apply_inv, b0], LinearMap.ext fun w => by simp [-Units.inv_eq_val_inv, unit_end_inv_apply_val, b0]⟩,
      isSemisimple_prodMap (End.IsSemisimple_smul b P.2.1) P'.2.1, fun _ => rfl, fun _ => rfl⟩
  refine ⟨Z, ?_⟩
  · have d0 : d 1 = 0 := LinearMap.ext fun w => by simpa [hm, s1.2.1.2.1, s2.2.1.2.1] using LinearMap.congr_fun (d1.2 1 (one_mem _) 1 (one_mem _)) w
    refine ⟨fun y => Φ (σ y, d y ∘ₗ τ y, τ y), ⟨⟨isAdmissibleFunction_map Φ (s3_am hp k3 s1.2.1.1 (s3_am hp k3 ((((k3 p g n X O hp _ _ _ d τ).2 d1.1).2.2.2.2 s2.2.1.1).2 (llcomp _ Q Q K)) s2.2.1.1)),
      LinearMap.ext fun w => by simp [hΦ, d0, s1.2.1.2.1, s2.2.1.2.1], fun x m y m' => LinearMap.ext fun w => ?_⟩, Z0, fun l y m => (congrArg l (LinearMap.ext fun w => ?_)).trans (isTransform_map Φ (s3_pair P.2.2 (s3_pair
        (fun l y m => ((k4 p g n X O hp ζ _ pz d d1.1).2.2.2.2 _ _ (llcomp _ Q Q K) τ _ _ l s2.2.1.1 d2 P'.2.2 y m y m).symm) P'.2.2)) l y m)⟩, Z1, Z2, fun y w => hΦ _ _⟩
    · simp [hΦ, d1.2 x m y m', s1.2.1.2.2 x m y m', s2.2.1.2.2 x m y m', hm, s3_inv' s2.2.1 m, add_assoc, add_comm (d x _)]
    · simp [-Units.inv_eq_val_inv, hΦ, Z1, Z2, show ∀ f q, (hz t u).1 f q = u.1 (f (t.inv q)) from fun _ _ => rfl, unit_end_inv_apply_val, b0]
theorem s3_cc (s1 : IsSimpleOnOpenSubgroups O σ) (s2 : IsSimpleOnOpenSubgroups O τ) (m1 : ∀ f : Q →ₗ[ℂ_[p]] K, (∀ y ∈ O, ∀ w, f (τ y w) = σ y (f w)) → f = 0) (m2 : ∀ f : K →ₗ[ℂ_[p]] Q, (∀ y ∈ O, ∀ w, f (σ y w) = τ y (f w)) → f = 0) {d : X.F → Q →ₗ[ℂ_[p]] K} {μ : X.F → End ℂ_[p] (K × Q)}
    (ns : ∀ f : Q →ₗ[ℂ_[p]] K, ¬ ∀ y ∈ O, ∀ w, d y (τ y w) = σ y (f w) - f (τ y w)) (hμ : ∀ y w, μ y w = (σ y w.1 + d y (τ y w.2), τ y w.2)) : ∀ f, (∀ y ∈ O, Commute f (μ y)) → ∃ s : ℂ_[p], f = s • 1 := fun f h => by
    have h1 : ∀ y ∈ O, ∀ k, f (σ y k, 0) = μ y (f (k, 0)) := fun y m k => by simpa [hμ y (k, 0)] using LinearMap.congr_fun (h y m).eq (k, 0)
    have h2 : ∀ y ∈ O, ∀ q, f (d y (τ y q), 0) + f (0, τ y q) = μ y (f (0, q)) := fun y m q => by simpa [hμ y (0, q), ← map_add] using LinearMap.congr_fun (h y m).eq (0, q)
    have h3 : ∀ k, (f (k, 0)).2 = 0 := LinearMap.congr_fun (m2 (snd _ _ _ ∘ₗ f ∘ₗ inl _ _ _) fun y m k => by simp [h1 y m, hμ])
    obtain ⟨r, e⟩ := s3_sc s1 le_rfl (fst _ _ _ ∘ₗ f ∘ₗ inl _ _ _) fun y m k => by simp [h1 y m, hμ, h3]
    obtain ⟨s, e'⟩ := s3_sc s2 le_rfl (snd _ _ _ ∘ₗ f ∘ₗ inr _ _ _) fun y m q => by simpa [hμ, h3] using congrArg Prod.snd (h2 y m q)
    simp only [comp_apply, fst_apply, snd_apply, inl_apply, inr_apply] at e e'
    have h4 : ∀ y ∈ O, ∀ q, (r - s) • d y (τ y q) = σ y (f (0, q)).1 - (f (0, τ y q)).1 := fun y m q => by
      have := congrArg Prod.fst (h2 y m q)
      simp only [hμ, Prod.fst_add, e, e', map_smul] at this
      linear_combination (norm := module) this
    obtain rfl : r = s := by_contra fun o => ns ((r - s)⁻¹ • fst _ _ _ ∘ₗ f ∘ₗ inr _ _ _) fun y m q => by
      simp only [LinearMap.smul_apply, comp_apply, fst_apply, inr_apply, map_smul, ← smul_sub, ← h4 y m q, inv_smul_smul₀ (sub_ne_zero.2 o)]
    have h5 : ∀ q, (f (0, q)).1 = 0 := LinearMap.congr_fun (m1 (fst _ _ _ ∘ₗ f ∘ₗ inr _ _ _) fun y m q => by
      have := h4 y m q
      rw [sub_self, zero_smul, eq_comm, sub_eq_zero] at this
      exact this.symm)
    exact ⟨r, by ext <;> simp [e, e', h3, h5]⟩
theorem exists_eigen_cocycle_not_boundary (hp : p ≠ 2) (k3 : ProPGrothendieck.IR.J2.K3) (β : Dual ℂ_[p] (X.F → W)) {c : Fin 2 → X.F → Q} {v : Fin 2 → X.F → W} (c2 : ∀ a : Fin 2 → ℂ_[p], Bd O τ (∑ i, a i • c i) → a = 0) (e1 : ∀ i, IsAdmissibleCocycle O ρ (v i))
    (e2 : ∀ i, Tr ζ O (v i) fun y => (1 : ℂ_[p]) • z.1 (v i y)) (e3 : ∀ i, Bd O τ fun y => c i y - π (v i y)) : ∃ w, IsAdmissibleCocycle O ρ w ∧ Tr ζ O w (fun y => z.1 (w y)) ∧ β w = 0 ∧ ¬ Bd O τ fun y => π (w y) := by
  have := (e1 0).1.1
  obtain ⟨a, a0, ha⟩ : ∃ a : Fin 2 → ℂ_[p], a ≠ 0 ∧ a 0 * β (v 0) + a 1 * β (v 1) = 0 := by
    by_cases o : β (v 0) = 0
    · exact ⟨![1, 0], by simp, by simp [o]⟩
    · exact ⟨![-β (v 1), β (v 0)], by simp [o], by simp [mul_comm]⟩
  · refine ⟨a 0 • v 0 + a 1 • v 1, ⟨isAdmissibleFunction_map ((a 0 • LinearMap.id : End ℂ_[p] W).coprod (a 1 • LinearMap.id)) (s3_am hp k3 (e1 0).1 (e1 1).1), fun x m y m' => ?_⟩, ?_, by simpa using ha, fun ⟨q, o⟩ => a0 (c2 a ?_)⟩
    · simp only [Pi.add_apply, Pi.smul_apply, (e1 _).2 x m y m', map_add, map_smul, smul_add]; abel
    · have := isTransform_map ((a 0 • LinearMap.id : End ℂ_[p] W).coprod (a 1 • LinearMap.id)) (s3_pair (e2 0) (e2 1))
      simp only [one_smul, coprod_apply, LinearMap.smul_apply, id_apply, ← map_smul, ← map_add] at this
      exact this
    obtain ⟨q0, o0⟩ := e3 0
    obtain ⟨q1, o1⟩ := e3 1
    refine ⟨q + a 0 • q0 + a 1 • q1, fun y m => ?_⟩
    have := o y m
    have t0 := o0 y m
    have t1 := o1 y m
    simp only [Pi.add_apply, Pi.smul_apply, Fin.sum_univ_two, map_add, map_smul] at this t0 t1 ⊢
    linear_combination (norm := module) this + a 0 • t0 + a 1 • t1
theorem mem_of_stable_of_map_snd_eq_top (s1 : IsSimpleOnOpenSubgroups O σ) (o : O' ≤ O) {d : X.F → Q →ₗ[ℂ_[p]] K} {μ : X.F → End ℂ_[p] (K × Q)} (ns : ∀ f : Q →ₗ[ℂ_[p]] K, ¬ ∀ y ∈ O', ∀ w, d y (τ y w) = σ y (f w) - f (τ y w))
    (hμ : ∀ y w, μ y w = (σ y w.1 + d y (τ y w.2), τ y w.2)) (S : Submodule ℂ_[p] (K × Q)) (st : ∀ y ∈ O', ∀ x ∈ S, μ y x ∈ S) (e : S.map (snd _ K Q) = ⊤) (x : K × Q) : x ∈ S := by
  obtain ⟨s, hs⟩ := (snd ℂ_[p] K Q ∘ₗ S.subtype).exists_rightInverse_of_surjective (by rw [range_comp, Submodule.range_subtype, e])
  replace hs : ∀ q, (s q).1.2 = q := LinearMap.congr_fun hs
  obtain e' | e' := s3_st s1 o (S.comap (inl _ K Q)) fun y m k q => by simpa [hμ] using st y m _ q
  · refine (ns (-fst _ _ _ ∘ₗ S.subtype ∘ₗ s) fun y m q => ?_).elim
    have : (μ y (s q) - s (τ y q)).1 = 0 := e'.le (by
      show ((μ y (s q) - s (τ y q)).1, (0 : Q)) ∈ S
      convert sub_mem (st y m _ (s q).2) (s (τ y q)).2 using 1
      exact Prod.ext rfl (by simp [hμ, hs]))
    simp only [hμ, hs, Prod.fst_sub, LinearMap.neg_apply, comp_apply, fst_apply, Submodule.subtype_apply, map_neg] at this ⊢
    linear_combination (norm := module) this
  convert add_mem (s x.2).2 (e'.ge (Submodule.mem_top (x := x.1 - (s x.2).1.1))) using 1
  exact Prod.ext (by simp) (by simp [hs])
variable (pz : IsSemisimplePoint ζ) (hp : p ≠ 2) (k3 : ProPGrothendieck.IR.J2.K3) (k4 : ProPGrothendieck.IR.J2.K4) (fa : ProPGrothendieck.IR.J2.CocycleFaithfulRestrictionLifting) (pk : ProPGrothendieck.IR.J2.ConjugatingPairFirstFacts)
include pz hp pk
theorem s3_nat (h : IsInnerPart ζ O ρ z) (k : IsAdmissibleRepresentation₂ O τ) (F : ∀ y ∈ O, ∀ w, π (ρ y w) = τ y (π w)) : (IsInnerPart ζ O τ t → ∀ w, π (z.1 w) = t.1 (π w)) ∧ (Function.Bijective π → (∀ w, π (z.1 w) = t.1 (π w)) → IsInnerPart ζ O τ t) :=
  (((pk p g n X O hp ζ W pz Q ρ τ h.1.1 k).2 z t h.1).2.2.2 π (fun y m => LinearMap.ext (F y m)) h).imp (fun a b => LinearMap.congr_fun (a b)) fun a b c => a b (LinearMap.ext c)
theorem s3_post (h : IsInnerPart ζ O (hm σ ρ) (hz u z)) (k : IsAdmissibleRepresentation₂ O (hm σ τ)) (E : isMapOfPairs O ρ τ z t π) (b : Function.Bijective π) : IsInnerPart ζ O (hm σ τ) (hz u t) := by
  obtain ⟨v, hv⟩ := π.exists_rightInverse_of_surjective (range_eq_top.2 b.2)
  exact (s3_nat pz hp pk h k (E.r (u := u) le_rfl).2).2 ⟨fun f f' e => LinearMap.ext fun q => b.1 (LinearMap.congr_fun e q), fun f => ⟨v ∘ₗ f, LinearMap.ext fun q => LinearMap.congr_fun hv _⟩⟩ (E.r (σ := σ) le_rfl).1
theorem s3_z1 (s : IsSimpleOnOpenSubgroups O ρ) (h : IsInnerPart ζ O ρ z) (k : IsInnerPart ζ O (hm ρ ρ) (hz z z)) (e : ∀ y ∈ O, ρ y = 1) : ∃ (w₀ : W) (l : Dual ℂ_[p] W), l w₀ = 1 ∧ (∀ w, l w • w₀ = w) ∧ ∀ w, z.1 w = w ∧ z.inv w = w := by
  have := s.1
  obtain ⟨w, w0⟩ := exists_ne (0 : W)
  obtain ⟨l, q⟩ := Module.Projective.exists_dual_eq_one ℂ_[p] w0
  obtain ⟨r, f⟩ := s3_sc s le_rfl (l.smulRight w) fun y m x => by simp [e y m]
  obtain rfl : 1 = r := smul_left_injective _ w0 (by simpa [q] using f w)
  simp only [smulRight_apply, one_smul] at f
  have a : z.1 (z.inv w) = z.1 w := (s3_nat pz hp pk (π := applyₗ w) k s.2.1 fun y m x => by simp [hm, e y m, e _ (inv_mem m)]).1 h LinearMap.id
  have b : ∀ x, z.1 x = x := fun x => by rw [← f x, map_smul, ← a, unit_end_val_apply_inv]
  exact ⟨w, l, q, f, fun x => ⟨b x, by rw [← b (z.inv x), unit_end_val_apply_inv]⟩⟩
include k3 k4 fa
theorem s3_core (v2 : ProPGrothendieck.IR.J2.V2) (v3 : ProPGrothendieck.IR.J2.V3) (cf : TracesAreFixed ζ) (s1 : IsSimpleOnOpenSubgroups O σ) (s2 : IsSimpleOnOpenSubgroups O τ) (P : P2 ζ O σ u) (P' : IsInnerPart ζ O τ t) (n1 : HasNoTrivialFactor O σ) (n2 : HasNoTrivialFactor O τ)
    (m1 : ∀ f : Q →ₗ[ℂ_[p]] K, (∀ y ∈ O, ∀ w, f (τ y w) = σ y (f w)) → f = 0) (m2 : ∀ f : K →ₗ[ℂ_[p]] Q, (∀ y ∈ O, ∀ w, f (σ y w) = τ y (f w)) → f = 0)
    {c : Fin 2 → X.F → Q} (c1 : ∀ i, IsAdmissibleCocycle O τ (c i)) (c2 : ∀ a : Fin 2 → ℂ_[p], Bd O τ (∑ i, a i • c i) → a = 0) {c' : X.F → Dual ℂ_[p] K} (c3 : IsAdmissibleCocycle O (hm σ o1) c') (c4 : ¬ Bd O (hm σ o1) c')
    {d : X.F → Q →ₗ[ℂ_[p]] K} {b : ℂ_[p]} (b0 : b ≠ 0) (b1 : b ≠ 1) (d1 : IsAdmissibleCocycle O (hm τ σ) d) (d2 : Tr ζ O d fun y => b • (hz t u).1 (d y)) : Bd O (hm τ σ) d := by
  by_contra nb
  have := finite_of_module_finite_end s1.2.1.1.1
  have := finite_of_module_finite_end s2.2.1.1.1
  have bd : ∀ {W : Type} [AddCommGroup W] [Module ℂ_[p] W] {ρ : X.F → End ℂ_[p] W}, IsAdmissibleRepresentation₂ O ρ → ∀ O' ≤ O, ∀ c, IsAdmissibleCocycle O ρ c → Bd O' ρ c → Bd O ρ c := fun {W} _ _ ρ h => (fa p g n X O hp ζ W pz W ρ ρ h h).2.1
  have ns : ∀ O' ≤ O, ∀ f : Q →ₗ[ℂ_[p]] K, ¬ ∀ y ∈ O', ∀ w, d y (τ y w) = σ y (f w) - f (τ y w) := fun O' o f e =>
    nb (bd (Pr_hm_hz pz hp pk P'.1 P.1.1).1 O' o d d1 ⟨f, fun y m => LinearMap.ext fun w => by simpa [hm, s3_inv s2.2.1 (o m)] using e y m (τ y⁻¹ w)⟩)
  obtain ⟨Z, μ, M, Z1, Z2, hμ⟩ := s3_mk hp k3 k4 pz s1 s2 P.1.1 P'.1 b0 d1 d2
  have nt : HasNoTrivialFactor O μ := s3_ne (i := inl _ K Q) (π := snd _ K Q) M.1 n1 n2 (fun y _ w => by simp [hμ]) (fun y _ w => by simp [hμ]) fun w o => ⟨w.1, Prod.ext rfl o.symm⟩
  obtain ⟨β, hβ⟩ := v2 p g n X O hp ζ _ pz μ cf Z M nt (s3_cc s1 s2 m1 m2 (ns O le_rfl) hμ)
  have M' := Pr_hm_hz pz hp pk M (s3_o1 pz hp k3)
  obtain ⟨v', a1, a2, a3⟩ := s3_lift pz hp fa pk (π := lcomp ℂ_[p] ℂ_[p] (inl ℂ_[p] K Q)) M' P.2 (hasNoTrivialFactor_dual nt) b0 (fun l => LinearMap.ext fun k => by
    show b • l (Z.inv (k, 0)) = l (u.inv k, 0)
    rw [Z2, ← map_smul]; simp [b0]) (fun y m l => LinearMap.ext fun k => by simp [hm, hμ]) (fun l => ⟨l ∘ₗ fst _ _ _, rfl⟩) c3
  choose v e1 e2 e3 using fun i => s3_lift pz hp fa pk (π := snd ℂ_[p] K Q) M P' nt one_ne_zero (fun w => by simp [Z1]) (fun y _ w => by simp [hμ]) Prod.snd_surjective (c1 i)
  obtain ⟨w, f1, f2, f3, f4⟩ := exists_eigen_cocycle_not_boundary hp k3 (β.flip v') c2 e1 e2 e3
  obtain ⟨V, o, H⟩ := hβ w v' _ _ f1 a1 f3 f2 a2
  have MV := (Pr_mono_and_Pi_iff pz hp pk M o).1.1
  obtain ⟨g1, g2⟩ := v3 p g n X V hp ζ _ pz μ MV fun _ q => nt _ (q.trans o)
  obtain ⟨S, hS⟩ : ∃ S : Submodule ℂ_[p] (K × Q), ∀ x, x ∈ S ↔ ∀ a, KillsModuleAndUnit V μ a → ex (fun y => v' y ∘ₗ μ y) a x = 0 := ⟨⨅ a, ⨅ _ : KillsModuleAndUnit V μ a, ker (ex (fun y => v' y ∘ₗ μ y) a), by simp⟩
  have st : ∀ y ∈ V, ∀ x ∈ S, μ y x ∈ S := fun y m x q => (hS _).2 fun a k => let ⟨a', k', e⟩ := s3_kl MV (s3_cm hp k3 a1 o) k m; (e x).symm.trans ((hS x).1 q a' k')
  obtain ⟨x, hx⟩ := g1 w S (s3_cm hp k3 f1 o) fun a' k' => (hS _).2 fun a k => by
    have := H a a' k k'
    rw [← s3_ex Z.1, unit_end_inv_apply_val, show (fun y => (b • (hz Z 1).1 (v' y)) ∘ₗ Z.1 ∘ₗ μ y) = fun y => (b • LinearMap.id : End ℂ_[p] _) (v' y ∘ₗ μ y) from
      funext fun y => LinearMap.ext fun x => congrArg (fun x => b • v' y x) (unit_end_inv_apply_val Z _), ← s3_ex] at this
    exact (mul_eq_zero.1 (show (1 - b) * _ = 0 by rw [sub_mul, one_mul, sub_eq_zero]; exact this)).resolve_left (sub_ne_zero.2 b1.symm)
  obtain e | e := s3_st s2 o (S.map (snd _ K Q)) (by rintro y m _ ⟨x, q, rfl⟩; exact ⟨_, st y m x q, by simp [hμ]⟩)
  · exact f4 (bd s2.2.1 V o _ (isAdmissibleCocycle_map (snd _ K Q) (fun y _ w => by simp [hμ]) f1) ⟨x.2, fun y m => by simpa [hμ, sub_eq_zero] using e.le ⟨_, hx y m, rfl⟩⟩)
  obtain ⟨l, hl⟩ := bd M'.1 V o _ a1 (g2 v' (s3_cm hp k3 a1 o) fun a k => LinearMap.ext fun x => (hS x).1 (mem_of_stable_of_map_snd_eq_top s1 o (ns V o) hμ S st e x) a k)
  obtain ⟨l', hl'⟩ := a3
  refine c4 ⟨l' + l ∘ₗ inl _ _ _, fun y m => LinearMap.ext fun k => ?_⟩
  have := LinearMap.congr_fun (hl' y m) k
  simp [hl y m, hm, hμ] at this ⊢
  linear_combination this
omit pz hp k3 k4 fa pk
theorem s3_of (k3 : ProPGrothendieck.IR.J2.K3) (k4 : ProPGrothendieck.IR.J2.K4) (fa : ProPGrothendieck.IR.J2.CocycleFaithfulRestrictionLifting) (pk : ProPGrothendieck.IR.J2.ConjugatingPairFirstFacts) (v1 : ProPGrothendieck.IR.J2.V1) (v2 : ProPGrothendieck.IR.J2.V2) (v3 : ProPGrothendieck.IR.J2.V3) : ProPGrothendieck.IR.J2.S3 := by
  intro p _ g n X O hp ζ W _ _ pz W' _ _ ρ ρ' rh rh' z z' cf si si' P P'
  have H := Pr_hm_hz pz hp pk P.1.1 P'.1.1
  have R := fun V o => Pr_mono_and_Pi_iff (O' := V) pz hp pk H o
  have T := fun V o => Si_and_P2_mono (V := V) pz hp pk si P le_rfl o
  have T' := fun V o => Si_and_P2_mono (V := V) pz hp pk si' P' le_rfl o
  by_cases A : ∃ V ≤ O, ∃ f : W →ₗ[ℂ_[p]] W', (∀ y ∈ V, ∀ w, f (ρ y w) = ρ' y (f w)) ∧ f ≠ 0
  · obtain ⟨V, o, f, e, f0⟩ := A
    exact (R V o).2.1 (s3_post pz hp pk ((v1 p g n X V hp ζ W pz ρ cf (T V o).1).2 z (T V o).2.1.1) (R V o).1.1 ⟨(s3_nat pz hp pk (T V o).2.1 (T' V o).1.2.1 e).1 (T' V o).2.1, e⟩ (s3_bij si si' o e f0))
  by_cases B : ∃ V ≤ O, ∀ y ∈ V, ρ y = 1
  · obtain ⟨V, o, e⟩ := B
    obtain ⟨w, l, a, b, c⟩ := s3_z1 pz hp pk (T V o).1 (T V o).2.1 ((v1 p g n X V hp ζ W pz ρ cf (T V o).1).2 z (T V o).2.1.1) e
    refine (R V o).2.1 ((s3_nat pz hp pk (π := smulRightₗ l) (T' V o).2.1 (R V o).1.1 fun y m x => LinearMap.ext fun q => by simp [hm, e _ (inv_mem m)]).2
      ⟨fun x x' q => by simpa [a] using LinearMap.congr_fun q w, fun f => ⟨f w, LinearMap.ext fun q => by simp [← map_smul, b]⟩⟩ fun x => LinearMap.ext fun q => ?_)
    show l q • z'.1 x = z'.1 (l (z.inv q) • x)
    rw [(c q).2, map_smul]
  by_cases C : ∃ V ≤ O, ∀ y ∈ V, ρ' y = 1
  · obtain ⟨V, o, e⟩ := C
    obtain ⟨w, l, a, b, c⟩ := s3_z1 pz hp pk (T' V o).1 (T' V o).2.1 ((v1 p g n X V hp ζ W' pz ρ' cf (T' V o).1).2 z' (T' V o).2.1.1) e
    exact (R V o).2.1 (s3_post pz hp pk (π := toSpanSingleton _ _ w) (T V o).2.2 (R V o).1.1 ⟨fun x => by simp [(c _).1], fun y m x => by simp [e y m]⟩
      ⟨fun x x' q => by simpa [a] using congrArg l q, fun x => ⟨l x, b x⟩⟩)
  push Not at A B C
  refine ⟨H, fun U o c c' cy tr => ?_⟩
  have h' := (R U o).1
  obtain ⟨S, d, e, k⟩ := (((pk p g n X U hp ζ _ pz _ _ _ h'.1 h'.1).2 _ (hz z z') h').2.1 c cy).2
  obtain ⟨V, hV⟩ := (fa p g n X O hp ζ W pz W ρ ρ rh rh).2.2.1
  obtain ⟨V', hV'⟩ := (fa p g n X O hp ζ _ pz W _ ρ P'.2.1.1 rh).2.2.1
  have i1 : U ⊓ V ⊓ V' ≤ U := inf_le_left.trans inf_le_left
  have i2 := i1.trans o
  obtain ⟨x, x1, x2⟩ := hV (U ⊓ V ⊓ V') (le_inf i2 (inf_le_left.trans inf_le_right)) si.1
  obtain ⟨x', x3, x4⟩ := hV' (U ⊓ V ⊓ V') (le_inf i2 inf_le_right) ((nontrivial_dual_iff ℂ_[p]).2 si'.1)
  generalize U ⊓ V ⊓ V' = Y at *
  refine s3_sum (s := S) (d := fun b y => (b - 1) • d b y) (fun b m => ?_) fun y m => ?_
  · obtain rfl | b1 := eq_or_ne b 1
    · exact ⟨0, by simp⟩
    obtain ⟨f, q⟩ := (fa p g n X U hp ζ _ pz _ _ _ h'.1 h'.1).2.1 Y i1 _ (k b m).2.1 (s3_core pz hp k3 k4 fa pk v2 v3 cf (T' Y i2).1 (T Y i2).1 (T' Y i2).2 (T Y i2).2.1
      (fun _ q => hasNoTrivialFactor_of_isSimpleOnOpenSubgroups si' C _ (q.trans i2)) (fun _ q => hasNoTrivialFactor_of_isSimpleOnOpenSubgroups si B _ (q.trans i2)) (A Y i2) (fun f q => by_contra fun f0 => by
        let E := LinearEquiv.ofBijective f (s3_bij si' si i2 q f0)
        have := A Y i2 E.symm.toLinearMap fun y m w => E.injective (((E.apply_symm_apply _).trans (congrArg _ (E.apply_symm_apply w).symm)).trans (q y m _).symm)
        exact f0 (LinearMap.ext fun w => (congrArg f ((E.symm_apply_apply w).symm.trans (LinearMap.congr_fun this _))).trans f.map_zero))
      x1 x2 (x3 0) (fun q => by simpa using x4 ![1, 0] (by simpa using q)) (k b m).1 b1 (s3_cm hp k3 (k b m).2.1 i1) fun l y o => (k b m).2.2 l y (i1 o))
    exact ⟨(b - 1) • f, fun y m => by rw [map_smul, ← smul_sub, ← q y m]⟩
  simp only [Tr_unique_on pz tr (isTransform_sum fun β m => (k β m).2.2) e y m, e y m, map_sum, ← Finset.sum_sub_distrib, map_smul, unit_end_inv_apply_val, sub_smul, one_smul]
end ProPGrothendieck.IR.J2
