import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.CuspNormalizer

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Module
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension)
open ProPGrothendieck.CuspidalExtension (KernelConj)
section
open Polynomial
variable {C W Q : Type} [Field C] [AddCommGroup W] [Module C W] [AddCommGroup Q] [Module C Q]
theorem finite_of_module_finite_end (h : Module.Finite C (End C W)) : Module.Finite C W := by
  obtain _ | _ := subsingleton_or_nontrivial W
  · infer_instance
  obtain ⟨w, w0⟩ := exists_ne (0 : W)
  obtain ⟨l, o⟩ := not_forall.1 (mt (forall_dual_apply_eq_zero_iff C w).1 w0)
  exact .of_surjective (LinearMap.applyₗ w : End C W →ₗ[C] W) fun x => ⟨l.smulRight ((l w)⁻¹ • x), smul_inv_smul₀ o x⟩
theorem map_aeval_of_intertwining₃ (π : W →ₗ[C] Q) {N : End C W} {θ : End C Q} (h : ∀ w, π (N w) = θ (π w)) (P : C[X]) (w : W) : π (aeval N P w) = aeval θ P (π w) := by
  induction P using Polynomial.induction_on generalizing w with
  | C a => simp
  | add _ _ a b => simp [a, b]
  | monomial n a i => rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval θ), aeval_X, aeval_X, End.mul_apply, End.mul_apply, i, h]
theorem exists_semisimple_commuting_lift [Module.Finite C Q] (π : W →ₗ[C] Q) {z : End C W} {t φ : End C Q} (s : φ.IsSemisimple) (c : Commute φ t) (f k : Q →ₗ[C] W) (h1 : ∀ x, z (k x) = f (t x) - z (f x)) (h2 : ∀ x, z (k x) = k (t (φ x)))
    (h3 : ∀ x, π (k x) = 0) (h4 : ∀ x, π (f x) = φ x - x) : ∃ e a : End C Q, (∀ b, Commute φ b → Commute e b ∧ Commute a b) ∧ ∀ F, F = f ∘ₗ e + k ∘ₗ a →
      (∀ x, z (F x) = F (t x) ∧ π (F x) = φ x - x) ∧ End.IsSemisimple (F ∘ₗ π) := by
  obtain ⟨θ, rfl⟩ : ∃ θ, φ = θ + 1 := ⟨φ - 1, by simp⟩
  have q := ((End.isSemisimple_sub_algebraMap_iff (μ := 1)).2 s).minpoly_squarefree
  rw [map_one, add_sub_cancel_right] at q
  obtain ⟨R, r1, r2⟩ : ∃ R, Squarefree (X * R) ∧ θ * aeval θ R = 0 := by
    by_cases d : X ∣ minpoly C θ
    · obtain ⟨R, e⟩ := d
      exact ⟨R, e ▸ q, by simpa [e] using minpoly.aeval C θ⟩
    · exact ⟨_, squarefree_mul_iff.2 ⟨(irreducible_X.isRelPrime_iff_not_dvd).2 d, irreducible_X.squarefree, q⟩, by simp⟩
  have r0 : R.coeff 0 ≠ 0 := fun o => not_isUnit_X (r1 X (mul_dvd_mul_left _ (X_dvd_iff.2 o)))
  have cm : ∀ b (P : C[X]), Commute θ b → Commute (aeval θ P) b := fun b P o => LinearMap.ext fun w => (map_aeval_of_intertwining₃ b (fun w => (LinearMap.congr_fun o w).symm) P w).symm
  obtain ⟨g, g1, g2⟩ : ∃ g : End C Q, (∀ b, Commute θ b → Commute g b) ∧ θ * (θ * g) = θ := ⟨-(R.coeff 0)⁻¹ • aeval θ R.divX, fun b o => (cm b _ o).smul_left _, by
    rw [← X_mul_divX_add R, map_add, map_mul, aeval_X, aeval_C, mul_add, ← Algebra.commutes, ← Algebra.smul_def, add_eq_zero_iff_eq_neg] at r2
    rw [mul_smul_comm, mul_smul_comm, r2, neg_smul_neg, inv_smul_smul₀ r0]⟩
  have g3 := (g1 θ (.refl _)).eq
  have m : ∀ b, Commute (θ + 1) b → Commute (θ * g) b ∧ Commute ((θ + 1) * g * (θ * g)) b := fun b o =>
    have o' : Commute θ b := by simpa using o.sub_left (Commute.one_left b)
    ⟨o'.mul_left (g1 b o'), (o.mul_left (g1 b o')).mul_left (o'.mul_left (g1 b o'))⟩
  have e1 : (θ + 1) * ((θ + 1) * g * (θ * g)) = (θ + 1) * (θ * g) + (θ + 1) * g * (θ * g) := by
    rw [add_mul θ, one_mul, add_left_inj, ← mul_assoc, ← mul_assoc θ, ((Commute.refl θ).add_right (.one_right θ)).eq, mul_assoc _ θ, mul_assoc (θ + 1), ← g3, mul_assoc g, g3, g2, g3]
  have e2 : θ * g * aeval θ R = 0 := by rw [← g3, mul_assoc, r2, mul_zero]
  refine ⟨_, _, m, ?_⟩
  obtain ⟨m1, m2⟩ := m t c
  generalize (θ + 1) * g = b at *
  generalize θ * g = e at *
  rintro F rfl
  have p : ∀ x, π ((f ∘ₗ e + k ∘ₗ (b * e)) x) = θ x := fun x => by simpa [h3, h4] using LinearMap.congr_fun g2 x
  refine ⟨fun x => ⟨?_, by rw [p]; simp⟩, End.isSemisimple_of_squarefree_aeval_eq_zero r1 (LinearMap.ext fun w => ?_)⟩
  · have a1 : e (t x) = t (e x) := LinearMap.congr_fun m1 x
    have a2 : (b * e) (t x) = t ((b * e) x) := LinearMap.congr_fun m2 x
    have a3 : (θ + 1) ((b * e) x) = (θ + 1) (e x) + (b * e) x := LinearMap.congr_fun e1 x
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, a1, a2, map_add z, h2, a3, map_add, map_add, ← h2, h1]
    abel
  have : e (aeval θ R (π w)) = 0 := LinearMap.congr_fun e2 _
  rw [map_mul, aeval_X, End.mul_apply, LinearMap.comp_apply, map_aeval_of_intertwining₃ π (θ := θ) fun w => p _]
  simp [this]
end
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {X : HyperbolicMarkedExtension p g n} {ζ : (X.E → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} {O O' : OpenSubgroup X.F} {W K Q : Type} [AddCommGroup W] [Module ℂ_[p] W] [AddCommGroup K] [Module ℂ_[p] K] [AddCommGroup Q] [Module ℂ_[p] Q]
  {ρ : X.F → End ℂ_[p] W} {σ : X.F → End ℂ_[p] K} {τ : X.F → End ℂ_[p] Q} {z φ : (End ℂ_[p] W)ˣ} {u : (End ℂ_[p] K)ˣ} {t : (End ℂ_[p] Q)ˣ} {c c' d d' : X.F → W} {i : K →ₗ[ℂ_[p]] W} {π : W →ₗ[ℂ_[p]] Q}
theorem isTransform_map (π : W →ₗ[ℂ_[p]] Q) (h : Tr ζ O c c') : Tr ζ O (fun y => π (c y)) fun y => π (c' y) := fun l => h (l ∘ₗ π)
theorem isTransform_sub (h : Tr ζ O c c') (k : Tr ζ O d d') : Tr ζ O (fun y => c y - d y) fun y => c' y - d' y := fun l y m => by
  rw [map_sub, h l y m, k l y m, ← Pi.sub_apply, ← map_sub]
  exact congrArg (FunctionalOperator ζ · y) (funext fun _ => by simp)
theorem isTransform_sum {s : Finset ℂ_[p]} {c c' : ℂ_[p] → X.F → W} (h : ∀ b ∈ s, Tr ζ O (c b) (c' b)) : Tr ζ O (fun y => ∑ b ∈ s, c b y) fun y => ∑ b ∈ s, c' b y := fun l y m => by
  rw [map_sum, Finset.sum_congr rfl fun b o => h b o l y m, ← Finset.sum_apply, ← map_sum]
  exact congrArg (FunctionalOperator ζ · y) (funext fun _ => by simp)
theorem isAdmissibleFunction_map [Module.Finite ℂ_[p] Q] (π : W →ₗ[ℂ_[p]] Q) (h : IsAdmissibleFunction O c) : IsAdmissibleFunction O fun y => π (c y) := ⟨‹_›, h.2.imp fun _ o => ⟨o.1, fun l => o.2 (l ∘ₗ π)⟩⟩
theorem unit_end_inv_apply_val (z : (End ℂ_[p] W)ˣ) (w : W) : z.inv (z.1 w) = w := LinearMap.congr_fun z.inv_val w
theorem unit_end_val_apply_inv (z : (End ℂ_[p] W)ˣ) (w : W) : z.1 (z.inv w) = w := LinearMap.congr_fun z.val_inv w
theorem Pr_mul_of_commute_semisimple (h : IsSemisimpleConjugatingPair ζ O ρ z) (s : φ.1.IsSemisimple) (a : Commute φ z) (b : ∀ y ∈ O, Commute φ.1 (ρ y)) : IsSemisimpleConjugatingPair ζ O ρ (z * φ) :=
  have := finite_of_module_finite_end h.1.1.1
  ⟨h.1, h.2.1.mul_of_commute a.symm.units_val s, fun l y m => (congrArg l (by simp [mul_assoc, (b y m).left_comm])).trans (h.2.2 l y m)⟩
variable (O ρ z τ t π) in
def isMapOfPairs : Prop := (∀ w, π (z.1 w) = t.1 (π w)) ∧ ∀ y ∈ O, ∀ w, π (ρ y w) = τ y (π w)
theorem isMapOfPairs.inv (h : isMapOfPairs O ρ τ z t π) (w : W) : π (z.inv w) = t.inv (π w) := by rw [← unit_end_inv_apply_val t (π _), ← h.1, unit_end_val_apply_inv]
theorem isMapOfPairs.l (h : isMapOfPairs O ρ τ z t π) (o : O' ≤ O) : isMapOfPairs O' (hm τ σ) (hm ρ σ) (hz t u) (hz z u) (LinearMap.lcomp _ K π) :=
  ⟨fun f => LinearMap.ext fun w => congrArg (fun x => u.1 (f x)) (h.inv w).symm, fun y m f => LinearMap.ext fun w => congrArg (fun x => σ y (f x)) (h.2 _ (o (inv_mem m)) w).symm⟩
theorem isMapOfPairs.r (h : isMapOfPairs O ρ τ z t π) (o : O' ≤ O) : isMapOfPairs O' (hm σ ρ) (hm σ τ) (hz u z) (hz u t) (LinearMap.llcomp _ K W Q π) :=
  ⟨fun _ => LinearMap.ext fun _ => h.1 _, fun y m _ => LinearMap.ext fun _ => h.2 y (o m) _⟩
variable (pz : IsSemisimplePoint ζ)
include pz
theorem Tr_unique_on (h : Tr ζ O c c') (k : Tr ζ O d d') (e : ∀ y ∈ O, c y = d y) : ∀ y ∈ O, c' y = d' y := fun y m => sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff ℂ_[p] _).1 fun l =>
  (isTransform_sub h k l y m).trans (pz.2.1 _ (Filter.Eventually.mono ((O.isOpen.preimage (CuspidalExtension.continuous_kernelConj_apply X.M continuous_id continuous_const)).mem_nhds (by simpa using m)) fun _ o => (congrArg l (sub_eq_zero.2 (e _ o))).trans l.map_zero)))
theorem Tr_const₂ (w : W) : Tr ζ O (fun _ => w) fun _ => w := fun l y _ => by
  show _ = ζ fun _ => l w
  rw [show (fun _ => l w) = l w • (1 : X.E → ℂ_[p]) by ext; simp, map_smul, pz.1, smul_eq_mul, mul_one]
theorem isTransform_coboundary (h : IsSemisimpleConjugatingPair ζ O ρ z) (w : W) : Tr ζ O (fun y => ρ y w - w) fun y => z.1 (ρ y (z.inv w)) - w := isTransform_sub (isTransform_map (LinearMap.applyₗ w) h.2.2) (Tr_const₂ pz w)
theorem fixed_inv_of_isSemisimpleConjugatingPair (h : IsSemisimpleConjugatingPair ζ O ρ z) {w : W} (e : ∀ y ∈ O, ρ y w = w) : ∀ y ∈ O, ρ y (z.inv w) = z.inv w := fun y m => by
  rw [← unit_end_inv_apply_val z (ρ y _), sub_eq_zero.1 (Tr_unique_on pz (isTransform_coboundary pz h w) (Tr_const₂ pz 0) (fun y m => sub_eq_zero.2 (e y m)) y m)]
theorem transform_sub_eq_coboundary_of_mem_range (h : IsInnerPart ζ O σ u) (E : isMapOfPairs O σ ρ u z i) (j : Function.Injective i) (o : O' ≤ O) (a : IsAdmissibleCocycle O' ρ c) (b : Tr ζ O' c c') (v : ∀ y ∈ O', ∃ k, i k = c y) :
    ∃ k, ∀ y ∈ O', z.inv (c' y) - c y = ρ y (i k) - i k := by
  have := finite_of_module_finite_end h.1.1.1.1
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 j)
  have e : ∀ y ∈ O', i (r (c y)) = c y := fun y m => (v y m).elim fun k q => by rw [← q, show r (i k) = k from LinearMap.congr_fun hr k]
  refine (h.2 O' o _ _ ⟨isAdmissibleFunction_map r a.1, fun x m y m' => j ?_⟩ (isTransform_map r b)).imp fun k q y m => ?_
  · rw [map_add, E.2 x (o m), e _ (mul_mem m m'), e x m, e y m', a.2 x m y m']
  rw [← E.2 y (o m), ← map_sub, ← q y m, map_sub, E.inv, e y m, Tr_unique_on pz (isTransform_map i (isTransform_map r b)) b e y m]
variable (hp : p ≠ 2) (k3 : ProPGrothendieck.IR.J2.K3) (pk : ProPGrothendieck.IR.J2.ConjugatingPairFirstFacts)
include hp k3
omit pz in
theorem Cy_sub_coboundary (h : IsAdmissibleRepresentation₂ O ρ) (o : O' ≤ O) (a : IsAdmissibleCocycle O' ρ c) (w : W) : IsAdmissibleCocycle O' ρ fun y => c y - (ρ y w - w) := by
  have := finite_of_module_finite_end h.1.1
  have s : ∀ {c d : X.F → W}, IsAdmissibleFunction O' c → IsAdmissibleFunction O' d → IsAdmissibleFunction O' fun y => c y - d y := fun {c d} a b => isAdmissibleFunction_map (LinearMap.fst _ W W - LinearMap.snd _ W W) (((k3 p g n X O' hp W W W c d).2 a).2.2.2.2 b).1
  refine ⟨s a.1 (s (isAdmissibleFunction_map (LinearMap.applyₗ w) (((k3 p g n X O hp _ W W ρ c).2 h.1).1 O' o)) ((k3 p g n X O' hp W W W c c).1 _ (.inl (.const w)))), fun x m y m' => ?_⟩
  simp only [a.2 x m y m', h.2.2 x (o m) y (o m'), map_sub, End.mul_apply]
  abel
include pk
omit k3 in
theorem Pr_mono_and_Pi_iff (h : IsSemisimpleConjugatingPair ζ O ρ z) (o : O' ≤ O) : IsSemisimpleConjugatingPair ζ O' ρ z ∧ (IsInnerPart ζ O' ρ z ↔ IsInnerPart ζ O ρ z) := ((pk p g n X O hp ζ W pz W ρ ρ h.1 h.1).2 z z h).2.2.1 O' o
omit k3 in
theorem Pr_hm_hz (h : IsSemisimpleConjugatingPair ζ O ρ z) (k : IsSemisimpleConjugatingPair ζ O τ t) : IsSemisimpleConjugatingPair ζ O (hm ρ τ) (hz z t) := ((pk p g n X O hp ζ W pz Q ρ τ h.1 k.1).2 z t h).1 k
theorem isInnerPart_of_exact (h : IsSemisimpleConjugatingPair ζ O ρ z) (a : IsInnerPart ζ O σ u) (b : IsInnerPart ζ O τ t) (E : isMapOfPairs O σ ρ u z i) (F : isMapOfPairs O ρ τ z t π) (j : Function.Injective i) (s : Function.Surjective π) (x : ∀ w, π w = 0 → ∃ k, i k = w) : IsInnerPart ζ O ρ z := by
  refine ⟨h, fun O' o c c' cy tr => ?_⟩
  have h' := (Pr_mono_and_Pi_iff pz hp pk h o).1
  have := finite_of_module_finite_end b.1.1.1.1
  obtain ⟨S, d, e, k⟩ := (((pk p g n X O' hp ζ W pz W ρ ρ h'.1 h'.1).2 z z h').2.1 c cy).2
  have : ∀ β, ∃ w, β ∈ S → ∀ y ∈ O', (β - 1) • d β y = ρ y w - w := fun β => by
    by_cases q : β ∈ S ∧ β ≠ 1
    · obtain ⟨-, k1, k2⟩ := k β q.1
      obtain ⟨v, f⟩ := b.2 O' o _ _ ⟨isAdmissibleFunction_map π k1.1, fun x m y m' => by rw [k1.2 x m y m', map_add, F.2 x (o m)]⟩ (isTransform_map π k2)
      obtain ⟨w, r⟩ := s ((β - 1)⁻¹ • v)
      obtain ⟨l, f⟩ := transform_sub_eq_coboundary_of_mem_range pz a E j o (Cy_sub_coboundary hp k3 h.1 o k1 w) (isTransform_sub k2 (isTransform_coboundary pz h' w)) fun y m => x _ (by
        have := f y m
        simp only [map_smul, F.1, unit_end_inv_apply_val] at this
        rw [map_sub, map_sub, F.2 y (o m), r, map_smul, ← smul_sub, ← this, sub_eq_zero, eq_inv_smul_iff₀ (sub_ne_zero.2 q.2), sub_smul, one_smul])
      refine ⟨i l + z.inv w - w, fun _ y m => ?_⟩
      have := f y m
      simp only [map_smul, map_sub, map_add, unit_end_inv_apply_val] at this ⊢
      linear_combination (norm := module) this
    · exact ⟨0, fun m y _ => by simp [not_not.1 (not_and.1 q m)]⟩
  choose w hw using this
  refine ⟨∑ β ∈ S, w β, fun y m => ?_⟩
  simp only [Tr_unique_on pz tr (isTransform_sum fun β m => (k β m).2.2) e y m, e y m, map_sum, ← Finset.sum_sub_distrib, map_smul, unit_end_inv_apply_val]
  exact Finset.sum_congr rfl fun β q => by rw [← hw β q y m, sub_smul, one_smul]
theorem exists_semisimple_unit_lift_of_ends {ψ : (End ℂ_[p] Q)ˣ} (h : IsSemisimpleConjugatingPair ζ O ρ z) (h' : IsSemisimpleConjugatingPair ζ O τ t) (a : IsInnerPart ζ O σ u) (b : IsInnerPart ζ O τ (t * ψ)) (H : IsInnerPart ζ O (hm τ σ) (hz (t * ψ) u)) (s1 : ψ.1.IsSemisimple) (s2 : Commute ψ t) (s3 : ∀ y ∈ O, Commute ψ.1 (τ y))
    (E : isMapOfPairs O σ ρ u z i) (F : isMapOfPairs O ρ τ z t π) (j : Function.Injective i) (s : Function.Surjective π) (x : ∀ w, π w = 0 ↔ ∃ k, i k = w) :
    ∃ φ : (End ℂ_[p] W)ˣ, φ.1.IsSemisimple ∧ Commute φ z ∧ (∀ y ∈ O, Commute φ.1 (ρ y)) ∧ (∀ k, φ.1 (i k) = i k) ∧ ∀ w, π (φ.1 w) = ψ.1 (π w) := by
  have := finite_of_module_finite_end h.1.1.1
  have := finite_of_module_finite_end h'.1.1.1
  have P := Pr_hm_hz pz hp pk h' h
  have x0 : ∀ k, π (i k) = 0 := fun k => (x _).2 ⟨k, rfl⟩
  have ti : ∀ y ∈ O, ∀ q, τ y (τ y⁻¹ q) = q := fun y m q => by rw [← End.mul_apply, ← h'.1.2.2 y m _ (inv_mem m), mul_inv_cancel, h'.1.2.1]; rfl
  have M : ∀ f : Q →ₗ[ℂ_[p]] W, (∀ y ∈ O, hm τ ρ y f = f) → ∀ y ∈ O, ∀ q, f (τ y q) = ρ y (f q) := fun f e y m q => by
    have := ti _ (inv_mem m) q
    rw [inv_inv] at this
    exact (LinearMap.congr_fun (e y m) _).symm.trans (congrArg (fun v => ρ y (f v)) this)
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 j)
  have ir : ∀ w, π w = 0 → i (r w) = w := fun w o => ((x w).1 o).elim fun k q => by rw [← q, show r (i k) = k from LinearMap.congr_fun hr k]
  obtain ⟨v, hv⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 s)
  replace hv : ∀ q, π (v q) = q := LinearMap.congr_fun hv
  obtain ⟨l, hl⟩ := transform_sub_eq_coboundary_of_mem_range pz H (E.r le_rfl) (fun f f' e => LinearMap.ext fun q => j (LinearMap.congr_fun e q)) le_rfl (Cy_sub_coboundary hp k3 P.1 le_rfl (c := fun _ => 0)
    ⟨isAdmissibleFunction_map (0 : _ →ₗ[ℂ_[p]] _) P.1.1, by simp⟩ v) (isTransform_sub (Tr_const₂ pz 0) (isTransform_coboundary pz P v)) fun y m => ⟨r ∘ₗ _, LinearMap.ext fun q => ir _ (by
      show π (0 - (ρ y (v (τ y⁻¹ q)) - v q)) = 0
      simp [F.2 y m, hv, ti y m])⟩
  obtain ⟨f, hf⟩ : ∃ f : Q →ₗ[ℂ_[p]] W, ∀ q, f q = z.inv (v (t.1 (ψ.1 q))) - v q + i (l q) := ⟨z.inv ∘ₗ v ∘ₗ t.1 ∘ₗ ψ.1 - v + i ∘ₗ l, fun _ => rfl⟩
  have f1 : ∀ y ∈ O, hm τ ρ y f = f := fun y m => LinearMap.ext fun q => by
    have : z.inv (0 - (z.1 (ρ y (z.inv (v (t.1 (τ y⁻¹ (t.inv (t.1 (ψ.1 q)))))))) - v (t.1 (ψ.1 q)))) - (0 - (ρ y (v (τ y⁻¹ q)) - v q)) = ρ y (i (l (τ y⁻¹ q))) - i (l q) := LinearMap.congr_fun (hl y m) q
    show ρ y (f (τ y⁻¹ q)) = f q
    simp only [hf, map_sub, map_add, map_zero, unit_end_inv_apply_val, show ψ.1 (τ y⁻¹ q) = τ y⁻¹ (ψ.1 q) from LinearMap.congr_fun (s3 _ (inv_mem m)) q] at this ⊢
    linear_combination (norm := module) -this
  have f2 : ∀ q, π (f q) = ψ.1 q - q := fun q => by simp only [hf, map_add, map_sub, x0, F.inv, hv, unit_end_inv_apply_val, add_zero]
  obtain ⟨k, hk, k1⟩ : ∃ k : Q →ₗ[ℂ_[p]] W, (∀ q, k q = z.inv (f (t.1 q)) - f q) ∧ ∀ y ∈ O, hm τ ρ y k = k := ⟨(hz t z).inv f - f, fun _ => rfl, fun y m => by rw [map_sub, fixed_inv_of_isSemisimpleConjugatingPair pz P f1 y m, f1 y m]⟩
  have k2 : ∀ q, π (k q) = 0 := fun q => by rw [hk, map_sub, F.inv, f2, f2, show ψ.1 (t.1 q) = t.1 (ψ.1 q) from LinearMap.congr_fun s2.units_val q, map_sub, unit_end_inv_apply_val, unit_end_inv_apply_val, sub_self]
  have k4 := (((pk p g n X O hp ζ Q pz K τ σ h'.1 a.1.1).2 _ u b.1).2.2.2 (r ∘ₗ k) (fun y m => LinearMap.ext fun q => j (by
    simp only [LinearMap.comp_apply, E.2 y m, ir _ (k2 _)]; exact M k k1 y m q)) b).1 a
  obtain ⟨e, d, c1, c2⟩ := exists_semisimple_commuting_lift π (z := z.1) s1 s2.units_val f k (fun q => by rw [hk, map_sub, unit_end_val_apply_inv]) (fun q => by
    rw [← ir _ (k2 q), ← E.1, ← ir _ (k2 (t.1 _))]; exact congrArg i (LinearMap.congr_fun k4 q).symm) k2 f2
  obtain ⟨c2, c3⟩ := c2 _ rfl
  have c4 : ∀ y ∈ O, ∀ q, (f ∘ₗ e + k ∘ₗ d) (τ y q) = ρ y ((f ∘ₗ e + k ∘ₗ d) q) := fun y m q => by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, ← M f f1 y m, ← M k k1 y m]
    exact congrArg₂ (f · + k ·) (LinearMap.congr_fun (c1 _ (s3 y m)).1 q) (LinearMap.congr_fun (c1 _ (s3 y m)).2 q)
  generalize f ∘ₗ e + k ∘ₗ d = G at *
  have c5 : ∀ w, π ((G ∘ₗ π + 1 : End ℂ_[p] W) w) = ψ.1 (π w) := fun w => by simp [(c2 _).2]
  obtain ⟨φ, q⟩ := (LinearMap.isUnit_iff_ker_eq_bot (G ∘ₗ π + 1 : End ℂ_[p] W)).2 (LinearMap.ker_eq_bot'.2 fun w o => by
    have : π w = 0 := by rw [← unit_end_inv_apply_val ψ (π w), ← c5, o, map_zero, map_zero]
    simpa [this] using o)
  exact ⟨φ, (End.isSemisimple_sub_algebraMap_iff (μ := 1)).1 (by simpa [q] using c3), Units.ext (LinearMap.ext fun w => by simp [q, (c2 _).1, F.1]),
    fun y m => LinearMap.ext fun w => by simp [q, F.2 y m, c4 y m], fun k => by simp [q, x0], q ▸ c5⟩
omit pz hp k3 pk
variable (ζ O ρ z) in
def isInnerOnSimpleHoms : Prop := IsInnerPart ζ O ρ z ∧ ∀ O' ≤ O, ∀ (K : Type) [AddCommGroup K] [Module ℂ_[p] K] (σ : X.F → End ℂ_[p] K) u, IsSimpleOnOpenSubgroups O' σ → P2 ζ O' σ u → IsInnerPart ζ O' (hm ρ σ) (hz z u)
variable (ζ O ρ z) in
def isInnerOnInnerHoms : Prop := isInnerOnSimpleHoms ζ O ρ z ∧ ∀ O' ≤ O, ∀ (K : Type) [AddCommGroup K] [Module ℂ_[p] K] (σ : X.F → End ℂ_[p] K) u, isInnerOnSimpleHoms ζ O' σ u → IsInnerPart ζ O' (hm σ ρ) (hz u z)
theorem isInnerPart_of_subsingleton [Subsingleton W] (h : IsSemisimpleConjugatingPair ζ O ρ z) : IsInnerPart ζ O ρ z := ⟨h, fun _ _ _ _ _ _ => ⟨0, fun _ _ => Subsingleton.elim _ _⟩⟩
include pz hp pk
theorem innerOnSimpleHoms_mono (h : isInnerOnSimpleHoms ζ O ρ z) (o : O' ≤ O) : isInnerOnSimpleHoms ζ O' ρ z := ⟨(Pr_mono_and_Pi_iff pz hp pk h.1.1 o).2.2 h.1, fun V q => h.2 V (q.trans o)⟩
theorem Si_and_P2_mono (a : IsSimpleOnOpenSubgroups O σ) (b : P2 ζ O' σ u) (o : O' ≤ O) {V} (q : V ≤ O') : IsSimpleOnOpenSubgroups V σ ∧ P2 ζ V σ u :=
  ⟨⟨a.1, (Pr_mono_and_Pi_iff pz hp pk b.1.1 q).1.1, fun _ r => a.2.2 _ (r.trans (q.trans o))⟩, (Pr_mono_and_Pi_iff pz hp pk b.1.1 q).2.2 b.1, (Pr_mono_and_Pi_iff pz hp pk b.2.1 q).2.2 b.2⟩
include k3
theorem innerOnInnerHoms_of_extension (h : IsSemisimpleConjugatingPair ζ O ρ z) (a : isInnerOnInnerHoms ζ O σ u) (b : isInnerOnInnerHoms ζ O τ t) (E : isMapOfPairs O σ ρ u z i) (F : isMapOfPairs O ρ τ z t π) (j : Function.Injective i) (s : Function.Surjective π) (x : ∀ w, π w = 0 → ∃ k, i k = w) : isInnerOnInnerHoms ζ O ρ z := by
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 j)
  obtain ⟨v, hv⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 s)
  replace hr : ∀ q, r (i q) = q := LinearMap.congr_fun hr
  replace hv : ∀ q, π (v q) = q := LinearMap.congr_fun hv
  refine ⟨⟨isInnerPart_of_exact pz hp k3 pk h a.1.1 b.1.1 E F j s x, fun V o L _ _ κ w c d => isInnerPart_of_exact pz hp k3 pk (Pr_hm_hz pz hp pk (Pr_mono_and_Pi_iff pz hp pk h o).1 d.1.1) (b.1.2 V o L κ w c d) (a.1.2 V o L κ w c d) (F.l o) (E.l o)
    (LinearMap.lcomp_injective_of_surjective π s) (fun f => ⟨f ∘ₗ r, LinearMap.ext fun q => congrArg f (hr q)⟩) fun f e => ⟨f ∘ₗ v, LinearMap.ext fun q => ?_⟩⟩,
    fun V o L _ _ κ w c => isInnerPart_of_exact pz hp k3 pk (Pr_hm_hz pz hp pk c.1.1 (Pr_mono_and_Pi_iff pz hp pk h o).1) (a.2 V o L κ w c) (b.2 V o L κ w c) (E.r o) (F.r o)
    (fun f f' e => LinearMap.ext fun q => j (LinearMap.congr_fun e q)) (fun f => ⟨v ∘ₗ f, LinearMap.ext fun q => hv _⟩) fun f e => ⟨r ∘ₗ f, LinearMap.ext fun q => ?_⟩⟩
  · obtain ⟨k, e'⟩ := x (v (π q) - q) (by simp [hv])
    exact sub_eq_zero.1 ((map_sub f _ _).symm.trans (e' ▸ LinearMap.congr_fun e k))
  obtain ⟨k, e'⟩ := x (f q) (LinearMap.congr_fun e q)
  show i (r (f q)) = f q
  rw [← e', hr]
theorem exists_semisimple_unit_isInnerOnInnerHoms (s2 : ProPGrothendieck.IR.J2.S2) (s3 : ProPGrothendieck.IR.J2.S3) (su : ProPGrothendieck.IR.J2.SU) (cf : TracesAreFixed ζ) (N : ℕ) : ∀ (W : Type) [AddCommGroup W] [Module ℂ_[p] W] O (ρ : X.F → End ℂ_[p] W) z, finrank ℂ_[p] W = N → IsSemisimpleConjugatingPair ζ O ρ z →
    ∃ O' ≤ O, ∃ φ : (End ℂ_[p] W)ˣ, φ.1.IsSemisimple ∧ Commute φ z ∧ (∀ y ∈ O', Commute φ.1 (ρ y)) ∧ isInnerOnInnerHoms ζ O' ρ (z * φ) := by
  induction N using Nat.strong_induction_on with | _ N ih =>
  intro W _ _ O ρ z d h
  obtain _ | _ := subsingleton_or_nontrivial W
  · refine ⟨O, le_rfl, 1, End.isSemisimple_id, .one_left _, fun _ _ => .one_left _, ?_⟩
    rw [mul_one]
    exact ⟨⟨isInnerPart_of_subsingleton h, fun V o L _ _ κ w _ d => isInnerPart_of_subsingleton (Pr_hm_hz pz hp pk (Pr_mono_and_Pi_iff pz hp pk h o).1 d.1.1)⟩, fun V o L _ _ κ w c => isInnerPart_of_subsingleton (Pr_hm_hz pz hp pk c.1.1 (Pr_mono_and_Pi_iff pz hp pk h o).1)⟩
  have := finite_of_module_finite_end h.1.1.1
  obtain ⟨O₁, o1, K, σ, u, a1, a2, a3, τ, t, b1, b2⟩ := su p g n X O hp ζ W pz ρ cf z h ‹_›
  obtain ⟨O₂, o2, u', a4⟩ := s2 p g n X O₁ hp ζ K pz σ cf a1
  have := a1.1
  obtain ⟨s, hs⟩ := (Algebra.IsCentral.mem_center_iff ℂ_[p] (x := (u⁻¹ * u').1)).1 (Subalgebra.mem_center_iff.2 fun b => by
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ c d => by rw [add_mul, mul_add, c, d]) (fun _ _ _ c => by rw [smul_mul_assoc, mul_smul_comm, c]) ((a1.2.2 O₂ o2).ge trivial : b ∈ _)
    rintro _ ⟨y, m, rfl⟩
    simpa [mul_assoc] using congrArg (u⁻¹.1 * · * u'.1) (Tr_unique_on pz (Pr_mono_and_Pi_iff pz hp pk a2 o2).1.2.2 a4.1.1.2.2 (fun _ _ => rfl) y m))
  have s0 : s ≠ 0 := fun o => (u⁻¹ * u').ne_zero (by rw [hs, o, map_zero])
  have A : ∀ (V : Type) [AddCommGroup V] [Module ℂ_[p] V], ∃ A : (End ℂ_[p] V)ˣ, (∀ w, A.1 w = s • w) ∧ A.1.IsSemisimple ∧ (∀ b, Commute A.1 b) ∧ ∀ b, Commute A b := fun V _ _ =>
    ⟨Units.map (algebraMap ℂ_[p] _).toMonoidHom (.mk0 s s0), fun _ => rfl, End.IsSemisimple_smul s End.isSemisimple_id, Algebra.commutes s, fun b => Units.ext (Algebra.commutes s b.1)⟩
  obtain ⟨B, c1, c2, c3, c4⟩ := A (W ⧸ K)
  obtain ⟨A, e1, e2, e3, e4⟩ := A W
  have b3 := Pr_mul_of_commute_semisimple (Pr_mono_and_Pi_iff pz hp pk b1 o2).1 c2 (c4 _) fun _ _ => c3 _
  obtain ⟨O₃, o3, ψ, f1, f2, f3, f4⟩ := ih _ (by rw [← d, ← K.finrank_quotient_add_finrank]; exact Nat.lt_add_of_pos_right finrank_pos) _ O₂ τ _ rfl b3
  have o := o3.trans o2
  have h' := Pr_mul_of_commute_semisimple (Pr_mono_and_Pi_iff pz hp pk h (o.trans o1)).1 e2 (e4 _) fun _ _ => e3 _
  have m := fun V q => Si_and_P2_mono pz hp pk a1 a4 o2 (V := V) (le_trans q o3)
  have E : isMapOfPairs O₃ σ ρ u' (z * A) K.subtype := ⟨fun w => by
    rw [← mul_inv_cancel_left u u', Units.val_mul, hs]
    exact (a3 _).1.trans (congrArg z.1 (e1 _).symm), fun y q w => (a3 w).2 y (o q)⟩
  have F : isMapOfPairs O₃ ρ τ (z * A) (t * B) K.mkQ := ⟨fun w => (b2 _).1.symm.trans (congrArg t.1 (by rw [e1, c1, map_smul])), fun y q w => ((b2 w).2 y (o q)).symm⟩
  have x : ∀ w, K.mkQ w = 0 ↔ ∃ k, K.subtype k = w := fun w => by simp
  obtain ⟨φ, g1, g2, g3, g4, g5⟩ := exists_semisimple_unit_lift_of_ends pz hp k3 pk h' (Pr_mono_and_Pi_iff pz hp pk b3 o3).1 (m _ le_rfl).2.1 f4.1.1 (f4.1.2 _ le_rfl _ σ u' (m _ le_rfl).1 (m _ le_rfl).2) f1 f2 f3 E F K.injective_subtype K.mkQ_surjective x
  refine ⟨O₃, o.trans o1, A * φ, e2.mul_of_commute (e3 _) g1, (e4 _).mul_left (by simpa using g2.mul_right (e4 φ).symm.inv_right), fun y q => (e3 _).mul_left (g3 y q), ?_⟩
  rw [← mul_assoc]
  exact innerOnInnerHoms_of_extension pz hp k3 pk (Pr_mul_of_commute_semisimple h' g1 g2 g3) ⟨⟨(m _ le_rfl).2.1, fun V q L _ _ κ w c d => s3 p g n X V hp ζ K pz L σ κ (m V q).1.2.1 c.2.1 u' w cf (m V q).1 c (m V q).2 d⟩,
    fun V q L _ _ κ w c => c.2 V le_rfl _ σ u' (m V q).1 (m V q).2⟩ f4 ⟨fun w => (E.1 w).trans (congrArg (z * A).1 (g4 w).symm), E.2⟩ ⟨fun w => (F.1 _).trans (congrArg (t * B).1 (g5 w)), F.2⟩
    K.injective_subtype K.mkQ_surjective fun w => (x w).1
omit pz hp k3 pk in
theorem auxiliaryStatement_of_steps (k3 : ProPGrothendieck.IR.J2.K3) (_ : ProPGrothendieck.IR.J2.K4) (_ : ProPGrothendieck.IR.J2.CocycleFaithfulRestrictionLifting) (pk : ProPGrothendieck.IR.J2.ConjugatingPairFirstFacts) (s2 : ProPGrothendieck.IR.J2.S2) (s3 : ProPGrothendieck.IR.J2.S3) (su : ProPGrothendieck.IR.J2.SU) : ProPGrothendieck.IR.J2.InnerPartExistsMultiplicative := by
  intro p _ g n X O hp ζ W _ _ pz W' _ _ ρ ρ' _ _ cf z
  have k : ∀ (W : Type) [AddCommGroup W] [Module ℂ_[p] W] O (ρ : X.F → End ℂ_[p] W) z, IsInnerPart ζ O ρ z → ∃ O' ≤ O, isInnerOnInnerHoms ζ O' ρ z := fun W _ _ O ρ z h => by
    obtain ⟨V, o, φ, -, -, -, a⟩ := exists_semisimple_unit_isInnerOnInnerHoms pz hp k3 pk s2 s3 su cf _ W O ρ z rfl h.1
    have b := a.1.1
    exact ⟨V, o, (show z * φ = z from Units.ext ((((pk p g n X V hp ζ W pz W ρ ρ b.1.1 b.1.1).2 _ z b.1).2.2.2 .id (fun _ _ => rfl) b).1 ((Pr_mono_and_Pi_iff pz hp pk h.1 o).2.2 h))) ▸ a⟩
  refine ⟨fun h => ?_, fun z' a b => ?_⟩
  · obtain ⟨V, o, φ, -, c, -, a⟩ := exists_semisimple_unit_isInnerOnInnerHoms pz hp k3 pk s2 s3 su cf _ W O ρ z rfl h
    exact ⟨V, o, _, a.1.1, (Commute.refl z).mul_left c⟩
  obtain ⟨V, o, c⟩ := k W' O ρ' z' b
  obtain ⟨V', o', d⟩ := k W V ρ z ((Pr_mono_and_Pi_iff pz hp pk a.1 o).2.2 a)
  exact (Pr_mono_and_Pi_iff pz hp pk (Pr_hm_hz pz hp pk a.1 b.1) (o'.trans o)).2.1 (c.2 V' o' W ρ z d.1)
end ProPGrothendieck.IR.J2
