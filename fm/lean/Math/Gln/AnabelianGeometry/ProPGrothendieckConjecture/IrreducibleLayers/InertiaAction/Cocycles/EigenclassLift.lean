import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Representations.MapOfPairs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.TraceFormGram

noncomputable section
namespace ProPGrothendieck.IR.J2
open Topology Module LinearMap
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension)
open ProPGrothendieck.CuspidalExtension (KernelConj)
theorem isSemisimple_prodMap {C W Q : Type} [Field C] [AddCommGroup W] [Module C W] [AddCommGroup Q] [Module C Q] [Module.Finite C W] [Module.Finite C Q] {f : End C W} {h : End C Q} (a : f.IsSemisimple) (b : h.IsSemisimple) :
    End.IsSemisimple (f.prodMap h : End C (W × Q)) := by
  obtain ⟨P, m, s, -, e⟩ := exists_squarefree_dvd_pow_of_ne_zero (mul_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := C) f)) (minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := C) h)))
  refine End.isSemisimple_of_squarefree_aeval_eq_zero s (LinearMap.ext fun w => Prod.ext ?_ ?_)
  · exact (map_aeval_of_intertwining₃ (fst C W Q) (θ := f) (fun _ => rfl) P w).trans (by rw [minpoly.dvd_iff.1 (a.minpoly_squarefree.isRadical m P ((dvd_mul_right _ _).trans e))]; rfl)
  · exact (map_aeval_of_intertwining₃ (snd C W Q) (θ := h) (fun _ => rfl) P w).trans (by rw [minpoly.dvd_iff.1 (b.minpoly_squarefree.isRadical m P ((dvd_mul_left _ _).trans e))]; rfl)
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {X : HyperbolicMarkedExtension p g n} {ζ : (X.E → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} {O O' : OpenSubgroup X.F} {W K Q : Type} [AddCommGroup W] [Module ℂ_[p] W] [AddCommGroup K] [Module ℂ_[p] K] [AddCommGroup Q] [Module ℂ_[p] Q]
  {ρ : X.F → End ℂ_[p] W} {σ : X.F → End ℂ_[p] K} {τ : X.F → End ℂ_[p] Q} {z : (End ℂ_[p] W)ˣ} {u : (End ℂ_[p] K)ˣ} {t : (End ℂ_[p] Q)ˣ} {c c' d d' : X.F → W} {i : K →ₗ[ℂ_[p]] W} {π : W →ₗ[ℂ_[p]] Q}
theorem s3_inv (h : IsAdmissibleRepresentation₂ O ρ) {y} (m : y ∈ O) (w : W) : ρ y (ρ y⁻¹ w) = w := by rw [← End.mul_apply, ← h.2.2 y m _ (inv_mem m), mul_inv_cancel, h.2.1]; rfl
theorem s3_inv' (h : IsAdmissibleRepresentation₂ O ρ) {y} (m : y ∈ O) (w : W) : ρ y⁻¹ (ρ y w) = w := by simpa using s3_inv h (inv_mem m) w
theorem s3_st (h : IsSimpleOnOpenSubgroups O ρ) (o : O' ≤ O) (S : Submodule ℂ_[p] W) (s : ∀ y ∈ O', ∀ w ∈ S, ρ y w ∈ S) : S = ⊥ ∨ S = ⊤ := irreducible_of_span_end_eq_top (h.2.2 O' o) S (by rintro _ ⟨y, m, rfl⟩; exact s y m)
theorem s3_all (h : IsSimpleOnOpenSubgroups O ρ) (o : O' ≤ O) (S : Submodule ℂ_[p] (End ℂ_[p] W)) (s : ∀ y ∈ O', ρ y ∈ S) (a : End ℂ_[p] W) : a ∈ S :=
  (Submodule.span_le.2 (by rintro _ ⟨y, m, rfl⟩; exact s y m) : _ ≤ S) ((h.2.2 O' o).ge trivial)
theorem s3_sc (h : IsSimpleOnOpenSubgroups O ρ) (o : O' ≤ O) (f : End ℂ_[p] W) (s : ∀ y ∈ O', ∀ w, f (ρ y w) = ρ y (f w)) : ∃ r : ℂ_[p], ∀ w, f w = r • w := by
  have := h.1
  obtain ⟨w, w0⟩ := exists_ne (0 : W)
  obtain ⟨l, e⟩ := Module.Projective.exists_dual_eq_one ℂ_[p] w0
  refine ⟨l (f w), fun x => ?_⟩
  simpa [e] using LinearMap.congr_fun (s3_all h o (eqLocus (mulLeft _ f) (mulRight _ f)) (fun y m => LinearMap.ext (s y m)) (l.smulRight x)) w
theorem s3_bij (h : IsSimpleOnOpenSubgroups O ρ) (k : IsSimpleOnOpenSubgroups O τ) (o : O' ≤ O) (s : ∀ y ∈ O', ∀ w, π (ρ y w) = τ y (π w)) (n : π ≠ 0) : Function.Bijective π :=
  ⟨ker_eq_bot.1 ((s3_st h o _ fun y m w a => by rw [mem_ker, s y m, mem_ker.1 a, map_zero]).resolve_right (mt ker_eq_top.1 n)),
    range_eq_top.1 ((s3_st k o _ (by rintro y m _ ⟨w, rfl⟩; exact ⟨_, s y m w⟩)).resolve_left (mt range_eq_bot.1 n))⟩
theorem s3_mu (h : IsAdmissibleRepresentation₂ O ρ) (o : O' ≤ O) {y} (m : y ∈ O') {a} (k : a ∈ Submodule.span ℂ_[p] ((ρ · - 1) '' O')) : ρ y * a ∈ Submodule.span ℂ_[p] ((ρ · - 1) '' O') ∧ a * ρ y ∈ Submodule.span ℂ_[p] ((ρ · - 1) '' O') := by
  have s : ∀ y ∈ O', ρ y - 1 ∈ Submodule.span ℂ_[p] ((ρ · - 1) '' O') := fun y m => Submodule.subset_span ⟨y, m, rfl⟩
  refine (Submodule.span_le.2 ?_ : _ ≤ Submodule.comap (mulLeft ℂ_[p] (ρ y)) (Submodule.span ℂ_[p] ((ρ · - 1) '' O')) ⊓ Submodule.comap (mulRight ℂ_[p] (ρ y)) (Submodule.span ℂ_[p] ((ρ · - 1) '' O'))) k
  rintro _ ⟨x, q, rfl⟩
  refine ⟨?_, ?_⟩
  · simpa [h.2.2 y (o m) x (o q), mul_sub] using sub_mem (s _ (mul_mem m q)) (s y m)
  · simpa [h.2.2 x (o q) y (o m), sub_mul] using sub_mem (s _ (mul_mem q m)) (s y m)
theorem hasNoTrivialFactor_of_isSimpleOnOpenSubgroups (h : IsSimpleOnOpenSubgroups O ρ) (k : ∀ O' ≤ O, ∃ y ∈ O', ρ y ≠ 1) : HasNoTrivialFactor O ρ := fun O' o => by
  have := finite_of_module_finite_end h.2.1.1.1
  obtain ⟨y, m, e⟩ := k O' o
  obtain ⟨w, w0⟩ := DFunLike.ne_iff.1 (sub_ne_zero.2 e)
  obtain ⟨l, e⟩ := Module.Projective.exists_dual_eq_one ℂ_[p] w0
  have a : ∀ a ∈ Submodule.span ℂ_[p] ((ρ · - 1) '' O'), ∀ b, b * a ∈ Submodule.span ℂ_[p] ((ρ · - 1) '' O') ∧ a * b ∈ Submodule.span ℂ_[p] ((ρ · - 1) '' O') := fun a q =>
    s3_all h o (Submodule.comap (mulRight ℂ_[p] a) (Submodule.span ℂ_[p] ((ρ · - 1) '' O')) ⊓ Submodule.comap (mulLeft ℂ_[p] a) (Submodule.span ℂ_[p] ((ρ · - 1) '' O'))) fun y m => s3_mu h.2.1 o m q
  let B := finBasis ℂ_[p] W
  convert sum_mem fun j (_ : j ∈ Finset.univ) => (a _ (a _ (Submodule.subset_span ⟨y, m, rfl⟩) ((B.coord j).smulRight w)).2 (l.smulRight (B j))).1
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.sum_apply, End.mul_apply, smulRight_apply, map_smul, e, one_smul, Basis.coord_apply, Basis.sum_repr, End.one_apply]
theorem exists_mem_span_sub_one_map_eq {A B : Type} [AddCommGroup A] [Module ℂ_[p] A] [AddCommGroup B] [Module ℂ_[p] B] (f : End ℂ_[p] W →ₗ[ℂ_[p]] B) (h : A →ₗ[ℂ_[p]] B) {s : X.F → A} {a} (m : a ∈ Submodule.span ℂ_[p] (s '' O))
    (e : ∀ y ∈ O, f (ρ y - 1) = h (s y)) : ∃ b ∈ Submodule.span ℂ_[p] ((ρ · - 1) '' O), f b = h a :=
  (Submodule.span_le.2 (by rintro _ ⟨y, m, rfl⟩; exact ⟨_, Submodule.subset_span ⟨y, m, rfl⟩, e y m⟩) : _ ≤ Submodule.comap h (Submodule.map f _)) m
theorem s3_ne (h : IsAdmissibleRepresentation₂ O ρ) (a : HasNoTrivialFactor O σ) (b : HasNoTrivialFactor O τ) (E : ∀ y ∈ O, ∀ w, i (σ y w) = ρ y (i w)) (F : ∀ y ∈ O, ∀ w, π (ρ y w) = τ y (π w)) (x : ∀ w, π w = 0 → ∃ k, i k = w) : HasNoTrivialFactor O ρ := fun O' o => by
  obtain ⟨a, a1, a2⟩ := exists_mem_span_sub_one_map_eq (ρ := ρ) (lcomp ℂ_[p] W i) (llcomp _ K K W i) (a O' o) fun y m => LinearMap.ext fun w => by simp [E y (o m)]
  obtain ⟨b, b1, b2⟩ := exists_mem_span_sub_one_map_eq (ρ := ρ) (llcomp _ W W Q π) (lcomp ℂ_[p] Q π) (b O' o) fun y m => LinearMap.ext fun w => by simp [F y (o m)]
  have c : a * b ∈ Submodule.span ℂ_[p] ((ρ · - 1) '' O') := (Submodule.span_le.2 (by
    rintro _ ⟨y, m, rfl⟩; simpa [mul_sub] using sub_mem (s3_mu h o m a1).2 a1) : _ ≤ Submodule.comap (mulLeft ℂ_[p] a) (Submodule.span ℂ_[p] ((ρ · - 1) '' O'))) b1
  convert sub_mem (add_mem a1 b1) c
  refine LinearMap.ext fun w => ?_
  obtain ⟨k, e⟩ := x (w - b w) (by rw [map_sub, show π (b w) = π w from LinearMap.congr_fun b2 w, sub_self])
  have : a (i k) = i k := LinearMap.congr_fun a2 k
  rw [e, map_sub] at this
  show w = a w + b w - a (b w)
  linear_combination (norm := module) -this
theorem hasNoTrivialFactor_dual (a : HasNoTrivialFactor O ρ) : HasNoTrivialFactor O (hm ρ o1) := fun O' o => by
  have := (Submodule.span_le.2 (by
    rintro _ ⟨y, m, rfl⟩
    exact Submodule.subset_span ⟨y⁻¹, inv_mem m, by ext; simp [hm, Dual.transpose_apply]⟩) : _ ≤ Submodule.comap Dual.transpose (Submodule.span ℂ_[p] ((hm ρ o1 · - 1) '' O'))) (a O' o)
  exact this
theorem isAdmissibleCocycle_map (π : W →ₗ[ℂ_[p]] Q) [Module.Finite ℂ_[p] Q] (F : ∀ y ∈ O, ∀ w, π (ρ y w) = τ y (π w)) (a : IsAdmissibleCocycle O ρ c) : IsAdmissibleCocycle O τ fun y => π (c y) :=
  ⟨isAdmissibleFunction_map π a.1, fun x m y m' => by simp only [a.2 x m y m', map_add, F x m]⟩
theorem s3_eig (h : IsInnerPart ζ O ρ z) (a : IsAdmissibleCocycle O ρ c) {β : ℂ_[p]} (b : Tr ζ O c fun y => β • z.1 (c y)) (n : β ≠ 1) : Bd O ρ c := by
  obtain ⟨w, e⟩ := h.2 O le_rfl _ _ a b
  refine ⟨(β - 1)⁻¹ • w, fun y m => ?_⟩
  have := e y m
  simp only [map_smul, unit_end_inv_apply_val] at this
  rw [map_smul, ← smul_sub, ← this, eq_inv_smul_iff₀ (sub_ne_zero.2 n), sub_smul, one_smul]
theorem s3_sum {s : Finset ℂ_[p]} {d : ℂ_[p] → X.F → W} (h : ∀ b ∈ s, Bd O ρ (d b)) (e : ∀ y ∈ O, c y = ∑ b ∈ s, d b y) : Bd O ρ c := by
  choose! w hw using h
  exact ⟨∑ b ∈ s, w b, fun y m => by rw [e y m, map_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b q => hw b q y m⟩
theorem s3_pair {e e' : X.F → Q} (h : Tr ζ O c c') (k : Tr ζ O e e') : Tr ζ O (fun y => (c y, e y)) fun y => (c' y, e' y) := by
  simpa using isTransform_sub (isTransform_map (inl ℂ_[p] W Q) h) (isTransform_map (-inr ℂ_[p] W Q) k)
variable (pz : IsSemisimplePoint ζ) (hp : p ≠ 2) (k3 : ProPGrothendieck.IR.J2.K3) (fa : ProPGrothendieck.IR.J2.CocycleFaithfulRestrictionLifting) (pk : ProPGrothendieck.IR.J2.ConjugatingPairFirstFacts)
include hp k3
theorem s3_am {e : X.F → Q} (h : IsAdmissibleFunction O c) (k : IsAdmissibleFunction O e) : IsAdmissibleFunction O fun y => (c y, e y) := (((k3 p g n X O hp W Q ℂ_[p] c e).2 h).2.2.2.2 k).1
theorem s3_cm (h : IsAdmissibleCocycle O ρ c) (o : O' ≤ O) : IsAdmissibleCocycle O' ρ c := ⟨((k3 p g n X O hp W W ℂ_[p] c c).2 h.1).1 O' o, fun x m y m' => h.2 x (o m) y (o m')⟩
include pz
theorem s3_o1 : IsSemisimpleConjugatingPair ζ O o1 1 := ⟨⟨(k3 p g n X O hp ℂ_[p] ℂ_[p] _ 0 0).1 _ (.inl (.const 1)), rfl, fun _ _ _ _ => rfl⟩, End.isSemisimple_id, Tr_const₂ pz 1⟩
include fa pk
omit k3 in
theorem s3_lift (h : IsSemisimpleConjugatingPair ζ O ρ z) (k : IsInnerPart ζ O τ t) (nt : HasNoTrivialFactor O ρ) {κ : ℂ_[p]} (κ0 : κ ≠ 0) (E : ∀ w, κ • π (z.1 w) = t.1 (π w)) (F : ∀ y ∈ O, ∀ w, π (ρ y w) = τ y (π w)) (s : Function.Surjective π)
    {e : X.F → Q} (a : IsAdmissibleCocycle O τ e) : ∃ v, IsAdmissibleCocycle O ρ v ∧ Tr ζ O v (fun y => κ • z.1 (v y)) ∧ Bd O τ fun y => e y - π (v y) := by
  classical
  have := finite_of_module_finite_end k.1.1.1.1
  have := finite_of_module_finite_end h.1.1.1
  obtain ⟨c, cy, q⟩ := (fa p g n X O hp ζ W pz Q ρ τ h.1 k.1.1).2.2.2 π (fun y m => LinearMap.ext (F y m)) s nt e a
  obtain ⟨S, d, r, j⟩ := (((pk p g n X O hp ζ W pz W ρ ρ h.1 h.1).2 z z h).2.1 c cy).2
  have b : ∀ β ∈ S.erase κ, Bd O τ fun y => π (d β y) := fun β m => by
    obtain ⟨m1, m2⟩ := Finset.mem_erase.1 m
    refine s3_eig k (isAdmissibleCocycle_map π F (j β m2).2.1) (β := β / κ) ?_ (by rwa [Ne, div_eq_one_iff_eq κ0])
    simpa only [← E, smul_smul, div_mul_cancel₀ _ κ0, map_smul] using isTransform_map π (j β m2).2.2
  by_cases m : κ ∈ S
  · exact ⟨d κ, (j κ m).2.1, (j κ m).2.2, s3_sum b fun y o => by rw [← q y o, r y o, map_sum, ← Finset.add_sum_erase _ _ m, add_sub_cancel_left]⟩
  · exact ⟨fun _ => 0, ⟨isAdmissibleFunction_map (0 : W →ₗ[ℂ_[p]] W) cy.1, by simp⟩, by simpa using Tr_const₂ pz (0 : W), s3_sum b fun y o => by rw [← q y o, r y o, map_sum, Finset.erase_eq_of_notMem m, map_zero, sub_zero]⟩
end ProPGrothendieck.IR.J2
