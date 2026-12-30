import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Lemmas
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ConstantExtension.DualBases
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N PadicSections.G.LocalCurveModels.ConstantExtensionPoints
open scoped Classical
theorem sum_smul_eq_smul_iff_on_constant_points {Z AB Ak T : Type} [AddCommGroup Z] [AddCommGroup AB] [AddCommGroup Ak] [Fintype T] (β : Z →+ ℕ → AB) (hβ : Function.Injective β) (ct : Ak →+ AB) (hct : Function.Injective ct)
    (Lr : AddSubgroup (AddMonoid.End AB)) (h1 : 1 ∈ Lr) (z1 : ∀ δ ∈ Lr, (∀ z n, δ (β z n) = 0) → δ = 0) (z2 : ∀ δ ∈ Lr, (∀ P, δ (ct P) = 0) → δ = 0) (A : T → Z → Z) (D : T → AddMonoid.End AB) (d0 : T → Ak → Ak)
    (hD : ∀ τ, D τ ∈ Lr) (e1 : ∀ τ z n, β (A τ z) n = D τ (β z n)) (e2 : ∀ τ P, D τ (ct P) = ct (d0 τ P)) (c : T → ℤ) (d : ℤ) :
    (∀ z, ∑ τ, c τ • A τ z = d • z) ↔ ∀ P, ∑ τ, c τ • d0 τ P = d • P := by
  have hm : ∑ τ, c τ • D τ - d • 1 ∈ Lr := Lr.sub_mem (Lr.sum_mem fun τ _ => Lr.zsmul_mem (hD τ) _) (Lr.zsmul_mem h1 _)
  have ev : ∀ x, (∑ τ, c τ • D τ - d • 1 : AddMonoid.End AB) x = ∑ τ, c τ • D τ x - d • x := fun x => by
    have := map_sub (AddMonoidHom.mk' (fun δ : AddMonoid.End AB => δ x) fun _ _ => rfl) (∑ τ, c τ • D τ) (d • 1)
    rw [map_sum, map_zsmul] at this
    simp only [map_zsmul] at this
    exact this
  have bz : ∀ z n, ∑ τ, c τ • D τ (β z n) = β (∑ τ, c τ • A τ z) n := fun z n => by
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun τ _ => by rw [map_zsmul, Pi.smul_apply, e1]
  have cz : ∀ P, ∑ τ, c τ • D τ (ct P) = ct (∑ τ, c τ • d0 τ P) := fun P => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun τ _ => by rw [map_zsmul, e2]
  constructor
  · intro h P
    have h0 := z1 _ hm fun z n => by rw [ev, bz, h, map_zsmul, Pi.smul_apply, sub_self]
    have := ev (ct P)
    rw [h0, cz, ← map_zsmul] at this
    exact hct (sub_eq_zero.1 this.symm)
  · intro h z
    have h0 := z2 _ hm fun P => by rw [ev, cz, h, map_zsmul, sub_self]
    refine hβ (funext fun n => ?_)
    have := ev (β z n)
    rw [h0, bz] at this
    rw [map_zsmul, Pi.smul_apply]
    exact sub_eq_zero.1 this.symm
theorem sum_comp_sum_apply_eq_sum_triple {R Z W I : Type} [Semiring R] [AddCommGroup Z] [Module R Z] [AddCommGroup W] [Module R W] [Fintype I] (J : I → W →ₗ[R] Z) (J' : I → Z →ₗ[R] W) (m : ℕ) (n n' : Fin m → I → ℤ) (z : Z) :
    (∑ s, (∑ i, n s i • J i) ∘ₗ (∑ i, n' s i • J' i)) z = ∑ τ : Fin m × I × I, (n τ.1 τ.2.1 * n' τ.1 τ.2.2) • J τ.2.1 (J' τ.2.2 z) := by
  rw [Fintype.sum_prod_type, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Fintype.sum_prod_type, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [LinearMap.smul_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [LinearMap.smul_apply, map_zsmul, smul_smul]
theorem quaternion_combination_addMonoidEnd_apply {A : Type} [AddCommGroup A] (c : Fin 4 → ℤ) (I J : AddMonoid.End A) (x : A) :
    (c 0 • 1 + c 1 • I + c 2 • J + c 3 • (I * J) : AddMonoid.End A) x = c 0 • x + c 1 • I x + c 2 • J x + c 3 • I (J x) := by
  have e : ∀ δ : AddMonoid.End A, δ x = AddMonoidHom.mk' (fun δ : AddMonoid.End A => δ x) (fun _ _ => rfl) δ := fun _ => rfl
  rw [e, map_add, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
  rfl
theorem quaternion_combination_moduleEnd_apply {R Z : Type} [Field R] [AddCommGroup Z] [Module R Z] (c : Fin 4 → ℤ) (I J : Module.End R Z) (z : Z) :
    (c 0 • 1 + c 1 • I + c 2 • J + c 3 • (I * J) : Module.End R Z) z = c 0 • z + c 1 • I z + c 2 • J z + c 3 • I (J z) := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, Module.End.mul_apply]
theorem end_zsmul_nsmul_apply {A : Type} [AddCommGroup A] (N : ℤ) (n : ℕ) (δ : AddMonoid.End A) (x : A) : (N • (n • δ) : AddMonoid.End A) x = N • (n • δ x) := by
  have e : ∀ δ : AddMonoid.End A, δ x = AddMonoidHom.mk' (fun δ : AddMonoid.End A => δ x) (fun _ _ => rfl) δ := fun _ => rfl
  rw [e, map_zsmul, map_nsmul]
  rfl
theorem map_four_term_zsmul_combination {Z A : Type} [AddCommGroup Z] [AddCommGroup A] (g : Z →+ A) (c : Fin 4 → ℤ) (z0 z1 z2 z3 : Z) :
    g (c 0 • z0 + c 1 • z1 + c 2 • z2 + c 3 • z3) = c 0 • g z0 + c 1 • g z1 + c 2 • g z2 + c 3 • g z3 := by
  rw [map_add, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
theorem triple_sum_zsmul_hom_apply {A I : Type} [AddCommGroup A] [Fintype I] (g : I → I → A →+ A) (m : ℕ) (n n' : Fin m → I → ℤ) (x : A) :
    (∑ q, ∑ s, ∑ t, (n q s * n' q t) • g s t) x = ∑ τ : Fin m × I × I, (n τ.1 τ.2.1 * n' τ.1 τ.2.2) • g τ.2.1 τ.2.2 x := by
  have e : ∀ δ : A →+ A, δ x = AddMonoidHom.eval x δ := fun _ => rfl
  rw [e, map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun t _ => map_zsmul _ _ _
def compositeEnd {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : B →+ A) (g : A →+ B) : AddMonoid.End A := f.comp g
theorem compositeEnd_apply {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : B →+ A) (g : A →+ B) (x : A) : compositeEnd f g x = f (g x) := rfl
theorem exists_intertwining_end_of_mem_closure {R Z W AB : Type} [Semiring R] [AddCommGroup Z] [Module R Z] [AddCommGroup W] [Module R W] [AddCommGroup AB] (β : Z →+ ℕ → AB) (Lr : AddSubgroup (AddMonoid.End AB)) (G : Set (W →ₗ[R] Z)) (w : Z → W)
    (h : ∀ J ∈ G, ∃ δ ∈ Lr, ∀ z n, β (J (w z)) n = δ (β z n)) : ∀ j ∈ AddSubgroup.closure G, ∃ δ ∈ Lr, ∀ z n, β (j (w z)) n = δ (β z n) := by
  intro j hj
  induction hj using AddSubgroup.closure_induction with
  | mem J hJ => exact h J hJ
  | zero => exact ⟨0, zero_mem _, fun z n => by rw [LinearMap.zero_apply, map_zero]; rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨δ, hδ, e⟩ := hx
    obtain ⟨δ', hδ', e'⟩ := hy
    exact ⟨δ + δ', add_mem hδ hδ', fun z n => by rw [LinearMap.add_apply, map_add, Pi.add_apply, e, e']; rfl⟩
  | neg x _ hx =>
    obtain ⟨δ, hδ, e⟩ := hx
    exact ⟨-δ, neg_mem hδ, fun z n => by rw [LinearMap.neg_apply, map_neg, Pi.neg_apply, e]; rfl⟩
theorem apply_sum_eq_single_term_of_others_zero {R Z W AB ι : Type} [Semiring R] [AddCommGroup Z] [Module R Z] [AddCommGroup W] [Module R W] [AddCommGroup AB] [Fintype ι] (β : Z →+ ℕ → AB) (J : ι → W →ₗ[R] Z) (x : W) (n : ℕ) (i0 : ι)
    (h : ∀ i ≠ i0, β (J i x) n = 0) : β ((∑ i, J i) x) n = β (J i0 x) n := by
  rw [LinearMap.sum_apply, map_sum, Finset.sum_apply]
  exact Finset.sum_eq_single i0 (fun i _ hne => h i hne) fun hh => absurd (Finset.mem_univ _) hh
theorem addMonoidEnd_zero_apply {A : Type} [AddCommGroup A] (x : A) : (0 : AddMonoid.End A) x = 0 := rfl
section
variable {κ K : Type} [Field κ] [Field K] [Algebra κ K] (hK : IsAlgClosed K) (a : κ) (ha : IsLegendreParameter (algebraMap κ K a))
def rationalEndSubring : Subring (AddMonoid.End (Pt (algebraMap κ K a))) where
  carrier := {δ | IsRationalEndomorphism _ (Set.range (algebraMap κ K)) δ}
  mul_mem' h h' := ((isRationalEndomorphism_sub_mul_surjective Pf.hT0 a ha).2 _ _ h h').2.1
  one_mem' := (isRationalEndomorphism_sub_mul_surjective Pf.hT0 a ha).1
  zero_mem' := Or.inl rfl
  add_mem' {x y} h h' := by
    have := ((isRationalEndomorphism_sub_mul_surjective Pf.hT0 a ha).2 _ _ h ((isRationalEndomorphism_sub_mul_surjective Pf.hT0 a ha).2 _ _ (Or.inl rfl) h').1).1
    rwa [zero_sub, sub_neg_eq_add] at this
  neg_mem' {x} h := by
    have := ((isRationalEndomorphism_sub_mul_surjective Pf.hT0 a ha).2 _ _ (Or.inl rfl) h).1
    rwa [zero_sub] at this
def rationalAfterPrimePowEnd (l : ℕ) : AddSubgroup (AddMonoid.End (Pt (algebraMap κ K a))) where
  carrier := {δ | ∃ r : ℕ, l ^ r • δ ∈ rationalEndSubring hK a ha}
  zero_mem' := ⟨0, by rw [nsmul_zero]; exact (rationalEndSubring hK a ha).zero_mem⟩
  add_mem' := by
    rintro x y ⟨r, hr⟩ ⟨r', hr'⟩
    have e1 : l ^ (r + r') • x = l ^ r' • (l ^ r • x) := by rw [smul_smul, ← pow_add, add_comm]
    have e2 : l ^ (r + r') • y = l ^ r • (l ^ r' • y) := by rw [smul_smul, ← pow_add]
    exact ⟨r + r', by rw [nsmul_add, e1, e2]; exact (rationalEndSubring hK a ha).add_mem (nsmul_mem hr _) (nsmul_mem hr' _)⟩
  neg_mem' := by
    rintro x ⟨r, hr⟩
    exact ⟨r, by rw [neg_nsmul]; exact (rationalEndSubring hK a ha).neg_mem hr⟩
theorem one_mem_rationalAfterPrimePowEnd (l : ℕ) : 1 ∈ rationalAfterPrimePowEnd hK a ha l := ⟨0, by rw [pow_zero, one_nsmul]; exact (rationalEndSubring hK a ha).one_mem⟩
theorem end_eq_zero_of_vanish_on_constant_points (hκ : IsAlgClosed κ) {l : ℕ} {ε : ℤˣ} (hS : IsSupersingularParameter l ε a) {δ : AddMonoid.End (Pt (algebraMap κ K a))} (h : δ ∈ rationalAfterPrimePowEnd hK a ha l) (h0 : ∀ P : Pt a, δ (ct a P) = 0) : δ = 0 := by
  obtain ⟨r, hr⟩ := h
  have hz := eq_zero_of_apply_constPoint_eq_zero Pf.hT0 a hS.1 _ hr fun P => by
    show l ^ r • δ (ct a P) = 0
    rw [h0, smul_zero]
  refine DFunLike.ext _ _ fun Q => pow_smul_injective_of_supersingular hS r _ _ ?_
  have := DFunLike.congr_fun hz Q
  show l ^ r • δ Q = l ^ r • (0 : Pt (algebraMap κ K a))
  rw [smul_zero]
  exact this
end
theorem compositeEnd_mem_and_apply_base_change {l : ℕ} {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K] [Algebra K L] [Algebra F L] (hXt : IsConstantFieldExtension₄ l κ F K L) {a : κ} {ε : ℤˣ} (hS : IsSupersingularParameter l ε a)
    (φ : PtL a F → PtL (algebraMap κ K a) L) (hφ : ∀ w, φ w = im _ (fun x x' => algebraMap F L x = x') w) (u v : PtL a F) (hv : IsNonconstantPoint a v) (hK' : IsAlgClosed K) (ha : IsLegendreParameter (algebraMap κ K a)) :
    compositeEnd (pu _ (φ u)) (pl _ (φ v)) ∈ rationalAfterPrimePowEnd hK' a ha l ∧ ∀ P : Pt a, compositeEnd (pu _ (φ u)) (pl _ (φ v)) (ct a P) = ct a (pu a u (pl a v P)) := by
  obtain ⟨-, -, hκ, -, hK, hF, hL, hE, hx⟩ := id hXt
  have := hκ
  have := hK
  obtain ⟨ψ, Wp, hWp, hsurj, hU, hψ⟩ := exists_placeMap_classMap Pf.hX1 hXt
  rw [hφ, hφ]
  refine ⟨(Pf.hT1 l κ F K L hXt a ε hS _ (hasCoordsIn_range_image _ (hx a) u)).1 _ (hasCoordsIn_range_image _ (hx a) v) (isNonconstantPoint_image hx hE a v hv), fun P => ?_⟩
  rw [compositeEnd_apply, pullback_class_constantExtension hx Pf.hE3 hF hL hE a hS.1 ψ Wp hWp hsurj hU hψ v hv P, pushforward_image_eq_constPoint hx Pf.hE2 hF hL a hS.1 ψ Wp hWp hψ u]
section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R Ω κ B : Type} [NormedCommRing R] [Field Ω] [Field κ] [NormedField B] [Algebra κ B] {P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}
  {E : El P b a ε} (Y : TiltedEllipticCover E B)
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem formal_points_quaternion_combination (c : Fin 4 → ℤ) (z : E.toSv.Z) (n : ℕ) : Y.β ((c 0 • 1 + c 1 • Y.I 0 + c 2 • Y.I 1 + c 3 • (Y.I 0 * Y.I 1) : Module.End ℚ_[l] E.toSv.Z) z) n =
    (c 0 • 1 + c 1 • Y.I' 0 + c 2 • Y.I' 1 + c 3 • (Y.I' 0 * Y.I' 1) : AddMonoid.End (Pt (algebraMap κ B a))) (Y.β z n) := by
  rw [quaternion_combination_moduleEnd_apply, quaternion_combination_addMonoidEnd_apply, ← Y.tt.2.2 1 z n, ← Y.tt.2.2 0 (Y.I 1 z) n, ← Y.tt.2.2 0 z n]
  exact map_four_term_zsmul_combination ((Pi.evalAddMonoidHom _ n).comp Y.β) c _ _ _ _
theorem beta_zsmul (q : ℤ) (z : E.toSv.Z) (n : ℕ) : Y.β (q • z) n = q • Y.β z n := map_zsmul ((Pi.evalAddMonoidHom _ n).comp Y.β) q z
theorem quaternion_action_faithful_on_formal_points (c : Fin 4 → ℤ) (h : ∀ z n, (c 0 • 1 + c 1 • Y.I' 0 + c 2 • Y.I' 1 + c 3 • (Y.I' 0 * Y.I' 1) : AddMonoid.End (Pt (algebraMap κ B a))) (Y.β z n) = 0) : c = 0 := by
  by_contra hc
  obtain ⟨-, hli, hu, -⟩ := Pf.hG4 l f 0 k ρ R Ω κ Ω B P b a ε E Y
  have : Nontrivial (Module.End ℚ_[l] E.toSv.Z) := nontrivial_of_ne 1 0 (hli.ne_zero 0)
  have hC : (c 0 • 1 + c 1 • Y.I 0 + c 2 • Y.I 1 + c 3 • (Y.I 0 * Y.I 1) : Module.End ℚ_[l] E.toSv.Z) = 0 := LinearMap.ext fun z => Y.be.1 (funext fun n => by
    rw [formal_points_quaternion_combination, h, LinearMap.zero_apply, map_zero]; rfl)
  exact not_isUnit_zero (hC ▸ hu c hc)
variable (hK : IsAlgClosed B) (ha : IsLegendreParameter (algebraMap κ B a))
theorem end_eq_zero_of_vanish_on_formal_points {δ : AddMonoid.End (Pt (algebraMap κ B a))} (h : δ ∈ rationalAfterPrimePowEnd hK a ha l) (h0 : ∀ z n, δ (Y.β z n) = 0) : δ = 0 := by
  obtain ⟨r, hr⟩ := h
  have hS : IsSupersingularParameter l ε a := E.ok.2.1
  obtain ⟨N, c, hN, hc⟩ := Y.tt.2.1.2.2.2.2 _ hr
  have c0 : c = 0 := quaternion_action_faithful_on_formal_points Y c fun z n => by rw [← hc, end_zsmul_nsmul_apply, h0, smul_zero, smul_zero]
  subst c0
  simp only [Pi.zero_apply, zero_smul, zero_zsmul, add_zero] at hc
  have hz : l ^ r • δ = 0 := by
    by_contra hne
    have sj := (((isRationalEndomorphism_sub_mul_surjective Pf.hT0 a ha).2 _ _ hr hr).2.2 hne).1
    have : (![N, 0, 0, 0] : Fin 4 → ℤ) = 0 := quaternion_action_faithful_on_formal_points Y _ fun z n => by
      obtain ⟨Q, hQ⟩ := sj (Y.β z n)
      rw [quaternion_combination_addMonoidEnd_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_smul, add_zero]
      rw [← hQ]
      exact DFunLike.congr_fun hc Q
    exact hN (congrFun this 0)
  refine DFunLike.ext _ _ fun Q => pow_smul_injective_of_supersingular hS r _ _ ?_
  have := DFunLike.congr_fun hz Q
  show l ^ r • δ Q = l ^ r • (0 : Pt (algebraMap κ B a))
  rw [smul_zero]
  exact this
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem induced_map_mem_saturation_quaternion_order {δ : AddMonoid.End (Pt (algebraMap κ B a))} (h : δ ∈ rationalAfterPrimePowEnd hK a ha l) (A : Module.End ℚ_[l] E.toSv.Z) (hA : ∀ z n, Y.β (A z) n = δ (Y.β z n)) :
    PadicSections.G.LocalCurveModels.IsInSaturation (AddSubgroup.closure {1, Y.I 0, Y.I 1, Y.I 0 * Y.I 1}) A := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨N, c, hN, hc⟩ := Y.tt.2.1.2.2.2.2 _ hr
  refine ⟨N * (l ^ r : ℕ), mul_ne_zero hN (by exact_mod_cast pow_ne_zero r (Fact.out : l.Prime).ne_zero), ?_⟩
  have e : (N * (l ^ r : ℕ) : ℤ) • A = c 0 • 1 + c 1 • Y.I 0 + c 2 • Y.I 1 + c 3 • (Y.I 0 * Y.I 1) := LinearMap.ext fun z => Y.be.1 (funext fun n => by
    rw [formal_points_quaternion_combination, ← hc, end_zsmul_nsmul_apply, LinearMap.smul_apply, beta_zsmul, hA, mul_smul, natCast_zsmul])
  rw [e]
  have m : ∀ x ∈ ({1, Y.I 0, Y.I 1, Y.I 0 * Y.I 1} : Set (Module.End ℚ_[l] E.toSv.Z)), ∀ q : ℤ, q • x ∈ AddSubgroup.closure ({1, Y.I 0, Y.I 1, Y.I 0 * Y.I 1} : Set (Module.End ℚ_[l] E.toSv.Z)) :=
    fun x hx q => zsmul_mem (AddSubgroup.subset_closure hx) q
  exact add_mem (add_mem (add_mem (m _ (Or.inl rfl) _) (m _ (Or.inr (Or.inl rfl)) _)) (m _ (Or.inr (Or.inr (Or.inl rfl))) _)) (m _ (Or.inr (Or.inr (Or.inr rfl))) _)
end
end ProPGrothendieck.ProPGrothendieckLemmas
