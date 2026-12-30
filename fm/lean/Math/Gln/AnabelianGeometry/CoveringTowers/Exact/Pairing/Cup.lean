import Gln.AnabelianGeometry.CoveringTowers.Algebra.Koszul
import Gln.AnabelianGeometry.CoveringTowers.Exact.Pairing.Cap

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Pairing

open Function
open Iwasawa (of)

variable {p g : ℕ} [Fact p.Prime] {Q T : Type} [Group Q] [TopologicalSpace Q] [CommGroup T]
  [TopologicalSpace T] {τ : Q →ₜ* T} {z z' : Q → Iwasawa p T} {x y : Q}

variable (p τ) in
def character : Q →* Iwasawa p T := (of p).comp τ.toMonoidHom

@[simp]
theorem character_apply (x : Q) : character p τ x = of p (τ x) := rfl

theorem IsCrossed.commutator (h : IsCrossed (character p τ) z) (x y : Q) :
    z (x * y * x⁻¹ * y⁻¹) = (of p (τ x) - 1) * z y - (of p (τ y) - 1) * z x := by
  have := congrArg z (by group : x * y * x⁻¹ * y⁻¹ * (y * x) = x * y)
  rw [h.mul _ (y * x), h.mul y, h.mul x, character_apply, show τ (x * y * x⁻¹ * y⁻¹) = 1 by simp] at this
  simp only [character_apply, map_one, smul_eq_mul] at this
  linear_combination this

variable [IsTopologicalGroup T]

def involution : Iwasawa p T →ₐ[ℤ_[p]] Iwasawa p T := Iwasawa.map p (.inv T)

@[simp]
theorem involution_of (t : T) : involution (of p t) = of p t⁻¹ := Iwasawa.map_of ..

@[simp]
theorem involution_involution (a : Iwasawa p T) : involution (involution a) = a :=
  Iwasawa.map_leftInverse (f := .inv T) (g := .inv T) inv_inv a

theorem map_involution (α : T →ₜ* T) (a : Iwasawa p T) :
    Iwasawa.map p α (involution a) = involution (Iwasawa.map p α a) := by
  rw [involution, Iwasawa.map_map, Iwasawa.map_map,
    show α.comp (.inv T) = .comp (.inv T) α from ContinuousMonoidHom.ext (map_inv α)]

variable (P : Presentation p g Q)

def cup (z z' : Q → Iwasawa p T) : Iwasawa p T := evaluate P.gen fun u v => involution (z u⁻¹) * z' v

theorem cup_eq_sum : cup P z z' = ∑ j, involution (cap P.gen z j) * z' (P.gen j) := by
  simp only [cup, evaluate, cap, map_sub, sub_mul]

theorem cup_skew (h : IsCrossed (character p τ) z) (h' : IsCrossed (character p τ) z') :
    cup P z z' = -involution (cup P z' z) := by
  have := evaluate_eq_sub P.gen (fun u => -(involution (z u) * z' u))
    (c := fun u v => involution (z u⁻¹) * z' v + involution (involution (z' u⁻¹) * z v)) fun u v => by
      have : of p (τ u)⁻¹ * of p (τ u) = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      simp only [h.mul, h'.mul, h.inv, h'.inv, character_apply, smul_eq_mul, map_add, map_mul, map_neg,
        map_inv, involution_of, inv_inv, involution_involution]
      linear_combination -(involution (z v) * z' v) * this
  rw [P.surfaceRelator_gen, sub_self] at this
  rw [eq_neg_iff_add_eq_zero, ← this]
  simp only [cup, evaluate, map_sum, map_sub, ← Finset.sum_add_distrib, add_sub_add_comm]

variable (τ z x) in
structure IsDual : Prop where
  isCrossed : IsCrossed (character p τ) z
  eq_one : τ x = 1
  cup_eq : ∀ z', IsCrossed (character p τ) z' → cup P z z' = z' x

variable {P} in
theorem IsDual.skew (h : IsDual τ z x P) (h' : IsDual τ z' y P) : z' x = -involution (z y) := by
  rw [← h.cup_eq _ h'.isCrossed, ← h'.cup_eq _ h.isCrossed, cup_skew P h.isCrossed h'.isCrossed]

variable [CompactSpace T]

theorem pairing_lemma2 (h : IsCrossed (character p τ) z) {u : FreeProP p (Fin g ⊕ Fin g)}
    (hu : τ (P.hom u) = 1) (hz : ∀ j, involution (cap P.gen z j) = fox (τ.comp P.hom) u j) :
    IsDual τ z (P.hom u) P :=
  ⟨h, hu, fun z' h' => by
    simp only [cup_eq_sum, hz]
    exact (Fox.eq_sum_smul (τ.comp P.hom) (h'.comp P.hom).continuous (h'.comp P.hom).mul u).symm⟩

theorem IsCrossed.exists_isDual [TotallyDisconnectedSpace T] (h : IsCrossed (character p τ) z)
    (hτ : Surjective τ) : ∃ x, IsDual τ z x P := by
  obtain ⟨u, hu, hz⟩ := exists_fox_eq (π := τ.comp P.hom) (hτ.comp P.surjective)
    (v := fun j => involution (cap P.gen z j)) <| by
      simpa [Fox.boundary_apply, h.one, mul_comm] using congrArg involution (h.sum_smul_cap P.gen)
  exact ⟨_, pairing_lemma2 P h hu fun j => (congrFun hz j).symm⟩

theorem IsCrossed.const_mul (h : IsCrossed (character p τ) z) (a : Iwasawa p T) :
    IsCrossed (character p τ) fun u => a * z u :=
  ⟨continuous_const.mul h.continuous, fun u v => by simp only [h.mul, smul_eq_mul]; ring⟩

theorem IsCrossed.transport (h : IsCrossed (character p τ) z) (φ : Q →ₜ* Q) (α : T →ₜ* T)
    (hα : ∀ u, α (τ (φ u)) = τ u) : IsCrossed (character p τ) fun u => Iwasawa.map p α (z (φ u)) :=
  ⟨(Iwasawa.continuous_map α).comp (h.comp φ).continuous, fun u v => by simp [h.mul, hα]⟩

variable [IsTopologicalGroup Q] [CompactSpace Q]

variable (p τ) in
theorem isIntegrable_character : IsIntegrable p (Iwasawa p T) (character p τ) :=
  ⟨(Iwasawa.map p τ).toRingHom, fun _ => (Iwasawa.continuous_map τ).mul continuous_const,
    Iwasawa.map_of τ⟩

variable [TotallyDisconnectedSpace Q]

theorem exists_isDual (hx : τ x = 1) : ∃ z : Q → Iwasawa p T, IsDual τ z x P := by
  obtain ⟨u, rfl⟩ := P.surjective x
  obtain ⟨z, h, hz⟩ := (isIntegrable_character p τ).exists_cap P
    (fun j => involution (fox (τ.comp P.hom) u j)) <| by
      simpa [Fox.boundary_apply, hx, mul_comm] using congrArg involution (boundary_fox (τ.comp P.hom) u)
  exact ⟨z, pairing_lemma2 P h hx (by simp [hz])⟩

variable {P} in
theorem IsDual.map (h : IsDual τ z x P) (φ : Q ≃ₜ* Q) (α : T ≃ₜ* T) (hα : ∀ u, τ (φ u) = α (τ u)) :
    IsDual τ (fun u => P.degree φ • Iwasawa.map p (α : T →ₜ* T) (z (φ.symm u))) (φ x) P := by
  have hz := h.isCrossed.transport (φ.symm : Q →ₜ* Q) α fun u => by simp [← hα]
  refine ⟨?_, by rw [hα, h.eq_one, map_one], fun z' h' => ?_⟩
  · simp only [Algebra.smul_def]
    exact hz.const_mul _
  have hc {z} (h : IsCrossed (character p τ) z) : IsTwoCocycle fun u v => involution (z u⁻¹) * z' v :=
    ⟨((Iwasawa.continuous_map _).comp (h.continuous.comp continuous_fst.inv)).mul h'.continuous.snd',
      by simp [h'.one], fun u v w => by
        simp only [mul_inv_rev, h.mul, h'.mul, character_apply, smul_eq_mul, map_add, map_mul, map_inv,
          involution_of, inv_inv]
        ring⟩
  have hinv := Iwasawa.map_leftInverse (p := p) (g := (α : T →ₜ* T)) (f := (α.symm : T →ₜ* T))
    α.apply_symm_apply
  have h₁ := congrArg (Iwasawa.map p (α : T →ₜ* T))
    (h.cup_eq _ (h'.transport φ (α.symm : T →ₜ* T) fun u => by simp [hα]))
  refine Eq.trans ?_ (((P.evaluate_map φ (hc hz)).symm.trans ?_).trans (h₁.trans (hinv _)))
  · simp only [cup, evaluate, map_smul, smul_mul_assoc, Finset.smul_sum, smul_sub]
    rfl
  · simp [cup, evaluate, map_involution, hinv _]

variable (τ) in
theorem exists_isCrossed (a b : Fin g → Iwasawa p T)
    (h : ∑ k, (of p (τ (P.gen (.inl k))) - 1) * b k = ∑ k, (of p (τ (P.gen (.inr k))) - 1) * a k) :
    ∃ z, IsCrossed (character p τ) z ∧ ∀ j, z (P.gen j) = j.elim a b := by
  refine (isIntegrable_character p τ).exists_apply_gen P _ ?_
  simp only [character_apply, map_positive τ, map_negative τ]
  simp only [Fintype.sum_sum_type, positive, negative, initial_eq_one, handle, one_mul,
    mul_inv_cancel_comm, mul_inv_cancel, map_one, Sum.elim_inl, Sum.elim_inr, smul_eq_mul, h]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun _ _ => by ring

variable (τ) in
theorem exists_isDual_handle (i : Fin g) :
    ∃ z : Q → Iwasawa p T, IsDual τ z (handle P.gen i) P ∧ ∀ k, z (handle P.gen k) = 0 := by
  let w : Fin g → Iwasawa p T := Pi.single i 1
  obtain ⟨z, h, hz⟩ := exists_isCrossed τ P (fun k => (of p (τ (P.gen (.inl k))) - 1) * w k)
    (fun k => (of p (τ (P.gen (.inr k))) - 1) * w k) (Finset.sum_congr rfl fun _ _ => by ring)
  have h₀ (k) : z (handle P.gen k) = 0 := by simp [handle, h.commutator, hz, mul_left_comm]
  have h₁ (k) : τ (handle P.gen k) = 1 := by simp [handle]
  have hcap (j) : involution (cap P.gen z j) =
      involution (w (j.elim id id)) * (of p (τ (positive P.gen j)) - of p (τ (negative P.gen j))) := by
    let S (k) := (h.sub ((isIntegrable_character p τ).isCrossed_coboundary (w k))).zeros
    have hS (k u) : u ∈ S k ↔ z u = (of p (τ u) - 1) * w k := by simp [S, sub_eq_zero, sub_mul]
    have ha (k) := (hS k _).2 (hz (.inl k))
    have hb (k) := (hS k _).2 (hz (.inr k))
    have hc (k l) : handle P.gen l ∈ S k := by simp [hS, h₀, h₁]
    have hi (k : Fin g) := initial_mem P.gen (hc k) k
    obtain ⟨hs, ht⟩ : positive P.gen j ∈ S (j.elim id id) ∧ negative P.gen j ∈ S (j.elim id id) := by
      obtain k | k := j
      · exact ⟨hi k, mul_mem (mul_mem (mul_mem (hi k) (ha k)) (hb k)) (inv_mem (ha k))⟩
      · exact ⟨mul_mem (hi k) (ha k), mul_mem (hi k) (hc k k)⟩
    rw [cap, (hS _ _).1 (inv_mem hs), (hS _ _).1 (inv_mem ht), ← sub_mul, mul_comm]
    simp
  refine ⟨z, ⟨h, h₁ i, fun z' h' => ?_⟩, h₀⟩
  rw [handle, h'.commutator, sub_eq_neg_add, ← neg_mul, neg_sub]
  simp only [cup_eq_sum, hcap, map_positive τ, map_negative τ]
  simp [w, Pi.single_apply, positive, negative, initial_eq_one, handle]

theorem exists_extension
    (hT : HasDepthGE (Iwasawa p T) (Ideal.span (Set.range fun j => of p (τ (P.gen j)) - 1)) 3)
    {f : Q → Iwasawa p T} (hf : ContinuousOn f {x | τ x = 1})
    (mul : ∀ x y, τ x = 1 → τ y = 1 → f (x * y) = f x + f y)
    (conj : ∀ u x, τ x = 1 → f (u * x * u⁻¹) = of p (τ u) * f x) :
    ∃ z, IsCrossed (character p τ) z ∧ ∀ x, τ x = 1 → f x = z x := by
  have one : f 1 = 0 := by simpa using mul 1 1
  have hC (y) : IsCrossed (character p τ) fun x => f (x * y * x⁻¹ * y⁻¹) :=
    ⟨hf.comp_continuous (by fun_prop) (by simp), fun u v => by
      rw [character_apply, smul_eq_mul, ← conj _ _ (by simp), add_comm, ← mul _ _ (by simp) (by simp)]
      group⟩
  have hker (y x) (hx : τ x = 1) : f (x * y * x⁻¹ * y⁻¹) = f x - of p (τ y) * f x := by
    rw [eq_sub_iff_add_eq, ← conj _ _ hx, ← mul _ _ (by simp) (by simpa)]
    group
  obtain ⟨b, hb⟩ := Koszul.cochain_two hT
    (a := fun i j => f (P.gen i * P.gen j * (P.gen i)⁻¹ * (P.gen j)⁻¹)) fun i j k => by
      have := (hker (P.gen k) _ (by simp)).symm.trans ((hC (P.gen k)).commutator (P.gen i) (P.gen j))
      simp only [smul_eq_mul]
      linear_combination -this
  have hσ := isIntegrable_character p τ
  obtain ⟨d, h, hd⟩ := hσ.exists_free P.hom (FreeProP.topologicallyGenerates p _) b
  have key (u) (hu : τ (P.hom u) = 1) : f (P.hom u) = d u := by
    refine sub_eq_zero.1 (Koszul.cochain_zero (hT.of_le (by norm_num)) fun j => ?_)
    have := (((hσ.isCrossed_coboundary (b j)).sub (hC (P.gen j))).comp P.hom).ext
      (h.const_mul (τ := τ.comp P.hom) (of p (τ (P.gen j)) - 1)) (FreeProP.topologicallyGenerates p _)
      fun i => by simp [hb, hd, sub_mul]
    have := congrFun this u
    simp only [Pi.sub_apply, hker _ _ hu, character_apply, hu, map_one, smul_eq_mul] at this ⊢
    linear_combination this
  obtain ⟨z, hz, hzd⟩ := P.exists_descend h (by rw [← key _ (by simp), P.hom_relator, one])
  exact ⟨z, hz, P.surjective.forall.2 fun u hu => (key u hu).trans (hzd u).symm⟩

end MainClauses.AnabelianReciprocity.Tower.Exact.Pairing
