import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.RootCount.TrivialCharacterTrace

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module LinearMap ProPGrothendieck.IR ProPGrothendieck.SO.C
open ProPGrothendieck.SO.U (IsSaturatedLatticePreimage Kb)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open MulAut (conj)
variable {p : ℕ} [Fact p.Prime]
theorem r2_fin {A : Type} [CommGroup A] [Finite A] : Finite (A →* ℂ_[p]ˣ) := by
  have : NeZero (Monoid.exponent A) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  exact Nat.finite_of_card_ne_zero ((CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A ℂ_[p]).trans_ne Nat.card_pos.ne')
variable {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {V W B : Subgroup Y.Q} {u : MulAut Y.Q}
theorem r2_tr (oV : IsOpen (V : Set Y.Q)) (oW : IsOpen (W : Set Y.Q)) (le : W ≤ V) (nV : V ≤ Subgroup.normalizer (W : Set Y.Q)) (st : IsSaturatedLatticePreimage V B) (bW : B ≤ W) (kb : Kb V u B) {N} (lg : IsUnipotentLogarithm V u N) {r : ℕ} {c : Fin r → V}
    (rt : SO.U.HasRootsOnCharacters V u B c) {y₀ : Y.Q} (m₀ : y₀ ∈ V) (n₀ : y₀ ∉ W) (x₀ : V) : 2 - tr p (conj x₀.1 * u) W = -((W.relIndex V : ℕ) : ℂ_[p]) * (Nat.card {j // (x₀ * c j).1 ∈ W} : ℕ) := by
  classical
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen oV).isCompact
  have oγ : IsOpen ((W.subgroupOf V : Subgroup V) : Set V) := oW.preimage continuous_subtype_val
  have nn : (W.subgroupOf V).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer le).2 nV
  have := (W.subgroupOf V).quotient_finite_of_isOpen oγ
  have := Fintype.ofFinite (V ⧸ W.subgroupOf V)
  have := QuotientGroup.discreteTopology oγ
  have cm : ∀ a b : V, (a * b)⁻¹ * (b * a) ∈ W.subgroupOf V := fun a b => bW ((st _).2 ⟨((a * b)⁻¹ * (b * a)).2, fun l hl _ => by
    obtain ⟨f, e⟩ := exists_monoidHom_eq_form hl
    exact (e ((a * b)⁻¹ * (b * a))).trans (by rw [show f ((a * b)⁻¹ * (b * a)) = 1 by rw [map_mul, map_inv, map_mul, map_mul, mul_comm (f b), inv_mul_cancel]]; rfl)⟩)
  let _ : CommGroup (V ⧸ W.subgroupOf V) := { (inferInstance : Group (V ⧸ W.subgroupOf V)) with mul_comm := QuotientGroup.mk_surjective.forall₂.2 fun a b => QuotientGroup.eq.2 (cm a b) }
  let π : V →* V ⧸ W.subgroupOf V := QuotientGroup.mk' _
  have sπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  have kπ : ∀ y, π y = 1 ↔ y ∈ W.subgroupOf V := fun y => QuotientGroup.eq_one_iff y
  have := r2_fin (p := p) (A := V ⧸ W.subgroupOf V)
  have := Fintype.ofFinite ((V ⧸ W.subgroupOf V) →* ℂ_[p]ˣ)
  let v : V →* V := (u.toMonoidHom.comp V.subtype).codRestrict V fun y => (kb.2 y).1.2 y.2
  have hv : ∀ y : V, (v y : Y.Q) = u y := fun _ => rfl
  have cv : Continuous v := (kb.1.comp continuous_subtype_val).subtype_mk _
  have vb : ∀ y : V, v y * y⁻¹ ∈ W.subgroupOf V := fun y => bW ((kb.2 y).2 y.2)
  have vO : ∀ y, v y ∈ W.subgroupOf V ↔ y ∈ W.subgroupOf V := fun y => by simpa using Subgroup.mul_mem_cancel_left _ (vb y) (y := y)
  have πv : ∀ y, π (v y) = π y := fun y => by
    have := (kπ _).2 (vb y)
    rwa [map_mul, map_inv, mul_inv_eq_one] at this
  have stab : ∀ χ : (V ⧸ W.subgroupOf V) →* ℂ_[p]ˣ, ∀ β ∈ affineAlongCharacter (r2c π χ), funLeft ℂ_[p] ℂ_[p] v β ∈ affineAlongCharacter (r2c π χ) := fun χ β hβ => ⟨hβ.1.comp cv, fun s y => by
    show β (v (s * y)) = β (v s) - β (v 1) + r2c π χ s * β (v y)
    rw [map_mul, hβ.2, map_one, r2c_apply, r2c_apply, πv]⟩
  let Kk : ∀ χ : (V ⧸ W.subgroupOf V) →* ℂ_[p]ˣ, End ℂ_[p] (affineAlongCharacter (r2c π χ)) := fun χ => (funLeft ℂ_[p] ℂ_[p] v).restrict (stab χ)
  obtain ⟨h', x', l', -, b'⟩ := exists_surface_generators_dual_basis Y oW
  obtain ⟨fB, t⟩ := r2_B oW le b' cv vO x₀ hv
  have S := r2_sum sπ kπ cv vO x₀ Kk fun _ _ _ => rfl
  obtain ⟨h, x, χ₀, uv, -, -, -, -, -, -, -, f⟩ := SO.U.u_as' VirtuallySolubleAction.cocycles_eq_valueSpan_and_finrank_eq Y V oV
  have cχ : ∀ χ : (V ⧸ W.subgroupOf V) →* ℂ_[p]ˣ, Continuous (r2c π χ) := fun χ => (continuous_of_discreteTopology (f := fun a : V ⧸ W.subgroupOf V => ((χ a : ℂ_[p]ˣ) : ℂ_[p]))).comp QuotientGroup.continuous_mk
  have kχ : ∀ χ : (V ⧸ W.subgroupOf V) →* ℂ_[p]ˣ, B.subgroupOf V ≤ (r2c π χ).ker := fun χ y m => by
    show ((χ (π y) : ℂ_[p]ˣ) : ℂ_[p]) = 1
    rw [(kπ y).2 (bW m), map_one, Units.val_one]
  have nχ : ∀ χ : (V ⧸ W.subgroupOf V) →* ℂ_[p]ˣ, χ ≠ 1 → r2c π χ ≠ 1 := fun χ n e => n (MonoidHom.ext (sπ.forall.2 fun y => Units.ext (DFunLike.congr_fun e y)))
  have : NeZero (Monoid.exponent (V ⧸ W.subgroupOf V)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨χ₁, h₁⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (V ⧸ W.subgroupOf V) ℂ_[p] (a := π ⟨y₀, m₀⟩) (mt (kπ _).1 n₀)
  have n₁ : χ₁ ≠ 1 := fun e => h₁ (by rw [e]; rfl)
  have rk : r + 1 = 2 * h - 1 := ((r2_k1 oV kb rt hv (cχ χ₁) (nχ χ₁ n₁) (kχ χ₁) (Kk χ₁) fun _ _ => rfl).2).symm.trans (f ⟨_, cχ χ₁⟩ (nχ χ₁ n₁)).2
  have h2 : 2 ≤ h := uv.2.1.1
  have κ : ∀ χ, trace ℂ_[p] _ (Kk χ) = 1 + ∑ j, ((χ (π (c j)) : ℂ_[p]ˣ) : ℂ_[p]) + if χ = 1 then 2 else 0 := fun χ => by
    split_ifs with e
    · subst e
      rw [r2_k0 oV kb.1 (fun y => (kb.2 y).1) lg hv uv.2.1 (fun _ => rfl) (Kk 1) fun _ _ => rfl]
      have a : 2 * h = r + 2 := by omega
      have a' : 2 * (h : ℂ_[p]) = r + 2 := by exact_mod_cast a
      simp only [MonoidHom.one_apply, Units.val_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      linear_combination a'
    · rw [(r2_k1 oV kb rt hv (cχ χ) (nχ χ e) (kχ χ) (Kk χ) fun _ _ => rfl).1, add_zero]; rfl
  have fx : (Nat.card {y // rmT vO x₀ y = y} : ℂ_[p]) = if π x₀ = 1 then (Nat.card (V ⧸ W.subgroupOf V) : ℂ_[p]) else 0 := by
    have e : ∀ y, rmT vO x₀ y = π x₀ * y := QuotientGroup.mk_surjective.forall.2 fun g => congrArg (π x₀ * ·) (πv g)
    split_ifs with w
    · rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun y => by rw [e, w, one_mul])]
    · have : IsEmpty {y // rmT vO x₀ y = y} := ⟨fun y => w (mul_eq_right.1 ((e y.1).symm.trans y.2))⟩
      simp
  have keW : ∀ y, u y ∈ W ↔ y ∈ W := fun y => by
    by_cases m : y ∈ V
    · exact vO ⟨y, m⟩
    · exact iff_of_false (fun a => m ((kb.2 y).1.1 (le a))) fun a => m (le a)
  have T := b'.tr (k := conj x₀.1 * u) ((hasMultiplier_conj_one x₀.1).1.comp kb.1) ((IsNormalIn.ke (U := V) (O := W) ⟨le, nV⟩ oW x₀.2).mul ⟨oW, keW⟩)
  have e1 : ∑ χ : (V ⧸ W.subgroupOf V) →* ℂ_[p]ˣ, ((χ (π x₀) : ℂ_[p]ˣ) : ℂ_[p]) * (1 + ∑ j, ((χ (π (c j)) : ℂ_[p]ˣ) : ℂ_[p]) + if χ = 1 then 2 else 0) =
      (if π x₀ = 1 then (Nat.card (V ⧸ W.subgroupOf V) : ℂ_[p]) else 0) + (∑ j, if π (x₀ * c j) = 1 then (Nat.card (V ⧸ W.subgroupOf V) : ℂ_[p]) else 0) + 2 := by
    simp only [mul_add, mul_one, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm, r2_o1]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun j _ => by simp only [← Units.val_mul, ← map_mul]; exact r2_o1 _
    · simp
  have e2 : (∑ j, if π (x₀ * c j) = 1 then (Nat.card (V ⧸ W.subgroupOf V) : ℂ_[p]) else 0) = (Nat.card (V ⧸ W.subgroupOf V) : ℂ_[p]) * (Nat.card {j // (x₀ * c j).1 ∈ W} : ℕ) := by
    rw [Nat.card_eq_fintype_card (α := {j // (x₀ * c j).1 ∈ W}), Fintype.card_subtype, ← Finset.sum_boole, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases w : (x₀ * c j).1 ∈ W
    · rw [if_pos ((kπ _).2 w), if_pos w, mul_one]
    · rw [if_neg (mt (kπ _).1 w), if_neg w, mul_zero]
  rw [trace_funLeft_eq_card_fixed, fx, S] at t
  simp only [κ] at t
  rw [e1, e2] at t
  rw [T]
  show 2 - _ = -((Nat.card (V ⧸ W.subgroupOf V) : ℕ) : ℂ_[p]) * _
  linear_combination t
end ProPGrothendieck.SO.A.B
