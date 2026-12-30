import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.Pushforward.Places
import Gln.AnabelianGeometry.Foundations.Valuations.Specialization.Part01
noncomputable section
open Classical IsLocalRing
namespace PadicSections.G.FunctionFieldLanglands.PushforwardSpecialization
open GenericValuationFilter SpecializationOpenStabilizer SpecializationCoordinateChart SpecializationResidueSurjectivity SpecializationCocycleGluing PushforwardModel LocalSystemEquidistribution HE
theorem ext {D κ : Type} [CommRing D] [Field κ] [IsAlgClosed κ] (f₁ f₂ : D →+* κ) (h : ∀ x, f₁ x = 0 ↔ f₂ x = 0) (ha : ∀ y : κ, IsAlgebraic f₁.range y) :
    ∃ τ : κ →+* κ, ∀ x, τ (f₁ x) = f₂ x := by
  obtain ⟨φ, hφ⟩ : ∃ φ : f₁.range →+* κ, ∀ x, φ (f₁.rangeRestrict x) = f₂ x :=
    ⟨f₁.rangeRestrict.liftOfSurjective f₁.rangeRestrict_surjective ⟨f₂, fun x hx =>
      ((h x).1 (congrArg Subtype.val hx))⟩, fun x => by rw [RingHom.liftOfRightInverse_comp_apply]⟩
  obtain ⟨K, _, _, j, ψ, hψ⟩ : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (j : K →+* κ) (ψ : f₁.range →+* K), ∀ x, j (ψ (f₁.rangeRestrict x)) = f₂ x :=
    ⟨κ, _, inferInstance, RingHom.id _, φ, hφ⟩
  letI := ψ.toAlgebra
  have : FaithfulSMul f₁.range K := (faithfulSMul_iff_algebraMap_injective _ _).2 ((injective_iff_map_eq_zero _).2 fun x hx => by
    obtain ⟨x, rfl⟩ := f₁.rangeRestrict_surjective x
    exact Subtype.ext ((h x).2 (by rw [← hψ]; exact (congrArg j hx).trans (map_zero j))))
  have : Algebra.IsAlgebraic f₁.range κ := ⟨ha⟩
  let τ : κ →ₐ[f₁.range] K := IsAlgClosed.lift
  exact ⟨j.comp τ.toRingHom, fun x => (congrArg j (τ.commutes (f₁.rangeRestrict x))).trans (hψ x)⟩
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A B : Type} [CommRing A] [IsDomain A] [Algebra ka A]
  [CommRing B] [IsDomain B] [Algebra ka B]
theorem exists_pow_card_pow_eq_self_adjoin [Finite ka] [Algebra.IsAlgebraic ka kb] (t : Set kb) (ht : t.Finite) : ∃ n, 1 ≤ n ∧ ∀ x ∈ IntermediateField.adjoin ka t, x ^ Nat.card ka ^ n = x := by
  have := ht.to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := ka) (S := t) fun x _ => Algebra.IsIntegral.isIntegral x
  have := Module.finite_of_finite ka (M := IntermediateField.adjoin ka t)
  letI := Fintype.ofFinite (IntermediateField.adjoin ka t)
  refine ⟨Module.finrank ka (IntermediateField.adjoin ka t), Module.finrank_pos, fun x hx => ?_⟩
  rw [← Module.natCard_eq_pow_finrank, Nat.card_eq_fintype_card]
  exact congrArg Subtype.val (FiniteField.pow_card (⟨x, hx⟩ : IntermediateField.adjoin ka t))
omit [IsDomain A] in
theorem rat [Finite ka] [Algebra.IsAlgebraic ka kb] [h : Algebra.FiniteType ka A] (u : A →ₐ[ka] kb) : ∃ n, 1 ≤ n ∧ Rat n u := by
  obtain ⟨s, hs⟩ := h.1
  obtain ⟨n, hn, h⟩ := exists_pow_card_pow_eq_self_adjoin (ka := ka) (u '' s) (s.finite_toSet.image _)
  refine ⟨n, hn, fun a => h _ (IntermediateField.algebra_adjoin_le_adjoin _ _ ?_)⟩
  rw [← AlgHom.map_adjoin, hs]; exact ⟨a, trivial, rfl⟩
theorem per [Finite ka] [Algebra.IsAlgebraic ka kb] (x : kb) : ∃ N, 2 ≤ N ∧ x ^ N = x := by
  obtain ⟨n, hn, h⟩ := exists_pow_card_pow_eq_self_adjoin (ka := ka) {x} (Set.finite_singleton x)
  exact ⟨_, Nat.one_lt_pow (by omega) Finite.one_lt_card, h x (IntermediateField.mem_adjoin_simple_self _ x)⟩
omit [Algebra ka B] in
theorem back {e : FractionFieldClosure A →+* FractionFieldClosure B} {w : ValuationSubring (FractionFieldClosure B)} (hB : ∀ y : B, algebraMap B (FractionFieldClosure B) y ∈ w) (hkl : PlacesDifferByGeometricGroup e w) (hal : HasAlgebraicResidueField e w)
    (hc : ∀ c, e c ∈ w → ∃ x : Ab B, w.valuation (e c - x) < 1 ∧ ∃ N, 2 ≤ N ∧ x ^ N - x ∈ ctr w hB) (g : FractionFieldGaloisGroup B)
    (h1 : ∀ x y : Ab B, g (x : FractionFieldClosure B) = y → (x ∈ ctr w hB ↔ y ∈ ctr w hB)) (h2 : ∀ x y : Ab B, g (x : FractionFieldClosure B) = y → (∃ n, 2 ≤ n ∧ x ^ n - x ∈ ctr w hB) → y - x ∈ ctr w hB) :
    ∃ h ∈ ImageFixingElements e, ∀ x y : Ab B, (h⁻¹ * g) (x : FractionFieldClosure B) = y → y - x ∈ ctr w hB := by
  obtain ⟨κ, _, _, π, hπ, hres⟩ : ∃ (κ : Type) (_ : Field κ) (_ : IsAlgClosed κ) (π : w →+* κ), Function.Surjective π ∧ ∀ a, π a = 0 ↔ w.valuation a.1 < 1 :=
    ⟨_, _, GrdNineADropBasic_res_algClosed w, residue w, residue_surjective, fun a => by rw [residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]⟩
  have heq : ∀ a a' : w, π a = π a' ↔ w.valuation (a.1 - a'.1) < 1 := fun a a' => by rw [← sub_eq_zero, ← map_sub, hres]; rfl
  let i : Ab B →+* w := (Ab B).val.toRingHom.codRestrict w fun y => ab_mem hB y.2
  let γ : Ab B →+* Ab B := ((g : FractionFieldClosure B →+* FractionFieldClosure B).comp (Ab B).val.toRingHom).codRestrict (Ab B) fun y =>
    IsIntegral.map_of_comp_eq (RingHom.id B) (g : FractionFieldClosure B →+* FractionFieldClosure B) (RingHom.ext fun t => (galois_apply_algebraMap g t).symm) y.2
  obtain ⟨τ, hτ⟩ := ext (π.comp i) ((π.comp i).comp γ) (fun x => (hres _).trans ((mem_centre_iff₂ w hB x).symm.trans ((h1 x (γ x) rfl).trans
    ((mem_centre_iff₂ w hB _).trans (hres (i (γ x))).symm)))) fun y => by
    obtain ⟨y, rfl⟩ := hπ y
    refine hal κ _ π Subtype.val_injective hres (fun c h => ?_) (fun y h => isAlgebraic_algebraMap (R := (π.comp i).range) ⟨_, algebraMap B _ y, rfl⟩) y
    obtain ⟨x, hx, -⟩ := hc c h
    rw [(heq ⟨_, h⟩ (i x)).2 hx]
    exact isAlgebraic_algebraMap (R := (π.comp i).range) ⟨_, x, rfl⟩
  obtain ⟨h, a1, a2, a3⟩ := hkl κ (τ.comp π) π (fun a => by rw [← hres]; simp) hres (fun c h => by
    obtain ⟨x, hx, hN⟩ := hc c h
    rw [RingHom.comp_apply, (heq ⟨_, h⟩ (i x)).2 hx]
    exact (hτ x).trans ((heq _ _).2 ((mem_centre_iff₂ w hB _).1 (h2 x (γ x) rfl hN)))) fun y h =>
      (hτ (algebraMap B _ y)).trans (congrArg π (Subtype.ext (galois_apply_algebraMap g y)))
  refine ⟨h, a1, fun x y hxy => (mem_centre_iff₂ _ _ _).2 ((SpecializationValuationComparison.lt_of (h : FractionFieldClosure B →+* FractionFieldClosure B) a2 _).1 ?_)⟩
  have := lt_symm ((heq _ _).1 ((a3 (i x) ((a2 _).2 (i x).2)).trans (hτ x)))
  rw [RingHom.coe_coe, Subalgebra.coe_sub, map_sub, ← hxy, AlgEquiv.mul_apply, show h (h⁻¹ (g x)) = g x from h.apply_symm_apply _]
  exact this
variable [Algebra A B] [IsScalarTower ka A B]
theorem sp {b : B} {R : LadicGaloisSystem l B} {e : FractionFieldClosure A →+* FractionFieldClosure B} (h : PushforwardHypotheses ka kb b R e) (u : A →ₐ[ka] kb) {w : ValuationSubring (FractionFieldClosure B)} (hw : IsValuationCenteredAtZeroLocus b w)
    (hu : ∀ x, u x = 0 → w.valuation (algebraMap B _ (algebraMap A B x)) < 1) (h2 : ∀ g ∈ ImageFixingElements e, ∃ h ∈ ImageFixingElements e, (∀ a, h a ∈ w ↔ a ∈ w) ∧ R.ρ h = R.ρ g)
    (hz : ∀ z : B →ₐ[ka] kb, z b ≠ 0 → (∀ x, z (algebraMap A B x) = u x) → ∀ y, w.valuation (algebraMap B _ y) < 1 → z y = 0)
    (hk : ∀ g : FractionFieldGaloisGroup B, Geo g → (∀ x y : Ab B, g (x : FractionFieldClosure B) = y → (x ∈ ctr w hw.1 ↔ y ∈ ctr w hw.1)) →
      (∀ x y : Ab B, g (x : FractionFieldClosure B) = y → (∃ n, 2 ≤ n ∧ x ^ n - x ∈ ctr w hw.1) → y - x ∈ ctr w hw.1) →
      ∃ h ∈ ImageFixingElements e, ∀ x y : Ab B, (h⁻¹ * g) (x : FractionFieldClosure B) = y → y - x ∈ ctr w hw.1) :
    ∃ Q : Ideal (Ab B), Q.IsPrime ∧ algebraMap B (Ab B) b ∉ Q ∧
      (∀ y : B, algebraMap B (Ab B) y ∈ Q ↔ ∀ z : B →ₐ[ka] kb, z b ≠ 0 → (∀ x, z (algebraMap A B x) = u x) → z y = 0) ∧
      R.ρ '' {g | ∀ x, g (e x) = e x} = R.ρ '' {g | Geo g ∧ (∀ x y : Ab B, g (x : FractionFieldClosure B) = y → (x ∈ Q ↔ y ∈ Q)) ∧
        ∀ x y : Ab B, g (x : FractionFieldClosure B) = y → (∃ n, 2 ≤ n ∧ x ^ n - x ∈ Q) → y - x ∈ Q} := by
  obtain ⟨⟨_, hkb, -⟩, -, ⟨-, hB, -⟩, -, -, -, hR⟩ := h
  have := hkb.isAlgClosed
  have := hkb.isAlgebraic
  have hp := centre_isPrime₂ w hw.1
  have hb : algebraMap B (Ab B) b ∉ ctr w hw.1 := by rw [mem_centre_iff₂]; exact hw.2.not_lt
  refine ⟨ctr w hw.1, hp, hb, fun y => ⟨fun hy z a a' => hz z a a' y ((mem_centre_iff₂ _ _ _).1 hy), fun hy => by_contra fun hn => ?_⟩, Set.Subset.antisymm ?_ ?_⟩
  · obtain ⟨z, ph, a1, a2, a3⟩ := pt (ka := ka) (kb := kb) (ctr w hw.1) (b * y) (by rw [map_mul]; exact fun h => (hp.mem_or_mem h).elim hb hn)
    have a4 : ∀ x, u x = 0 → z (algebraMap A B x) = 0 := fun x hx => (a2 _).symm.trans (a3 _ ((mem_centre_iff₂ _ _ _).2 (hu x hx)))
    let z' := z.comp (IsScalarTower.toAlgHom ka A B)
    obtain ⟨τ, hτ⟩ := ext z'.toRingHom u.toRingHom (fun x => ⟨fun hx => by_contra fun h0 => by
      obtain ⟨N, hN, e'⟩ := per (ka := ka) (u x)
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hN
      have : z' (x ^ (N + 1) - 1) = 0 := a4 _ (by rw [map_sub, map_pow, map_one, sub_eq_zero]; exact mul_right_cancel₀ h0 ((pow_succ _ _).symm.trans (e'.trans (one_mul _).symm)))
      rw [map_sub, map_pow, show z' x = 0 from hx] at this
      simp at this, a4 x⟩) fun y => (Algebra.IsIntegral.isIntegral (R := ka) y).tower_top (A := z'.range) |>.isAlgebraic
    rw [map_mul, mul_ne_zero_iff] at a1
    exact a1.2 ((_root_.map_eq_zero τ).1 (hy (AlgHom.comp ⟨τ, fun t => (congrArg τ (z'.commutes t).symm).trans ((hτ _).trans (u.commutes t))⟩ z)
      ((_root_.map_ne_zero τ).2 a1.1) hτ))
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨h, a1, a2, a3⟩ := h2 g hg
    have hl := SpecializationValuationComparison.lt_of (h : FractionFieldClosure B →+* FractionFieldClosure B) a2
    refine ⟨h, ⟨fun x hx => ?_, fun x y e' => by rw [mem_centre_iff₂, mem_centre_iff₂, ← e']; exact (hl _).symm, fun x y e' ⟨n, hn, hx⟩ => ?_⟩, a3⟩
    · obtain ⟨n, hn, e'⟩ := isOfFinOrder_iff_pow_eq_one.1 hx
      obtain ⟨c, rfl⟩ := const_of e x fun V _ => (SpecializationValuationComparison.pow_mem_iff V x hn.ne').1 (e' ▸ V.one_mem)
      exact a1 c
    · obtain ⟨c, -, hc⟩ := (cst e (O := w.comap e) (w := w) (fun _ => Iff.rfl) x).2 fun V hV _ => by
        have h1 : V.valuation (x.1 ^ n - x.1) < 1 := SpecializationValuationComparison.lt_mono hV ((mem_centre_iff₂ _ _ _).1 hx)
        rw [← V.valuation_le_one_iff]
        by_contra! h0
        have h3 : V.valuation x.1 < V.valuation (x.1 ^ n) := by rw [map_pow]; exact lt_self_pow₀ h0 hn
        rw [Valuation.map_sub_eq_of_lt_left _ h3] at h1
        exact (h0.trans (h3.trans h1)).false
      have := (hl _).2 hc
      rw [RingHom.coe_coe, map_sub, a1 c, e'] at this
      exact (mem_centre_iff₂ _ _ _).2 (lt_trans' this (lt_symm hc))
  · rintro _ ⟨g, ⟨a1, a2, a3⟩, rfl⟩
    obtain ⟨h, b1, b2⟩ := hk g a1 a2 a3
    obtain ⟨z, ph, c1, c2, c3⟩ := pt (ka := ka) (kb := kb) (ctr w hw.1) b hb
    have := hR z c1 (h⁻¹ * g) ⟨ph, c2, fun x y e' => by rw [pow_zero, pow_one, ← sub_eq_zero, ← map_sub]; exact c3 _ (b2 x y e')⟩
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact ⟨h, b1, this⟩
end PadicSections.G.FunctionFieldLanglands.PushforwardSpecialization
