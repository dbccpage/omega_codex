import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.KTheory.Circle
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.KTheory.CocycleLineBundles
namespace ArtinAllFields.ComplexKTheory
open Matrix KTheoryExactness
open scoped Kronecker

section Ring
variable {R S T ι κ : Type} [CommRing R] [CommRing S] [CommRing T] [Fintype ι] [Fintype κ] {e : Matrix ι ι R} {f : Matrix κ κ R}

theorem K0.map_id : K0.map (RingHom.id R) = RingHom.id _ := RingHom.ext K0_map_id
theorem K0.map_comp (u : R →+* S) (v : S →+* T) : K0.map (v.comp u) = (K0.map v).comp (K0.map u) :=
  RingHom.ext fun x => (K0_map_map u v x).symm
theorem map_cls (u : R →+* S) (he : e * e = e) : K0.map u (cls e he) = cls (e.map u) (by rw [← Matrix.map_mul, he]) :=
  map_toK u (IdempotentMatrix.mk e he).v
theorem cls_eq (he hf) (a : Matrix ι κ R) (b : Matrix κ ι R) (h : a * b = e) (h' : b * a = f) : cls e he = cls f hf :=
  congrArg toK ((v_eq (P := ⟨e, he⟩) (Q := ⟨f, hf⟩)).2 ⟨a, b, h, h'⟩)
theorem cls_fromBlocks (he hf h) : cls (fromBlocks e 0 0 f) h = cls e he + cls f hf := toK.map_add (IdempotentMatrix.mk e he).v (IdempotentMatrix.mk f hf).v
theorem cls_add {f : Matrix ι ι R} (he hf h) (h₁ : e * f = 0) (h₂ : f * e = 0) : cls (e + f) h = cls e he + cls f hf :=
  (congrArg toK (v_orth he hf h h₁ h₂)).trans (toK.map_add _ _)
theorem cls_kronecker (he hf h) : cls (e ⊗ₖ f) h = cls e he * cls f hf := toK.map_mul (IdempotentMatrix.mk e he).v (IdempotentMatrix.mk f hf).v
theorem cls_one [DecidableEq ι] : cls (1 : Matrix ι ι R) (mul_one 1) = Fintype.card ι :=
  (congrArg toK (v_free (R := R) ι)).trans (_root_.map_natCast _ _)
theorem exists_cls (x : K0 R) : ∃ (P : Idem R) (m : ℕ), x = cls P.e P.idem - m := by
  obtain ⟨a, m, h⟩ := exists_eq_toK_sub_natCast x
  obtain ⟨P, rfl⟩ := of_surj a
  exact ⟨P, m, h⟩

theorem stable_of_cls_eq (he hf) (h : cls e he = cls f hf) : ∃ (m : ℕ) (a : Matrix (ι ⊕ Fin m) (κ ⊕ Fin m) R)
    (b : Matrix (κ ⊕ Fin m) (ι ⊕ Fin m) R), a * b = fromBlocks e 0 0 1 ∧ b * a = fromBlocks f 0 0 1 := by
  obtain ⟨m, hm⟩ := stable (a := (IdempotentMatrix.mk e he).v) (b := (IdempotentMatrix.mk f hf).v) h
  rw [← v_fin, ← v_add, ← v_add, v_eq] at hm
  exact ⟨m, hm⟩
end Ring

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

@[simp] theorem pull_id (x : K X) : pull (.id X) x = x := K0_map_id x
theorem pull_pull (f : C(X, Y)) (g : C(Y, Z)) (x : K Z) : pull f (pull g x) = pull (g.comp f) x := pull_pull' f g x
theorem point [Unique X] : Function.Bijective (Int.cast : ℤ → K X) := point'
theorem sum_bijective : Function.Bijective fun x : K (X ⊕ Y) =>
    (pull ⟨Sum.inl, continuous_inl⟩ x, pull ⟨Sum.inr, continuous_inr⟩ x) :=
  prod_bijective _ _ ⟨fun _ _ h => ContinuousMap.ext (Sum.rec (fun x => congrArg (·.1 x) h) fun y => congrArg (·.2 y) h),
    fun φ => ⟨⟨Sum.elim φ.1 φ.2, by fun_prop⟩, rfl⟩⟩

section Line
variable {Γ : Type} [Group Γ] (c : Cocycle Γ X)
theorem Cocycle.line_one : c.line 1 = 1 := line_one' c
theorem Cocycle.line_mul (χ ψ : Γ →* ℂ) : c.line (χ * ψ) = c.line χ * c.line ψ := line_mul' c χ ψ
theorem Cocycle.pull_line {f : C(Y, X)} {c' : Cocycle Γ Y} (h : c'.IsPull f c) (χ : Γ →* ℂ) : pull f (c.line χ) = c'.line χ :=
  pull_line' c h χ
end Line

variable [CompactSpace X]

theorem pull_homotopic {f g : C(X, Y)} (h : f.Homotopic g) : pull f = pull g :=
  let ⟨F⟩ := h; pull_path F.toContinuousMap F.apply_zero F.apply_one

theorem circle : Function.Bijective (Int.cast : ℤ → K Circle) := circle'

variable [T2Space X]

theorem half_exact [T2Space Y] (q : C(X, Y)) (hq : Function.Surjective q) (y : Y) (hi : Set.InjOn q {x | q x ≠ y}) (ξ : K X)
    (h : pull (⟨Subtype.val, continuous_subtype_val⟩ : C({x // q x = y}, X)) ξ = 0) : ∃ η, pull q η = ξ := by
  have := hq.compactSpace q.continuous
  have : CompactSpace {x // q x = y} := isCompact_iff_compactSpace.1 (isClosed_eq q.continuous continuous_const).isCompact
  have s : IsGlue (⟨Subtype.val, continuous_subtype_val⟩ : C({x // q x = y}, X)) (.const _ ()) q (.const _ y) :=
    ⟨(·.2), Subtype.val_injective, fun _ _ _ => rfl, fun d => .inl (hq d), fun x _ k => ⟨⟨x, k⟩, rfl⟩,
      fun a ha b hb => hi (fun k => ha ⟨⟨a, k⟩, rfl⟩) fun k => hb ⟨⟨b, k⟩, rfl⟩⟩
  exact ((milnor_of_glue s).k_ex ξ 0 (h.trans (_root_.map_zero _).symm)).imp fun _ => And.left

theorem prod_eq_zero {ι : Type} [Fintype ι] (A : ι → Set X) (hA : ∀ i, IsClosed (A i)) (hX : ∀ x, ∃ i, x ∈ A i) (ξ : ι → K X)
    (h : ∀ i, pull (⟨Subtype.val, continuous_subtype_val⟩ : C(A i, X)) (ξ i) = 0) : ∏ i, ξ i = 0 :=
  (pull_id _).symm.trans (prod_eq_zero' A hA ξ h .univ (.id X) (by simpa using hX))

end ArtinAllFields.ComplexKTheory
