import Gln.GaussianModel.FormsAsCovers.Bounds.FieldMixtures.Defs

noncomputable section

namespace FormsAsCovers.Bound.Field

open GaussianFoundations.Laurent Function
open GaussianFoundations (Site)
open QuaternionForms (NRing)

variable (K G Ω : Type) [OpField K] [MulAction GaussianFoundations.Laurent.Sym G] [Ring Ω]

structure Operators where
  const : K →+* Ω
  op : G → Ω
  comm_const {a : K} {x : G} : a ⫫ x → Commute (const a) (op x)
  comm {x y : G} : x ⫫ y → Commute (op x) (op y)
  symm (g : GaussianFoundations.Laurent.Sym) {f : FreeRing (K ⊕ G)} : FreeRing.lift (Sum.elim const op) f = 0 → FreeRing.lift (fun x => Sum.elim const op (g • x)) f = 0
  swaps (t : Finset (K ⊕ G)) : ∃ I : Finset Site, ∀ (g : GaussianFoundations.Laurent.Sym) (T : Set Site), T.Countable → ↑I ⊆ T → (∀ s ∈ T, g s = s) →
    ∃ θ : K, IsUnit θ ∧ Lies Tᶜ θ ∧ ∀ x ∈ t, const θ * Sum.elim const op x = Sum.elim const op (g • x) * const θ

variable {K G Ω} [Nominal G] (O : Operators K G Ω)

theorem Operators.exists_words : ∃ (𝔄 : Type) (_ : NRing 𝔄) (W : Words K 𝔄) (ρ : 𝔄 →+* Ω) (π : FreeRing (K ⊕ G) →+* 𝔄), Injective ρ ∧ Surjective π ∧
    (∀ f, ρ (π f) = FreeRing.lift (Sum.elim O.const O.op) f) ∧ (∀ (g : GaussianFoundations.Laurent.Sym) f, g • π f = π (FreeRing.map (g • ·) f)) ∧
    ∀ a, W.const a = π (.of (.inl a)) := by
  classical
  obtain ⟨𝔄, _, ρ, π, inj, onto, val⟩ : ∃ (𝔄 : Type) (_ : Ring 𝔄) (ρ : 𝔄 →+* Ω) (π : FreeRing (K ⊕ G) →+* 𝔄), Injective ρ ∧ Surjective π ∧
      ∀ f, ρ (π f) = FreeRing.lift (Sum.elim O.const O.op) f :=
    ⟨_, _, Subring.subtype _, (FreeRing.lift (Sum.elim O.const O.op)).rangeRestrict, Subtype.val_injective, RingHom.rangeRestrict_surjective _, fun _ => rfl⟩
  have (g : GaussianFoundations.Laurent.Sym) : ∃ m : 𝔄 →+* 𝔄, ∀ f, m (π f) = π (FreeRing.map (g • ·) f) := by
    refine ⟨π.liftOfSurjective onto ⟨π.comp (FreeRing.map (g • ·)), fun f (z : π f = 0) => inj ?_⟩, fun f => π.liftOfRightInverse_comp_apply ..⟩
    rw [map_zero, ← O.symm g (f := f) (by rw [← val, z, map_zero]), ← RingHom.comp_apply]; congr 1
    exact FreeRing.hom_ext (by simp [val])
  choose m hm using this
  have ext {a b : 𝔄 →+* 𝔄} (h : ∀ x, a (π (.of x)) = b (π (.of x))) (x) : a x = b x := congr($((RingHom.cancel_right onto).1 (FreeRing.hom_ext h)) x)
  let : MulSemiringAction GaussianFoundations.Laurent.Sym 𝔄 :=
    { smul g := m g, smul_zero g := (m g).map_zero, smul_add g := (m g).map_add, smul_one g := (m g).map_one, smul_mul g := (m g).map_mul
      one_smul := ext (b := .id _) (by simp [hm]), mul_smul g h := ext (b := (m g).comp (m h)) (by simp [hm, mul_smul]) }
  replace hm (g : GaussianFoundations.Laurent.Sym) (f) : g • π f = π (FreeRing.map (g • ·) f) := hm g f
  have fin (a : 𝔄) : ∃ t : Finset (K ⊕ G), a ∈ Subring.closure ((fun x => π (.of x)) '' t) := by
    obtain ⟨f, rfl⟩ := onto a
    induction f with
    | neg_one => exact ⟨∅, by simp⟩
    | of x => exact ⟨{x}, Subring.subset_closure (by simp)⟩
    | add a b p q | mul a b p q =>
      obtain ⟨s, p⟩ := p; obtain ⟨t, q⟩ := q
      replace p := Subring.closure_mono (Set.image_mono (Finset.coe_subset.2 (Finset.subset_union_left (s₂ := t)))) p
      replace q := Subring.closure_mono (Set.image_mono (Finset.coe_subset.2 (Finset.subset_union_right (s₁ := s)))) q
      exact ⟨s ∪ t, by simp only [map_add, map_mul, add_mem p q, mul_mem p q]⟩
  have ind {t : Finset (K ⊕ G)} {a} (h : a ∈ Subring.closure ((fun x => π (.of x)) '' t)) (P : Subring 𝔄) (k : ∀ x ∈ t, π (.of x) ∈ P) : a ∈ P :=
    Subring.closure_le.2 (Set.image_subset_iff.2 k) h
  have : Nominal (K ⊕ G) := ⟨by rintro (x | x) <;> exact (Nominal.lies x).of fun g e => by simp [e]⟩
  have lies (a : 𝔄) : Lies Set.univ a := (fin a).elim fun t h => (Nominal.lies (Subtype.val : t → _)).of fun g e =>
    ind h ((m g).eqLocus (.id _)) fun x k => (hm g _).trans (by simp [show g • x = x from congrFun e ⟨x, k⟩])
  have : Nominal 𝔄 := ⟨lies⟩
  have off {γ : Type} [MulAction GaussianFoundations.Laurent.Sym γ] {a : 𝔄} {z : γ} (d : a ⫫ z) (b : 𝔄) (k : ∀ x, x ⫫ z → Commute b (π (.of x))) : Commute b a := by
    obtain ⟨t, h⟩ := fin a
    obtain ⟨g, e, d⟩ := d.exists_copy (Subtype.val : t → _)
    exact e ▸ ind h ((Subring.centralizer {b}).comap (m g)) (fun x n _ q => by
      rw [q, show m g (π (.of x)) = _ from hm g _, FreeRing.map_of]; exact k _ (d.apply ⟨x, n⟩)) b rfl
  let : NRing 𝔄 := ⟨lies, fun {a b} d => .symm <| off d b fun x d => .symm <| off d.symm _ fun y d => .of_map inj <| by
    have l {a : K} {γ : Type} [MulAction GaussianFoundations.Laurent.Sym γ] {z : γ} (d : (.inl a : K ⊕ G) ⫫ z) : z ⫫ a := (d.of (by simp)).symm
    have r {a : G} {γ : Type} [MulAction GaussianFoundations.Laurent.Sym γ] {z : γ} (d : (.inr a : K ⊕ G) ⫫ z) : z ⫫ a := (d.of (by simp)).symm
    obtain x | x := x <;> obtain y | y := y <;> simp only [val, FreeRing.lift_of]
    exacts [(l (l d)).symm.commute.map O.const, O.comm_const (l (r d)).symm, (O.comm_const (r (l d))).symm, O.comm (r (r d)).symm]⟩
  let c : K →+* 𝔄 := .mk' ⟨⟨fun a => π (.of (.inl a)), inj (by simp [val])⟩, fun _ _ => inj (by simp [val])⟩ fun _ _ => inj (by simp [val])
  have hc (a) : c a = π (.of (.inl a)) := rfl
  have smul (g : GaussianFoundations.Laurent.Sym) (a) : c (g • a) = g • c a := ((hm g _).trans (by simp [hc])).symm
  refine ⟨𝔄, inferInstance, ⟨c, smul, fun s => ?_⟩, ρ, π, inj, onto, val, hm, hc⟩
  choose t mem using fin
  refine (O.swaps (s.biUnion t)).imp fun I h g T a b fix => ?_
  obtain ⟨θ, u, o, e⟩ := h g T a b fix
  refine ⟨c θ, u.map c, o.of fun g e => by rw [← smul, e], fun x n => ?_⟩
  refine Subring.closure_induction (p := fun x _ => SemiconjBy (c θ) x (m g x)) ?_ (by simp) (by simp) (fun _ _ _ _ p q => by simpa using p.add_right q)
    (by simp) (fun _ _ _ _ p q => by simpa using p.mul_right q) (mem x)
  rintro _ ⟨y, k, rfl⟩
  rw [show m g (π (.of y)) = _ from hm g _]
  exact inj (by simpa [hc, val] using e y (Finset.mem_biUnion.2 ⟨x, n, k⟩))

end FormsAsCovers.Bound.Field
