import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Characters
import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Surface
import Gln.AnabelianGeometry.CoveringTowers.Surface.Projective

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact

open Function Topology

variable {p : ℕ}

@[ext]
structure FiniteHeisenberg (p : ℕ) where
  left : ZMod p
  right : ZMod p
  corner : ZMod p

namespace FiniteHeisenberg

@[simps]
instance instMul : Mul (FiniteHeisenberg p) :=
  ⟨fun x y => ⟨x.left + y.left, x.right + y.right, x.corner + y.corner + x.left * y.right⟩⟩

@[simps]
instance instOne : One (FiniteHeisenberg p) := ⟨⟨0, 0, 0⟩⟩

@[simps]
instance instInv : Inv (FiniteHeisenberg p) := ⟨fun x => ⟨-x.left, -x.right, x.left * x.right - x.corner⟩⟩

instance instGroup : Group (FiniteHeisenberg p) :=
  .ofLeftAxioms (fun _ _ _ => by ext <;> simp only [mul_left, mul_right, mul_corner] <;> ring)
    (fun _ => by ext <;> simp) fun _ => by ext <;> simp

variable (p) in
def entries : FiniteHeisenberg p ≃ ZMod p × ZMod p × ZMod p where
  toFun x := (x.left, x.right, x.corner)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩

theorem isPGroup : IsPGroup p (FiniteHeisenberg p) :=
  .of_card (n := 3) (by simp only [Nat.card_congr (entries p), Nat.card_prod, Nat.card_zmod]; ring)

end FiniteHeisenberg

namespace Characters

variable {E : Type} [Group E] [TopologicalSpace E] {U U' : Subgroup E}

theorem exists_isCupPrimitive_of_isProjective [NeZero p] (hU : Surface.IsProjective p U)
    (s t : Characters p U) : ∃ h, IsCupPrimitive s t h := by
  let _ : TopologicalSpace (FiniteHeisenberg p) := ⊥
  have : DiscreteTopology (FiniteHeisenberg p) := ⟨rfl⟩
  have : Finite (FiniteHeisenberg p) := .of_equiv _ (FiniteHeisenberg.entries p).symm
  obtain ⟨β, hβ⟩ := hU (B := FiniteHeisenberg p)
    (.mk' (fun x => (Multiplicative.ofAdd x.left, Multiplicative.ofAdd x.right)) fun _ _ => rfl)
    FiniteHeisenberg.isPGroup (fun x => ⟨⟨x.1.toAdd, x.2.toAdd, 0⟩, rfl⟩) (s.toHom.prod t.toHom)
  refine ⟨fun x => (β x).corner, continuous_of_discreteTopology.comp β.continuous, fun x y => ?_⟩
  have hs : (β x).left = s x := congrArg Prod.fst (hβ x)
  have ht : (β y).right = t y := congrArg Prod.snd (hβ y)
  simp only [map_mul, FiniteHeisenberg.mul_corner, hs, ht]

namespace IsCupPrimitive

variable {s s' t t' : Characters p U} {h h' : U → ZMod p} (hh : IsCupPrimitive s t h)

include hh

protected theorem map_one : h 1 = 0 := by simpa using hh.2 1 1

protected theorem map_inv (x : U) : h x⁻¹ = s x * t x - h x := by
  have := hh.2 x x⁻¹
  rw [mul_inv_cancel, hh.map_one, t.map_inv] at this
  linear_combination -this

theorem map_conj (x y : U) : h (x * y * x⁻¹) = h y + (s x * t y - s y * t x) := by
  simp only [hh.2, hh.map_inv, Characters.map_mul, Characters.map_inv]
  ring

theorem map_mul_inv {x y : U} (hs : s x = s y) : h (x * y⁻¹) = h x - h y := by
  rw [hh.2, hh.map_inv, t.map_inv, hs]
  ring

theorem add_left (hh' : IsCupPrimitive s' t h') : IsCupPrimitive (s + s') t fun x => h x + h' x :=
  ⟨hh.1.add hh'.1, fun x y => by simp only [hh.2, hh'.2, Characters.add_apply]; ring⟩

theorem add_right (hh' : IsCupPrimitive s t' h') : IsCupPrimitive s (t + t') fun x => h x + h' x :=
  ⟨hh.1.add hh'.1, fun x y => by simp only [hh.2, hh'.2, Characters.add_apply]; ring⟩

theorem smul_left (a : ZMod p) : IsCupPrimitive (a • s) t fun x => a * h x :=
  ⟨continuous_const.mul hh.1, fun x y => by simp only [hh.2, Characters.smul_apply]; ring⟩

theorem smul_right (a : ZMod p) : IsCupPrimitive s (a • t) fun x => a * h x :=
  ⟨continuous_const.mul hh.1, fun x y => by simp only [hh.2, Characters.smul_apply]; ring⟩

protected theorem swap : IsCupPrimitive t s fun x => s x * t x - h x :=
  ⟨(s.continuous.mul t.continuous).sub hh.1, fun x y => by simp only [hh.2, Characters.map_mul]; ring⟩

theorem exists_sub (hh' : IsCupPrimitive s t h') : ∃ u : Characters p U, ∀ x, u x = h x - h' x :=
  ⟨mk (fun x => h x - h' x) (hh.1.sub hh'.1) fun x y => by simp only [hh.2, hh'.2]; ring, fun _ => rfl⟩

protected theorem comap (f : U' →ₜ* U) : IsCupPrimitive (comap f s) (comap f t) fun x => h (f x) :=
  ⟨hh.1.comp f.continuous, fun x y => (congrArg h (map_mul f x y)).trans (hh.2 _ _)⟩

variable [IsTopologicalGroup E]

variable [U.Normal]

protected theorem act (e : E) :
    IsCupPrimitive (act e s) (act e t) fun x => h (MulAut.conjNormal e⁻¹ x) :=
  hh.comap ⟨(MulAut.conjNormal e⁻¹).toMonoidHom,
    Continuous.subtype_mk (by fun_prop : Continuous fun x : U => e⁻¹ * x * e⁻¹⁻¹) _⟩

theorem eventually_conj_eq [CompactSpace U] : ∀ᶠ c in 𝓝 (1 : E), ∀ x, h (MulAut.conjNormal c x) = h x := by
  have hc : Continuous fun z : E × U => h (MulAut.conjNormal z.1 z.2) - h z.2 :=
    (hh.1.comp (Continuous.subtype_mk (by fun_prop : Continuous fun z : E × U => z.1 * z.2 * z.1⁻¹) _)).sub
      (hh.1.comp continuous_snd)
  refine (isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun (c : E) (x : U) => h (MulAut.conjNormal c x) - h x = 0) fun x _ => ?_).mono
      fun c hc x => sub_eq_zero.1 (hc x trivial)
  exact ((isOpen_discrete {0}).preimage hc).mem_nhds (by simp)

end IsCupPrimitive

end Characters

variable [Fact p.Prime] {g : ℕ} {G : ProfiniteGrp.{0}} (Φ : Extension (SurfaceGroup p g) G)

theorem isProjective_derived_kernel : Surface.IsProjective p (derived Φ.kernel 1) := by
  intro A B _ _ _ _ _ _ _ α hB hα f
  obtain rfl | hg := g.eq_zero_or_pos
  · refine ⟨1, fun x => ?_⟩
    have := (topologicallyGenerates_generator Φ).mem (U := ⊥) isClosed_singleton
      (Set.range_subset_iff.2 isEmptyElim) ⟨x, derived_kernel_le Φ 1 x.2⟩
    obtain rfl : x = 1 := by simpa using this
    simp
  have hindex : (derived (⊤ : Subgroup (SurfaceGroup p g)) 1).index = 0 := by
    have h : SurfaceGroup.abelianize p g _ = 1 := (SurfaceGroup.ker_abelianize p g).ge
      (Subgroup.pow_index_mem _ (SurfaceGroup.gen p g (.inl ⟨0, hg⟩)))
    rw [map_pow, SurfaceGroup.abelianize_gen] at h
    simpa using congrFun (congrArg Multiplicative.toAdd h) (.inl ⟨0, hg⟩)
  have hmap := Profinite.map_derived_top_of_range _ Φ.range_embedding 1
  have := Profinite.compactSpace_of_isClosed (isClosed_derived_top (E := SurfaceGroup p g) 1)
  let ι := Profinite.restrict Φ.embedding (U := derived ⊤ 1) fun x hx => hmap.le ⟨x, hx, rfl⟩
  let e := Profinite.equivOfBijective ι
    ⟨fun x y h => Subtype.ext (Φ.embedding_injective (congrArg Subtype.val h)), fun y =>
      let ⟨x, hx, h⟩ := hmap.ge y.2; ⟨⟨x, hx⟩, Subtype.ext h⟩⟩
  obtain ⟨β, hβ⟩ := SurfaceGroup.isProjective hg (isClosed_derived_top 1) hindex α hB hα (f.comp ι)
  exact ⟨β.comp ⟨e.symm.toMonoidHom, e.symm.continuous⟩, fun x =>
    (hβ _).trans (congrArg f (e.apply_symm_apply x))⟩

variable {Φ} in
theorem exists_isCupPrimitive (s t : DualModule Φ) : ∃ h, Characters.IsCupPrimitive s t h :=
  Characters.exists_isCupPrimitive_of_isProjective (isProjective_derived_kernel Φ) s t

end MainClauses.AnabelianReciprocity.Tower.Exact
