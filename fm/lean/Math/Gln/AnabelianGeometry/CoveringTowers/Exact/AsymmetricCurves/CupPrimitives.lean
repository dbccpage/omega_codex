import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Coordinates
import Gln.AnabelianGeometry.CoveringTowers.Exact.AsymmetricCurves.JohnsonHomomorphismModP

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Curve

open Function Matrix Characters

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G} {s t : Characters p Φ.kernel} {h : Φ.kernel → ZMod p} {c : Φ.group}

theorem character_eq_of_mk_eq (s : Characters p Φ.kernel) {x y : Φ.kernel} (h : Layer.mk _ x = Layer.mk _ y) :
    s x = s y := by
  simpa [add_neg_eq_zero] using s.apply_eq_zero_of_mem_derived (x := x * y⁻¹) (Layer.mk_eq_one_iff.1 (by simp [h]))

omit [Fact p.Prime] in
theorem mk_conj_of_mem_torelli (hc : c ∈ torelli Φ) (x : Φ.kernel) :
    Layer.mk _ (MulAut.conjNormal c x) = Layer.mk _ x := congr($(mem_torelli.1 hc) (Layer.mk _ x))

theorem character_conj (hc : c ∈ torelli Φ) (s : Characters p Φ.kernel) (x : Φ.kernel) :
    s (MulAut.conjNormal c x) = s x := character_eq_of_mk_eq s (mk_conj_of_mem_torelli hc x)

theorem sum_generator_eq_zero (hh : IsCupPrimitive s t h) :
    ∑ i, (s (generator Φ (.inl i)) * t (generator Φ (.inr i)) -
      s (generator Φ (.inr i)) * t (generator Φ (.inl i))) = 0 := by
  have key (n) (x y : Fin n → Φ.kernel) : h (List.ofFn fun i => x i * y i * (x i)⁻¹ * (y i)⁻¹).prod =
      ∑ i, (s (x i) * t (y i) - s (y i) * t (x i)) := by
    induction n with
    | zero => simpa using hh.map_one
    | succ n ih =>
      rw [List.ofFn_succ, List.prod_cons, hh.2, ih, hh.map_mul_inv (by simp), hh.map_conj, Fin.sum_univ_succ]
      simp
  have relation : surfaceRelator (generator Φ) = 1 := by
    have := congrArg (Profinite.ontoRange _ Φ.range_embedding) (SurfaceGroup.surfaceRelator_gen p g)
    rwa [map_surfaceRelator, map_one] at this
  rw [← key, ← hh.map_one, ← relation]
  rfl

theorem mem_range_of_isCupPrimitive {ι : Type} [Fintype ι] (card : Fintype.card ι + 2 = 2 * g)
    {ψ : (ι → ZMod p) →ₗ[ZMod p] Characters p Φ.kernel} (hψ : Injective ψ) {a : Φ.kernel} (hs : s a ≠ 0)
    (ha : ∀ l, ψ l a = 0) (cup : ∀ l, ∃ h, IsCupPrimitive s (ψ l) h) (hh : IsCupPrimitive s t h) (ht : t a = 0) :
    t ∈ Set.range ψ := by
  let v : Characters p Φ.kernel →ₗ[ZMod p] Fin g ⊕ Fin g → ZMod p := .pi fun i => evalAt p (generator Φ i)
  have hv : Injective v := fun u u' e => Characters.ext <| DFunLike.congr_fun (f := u.toHom) (g := u'.toHom) <|
    (topologicallyGenerates_generator Φ).hom_ext (Set.forall_mem_range.2 (congrFun e))
  let f : Module.Dual (ZMod p) (Fin g ⊕ Fin g → ZMod p) :=
    ∑ i, (v s (.inl i) • LinearMap.proj (.inr i) - v s (.inr i) • LinearMap.proj (.inl i))
  have hf : f ≠ 0 := fun e => hs <| congr($((map_eq_zero_iff v hv (x := s)).1 <| funext fun i => by
    have := congr($e (Pi.single i.swap 1))
    cases i <;> simpa [f, Pi.single_apply] using this) a)
  have mem {t h} (hh : IsCupPrimitive s t h) : f (v t) = 0 := by simpa [f, v] using sum_generator_eq_zero hh
  let L := ψ.coprod (LinearMap.toSpanSingleton _ _ s)
  have scalar {z} (hz : L z a = 0) : z.2 = 0 := by simpa [L, ha, hs] using hz
  have hL : Injective L := (injective_iff_map_eq_zero L).2 fun z hz =>
    have := scalar congr($hz a)
    Prod.ext (hψ (by simpa [L, this] using hz)) this
  have : LinearMap.range (v ∘ₗ L) = LinearMap.ker f := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨z, rfl⟩
      have : f (v s) = 0 := by simp [f, mul_comm]
      simp [L, this, mem (cup z.1).choose_spec]
    · have := f.finrank_ker_add_one_of_ne_zero hf
      rw [LinearMap.finrank_range_of_inj (f := v ∘ₗ L) (hv.comp hL)]
      simp at this ⊢
      omega
  obtain ⟨z, hz⟩ := this.ge (mem hh)
  obtain rfl : L z = t := hv hz
  exact ⟨z.1, by simp [L, scalar ht]⟩

theorem exists_mem_torelli_johnson_eq_two_mul (hρ : Φ.LiesOver ρ) (hh : IsCupPrimitive s t h) {e : Φ.group}
    (he : ∀ (u : Characters p Φ.kernel) x, u (MulAut.conjNormal e x) = u x) :
    ∃ c ∈ torelli Φ, ∀ x, h (MulAut.conjNormal c x) - h x = 2 * (h (MulAut.conjNormal e x) - h x) := by
  obtain ⟨w, hw⟩ := Φ.proj_surjective.exists.1 (ρ.full (-1) (SymplecticGroup.neg_mem (one_mem _)))
  have neg (u : Characters p Φ.kernel) (x) : u (MulAut.conjNormal w x) = -u x :=
    (character_eq_of_mk_eq u <| (layerEquiv hρ).injective <| Multiplicative.toAdd.injective <| by
      rw [← layerAction_mk, layerEquiv_layerAction]
      simp [hw, neg_mulVec]).trans (u.map_inv x)
  have defect (e : Φ.group) (he : ∀ x y, s (MulAut.conjNormal e x) * t (MulAut.conjNormal e y) = s x * t y) :
      ∃ u : Characters p Φ.kernel, ∀ x, h (MulAut.conjNormal e x) = u x + h x :=
    (IsCupPrimitive.exists_sub (h := fun x => h (MulAut.conjNormal e x))
      ⟨by simpa using (hh.act e⁻¹).1, fun x y => by simp only [map_mul, hh.2, he]⟩ hh).imp
        fun u hu x => by simp [hu]
  obtain ⟨u, hu⟩ := defect w (by simp [neg])
  obtain ⟨δ, hδ⟩ := defect e (by simp [he])
  refine ⟨e * w * (w * e)⁻¹, (mem_torelli_iff_hom_eq_one hρ).2 ?_,
    (MulAut.conjNormal (H := Φ.kernel) (w * e)).surjective.forall.2 fun x => ?_⟩
  · have : ρ.hom (Φ.proj (e * w)) = ρ.hom (Φ.proj (w * e)) := by simp [hw]
    rw [map_mul, map_mul, this, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
  · rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel_right]
    simp only [map_mul, MulAut.mul_apply, hu, hδ, he, neg]
    ring

theorem HasJohnsonElement.exists_johnsonElement_mem_torelli (H : HasJohnsonElement p Φ.kernel) (hρ : Φ.LiesOver ρ)
    (two : (2 : ZMod p) ≠ 0) : ∃ c ∈ torelli Φ, ∃ (s t : Characters p Φ.kernel) (h : _) (a x : Φ.kernel),
      IsCupPrimitive s t h ∧ s a ≠ 0 ∧ t a = 0 ∧ s x = 0 ∧ t x = 0 ∧ h (MulAut.conjNormal c x) ≠ h x := by
  obtain ⟨e, he, f, x, hf, hx, moved⟩ := H
  replace he (u : Characters p Φ.kernel) (x) : u (MulAut.conjNormal e x) = u x := he u.toHom x
  have lc : IsLocallyConstant f := (IsLocallyConstant.iff_exists_open _).2 fun x =>
    ⟨_, hf.preimage (continuous_const_mul x⁻¹), by simp, fun y hy => by simpa [inv_mul_eq_one, eq_comm (a := f x)] using hy⟩
  let s : Characters p Φ.kernel := mk (fun x => (f x).left) (lc.comp _).continuous (by simp)
  let t : Characters p Φ.kernel := mk (fun x => (f x).right) (lc.comp _).continuous (by simp)
  have hh : IsCupPrimitive s t fun x => (f x).corner := ⟨(lc.comp _).continuous, by simp [s, t]⟩
  have hs : s x = 0 := congr(($hx).left)
  have ht : t x = 0 := congr(($hx).right)
  have corner : (f (MulAut.conjNormal e x)).corner ≠ (f x).corner := fun h =>
    moved ((FiniteHeisenberg.ext (he s x) (he t x) h).trans hx)
  clear_value s t
  obtain ⟨a, ha⟩ : ∃ a, s a ≠ 0 := by
    by_contra! h
    exact corner (he (mk _ hh.1 fun x y => by simpa only [h, zero_mul, add_zero] using hh.2 x y) x)
  obtain ⟨c, hc, double⟩ := exists_mem_torelli_johnson_eq_two_mul hρ hh he
  have square : IsCupPrimitive s s fun x => s x ^ 2 / 2 :=
    ⟨(continuous_of_discreteTopology (f := fun z : ZMod p => z ^ 2 / 2)).comp s.continuous, fun x y => by
      simp only [s.map_mul]; field_simp; ring⟩
  refine ⟨c, hc, s, _, _, a, x, hh.add_right (square.smul_right (-t a / s a)), ha, by simp [ha], hs,
    by simp [hs, ht], ?_⟩
  rw [character_conj hc, add_ne_add_left, ← sub_ne_zero, double]
  exact mul_ne_zero two (sub_ne_zero.2 corner)

end MainClauses.AnabelianReciprocity.Tower.Exact.Curve
