import Gln.GaussianModel.Cohomology.Rank.Tensor

namespace GaussianCohomology
open Function

variable {R R' S S' N M U U' V V' W G G' H T : Type} [Ring R] [Ring R'] [Ring S] [Ring S'] [Ring N] [Ring M]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module S V] [AddCommGroup W] [Module S' W] [AddCommGroup U'] [AddCommGroup V']
  [AddCommGroup G] [Module N G] [AddCommGroup G'] [Module N G'] [AddCommGroup H] [Module M H] [AddCommGroup T] [Module M T]

structure Bilinear (l : R →+* N) (r : S →+* N) (b : U → V → G) : Prop where
  add_left (u u' v) : b (u + u') v = b u v + b u' v
  add_right (u v v') : b u (v + v') = b u v + b u v'
  smul_left (x : R) (u v) : b (x • u) v = l x • b u v
  smul_right (y : S) (u v) : b u (y • v) = r y • b u v

structure IsTensor (l : R →+* N) (r : S →+* N) (b : U → V → G) : Prop extends Bilinear l r b where
  lift (T : Type) [AddCommGroup T] [Module N T] (f : U → V → T) : Bilinear l r f → ∃ g : G →ₗ[N] T, ∀ u v, g (b u v) = f u v
  span (A : Submodule N G) : (∀ u v, b u v ∈ A) → ∀ z, z ∈ A

variable {l : R →+* N} {r : S →+* N} {l' : R →+* M} {r' : S →+* M} {χ : N →+* M} {b : U → V → G} {b' : U → V → G'}

theorem Bilinear.symm (h : Bilinear l r b) : Bilinear r l fun v u => b u v :=
  ⟨fun _ _ _ => h.add_right .., fun _ _ _ => h.add_left .., fun _ _ _ => h.smul_right .., fun _ _ _ => h.smul_left ..⟩

theorem Bilinear.zero_left (h : Bilinear l r b) (v) : b 0 v = 0 := by simpa using h.add_left 0 0 v
theorem Bilinear.zero_right (h : Bilinear l r b) (u) : b u 0 = 0 := h.symm.zero_left u

theorem Pairing.isTensor {k : Type} [CommRing k] [Algebra k R] [Algebra k S] [Algebra k N] (P : Pairing k R S N) :
    IsTensor (P.left : R →+* N) (P.right : S →+* N) fun (u : U) (v : V) => P.tmul u v where
  add_left := by simp
  add_right := by simp
  smul_left := by simp
  smul_right := by simp
  lift _ _ _ f h := ⟨P.lift f ⟨h.1, h.2, h.3, h.4⟩, by simp⟩
  span A h z := Tensor.induction z (fun n u v => A.smul_mem n (h u v)) fun _ _ => add_mem

namespace IsTensor
variable (h : IsTensor l r b)
include h

@[elab_as_elim] theorem induction {p : G → Prop} (z) (of : ∀ u v, p (b u v)) (add : ∀ y z, p y → p z → p (y + z))
    (smul : ∀ (n : N) z, p z → p (n • z)) : p z :=
  h.span ⟨⟨⟨{z | p z}, add _ _⟩, h.zero_left 0 ▸ of 0 0⟩, smul⟩ of z

theorem ext {f g : G →ₛₗ[χ] T} (e : ∀ u v, f (b u v) = g (b u v)) (z) : f z = g z :=
  h.induction z e (by simp +contextual) (by simp +contextual)

theorem symm : IsTensor r l fun v u => b u v :=
  ⟨h.1.symm, fun T _ _ _ f => (h.lift T _ f.symm).imp fun _ e v u => e u v, fun A e => h.span A fun _ _ => e ..⟩

theorem exists_semilinear {f : U → V → T} (hf : Bilinear l' r' f) (a : ∀ x, χ (l x) = l' x) (c : ∀ y, χ (r y) = r' y) :
    ∃ g : G →ₛₗ[χ] T, ∀ u v, g (b u v) = f u v :=
  let _ := Module.compHom T χ
  let ⟨g, e⟩ := h.lift T f ⟨hf.1, hf.2, fun x u v => by rw [hf.smul_left, ← a]; rfl, fun x u v => by rw [hf.smul_right, ← c]; rfl⟩
  ⟨⟨g.toAddHom, g.map_smul⟩, e⟩

theorem bijective (h' : IsTensor l r b') (g : G →ₗ[N] G') (e : ∀ u v, g (b u v) = b' u v) : Bijective g :=
  let ⟨g', e'⟩ := h'.lift G b h.1
  bijective_iff_has_inverse.2 ⟨g', h.ext (f := g' ∘ₗ g) (g := .id) (by simp [e, e']), h'.ext (f := g ∘ₗ g') (g := .id) (by simp [e, e'])⟩

theorem induced {j : G →ₛₗ[χ] H} (i : IsInduced j) (a : ∀ x, χ (l x) = l' x) (c : ∀ y, χ (r y) = r' y) : IsTensor l' r' fun u v => j (b u v) where
  add_left := by simp [h.add_left]
  add_right := by simp [h.add_right]
  smul_left := by simp [h.smul_left, a]
  smul_right := by simp [h.smul_right, c]
  lift _ _ _ _ f := let ⟨g, e⟩ := h.exists_semilinear f a c; ⟨i.lift g, by simpa⟩
  span A e z := i.induction z (fun n z => A.smul_mem n (h.span (A.comap j) e z)) fun _ _ => add_mem

theorem isInduced {f : U → V → H} (h' : IsTensor l' r' f) (a : ∀ x, χ (l x) = l' x) (c : ∀ y, χ (r y) = r' y) (j : G →ₛₗ[χ] H)
    (e : ∀ u v, j (b u v) = f u v) : IsInduced j := ⟨(h.induced (isInduced_of χ G) a c).bijective h' _ (by simpa)⟩

theorem retract [Module R U'] [Module S V'] {f : U' → V' → G'} (p : U →ₗ[R] U') (q : V →ₗ[S] V') (π : G →ₗ[N] G') (ι : G' →ₗ[N] G) (s : Surjective π)
    (e : ∀ u v, π (b u v) = f (p u) (q v)) (w : ∀ u' v', ∃ u v, p u = u' ∧ q v = v' ∧ ι (f u' v') = b u v) : IsTensor l r f := by
  have hp : Surjective p := fun u' => let ⟨u, _, e, _⟩ := w u' 0; ⟨u, e⟩
  have hq : Surjective q := fun v' => let ⟨_, v, _, e, _⟩ := w 0 v'; ⟨v, e⟩
  refine ⟨?_, fun T _ _ t ht => ?_, fun A m => s.forall.2 (h.span (A.comap π) (by simp [e, m]))⟩
  · constructor <;> simp only [hp.forall, hq.forall, ← p.map_add, ← q.map_add, ← p.map_smul, ← q.map_smul, ← e] <;>
      simp [h.add_left, h.add_right, h.smul_left, h.smul_right]
  · obtain ⟨g, hg⟩ := h.lift T (fun u v => t (p u) (q v)) ⟨by simp [ht.1], by simp [ht.2], by simp [ht.3], by simp [ht.4]⟩
    refine ⟨g ∘ₗ ι, fun u' v' => ?_⟩
    obtain ⟨u, v, rfl, rfl, w⟩ := w u' v'
    simp [w, hg]

theorem comap_left [Module R' U'] {φ : R' →+* R} {j : U' →ₛₗ[φ] U} (i : IsInduced j) (c : ∀ x y, Commute (l x) (r y)) :
    IsTensor (l.comp φ) r fun u v => b (j u) v where
  add_left := by simp [h.add_left]
  add_right := by simp [h.add_right]
  smul_left := by simp [h.smul_left]
  smul_right := by simp [h.smul_right]
  lift T _ _ f hf := by
    obtain ⟨t, e⟩ : ∃ t : U →ₛₗ[l] V → T, ∀ u, t (j u) = f u :=
      let _ := Module.compHom (V → T) l
      let s : U' →ₛₗ[φ] V → T := ⟨⟨f, fun _ _ => funext (hf.1 _ _)⟩, fun _ _ => funext (hf.3 _ _)⟩
      ⟨⟨(i.lift s).toAddHom, (i.lift s).map_smul⟩, i.lift_apply s⟩
    refine (h.lift T t ⟨by simp, fun u _ _ => ?_, by simp, fun _ u _ => ?_⟩).imp fun g hg => by simp [hg, e]
    · exact i.induction u (by simp [e, hf.2]) (by simp +contextual [add_add_add_comm])
    · exact i.induction u (by simp [e, hf.4, smul_smul, (c _ _).eq]) (by simp +contextual)
  span A e := h.span A fun u v => i.induction u (fun x u => h.smul_left .. ▸ A.smul_mem _ (e u v)) fun _ _ a c => h.add_left .. ▸ add_mem a c

theorem comap [Module R' U'] [Module S' V'] {φ : R' →+* R} {ψ : S' →+* S} {j : U' →ₛₗ[φ] U} {j' : V' →ₛₗ[ψ] V} (i : IsInduced j) (i' : IsInduced j')
    (c : ∀ x y, Commute (l x) (r y)) : IsTensor (l.comp φ) (r.comp ψ) fun u v => b (j u) (j' v) :=
  ((h.comap_left i c).symm.comap_left i' fun _ _ => (c ..).symm).symm

theorem exists_triple {ρ : S' →+* M} {c : G → W → H} (h' : IsTensor χ ρ c) (comm : ∀ x y, Commute (χ x) (ρ y)) (f : U → V → W → T)
    (hf : ∀ w, Bilinear (χ.comp l) (χ.comp r) (f · · w)) (add : ∀ u v w w', f u v (w + w') = f u v w + f u v w')
    (smul : ∀ u v (y : S') w, f u v (y • w) = ρ y • f u v w) : ∃ g : H →ₗ[M] T, ∀ u v w, g (c (b u v) w) = f u v w := by
  obtain ⟨t, e⟩ := h.exists_semilinear (χ := χ) (l' := χ.comp l) (r' := χ.comp r) (f := f) ⟨fun _ _ _ => funext fun w => (hf w).1 ..,
    fun _ _ _ => funext fun w => (hf w).2 .., fun _ _ _ => funext fun w => (hf w).3 .., fun _ _ _ => funext fun w => (hf w).4 ..⟩ (fun _ => rfl) fun _ => rfl
  refine (h'.lift T t ⟨by simp, fun z _ _ => ?_, by simp, fun _ z _ => ?_⟩).imp fun g hg => by simp [hg, e]
  · exact h.induction z (by simp [e, add]) (by simp +contextual [add_add_add_comm]) (by simp +contextual)
  · exact h.induction z (by simp [e, smul]) (by simp +contextual) (by simp +contextual [smul_smul, (comm _ _).eq])

theorem ext_triple {ρ : S' →+* M} {c : G → W → H} (h' : IsTensor χ ρ c) {f g : H →ₗ[M] T} (e : ∀ u v w, f (c (b u v) w) = g (c (b u v) w)) (z) :
    f z = g z :=
  h'.ext (fun z w => h.induction z (e · · w) (by simp +contextual [h'.add_left]) (by simp +contextual [h'.smul_left])) z

end IsTensor

variable {k : Type} [CommRing k] [Algebra k R] [Algebra k S] [Algebra k N] {P : Pairing k R S N} (h : IsTensor (P.left : R →+* N) (P.right : S →+* N) b)
include h

theorem IsTensor.equiv : Nonempty (P.Tensor U V ≃ₗ[N] G) :=
  let ⟨g, e⟩ := P.isTensor.lift G b h.1; ⟨.ofBijective g (P.isTensor.bijective h g e)⟩

theorem IsTensor.finite [Module.Finite R U] [Module.Finite S V] : Module.Finite N G := .equiv h.equiv.some

theorem IsTensor.projective [Module.Finite R U] [Module.Finite S V] [Module.Projective R U] [Module.Projective S V] : Module.Projective N G :=
  .of_equiv h.equiv.some

theorem IsTensor.realModuleDim_eq_mul [Norm R] [Neumann R] [Norm S] [Neumann S] [Norm N] [Neumann N] : rdim N G = rdim R U * rdim S V := by
  rw [← P.realModuleDim_tensor, rdim, rdim, RamanujanBound.moduleLength_congr h.equiv.some]

end GaussianCohomology
