import Gln.GaussianModel.Cohomology.Rank.Induced
import Mathlib.RingTheory.TensorProduct.Basic

noncomputable section
namespace GaussianCohomology
open Function TensorProduct

variable {R S L M N L' M' N' T : Type} [Ring R] [Ring S] [AddCommGroup T] [Module S T]
  [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup L'] [Module S L'] [AddCommGroup M'] [Module S M'] [AddCommGroup N'] [Module S N'] {φ : R →+* S}

instance {k : Type} [CommRing k] [Algebra k S] : IsScalarTower k S (Induced φ M) :=
  inferInstanceAs (IsScalarTower k S (_ ⧸ Balanced.rels M (rightAction φ)))

structure Induces (φ : R →+* S) (j : M → M') : Prop where
  add (x y : M) : j (x + y) = j x + j y
  smul (r : R) (x : M) : j (r • x) = φ r • j x
  induced : IsInduced (⟨⟨j, add⟩, smul⟩ : M →ₛₗ[φ] M')

theorem IsInduced.induces {j : M →ₛₗ[φ] M'} (h : IsInduced j) : Induces φ j := ⟨map_add j, j.map_smulₛₗ, h⟩

namespace Induces
variable {i : L → L'} {j : M → M'} {l : N → N'}

theorem exists_lin (h : Induces φ j) : ∃ j' : M →ₛₗ[φ] M', IsInduced j' ∧ j' = j := ⟨_, h.induced, rfl⟩

theorem exists_lift (h : Induces φ j) (v : M → T) (add : ∀ x y, v (x + y) = v x + v y) (smul : ∀ (r : R) x, v (r • x) = φ r • v x) :
    ∃ w : M' →ₗ[S] T, ∀ x, w (j x) = v x := ⟨_, h.induced.lift_apply ⟨⟨v, add⟩, smul⟩⟩

theorem exists_map (h : Induces φ j) (h' : Induces φ l) (p : M →ₗ[R] N) : ∃ w : M' →ₗ[S] N', ∀ x, w (j x) = l (p x) :=
  h.exists_lift _ (by simp [h'.add]) (by simp [h'.smul])

@[elab_as_elim] theorem induction (h : Induces φ j) {p : M' → Prop} (of : ∀ x, p (j x)) (smul : ∀ (s : S) z, p z → p (s • z))
    (add : ∀ y z, p y → p z → p (y + z)) (z) : p z := h.induced.induction z (fun s x => smul s _ (of x)) add

theorem hom_ext (h : Induces φ j) {f g : M' →ₗ[S] T} (e : ∀ x, f (j x) = g (j x)) : f = g := h.induced.hom_ext e

theorem of_universal (add : ∀ x y, j (x + y) = j x + j y) (smul : ∀ (r : R) x, j (r • x) = φ r • j x)
    (ex : ∀ (T : Type) [AddCommGroup T] [Module S T] (f : M →ₛₗ[φ] T), ∃ g : M' →ₗ[S] T, ∀ x, g (j x) = f x)
    (un : ∀ f g : M' →ₗ[S] M', (∀ x, f (j x) = g (j x)) → f = g) : Induces φ j := ⟨add, smul, .of_universal ex un⟩

theorem congr (h : Induces φ j) (e : M →+ N) (e' : M' →+ N') (b : Bijective e) (b' : Bijective e') (s : ∀ (r : R) x, e (r • x) = r • e x)
    (s' : ∀ (r : S) x, e' (r • x) = r • e' x) (w : ∀ x, l (e x) = e' (j x)) : Induces φ l :=
  ⟨b.2.forall₂.2 fun x y => by rw [← map_add, w, w, w, h.add, map_add], fun r => b.2.forall.2 fun x => by rw [← s, w, w, h.smul, s'],
    h.induced.congr (.ofBijective (⟨e.toAddHom, s⟩ : M →ₗ[R] N) b) (.ofBijective (⟨e'.toAddHom, s'⟩ : M' →ₗ[S] N') b') (by exact w)⟩

theorem bijective (h : Induces φ j) {j' : M → N'} (h' : Induces φ j') (q : M' →ₗ[S] N') (w : ∀ x, q (j x) = j' x) : Bijective q := by
  obtain ⟨p, e⟩ := h'.exists_lift j h.add h.smul
  exact bijective_iff_has_inverse.2 ⟨p, DFunLike.congr_fun (h.hom_ext (f := p ∘ₗ q) (g := .id) (by simp [w, e])),
    DFunLike.congr_fun (h'.hom_ext (f := q ∘ₗ p) (g := .id) (by simp [w, e]))⟩

theorem bijective_self (h : Induces φ j) (b : Bijective φ) : Bijective j := by
  let e := RingEquiv.ofBijective φ b
  let _ := Module.compHom M e.symm.toRingHom
  obtain ⟨w, hw⟩ := h.exists_lift (T := M) id (fun _ _ => rfl) fun r x => congrArg (· • x) (e.symm_apply_apply r).symm
  exact ⟨LeftInverse.injective (g := w) hw, h.induction (fun x => ⟨x, rfl⟩) (b.2.forall.2 fun r _ ⟨x, e⟩ => ⟨_, e ▸ h.smul r x⟩)
    fun _ _ ⟨x, a⟩ ⟨y, b⟩ => ⟨_, a ▸ b ▸ h.add x y⟩⟩

theorem retract (h : Induces φ j) (l : N →ₛₗ[φ] N') (p : N →ₗ[R] M) (q : M →ₗ[R] N) (p' : N' →ₗ[S] M') (q' : M' →ₗ[S] N') (e : ∀ x, q (p x) = x)
    (s : Surjective q') (a : ∀ x, p' (l x) = j (p x)) (b : ∀ x, q' (j x) = l (q x)) : IsInduced l := by
  refine .of_universal (fun T _ _ f => ?_) fun f g w => (LinearMap.cancel_right s).1 (h.hom_ext (by simp [b, w]))
  obtain ⟨w, hw⟩ := h.exists_lift (fun x => f (q x)) (by simp) (by simp)
  exact ⟨w ∘ₗ p', by simp [a, hw, e]⟩

section
variable {p : L →ₗ[R] M} {q : M →ₗ[R] N} {p' : L' →ₗ[S] M'} {q' : M' →ₗ[S] N'}

theorem ker [RegularRing R] (b : Induces φ j) (c : Induces φ l) (u : ∀ x, p' (i x) = j (p x)) (v : ∀ x, q' (j x) = l (q x)) (m : Injective p)
    (e : Exact p q) (m' : Injective p') (e' : Exact p' q') : Induces φ i := by
  have a := isInduced_of φ L
  obtain ⟨t, ht⟩ := a.induces.exists_map b p
  have x : Exact t q' := a.exact b.induced c.induced ht v e
  obtain ⟨s, hs⟩ := a.induces.exists_lift i (fun _ _ => m' (by simp [u, b.add])) fun _ _ => m' (by simp [u, b.smul])
  obtain rfl : p' ∘ₗ s = t := a.hom_ext (by simp [hs, u, ht])
  refine a.induces.congr (.id L) s.toAddMonoidHom bijective_id ⟨.of_comp (f := p') (a.injective b.induced ht m), fun y => ?_⟩
    (fun _ _ => rfl) s.map_smul fun x => (hs x).symm
  exact ((x _).1 (e'.apply_apply_eq_zero y)).imp fun _ h => m' h

theorem coker (a : Induces φ i) (b : Induces φ j) (u : ∀ x, p' (i x) = j (p x)) (v : ∀ x, q' (j x) = l (q x)) (e : Exact p q) (s : Surjective q)
    (e' : Exact p' q') (s' : Surjective q') : Induces φ l := by
  have c := isInduced_of φ N
  obtain ⟨t, ht⟩ := b.exists_map c.induces q
  have x : Exact p' t := a.induced.right_exact b.induced c u ht e s
  let g := (x.linearEquivOfSurjective (b.induced.surjective c ht s)).symm ≪≫ₗ e'.linearEquivOfSurjective s'
  exact c.induces.congr (.id N) g.toAddMonoidHom bijective_id g.bijective (fun _ _ => rfl) g.map_smul (s.forall.2 fun _ => by simp [← ht, ← v, g]; rfl)

end

theorem comp {U V : Type} [Ring U] [AddCommGroup V] [Module U V] {ψ : S →+* U} {j' : M' → V} (h : Induces φ j) (h' : Induces ψ j') :
    Induces (ψ.comp φ) fun x => j' (j x) :=
  ⟨by simp [h.add, h'.add], by simp [h.smul, h'.smul], h.induced.comp h'.induced (fun _ => rfl) fun _ => rfl⟩

theorem of_comp {U V : Type} [Ring U] [AddCommGroup V] [Module U V] {ψ : S →+* U} (j' : M' →ₛₗ[ψ] V) (h : Induces φ j)
    (h' : Induces (ψ.comp φ) fun x => j' (j x)) : IsInduced j' := by
  refine .of_universal (fun T _ _ f => ?_) fun f g e => h'.hom_ext fun _ => e _
  obtain ⟨w, hw⟩ := h'.exists_lift (fun x => f (j x)) (by simp [h.add]) (by simp [h.smul])
  exact ⟨w, h.induction hw (by simp +contextual) (by simp +contextual)⟩

theorem conj (h : Induces φ j) {ψ : R →+* S} (θ : Sˣ) (e : ∀ r, θ * φ r = ψ r * θ) : Induces ψ fun x => θ.1 • j x := by
  refine of_universal (by simp [h.add]) (by simp [h.smul, smul_smul, e]) (fun T _ _ f => ?_) fun f g w =>
    h.hom_ext fun x => θ.isUnit.smul_left_cancel.1 (by simpa only [map_smul] using w x)
  obtain ⟨w, hw⟩ := h.exists_lift (fun x => θ⁻¹.1 • f x) (by simp) fun r x => θ.isUnit.smul_left_cancel.1 <| by
    rw [smul_smul _ (φ r), e]; simp [smul_smul]
  exact ⟨w, by simp [hw, smul_smul]⟩

theorem tensor {A B V V' : Type} [CommRing A] [CommRing B] [AddCommGroup V] [Module A V] [AddCommGroup V'] [Module B V'] [Module A M] [Module B M']
    [SMulCommClass A R M] [SMulCommClass B S M'] {ρ : A →+* B} {i : V → V'} (h : Induces φ j) (hi : Induces ρ i) (s : ∀ (a : A) x, j (a • x) = ρ a • j x) :
    ∃ t : M ⊗[A] V → M' ⊗[B] V', Induces φ t ∧ ∀ x v, t (x ⊗ₜ v) = j x ⊗ₜ i v := by
  obtain ⟨t, ht⟩ : ∃ t : M ⊗[A] V →+ M' ⊗[B] V', ∀ x v, t (x ⊗ₜ v) = j x ⊗ₜ i v :=
    ⟨(TensorProduct.map (σ₁₂ := ρ) ⟨⟨j, h.add⟩, s⟩ ⟨⟨i, hi.add⟩, hi.smul⟩).toAddMonoidHom, fun _ _ => rfl⟩
  refine ⟨t, of_universal t.map_add (fun r x => ?_) (fun T _ _ f => ?_) fun f g e => ?_, ht⟩
  · exact x.inductionOn (by simp [smul_tmul', ht, h.smul]) fun _ _ a b => by simp only [smul_add, map_add, a, b]
  · choose w hw using fun v => h.exists_lift (fun x => f (x ⊗ₜ v)) (by simp [add_tmul]) fun r x => f.map_smulₛₗ r (x ⊗ₜ v)
    let _ : Module B (M' →ₗ[S] T) :=
      { smul b g := g ∘ₗ DistribSMul.toLinearMap S M' b
        one_smul g := LinearMap.ext fun x => congrArg g (one_smul B x)
        mul_smul a b g := LinearMap.ext fun x => congrArg g (show (a * b) • x = b • a • x by rw [mul_comm, mul_smul])
        smul_zero _ := rfl
        smul_add _ _ _ := rfl
        add_smul a b g := LinearMap.ext fun x => (congrArg g (add_smul a b x)).trans (g.map_add ..)
        zero_smul g := LinearMap.ext fun x => (congrArg g (zero_smul B x)).trans g.map_zero }
    obtain ⟨W, hW⟩ := hi.exists_lift w (fun _ _ => h.hom_ext (by simp [hw, tmul_add])) fun a v => h.hom_ext fun x =>
      show _ = w v (ρ a • j x) by rw [← s, hw, hw, smul_tmul]
    obtain ⟨g, hg⟩ : ∃ g : M' ⊗[B] V' →+ T, ∀ x v, g (x ⊗ₜ v) = W v x :=
      ⟨liftAddHom (LinearMap.toAddMonoidHom'.comp W.toAddMonoidHom).flip fun b x v => congr($(W.map_smul b v) x).symm, fun _ _ => rfl⟩
    refine ⟨⟨g, fun r x => show g (r • x) = r • g x from ?_⟩, fun x => show g (t x) = _ from ?_⟩
    · exact x.inductionOn (by simp [smul_tmul', hg]) fun _ _ a b => by simp only [smul_add, map_add, a, b]
    · exact x.inductionOn (by simp [ht, hg, hW, hw]) fun _ _ a b => by simp only [map_add, a, b]
  · have key : ∀ v x, f (x ⊗ₜ v) = g (x ⊗ₜ v) := by
      refine hi.induction (fun v => h.induction (fun x => by rw [← ht, e]) (fun r x a => ?_) (by simp +contextual [add_tmul]))
        (fun b v a x => by rw [← smul_tmul, a]) (by simp +contextual [tmul_add])
      rw [← smul_tmul', map_smul, map_smul, a]
    exact LinearMap.ext fun x => x.inductionOn (fun _ _ => key _ _) (by simp +contextual)

section
variable {k K A B C : Type} [CommRing k] [CommRing K] [Ring A] [Ring B] [Ring C] [Algebra k A] [Algebra K B] [Algebra K C] {σ : k →+* K} {f : A →+* B}

theorem commutes (h : Induces σ f) (c : k) : f (algebraMap k A c) = algebraMap K B (σ c) := by
  simpa [Algebra.algebraMap_eq_smul_one] using h.smul c 1

theorem exists_algHom (h : Induces σ f) (g : A →+* C) (e : ∀ c, g (algebraMap k A c) = algebraMap K C (σ c)) : ∃ w : B →ₐ[K] C, ∀ a, w (f a) = g a := by
  obtain ⟨w, hw⟩ := h.exists_lift g g.map_add (by simp [Algebra.smul_def, e])
  refine ⟨.ofLinearMap w (by simpa using hw 1) ?_, hw⟩
  refine h.induction (fun a => h.induction (fun b => ?_) (by simp +contextual) (by simp +contextual [mul_add]))
    (by simp +contextual) (by simp +contextual [add_mul])
  rw [← map_mul, hw, hw, hw, map_mul]

theorem ringHom_ext {C : Type} [Ring C] (h : Induces σ f) {p q : B →+* C} (e : ∀ a, p (f a) = q (f a)) (s : ∀ c, p (algebraMap K B c) = q (algebraMap K B c)) :
    p = q := RingHom.ext <| h.induction e (by simp +contextual [Algebra.smul_def, s]) (by simp +contextual)

end

end Induces

theorem exists_contraction {C : ℕ → Type} [∀ p, AddCommGroup (C p)] [∀ p, Module R (C p)] [∀ p, Module.Projective R (C p)] (d : ∀ p, C p →ₗ[R] C (p + 1))
    (e : ∀ p, Exact (d p) (d (p + 1))) {n : ℕ} (z : ∀ p > n, Subsingleton (C p)) (p : ℕ) :
    ∃ (s : C (p + 1) →ₗ[R] C p) (t : C (p + 1 + 1) →ₗ[R] C (p + 1)), ∀ x, d p (s x) + t (d (p + 1) x) = x := by
  induction h : n - p generalizing p with
  | zero => exact ⟨0, 0, fun _ => (z _ (by omega)).elim ..⟩
  | succ m ih =>
    obtain ⟨t, t', ht⟩ := ih (p + 1) (by omega)
    have m (x) : (LinearMap.id - t ∘ₗ d (p + 1) : C (p + 1) →ₗ[R] _) x ∈ (d p).range := (e p _).1 <| by
      simpa [(e _).apply_apply_eq_zero, sub_eq_zero] using (ht (d _ x)).symm
    obtain ⟨s, hs⟩ := Module.projective_lifting_property (d p).rangeRestrict (LinearMap.codRestrict _ _ m) (d p).surjective_rangeRestrict
    exact ⟨s, t, fun x => add_eq_of_eq_sub congr(($hs x).1)⟩

end GaussianCohomology
