import Gln.GaussianModel.Cohomology.Lifting.Presentation

noncomputable section
namespace GaussianCohomology.Lift
open RamanujanBound Variety TensorProduct Function CategoryTheory
variable {k K : Type} [Field k] [Field K] {X W : Variety k} {Y : Variety K} {Λ Λ' S N : Type} [Ring Λ] [Algebra k Λ]
  [Ring Λ'] [Algebra K Λ'] [Ring S] [Algebra k S] [Ring N] [Algebra k N] {ι κ : Type} [Fintype ι] [Fintype κ]
  {E : X.Rep Λ} {F : X.Rep S} {E' : Y.Rep Λ'} {x : ι → E} {y : κ → F} {p : Pres X Λ ι} {q : Pres X S κ}

abbrev Pres.along (p : Pres X Λ ι) (φ : Λ →ₐ[k] N) : Pres X N ι := p.map (.of (.id X) φ)

theorem hom_ev {G : X.Rep Λ} (u : E ⟶ G) (r) : u (ev E x r) = ev G (u <| x ·) r :=
  (map_sum ..).trans (Finset.sum_congr rfl fun i _ => (r i).inductionOn (by simp) (by simp +contextual))

theorem Pres.Holds.hom (h : p.Holds E x) {G : X.Rep Λ} (u : E ⟶ G) : p.Holds G (u <| x ·) := fun r m => by rw [← hom_ev, h r m, map_zero]

namespace Presents

theorem of_linear (m : ∀ i, x i ∈ E.deg (-p.deg)) (h : p.Holds E x) (s : Surjective (ev E x)) (u : E →ₗ[X.A] p.rep)
    (e : ∀ i l, u (E.act l (x i)) = p.rep.act l (p.gen i)) : Presents E x p := by
  classical
  have : u ∘ₗ ev E x = ev p.rep p.gen := free_ext (by simp [e])
  exact ⟨m, h, s, fun r z => p.presents.ker r (by simpa [z] using congr($this r).symm)⟩

variable (h : Presents E x p)
include h

theorem twist (g : X.G) : Presents (E.twist g) x { p with deg := p.deg + g } :=
  ⟨fun i => show x i ∈ E.deg (-(p.deg + g) + g) by simpa using h.mem i, h.holds, h.onto, h.ker⟩

theorem congr {q : Pres X Λ κ} (e : ι ≃ κ) (d : q.deg = p.deg) (iff : ∀ (F : X.Rep Λ) y, p.Holds F (y ∘ e) ↔ q.Holds F y) : Presents E (x ∘ e.symm) q := by
  classical
  obtain ⟨u, eq⟩ := h.exists_hom (y := q.gen ∘ e) (fun _ => d ▸ q.presents.mem _) ((iff ..).2 q.presents.holds)
  exact .of_linear (fun _ => d ▸ h.mem _) ((iff ..).1 (by simpa [comp_def] using h.holds))
    (h.onto.forall.2 fun r => ⟨r ∘ e.symm, e.symm.sum_comp fun i => scal E (r i) (x i)⟩) u.hom fun i l => by simpa using eq (Pi.single (e.symm i) (1 ⊗ₜ l))

theorem finite [X.Projective] (g : X.G) : Module.Finite Λ (E.Part g) :=
  have := Module.Finite.iff_fg.2 (X.fg_deg (g + p.deg))
  have : Module.Finite Λ ((X.O.times Λ Λ).Part (g + p.deg)) := .equiv (X.O.timesPart Λ Λ _)
  let f : (ι → (X.O.times Λ Λ).Part (g + p.deg)) →ₗ[Λ] (frees X Λ ι p.deg).Part g := ⟨⟨fun v => ⟨fun i => (v i).1, fun i _ => (v i).2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  .of_surjective ((evHom h.mem).part g ∘ₗ f) ((Rep.part_surjective (u := evHom h.mem) h.onto g).comp fun v => ⟨fun i => ⟨v.1 i, v.2 i trivial⟩, rfl⟩)

theorem of_universal (θ : Arrow X Λ Y Λ') (u : E →ₛₗ[θ.f.ring] E') (act : ∀ l m, u (E.act l m) = E'.act (θ.φ l) (u m))
    (mem : ∀ g, ∀ m ∈ E.deg g, u m ∈ E'.deg (θ.f.deg g)) (span : ∀ A : Submodule Y.A E', (∀ l m, E'.act l (u m) ∈ A) → ∀ m, m ∈ A)
    (univ : ∀ (F : Y.Rep Λ') (v : E →ₛₗ[θ.f.ring] F), (∀ l m, v (E.act l m) = F.act (θ.φ l) (v m)) → (∀ g, ∀ m ∈ E.deg g, v m ∈ F.deg (θ.f.deg g)) →
      ∃ w : E' →ₗ[Y.A] F, ∀ l m, w (E'.act l (u m)) = F.act l (v m)) : Presents E' (u <| x ·) (p.map θ) := by
  obtain ⟨v, a, b, c⟩ := h.exists_lift θ (p.map θ).presents.mem (p.map θ).presents.holds
  obtain ⟨w, e⟩ := univ _ v b c
  exact .of_linear (fun i => by simpa using mem _ _ (h.mem i)) (h.holds.map θ u act)
    (onto_of_span fun A s m => span A fun l => h.onto.forall.2 fun r => s l _ (map_ev θ u act r ▸ m _)) w (by simp [e, a])

theorem pull (f : Map W X) [f.Linear] : Presents (E.pull f) (f.toPull E <| x ·) (p.map (.of f (.id k Λ))) :=
  h.of_universal (E' := E.pull f) (.of f (.id k Λ)) (f.toPull E) (fun _ _ => rfl) (fun _ _ => f.toPull_mem)
    (fun A s m => Map.Pull.induction f (fun m => by have := s 1 m; rwa [map_one] at this) (fun _ _ => A.add_mem) (fun b _ => A.smul_mem b) m)
    fun _ v a _ => ⟨f.descLin v, fun l m => (f.descLin_toPull v (E.act l m)).trans (a l m)⟩

theorem map (φ : Λ →ₐ[k] N) : Presents (E.map φ) (E.toMap φ <| x ·) (p.along φ) :=
  h.of_universal (E' := E.map φ) (.of (.id X) φ) (E.toMap φ).hom (E.isMap φ).act (fun _ _ => (E.toMap φ).map_mem)
    (fun _ s m => (E.isMap φ).induces.induced.induction m s fun _ _ => add_mem)
    fun F v a d => let ⟨w, e⟩ := (E.isMap φ).exists_lift F ⟨v, d _ _⟩ a; ⟨w.hom, fun l m => (w.comm ..).trans (congrArg _ (e m))⟩

theorem change {θ : Arrow X Λ Y Λ'} {u} (c : Rep.IsChange θ.f θ.φ E E' u) : Presents E' (u <| x ·) (p.map θ) :=
  h.of_universal θ c.lin c.act (fun _ _ => c.mem) (fun _ s m => c.induces.induced.induction m s fun _ _ => add_mem) fun F v a _ => by
    obtain ⟨w, e⟩ : ∃ w : E' →ₗ[Λ'] F, ∀ l m, w (E'.act l (u m)) = F.act l (v m) :=
      ⟨c.induces.induced.lift ⟨v.toAddHom, a⟩, fun l m => (map_smul _ l _).trans (congrArg _ (c.induces.induced.lift_apply _ m))⟩
    obtain ⟨σ, g, -⟩ := c.changes
    refine ⟨⟨w.toAddHom, fun b z => show w _ = b • w z from g.induces.induced.induction b (fun s f => c.induces.induced.induction z (fun l m => ?_) (by simp +contextual))
      (by simp +contextual [add_smul])⟩, e⟩
    simpa [Rep.smul_def, c.smul, e, smul_comm s] using e (s • l) (f • m)

open Algebra.TensorProduct (includeLeft includeRight) in
theorem outer (h' : Presents F y q) :
    Presents (E.outer F) (fun z => x z.1 ⊗ₜ y z.2) ((p.along (includeLeft (S := k) (B := S))).box (q.along includeRight)) := by
  classical
  let a := Arrow.of (.id X) (includeLeft : Λ →ₐ[k] Λ ⊗[k] S)
  let b := Arrow.of (.id X) (includeRight : S →ₐ[k] Λ ⊗[k] S)
  let B := (p.map a).box (q.map b)
  have t (l s) (m : E) (n : F) : (E.outer F).act (l ⊗ₜ s) (m ⊗ₜ n) = E.act l m ⊗ₜ F.act s n := congr($(E.actOuter_tmul F l s) (m ⊗ₜ n))
  have c (r s) : a.ring r * b.ring s = b.ring s * a.ring r :=
    r.inductionOn (fun _ _ => s.inductionOn (by simp [a, b, mul_comm]) (by simp +contextual [mul_add, add_mul])) (by simp +contextual [mul_add, add_mul])
  have sa (c : X.A) (r) : a.ring (c • r) = c • a.ring r := r.inductionOn (by simp [a, smul_tmul']) (by simp +contextual)
  have sb (c : X.A) (r) : b.ring (c • r) = c • b.ring r := r.inductionOn (by simp [b, smul_tmul']) (by simp +contextual)
  obtain ⟨hp, hq⟩ := Pres.holds_box.1 B.presents.holds
  obtain ⟨w, e⟩ : ∃ w : (ι → X.A ⊗[k] Λ) →ₗ[X.A] (κ → X.A ⊗[k] S) →ₗ[X.A] B.rep, ∀ r s, w r s = ∑ i, ∑ j, scal B.rep (a.ring (r i) * b.ring (s j)) (B.gen (i, j)) :=
    ⟨.mk₂ _ (fun r s => ∑ i, ∑ j, scal B.rep (a.ring (r i) * b.ring (s j)) (B.gen (i, j))) (by simp [Finset.sum_add_distrib]) (by simp [sa, Finset.smul_sum])
      (by simp [Finset.sum_add_distrib]) (by simp [sb, Finset.smul_sum]), fun _ _ => rfl⟩
  obtain ⟨u, eu⟩ := h.desc w fun d r m => LinearMap.ext fun s => by
    rw [e, Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => by simp only [c]; simpa [ev_apply] using congrArg (scal _ (b.ring (s j) * a.ring d)) (hp j _ ⟨r, m, rfl⟩)
  obtain ⟨v, ev'⟩ := h'.desc u.flip fun d s m => LinearMap.ext <| h.onto.forall.2 fun r => by
    rw [LinearMap.flip_apply, eu, e]
    exact Finset.sum_eq_zero fun i _ => by simpa [ev_apply] using congrArg (scal _ (a.ring (r i) * b.ring d)) (hq i _ ⟨s, m, rfl⟩)
  have key : Surjective (ev (E.outer F) fun z : ι × κ => x z.1 ⊗ₜ y z.2) := onto_of_span fun A s m z => z.inductionOn (h.onto.forall.2 fun r => h'.onto.forall.2 fun r' => by
    simp only [ev_apply, sum_tmul, tmul_sum]
    refine sum_mem fun j _ => sum_mem fun i _ => ?_
    induction r i using TensorProduct.inductionOn with
    | add _ _ p q => simpa only [map_add, LinearMap.add_apply, add_tmul] using add_mem p q
    | tmul f l => induction r' j using TensorProduct.inductionOn with
      | add _ _ p q => simpa only [map_add, LinearMap.add_apply, tmul_add] using add_mem p q
      | tmul =>
        rw [scal_tmul, scal_tmul, smul_tmul_smul, ← t]
        exact A.smul_mem _ (s _ _ (by have := m (Pi.single (i, j) 1); rwa [ev_single, map_one] at this))) fun _ _ => add_mem
  refine .of_linear (fun z => Mod.tmul_mem _ _ (h.mem _) (h'.mem _) (neg_add ..).symm) (Pres.holds_box.2 ⟨fun j => ?_, fun i => ?_⟩) key (lift v.flip) fun z n => ?_
  · exact h.holds.map (E' := E.outer F) a ((TensorProduct.mk X.A E F).flip (y j)) fun l m => ((t l 1 m _).trans (by rw [map_one]; rfl)).symm
  · exact h'.holds.map (E' := E.outer F) b (TensorProduct.mk X.A E F (x i)) fun l m => ((t 1 l _ m).trans (by rw [map_one]; rfl)).symm
  refine n.inductionOn (fun l s => ?_) fun _ _ p q => by simp only [map_add, LinearMap.add_apply, p, q]
  have := congr($(ev' (Pi.single z.2 (1 ⊗ₜ s))) (ev E x (Pi.single z.1 (1 ⊗ₜ l))))
  rw [LinearMap.flip_apply, eu, e, Fintype.sum_eq_single z.1 (by simp +contextual), Fintype.sum_eq_single z.2 (by simp +contextual)] at this
  rw [t]
  simpa [-map_mul, a, b] using this

theorem product (h' : Presents F y q) (P : Pairing k Λ S N) : ∃ z, Presents (P.product E F) z ((p.along P.left).box (q.along P.right)) := by
  suffices e : (p.along P.left).box (q.along P.right) = _ from e ▸ ⟨_, (h.outer h').map P.both⟩
  simp only [Pres.along, Pres.map_box, Pres.map_map]
  congr 2 <;> exact Arrow.ext rfl (by ext; simp)

end Presents
end GaussianCohomology.Lift
