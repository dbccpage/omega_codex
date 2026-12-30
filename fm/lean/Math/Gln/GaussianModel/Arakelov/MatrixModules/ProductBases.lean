import Gln.GaussianModel.Arakelov.MatrixModules.FreeModuleSections

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Digit
open Function Finset RamanujanBound RamanujanBound.Variety
open GaussianVarieties.Jets (evalFst evalFst_mul box_deg_induction box_induction)
variable {k Λ Λ' : Type} [CommRing k] {X Y X' Y' : Variety k} {d d' : ℕ}

variable (X Y) in
def outer : X.A →ₗ[k] Y.A →ₗ[k] (X.prod Y).A := TensorProduct.mk k X.A Y.A

theorem outer_eq (f g) : (X.snd Y).ring g * (X.fst Y).ring f = outer X Y f g := (Algebra.TensorProduct.tmul_mul_tmul ..).trans (by simp; rfl)

namespace Frame
variable (F : Frame X d) (E : Frame Y d')

theorem cov_outer {g h} (p q a b) : E.cov h q (evalFst (F.cov g p) (outer X Y a b)) = F.cov g p a * E.cov h q b := by rw [← outer_eq, evalFst_mul, map_smul]; rfl

abbrev prod : Frame (X.prod Y) (d + d') where
  V g := .of (F.V g.1 × E.V g.2)
  vec _ p := outer X Y (F.vec _ p.1) (E.vec _ p.2)
  cov _ p := E.cov _ p.2 ∘ₗ evalFst (F.cov _ p.1)
  vec_mem _ p := outer_eq (X := X) (Y := Y) .. ▸ (X.prod Y).mul_mem ((X.snd Y).map_mem (E.vec_mem ..)) ((X.fst Y).map_mem (F.vec_mem ..)) (Prod.ext (zero_add _) (add_zero _))
  sum h := by
    refine box_deg_induction h (fun a u b v => ?_) fun _ _ u v => by simp only [map_add, add_smul, sum_add_distrib, u, v]
    conv_rhs => rw [outer_eq, ← F.sum u, ← E.sum v]
    simp only [outer_eq, LinearMap.comp_apply, cov_outer]; simp [Fintype.sum_prod_type_right, smul_sum, smul_smul, mul_comm]
  vec_digits p h := (((E.vec_digits (p · |>.2) (h.map (.snd ..))).map (X.snd Y).ring).mul ((F.vec_digits (p · |>.1) (h.map (.fst ..))).map (X.fst Y).ring)).congr fun _ => outer_eq ..
  cov_digits p s h := by
    obtain ⟨V, x, y, few, hx, hy, e⟩ := h.tensor (k := k) (A := X.A) (B := Y.A)
    refine (Digits.univ_sum (f := fun i v => F.cov _ (p i).1 (x i v) * E.cov _ (p i).2 (y i v))
      ((F.cov_digits (fun i : Σ i, V i => (p i.1).1) ((s.map (.fst ..)).comp Sigma.fst) (digits₁_iff.1 hx)).mul
        (E.cov_digits (fun i : Σ i, V i => (p i.1).2) ((s.map (.snd ..)).comp Sigma.fst) (digits₁_iff.1 hy))) few).congr fun i => ?_
    rw [e, map_sum]; exact sum_congr rfl fun _ _ => (cov_outer ..).symm
  card_le h := have ⟨C, a⟩ := F.card_le (h.map (.fst ..)); have ⟨D, b⟩ := E.card_le (h.map (.snd ..))
    ⟨C * D, fun i => (Fintype.card_prod ..).trans_le ((Nat.mul_le_mul (a i) (b i)).trans_eq (by ring))⟩

theorem prod_mat (a b f g p q) : (F.prod E).mat a b (outer X Y f g) p q = F.mat _ _ f p.1 q.1 * E.mat _ _ g p.2 q.2 :=
  (congrArg ((F.prod E).cov b q) (Algebra.TensorProduct.tmul_mul_tmul (F.vec _ p.1) f (E.vec _ p.2) g)).trans (cov_outer ..)

end Frame

abbrev Bases.prod (B : Bases Λ X) (C : Bases Λ' Y) : Bases (Λ ⊕ Λ') (X.prod Y) :=
  ⟨B.frame.prod C.frame, fun _ _ _ => (Frame.cov_outer ..).trans (by rw [B.basis, C.basis, ite_zero_mul_ite_zero]; simp [Prod.ext_iff]), fun g => (B.indexEmbedding g.1).prod (C.indexEmbedding g.2)⟩

structure Retract (p : Variety.Map X X') where
  [linear : p.Linear]
  inv : X.A →ₗ[k] X'.A
  left (f) : inv (p.ring f) = f
  right (g) : ∀ f ∈ X.deg (p.deg g), inv f ∈ X'.deg g ∧ p.ring (inv f) = f
  digits {I : Type} {u : I → ℕ} {f} : Digits u f → Digits u (inv <| f ·)

namespace Retract
variable {p : Variety.Map X X'} {q : Variety.Map Y Y'} (r : Retract p) (s : Retract q)

theorem _root_.Arakelov.Digit.prodMap_outer [p.Linear] [q.Linear] (f g) : (p.prodMap q).ring (outer X' Y' f g) = outer X Y (p.ring f) (q.ring g) :=
  (mul_comm ((X.fst Y).ring (p.ring f)) _).trans (outer_eq ..)

theorem _root_.Arakelov.Digit.prodMap_deg [p.Linear] [q.Linear] (g) : (p.prodMap q).deg g = (p.deg g.1, q.deg g.2) := Prod.ext (add_zero _) (zero_add _)

def prod [p.Linear] [q.Linear] : Retract (p.prodMap q) where
  inv := TensorProduct.map r.inv s.inv
  left := box_induction (fun a b => by rw [outer_eq, prodMap_outer]; exact congrArg₂ (outer X' Y' · ·) (r.left a) (s.left b)) fun _ _ a b => by rw [map_add, map_add, a, b]
  right g f h := by
    rw [prodMap_deg] at h
    refine box_deg_induction (C := fun f => TensorProduct.map r.inv s.inv f ∈ (X'.prod Y').deg g ∧ (p.prodMap q).ring (TensorProduct.map r.inv s.inv f) = f) h
      (fun a u b v => ?_) fun _ _ a b => by simp only [map_add, a.2, b.2, add_mem a.1 b.1, and_self]
    obtain ⟨u, e⟩ := r.right _ a u; obtain ⟨v, e'⟩ := s.right _ b v
    rw [outer_eq]
    exact ⟨Set.mem_of_eq_of_mem (outer_eq (r.inv a) (s.inv b)).symm ((X'.prod Y').mul_mem ((X'.snd Y').map_mem v) ((X'.fst Y').map_mem u) (Prod.ext (zero_add _) (add_zero _))),
      (prodMap_outer (r.inv a) (s.inv b)).trans (by rw [e, e'])⟩
  digits h := by
    obtain ⟨V, x, y, few, hx, hy, e⟩ := h.tensor (k := k) (A := X.A) (B := Y.A)
    refine (Digits.univ_sum (f := fun i v => (X'.snd Y').ring (s.inv (y i v)) * (X'.fst Y').ring (r.inv (x i v)))
      (((s.digits (digits₁_iff.1 hy)).map _).mul ((r.digits (digits₁_iff.1 hx)).map _)) few).congr fun i => ?_
    rw [e, map_sum]; exact sum_congr rfl fun _ _ => outer_eq ..

abbrev frame (F : Frame X d) : Frame X' d where
  V g := F.V (p.deg g)
  vec _ v := r.inv (F.vec _ v)
  cov _ v := have := r.linear; F.cov _ v ∘ₗ p.alg.toLinearMap
  vec_mem _ _ := (r.right _ _ (F.vec_mem ..)).1
  sum h := by simpa [r.left] using! congrArg r.inv (F.sum (p.map_mem h))
  vec_digits v h := r.digits (F.vec_digits v (h.map _))
  cov_digits v h f := F.cov_digits v (h.map _) (f.map p.ring)
  card_le h := F.card_le (h.map _)

theorem ring_vec (F : Frame X d) (g v) : p.ring ((r.frame F).vec g v) = F.vec _ v := (r.right _ _ (F.vec_mem ..)).2

theorem frame_mat (F : Frame X d) (a b f) : (r.frame F).mat a b f = F.mat _ _ (p.ring f) :=
  Matrix.ext fun _ _ => congrArg (F.cov _ _) ((p.ring.map_mul ..).trans (by rw [r.ring_vec]))

abbrev bases (B : Bases Λ X) : Bases Λ X' := ⟨r.frame B.frame, fun _ _ _ => (congrArg (B.frame.cov _ _) (r.ring_vec ..)).trans (B.basis ..),
  fun g => letI := (B.indexEmbedding (p.deg g)).dec; ⟨(B.indexEmbedding (p.deg g)).κ, fun n => (Equiv.cast (by rw [← map_nsmul])).toEmbedding.trans ((B.indexEmbedding (p.deg g)).emb n)⟩⟩

theorem op_eq [Countable k] [Fintype Λ] {τ} {O : Type} [Ring O] (B : Sections τ O Λ X) (a b) (f : τ → ∀ g h, Matrix (B.frame.V g) (B.frame.V h) k) :
    Sections.op ⟨r.bases B.1, B.ρ, B.l⟩ a b (f · _ _) = B.op (p.deg a) (p.deg b) (f · _ _) := by
  have {g g' h h' : ℕ+ → X.G} (e : ∀ n, g n = g' n) (e' : ∀ n, h n = h' n) (P : UniformIndexEmbedding Λ (B.frame.V <| g' ·)) (Q : UniformIndexEmbedding Λ (B.frame.V <| h' ·)) :
      B.ρ.mat B.l (UniformIndexEmbedding.place (V := (B.frame.V <| g ·)) ⟨P.κ, fun n => (Equiv.cast (by rw [e])).toEmbedding.trans (P.emb n)⟩ τ)
        (UniformIndexEmbedding.place (V := (B.frame.V <| h ·)) ⟨Q.κ, fun n => (Equiv.cast (by rw [e'])).toEmbedding.trans (Q.emb n)⟩ τ) (f · _ _) = B.ρ.mat B.l (P.place τ) (Q.place τ) (f · _ _) := by
    obtain rfl := funext e; obtain rfl := funext e'; rfl
  exact this (fun _ => map_nsmul ..) (fun _ => map_nsmul ..) (B.indexEmbedding _) (B.indexEmbedding _)

end Retract
end Arakelov.Digit
