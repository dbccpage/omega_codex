import Gln.GaussianModel.Arakelov.Digits.AdmissibleForms
import Gln.GaussianModel.Arakelov.MatrixModules.MatrixEntries

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Motive
open RamanujanBound RamanujanBound.Variety Digit Finset Arakelov.Place
open GaussianVarieties.Jets (evalFst evalFst_mul box_deg_induction box_induction)
open GaussianFoundations (Site)

section
variable {k : Type} [CommRing k] {X Y : Variety k} {d d' : ℕ} (F : Frame X d) (F' : Frame Y d')

theorem tmul_eq (a : X.A) (b : Y.A) : (a ⊗ₜ[k] b : (X.prod Y).A) = (X.snd Y).ring b * (X.fst Y).ring a :=
  .symm ((Algebra.TensorProduct.tmul_mul_tmul ..).trans (by simp))

@[reducible] def frameProd : Frame (X.prod Y) (d + d') where
  V g := .of (F.V g.1 × F'.V g.2)
  vec _ p := (X.snd Y).ring (F'.vec _ p.2) * (X.fst Y).ring (F.vec _ p.1)
  cov _ p := F'.cov _ p.2 ∘ₗ evalFst (F.cov _ p.1)
  vec_mem _ _ := (X.prod Y).mul_mem ((X.snd Y).map_mem (F'.vec_mem ..)) ((X.fst Y).map_mem (F.vec_mem ..)) (Prod.ext (zero_add _) (add_zero _))
  sum h := box_deg_induction h (fun a m b n => by
    conv_rhs => rw [← F.sum m, ← F'.sum n, map_sum, map_sum, sum_mul_sum, sum_comm]
    simp only [LinearMap.comp_apply, evalFst_mul, map_smul, smul_eq_mul]
    refine (Fintype.sum_prod_type _).trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_)
    simp only [Algebra.smul_def, map_mul, Map.Linear.commutes, Algebra.algebraMap_self_apply]; ring) fun _ _ a b => by simp only [map_add, add_smul, sum_add_distrib, a, b]
  vec_digits _ h := ((F'.vec_digits _ (h.map (.snd ..))).map _).mul ((F.vec_digits _ (h.map (.fst ..))).map _)
  cov_digits p s h := by
    obtain ⟨V, x, y, few, hx, hy, e⟩ := h.tensor (k := k) (A := X.A) (B := Y.A)
    refine (Digits.univ_sum (f := fun i v => F.cov _ (p i).1 (x i v) * F'.cov _ (p i).2 (y i v))
      ((F.cov_digits (fun i : Σ i, V i => (p i.1).1) ((s.map (.fst ..)).comp _) (digits₁_iff.1 hx)).mul
        (F'.cov_digits (fun i : Σ i, V i => (p i.1).2) ((s.map (.snd ..)).comp _) (digits₁_iff.1 hy))) few).congr fun i => ?_
    rw [e, map_sum]; exact sum_congr rfl fun v _ => by rw [tmul_eq, LinearMap.comp_apply, evalFst_mul, map_smul]; rfl
  card_le s := have ⟨a, p⟩ := F.card_le (s.map (.fst ..)); have ⟨b, q⟩ := F'.card_le (s.map (.snd ..))
    ⟨a * b, fun i => (Fintype.card_prod ..).trans_le ((Nat.mul_le_mul (p i) (q i)).trans_eq (by ring))⟩

theorem frameProd_box (g g' a b p q) :
    (frameProd F F').mat g g' ((X.snd Y).ring b * (X.fst Y).ring a) p q = F.mat _ _ a p.1 q.1 * F'.mat _ _ b p.2 q.2 := by
  change F'.cov _ _ (evalFst _ (_ * _ * _)) = _
  rw [mul_mul_mul_comm, ← map_mul, ← map_mul, evalFst_mul, map_smul]; rfl

theorem frameProd_push (g g' f p q) : (frameProd F F').mat g g' f p q = F'.mat _ _ (F.push _ _ f p.1 q.1) p.2 q.2 :=
  box_induction (fun a b => by rw [frameProd_box, F.push_box]; simp [Frame.mat_apply, mul_comm b, ← Algebra.smul_def]) (by simp +contextual) f

theorem frameProd_flip (g g' f p q) : (frameProd F F').mat g g' f p q = F.mat _ _ (F'.push _ _ ((Digit.flip X Y).ring f) p.2 q.2) p.1 q.1 :=
  box_induction (fun a b => by
    have : (Digit.flip X Y).ring ((X.snd Y).ring b * (X.fst Y).ring a) = (Y.snd X).ring a * (Y.fst X).ring b := by
      rw [map_mul, mul_comm]; exact congr($(Map.fst_pair (Y.snd X) (Y.fst X)).ring a * $(Map.snd_pair (Y.snd X) (Y.fst X)).ring b)
    rw [frameProd_box, this, F'.push_box]; simp [Frame.mat_apply, mul_comm a, ← Algebra.smul_def, mul_comm (F.cov _ _ _)]) (by simp +contextual) f

variable {F F'} in
theorem mat_frameProd {τ : Maass.Scale} {Λ Λ' : Type} {g h : τ → X.G} {g' h' : τ → Y.G} (P : Place Λ (F.V <| g ·)) (Q : Place Λ (F.V <| h ·))
    (P' : Place Λ' (F'.V <| g' ·)) (Q' : Place Λ' (F'.V <| h' ·)) (l) (x : τ → X.A) (y : τ → Y.A) (j n) :
    (P.prod P').mat l (Q.prod Q') (fun i => (frameProd F F').mat (g i, g' i) (h i, h' i) ((X.snd Y).ring (y i) * (X.fst Y).ring (x i))) j n =
      P.mat (.trans .inl l) Q (fun i => F.mat _ _ (x i)) j.1 n.1 * P'.mat (.trans .inr l) Q' (fun i => F'.mat _ _ (y i)) j.2 n.2 := by
  rw [← Matrix.kroneckerMap_apply (· * ·) (P.mat _ Q _), ← mat_kronecker]
  exact congrArg ((P.prod P').mat l (Q.prod Q') · j n) (funext₃ fun i => frameProd_box F F' (g i, g' i) (h i, h' i) (x i) (y i))
end

variable {τ : Maass.Scale} {Λ Λ' A B B' C : Type} [CommRing A] [CommRing B] [CommRing B'] [CommRing C] {V W V' W' : τ → Type}
  [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] [∀ i, Fintype (V' i)] [∀ i, Fintype (W' i)] (P : Place Λ V) (Q : Place Λ W) (P' : Place Λ' V') (Q' : Place Λ' W')

theorem shift_expand (l e) (φ : ∀ i, A →+ Matrix (V i) (W i) B) (x k n) :
    Legs.shift e (expand l P Q φ x k n) = expand (l.trans e) P Q φ (Legs.shift e x) k n := by
  induction x with | mk x
  rw [Legs.shift_mk, expand_mk, expand_mk, ← Matrix.map_apply (f := Legs.shift e), flat_shift]
  congr 1; funext i v w; exact (Rows.map_shift ..).symm

theorem map_unit_mul {i : τ} (l : Λ ↪ Site) (φ : A →+ B) (p q) (f : Stage A i) : Rows.map φ (unit l p q * f) = unit l p q * Rows.map φ f := by
  ext x y
  simp only [Rows.map_apply, Rows.mul_row, unit, Rows.shift_single]; split_ifs <;> simp

theorem map_stage (l i) (φ : A →+ B) (f k n) : Rows.map φ (stage l P Q i f k n) = stage l P Q i (f.map (Rows.map φ)) k n := by
  simp [stage_apply, apply_ite (Rows.map φ), map_unit_mul]

variable {φ : ∀ i, B →+ Matrix (V i) (W i) C} {ψ : ∀ i, A →+ Matrix (V' i) (W' i) B}

theorem expand_prod (l) {χ : ∀ i, A →+ Matrix (V i × V' i) (W i × W' i) C} (h : ∀ i a v w, χ i a v w = φ i (ψ i a v.2 w.2) v.1 w.1) (x k n) :
    expand l (P.prod P') (Q.prod Q') χ x k n = expand (.trans .inl l) P Q φ (expand (.trans .inr l) P' Q' ψ x k.2 n.2) k.1 n.1 := by
  induction x with | mk x
  rw [expand_mk, expand_mk, flat_flat]; erw [expand_mk]
  congr 1; funext i v w
  refine .trans ?_ (map_stage ..).symm
  rw [Matrix.of_apply]; congr 1; ext; simp [entries, h]

theorem expand_comm {l : Λ ↪ Site} {l' : Λ' ↪ Site} (d : ∀ j j', l j ≠ l' j') {φ' : ∀ i, B' →+ Matrix (V' i) (W' i) C} {ψ' : ∀ i, A →+ Matrix (V i) (W i) B'}
    (h : ∀ i a v w v' w', φ i (ψ i a v' w') v w = φ' i (ψ' i a v w) v' w') (x k n k' n') :
    expand l P Q φ (expand l' P' Q' ψ x k' n') k n = expand l' P' Q' φ' (expand l P Q ψ' x k n) k' n' := by
  induction x with | mk x
  rw [expand_mk, expand_mk]; erw [expand_mk, expand_mk]
  refine Legs.mk_congr fun i => ?_
  simp only [stage_apply, entries, AddMonoidHom.mk'_apply, Matrix.of_apply, Matrix.sum_apply, map_sum, mul_sum, ite_sum_zero]
  simp only [← Fintype.sum_prod_type' (α₁ := V i) (α₂ := W i), ← Fintype.sum_prod_type' (α₁ := V' i) (α₂ := W' i)]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  split_ifs <;> simp only [map_zero, mul_zero, map_unit_mul, ← mul_assoc]
  exact congr($(Rows.commute_shift d ..) * $(by ext; simp [h]))

end Arakelov.Motive
