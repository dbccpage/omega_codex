import Gln.GaussianModel.ArthurParameters.Trace.Defs
import Gln.GaussianModel.ArthurParameters.BottSamelson.HodgeLatticeDeterminantDegree

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Word
open Matrix RamanujanBound Variety Equiv
variable {k R I J : Type} [Field k] [CommRing R] [Algebra k R] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem det_mem (A : Subalgebra k R) (Y : Matrix (I ⊕ J) (I ⊕ J) R) (left : ∀ S, (Y.submatrix S Sum.inl).det ∈ A) (right : ∀ r j, Y r (.inr j) ∈ A) : Y.det ∈ A := by
  classical
  let φ := (Perm.sumCongrHom I J).comp (.inl _ _)
  have bij : Function.Bijective fun p : (_ ⧸ φ.range) × Perm I => p.1.out * φ p.2 := by
    refine ⟨fun ⟨a, x⟩ ⟨b, y⟩ e => ?_, fun σ => ?_⟩
    · obtain rfl : a = b := by simpa [QuotientGroup.mk_mul_of_mem] using congr((↑$e : _ ⧸ φ.range))
      exact congrArg _ congr(($(Perm.sumCongrHom_injective (mul_left_cancel e))).1)
    · obtain ⟨τ, e⟩ := QuotientGroup.eq.1 (QuotientGroup.out_eq' (σ : _ ⧸ φ.range))
      exact ⟨(σ, τ), by simp only [e, mul_inv_cancel_left]⟩
  rw [det_apply', ← bij.sum_comp, Fintype.sum_prod_type]
  refine sum_mem fun q _ => ?_
  convert mul_mem (mul_mem (intCast_mem A (Perm.sign q.out)) (A.prod_mem (t := .univ) fun j _ => right (q.out (.inr j)) j)) (left (q.out ∘ .inl))
  rw [det_apply', Finset.mul_sum]
  exact Finset.sum_congr rfl fun τ _ => by simp [φ]; ring

theorem system_pt_eq {X Y : Variety k} {σ : Type} [Finite σ] (S : X.System σ) (T : Y.System σ) (v : X.Coords k) (w : Y.Coords k) :
    S.map.pt v.pt = T.map.pt w.pt ↔ ∃ c : kˣ, ∀ i, v.eval (S.val i) = c * w.eval (T.val i) := by
  have val {X : Variety k} (S : X.System σ) (v : X.Coords k) (i) : (v.map S.map).eval (MvPolynomial.X i) = v.eval (S.val i) := congrArg v.eval (MvPolynomial.aeval_X _ i)
  have mem (i : σ) : MvPolynomial.X i ∈ (space k σ).deg (1 : ℤ) := (ordinary_space k σ).mem i
  rw [← Coords.pt_map, ← Coords.pt_map]
  refine ⟨fun h => ?_, fun ⟨c, h⟩ => ?_⟩
  · obtain ⟨χ, h⟩ := Coords.pt_eq_iff.1 h
    exact ⟨(χ.val_isUnit (1 : ℤ)).unit, fun i => by rw [← val, ← val]; exact h _ _ (mem i)⟩
  · obtain ⟨u, e, p⟩ := (w.map T.map).exists_scale (show AddChar ℤ k from ⟨fun g => (c ^ g).1, by simp, by simp [_root_.zpow_add]⟩)
    refine (congrArg _ (Coords.ext (MvPolynomial.algHom_ext fun i => ?_))).trans e
    exact (val S v i).trans ((h i).trans (.symm ((p _ _ (mem i)).trans (congrArg₂ (· * ·) congr(($(zpow_one c)).1) (val T w i)))))

theorem Tower.Model.irr_le {P σ : Type} [AddCommGroup P] {T : Tower k P} {d} (M : T.Model d) {f : σ → M.X.A}
    (h : ∀ (K : Type) [Field K] [Algebra k K] (m : Gal K), ∃ r, (M.coords m).eval (f r) ≠ 0) : M.X.irr ≤ (Ideal.span (.range f)).radical := by
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun p ⟨sub, _⟩ => by_contra fun no => ?_
  obtain ⟨m, e⟩ := M.coords_surjective (K := p.ResidueField) ⟨IsScalarTower.toAlgHom .., fun h => no fun _ m => Ideal.algebraMap_residueField_eq_zero.1 (h m)⟩
  obtain ⟨r, ne⟩ := h _ m
  rw [e] at ne
  exact ne (Ideal.algebraMap_residueField_eq_zero.2 (sub (Ideal.subset_span ⟨r, rfl⟩)))
end ArthurParameters.Word

namespace ArthurParameters.Chevalley
open Matrix Cartan
open scoped MatrixGroups
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)
open Word Loop RamanujanBound
open scoped LaurentSeries
variable {w : List C.Node} {k : Type} [Field k] {j N : ℕ} {b : n}

variable {G} in
theorem IsBasis.minor_mem_model {V} (h : G.IsBasis b (G.chamber w (univ k) j) N V) (le : j ≤ w.length) (big : G.width w k j ≤ N) (S) :
    (V.submatrix S id).det ∈ (G.model w k).A := by
  obtain ⟨M, Y, big, p, mem⟩ : ∃ M Y, M ≤ N ∧ G.IsBasis b (G.chamber w (univ k) j) M Y ∧ ∀ S, (Y.submatrix S id).det ∈ (G.model w k).A :=
    ⟨_, _, big, (G.exists_basis w k j b).choose_spec, (G.exists_model w k).choose_spec.2 j le b⟩
  let e : G.inside b M ⊕ (G.inside b N \ G.inside b M :) ≃ G.inside b N := Fintype.equivOfCardEq <| by
    rw [Fintype.card_sum, add_comm]; simp only [Fintype.card_coe]
    exact Finset.card_sdiff_add_card_eq_card fun p => by simp [inside]; omega
  let Z : Matrix (window n N) (G.inside b M ⊕ (G.inside b N \ G.inside b M :)) (StepCoordinateRing k) :=
    of fun q => Sum.elim (fun c => if h : q.1 ∈ window n M then Y ⟨q, h⟩ c else 0) fun c => if q.1 = c.1 then 1 else 0
  have span (x) (m : embed (window n N) x ∈ G.lattice b (G.chamber w (univ k) j)) : ∃ c, Z *ᵥ c = x := by
    obtain ⟨c, f⟩ := p.exists_trunc m
    refine ⟨Sum.elim c (trunc _ (embed _ x)), funext fun q => .trans ?_ (congr_fun (trunc_embed x) q)⟩
    have low := G.lattice_le b p.1 m q.1.1 q.1.2
    generalize embed _ x = v at f low
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Z, of_apply, Sum.elim_inl, Sum.elim_inr, trunc_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_coe_sort _ fun c : n × ℤ => if q.1 = c then (v c.1).coeff c.2 else 0, Finset.sum_ite_eq]
    have : q.1 ∈ G.inside b N \ G.inside b M ↔ M < q.1.2 := by have := mem_window.1 q.2; simp only [inside, depth, Finset.mem_sdiff, Finset.mem_filter, mem_window]; omega
    by_cases r : q.1 ∈ window n M
    · simp only [this, r, (mem_window.1 r).2.not_gt, ↓reduceDIte, ↓reduceIte, add_zero]; exact congr_fun f ⟨_, r⟩
    · simp only [this, r, ↓reduceDIte, zero_mul, Finset.sum_const_zero, zero_add, ite_eq_left_iff]
      exact fun l => (low (by rw [mem_window] at r; dsimp only; omega)).symm
  obtain ⟨A, rfl⟩ : ∃ A, Z.submatrix id e.symm * A = V := by
    choose c f using fun i => span _ ((h.mem _).2 ⟨Pi.single i 1, rfl⟩)
    exact ⟨(of c)ᵀ.submatrix e.symm id, by rw [submatrix_mul_equiv]; ext q i; exact (congr_fun (f i) q).trans (by simp)⟩
  obtain ⟨U, f⟩ := h.split
  obtain ⟨c, f⟩ := const_of_isUnit (isUnit_det_of_left_inverse ((Matrix.mul_assoc ..).trans f))
  refine Set.mem_of_eq_of_mem (det_mul (Z.submatrix S e.symm) A) (show _ ∈ (G.model w k).A from ?_)
  rw [← f, ← det_submatrix_equiv_self e]
  refine mul_mem (det_mem _ _ (fun T => ?_) fun r i => by simp [Z, apply_ite (· ∈ (G.model w k).A)]) (algebraMap_mem _ c)
  by_cases! all : ∀ i, (S (e (T i))).1 ∈ window n M
  · convert mem fun i => ⟨_, all i⟩; ext i; simp [Z, all i, -mem_window]
  · obtain ⟨i, no⟩ := all
    rw [det_eq_zero_of_row_eq_zero i (by simp [Z, no, -mem_window])]; exact zero_mem _

theorem exists_lineDeg (s : C.Node) (b) : ∃ a, 2 * a = G.lineDeg b s := ⟨_, (G.hodge_eq (w := [s]) (k := ℚ) b le_rfl).2 0 one_pos⟩

def nodeDeg (s : C.Node) : ℤ := ∑ b, G.lineDeg b s / 2

theorem nodeDeg_pos (s) : 0 < G.nodeDeg s := pos_of_mul_pos_right (a := 2) (by
  rw [nodeDeg, Finset.mul_sum]; convert G.sum_lineDeg_pos s with b; obtain ⟨a, e⟩ := G.exists_lineDeg s b; omega) zero_le_two

variable (k) in
theorem eventually_system (le : j ≤ w.length) : ∀ᶠ N in Filter.atTop, ∃ S : (G.B w k).System (∀ b, G.inside b N → window n N),
    S.deg = (fun l : Fin w.length => if l < j then G.nodeDeg w[l] else 0) ∧ ∀ m : Gal k, ∃ V : ∀ b, _, (∀ b, G.IsBasis b (G.chamber w m j) N (V b)) ∧
      ∀ r, ((G.model w k).coords m).eval (S.val r) = ∏ b, ((V b).submatrix (r b) id).det := by
  filter_upwards [Filter.eventually_all.2 fun b => (G.balanced_chamber b w (univ k) j).eventually, Filter.eventually_ge_atTop (G.width w k j)] with N h big
  choose V h using h
  choose g mem using fun b => (h b).exists_degree
  have (b) (S : G.inside b N → window n N) : ∃ f : (G.B w k).A, f ∈ (G.B w k).deg (plain _ w.length (g b)) ∧
      ∀ (K : Type) [Field K] [Algebra k K] (m : Gal K), ((G.model w k).coords m).eval f = (((V b).map (value m)).submatrix S id).det := by
    have := forms_comp (plain _ w.length) (mem b S)
    simp only [map_add, map_sum, map_sub, show ∀ p, plain _ w.length (G.rowWt p) = 0 from fun _ => rfl, sub_self, Finset.sum_const_zero, add_zero] at this
    simp only [← IsBasis.value_minor]
    have m := (h b).minor_mem_model le big S
    generalize ((V b).submatrix S id).det = f at this m
    exact ⟨⟨f, m⟩, this, fun _ _ _ _ => rfl⟩
  choose f deg val using this
  refine ⟨⟨_, fun r => ∏ b, f b (r b), fun r => SetLike.prod_mem_graded (G.B w k).deg (fun b => plain _ w.length (g b)) _ fun b _ => deg b (r b),
    (G.model w k).irr_le fun K _ _ m => ?_⟩, funext fun l => (Finset.sum_apply l _ _).trans ?_, fun m => ⟨fun b => (V b).map (value m), fun b => (h b).at_gal m, ?_⟩⟩
  · choose r ne using fun b => ((h b).at_gal m).exists_minor
    exact ⟨r, by simp only [map_prod, val]; exact Finset.prod_ne_zero_iff.2 fun b _ => ne b⟩
  · have (b : n) : (g b).1 l = if l < j then G.lineDeg b w[l.1] / 2 else 0 := by have := ((h b).degree_eq le (mem b)).2 l l.2; omega
    simp [plain, this, nodeDeg]
  · simp only [map_prod, val, implies_true]
end ArthurParameters.Chevalley

namespace ArthurParameters.Trace
open RamanujanBound Variety Word Matrix
variable {ι n : Type} (k : Type) [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field k] [IsAlgClosed k] {C : Cartan ι} (G : Chevalley C n)

theorem exists_systems : ∃ a : C.Node → ℤ, (∀ s, a s ≠ 0) ∧ ∀ u w : List C.Node, ∀ i ≤ u.length, ∀ j ≤ w.length,
    ∃ (σ : Type) (_ : Finite σ) (S : (G.B u k).System σ) (T : (G.B w k).System σ),
      S.deg = (fun l : Fin _ => if l < i then a u[l] else 0) ∧ T.deg = (fun l : Fin _ => if l < j then a w[l] else 0) ∧
        ∀ x y, IsMax x → IsMax y → (S.map.pt x = T.map.pt y ↔ ch i x = ch j y) := by
  refine ⟨G.nodeDeg, fun s => (G.nodeDeg_pos s).ne', fun u w i li j lj => ?_⟩
  obtain ⟨N, ⟨S, dS, vS⟩, T, dT, vT⟩ := ((G.eventually_system k li).and (G.eventually_system k lj)).exists
  refine ⟨_, inferInstance, S, T, dS, dT, fun x y cx cy => ?_⟩
  obtain ⟨⟨m, rfl⟩, m', rfl⟩ := And.intro (exists_pt cx) (exists_pt cy)
  obtain ⟨⟨V, p, e⟩, V', p', e'⟩ := And.intro (vS m) (vT m')
  choose r ne using fun b => (p b).exists_minor
  have top := Finset.prod_ne_zero_iff.2 fun b (_ : b ∈ Finset.univ) => ne b
  rw [chamber_point li, chamber_point lj, pt, pt, system_pt_eq, eq_comm, QuotientGroup.eq]
  simp only [e, e']
  refine ⟨fun ⟨c, h⟩ => G.mem_I_of_lattice (Subgroup.mul_mem _ (inv_mem (G.chamber_mem w m' j)) (G.chamber_mem u m i)) fun b => ?_, fun h => ?_⟩
  · have split (V : ∀ b, Matrix (Chevalley.Loop.window n N) (G.inside b N) k) (s) : ∏ a, ((V a).submatrix (Function.update r b s a) id).det =
        ((V b).submatrix s id).det * ∏ a ∈ {b}ᶜ, ((V a).submatrix (r a) id).det := by
      rw [Fintype.prod_eq_mul_prod_compl b, Function.update_self]
      exact congrArg _ (Finset.prod_congr rfl (by simp +contextual))
    refine (p b).le_of_minors (p' b) (ne b).isUnit (c := c * (∏ a ∈ {b}ᶜ, ((V' a).submatrix (r a) id).det) / ∏ a ∈ {b}ᶜ, ((V a).submatrix (r a) id).det) fun s => ?_
    rw [← mul_div_assoc, eq_div_iff (Finset.prod_ne_zero_iff.2 fun a _ => ne a), ← split, h, split]; ring
  · choose c f using fun b => (p b).minors_of_le (p' b) (by rw [← G.lattice_mul b (G.chamber w m' j) h, mul_inv_cancel_left])
    simp only [f, Finset.prod_mul_distrib] at top ⊢
    exact ⟨.mk0 _ (right_ne_zero_of_mul top), fun _ => mul_comm _ _⟩

end ArthurParameters.Trace
