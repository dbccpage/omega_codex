import Gln.ArtinConjecture.AllFields.Lifts.WordAlgebra.Algebra
noncomputable section
namespace ArtinAllFields.GaloisLifts.DirectSummands
open ArtinSoluble ArtinSoluble.CA IsLocalRing WordAlgebraLifts Polynomial
variable {B R R' D D' κ α α' β : Type} [CommRing B] [CommRing R] [CommRing R'] [CommRing D] [CommRing D'] [Field κ]
  (M : WordAlgebraLifts.Mod B α β) (e : FreeAlgebra B α) (ψ : B →+* D) (u : FreeMonoid α → D)

structure IsForm : Prop where
  kills : ∀ f, M.act f = 0 → form ψ u f = 0
  one : u 1 = 1
  mul : ∀ f f', form ψ u (f * e * f') = form ψ u f * form ψ u f'

def Sees : Prop := ∃ a b, IsUnit (form ψ u (a * e * b))

variable {M e ψ u} {f f' P P' : FreeAlgebra B α} {j : ℤ} {I I' : Ideal B} {M' : WordAlgebraLifts.Mod R α β}

theorem form_smul (c : B) (f) : form ψ u (c • f) = ψ c * form ψ u f := LinearMap.map_smulₛₗ ..

theorem form_comp (t : D →+* D') (f) : form (t.comp ψ) (t ∘ u) f = t (form ψ u f) := by
  induction f using mon_ind with
  | of c w => simp only [form_smul, form_mon, map_mul]; rfl
  | add f f' a b => simp only [map_add, a, b]

theorem Sees.of (h : IsUnit (form ψ u P)) : Sees P ψ u := ⟨1, 1, by rwa [one_mul, mul_one]⟩

theorem Sees.map (h : Sees P ψ u) (t : D →+* D') : Sees P (t.comp ψ) (t ∘ u) := h.imp fun _ => .imp fun _ h => by rw [form_comp]; exact h.map t

theorem Sees.of_map (t : D →+* D') [IsLocalHom t] (h : Sees P (t.comp ψ) (t ∘ u)) : Sees P ψ u := by simpa only [Sees, form_comp, isUnit_map_iff] using h

theorem Sees.chg {g : B →+* R} {ψ : R →+* D} (h : Sees P (ψ.comp g) u) : Sees (chg g P) ψ u :=
  let ⟨a, b, h⟩ := h; ⟨WordAlgebraLifts.chg g a, WordAlgebraLifts.chg g b, by rwa [← map_mul, ← map_mul, form_chg]⟩

namespace IsForm

theorem ext [IsNoetherianRing B] {g : B →+* R} {ψ : R →+* D} (h : IsForm M e (ψ.comp g) u) (X : M.Ext M' g) (fin : M.Finite) (fl : g.Flat) : IsForm M' (chg g e) ψ u := by
  refine ⟨X.form fin fl h.kills, h.one, fun f f' => ?_⟩
  induction f using mon_ind with
  | add _ _ a b => simp only [add_mul, map_add, a, b]
  | of c w =>
    induction f' using mon_ind with
    | add _ _ a b => simp only [mul_add, map_add, a, b]
    | of c' w' =>
      have := h.mul (mon B w) (mon B w')
      simp only [← form_chg, map_mul, chg_mon] at this
      simp only [smul_mul_assoc, mul_smul_comm, form_smul, this]; ring

variable (h : IsForm M e ψ u)
include h

theorem map (t : D →+* D') : IsForm M e (t.comp ψ) (t ∘ u) :=
  ⟨fun f z => by rw [form_comp, h.kills f z, map_zero], by simp [h.one], fun _ _ => by simp only [form_comp, h.mul, map_mul]⟩

theorem congr (q : M.act f = M.act f') : form ψ u f = form ψ u f' := by
  rw [← sub_eq_zero, ← map_sub] at q ⊢; exact h.kills _ q

theorem map_one : form ψ u 1 = 1 := by rw [← (mon B).map_one, form_mon, h.one]

theorem map_e : form ψ u e = 1 := by simpa [h.map_one] using h.mul 1 1

theorem left (q : M.act P * M.act e = M.act P) (f) : form ψ u (P * f) = form ψ u P * form ψ u f := by
  rw [← h.mul]; exact h.congr (by simp only [map_mul, q])

theorem right (q : M.act e * M.act P = M.act P) (f) : form ψ u (f * P) = form ψ u f * form ψ u P := by
  rw [← h.mul]; exact h.congr (by simp only [map_mul, mul_assoc, q])

theorem lies (l : M.Line j (M.act P) I) (s : Sees P ψ u) : I ≤ RingHom.ker ψ := fun r m => by
  obtain ⟨a, b, s⟩ := s
  rw [RingHom.mem_ker, ← s.mul_left_eq_zero, ← form_smul, ← smul_mul_assoc, ← mul_smul_comm]
  exact h.kills _ (by rw [map_mul, map_mul, map_smul, l.smul_eq_zero.2 m, mul_zero, zero_mul])

theorem val (l : M.Line j (M.act P) I) (s : IsUnit (form ψ u P)) (a : M.act P * M.act e = M.act P) (b : M.act e * M.act P = M.act P) {r : B}
    (v : Val (M.act P) (M.act f) r) : ψ r = form ψ u f := by
  have one : form ψ u P = 1 := s.mul_left_cancel (by rw [← h.left a, mul_one]; exact h.congr (by rw [map_mul, l.idem]))
  have := h.congr (f := P * f * P) (f' := r • P) (by rw [map_mul, map_mul, map_smul]; exact v)
  simpa only [h.right b, h.left a, form_smul, one, one_mul, mul_one] using this.symm

theorem conj [IsLocalHom ψ] (l : M.Line j (M.act P) I) (s : Sees P ψ u) (s' : Sees P' ψ u) :
    ∃ (a b : _) (r : B), IsUnit r ∧ Val (M.act P) (M.act b * M.act P' * M.act a) r := by
  obtain ⟨⟨a, b, s⟩, a', b', s'⟩ := And.intro s s'
  refine ⟨b' * e * a, b * e * a', (l.exists_val _).imp fun r v => ⟨.of_map ψ _ (isUnit_of_mul_isUnit_left (y := form ψ u (a * P * b)) ?_), v⟩⟩
  have := (s.mul s').mul s
  rwa [← h.mul, ← h.mul, h.congr (f' := r • (a * P * b)), form_smul] at this
  rw [← smul_mul_assoc, ← mul_smul_comm, map_mul _ (a * r • P), map_mul _ a (r • P), map_smul, ← v]
  simp only [map_mul, mul_assoc]

theorem unique [IsLocalRing B] [Nontrivial D] [IsLocalHom ψ] (l : M.Line j (M.act P) I) (l' : M.Line j (M.act P') I') (s : Sees P ψ u) (s' : Sees P' ψ u) : I = I' :=
  let ⟨_, _, _, un, v⟩ := h.conj l s s'
  l.eq l' (ne_top_of_le_ne_top (RingHom.ker_ne_top ψ) (h.lies l s)) v un

omit h in
theorem form_fitting_idempotent_eq_one [IsCNL B] {ψ : B →+* κ} [IsLocalHom ψ] {u} (h : IsForm M e ψ u) (fin : M.Finite) (a : M.act P * M.act e = M.act P) (ne : form ψ u P ≠ 0) {q : B[X]}
    (fit : IsFit B (M.act P) (M.act (aeval P q))) : form ψ u (aeval P q) = 1 := by
  have := fin.finite_E
  have pw (n : ℕ) : form ψ u (P ^ n) = form ψ u P ^ n := by
    induction n with
    | zero => simp only [pow_zero, h.map_one]
    | succ n ih => simp only [pow_succ', h.left a, ih]
  have ev (q : B[X]) : form ψ u (aeval P q) = q.eval₂ ψ (form ψ u P) := by simp only [aeval_eq_sum_range, eval₂_eq_sum_range, map_sum, form_smul, pw]
  obtain ⟨Q, n, z, m⟩ := small_iff.1 fit.small
  have := h.kills (aeval P (Q.comp (X * (1 - q)))) (by rw [aeval_comp, ← aeval_algHom_apply]; simpa only [map_mul, map_sub, _root_.map_one, aeval_X] using z)
  rw [ev, eval₂_comp, ← eval_map, show Q.map ψ = (Q.map (residue B)).map (ResidueField.lift ψ) from (map_map (residue B) (ResidueField.lift ψ) Q).symm, m] at this
  simp [ne, sub_eq_zero] at this
  rw [ev, ← this.1]

end IsForm

theorem lim_zero [IsNoetherianRing B] (y : (ℕ → B) →+* D) {ι : Type} [Fintype ι] (s : ι → D) (c : ι → ℕ → B) (h : ∀ m, ∑ i, cst y (c i m) * s i = 0) :
    ∑ i, y (c i) * s i = 0 := by
  let _ := (cst y).toAlgebra
  obtain ⟨n, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (LinearMap.ker (Fintype.linearCombination B s)))
  choose a ha using fun m => (Submodule.mem_span_range_iff_exists_fun B).1 (hg.ge (show (c · m) ∈ LinearMap.ker (Fintype.linearCombination B s) from h m))
  have e (i) : c i = ∑ k, (a · k) * fun _ => g k i := funext fun m => by simpa using (congrFun (ha m) i).symm
  have z (k) : ∑ i, y (fun _ => g k i) * s i = 0 := hg.le (Submodule.subset_span ⟨k, rfl⟩)
  simp only [e, map_sum, map_mul, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, z, mul_zero, Finset.sum_const_zero]

theorem lim_sum {y : (ℕ → B) →+* R} {r : R →+* D} {K f F} (h : Lim (α := α) y K f F) (k : ∀ f ∈ K, form (r.comp (cst y)) u f = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (s : ι → D) (c : ι → ℕ → B), (∀ m, ∑ i, r (cst y (c i m)) * s i = form (r.comp (cst y)) u (f m)) ∧ ∑ i, r (y (c i)) * s i = form r u F := by
  induction h with
  | term c b => exact ⟨Unit, inferInstance, fun _ => form (r.comp (cst y)) u b, fun _ => c, fun m => by rw [form_smul, Fintype.sum_unique]; rfl, by
      rw [form_smul, Fintype.sum_unique, form_chg]⟩
  | null h => exact ⟨Empty, inferInstance, 0, 0, fun m => (k _ (h m)).symm, (map_zero _).symm⟩
  | add _ _ a b =>
    obtain ⟨⟨ι, _, s, c, a, b⟩, ι', _, s', c', a', b'⟩ := And.intro a b
    exact ⟨ι ⊕ ι', inferInstance, Sum.elim s s', Sum.elim c c', by simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, a, a', b, b', Pi.add_apply, map_add, implies_true, and_self]⟩

theorem lim_form [IsNoetherianRing B] {y : (ℕ → B) →+* R} {r : R →+* D} {K f F K' f' F' u'} (h : Lim (α := α) y K f F) (h' : Lim (α := α') y K' f' F')
    (k : ∀ f ∈ K, form (r.comp (cst y)) u f = 0) (k' : ∀ f ∈ K', form (r.comp (cst y)) u' f = 0)
    (e : ∀ m, form (r.comp (cst y)) u (f m) = form (r.comp (cst y)) u' (f' m)) : form r u F = form r u' F' := by
  obtain ⟨⟨ι, _, s, c, a, b⟩, ι', _, s', c', a', b'⟩ := And.intro (lim_sum h k) (lim_sum h' k')
  have := lim_zero (r.comp y) (Sum.elim s (-s')) (Sum.elim c c')
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, add_neg_eq_zero] at this
  exact b.symm.trans ((this fun m => (a m).trans ((e m).trans (a' m).symm)).trans b')

end ArtinAllFields.GaloisLifts.DirectSummands
