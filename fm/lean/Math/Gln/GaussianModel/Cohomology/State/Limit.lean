import Gln.GaussianModel.Cohomology.State.Corner
import Gln.GaussianModel.Cohomology.Field.MatrixLimits
import Gln.GaussianModel.Cohomology.Classes.Product.Sites

noncomputable section

namespace GaussianCohomology.State
open GaussianFoundations GaussianFoundations.Laurent Matrix Filter Topology
open RamanujanBound (copyAlong copyAlong_eq lies_copyAlong)
variable {k F R N C ι κ : Type} [Field k] [OpField R] [Algebra k R] [Ring N] [Fintype ι] [Fintype κ] {S T : Set Site}

theorem exists_both (s : S.Countable) (t : T.Countable) (d : Disjoint S T) (e e' : Site ↪ Site) (h : Disjoint (Set.range e) (.range e')) :
    ∃ g : Laurent.Sym, (∀ a ∈ S, g a = e a) ∧ ∀ a ∈ T, g a = e' a := by
  have := s.to_subtype; have := t.to_subtype
  have n := Set.disjoint_range_iff.1 h
  obtain ⟨g, E⟩ := Site.exists_perm (α := S ⊕ T) (u := Sum.elim (↑) (↑)) (v := Sum.elim (e ·) (e' ·)) (by
    rintro (a | a) (b | b)
    · simp
    · simp [n, d.ne_of_mem a.2 b.2]
    · simp [(n _ _).symm, (d.ne_of_mem b.2 a.2).symm]
    · simp)
  exact ⟨g, fun a m => E (.inl ⟨a, m⟩), fun a m => E (.inr ⟨a, m⟩)⟩

theorem mrank_copy (g : Laurent.Sym) (A : Matrix ι κ R) : mrank (A.map (g • ·)) = mrank A := mrank_map A (MulSemiringAction.toRingHom _ R g)

theorem mrank_apart_mul {f : R} {A : Matrix ι κ R} (h : ∀ i j, A i j ⫫ f) : mrank (A.map (f * ·)) = ‖f‖ * mrank A := by
  obtain ⟨S, s, l, lf⟩ := (pi_apart.2 fun i => pi_apart.2 (h i) : (fun i j => A i j) ⫫ f).exists_countable
  obtain ⟨T, d, t, l⟩ := l.exists_countable
  obtain ⟨g, a, b⟩ := exists_both s t (Set.subset_compl_iff_disjoint_left.1 d) _ _ disjoint_even_odd
  have := (Pairing.sites (Scalar R) R).mrank_kronecker (of fun _ _ : Unit => f) A
  rw [mrank_unique (of _), ← mrank_submatrix _ (Equiv.punitProd ι).symm (Equiv.punitProd κ).symm] at this
  refine ((mrank_copy g _).symm.trans (congrArg _ (ext fun i j => ?_))).trans this
  exact (smul_mul' ..).trans (congrArg₂ _ (copyAlong_eq lf a) (copyAlong_eq ((l.apply i).apply j) b)).symm

structure Probe (F C : Type) where
  {I m n : Type}
  [terms : Fintype I]
  [rows : Fintype m]
  [cols : Fintype n]
  coef : I → m → n → F
  op : I → C

attribute [instance] Probe.terms Probe.rows Probe.cols

namespace Probe
variable (A : Probe F C) {c : F → R} {α β : C → R}

def mat (c : F → N) (α : C → N) : Matrix A.m A.n N := of fun i j => ∑ s, c (A.coef s i j) * α (A.op s)

def rank (c : F → R) (α : C → R) : ℝ := mrank (A.mat (fun x => copyAlong TestsBoundedBy.even (c x)) fun b => copyAlong TestsBoundedBy.odd (α b))

theorem mrank_eq (g : Laurent.Sym) (a : ∀ s i j, Lies T (g • c (A.coef s i j))) (b : ∀ s, Lies Tᶜ (α (A.op s))) : mrank (A.mat (g • c ·) α) = A.rank c α := by
  obtain ⟨S, l, s, a⟩ := (lies_pi.2 fun s => lies_pi.2 fun i => lies_pi.2 (a s i)).exists_countable
  obtain ⟨S', l', t, b⟩ := (lies_pi.2 b).exists_countable
  obtain ⟨h, u, v⟩ := exists_both s t (disjoint_compl_right.mono l l') (g⁻¹.toEmbedding.trans TestsBoundedBy.even) _
    (disjoint_even_odd.mono_left (by rintro _ ⟨a, rfl⟩; exact ⟨_, rfl⟩))
  refine (mrank_copy h _).symm.trans (congrArg _ (ext fun i j => ?_))
  simp only [mat, map_apply, of_apply, Finset.smul_sum, smul_mul']
  refine Finset.sum_congr rfl fun s _ => congrArg₂ _ ?_ (copyAlong_eq (b.apply s) v).symm
  have l := (((a.apply s).apply i).apply j).image g⁻¹
  rw [inv_smul_smul] at l
  rw [← mul_smul, copyAlong_eq l (g := h * g) (Set.forall_mem_image.2 fun x m => by simpa using u x m)]

theorem rank_scaled {t : ℝ} (h : Scaled t α β) : A.rank c α = t * A.rank c β := by
  obtain ⟨f, u, v, rfl, ap, e, e'⟩ := h
  have eo (x y : R) := (lies_copyAlong _ x).apart (lies_copyAlong _ y) disjoint_even_odd
  have le {α β : C → R} {u v} (e : ∀ b, u * α b * v = β b) : A.rank c β ≤ A.rank c α := by
    unfold rank
    exact le_of_eq_of_le (congrArg mrank (ext fun i j => by simp [mat, ← e, Finset.mul_sum, Finset.sum_mul, mul_assoc, (eo _ u).commute.left_comm]))
      (mrank_sandwich_le _ (copyAlong TestsBoundedBy.odd u) (copyAlong TestsBoundedBy.odd v))
  obtain ⟨S, lf, lβ⟩ := id ap
  obtain ⟨T, -, t, l⟩ := (lies_prod.2 ⟨lf.mono (Set.subset_univ _), lβ.mono (Set.subset_univ _)⟩).exists_countable
  obtain ⟨g, -, o⟩ := exists_both Set.countable_empty t (by simp) _ _ disjoint_even_odd
  rw [lies_prod] at l
  rw [(le e').antisymm (le e), ← rank_smul g f, ← copyAlong_eq l.1 o, rank, rank, ← mrank_apart_mul]
  · exact congrArg mrank (ext fun i j => by simp [mat, Finset.mul_sum, (eo _ f).commute.left_comm])
  · exact fun i j => .sum fun s _ => (eo ..).mul (by dsimp only; rw [copyAlong_eq l.1 o, copyAlong_eq (l.2.apply _) o]; exact (ap.symm.apply _).smul g)

theorem exists_matrix (D : Matrix ι κ C) : ∃ A : Probe R C, ∀ α : C → R, A.rank id α = mrank (D.map α) := by
  classical
  refine ⟨⟨fun s i j => if s = (i, j) then 1 else 0, fun s => D s.1 s.2⟩, fun α => ?_⟩
  rw [rank, ← mrank_map (D.map α) (copyAlong TestsBoundedBy.odd)]
  exact congrArg mrank (ext fun i j => by simp [mat, apply_ite])

theorem exists_even (A : Probe R C) : ∃ g : Laurent.Sym, ∀ s i j, copyAlong TestsBoundedBy.even (A.coef s i j) = g • A.coef s i j := by
  obtain ⟨T, c, l⟩ := exists_lies A.coef
  obtain ⟨g, e, -⟩ := exists_both c Set.countable_empty (by simp) _ _ disjoint_even_odd
  exact ⟨g, fun s x y => copyAlong_eq (((l.apply s).apply x).apply y) e⟩

theorem tendsto {ι : Type} (A : Probe R C) (U : Ultrafilter ι) (β : ι → C → R) : ∀ᶠ L in limits R U, ∀ α : C → R,
    (∀ s, α (A.op s) = L fun m => copyAlong TestsBoundedBy.odd (β m (A.op s))) → Tendsto (fun m => A.rank id (β m)) U (𝓝 (A.rank id α)) := by
  obtain ⟨g, eg⟩ := A.exists_even
  obtain ⟨γ, eγ⟩ : ∃ γ : ι → C → R, ∀ m b, copyAlong TestsBoundedBy.odd (β m b) = γ m b := ⟨_, fun _ _ => rfl⟩
  have term (x y) : IsTerm fun α : C → R => A.mat (g • ·) α x y := .sum fun _ => .mul (.const _) (.var _)
  filter_upwards [Limit.tendsto_mrank U fun m => A.mat (g • ·) (γ m), eventually_all.2 fun x => eventually_all.2 fun y => Limit.term U (term x y) γ,
    eventually_all.2 fun s => Limit.lies (U := U) (x := (γ · (A.op s))) (.of_forall fun m => eγ .. ▸ lies_copyAlong ..)] with L lim u w α v
  simp only [eγ] at v
  rw [show Limit.mat L (fun m => A.mat (g • ·) (γ m)) = A.mat (g • id ·) α from ext fun x y => (u x y).trans (by simp [mat, v]),
    A.mrank_eq g (T := .range TestsBoundedBy.even) (fun s x y => by rw [id, ← eg]; exact lies_copyAlong ..)
      fun s => (v s ▸ w s).mono disjoint_even_odd.subset_compl_left] at lim
  simpa only [rank, mat, id, eg, eγ] using lim

end Probe

variable [Ring C] [Algebra k C] [Module.Finite k C]

theorem exists_limit [Saturated R] {ι : Type} {U : Ultrafilter ι} {r : ι → ℝ} {α : ι → C →ₗ[k] R} (mul : ∀ m a b, α m (a * b) = α m a * α m b) {t : ℝ} (pos : 0 < t)
    (dim : Tendsto (fun m => r m * ‖α m 1‖) U (𝓝 t)) : ∃ F : Filter (C →ₐ[k] R), F.NeBot ∧
      ∀ A : Probe R C, ∀ᶠ ρ : C →ₐ[k] R in F, Tendsto (fun m => r m * A.rank id (α m)) U (𝓝 (t * A.rank id ρ)) := by
  have : ∀ᶠ m in U, ∃ β : C →ₐ[k] R, Scaled ‖α m 1‖ (α m) β := (dim.eventually_ne pos.ne').mono fun m n => by
    have p := (norm_nonneg _).lt_of_ne' (right_ne_zero_of_mul n)
    obtain ⟨β, one, l, s⟩ := exists_scaled (α m) (by simp [← mul]) (by simp [← mul]) p
    exact ⟨.ofLinearMap β one fun a b => sub_eq_zero.1 (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right (by simpa [mul] using l a b) p)), s⟩
  obtain ⟨β, s⟩ := this.choice
  have := Saturated.neBot (R := R) U
  let γ (m) := (copyAlg k R TestsBoundedBy.odd).comp (β m)
  refine ⟨.map (Limit.rep U · γ) (limits R U), inferInstance, fun A => eventually_map.2 ?_⟩
  filter_upwards [A.tendsto U (β ·), eventually_all.2 fun s => Limit.rep_apply U γ (A.op s)] with L l e
  exact (dim.mul (l _ e)).congr' (s.mono fun m s => by simp only [A.rank_scaled s, mul_assoc])

end GaussianCohomology.State
