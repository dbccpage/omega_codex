import Gln.GaussianModel.Arakelov.FlagBundles.LinearSystems

noncomputable section
namespace Arakelov.Flag
open GaussianVarieties GaussianVarieties.Statement Statement Submodule
open MvPolynomial hiding funext funext_iff X map
open Module (finrank)
variable {X Y : Factor} {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {r s : ℕ} {S : System X} {E F : Family X J}
  {φ : X.points Qbar → (J → Qbar) →ₗ[Qbar] K → Qbar} {v : X.points Qbar → J → Qbar}

theorem mem_forms_unit {σ A : Type} [CommRing A] {f : MvPolynomial σ A} {n : ℕ} (h : f.IsHomogeneous n) : f ∈ forms (fun _ => ()) A (n • hyper ()) := by
  simpa using forms.homogeneous (A := A) (b := fun _ : σ => ()) h forms.X_mem

def values (E : Family X J) (x) := span Qbar {v x | (v) (_ : Loc (ent v)) (_ : ∀ y, v y ∈ E y)}

theorem mem_values (h : Loc (ent v)) (m : ∀ y, v y ∈ E y) (x) : v x ∈ values E x := subset_span ⟨v, h, m, rfl⟩

theorem Over.range_le (h : Over S φ) (l : Loc S) {E : Family X K} (m : ∀ y w, φ y w ∈ E y) (x) : (φ x).range ≤ values E x := by
  classical
  rw [← Submodule.map_top, ← (Pi.basisFun ..).span_eq, map_span_le]
  rintro _ ⟨j, rfl⟩
  rw [Pi.basisFun_apply]; exact mem_values (l.mono (h.column j)) (m · _) x

theorem IsSub.of (rank : ∀ x, finrank Qbar (E x) = r) (h : ∀ x, E x ≤ values E x) : IsSub E r := by
  classical
  obtain ⟨s, l, e⟩ := (fg_span_iff_fg_span_finset_subset (R := MvPolynomial X.Var ℤ)
    {p : J → MvPolynomial X.Var ℤ | (∃ n, ∀ j, (p j).IsHomogeneous n) ∧ ∀ y, (aeval y.1.rep <| p ·) ∈ E y}).1 (IsNoetherian.noetherian _)
  choose d hom using fun p : s => (l p.2).1
  obtain ⟨n, le⟩ := Finite.exists_le d
  refine ⟨rank, s × X.Var, inferInstance, ⟨n, .of fun j p => .X p.2 ^ (n - d p.1) * p.1.1 j, fun j p => by simpa [le] using (isHomogeneous_X_pow p.2 (n - d p.1)).mul (hom p.1 j)⟩,
    fun x => (Matrix.range_mulVecLin _).trans (le_antisymm (span_le.2 (Set.range_subset_iff.2 fun p => ?_)) ((h x).trans (span_le.2 ?_)))⟩
  · exact Set.mem_of_eq_of_mem (by ext; simp) (smul_mem _ (x.1.rep p.2 ^ (n - d p.1)) ((l p.1.2).2 x))
  rintro _ ⟨v, loc, m, rfl⟩
  obtain ⟨_, p, t, z, k⟩ := (loc.eventually x).exists
  have val (y) : (aeval y.1.rep <| p ·) = t y • v y := funext (k · |>.2 y)
  rw [SetLike.mem_coe, ← smul_mem_iff _ z, ← val]
  refine span_induction (p := fun p _ => (aeval x.1.rep <| p ·) ∈ span Qbar _) (fun p m => ?_) (by simpa using! zero_mem _) (fun _ _ _ _ a b => by simpa using! add_mem a b)
    (fun c _ _ a => by simpa using! smul_mem _ (aeval x.1.rep c) a) (e.le (subset_span ⟨⟨_, (k · |>.1)⟩, fun y => val y ▸ smul_mem _ _ (m y)⟩))
  obtain ⟨i, z⟩ := Weil.exists_rep x
  exact (smul_mem_iff _ (pow_ne_zero (n - d ⟨p, m⟩) z)).1 (subset_span ⟨(⟨p, m⟩, i), by ext; simp⟩)

theorem finrank_parts {V W : Type} [AddCommGroup V] [Module Qbar V] [AddCommGroup W] [Module Qbar W] [FiniteDimensional Qbar V] (E : Submodule Qbar V) (φ : V →ₗ[Qbar] W) :
    finrank Qbar (E ⊓ φ.ker :) + finrank Qbar (E.map φ) = finrank Qbar E := by
  rw [← (φ.domRestrict E).finrank_range_add_finrank_ker, φ.range_domRestrict, ← map_comap_subtype, finrank_map_subtype_eq, add_comm]; rfl

theorem Arrow.exists_inverse (M : Arrow X I J) (x : X.points Qbar) (h : ∀ y, finrank Qbar (M.at y).range ≤ finrank Qbar (M.at x).range) :
    ∃ (H : Arrow X J I) (δ : MvPolynomial X.Var ℤ),
    δ.IsHomogeneous (H.deg + M.deg) ∧ aeval x.1.rep δ ≠ 0 ∧ ∀ y w, M.at y (H.at y (M.at y w)) = aeval y.1.rep δ • M.at y w := by
  obtain ⟨c, δ, d, H, m, z, e⟩ := Statement.exists_inverse (fun i j => mem_forms_unit (M.homogeneous i j)) x.1.rep
  obtain ⟨l, n⟩ := Weil.exists_rep x
  have p := forms.pow_mem (forms.X_mem (A := ℤ) (b := fun _ => ()) l) (c ()).natAbs
  refine ⟨⟨_, (.X l ^ _ : MvPolynomial _ ℤ) • H, fun _ _ => forms.isHomogeneous (forms.mul_mem p (m ..))⟩, .X l ^ (c ()).natAbs * δ, ?_, by simpa [n] using z, fun y w => ?_⟩
  · convert forms.isHomogeneous (forms.mul_mem p d); simp [hyper, -Nat.cast_natAbs, Unit.unit]; omega
  simp only [Arrow.at, valueAt_smul, LinearMap.smul_apply, map_smul, e _ (h y), map_mul, mul_smul]

namespace IsSub

theorem le_values (h : IsSub E r) (x) : E x ≤ values E x := have ⟨_, _, M, e⟩ := h.2; (e x).ge.trans (M.over.range_le .pow (fun y w => e y ▸ ⟨w, rfl⟩) x)

theorem bot : IsSub (⊥ : Family X J) 0 := .of (fun _ => finrank_bot ..) fun _ => bot_le

theorem top : IsSub (⊤ : Family X J) (Fintype.card J) := .of (fun _ => (finrank_top ..).trans (by simp)) fun x =>
  LinearMap.range_id.ge.trans (Over.id.range_le (E := ⊤) Free.one.1 (fun _ _ => trivial) x)

theorem line (h : Free (ent v)) : IsSub (fun x => Qbar ∙ v x) 1 :=
  .of (fun x => finrank_span_singleton ((free_ent.1 h).2 x)) fun x => (span_singleton_le_iff_mem ..).2 (mem_values h.1 (fun _ => mem_span_singleton_self _) x)

variable (h : IsSub E r)
include h

theorem back (g : Morphism Y X) : IsSub (E <| g ·) r := .of (fun _ => h.1 _) fun y => (h.le_values _).trans <|
  span_le.2 fun _ ⟨v, l, m, e⟩ => e ▸ mem_values (back_ent (v := v) g ▸ l.back g) (fun _ => m _) y

theorem map (o : Over S φ) (l : Loc S) (rank : ∀ x, finrank Qbar ((E x).map (φ x)) = s) : IsSub (fun x => (E x).map (φ x)) s := .of rank fun x =>
  map_le_iff_le_comap.2 ((h.le_values x).trans (span_le.2 fun _ ⟨v, k, m, e⟩ => e ▸ mem_values ((l.mul k).mono (o v)) (fun y => mem_map_of_mem (m y)) x))

theorem ker (o : Over S φ) (l : Free S) (rank : ∀ x, finrank Qbar (E x ⊓ (φ x).ker :) = s) : IsSub (fun x => E x ⊓ (φ x).ker) s := .of rank fun x w ⟨m, (z : _ = _)⟩ => by
  classical
  obtain ⟨I, _, M, e⟩ := h.2
  obtain ⟨f, i, ne⟩ := l.ne x
  obtain ⟨j, ne'⟩ := Weil.exists_rep x
  obtain ⟨n, B, t, u, k⟩ := (Loc.eventually (v := fun y p => Option.elim p (f y * y.1.rep j ^ M.deg) fun p : K × I => φ y (M.at y (Pi.single p.2 1)) p.1)
    ((l.1.mul .pow).mono (ent_le.2 (Option.rec (mul_mem_mul i (pow_mem_pow _ (mem_ent (·.1.rep) j) _)) fun p => (o.comp M.over).column p.2 (mem_ent _ p.1)))) x).exists
  let A : Arrow X I K := ⟨n, .of fun k i => B (some (k, i)), fun _ _ => (k _).1⟩
  have val (y) : A.at y = t y • φ y ∘ₗ M.at y := (Pi.basisFun ..).ext fun i => funext fun j => (valueAt_apply ..).trans (by simp [A, k, Pi.single_apply])
  have dim (y) : s + finrank Qbar (φ y ∘ₗ M.at y).range = r := by rw [LinearMap.range_comp, e, ← rank y, finrank_parts, h.1]
  obtain ⟨H, δ, d, n, q⟩ := A.exists_inverse x fun y => by
    rw [val, val, LinearMap.range_smul _ _ u]; exact (finrank_mono (LinearMap.range_smul_le_range ..)).trans (by linarith [dim x, dim y])
  obtain ⟨w, rfl⟩ := (e x).ge m
  let N : Arrow X I I := ⟨H.deg + A.deg, δ • 1 - H.val * A.val, fun i j =>
    .sub (by by_cases e : i = j <;> simp [e, d, isHomogeneous_zero]) (.sum _ _ _ fun _ _ => (H.homogeneous ..).mul (A.homogeneous ..))⟩
  have eq (y w) : N.at y w = aeval y.1.rep δ • w - H.at y (A.at y w) := by simp [N, Arrow.at]
  refine ((M.over.comp N.over).smul (aeval_mem_pow (v := (·.1.rep)) (k none).1)).range_le (E := fun x => E x ⊓ (φ x).ker) (Loc.pow.mul (Loc.pow.mul .pow))
    (fun y w => ⟨smul_mem _ _ (e y ▸ ⟨_, rfl⟩), ?_⟩) x ((smul_mem_iff _ (s := aeval x.1.rep (B none) * aeval x.1.rep δ) (by simp [k, u, ne, ne', n])).1 ⟨w, by simp [eq, val, z, mul_smul]⟩)
  have : A.at y (N.at y w) = 0 := by simp [eq, q]
  simp [val, k] at this ⊢; tauto

theorem exists_ker : ∃ (K : Type) (_ : Fintype K) (Q : Arrow X J K), ∀ x, (Q.at x).ker = E x := by
  obtain ⟨I, _, M, e⟩ := h.2
  let T {I J} [Fintype I] [Fintype J] (M : Arrow X I J) : Arrow X J I := ⟨_, M.val.transpose, fun _ _ => M.homogeneous ..⟩
  have dim {I} [Fintype I] (M : Arrow X I J) (x) : finrank Qbar (M.at x).range + finrank Qbar ((T M).at x).ker = Fintype.card J :=
    congr($((Matrix.rank_transpose _).symm) + _).trans (((T M).at x).finrank_range_add_finrank_ker.trans (by simp))
  have adj {I} [Fintype I] (M : Arrow X I J) (x u w) : (T M).at x w ⬝ᵥ u = M.at x u ⬝ᵥ w := by
    simp only [dotProduct, Arrow.at, valueAt_apply, Finset.sum_mul, T, Matrix.transpose_apply, mul_right_comm _ (w _)]; exact Finset.sum_comm
  obtain ⟨-, K, _, N, k⟩ := top.ker (s := Fintype.card J - r) (T M).over (.pow .linear _) fun x => by rw [Pi.top_apply, top_inf_eq, ← dim M x, e, h.1]; simp
  refine ⟨K, ‹_›, T N, fun x => .symm (eq_of_le_of_finrank_eq ?_ ?_)⟩
  · classical
    rw [← e]; rintro _ ⟨w, rfl⟩
    exact dotProduct_eq_zero _ fun u => by rw [adj, dotProduct_comm, ← adj, LinearMap.mem_ker.1 ((k x).le ⟨u, rfl⟩).2, zero_dotProduct]
  have a := dim M x; have b := dim N x
  rw [e] at a; rw [(k x).trans (top_inf_eq _)] at b; omega

theorem comap {F : Family X K} {n} (k : IsSub F s) (o : Over S φ) (l : Free S) (le : ∀ x, F x ≤ (E x).map (φ x)) (rank : ∀ x, finrank Qbar (E x ⊓ (φ x).ker :) = n) :
    IsSub (fun x => E x ⊓ (F x).comap (φ x)) (n + s) := by
  obtain ⟨_, _, Q, e⟩ := k.exists_ker
  have eq (x) : (F x).comap (φ x) = (Q.at x ∘ₗ φ x).ker := e x ▸ rfl
  simp only [eq]
  refine h.ker (Q.over.comp o) ((Free.linear.pow _).mul l) fun x => ?_
  rw [← finrank_parts _ (φ x), ← eq, ← map_inf_eq_map_inf_comap, inf_eq_right.2 (le x), k.1, inf_assoc, inf_eq_right.2 (LinearMap.ker_le_comap _), rank]

omit h in
theorem exists_line (h : IsSub E 1) : ∃ v, Free (ent v) ∧ ∀ x, E x = Qbar ∙ v x := by
  choose v m n using fun x => exists_mem_ne_zero_of_ne_bot (one_le_finrank_iff.1 (h.1 x).ge)
  have e (x) := eq_span_singleton_of_mem_of_finrank_eq_one (h.1 x) (m x) (n x)
  refine ⟨v, free_ent.2 ⟨.of_ent fun x => ?_, n⟩, e⟩
  obtain ⟨_, ⟨w, l, i, rfl⟩, z⟩ := not_forall₂.1 (mt span_eq_bot.2 fun z => n x (z.le (h.le_values x (m x))))
  choose t k using fun y => mem_span_singleton.1 ((e y).le (i y))
  exact ⟨_, t, l, left_ne_zero_of_smul ((k x).trans_ne z), fun j => Set.mem_of_eq_of_mem (funext fun y => congrFun (k y) j) (mem_ent w j)⟩

end IsSub
end Arakelov.Flag
