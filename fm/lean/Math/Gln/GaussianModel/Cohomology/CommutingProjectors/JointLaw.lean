import Gln.GaussianModel.Cohomology.CommutingProjectors.DisjointSites
import Gln.GaussianModel.Cohomology.CommutingProjectors.Frequency
namespace GaussianCohomology.Spin
open RamanujanBound Variety GaussianFoundations.Laurent ClassSpace CorrespondenceSpace TensorProduct Function
open Algebra.TensorProduct (includeLeft includeRight)
variable {k R B B' C ι : Type} [Field k] [OpField R] [Algebra k R] [Ring B] [Algebra k B] [Ring B'] [Algebra k B'] [Ring C] [Algebra k C]
  {d : Test B} {ρ : B →ₐ[k] R} {U V : Submodule R R}

def ExactOn (d : Test B) (ρ : B →ₐ[k] R) (U : Submodule R R) : Prop :=
  ∀ v : d.idx → R, (∀ i, v i ∈ U) → (WindowAlgebraModule.self ρ).mat d.mat v = 0 → ∃ w : d.idx → R, (∀ i, w i ∈ U) ∧ (WindowAlgebraModule.self ρ).mat d.mat w = v

theorem regular_iff_exactOn {M : WindowAlgebraModule k R B} {f : M →ₗ[R] R} (h : M.IsHom (.self ρ) f) (i : Injective f) (e : f.range = U) : d.Regular M ↔ ExactOn d ρ U := by
  have m v : (WindowAlgebraModule.self ρ).mat d.mat (f ∘ v) = f ∘ M.mat d.mat v := funext fun _ => (h.mat ..).symm
  have r (v : d.idx → R) : (∀ i, v i ∈ U) ↔ ∃ w, f ∘ w = v := by simp [← e, Classical.skolem, funext_iff]
  have z (v : d.idx → M) : f ∘ v = 0 ↔ v = 0 := by simp [funext_iff, map_eq_zero_iff f i]
  simp only [ExactOn, r, forall_exists_index, forall_apply_eq_imp_iff, exists_exists_eq_and, m, z, i.comp_left.eq_iff, Test.Regular]

theorem regular_sub_iff {τ : C →ₐ[k] R} {h} {φ : B →ₐ[k] C} : d.Regular (((WindowAlgebraModule.self τ).sub U h).comap φ) ↔ ExactOn d (τ.comp φ) U :=
  regular_iff_exactOn (M := ((WindowAlgebraModule.self τ).sub U h).comap φ) (f := U.subtype) (fun _ _ => rfl) U.injective_subtype U.range_subtype

theorem ExactOn.sup (a : ExactOn d ρ U) (b : ExactOn d ρ V) (c : ExactOn d ρ (V ⊓ U)) (s : (WindowAlgebraModule.self ρ).Stable U) (t : (WindowAlgebraModule.self ρ).Stable V) :
    ExactOn d ρ (U ⊔ V) := fun v m z => by
  choose x p y q e using fun i => Submodule.mem_sup.1 (m i)
  obtain rfl : x + y = v := funext e
  have st {U} (s : (WindowAlgebraModule.self ρ).Stable U) {x : d.idx → R} (p : ∀ i, x i ∈ U) j : (WindowAlgebraModule.self ρ).mat d.mat x j ∈ U := by
    rw [WindowAlgebraModule.mat_apply]; exact sum_mem fun i _ => s _ _ (p i)
  rw [map_add] at z
  obtain ⟨w, n, f⟩ := c ((WindowAlgebraModule.self ρ).mat d.mat x) (fun j => ⟨eq_neg_of_add_eq_zero_left z ▸ neg_mem (st t q j), st s p j⟩) (d.mat_mat _)
  obtain ⟨x', p', e⟩ := a (x - w) (fun i => sub_mem (p i) (n i).2) (by rw [map_sub, f, sub_self])
  obtain ⟨y', q', e'⟩ := b (w + y) (fun i => add_mem (n i).1 (q i)) (by rwa [map_add, f])
  exact ⟨x' + y', fun i => Submodule.add_mem_sup (p' i) (q' i), by rw [map_add, e, e']; abel⟩

theorem stable_map {τ : C →ₐ[k] R} {t : R} (s : (WindowAlgebraModule.self τ).Stable U) (c : ∀ b, Commute t (τ b)) : (WindowAlgebraModule.self τ).Stable (U.map (.mulRight R t)) := by
  rintro b _ ⟨x, m, rfl⟩; exact ⟨_, s b x m, ((c b).right_comm x).symm⟩

theorem ExactOn.image {d' : Test B'} {φ : B' →ₐ[k] C} {T : C} {τ : C →ₐ[k] R} (e : ExactOn d ρ U) (p : (d'.map φ).Pure k (.of fun _ _ : Unit => T)) (c : Com τ ρ)
    (s : (WindowAlgebraModule.self τ).Stable U) (t : (WindowAlgebraModule.self ρ).Stable U) (r : ExactOn d' (τ.comp φ) U) : ExactOn d ρ (U.map (.mulRight R (τ T))) := by
  have st : (WindowAlgebraModule.self (both τ ρ)).Stable U := fun b x m => by
    induction b with
    | tmul a b => simpa [c.tmul, mul_assoc] using t b _ (s a x m)
    | add _ _ a b => simpa [mul_add] using add_mem a b
  let M := (WindowAlgebraModule.self (both τ ρ)).sub U st
  refine (regular_iff_exactOn (M := M.image (.of fun _ _ : Unit => T)) (f := U.subtype ∘ₗ .proj () ∘ₗ Submodule.subtype _) ?_ ?_ ?_).1 <|
    p.regular_image (Test.regular_map.2 ((regular_sub_iff (h := st) (φ := includeLeft.comp φ)).2 (by rwa [← AlgHom.comp_assoc, c.left]))) (regular_sub_iff.2 (by rwa [c.right]))
  · exact fun b v => congr(_ * $(c.right) b)
  · exact fun _ _ e => Subtype.ext (funext fun _ => Subtype.ext e)
  · have m v : (M.left.mat (.of fun _ _ : Unit => T) v ()).1 = (v ()).1 * τ T := by
      rw [WindowAlgebraModule.mat_apply, Fintype.sum_unique]; exact congr(_ * $(c.left) T)
    ext x; constructor
    · rintro ⟨⟨_, v, rfl⟩, rfl⟩; exact ⟨_, (v ()).2, (m v).symm⟩
    · rintro ⟨x, h, rfl⟩; exact ⟨⟨_, fun _ => ⟨x, h⟩, rfl⟩, m _⟩

variable {X Y : Variety k} [X.Projective] [X.IsSmooth] [Y.Projective] [Y.IsSmooth] {W : Window X B} {W' : Window Y B'} [Module.Finite k B] [Module.Finite k B']

theorem splittable_trials [Finite ι] {ρ : ι → B →ₐ[k] R} {T : ι → R ⊗[k] B} {x : ι → ClassSpace X R} (H : ∀ i, IsTrial W (T i) (x i)) (r : ∀ i, W.Regular (ρ i) 1)
    (c : Pairwise (Com on ρ)) (p : Pairwise (T · ⫫ T ·)) (a : ∀ i j, T i ⫫ ρ j) : Splittable fun i => ev (ρ i) (T i) := by
  have loc {i j} (n : i ≠ j) b : Commute (ev (ρ j) (T j)) (ρ i b) := (commute_ev (apply_apart (a j i).symm).symm (c n b)).symm
  have ex i : ∃ (τ : R ⊗[k] B →ₐ[k] R) (t : _), (W.test.map (includeRight : B →ₐ[k] R ⊗[k] B)).Pure k (.of fun _ _ : Unit => t) ∧ τ t = ev (ρ i) (T i) ∧
      τ.comp includeRight = ρ i ∧ ∀ j, i ≠ j → Com τ (ρ j) ∧ ∀ b, Commute (ev (ρ j) (T j)) (τ b) := by
    obtain ⟨g, t, h, e⟩ := H i
    obtain ⟨γ, l, f, q⟩ := exists_moved (g := g) (T := t) (z := (ρ, fun j : {j // i ≠ j} => ev (ρ j) (T j)))
      (e ▸ (Apart.prod (pi_apart.2 fun j => (a i j).symm) (pi_apart.2 fun j : {j // i ≠ j} => ev_apart (a i j).symm (p j.2).symm)).symm)
    replace f b : (moved k R g γ).right (ρ i b) = ρ i b := f _ fun _ e => congr(($e).1 i b)
    simp only [apart_prod] at l
    have cm {y : R} (a : ∀ r, (moved k R g γ).left r ⫫ y) (c : ∀ b, Commute y (ρ i b)) b : Commute y ((moved k R g γ).rep (.id k R) (ρ i) b) := by
      induction b with
      | tmul r b => simpa [f] using (a r).commute.symm.mul_right (c b)
      | add _ _ a b => simpa only [map_add] using a.add_right b
    exact ⟨_, t, h.flat.pure, (q (ρ i)).trans (by rw [e]; congr 2; exact AlgHom.ext f), by ext; simp [f], fun j n =>
      ⟨.symm fun b => cm (fun r => (apply_apart ((l r).1.symm.apply j)).symm) (c n.symm b), cm (fun r => ((l r).2.symm.apply ⟨j, n⟩).symm) (loc n)⟩⟩
  choose τ t pure e res com using ex
  have inf {i U V} (l : U ≤ V) (u : (WindowAlgebraModule.self (τ i)).Stable U ∧ ExactOn W.test (ρ i) U) (v : (WindowAlgebraModule.self (τ i)).Stable V ∧ ExactOn W.test (ρ i) V) :
      V.map (.mulRight R (ev (ρ i) (T i))) ⊓ U = U.map (.mulRight R (ev (ρ i) (T i))) :=
    e i ▸ (pure i).inf l (s := u.1) (s' := v.1) (Test.regular_map.2 (regular_sub_iff.2 (res i ▸ u.2))) (Test.regular_map.2 (regular_sub_iff.2 (res i ▸ v.2)))
  refine splittable (fun i j => (eq_or_ne j i).elim (· ▸ rfl) fun n => e j ▸ (com j i n).2 _) (fun i U => (WindowAlgebraModule.self (τ i)).Stable U ∧ ExactOn W.test (ρ i) U)
    (fun i => ⟨by simp [WindowAlgebraModule.Stable], fun v m _ => ⟨0, by simp, (map_zero _).trans (funext fun i => (m i).symm)⟩⟩)
    (fun i => ⟨fun _ _ _ => trivial, (regular_iff_exactOn (M := .ideal _ _ (r i).commute) (f := Submodule.subtype _) (fun _ _ => rfl) Subtype.val_injective (by simp)).1 (r i).out⟩)
    (fun i U V l u v x m h => (inf l u v).le ⟨⟨x, m, rfl⟩, h⟩) fun j i U V n l u v u' v' => ?_
  have st {U} (s : (WindowAlgebraModule.self (τ j)).Stable U) : (WindowAlgebraModule.self (ρ j)).Stable U := fun b x m => res j ▸ s (includeRight b) x m
  have im {U} (u : (WindowAlgebraModule.self (τ i)).Stable U ∧ ExactOn W.test (ρ i) U) (v : (WindowAlgebraModule.self (τ j)).Stable U ∧ ExactOn W.test (ρ j) U) :=
    v.2.image (pure i) (com i j n.symm).1 u.1 (st v.1) (res i ▸ u.2)
  simp only [e] at im
  have s := stable_map v'.1 (com j i n).2
  refine ⟨fun b x m => ?_, u'.2.sup (im v v') (inf l u v ▸ im u u') (st u'.1) (st s)⟩
  obtain ⟨y, p, z, q, rfl⟩ := Submodule.mem_sup.1 m
  rw [map_add]; exact Submodule.add_mem_sup (u'.1 b y p) (s b z q)

theorem correlation_two_eq_intersection_number {σ : B' →ₐ[k] R} {T T' x y} (H : IsTrial W T x) (H' : IsTrial W' T' y) (c : Com ρ σ) (r : W.Regular ρ 1) (s : W'.Regular σ 1)
    (p : T ⫫ T') (a : (T, T') ⫫ (ρ, σ)) : corr 1 [ev ρ T, ev σ T'] = 4 * app (pairCl W W' ρ σ 1) x ⬝ y := by
  simp only [prod_apart, apart_prod] at a; obtain ⟨⟨_, _⟩, _, _⟩ := a
  obtain ⟨h, e⟩ := H.apply c r s (by apart)
  simp only [corr]
  rw [H'.norm h (by apart), H'.norm s (by apart), e]
  simp [dot_comm y]; ring

end GaussianCohomology.Spin
