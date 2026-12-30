import Gln.GaussianModel.Cohomology.Complexes.Limit.Basic
import Gln.GaussianModel.Cohomology.Classes.Product.ExternalExactness

noncomputable section
namespace GaussianCohomology.ClassSpace.Lim
open Filter Topology Function RamanujanBound Variety

variable {k ι L L' L'' : Type} [Field k] {R R' R'' : ι → Type} [∀ i, Ring (R i)] [∀ i, Algebra k (R i)] [∀ i, Norm (R i)] [∀ i, Neumann (R i)]
  [∀ i, Ring (R' i)] [∀ i, Algebra k (R' i)] [∀ i, Norm (R' i)] [∀ i, Neumann (R' i)] [∀ i, Ring (R'' i)] [∀ i, Algebra k (R'' i)] [∀ i, Norm (R'' i)] [∀ i, Neumann (R'' i)]
  [Ring L] [Algebra k L] [Norm L] [Neumann L] [Ring L'] [Algebra k L'] [Norm L'] [Neumann L'] [Ring L''] [Algebra k L''] [Norm L''] [Neumann L'']
  {U : Ultrafilter ι} {π : (∀ i, R i) →ₐ[k] L} {π' : (∀ i, R' i) →ₐ[k] L'} {π'' : (∀ i, R'' i) →ₐ[k] L''}
  {X Y : Variety k} [X.Projective] [Y.Projective] {x : ∀ i, ClassSpace X (R i)} {y : ClassSpace X L}

variable (U π) in
private theorem exists_additive (T : ∀ i, ClassSpace X (R i) →L[ℝ] ClassSpace Y (R i)) (T' : ClassSpace X L →L[ℝ] ClassSpace Y L) : ∃ ν : X.Rep (∀ i, R i) → _ ⧸ graph U π Y,
    Rep.Additive ν ∧ ∀ M, ν M = 0 ↔ Lim U π (fun i => T i (M.map (Pi.evalAlgHom k R i)).cl) (T' (M.map π).cl) :=
  ⟨fun M => (graph U π Y).mkQ (fun i => T i (M.map (Pi.evalAlgHom k R i)).cl, T' (M.map π).cl), fun _ _ _ s a _ c => by
    rw [← map_add]
    exact congrArg _ (Prod.ext (funext fun i => (congrArg (T i) ((s.map _).cl (a.map _) (c.map _))).trans (map_add ..))
      ((congrArg T' ((s.map _).cl (a.map _) (c.map _))).trans (map_add ..))), fun _ => Submodule.Quotient.mk_eq_zero _⟩

protected theorem push (h : Lim U π x y) (f : Map X Y) [f.Linear] : Lim U π (fun i => push f (x i)) (push f y) := by
  obtain ⟨_, _, b⟩ := exists_norm_push_le f
  obtain ⟨ν, a, e⟩ := exists_additive U π (fun _ => push f) (push f)
  refine h.apply (fun _ => push f) (push f) (.of_forall fun _ => b _) fun M s => (e M).1 ?_
  have ⟨_, _, p, r⟩ := s
  refine Rep.AdditiveOn.eq (μ := fun _ => 0) (h' := f.deg Y.pol) (g' := f.deg 0) (fun _ _ _ _ _ _ _ => (add_zero 0).symm) a (.inr p)
    (.inl (Y.generated_pol.comap f)) (fun M s _ r => (e M).2 ?_) s r
  have key {S : Type} [Ring S] [Algebra k S] [Norm S] [Neumann S] (φ : _ →ₐ[k] S) : (((M.H 0).push f).map φ).cl = push f (M.map φ).cl :=
    (((M.isMap φ).H 0).push f).like.cl.trans (push_cl f (s.map φ) Y.polarises_pol (r.map φ)).symm
  exact of_sheaf (isSheaf_push f Y.polarises_pol r) (fun _ => key _) (key π)

protected theorem pull (h : Lim U π x y) (f : Map Y X) [f.Linear] [f.FiniteTor] : Lim U π (fun i => pull f (x i)) (pull f y) := by
  obtain ⟨_, _, b⟩ := exists_norm_pull_le f
  obtain ⟨ν, a, e⟩ := exists_additive U π (fun _ => pull f) (pull f)
  obtain ⟨d, flat⟩ := (eventually_syzygy' f 0).exists
  have z M (s : M.Syzygy d) : ν M = 0 :=
    have key {S : Type} [Ring S] [Algebra k S] [Norm S] [Neumann S] (φ : _ →ₐ[k] S) : ((M.pull f).map φ).cl = pull f (M.map φ).cl :=
      ((M.isMap φ).pull f).like.cl.trans (pull_cl f (s.map φ).isSheaf (flat _ _ (s.map φ)).1).symm
    (e M).2 (of_sheaf (flat _ M s).2.isSheaf (fun _ => key _) (key π))
  refine h.apply (fun _ => pull f) (pull f) (.of_forall fun _ => b _) fun M s => (e M).1 ?_
  obtain ⟨_, r⟩ := (s.eventually X.ample_pol 0).exists
  obtain ⟨K, rfl, t, r⟩ := (Rep.exists_syzygies X.coordinates X.ample_pol _).choose_spec _ M r
  have free j := Rep.isFree_free (X := X) _ ((r j).fine.space 0)
  have s j : (K j).Syzygy j := j.rec s fun j s => ⟨_, _, t j, free j _, s⟩
  refine Nat.decreasingInduction (motive := fun j _ => ν (K j) = 0) (fun j _ h => ?_) (z _ (s d)) d.zero_le
  simpa only [h, z _ ((free j _).syzygy d), zero_add] using (a (t j) (s _).isSheaf (free j _).isSheaf (s j).isSheaf).symm

private theorem map_box {A B N A' B' N' : Type} [Ring A] [Algebra k A] [Ring B] [Algebra k B] [Ring N] [Algebra k N] [Ring A'] [Algebra k A'] [Ring B'] [Algebra k B']
    [Ring N'] [Algebra k N'] (P : Pairing k A B N) (Q : Pairing k A' B' N') (α : A →ₐ[k] A') (β : B →ₐ[k] B') (φ : N →ₐ[k] N')
    (l : ∀ r, φ (P.left r) = Q.left (α r)) (r : ∀ r, φ (P.right r) = Q.right (β r)) (E : X.Rep A) (F : Y.Rep B) : ((P.box E F).map φ).Like (Q.box (E.map α) (F.map β)) :=
  ((P.exists_boxes E F).choose_spec.map (Q := Q.comap α β) ((P.box E F).isMap φ) l r).like ((Q.exists_boxes ..).choose_spec.comap (E.isMap α) (F.isMap β))

protected theorem box {x' : ∀ i, ClassSpace Y (R' i)} {y'} (h : Lim U π x y) (h' : Lim U π' x' y') (P : ∀ i, Pairing k (R i) (R' i) (R'' i)) (Q : Pairing k L L' L'')
    (l : ∀ r, π'' (fun i => (P i).left (r i)) = Q.left (π r)) (r : ∀ r, π'' (fun i => (P i).right (r i)) = Q.right (π' r)) :
    Lim U π'' (fun i => box (P i) (x i) (x' i)) (box Q y y') := by
  obtain ⟨C, _, b⟩ := exists_norm_box_le X Y
  obtain ⟨c, le⟩ := h'.bounded
  refine h.apply (fun i => (box (P i)).flip (x' i)) ((box Q).flip y') (C := C * c) (le.mono fun i l x => (b _ _ _ (P i) x _).trans (by grw [l, mul_right_comm])) fun E s => ?_
  obtain ⟨c, le⟩ := (of_sheaf (U := U) (π := π) s (fun _ => rfl) rfl).bounded
  refine h'.apply (fun i => box (P i) (E.map (Pi.evalAlgHom k R i)).cl) (box Q (E.map π).cl) (C := C * c) (le.mono fun i l x => by grw [b, l]) fun F t => ?_
  let T : Pairing k (∀ i, R i) (∀ i, R' i) (∀ i, R'' i) := ⟨.pi fun i => (P i).left.comp (Pi.evalAlgHom k R i), .pi fun i => (P i).right.comp (Pi.evalAlgHom k R' i),
    fun _ _ => funext fun i => (P i).commute ..⟩
  exact of_sheaf ((T.regularFrom_box X.polarises_pol X.generated_pol Y.polarises_pol Y.generated_pol (s.eventually X.ample_pol 0).exists.choose_spec
    (t.eventually Y.ample_pol 0).exists.choose_spec).isSheaf (X.ample_pol.prod Y.ample_pol))
    (fun i => (map_box T (P i) (Pi.evalAlgHom k R i) (Pi.evalAlgHom k R' i) (Pi.evalAlgHom k R'' i) (fun _ => rfl) (fun _ => rfl) E F).cl.trans (box_cl _ (s.map _) (t.map _)).symm)
    ((map_box T Q π π' π'' l r E F).cl.trans (box_cl _ (s.map _) (t.map _)).symm)

end GaussianCohomology.ClassSpace.Lim
