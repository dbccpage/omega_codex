import Gln.GaussianModel.Cohomology.State.Power
import Gln.GaussianModel.Cohomology.Motive.ProductMaps

noncomputable section

namespace GaussianCohomology.State
open GaussianFoundations GaussianFoundations.Laurent Formula Angles Window ClassSpace
open RamanujanBound (IsHard)
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)
variable {k R Λ N : Type} [Field k] [OpField R] [Algebra k R] [IsHard (lin R)] [Saturated R] [Ring Λ] [Algebra k Λ] [Norm Λ] [Neumann Λ] [Ring N] [Algebra k N] [Norm N] [Neumann N]
  {X : RamanujanBound.Variety k} [X.Projective] [X.IsSmooth] {r L n : ℕ} {K : GenericBundleRepresentationTester k R r L} {S : X.System (Fin (r + 1))} {long : Long S n} (D : Restricted K long.window)
  (lt : n < L) (np : 0 < n) (P : Pairing k Λ R N) {T : Λ ⊗[k] Ray.Alg S n} {w : ClassSpace X Λ} (H : long.window.Trial T w)
include lt np H

theorem Restricted.exists_single (c : R →ₐ[k] R) (off : ∀ x, Lies K.Sᶜ (c x)) (comm : ∀ x, Commute (c x) D.p) {I : Type} [Fintype I] (a : I → R) (b : I → Ray.Alg S n) :
    letI τ := P.rep (.id k Λ) D.left T
    0 < ‖τ * P.right D.t‖ → ∃ ρ : Ray.Alg S n →ₐ[k] R, long.window.Regular ρ 1 ∧
      ‖τ * P.right D.t‖ * ‖((Pairing.sites k R).comap c (.id k R)).rep (.id k R) ρ (∑ s, a s ⊗ₜ b s)‖ ≤ ‖P.right ((∑ s, c (a s) * D.right (b s)) * D.t) * τ‖ := by
  intro pos
  obtain ⟨U, p, fo, pres, ob, mo, y, u, e⟩ := D.exists_formula P H
  obtain ⟨α, tr⟩ := exists_truncates (k := k) K.homs np
  choose lift sec using toAlg_surjective S (n := n)
  obtain ⟨A, sub, t, la⟩ := (lies_pi.2 fun s => off (a s)).exists_countable
  have dA := Set.subset_compl_iff_disjoint_left.1 sub
  have hom := tr.induction _ (e_mem K) (x_mem K)
  have norm {f} (h : ∀ j, Commute (K.z j) f) := le_antisymm ((e f h).1 ▸ Neumann.mul_le_right y _) ((congrArg _ (e f h).2).ge.trans (Neumann.mul_le_right ..))
  have wild : Set.range P.left ⊆ FormsAsCovers.Hall.wild (P.right : R →+* N) ∅ := Set.range_subset_iff.2 fun _ => FormsAsCovers.Hall.mem_wild.2 fun _ _ => (P.commute ..).symm
  replace mo := mo (words _ (.range P.left ∪ P.right '' lying R K.Sᶜ)) (words_mono Set.subset_union_left) <| by
    simpa only [along_top] using! D.moderate.along K.rep D.formula (P.right : R →+* N)
      (Set.union_subset (fun _ m => mem_off.2 ⟨∅, by simp, by simp, wild m⟩) (Set.image_subset_iff.2 fun _ => act_mem_off) : .range P.left ∪ P.right '' lying R K.Sᶜ ⊆ _)
  have dg : Degenerates K (fun _ : Fin 1 => 1) A (p * P.right · * P.right D.q) := fun f h ε ep => by
    simp only [mem_homAlg, one_smul, Equiv.Perm.coe_one, Set.image_id, Set.iUnion_const, Prod.forall, forall_const] at h ⊢
    obtain ⟨c, U, V, p, q, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_degeneration K.rep (P.right : R →+* N) Set.countable_empty (by simp) wild fo (by simp) mo pres t dA (by simp) f
      (fun _ _ _ => (h ..).1) (fun _ _ _ => (h ..).2) ep
    exact ⟨c, U, V, p, q, h₁, h₂, h₃, h₄.mono (words_le (fun j => arrow_mem_words (fun a : Fin 1 × _ => K.z a.2) _ (0, j)) fun _ => mem_words),
      ⟨h₄.mono (words_mono fun _ l => Lies.mono l (by simp)), h₅⟩, by simpa using h₆⟩
  have up := norm (mem_homAlg.1 (hom 1)).2
  rw [D.hom_mul P tr] at up; simp only [map_one, mul_one] at up
  have down := norm_sub_idem ((ob.mul (one_mem _) (one_mem _)).trans (by rw [mul_one])) ((ob.mul (hom 1) (hom 1)).trans (by rw [← tr.mul, mul_one]))
    ((ob.mul (one_mem _) (hom 1)).trans (by rw [one_mul])) ((ob.mul (hom 1) (one_mem _)).trans (by rw [mul_one]))
  rw [up, ← sub_mul, ← mul_sub, ← map_sub] at down
  have one (f : Fin 1 → R) : orderedProd f = f 0 := by simp [orderedProd]
  obtain ⟨ρ, -, reg, le⟩ := Degenerates.rank_prod_le_mrank (γ := fun _ : Fin 1 => 1) (Ω := (p * P.right · * P.right D.q)) Subsingleton.pairwise dg (by simpa using dA) (by simpa using ob) lt long tr
    (fun _ b z => by rw [one_smul, ← (e _ (mem_homAlg.1 (hom b)).2).1, D.hom tr]; simp [z]) pos (by simpa only [one, one_smul]) (by simpa only [one, one_smul])
    (fun _ : Unit => ⟨fun s (_ _ : Unit) => c (a s), fun s _ => lift (b s)⟩) fun _ s _ _ => la.apply s
  refine ⟨ρ 0, reg 0, le_of_eq_of_le ?_ ((le ()).trans_eq ?_)⟩
  · simp only [Probe.rank_unit (k := k), map_sum, Pairing.rep_tmul, one, sec]; rfl
  simp only [mrank_unique, Probe.mat, Matrix.map_apply, Matrix.of_apply, one, one_smul, id]
  rw [norm fun j => .sum_right _ _ _ fun s _ => (Apart.commute ⟨_, lies_z j, off _⟩).mul_right ((mem_homAlg.1 (hom _)).2 j), Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine congrArg (‖P.right · * _‖) (Finset.sum_congr rfl fun s _ => ?_)
  rw [← (comm _).left_comm, mul_assoc, D.hom tr, sec, mul_assoc (c _)]; exact congrArg _ (D.regular₂.commute _)

theorem Restricted.exists_better {x : ClassSpace X R} {G} (hG : long.window.Trial G x) : ∃ ρ : Ray.Alg S n →ₐ[k] R, ∃ u, long.window.Regular ρ u ∧ ∃ t ∈ Set.Icc 0 ‖D.t‖,
    t * chi (x * long.window.cl ρ u) ≤ chi (x * long.window.cl D.right D.t) / 2 + chi (cap P (.id X) w (x * D.κ)) := by
  obtain ⟨A, c, lA⟩ := exists_lies (D.p, D.t)
  obtain ⟨A', -, c', lρ⟩ := (lies_linear (α := D.ρ.toLinearMap) fun _ => Nominal.lies _).exists_countable
  obtain ⟨Q, fix, off, map, cap⟩ := exists_pairing R X (K.rep.countable.union (c.union c'))
  obtain ⟨ep, et⟩ := (lies_prod.1 (lA.mono (by grind : A ⊆ K.S ∪ (A ∪ A')))).imp (fix _) (fix _)
  have eρ (b) : Q.right (D.ρ b) = D.ρ b := fix _ ((lρ.apply b).mono (by grind))
  obtain ⟨reg, cl⟩ := D.regular₂.swap (σ := D.ρ.comp (Algebra.TensorProduct.comm k _ _).toAlgHom) fun _ _ => rfl
  obtain ⟨reg, cl⟩ := trial_diagonal Q hG reg (κ := D.κ)
    (cl.trans (by rw [D.cl₂, ← push_eq_pull (f := (X.snd X).pair (X.fst X)) (by simp) (by simp)]; simp [push_push]))
  rw [show (D.ρ.comp (Algebra.TensorProduct.comm k _ _).toAlgHom).comp includeLeft = D.right from rfl,
    show (D.ρ.comp (Algebra.TensorProduct.comm k _ _).toAlgHom).comp includeRight = D.left from rfl, show Q.right.comp D.left = D.left from AlgHom.ext fun _ => eρ _] at reg cl
  have wild := Trial.norm H P reg
  have dim := Trial.norm H P (regular_prod.1 D.regular₂).1
  rw [cl, Trial.norm hG Q (regular_prod.1 D.regular₂).2, cap, cap, (map _).2, map_add, map_add, map_smul, map_smul, smul_eq_mul] at wild
  obtain z | pos := (Neumann.nonneg (P.rep (.id k Λ) D.left T * P.right D.t)).eq_or_lt
  · exact ⟨_, _, reg, 0, by simp, by linarith [wild ▸ Neumann.nonneg _]⟩
  obtain ⟨ρ, r, le⟩ := D.exists_single lt np P H Q.left (fun x => (off x).mono (by simp)) (fun x => ep ▸ Q.commute x D.p)
    (fun s : G.exists_finset.choose => s.1.1) (·.1.2) pos
  have eG := G.exists_finset.choose_spec.trans (Finset.sum_coe_sort ..).symm
  refine ⟨ρ, 1, r, _, ⟨pos.le, (Neumann.mul_le_right ..).trans (Neumann.norm_map P.right _).le⟩, ?_⟩
  have rat := Trial.norm hG ((Pairing.sites k R).comap Q.left (.id k R)) r
  rw [map_one, mul_one, ← cap_map, (map _).1, ClassSpace.map_id, ← ClassSpace.act, act_eq_mul, pull_id, norm_one] at rat
  have e := congrArg (Q.rep (.id k R) D.right) eG
  simp only [map_sum, Pairing.rep_tmul, AlgHom.id_apply, show ∀ b, Q.right (D.right b) = D.right b from fun _ => eρ _] at e
  rw [← (commute_rep P reg.commute T).eq, et] at wild
  rw [← eG, rat, ← e, wild] at le
  linarith

end GaussianCohomology.State
