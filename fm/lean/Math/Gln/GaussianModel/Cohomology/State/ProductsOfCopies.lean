import Gln.GaussianModel.Cohomology.State.Degeneration
import Gln.GaussianModel.Cohomology.Classes.Product.Ring

noncomputable section

namespace GaussianCohomology.State
open GaussianFoundations GaussianFoundations.Laurent
open RamanujanBound (copyAlong copyAlong_eq lies_copyAlong)
open scoped TensorProduct
variable {k R N : Type} [Field k] [OpField R] [Algebra k R] [Ring N] [Norm N] [Neumann N] {m : ℕ} {S T : Set Site} {γ : Fin m → Laurent.Sym} {x y : Fin m → R}

theorem norm_sub_idem {e f : N} (a : e * e = e) (b : f * f = f) (c : e * f = f) (d : f * e = f) : ‖e - f‖ = ‖e‖ - ‖f‖ := by
  rw [eq_sub_iff_add_eq, ← Neumann.add, sub_add_cancel] <;> simp [mul_sub, sub_mul, *]

variable (R) in
theorem exists_pairing (X : RamanujanBound.Variety k) [X.Projective] [X.IsSmooth] (c : S.Countable) : ∃ P : Pairing k R R R, (∀ x, Lies S x → P.right x = x) ∧
    (∀ x, Lies Sᶜ (P.left x)) ∧ (∀ x : ClassSpace X R, ClassSpace.map P.left x = x ∧ ClassSpace.map P.right x = x) ∧ ∀ x y : ClassSpace X R, ClassSpace.cap P (.id X) x y = x * y := by
  obtain ⟨g, -, e⟩ := exists_both Set.countable_empty c (by simp) _ _ disjoint_even_odd
  have triv (x : ClassSpace X R) : ClassSpace.map (copy k g⁻¹) x = x := (ClassSpace.map_of_copy (φ := .id k R) g⁻¹ (fun _ => rfl) x).trans (ClassSpace.map_id x)
  refine ⟨(Pairing.sites k R).map (copy k g⁻¹), fun x l => inv_smul_eq_iff.2 (copyAlong_eq l e), fun x => ((lies_copyAlong _ x).image g⁻¹).mono ?_, fun x => ?_, fun x y => ?_⟩
  · rintro _ ⟨a, h, rfl⟩ m
    exact disjoint_even_odd.notMem_of_mem_left h ⟨_, (e _ m).symm.trans (by simp)⟩
  · simp only [Pairing.map_left, Pairing.map_right, ← ClassSpace.map_map, triv, ClassSpace.map_sites_left, ClassSpace.map_sites_right, and_self]
  · rw [← ClassSpace.map_cap, triv, ← ClassSpace.act, ClassSpace.act_eq_mul, ClassSpace.pull_id]

abbrev Spread (γ : Fin m → Laurent.Sym) (S : Set Site) : Prop := Pairwise fun i j => Disjoint (γ i '' S) (γ j '' S)

theorem exists_spread (s : S.Countable) (t : T.Countable) (m : ℕ) : ∃ γ : Fin m → Laurent.Sym, Spread γ S ∧ ∀ i, Disjoint (γ i '' S) T := by
  have := s.to_subtype
  obtain ⟨u, inj, new⟩ := Site.exists_new (Fin m × S) t
  choose γ e using fun i => Site.exists_perm (u := Subtype.val) (v := fun a : S => u (i, a)) (by simp [inj.eq_iff])
  simp only [Subtype.forall] at e
  refine ⟨γ, fun i j n => Set.disjoint_image_image fun a p b q => by simp [e _ _ p, e _ _ q, inj.eq_iff, n], fun i => Set.disjoint_left.2 ?_⟩
  rintro _ ⟨a, p, rfl⟩; rw [e _ _ p]; exact new _

def spread (γ : Fin m → Laurent.Sym) (x : Fin m → R) : R := orderedProd fun i => γ i • x i

theorem lies_spread (s : Set (Fin m)) (l : ∀ i, Lies S (x i)) (h : ∀ i ∉ s, x i = 1) : Lies (⋃ i ∈ s, γ i '' S) (spread γ x) := lprod_mem (H := lying R _) fun i => by
  by_cases m : i ∈ s
  · exact ((l i).image _).mono (Set.subset_biUnion_of_mem (u := (γ · '' S)) m)
  · rw [h i m, smul_one]; exact one_mem _

theorem spread_single (i : Fin m) (a : R) : spread γ (Pi.mulSingle i a) = γ i • a :=
  (congrArg orderedProd (funext (Pi.apply_mulSingle (fun j (a : R) => γ j • a) (fun _ => smul_one _) i a))).trans (orderedProd_single ..)

theorem spread_one : spread γ (fun _ => (1 : R)) = 1 := by simp [spread, orderedProd]

namespace Spread
variable (h : Spread γ S)
include h

theorem disjoint {s t : Set (Fin m)} (d : Disjoint s t) : Disjoint (⋃ i ∈ s, γ i '' S) (⋃ i ∈ t, γ i '' S) :=
  Set.disjoint_iUnion₂_left.2 fun _ a => Set.disjoint_iUnion₂_right.2 fun _ b => h (d.ne_of_mem a b)

theorem commute {a b : R} (l : Lies S a) (l' : Lies S b) {i j} (n : i ≠ j) : Commute (γ i • a) (γ j • b) := ((l.image _).apart (l'.image _) (h n)).commute

theorem mul (l : ∀ i, Lies S (x i)) (l' : ∀ i, Lies S (y i)) : spread γ x * spread γ y = spread γ fun i => x i * y i := by
  simp only [spread, smul_mul']; exact (orderedProd_mul fun _ _ => h.commute (l _) (l' _)).symm

theorem norm (l : ∀ i, Lies S (x i)) : ‖spread γ x‖ = ∏ i, ‖x i‖ := by
  induction m with
  | zero => simp [spread]
  | succ m H =>
    rw [spread, orderedProd_succ, Apart.rank_mul ⟨_, (l 0).image _, lprod_mem (H := lying R _) fun i => ((l _).image _).mono (h i.succ_ne_zero).subset_compl_right⟩,
      Fin.prod_univ_succ, rank_smul, ← H (γ := (γ ·.succ)) (fun _ _ n => h (by simpa)) fun _ => l _, spread]

end Spread

variable {B : Type} [Ring B] [Algebra k B]

variable (k B m) in
abbrev Power := ⨂[k] _ : Fin m, B

variable (k) in
abbrev slot (i : Fin m) : B →ₐ[k] Power k m B := PiTensorProduct.singleAlgHom (A := fun _ => B) i

theorem exists_joint (ρ : Fin m → B →ₐ[k] R) (c : Pairwise fun i j => ∀ a b, Commute (ρ i a) (ρ j b)) :
    ∃ σ : Power k m B →ₐ[k] R, (∀ i, σ.comp (slot k i) = ρ i) ∧ ∀ b, σ (PiTensorProduct.tprod k b) = orderedProd fun i => ρ i (b i) :=
  have one : joint (fun i => (ρ i).toLinearMap) 1 = 1 := by simp [joint_one, orderedProd]
  ⟨.ofLinearMap _ one (joint_mul (fun i => map_mul (ρ i)) c),
    fun i => AlgHom.ext fun b => (joint_single (α := fun i => (ρ i).toLinearMap) (fun i => map_mul (ρ i)) c i b).trans (by rw [one, mul_one]; rfl), joint_tprod⟩

theorem exists_terms (t : R ⊗[k] Power k m B) : ∃ (I : Type) (_ : Fintype I) (c : I → R) (b : I → Fin m → B), t = ∑ s, c s ⊗ₜ PiTensorProduct.tprod k (b s) := by
  let P (t : R ⊗[k] Power k m B) := ∃ (I : Type) (_ : Fintype I) (c : I → R) (b : I → Fin m → B), t = ∑ s, c s ⊗ₜ PiTensorProduct.tprod k (b s)
  have add (s t) : P s → P t → P (s + t) := fun ⟨_, _, c, b, e⟩ ⟨_, _, c', b', e'⟩ => ⟨_, inferInstance, Sum.elim c c', Sum.elim b b', by simp [e, e']⟩
  exact t.inductionOn (motive := P) (fun x u => u.induction_on (fun a b => ⟨Unit, inferInstance, fun _ => a • x, fun _ => b, by simp [TensorProduct.smul_tmul']⟩)
    fun _ _ a b => by rw [TensorProduct.tmul_add]; exact add _ _ a b) add

end GaussianCohomology.State
