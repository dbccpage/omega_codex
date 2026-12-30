import Gln.GaussianModel.Cohomology.Lifting.Sections.PresentationMatrix
import Gln.GaussianModel.Cohomology.Lifting.Sections.Corank

noncomputable section

namespace GaussianCohomology.Lift.Sections.Thick

open RamanujanBound Variety TensorProduct Function CategoryTheory
open scoped Matrix

variable {k : Type} [Field k] {X : Variety k} [X.Projective] {R : Type} [Ring R] [Algebra k R] [Norm R] [Neumann R] {r c : ℕ} {m : ℕ → ℕ}
  {V : X.System (Fin (r + 1))} (T : Thick c m V) {w : Fin (r + 1) → ℝ} {α : ClassSpace X R →L[ℝ] ℝ}

variable (r c) in
def place (h : X.G) (j : ℕ) : X.G := -((c + j * (c + r)) • h)

variable (c m w) in
def count (j : ℕ) : ℕ := ⌈2 * ∑ i, |w i| * m (i + c)⌉₊ * m (c + r) ^ j

theorem place_succ (h : X.G) (j : ℕ) : place r c h (j + 1) + (c + r) • h = place r c h j := by unfold place; module

theorem additive (ν : ClassSpace X R →L[ℝ] ℝ) {h g : X.G} (a : X.Ample h) : Rep.AdditiveOn (Reg h g) fun E : X.Rep R => ν E.cl := fun _ _ _ s p _ q =>
  (congrArg ν (s.cl (p.fine.isSheaf a) (q.fine.isSheaf a))).trans (map_add ..)

include T

theorem exists_first (H : Realised V.deg w α) : ∃ (W : Wild k R) (d : Matrix (Fin (count c m w 1)) (Fin (count c m w 0)) (X.A ⊗[k] W)),
    (∀ j i, d j i ∈ X.O.timesDeg W (place r c V.deg 0 - place r c V.deg 1)) ∧ ∀ E : X.Rep R, Reg V.deg (place r c V.deg 1 - r • V.deg) E →
      linearMapRealRank (act W.pair.symm E (place r c V.deg 1) (place r c V.deg 0) d) = count c m w 0 * E.chi (place r c V.deg 0) - (ell (R := R) V.deg w + α) E.cl := by
  obtain ⟨W, p, ψ, mul, rank⟩ := H.out.some.exists_cells (fun i : Fin 2 => -place r c V.deg i) fun i => by
    rw [place, neg_neg, add_smul]; exact T.regular.add _
  have zero {a} (h : a ∈ X.deg 0) (g : X.G) : a ∈ X.deg (g - g) := (sub_self g).symm ▸ h
  have self {a b} (u : a ∈ X.deg 0) (v : b ∈ X.deg 0) := mul 0 0 0 a (zero u _) b (zero v _)
  let F := frees X R Unit (-place r c V.deg 0)
  let τ (a : X.A) : Module.End W (Fin p → W) := (Matrix.diagonal fun _ => ψ 0 0 a).vecMulLinear
  have apply (a v) : τ a v = (v · * ψ 0 0 a) := funext (Matrix.vecMul_diagonal _ _)
  have comp {a b} (u : a ∈ X.deg 0) (v : b ∈ X.deg 0) : τ a ∘ₗ τ b = τ (b * a) := LinearMap.ext fun _ => by simp [apply, self v u, mul_assoc]
  have scalar (a : X.A) (z : Unit → X.A ⊗[k] R) : (z ᵥ* .of fun _ _ : Unit => a ⊗ₜ[k] (1 : R)) = a • z :=
    funext fun _ => (Fintype.sum_unique fun i => z i * a ⊗ₜ 1).trans ((Algebra.commutes a (z ())).symm.trans (Algebra.smul_def ..).symm)
  have dim {a} (h : a ∈ X.deg 0) {K} (u : K ⟶ F) (i : Injective u.hom) (e : Exact u.hom (a • ·)) (reg : K.RegularFrom V.deg 0) :
      linearMapRealRank (τ a) = ell V.deg w F.cl + α F.cl - (ell V.deg w K.cl + α K.cl) := (mrank_diagonal _).trans <| .trans (by simp [mrank_unique, Neumann.norm_map]) <|
    rank 0 0 (.of fun _ _ : Unit => a ⊗ₜ 1) (fun _ _ => Mod.tmul_mem_times (M := X.O) (zero h _) 1) u i
      (by simpa only [scalar] using e) reg
  obtain ⟨u, i, e⟩ := T.exists_kernel R Unit (-place r c V.deg 0)
  have ann : Reg V.deg 0 (sums R Unit T.ann (-place r c V.deg 0)) := reg_sums T.regular_ann (by simp [place])
  have small : ell V.deg w (sums R Unit T.ann (-place r c V.deg 0)).cl ≤ ∑ i, |w i| * m (i + c) := by
    rw [ell_cl _ (ann.fine.isSheaf T.ample)]
    refine Finset.sum_le_sum fun i _ => ?_
    grw [(ann.add i.1).chi, le_abs_self (w i), realDim_sums_part, ← T.le, show i.1 • V.deg + -place r c V.deg 0 = (i + c) • V.deg by unfold place; module] <;> simp
  have null : X.Null (Rep.ker (𝟙 F)) := null_submodule.2 fun _ (z : _ = _) => Set.mem_of_eq_of_mem z (zero_mem _)
  obtain ⟨U, -, gen⟩ := exists_generators (τ T.t) (n := count c m w 0) (by
      have (n : ℕ) : τ T.t ^ (n + 1) = τ (T.t ^ (n + 1)) := by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ', ih, pow_succ T.t (n + 1)]; exact comp T.mem (by simpa using SetLike.pow_mem_graded (n + 1) T.mem)
      obtain ⟨n, z⟩ := T.nil
      exact ⟨n + 1, (this n).trans (LinearMap.ext fun _ => funext (by simp [apply, pow_succ, z]))⟩)
    (τ 1).range (by rintro _ ⟨v, rfl⟩; exact ⟨τ T.t v, by simp [← LinearMap.comp_apply, comp X.one_mem T.mem, comp T.mem X.one_mem]⟩) <| by
    rw [← linearMapRealRank_comp, comp T.mem X.one_mem, one_mul, ← linearMapRealRank, dim T.mem u i e ann.fine, dim X.one_mem (Rep.fromKer (𝟙 F)) Subtype.val_injective
      (by simpa only [one_smul] using! Mod.exact_incl (𝟙 F.toMod)) fun _ => Rep.fine_of_null null _, ClassSpace.cl_of_null null]
    simp only [count, pow_zero, mul_one, map_zero]
    linarith [H.le ann.fine, Nat.le_ceil (2 * ∑ i, |w i| * m (i + c))]
  have flip := neg_sub_neg (place r c V.deg 1) (place r c V.deg 0)
  obtain ⟨d, mem, h⟩ := Quiver.exists_matrix W.pair.symm T ⟨ψ 0 1, ψ 1 1, ψ 0 0, fun _ u _ v => mul 0 0 1 _ (zero u _) _ (flip.symm ▸ v),
    fun _ u _ v => mul 0 1 1 _ (flip.symm ▸ u) _ (zero v _), U, fun L a b v => gen L a (by simpa only [apply]) ⟨v, apply ..⟩⟩ (place_succ V.deg 0)
    (l := count c m w 1) (by simp [count]) (additive (ell V.deg w + α) T.ample) fun d mem K u i e reg =>
      (Fintype.card_fin p).symm ▸ rank 0 1 d (flip.symm ▸ mem) u i e (by simpa [place] using reg.fine)
  exact ⟨W, d, mem, by simpa only [Fintype.card_fin] using h⟩

theorem exists_chain (H : Realised V.deg w α) (ν : ℕ → ClassSpace X R →L[ℝ] ℝ) (zero : ν 0 = ell V.deg w + α)
    (succ : ∀ j (E : X.Rep R), E.IsSheaf → ν (j + 1) E.cl = count c m w j * E.chi (place r c V.deg j) - ν j E.cl) :
    ∃ (W : Wild k R) (d : ∀ j, Matrix (Fin (count c m w (j + 1))) (Fin (count c m w j)) (X.A ⊗[k] W)), (∀ j, d (j + 1) * d j = 0) ∧ ∀ j,
      (∀ i i', d j i i' ∈ X.O.timesDeg W (place r c V.deg j - place r c V.deg (j + 1))) ∧ ∀ E : X.Rep R, Reg V.deg (place r c V.deg (j + 1) - r • V.deg) E →
        linearMapRealRank (act W.pair.symm E (place r c V.deg (j + 1)) (place r c V.deg j) (d j)) = ν (j + 1) E.cl := by
  have choice {A : ℕ → Type} {p : ∀ j, A j → Prop} {q : ∀ j, A (j + 1) → A j → Prop} (a) (h : p 0 a) (s : ∀ j a, p j a → ∃ b, p (j + 1) b ∧ q j b a) :
      ∃ d : ∀ j, A j, (∀ j, q j (d _) (d j)) ∧ ∀ j, p j (d j) := by
    choose f u v using s
    let d : ∀ j, {a // p j a} := Nat.rec ⟨a, h⟩ fun j a => ⟨_, u j _ a.2⟩
    exact ⟨fun j => (d j).1, fun j => v j _ (d j).2, fun j => (d j).2⟩
  obtain ⟨W, d, mem, rank⟩ := T.exists_first H
  refine ⟨W, choice (q := fun _ a b => a * b = 0) (A := fun j => Matrix (Fin (count c m w (j + 1))) (Fin (count c m w j)) (X.A ⊗[k] W))
    (p := fun j d => (∀ i i', d i i' ∈ X.O.timesDeg W _) ∧ ∀ E, Reg V.deg _ E → linearMapRealRank (act _ E _ _ d) = ν (j + 1) E.cl) d
    ⟨mem, fun E h => by rw [succ _ _ (h.fine.isSheaf T.ample), zero]; exact rank E h⟩ fun j d ⟨mem, rank⟩ => ?_⟩
  obtain ⟨d', a, b, e⟩ := T.exists_next W.pair.symm mem (place_succ V.deg (j + 1)) (l := count c m w (j + 2)) (by simp [count, pow_succ, mul_assoc])
    (additive (ν (j + 1)) T.ample) fun E h => rank E (h.add 0 (by unfold place; module))
  exact ⟨d', ⟨a, fun E h => by rw [succ _ _ (h.fine.isSheaf T.ample), e E h, Fintype.card_fin]⟩, b⟩

theorem exists_presents (H : Realised V.deg w α) (pol : X.Polarises V.deg) {P : Variety k} [P.Projective] (i : Map P X) [i.Linear] (ample : P.Ample (i.deg V.deg))
    (ν : ℕ → ClassSpace P R →L[ℝ] ℝ) (zero : ∀ x, ν 0 x = ell (i.deg V.deg) w x + α (ClassSpace.push i x))
    (succ : ∀ j x, ν j x + ν (j + 1) x = count c m w j * ClassSpace.chi (ClassSpace.twist (i.deg (place r c V.deg j)) x)) :
    ∃ (W : Wild k R) (d : ∀ j, Matrix (Fin (count c m w (j + 1))) (Fin (count c m w j)) (X.A ⊗[k] W))
      (mem : ∀ j i i', d j i i' ∈ X.O.timesDeg W (place r c V.deg j - place r c V.deg (j + 1))), (∀ j, d (j + 1) * d j = 0) ∧
      ∀ j (M : P.Rep W) x, Presents M x ((Pres.ofRows (place r c V.deg j) (d j) (mem j)).map (.of i (.id k W))) → ∀ E : P.Rep R,
        E.RegularFrom (i.deg V.deg) (i.deg (place r c V.deg (j + 1) - r • V.deg)) → rdim W.Joint ((W.pair.symm.product M (E.H 0)).Part 0) = ν j E.cl := by
  let ρ : ℕ → ClassSpace X R →L[ℝ] ℝ := Nat.rec (ell V.deg w + α) fun j ρ => (count c m w j : ℝ) • ClassSpace.chi ∘L ClassSpace.twist (place r c V.deg j) - ρ
  have step (j x) : ρ (j + 1) x = count c m w j * ClassSpace.chi (ClassSpace.twist (place r c V.deg j) x) - ρ j x := rfl
  have push (j x) : ρ j (ClassSpace.push i x) = ν j x := by
    induction j with
    | zero => simp [zero, ρ, ell, ← ClassSpace.push_twist]
    | succ j ih => rw [step, ih, ← ClassSpace.push_twist, ClassSpace.chi_push, ← succ, add_sub_cancel_left]
  obtain ⟨W, d, z, h⟩ := T.exists_chain H ρ rfl fun j E s => by rw [step, ClassSpace.chi_twist_cl s]
  refine ⟨W, d, fun j => (h j).1, z, fun j M x p E reg => ?_⟩
  have up : Reg (i.deg V.deg) (i.deg (place r c V.deg j)) (E.H 0) := (reg_H reg).add (r + (c + r)) (by
    rw [← map_nsmul, ← map_add]; exact congrArg _ (by unfold place; module))
  have := up.space.1
  obtain ⟨π, s, e⟩ := exists_cokernel W.pair.symm (d := (d j).map (Arrow.of i (.id k W)).ring) (g := i.deg (place r c V.deg j))
    (mem := fun a b => Arrow.ring_mem _ ((h j).1 a b)) (x := x) (by convert p; exact Pres.ext rfl (Set.range_comp ((Arrow.of i (.id k W)).ring ∘ ·) (d j)))
    ((map_add i.deg ..).symm.trans (congrArg _ (sub_add_cancel ..))) (E.H 0)
  have sum := realDim_ker_add_lrank π
  have ⟨a, b⟩ := reg.push i pol (.of_forms V.mem V.irr_le)
  rw [e, ← linearMapRealRank, linearMapRealRank_push _ (h j).1 (sub_add_cancel ..), (h j).2 _ ⟨a, b⟩, ← ClassSpace.push_cl i (reg.isSheaf ample) pol reg, push (j + 1), linearMapRealRank_of_surjective s, up.realDim_up_eq_card_mul_chi,
    Fintype.card_fin, ← ClassSpace.chi_twist_cl (up.fine.isSheaf ample), ← succ, ← E.like_H.cl] at sum
  linarith

end GaussianCohomology.Lift.Sections.Thick
