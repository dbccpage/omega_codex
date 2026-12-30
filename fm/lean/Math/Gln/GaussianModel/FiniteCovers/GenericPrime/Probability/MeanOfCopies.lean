import Gln.GaussianModel.FiniteCovers.Entropy.DisjointFactors
import Gln.GaussianModel.FiniteCovers.Entropy.Shannon

noncomputable section
namespace FiniteCoverTheory.Generic
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Entropy Function

section
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [CompleteSpace α] [Lattice β] [BoundedOrder β] [RankLattice β] [CompleteSpace β]

def midTree : ∀ {k : ℕ}, ((Fin k → Bool) → GaussianFoundations.Flag α) → GaussianFoundations.Flag α
  | 0, y => y default
  | _ + 1, y => mid (midTree fun i => y (Fin.cons false i)) (midTree fun i => y (Fin.cons true i))

variable {k : ℕ} {y y' : (Fin k → Bool) → GaussianFoundations.Flag α} {z : (Fin k → Bool) → GaussianFoundations.Flag β} {ε : ℝ}

theorem midTree_rel {R : ℕ → GaussianFoundations.Flag α → GaussianFoundations.Flag β → Prop} (m : ∀ {j a a' b b'}, R j a b → R j a' b' → R (j + 1) (mid a a') (mid b b'))
    (h : ∀ i, R 0 (y i) (z i)) : R k (midTree y) (midTree z) := by
  induction k with
  | zero => exact h _
  | succ k ih => exact m (ih fun _ => h _) (ih fun _ => h _)

theorem midTree_induction {Q : GaussianFoundations.Flag α → Prop} (m : ∀ {a b}, Q a → Q b → Q (mid a b)) (h : ∀ i, Q (y i)) : Q (midTree y) :=
  midTree_rel (R := fun _ a _ => Q a) (z := y) m h

theorem map_midTree (f : GaussianFoundations.Flag α → GaussianFoundations.Flag β) (m : ∀ a b, f (mid a b) = mid (f a) (f b)) : f (midTree y) = midTree fun i => f (y i) :=
  midTree_rel (R := fun _ a b => f a = b) (fun a b => by rw [m, a, b]) fun _ => rfl

theorem dist_midTree_le (h : ∀ i, dist (y i) (y' i) ≤ ε) : dist (midTree y) (midTree y') ≤ ε :=
  midTree_rel (R := fun _ a b => dist a b ≤ ε) (fun a b => (dist_mid_mid_le ..).trans (by linarith)) h

theorem d2_midTree_le (h : ∀ i, d2 (y i) (y' i) ≤ ε) : d2 (midTree y) (midTree y') ≤ ε :=
  midTree_rel (R := fun _ a b => d2 a b ≤ ε) (fun a b => (d2_mid_mid_le ..).trans (by linarith)) h
end

variable {L : Lin} [World L] {C : Constants L} {G : Gauss C} {Ω Ω' A B S I α β : Type} {k : ℕ}

namespace MeanOfCopies

theorem lens_ext {l m : Lens Ω A} (g : ∀ x, l.get x = m.get x) (s : ∀ a x, l.set a x = m.set a x) : l = m := by
  cases l; cases m; congr; exacts [funext g, funext₂ s]

theorem restrict_eq (M : Model G Ω) (l : Lens Ω A) (m : Lens A B) (n : Lens B S) (o : Lens Ω S) (g : ∀ x, ((l.trans m).trans n).get x = o.get x)
    (s : ∀ a x, ((l.trans m).trans n).set a x = o.set a x) : ((M.restrict l).restrict m).restrict n = M.restrict o := congrArg M.restrict (lens_ext g s)

def IsSignedVariableFlag (M : Model G Ω) (y : L.SubspaceFlag) : Prop := ∃ (α : Type) (k : Ω → α), y = M.flag k ∨ y = M.neg k

theorem IsSignedVariableFlag.lift {M : Model G Ω} {l : Lens Ω A} {y} : IsSignedVariableFlag (M.restrict l) y → IsSignedVariableFlag M y := by
  rintro ⟨_, k, rfl | rfl⟩
  exacts [⟨_, _, .inl (M.flag_restrict l k)⟩, ⟨_, _, .inr (M.neg_restrict l k)⟩]

theorem IsSignedVariableFlag.mean {M : Model G Ω} {y} : IsSignedVariableFlag M y → y.mean = 0 := by rintro ⟨_, k, rfl | rfl⟩ <;> simp

theorem IsSignedVariableFlag.on {M : Model G Ω} {y τ U} (h : IsSignedVariableFlag M y) (l : M.LiesOn τ U) : (τ • y).In (On U ·) := by
  have f := factors_on (L := L) (disjoint_compl_right (a := U))
  obtain ⟨_, k, rfl | rfl⟩ := h
  · exact l.flag k
  · rw [Model.neg, aut_add]; exact (l.flag k).add (l.total _) f.left f.closed_left

theorem on_midTree {τ : Aut L} {U} {y : (Fin k → Bool) → L.SubspaceFlag} (h : ∀ i, (τ • y i).In (On U ·)) : (τ • midTree y).In (On U ·) :=
  have f := factors_on (L := L) (disjoint_compl_right (a := U))
  midTree_induction (Q := fun y => (τ • y).In (On U ·)) (fun a b => by rw [aut_mid]; exact a.mid b f.left f.closed_left) h

theorem norm_le [DecidableEq I] (M : Model G (I → S)) {ι : (Fin k → Bool) → I} (inj : Injective ι) {J : (Fin k → Bool) → L.SubspaceFlag} {h : ℝ}
    (o : ∀ i, IsSignedVariableFlag (M.restrict (.apply (ι i))) (J i)) (n : ∀ i, ‖J i‖ ^ 2 ≤ h) : ‖midTree J‖ ^ 2 ≤ h / 2 ^ k := by
  induction k with
  | zero => simpa [midTree] using n _
  | succ k ih =>
    have le (b) := ih (inj.comp (Fin.cons_right_injective (α := fun _ => Bool) b)) (J := fun i => J (Fin.cons b i)) (fun _ => o _) fun _ => n _
    let p (j : I) := ∃ i, j = ι (Fin.cons false i)
    let M' := M.restrict (.ofEquiv (.piEquivPiSubtypeProd p _))
    obtain ⟨τ, U, -, -, -, l, r⟩ := M'.exists_apart
    have a (i) : IsSignedVariableFlag (M'.restrict .fst) (J (Fin.cons false i)) := .lift (l := .apply ⟨_, i, rfl⟩) (by
      convert o (Fin.cons false i) using 1
      refine restrict_eq _ _ _ _ _ (fun _ => by rfl) fun a x => funext fun j => ?_
      by_cases e : p j <;> simp [e, update_apply]
      rintro rfl; exact (e ⟨i, rfl⟩).elim)
    have np (i) : ¬p (ι (Fin.cons true i)) := fun ⟨_, e⟩ => by simpa using inj e
    have b (i) : IsSignedVariableFlag (M'.restrict .snd) (J (Fin.cons true i)) := .lift (l := .apply ⟨_, np i⟩) (by
      convert o (Fin.cons true i) using 1
      refine restrict_eq _ _ _ _ _ (fun _ => by rfl) fun a x => funext fun j => ?_
      by_cases e : p j <;> simp [e, update_apply]
      rintro rfl; exact (np i e).elim)
    have e := (factors_on Set.disjoint_sdiff_right).pair_eq (on_midTree fun i => (a i).on l) (on_midTree fun i => (b i).on r)
    rw [pair_aut, mean_aut, midTree_induction (Q := fun y => y.mean = 0) (fun a b => by rw [mean_mid, a, b]; simp) fun i => (a i).mean, zero_mul] at e
    rw [midTree, norm_mid_sq, e, pow_succ (2 : ℝ), ← div_div]; linarith [le false, le true]

theorem d2_le (M : Model G (Ω × ((Fin k → Bool) → S))) {D : L.SubspaceFlag} {J : (Fin k → Bool) → L.SubspaceFlag} {h : ℝ} (d : IsSignedVariableFlag (M.restrict .fst) D)
    (o : ∀ i, IsSignedVariableFlag ((M.restrict .snd).restrict (.apply i)) (J i)) (n : ∀ i, ‖J i‖ ^ 2 ≤ h) : d2 (midTree fun i => D + J i) D ≤ √(h / 2 ^ k) := by
  obtain ⟨τ, U, -, -, -, l, r⟩ := M.exists_apart
  have f := factors_on (L := L) (Set.disjoint_sdiff_right (s := U) (t := G.sites))
  rw [(midTree_rel (R := fun _ a b => (τ • b).In (On (G.sites \ U) ·) ∧ a = D + b) (y := fun i => D + J i) (z := J) ?_
    fun i => ⟨(o i).lift.on r, rfl⟩).2, d2_add_self]
  · exact Real.le_sqrt_of_sq_le (norm_le _ injective_id o n)
  · rintro _ _ _ b b' ⟨i, rfl⟩ ⟨j, rfl⟩
    refine ⟨aut_mid τ b b' ▸ i.mid j f.right f.closed_right, MulAction.injective τ ?_⟩
    simp only [aut_mid, aut_add]; rw [f.mid_add (d.on l) i (d.on l) j, mid_self]

theorem neg_add_neg [Fintype A] [Fintype B] (M : Model G (A × B)) (c : A → α) (j : B → β) :
    (M.restrict .fst).neg c + (M.restrict .snd).neg j = M.neg fun x => (c x.1, j x.2) := by
  have e {α β : Type} (c : A → α) (j : B → β) := (info_eq _ _).symm.trans (info_fst_snd c j)
  have m : Modular (fun x : A × B => (c x.1, x.2)) (fun x => (x.1, j x.2)) (fun x => (c x.1, j x.2)) (fun x => (x.1, x.2)) 0 := by
    refine ⟨?_, ?_, ?_, ?_, by linarith [e c j, e c fun b => b, e (fun a => a) j, e (fun a => a) fun b => b]⟩ <;>
      exact (given_eq_zero.2 fun x y h => by grind).le
  have := M.d2_neg_add_neg m
  rw [M.neg_of_injective (k := fun x => (x.1, x.2)) injective_id, add_zero, Real.sqrt_zero, mul_zero] at this
  rw [← d2_eq_zero.1 (this.antisymm (d2_nonneg ..)), M.neg_restrict, M.neg_restrict]
  congr 1 <;> exact M.neg_congr fun x y => by simp [and_comm]

end MeanOfCopies

variable [Fintype Ω] [Fintype S] (M : Model G Ω') (l : Lens Ω' (Ω × ((Fin k → Bool) → S))) (c : Ω → α) (j : S → β)

theorem dilute_flag :
    d2 (midTree fun i => M.flag fun x => (c (l.get x).1, j ((l.get x).2 i))) (M.flag fun x => c (l.get x).1) ≤ √(ent j / 2 ^ k) := by
  have := MeanOfCopies.d2_le (M.restrict l) (h := ent j) ⟨_, c, .inl rfl⟩ (fun _ => ⟨_, j, .inl rfl⟩) fun _ => by
    rw [Model.norm_flag, Real.sq_sqrt (ent_nonneg _)]
  exact le_of_eq_of_le (congrArg₂ d2 (congrArg _ (funext fun i =>
    ((M.restrict l).flag_add_of_info (info_fst_snd c fun e : _ → S => j (e i))).symm)) rfl) this

theorem dilute_neg (M : Model G (Ω × ((Fin k → Bool) → S))) :
    d2 (midTree fun i => M.neg fun x => (c x.1, j (x.2 i), (Lens.apply i).rest x.2)) (M.neg fun x => (c x.1, x.2)) ≤ √(given id j / 2 ^ k) := by
  have := MeanOfCopies.d2_le M (h := given id j) ⟨_, c, .inr rfl⟩ (fun _ => ⟨_, j, .inr rfl⟩) fun _ => by
    rw [Model.norm_neg, Real.sq_sqrt (given_nonneg ..)]
  refine le_of_eq_of_le (congrArg₂ d2 (congrArg _ (funext fun i => ?_)) ?_) this
  · rw [(M.restrict .snd).neg_restrict, MeanOfCopies.neg_add_neg]; rfl
  · rw [M.neg_restrict]; exact M.neg_congr fun x y => by simp

end FiniteCoverTheory.Generic
