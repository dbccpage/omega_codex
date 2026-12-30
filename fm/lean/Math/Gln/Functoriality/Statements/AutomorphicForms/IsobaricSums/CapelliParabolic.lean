import Gln.Functoriality.SmallRank.RealGroups.Capelli.Eigenfunctional
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Defs
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.CapelliOperator
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.IteratedInduction
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Defs
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.ArchimedeanDerivatives
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.TransferStatements
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Admissibility
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.InfinitesimalCharacter
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.CuspidalTwists
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean
import Gln.Functoriality.SmallRank.Assembly.MainTheorems.ConditionalDeclarations
section
open Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IsobaricSumTheory.CapelliDeterminantNilradical
open RamanujanSelberg RamanujanSelberg.CapelliConjugation
variable {r : ℕ} {m : Fin r → ℕ}
abbrev BlockSigmaIndex (m : Fin r → ℕ) := Σ i, Fin (m i)
abbrev blockOfIndex₂ (m : Fin r → ℕ) (c : Fin (∑ i, m i)) : Fin r := (finSigmaFinEquiv.symm c).1
abbrev blockSigmaEquiv (m : Fin r → ℕ) : BlockSigmaIndex m ≃ Fin (∑ i, m i) := finSigmaFinEquiv
theorem sig_val (x : BlockSigmaIndex m) : (blockSigmaEquiv m x : ℕ) = ∑ j with j < x.1, m j + x.2 := by
  rw [finSigmaFinEquiv_apply]
  congr 1
  refine Finset.sum_bij (fun l _ => Fin.castLE x.1.2.le l) (fun l _ => ?_) (fun a _ b _ h => ?_) (fun l hl => ?_)
    fun _ _ => rfl
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, l.2⟩
  · exact Fin.castLE_injective _ h
  · exact ⟨⟨l, (Finset.mem_filter.1 hl).2⟩, Finset.mem_univ _, rfl⟩
theorem sig_lt {x x' : BlockSigmaIndex m} (h : x.1 < x'.1) : blockSigmaEquiv m x < blockSigmaEquiv m x' := by
  rw [Fin.lt_def, sig_val, sig_val]
  have h1 : ∑ j ∈ insert x.1 (Finset.univ.filter (· < x.1)), m j ≤ ∑ j with j < x'.1, m j := by
    refine Finset.sum_le_sum_of_subset fun j hj => ?_
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases hj with rfl | hj
    · exact h
    · exact hj.trans h
  rw [Finset.sum_insert (by simp)] at h1
  have h3 := x.2.2
  omega
theorem blk_lt {c d : Fin (∑ i, m i)} (h : blockOfIndex₂ m c < blockOfIndex₂ m d) : c < d := by
  simpa using sig_lt h
theorem tot_eq (i : Fin r) : ∑ j, m j = ∑ j with j < i, m j + m i + ∑ j with i < j, m j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < i), add_assoc]
  congr 1
  have : Finset.univ.filter (fun j => ¬ j < i) = insert i (Finset.univ.filter (i < ·)) := by
    ext j; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [this, Finset.sum_insert (by simp)]
def bPerm (τ : ∀ i, Equiv.Perm (Fin (m i))) : Equiv.Perm (Fin (∑ i, m i)) :=
  (blockSigmaEquiv m).permCongr (Equiv.Perm.sigmaCongrRight τ)
theorem bPerm_ap (τ : ∀ i, Equiv.Perm (Fin (m i))) (x : BlockSigmaIndex m) : bPerm τ (blockSigmaEquiv m x) = blockSigmaEquiv m ⟨x.1, τ x.1 x.2⟩ := by
  simp [bPerm]
theorem bPerm_inj : Function.Injective (bPerm (m := m)) := fun τ τ' h => by
  funext i
  refine Equiv.ext fun a => ?_
  have := congrArg (fun σ : Equiv.Perm _ => σ (blockSigmaEquiv m ⟨i, a⟩)) h
  simpa [bPerm_ap] using this
theorem bPerm_range (σ : Equiv.Perm (Fin (∑ i, m i))) (h : ∀ c, blockOfIndex₂ m (σ c) = blockOfIndex₂ m c) : σ ∈ Set.range (bPerm (m := m)) := by
  have k : ∀ i (a : Fin (m i)), ∃ b : Fin (m i), σ (blockSigmaEquiv m ⟨i, a⟩) = blockSigmaEquiv m ⟨i, b⟩ := by
    intro i a
    have := h (blockSigmaEquiv m ⟨i, a⟩)
    obtain ⟨⟨j, b⟩, e⟩ := (blockSigmaEquiv m).surjective (σ (blockSigmaEquiv m ⟨i, a⟩))
    rw [← e] at this ⊢
    simp only [blockOfIndex₂, Equiv.symm_apply_apply] at this
    subst this
    exact ⟨b, rfl⟩
  choose f hf using k
  have inj : ∀ i, Function.Injective (f i) := fun i a b e => by
    have : σ (blockSigmaEquiv m ⟨i, a⟩) = σ (blockSigmaEquiv m ⟨i, b⟩) := by rw [hf, hf, e]
    simpa using this
  refine ⟨fun i => Equiv.ofBijective (f i) (Finite.injective_iff_bijective.1 (inj i)), Equiv.ext fun c => ?_⟩
  obtain ⟨⟨i, a⟩, rfl⟩ := (blockSigmaEquiv m).surjective c
  rw [bPerm_ap, hf]; rfl
theorem bPerm_sign (τ : ∀ i, Equiv.Perm (Fin (m i))) : (bPerm τ).sign = ∏ i, (τ i).sign := by
  rw [bPerm, Equiv.Perm.sign_permCongr]
  let F : (∀ i, Equiv.Perm (Fin (m i))) →* ℤˣ := Equiv.Perm.sign.comp (Equiv.Perm.sigmaCongrRightHom fun i => Fin (m i))
  let F' : (∀ i, Equiv.Perm (Fin (m i))) →* ℤˣ := ∏ i, Equiv.Perm.sign.comp (Pi.evalMonoidHom (fun i => Equiv.Perm (Fin (m i))) i)
  have : F = F' := by
    refine MonoidHom.pi_ext fun i x => ?_
    have e : ∀ x, F' (Pi.mulSingle i x) = x.sign := fun x => by
      simp only [F', MonoidHom.finsetProd_apply, MonoidHom.comp_apply, Pi.evalMonoidHom_apply]
      rw [Finset.prod_eq_single i (fun j _ h => by rw [Pi.mulSingle_eq_of_ne h, map_one]) (by simp), Pi.mulSingle_eq_same]
    rw [e]
    induction x using Equiv.Perm.swap_induction_on with
    | one => simp
    | swap_mul f a b h ih =>
      rw [Pi.mulSingle_mul, map_mul, map_mul, ih]
      congr 1
      have : Equiv.Perm.sigmaCongrRightHom (fun i => Fin (m i)) (Pi.mulSingle i (Equiv.swap a b)) =
          Equiv.swap (⟨i, a⟩ : BlockSigmaIndex m) ⟨i, b⟩ := by
        refine Equiv.ext fun ⟨j, c⟩ => ?_
        by_cases q : j = i
        · subst q
          simp only [Equiv.Perm.sigmaCongrRightHom_apply, Equiv.Perm.sigmaCongrRight, Equiv.sigmaCongrRight_apply,
            Pi.mulSingle_eq_same]
          exact (Function.Injective.swap_apply (sigma_mk_injective (β := fun i => Fin (m i)) (i := j)) a b c).symm
        · rw [Equiv.swap_apply_of_ne_of_ne (by simp [q]) (by simp [q])]
          simp [Equiv.Perm.sigmaCongrRight, Pi.mulSingle_eq_of_ne q]
      simp only [F, MonoidHom.comp_apply, this]
      rw [Equiv.Perm.sign_swap h, Equiv.Perm.sign_swap (by simpa using h)]
  have := DFunLike.congr_fun this τ
  simpa [F, F'] using this
def cols (m : Fin r → ℕ) : List (BlockSigmaIndex m) := ((List.finRange (∑ i, m i)).map Fin.rev).map (blockSigmaEquiv m).symm
theorem pairwise_gt_map_rev_finRange (n : ℕ) : ((List.finRange n).map Fin.rev).Pairwise (· > ·) := by
  rw [List.pairwise_map]
  exact (List.pairwise_lt_finRange n).imp fun {a b} h => Fin.rev_lt_rev.2 h
theorem rev_mem {n : ℕ} (d : Fin n) : d ∈ (List.finRange n).map Fin.rev :=
  List.mem_map.2 ⟨d.rev, List.mem_finRange _, Fin.rev_rev d⟩
theorem cols_filter (i : Fin r) : (cols m).filter (fun x => x.1 = i) =
    ((List.finRange (m i)).map Fin.rev).map (Sigma.mk i) := by
  have p1 : (cols m).Pairwise fun x y => blockSigmaEquiv m x > blockSigmaEquiv m y := by
    rw [cols, List.pairwise_map]
    simpa using pairwise_gt_map_rev_finRange _
  have p2 : (((List.finRange (m i)).map Fin.rev).map (Sigma.mk (β := fun i => Fin (m i)) i)).Pairwise
      fun x y => blockSigmaEquiv m x > blockSigmaEquiv m y := by
    rw [List.pairwise_map]
    refine (pairwise_gt_map_rev_finRange _).imp fun {a b} h => ?_
    have h' : b.val < a.val := h
    show blockSigmaEquiv m _ < blockSigmaEquiv m _
    rw [Fin.lt_def, sig_val, sig_val]
    simpa using h'
  have nd : ∀ L : List (BlockSigmaIndex m), (L.Pairwise fun x y => blockSigmaEquiv m x > blockSigmaEquiv m y) → L.Nodup := fun L h =>
    h.imp fun {a b} q e => by rw [e] at q; exact lt_irrefl _ q
  refine List.Perm.eq_of_pairwise (fun a b _ _ h h' => absurd h (not_lt.2 h'.le)) (p1.filter _) p2 ?_
  refine (List.perm_ext_iff_of_nodup (nd _ (p1.filter _)) (nd _ p2)).2 fun ⟨j, a⟩ => ?_
  have : (⟨j, a⟩ : BlockSigmaIndex m) ∈ cols m := List.mem_map.2 ⟨blockSigmaEquiv m ⟨j, a⟩, rev_mem _, by simp⟩
  constructor
  · intro h
    have : j = i := by simpa using (List.mem_filter.1 h).2
    subst this
    exact List.mem_map.2 ⟨a, rev_mem _, rfl⟩
  · intro h
    obtain ⟨b, -, e⟩ := List.mem_map.1 h
    exact List.mem_filter.2 ⟨this, by simpa using (congrArg Sigma.fst e).symm⟩
theorem prod_single {A : Fin r → Type} [∀ i, Monoid (A i)] (t : ∀ i, Fin (m i) → A i) (L : List (BlockSigmaIndex m)) (i : Fin r) :
    (L.map fun x => (Pi.mulSingle x.1 (t x.1 x.2) : ∀ i, A i)).prod i =
      ((L.filter fun x => x.1 = i).map fun x => (Pi.mulSingle x.1 (t x.1 x.2) : ∀ i, A i) i).prod := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.map_cons, List.prod_cons, Pi.mul_apply, ih]
    by_cases q : x.1 = i
    · rw [List.filter_cons_of_pos (by simpa using q), List.map_cons, List.prod_cons]
    · rw [List.filter_cons_of_neg (by simpa using q), Pi.mulSingle_eq_of_ne (Ne.symm q), one_mul]
theorem prod_cols {A : Fin r → Type} [∀ i, Monoid (A i)] (t : ∀ i, Fin (m i) → A i) :
    ((cols m).map fun x => (Pi.mulSingle x.1 (t x.1 x.2) : ∀ i, A i)).prod =
      fun i => (((List.finRange (m i)).map Fin.rev).map (t i)).prod := by
  funext i
  rw [prod_single, cols_filter, List.map_map]
  congr 1
  exact List.map_congr_left fun a _ => by simp
section ev
variable {W V U : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  (res : W →ₗ[ℂ] V) (S : Submodule ℂ W) (E : Fin (∑ i, m i) → Fin (∑ i, m i) → Module.End ℂ W)
theorem res_bad (s : Fin (∑ i, m i) → ℂ) (σ : Equiv.Perm (Fin (∑ i, m i))) (hS : ∀ a b, ∀ x ∈ S, E a b x ∈ S)
    (h0 : ∀ a b, blockOfIndex₂ m a < blockOfIndex₂ m b → ∀ x ∈ S, res (E a b x) = 0)
    (h1 : ∀ a b, blockOfIndex₂ m a = blockOfIndex₂ m b → ∀ x ∈ S, res x = 0 → res (E a b x) = 0)
    (x : W) (hx : x ∈ S) (L : List (Fin (∑ i, m i))) (hL : L.Pairwise (· > ·))
    (hd : ∀ d, d ∉ L → blockOfIndex₂ m (σ d) = blockOfIndex₂ m d) (hb : ¬ ∀ c, blockOfIndex₂ m (σ c) = blockOfIndex₂ m c) :
    res ((L.map (T E s σ)).prod x) = 0 := by
  induction L with
  | nil => exact absurd (fun c => hd c (by simp)) hb
  | cons c L ih =>
    have hy := T_mem S E s σ hS L x hx
    obtain ⟨hc, hL'⟩ := List.pairwise_cons.1 hL
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
    by_cases e : blockOfIndex₂ m (σ c) = blockOfIndex₂ m c
    · have := ih hL' fun d h => by
        by_cases dc : d = c
        · rw [dc, e]
        · exact hd d (by simp [dc, h])
      have h2 := h1 _ _ e _ hy this
      unfold T at h2 this ⊢
      split_ifs <;> simp [Module.algebraMap_end_apply, h2, this]
    · have lt : blockOfIndex₂ m (σ c) < blockOfIndex₂ m c := by
        by_contra h
        have h' : blockOfIndex₂ m c < blockOfIndex₂ m (σ c) := lt_of_le_of_ne (not_lt.1 h) (Ne.symm e)
        have k : ∀ d ∈ Finset.univ.filter (fun d => blockOfIndex₂ m c < blockOfIndex₂ m d),
            σ d ∈ Finset.univ.filter (fun d => blockOfIndex₂ m c < blockOfIndex₂ m d) := by
          intro d hd'
          have q := (Finset.mem_filter.1 hd').2
          have q' := blk_lt q
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          rw [hd d fun mm => ?_]
          · exact q
          · rcases List.mem_cons.1 mm with mm | mm
            · exact q'.ne' mm
            · exact absurd (hc _ mm) (not_lt.2 q'.le)
        have := Equiv.Perm.perm_symm_on_of_perm_on_finset k (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)
        rw [Equiv.symm_apply_apply] at this
        exact lt_irrefl _ (Finset.mem_filter.1 this).2
      have ne : σ c ≠ c := fun q => e (by rw [q])
      have t : T E s σ c ((L.map (T E s σ)).prod x) = E (σ c) c ((L.map (T E s σ)).prod x) := by
        simp [T, ne]
      rw [t, h0 _ _ lt _ hy]
variable {A : Fin r → Type} [∀ i, Ring (A i)] [∀ i, Algebra ℂ (A i)] (Ei : ∀ i, Fin (m i) → Fin (m i) → A i)
  (lam : U →ₗ[ℂ] V) (mm : MultilinearMap ℂ A (Module.End ℂ U))
theorem res_good (s : Fin (∑ i, m i) → ℂ) (σ : Equiv.Perm (Fin (∑ i, m i))) (hS : ∀ a b, ∀ x ∈ S, E a b x ∈ S)
    (m1 : mm 1 = 1) (m2 : ∀ a b, mm (a * b) = mm a * mm b) (t : ∀ i, Fin (m i) → A i)
    (h : ∀ p : BlockSigmaIndex m, ∀ x ∈ S, ∀ y, res x = lam y → res (T E s σ (blockSigmaEquiv m p) x) = lam (mm (Pi.mulSingle p.1 (t p.1 p.2)) y))
    (x : W) (hx : x ∈ S) (y : U) (e : res x = lam y) (L : List (BlockSigmaIndex m)) :
    res (((L.map (blockSigmaEquiv m)).map (T E s σ)).prod x) =
      lam (mm (L.map fun p => (Pi.mulSingle p.1 (t p.1 p.2) : ∀ i, A i)).prod y) := by
  induction L with
  | nil => simpa [m1] using e
  | cons c L ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, m2]
    exact h c _ (T_mem S E s σ hS _ x hx) _ ih
theorem mm_mulSingle_add_algebraMap (m1 : mm 1 = 1) (i : Fin r) (a : A i) (z : ℂ) :
    mm (Pi.mulSingle i (a + algebraMap ℂ _ z)) = mm (Pi.mulSingle i a) + z • 1 := by
  have e : (Function.update (1 : ∀ i, A i) i 1) = 1 := Function.update_eq_self i _
  show mm (Function.update 1 i _) = mm (Function.update 1 i _) + _
  rw [mm.map_update_add, Algebra.algebraMap_eq_smul_one, mm.map_update_smul, e, m1]
theorem reversedDet_eq_sum_prod {n : ℕ} {B : Type} [Ring B] [Algebra ℂ B] (F : Fin n → Fin n → B) (z : ℂ) : capelliReversedDet F z =
    ∑ σ : Equiv.Perm (Fin n), (σ.sign : ℤ) • (((List.finRange n).map Fin.rev).map fun c =>
      F (σ c) c + if σ c = c then algebraMap ℂ B (z - ((n : ℂ) - 1) / 2 + c.val) else 0).prod := by
  unfold capelliReversedDet
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [List.map_map]
  congr 2
  refine List.map_congr_left fun b _ => ?_
  have h2 : b.rev.val + b.val + 1 = n := by simp [Fin.val_rev]; omega
  have h3 : ((b.rev.val : ℕ) : ℂ) + (b.val : ℂ) + 1 = n := by exact_mod_cast h2
  have : z + ((n : ℂ) - 1) / 2 - b.val = z - ((n : ℂ) - 1) / 2 + b.rev.val := by linear_combination -h3
  simp only [Function.comp, this]
theorem shift (i : Fin r) (a : Fin (m i)) (z : ℂ) :
    (AutomorphicRepresentation.rho m i : ℂ) + (z - (((∑ i, m i : ℕ) : ℂ) - 1) / 2 + (blockSigmaEquiv m ⟨i, a⟩).val) = z - ((m i : ℂ) - 1) / 2 + a.val := by
  rw [sig_val]
  conv_lhs => rw [tot_eq i]
  simp only [AutomorphicRepresentation.rho]
  push_cast
  ring
theorem restrict_reversedDet_eq_prod_blocks (hS : ∀ a b, ∀ x ∈ S, E a b x ∈ S)
    (h0 : ∀ a b, blockOfIndex₂ m a < blockOfIndex₂ m b → ∀ x ∈ S, res (E a b x) = 0)
    (m1 : mm 1 = 1) (m2 : ∀ a b, mm (a * b) = mm a * mm b)
    (h1 : ∀ i a b, ∀ x ∈ S, ∀ y, res x = lam y → res (E (blockSigmaEquiv m ⟨i, a⟩) (blockSigmaEquiv m ⟨i, b⟩) x) =
      lam (mm (Pi.mulSingle i (Ei i a b)) y) + (if a = b then (AutomorphicRepresentation.rho m i : ℂ) else 0) • lam y)
    (z : ℂ) (x : W) (hx : x ∈ S) (y : U) (e : res x = lam y) :
    res (capelliReversedDet E z x) = lam (mm (fun i => capelliReversedDet (Ei i) z) y) := by
  let s : Fin (∑ i, m i) → ℂ := fun c => z - (((∑ i, m i : ℕ) : ℂ) - 1) / 2 + c.val
  let t : (∀ i, Equiv.Perm (Fin (m i))) → ∀ i, Fin (m i) → A i := fun τ i c =>
    Ei i (τ i c) c + if τ i c = c then algebraMap ℂ _ (z - ((m i : ℂ) - 1) / 2 + c.val) else 0
  have hc : (List.finRange (∑ i, m i)).map Fin.rev = (cols m).map (blockSigmaEquiv m) := by
    rw [cols, List.map_map (g := blockSigmaEquiv m)]; simp
  have good : ∀ τ, res ((((List.finRange _).map Fin.rev).map (T E s (bPerm τ))).prod x) =
      lam (mm (fun i => (((List.finRange (m i)).map Fin.rev).map (t τ i)).prod) y) := by
    intro τ
    rw [hc, ← prod_cols]
    refine res_good res S E lam mm s _ hS m1 m2 (t τ) (fun ⟨i, a⟩ x hx y e => ?_) x hx y e _
    have q := h1 i (τ i a) a x hx y e
    unfold T
    rw [bPerm_ap]
    by_cases c : τ i a = a
    · simp only [t, c, if_true] at q ⊢
      rw [mm_mulSingle_add_algebraMap mm m1, ← shift i a z]
      simp only [LinearMap.add_apply, Module.algebraMap_end_apply, map_add, map_smul, q, e, LinearMap.smul_apply,
        Module.End.one_apply, s, add_smul, add_assoc]
    · have c' : ¬ blockSigmaEquiv m ⟨i, τ i a⟩ = blockSigmaEquiv m ⟨i, a⟩ := by simpa using c
      simp only [t, c, c', if_false, add_zero, zero_smul] at q ⊢
      exact q
  have r1 : res (capelliReversedDet E z x) = ∑ σ : Equiv.Perm _, (σ.sign : ℤ) •
      res ((((List.finRange _).map Fin.rev).map (T E s σ)).prod x) := by
    rw [reversedDet_eq_sum_prod, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun σ _ => by rw [LinearMap.smul_apply, map_zsmul]; rfl
  have r2 : mm (fun i => capelliReversedDet (Ei i) z) = ∑ τ : ∀ i, Equiv.Perm (Fin (m i)), ((bPerm τ).sign : ℤ) •
      mm fun i => (((List.finRange (m i)).map Fin.rev).map (t τ i)).prod := by
    simp only [reversedDet_eq_sum_prod]
    rw [mm.map_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [← Int.cast_smul_eq_zsmul ℂ]
    rw [mm.map_smul_univ, bPerm_sign]
    congr 1
    push_cast
    rfl
  rw [r1, r2, LinearMap.sum_apply, map_sum]
  refine (Fintype.sum_of_injective bPerm bPerm_inj _ _ (fun σ hσ => ?_) fun τ => ?_).symm
  · rw [res_bad res S E s σ hS h0 (fun a b q x hx e => ?_) x hx _ (pairwise_gt_map_rev_finRange _) (fun d h => absurd (rev_mem d) h)
      fun q => hσ (bPerm_range σ q), smul_zero]
    obtain ⟨⟨i, a⟩, rfl⟩ := (blockSigmaEquiv m).surjective a
    obtain ⟨⟨j, b⟩, rfl⟩ := (blockSigmaEquiv m).surjective b
    simp only [blockOfIndex₂, Equiv.symm_apply_apply] at q
    subst q
    simpa using h1 i a b x hx 0 (by simpa using e)
  · rw [good, LinearMap.smul_apply, map_zsmul]
end ev
end IsobaricSumTheory.CapelliDeterminantNilradical
end
end
section
open Matrix Complex
open scoped TensorProduct
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace IsobaricSumTheory.InducedCapelliEigenvalue
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.Loc (expG_val expG_zero hasDerivAt_lD_of_smoothG)
open RamanujanSelberg IsobaricSumTheory.CapelliDeterminantNilradical
open AutomorphicRepresentation (HasLeviBlocks rho prods)
variable {𝕜 : Type} [RCLike 𝕜] {r : ℕ} {m : Fin r → ℕ}
theorem lev_one {A : Type} [CommRing A] : HasLeviBlocks (1 : GL (Fin (∑ i, m i)) A) (1 : ∀ i, GL (Fin (m i)) A) :=
  ⟨blockTriangular_one, fun i a b => by simp [one_apply]⟩
theorem lev_N {a b : Fin (∑ i, m i)} (h : blockOfIndex₂ m a < blockOfIndex₂ m b) (z : 𝕜) (t : ℝ) :
    HasLeviBlocks (matrixExpGL (single a b z) t) (1 : ∀ i, GL (Fin (m i)) 𝕜) := by
  have ne : a ≠ b := by rintro rfl; exact h.false
  refine ⟨fun x y e => ?_, fun i x y => ?_⟩
  · rw [AutomorphicRepresentationsGL.ArchimedeanBaseChange.exp_s, if_neg ne, Matrix.add_apply, one_apply_ne (by rintro rfl; exact e.false),
      single_apply_of_ne _ _ _ _ _ (by rintro ⟨rfl, rfl⟩; exact (h.trans e).false), add_zero]
  · rw [AutomorphicRepresentationsGL.ArchimedeanBaseChange.exp_s, if_neg ne, Matrix.add_apply, single_apply_of_ne _ _ _ _ _ (by
      rintro ⟨e1, e2⟩; subst e1 e2; simp [blockOfIndex₂] at h)]
    simp [one_apply]
theorem lev_L (i : Fin r) (a b : Fin (m i)) (z : 𝕜) (t : ℝ) :
    HasLeviBlocks (matrixExpGL (single (blockSigmaEquiv m ⟨i, a⟩) (blockSigmaEquiv m ⟨i, b⟩) z) t) (Pi.mulSingle i (matrixExpGL (single a b z) t)) := by
  refine ⟨fun x y e => ?_, fun l x y => ?_⟩
  · rw [AutomorphicRepresentationsGL.ArchimedeanBaseChange.exp_s, Matrix.add_apply, one_apply_ne (by rintro rfl; exact e.false),
      single_apply_of_ne _ _ _ _ _ (by rintro ⟨e1, e2⟩; subst e1 e2; simp at e), add_zero]
  · by_cases hl : l = i
    · subst hl
      simp [AutomorphicRepresentationsGL.ArchimedeanBaseChange.exp_s, one_apply, single_apply]
    · rw [Pi.mulSingle_eq_of_ne hl, AutomorphicRepresentationsGL.ArchimedeanBaseChange.exp_s, Matrix.add_apply, single_apply_of_ne _ _ _ _ _ (by
        rintro ⟨e1, e2⟩; simp at e1; exact hl e1.1.symm)]
      simp [one_apply]
abbrev LeviBlockProduct (𝕜 : Type) [RCLike 𝕜] (m : Fin r → ℕ) := ∀ i, GLFin (m i) 𝕜
section tens
variable (W : ∀ i, Submodule ℂ (GLFin (m i) 𝕜 → ℂ)) (ν : ∀ i, GLFin (m i) 𝕜 → ℂ)
def muTw : MultilinearMap ℂ (fun i => W i) (LeviBlockProduct 𝕜 m → ℂ) := MultilinearMap.pi fun l =>
  (MultilinearMap.mkPiAlgebra ℂ (Fin r) ℂ).compLinearMap fun i => ν i (l i) • ((LinearMap.proj (l i)).comp (W i).subtype)
theorem twistedProductMultilinear_apply (ψ : ∀ i, W i) (l : LeviBlockProduct 𝕜 m) : muTw W ν ψ l = ∏ i, ν i (l i) * (ψ i).1 (l i) := by
  simp [muTw]
def tensorToLeviFunction : (⨂[ℂ] i, W i) →ₗ[ℂ] (LeviBlockProduct 𝕜 m → ℂ) := PiTensorProduct.lift (muTw W ν)
def tensorEndMultilinear : MultilinearMap ℂ (fun i => Module.End ℂ (W i)) (Module.End ℂ (⨂[ℂ] i, W i)) :=
  PiTensorProduct.mapMultilinear ℂ (fun i => W i) fun i => W i
theorem tensorEndMultilinear_tprod (a : ∀ i, Module.End ℂ (W i)) (ψ : ∀ i, W i) :
    tensorEndMultilinear W a (PiTensorProduct.tprod ℂ ψ) = PiTensorProduct.tprod ℂ fun i => a i (ψ i) :=
  PiTensorProduct.map_tprod _ _
theorem prod_split (i : Fin r) (f g : Fin r → ℂ) (h : ∀ j, j ≠ i → f j = g j) :
    ∏ j, f j = f i * ∏ j ∈ Finset.univ.erase i, g j := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact congrArg _ (Finset.prod_congr rfl fun j hj => h j (Finset.ne_of_mem_erase hj))
variable {W ν}
theorem der_t (hW : ∀ i, ∀ f ∈ W i, SmoothG f) (hν : ∀ i g h, ν i (g * h) = ν i g * ν i h) (i : Fin r)
    (X : SquareMatrix₇ (m i) 𝕜) (w : ℂ) (hX : ∀ t : ℝ, ν i (matrixExpGL X t) = exp (t * w)) (ψ : ∀ i, W i) (l : LeviBlockProduct 𝕜 m) :
    HasDerivAt (fun t => muTw W ν ψ (l * Pi.mulSingle i (matrixExpGL X t)))
      ((ν i (l i) * lie (.id _) X (ψ i).1 (l i) + w * (ν i (l i) * (ψ i).1 (l i))) *
        ∏ j ∈ Finset.univ.erase i, ν j (l j) * (ψ j).1 (l j)) 0 := by
  have e : ∀ t, muTw W ν ψ (l * Pi.mulSingle i (matrixExpGL X t)) = (ν i (l i) * exp (t * w) * (ψ i).1 (l i * matrixExpGL X t)) *
      ∏ j ∈ Finset.univ.erase i, ν j (l j) * (ψ j).1 (l j) := fun t => by
    rw [twistedProductMultilinear_apply, prod_split i _ _ fun j hj => by rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne hj, mul_one],
      Pi.mul_apply, Pi.mulSingle_eq_same, hν, hX]
  simp only [e]
  refine HasDerivAt.mul_const ?_ _
  refine (((((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const w).cexp).const_mul (ν i (l i))).fun_mul
    (hasDerivAt_lD_of_smoothG (hW i _ (ψ i).2) X (l i))).congr_deriv ?_
  have : AutomorphicRepresentationsGL.Loc.lD X (ψ i).1 (l i) = lie (.id _) X (ψ i).1 (l i) := rfl
  simp [expG_zero, this]; ring
theorem der_lam (hW : ∀ i, ∀ f ∈ W i, SmoothG f) (hν : ∀ i g h, ν i (g * h) = ν i g * ν i h) (i : Fin r)
    (a b : Fin (m i)) (E : Module.End ℂ (W i)) (hE : ∀ f, (E f).1 = elementaryLieDerivative (.id _) a b f.1) (w : ℂ)
    (h1 : ∀ t : ℝ, ν i (matrixExpGL (single a b 1) t) = exp (t * (Module.finrank ℝ 𝕜 * w)))
    (h2 : ∀ t : ℝ, ν i (matrixExpGL (single a b RCLike.I) t) = exp (t * (0 : ℂ))) (l : LeviBlockProduct 𝕜 m) (y : ⨂[ℂ] i, W i) :
    ∃ d1 d2 : ℂ, HasDerivAt (fun t => tensorToLeviFunction W ν y (l * Pi.mulSingle i (matrixExpGL (single a b 1) t))) d1 0 ∧
      HasDerivAt (fun t => tensorToLeviFunction W ν y (l * Pi.mulSingle i (matrixExpGL (single a b RCLike.I) t))) d2 0 ∧
      (d1 - I * d2) / Module.finrank ℝ 𝕜 = tensorToLeviFunction W ν (tensorEndMultilinear W (Pi.mulSingle i E) y) l + w * tensorToLeviFunction W ν y l := by
  have fr : (Module.finrank ℝ 𝕜 : ℂ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c ψ =>
    simp only [map_smul, tensorEndMultilinear_tprod, tensorToLeviFunction, PiTensorProduct.lift.tprod, Pi.smul_apply, smul_eq_mul]
    refine ⟨_, _, (der_t hW hν i _ _ h1 ψ l).const_mul c, (der_t hW hν i _ _ h2 ψ l).const_mul c, ?_⟩
    rw [twistedProductMultilinear_apply, twistedProductMultilinear_apply, prod_split i _ (fun j => ν j (l j) * (ψ j).1 (l j)) fun j hj => by
      rw [Pi.mulSingle_eq_of_ne hj]; rfl, prod_split i (fun j => ν j (l j) * (ψ j).1 (l j)) _ fun j hj => rfl,
      Pi.mulSingle_eq_same, hE, elementaryLieDerivative]
    field_simp
    ring
  | add x y hx hy =>
    obtain ⟨a1, a2, p1, p2, p3⟩ := hx
    obtain ⟨b1, b2, q1, q2, q3⟩ := hy
    simp only [map_add, Pi.add_apply]
    refine ⟨_, _, p1.add q1, p2.add q2, ?_⟩
    linear_combination p3 + q3
theorem ex_t (hW : ∀ i f, SmoothG f → f ∈ W i) (R : ∀ i, Module.End ℂ (W i)) (z : ℂ)
    (hR : ∀ i f, (R i f).1 = capelli (.id _) z f.1) (c : Fin r → ℂ) (Φ : LeviBlockProduct 𝕜 m → ℂ)
    (hΦ : Φ ∈ prods fun i => {φ | SmoothG φ ∧ ∀ g, capelli (.id _) z φ g = c i * φ g}) :
    ∃ y, (∀ l, tensorToLeviFunction W ν y l = (∏ i, ν i (l i)) * Φ l) ∧ tensorEndMultilinear W R y = (∏ i, c i) • y := by
  unfold prods at hΦ
  induction hΦ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨φ, hφ, rfl⟩ := hx
    refine ⟨PiTensorProduct.tprod ℂ fun i => ⟨φ i, hW i _ (hφ i).1⟩, fun l => ?_, ?_⟩
    · rw [tensorToLeviFunction, PiTensorProduct.lift.tprod, twistedProductMultilinear_apply, Finset.prod_mul_distrib]
    · rw [tensorEndMultilinear_tprod, ← MultilinearMap.map_smul_univ]
      congr 1
      funext i
      exact Subtype.ext ((hR i _).trans (funext (hφ i).2))
  | zero => exact ⟨0, by simp, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨x, p, p'⟩ := ha
    obtain ⟨y, q, q'⟩ := hb
    exact ⟨x + y, fun l => by simp only [map_add, Pi.add_apply, p, q, mul_add], by rw [map_add, p', q', smul_add]⟩
  | smul s a _ ha =>
    obtain ⟨x, p, p'⟩ := ha
    exact ⟨s • x, fun l => by simp only [map_smul, Pi.smul_apply, p, smul_eq_mul]; ring,
      by rw [map_smul, p', smul_comm]⟩
end tens
theorem local_cap (Rl : GLFin (∑ i, m i) 𝕜 → LeviBlockProduct 𝕜 m → Prop) (R1 : ∀ q l, HasLeviBlocks q l → Rl q l)
    (Rm : ∀ q q' l l', Rl q l → Rl q' l' → Rl (q * q') (l * l')) (ν : ∀ i, GLFin (m i) 𝕜 → ℂ)
    (hν : ∀ i g h, ν i (g * h) = ν i g * ν i h)
    (hν' : ∀ i a b (s : 𝕜) (t : ℝ), ν i (matrixExpGL (single a b s) t) =
      exp (t * (Module.finrank ℝ 𝕜 * (if a = b then (rho m i : ℂ) else 0) * RCLike.re s)))
    (F : GLFin (∑ i, m i) 𝕜 → ℂ) (hs : SmoothG F) (hN : ∀ q l u g, Rl q l → HasLeviBlocks u 1 → F (q * u * g) = F (q * g))
    (z : ℂ) (c : Fin r → ℂ) (Φ : LeviBlockProduct 𝕜 m → ℂ)
    (hΦ : Φ ∈ prods fun i => {φ | SmoothG φ ∧ ∀ g, capelli (.id _) z φ g = c i * φ g})
    (hF : ∀ q l, Rl q l → F q = (∏ i, ν i (l i)) * Φ l) : capelli (.id _) z F 1 = (∏ i, c i) * F 1 := by
  obtain ⟨W, E, -, hW, hE, hG, hc, -, -⟩ := capCalc 𝕜 (∑ i, m i)
  choose Wi Ei θ hWi hEi hGi hci x1 x2 using fun i => capCalc 𝕜 (m i)
  let P := {p : GLFin (∑ i, m i) 𝕜 × LeviBlockProduct 𝕜 m // Rl p.1 p.2}
  let res : W →ₗ[ℂ] (P → ℂ) := (LinearMap.funLeft ℂ ℂ fun p : P => p.1.1).comp W.subtype
  let lam : (⨂[ℂ] i, Wi i) →ₗ[ℂ] (P → ℂ) := (LinearMap.funLeft ℂ ℂ fun p : P => p.1.2).comp (tensorToLeviFunction Wi ν)
  let S : Submodule ℂ W :=
    { carrier := {x | ∀ q l u g, Rl q l → HasLeviBlocks u 1 → x.1 (q * u * g) = x.1 (q * g)}
      add_mem' := fun {x y} hx hy q l u g a b => by
        simp only [Submodule.coe_add, Pi.add_apply, hx q l u g a b, hy q l u g a b]
      zero_mem' := fun q l u g a b => rfl
      smul_mem' := fun s x hx q l u g a b => by
        simp only [Submodule.coe_smul, Pi.smul_apply, hx q l u g a b] }
  obtain ⟨y, hy, hy'⟩ := ex_t (ν := ν) (fun i f h => (hWi i f).2 h) (fun i => capelliReversedDet (Ei i) z) z
    (fun i f => by rw [← (capAlg _ _ _ z (hGi i)).1, hci]) c Φ hΦ
  let x : W := ⟨F, (hW F).2 hs⟩
  have e0 : res x = lam y := funext fun p => (hF _ _ p.2).trans (hy _).symm
  have key := restrict_reversedDet_eq_prod_blocks res S E Ei lam (tensorEndMultilinear Wi) (fun a b x hx q l u g h h' => by
      have : ∀ g', x.1 (q * u * g * g') = x.1 (q * g * g') := fun g' => by
        rw [mul_assoc (q * u), hx q l u _ h h', mul_assoc]
      simp only [hE, elementaryLieDerivative, lie, this])
    (fun a b h x hx => funext fun p => by
      have : ∀ s : 𝕜, lie (.id _) (single a b s) x.1 p.1.1 = 0 := fun s => by
        have e : ∀ t : ℝ, x.1 (p.1.1 * matrixExpGL (single a b s) t) = x.1 p.1.1 := fun t => by
          simpa using hx _ _ _ 1 p.2 (lev_N h s t)
        show deriv (fun t => x.1 (p.1.1 * matrixExpGL (single a b s) t)) 0 = 0
        simp [e]
      show (E a b x).1 p.1.1 = 0
      rw [hE, elementaryLieDerivative, this, this]; simp)
    PiTensorProduct.map_one PiTensorProduct.map_mul
    (fun i a b x hx y e => funext fun p => by
      obtain ⟨d1, d2, p1, p2, p3⟩ := der_lam (ν := ν) (fun i f h => (hWi i f).1 h) hν i a b (Ei i a b) (hEi i a b)
        (if a = b then (rho m i : ℂ) else 0) (fun t => by rw [hν']; simp) (fun t => by rw [hν']; simp) p.1.2 y
      have : ∀ s : 𝕜, lie (.id _) (single (blockSigmaEquiv m ⟨i, a⟩) (blockSigmaEquiv m ⟨i, b⟩) s) x.1 p.1.1 =
          deriv (fun t => tensorToLeviFunction Wi ν y (p.1.2 * Pi.mulSingle i (matrixExpGL (single a b s) t))) 0 := fun s => by
        show deriv (fun t => x.1 (p.1.1 * matrixExpGL _ t)) 0 = _
        congr 1
        funext t
        exact congrFun e ⟨(_, _), Rm _ _ _ _ p.2 (R1 _ _ (lev_L i a b s t))⟩
      show (E _ _ x).1 p.1.1 = _
      rw [hE, elementaryLieDerivative, this, this, p1.deriv, p2.deriv, p3]
      rfl) z x hN y e0
  rw [hy', map_smul, ← e0, ← (capAlg _ _ _ z hG).1] at key
  have := congrFun key ⟨(1, 1), R1 _ _ lev_one⟩
  rw [← hc z x]
  exact this
end IsobaricSumTheory.InducedCapelliEigenvalue
end
end
section
open NumberField Matrix Complex
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace IsobaricSumTheory.InducedInfinitesimalCharacter
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.Loc (expG_val smoothG_rightTranslate)
open RamanujanSelberg (GK GLFin SquareMatrix₇ capelli SmoothAt InfAt cj)
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent InIndI)
open SymplecticTransfer (rt)
open IsobaricSumTheory.InducedCapelliEigenvalue IsobaricSumTheory.CapC1 IsobaricSumTheory.CapC2
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} {m : Fin r → ℕ} {𝕜 : Type} [RCLike 𝕜]
theorem det_d (a : Fin n) (c : 𝕜) (t : ℝ) : (matrixExpGL (single a a c) t).val.det = NormedSpace.exp ((t : 𝕜) * c) := by
  rw [expG_val, smul_single, ← diagonal_single, Matrix.exp_diagonal, det_diagonal, Finset.prod_eq_single a
    (fun b _ e => by simp [Pi.coe_exp, e]) (by simp), Pi.coe_exp, Pi.single_eq_same, smul_eq_mul]
theorem det_nrm (hx : ∀ z : 𝕜, ‖NormedSpace.exp z‖ = Real.exp (RCLike.re z)) (a b : Fin n) (c : 𝕜) (t : ℝ) :
    ‖(matrixExpGL (single a b c) t).val.det‖ = Real.exp (t * if a = b then RCLike.re c else 0) := by
  by_cases q : a = b
  · subst q; simp [det_d, hx]
  · have : (matrixExpGL (single a b c) t).val.det = 1 := by
      rw [AutomorphicRepresentationsGL.ArchimedeanBaseChange.exp_s, if_neg q]; exact det_transvection_of_ne a b q _
    simp [this, q]
theorem nrm_R (z : ℝ) : ‖NormedSpace.exp z‖ = Real.exp (RCLike.re z) := by
  rw [← Real.exp_eq_exp_ℝ]; simp
theorem nrm_C (z : ℂ) : ‖NormedSpace.exp z‖ = Real.exp (RCLike.re z) := by
  rw [← Complex.exp_eq_exp_ℂ, Complex.norm_exp]; rfl
theorem ab_fin (h : RankinSelbergTheory.ArchimedeanGL₃ K n) : abI (adelicDet ((h, 1) : GK K n)) =
    (∏ w, |(h.1 w).val.det|) * ∏ w, ‖(h.2 w).val.det‖ ^ 2 := by
  have : ∀ v, ‖ev v (adelicDet ((h, 1) : GK K n)).2.val‖ = 1 := fun v => by simp [adelicDet]
  simp only [abI, this, finprod_one, mul_one]
  rfl
theorem ab_R (w : RP K) (h : GLFin n ℝ) : abI (adelicDet (jR w h : GK K n)) = ‖h.val.det‖ ^ Module.finrank ℝ ℝ := by
  show abI (adelicDet ((((Pi.mulSingle w h, 1) : RankinSelbergTheory.ArchimedeanGL₃ K n), 1) : GK K n)) = _
  rw [ab_fin, Real.norm_eq_abs, Finset.prod_eq_single w (fun v _ e => by simp [Pi.mulSingle_eq_of_ne e]) (by simp)]
  simp
theorem ab_C (w : CP K) (h : GLFin n ℂ) : abI (adelicDet (jC w h : GK K n)) = ‖h.val.det‖ ^ Module.finrank ℝ ℂ := by
  show abI (adelicDet ((((1, Pi.mulSingle w h) : RankinSelbergTheory.ArchimedeanGL₃ K n), 1) : GK K n)) = _
  rw [ab_fin, Finset.prod_eq_single w (fun v _ e => by simp [Pi.mulSingle_eq_of_ne e]) (by simp)]
  simp
theorem ab_J (w : CP K) (h : GLFin n ℂ) :
    abI (adelicDet ((jC w).comp (cj n) h : GK K n)) = ‖h.val.det‖ ^ Module.finrank ℝ ℂ := by
  rw [MonoidHom.comp_apply, ab_C]
  have : (cj n h).val = (starRingEnd ℂ).mapMatrix h.val := rfl
  rw [this, ← RingHom.map_det, RCLike.norm_conj]
theorem levi_mulSingle {ι A : Type} {_ : DecidableEq ι} [CommRing A] (w v : ι) {q : GL (Fin (∑ i, m i)) A} {l : ∀ i, GL (Fin (m i)) A} (h : HasLeviBlocks q l) :
    HasLeviBlocks (Pi.mulSingle (M := fun _ : ι => GL (Fin (∑ i, m i)) A) w q v)
      fun i => Pi.mulSingle (M := fun _ : ι => GL (Fin (m i)) A) w (l i) v := by
  by_cases e : v = w
  · subst e; simpa using h
  · simp only [Pi.mulSingle_eq_of_ne e]; exact lev_one
theorem lev_R (w : RP K) (q : GLFin (∑ i, m i) ℝ) (l) (h : HasLeviBlocks q l) : HasAdelicLeviComponent (jR w q) fun i => jR w (l i) :=
  ⟨fun v => levi_mulSingle w v h, fun v => lev_one, lev_one⟩
theorem lev_C (w : CP K) (q : GLFin (∑ i, m i) ℂ) (l) (h : HasLeviBlocks q l) : HasAdelicLeviComponent (jC w q) fun i => jC w (l i) :=
  ⟨fun v => lev_one, fun v => levi_mulSingle w v h, lev_one⟩
theorem lev_J (w : CP K) (q : GLFin (∑ i, m i) ℂ) (l) (h : HasLeviBlocks q l) :
    HasAdelicLeviComponent ((jC w).comp (cj _) q) fun i => (jC w).comp (cj _) (l i) := by
  refine lev_C w (cj _ q) (fun i => cj _ (l i)) ⟨fun a b e => ?_, fun i a b => ?_⟩
  · show starRingEnd ℂ (q.val a b) = 0
    rw [h.1 e, map_zero]
  · show starRingEnd ℂ (q.val _ _) = starRingEnd ℂ _
    rw [h.2]
theorem zero_fin (π : Cusp K (Fin n)) : (0 : GK K n → ℂ) ∈ π.fin := by
  refine ⟨π.1.zero_mem, ?_⟩
  have : Submodule.span ℂ ((fun k => rt k (0 : GK K n → ℂ)) '' (StandardMaximalCompactAdelic K n : Set (GK K n))) = ⊥ :=
    Submodule.span_eq_bot.2 (by rintro _ ⟨k, -, rfl⟩; rfl)
  unfold IsRightTranslationFinite
  rw [this]
  infer_instance
theorem prods_comp {H H' : Fin r → Type} (S : ∀ i, Set (H i → ℂ)) (S' : ∀ i, Set (H' i → ℂ)) (e : ∀ i, H' i → H i)
    (h : ∀ i, ∀ φ ∈ S i, φ ∘ e i ∈ S' i) : ∀ Φ ∈ prods S, (fun l => Φ fun i => e i (l i)) ∈ prods S' := by
  intro Φ hΦ
  unfold prods at hΦ
  induction hΦ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨φ, hφ, rfl⟩ := hx
    exact Submodule.subset_span ⟨fun i => φ i ∘ e i, fun i => h i _ (hφ i), rfl⟩
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul c a _ ha => exact Submodule.smul_mem _ c ha
theorem core (j : ∀ n, GLFin n 𝕜 →* GK K n) (hx : ∀ z : 𝕜, ‖NormedSpace.exp z‖ = Real.exp (RCLike.re z))
    (hab : ∀ n h, abI (adelicDet (j n h)) = ‖h.val.det‖ ^ Module.finrank ℝ 𝕜)
    (hlev : ∀ (q : GLFin (∑ i, m i) 𝕜) l, HasLeviBlocks q l → HasAdelicLeviComponent (j _ q) fun i => j _ (l i))
    (hdec : ∀ x : GK K (∑ i, m i), ∃ h x', x = j _ h * x' ∧ ∀ y, j _ y * x' = x' * j _ y)
    (hmul : ∀ (p p' : GK K (∑ i, m i)) y y', HasAdelicLeviComponent p y → HasAdelicLeviComponent p' y' → HasAdelicLeviComponent (p * p') (y * y'))
    (hiw : ∀ g : GK K (∑ i, m i), ∃ p y, ∃ k ∈ StandardMaximalCompactAdelic K _, HasAdelicLeviComponent p y ∧ g = p * k)
    (π : ∀ i, Cusp K (Fin (m i))) (a : Fin r → Multiset ℂ) (ha : ∀ i, ∀ φ ∈ (π i).fin, InfAt (j _) φ (a i))
    (f : Fa K (∑ i, m i)) (hf : InIndI π f) (hs : ∀ g, SmoothG fun x => f (g * j _ x)) : InfAt (j _) f (∑ i, a i) := by
  refine ⟨?_, hs, fun u g => ?_⟩
  · rw [Multiset.card_sum]
    exact Finset.sum_congr rfl fun i _ => (ha i 0 (zero_fin _)).1
  obtain ⟨p, y, k, hk, hp, rfl⟩ := hiw g
  obtain ⟨h, x, rfl, hc⟩ := hdec k
  have s1 : ∀ g, SmoothG fun z => rt x f (g * j _ z) := fun g => by
    simpa only [rt, mul_assoc, hc] using hs (g * x)
  have e1 : capelli (j _) u f (p * (j _ h * x)) = capelli (.id _) u (fun z => f (p * j _ z * (j _ h * x))) 1 := by
    have b := congrFun (cap_near (j _) h u (rt x f) s1) p
    rw [cap_far (j _) x hc] at b
    have c := cap_res (j _) u (rt (j _ h) (rt x f)) p 1
    rw [map_one, mul_one, b] at c
    simpa only [rt, mul_assoc] using c.symm
  obtain ⟨Φ, hΦ, hF⟩ := hf.2 _ hk
  have e2 : ((∑ i, a i).map (u + ·)).prod = ∏ i, ((a i).map (u + ·)).prod := by
    rw [← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.prod_sum]
  let C : ℂ := ∏ i, ((abI (adelicDet (y i)) ^ rho m i : ℝ) : ℂ)
  have key := local_cap (fun q l => HasAdelicLeviComponent (j _ q) fun i => j _ (l i)) hlev
    (fun q q' l l' b b' => by simpa only [map_mul, Pi.mul_apply, Pi.mul_def] using hmul _ _ _ _ b b')
    (fun i g => ((abI (adelicDet (j _ g)) ^ rho m i : ℝ) : ℂ))
    (fun i g g' => by
      rw [map_mul, adelicDet_mul, ideleNorm_mul₃, Real.mul_rpow (ideleNorm_pos₂ _).le (ideleNorm_pos₂ _).le, ofReal_mul])
    (fun i a b s t => by
      rw [hab, det_nrm hx, ← Real.exp_nat_mul, ← Real.exp_mul, ofReal_exp]
      congr 1
      split_ifs <;> push_cast <;> ring)
    (fun z => f (p * j _ z * (j _ h * x)))
    (by
      have := smoothG_rightTranslate (s1 p) h
      refine (congrArg SmoothG ?_).mp this
      funext z
      simp only [rt, map_mul, mul_assoc])
    (fun q l v g b b' => by
      obtain ⟨p', y', k', hk', hp', e⟩ := hiw (j _ g * (j _ h * x))
      obtain ⟨Φ', -, hF'⟩ := hf.2 _ hk'
      have n1 := hF' _ _ (hmul _ _ _ _ (hmul _ _ _ _ (hmul _ _ _ _ hp b) (hlev _ _ b')) hp')
      have n2 := hF' _ _ (hmul _ _ _ _ (hmul _ _ _ _ hp b) hp')
      have o : (fun i => j (m i) ((1 : LeviBlockProduct 𝕜 m) i)) = 1 := funext fun i => map_one _
      rw [o, mul_one, ← n2] at n1
      simpa only [map_mul, mul_assoc, e] using n1)
    u (fun i => ((a i).map (u + ·)).prod) (C • fun l => Φ fun i => y i * j _ (l i))
    (Submodule.smul_mem _ _ (prods_comp _ _ (fun i z => y i * j _ z) (fun i φ hφ => by
      exact ⟨(ha i φ hφ).2.1 (y i), fun g => (cap_res (j _) u φ (y i) g).trans ((ha i φ hφ).2.2 u _)⟩) Φ hΦ))
    (fun q l b => by
      rw [hF _ _ (hmul _ _ _ _ hp b)]
      simp only [Pi.mul_apply, adelicDet_mul, ideleNorm_mul₃, Real.mul_rpow (ideleNorm_pos₂ _).le (ideleNorm_pos₂ _).le, Finset.prod_mul_distrib,
        ofReal_mul, ofReal_prod, Pi.smul_apply, smul_eq_mul, C, Pi.mul_def]
      ring)
  rw [e1, key, e2, map_one, mul_one]
end IsobaricSumTheory.InducedInfinitesimalCharacter
open IsobaricSumTheory.InducedInfinitesimalCharacter IsobaricSumTheory.CapC2 AutomorphicRepresentationsGL in
theorem IsobaricSumTheory.induced_infinitesimal_character_of_basics : IsobaricSumTheory.InducedInfCharacterOfBasics := by
  intro hB hL _ _ _ K _ _ r m π hm f hf τ
  obtain ⟨-, -, -, -, hmul, -, -, -, hiw, -⟩ := hL hB K r m hm
  have h0 := fun i φ hφ => RamanujanSelberg.fin_inf K (m i) (π i) φ hφ τ
  unfold RamanujanSelberg.HasInfCharProductModel at h0 ⊢
  split_ifs at h0 ⊢ with h1 h2
  · exact core (fun n => jR ⟨_, h1⟩) nrm_R (fun n => ab_R _) (lev_R _) (exists_realPlace_mul_commuting _) hmul hiw π _ h0 f hf (smoothG_real_place hf.1.sm _)
  · exact core (fun n => jC _) nrm_C (fun n => ab_C _) (lev_C _) (exists_complexPlace_mul_commuting _) hmul hiw π _ h0 f hf (smoothG_complex_place hf.1.sm _)
  · exact core (fun n => (jC _).comp (RamanujanSelberg.cj n)) nrm_C (fun n => ab_J _) (lev_J _) (exists_conjComplexPlace_mul_commuting _) hmul hiw π _ h0 f hf
      (smoothG_complex_place_conj hf.1.sm _)
end
end
section
namespace IsobaricSumTheory
theorem transfers_of_isobaric_automorphy : TransfersOfIsobaricAutomorphy := by
  intro hI hC F _ _ _
  obtain ⟨c2, -, c4, -, cK⟩ := hC F
  refine ⟨?_, ?_, ?_⟩
  · intro f f'
    obtain ⟨S, hr, hs, ht⟩ := c2 f f'
    obtain ⟨P, hP⟩ := hI F S
    exact ⟨S, P, hr, hP, fun v a a' h h' => hP.2.1 v _ (hs v a a' h h'),
      fun h => ⟨(ht h).1, fun τ l l' i i' => hP.2.2 τ _ ((ht h).2 τ l l' i i')⟩⟩
  · intro f hn k
    obtain ⟨S, hr, hu, hs, hi⟩ := c4 f hn k
    obtain ⟨P, hP⟩ := hI F S
    exact ⟨S, P, hr, hu, hP, fun v α β h => hP.2.1 v _ (hs v α β h),
      fun τ s t h => hP.2.2 τ _ (hi τ s t h)⟩
  · intro K _ _ _ h
    obtain ⟨c1, c6⟩ := (cK K).2 h
    refine ⟨?_, ?_⟩
    · intro f
      obtain ⟨S, hr, hu, hs, hi⟩ := c1 f
      obtain ⟨P, hP⟩ := hI F S
      exact ⟨S, P, hr, hu, hP, fun v b h => hP.2.1 v _ (hs v b h),
        fun τ l h => hP.2.2 τ _ (hi τ l h)⟩
    · intro f
      obtain ⟨S, hr, hu, hs, hi⟩ := c6 f
      obtain ⟨P, hP⟩ := hI K S
      exact ⟨S, P, hr, hu, hP, fun w a h => hP.2.1 w _ (hs w a h),
        fun τ l h => hP.2.2 τ _ (hi τ l h)⟩
end IsobaricSumTheory
end
section
namespace IsobaricSumTheory
theorem inducedInfinitesimalCharacter_all : InducedInfinitesimalCharacter := induced_infinitesimal_character_of_basics bas_main lev_main big_main smoothKFinite_statement_holds inducedModule_holds
theorem langlands : AutomorphicRepresentation.Langlands := AutomorphicRepComparison.langlands a2I
theorem infConst : InfConst := infinitesimal_character_holds AutomorphicRepComparison.e0 AutomorphicRepComparison.e1 AutomorphicRepComparison.e2 AutomorphicRepComparison.e3 AutomorphicRepComparison.dnR AutomorphicRepComparison.ofR smoothKFinite_statement_holds inducedInfinitesimalCharacter_all
theorem isobAut : IsobaricSumAutomorphic := cuspidal_twists_holds AutomorphicRepComparison.e0 AutomorphicRepComparison.e2 AutomorphicRepComparison.upR AutomorphicRepComparison.ofR langlands infConst
theorem transfersOf (h : RamanujanSelberg.TotallyRealFunctorialityTheorem) : TransfersAut := transfers_of_isobaric_automorphy isobAut h
end IsobaricSumTheory
end
section
namespace IsobaricSumTheory
theorem transfersAut (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TransfersAut := transfersOf (ModusPonensForm.ConditionalMainTheorem.main hG)
end IsobaricSumTheory
end
