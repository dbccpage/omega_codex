import Gln.ArtinConjecture.AllFields.EveryField.Operators.Cube
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.KuhnCube
noncomputable section
open scoped Classical
open MeasureTheory Filter Topology Function
namespace ArtinAllFields.EF.Op.StraightCycle
open ArtinSoluble.Z.K Kron
variable {X D L V V' Y : Type} [Fintype X] [Fintype D] [Fintype L]

def side (v w : Set X → V) (x : X) (f : Set X → Set X) (T : Set X) : V := if x ∈ T then w (f T) else v (f T)

def Closed {M : Type} [AddCommGroup M] (K : (Set X → V) → M) : Prop :=
  ∀ v w, K w - K v = ∑ x, (K (side v w x (insert x)) - K (side v w x (· \ {x})))

theorem closed_cube {M : Type} [AddCommGroup M] {c : List V → M} (hc : ∀ s, cob c s = 0) : Closed (cube (D := X) c) := fun v w => by
  unfold cube
  generalize Fintype.equivFin X = e
  have h := kuhn_cob c fun T => if 0 ∈ T then w {x | (e x).succ ∈ T} else v {x | (e x).succ ∈ T}
  rw [kuhn_eq_zero fun s _ _ => hc s, Fin.sum_univ_succ, eq_comm, add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib, ← e.sum_comp] at h
  refine Eq.trans (by simp) (h.trans (Finset.sum_congr rfl fun x _ => ?_))
  rw [← neg_smul, show -(-1 : ℤ) ^ (e x).succ.1 = (e x).cycleRange.sign by simp [pow_succ], smul_sub, ← kuhn_perm, ← kuhn_perm]
  have a (j : Fin _) : Equiv.swap 0 (e x).succ j.succ = 0 ↔ j = e x := by simp [Equiv.swap_apply_eq_iff]
  have b (j : Fin _) (y) : Equiv.swap 0 (e x).succ j.succ = (e y).succ ↔ y ≠ x ∧ j = e y := by
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_def]; by_cases h : y = x <;> simp [h]
  simp only [Finset.image_image, comp_def, Fin.succAbove_cycleRange, Finset.mem_insert, Finset.mem_image, a, b, side]
  congr 2 <;> funext T <;> by_cases h : e x ∈ T <;> simp [(Fin.succ_ne_zero _).symm, h] <;> congr 1 <;> ext y <;> by_cases k : y = x <;> simp [k, h]

variable [DecidableEq X] [DecidableEq D] [DecidableEq L]

abbrev Ord (X : Type) [Fintype X] : Type := X ≃ Fin (Fintype.card X)

def flags (a : (X → V) → ℂ) (v : Set X → V) : ℂ := ∑ π : Ord X, a fun x => v {y | π y < π x}

def Alt (a : (X → V) → ℂ) : Prop := ∀ H (π : Equiv.Perm X), a (H ∘ π) = π.sign • a H

theorem cube_eq (c : List V → ℂ) (v : Set X → V) : cube c v =
    ∑ π : Ord X, Equiv.Perm.sign (π.trans (Fintype.equivFin X).symm) • c (.ofFn fun i : Fin (Fintype.card X + 1) => v {x | (π x).1 < i}) := by
  rw [cube, kuhn_eq]
  refine Fintype.sum_equiv ((Fintype.equivFin X).symm.equivCongr (.refl _)) _ _ fun π => ?_
  rw [Units.smul_def, ← Equiv.Perm.sign_permCongr (Fintype.equivFin X).symm]
  exact congrArg₂ _ rfl (by simp [-List.ofFn_succ])

theorem cube_flags {a : (X → V') → ℂ} (ha : Alt a) (e : Ord X) {c : List V → ℂ} {v : Set X → V} (v' : Set X → V')
    (h : ∀ T : ℕ → Set X, T (Fintype.card X) = .univ → c (.ofFn fun i : Fin (Fintype.card X + 1) => v (T i)) = a fun x => v' (T (e x))) :
    cube c v = Equiv.Perm.sign (e.trans (Fintype.equivFin X).symm) • flags a v' := by
  rw [cube_eq, flags, Finset.smul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [h (fun i => {x | (π x).1 < i}) (by simp),
    show e.trans (Fintype.equivFin X).symm = (π.trans (Fintype.equivFin X).symm * e.trans π.symm : Equiv.Perm X) by ext; simp, map_mul, mul_smul, ← ha _ (e.trans _)]
  simp [comp_def]

theorem closed_flags {a : (D ⊕ L → Y × Set L) → ℂ} (ha : Alt a) (top : ∀ H x, (H x).2 = .univ → a H = 0) (deg : ∀ H i, (∀ x, i ∈ (H x).2) → a H = 0)
    (cl : ∀ H : Fin (Fintype.card (D ⊕ L) + 1) → Y × Set L, Monotone (fun i => (H i).2) → (∀ i, (H i).2 ≠ .univ) →
      ∑ i : Fin _, (-1) ^ i.1 * a (fun x => H (i.succAbove (Fintype.equivFin _ x))) = 0) :
    Closed fun v : Set D → Y => flags a fun T => (v (.inl ⁻¹' T), .inr ⁻¹' T) := fun v w => by
  obtain ⟨c, c0, hc⟩ : ∃ c : List (Y × Set L) → ℂ, (∀ s, cob c s = 0) ∧ ∀ H : Fin (Fintype.card (D ⊕ L) + 1) → Y × Set L, c (.ofFn H) =
      (-1) ^ Fintype.card (D ⊕ L) * ∑ i : Fin _, (-1) ^ i.1 * a (fun x => H (i.succAbove (Fintype.equivFin _ x))) := by
    generalize Fintype.equivFin (D ⊕ L) = e
    generalize Fintype.card (D ⊕ L) = n at e
    exact ⟨fun s => (-1) ^ n * cob (fun t => a fun x => t.getD (e x) (v ∅, ∅)) s, by simp [cob_mul], fun H => by simp [-List.ofFn_succ, cob_ofFn]⟩
  have k (v : Set D → Y) := cube_flags ha (Fintype.equivFin _) (c := c) (v := fun T => (v (.inl ⁻¹' T), .inr ⁻¹' T)) (fun T => (v (.inl ⁻¹' T), .inr ⁻¹' T)) fun T hT => by
    rw [hc, Fintype.sum_eq_single (Fin.last _), ← mul_assoc, Fin.val_last, ← mul_pow]; · simp
    intro i hi
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi.symm
    rw [top _ ((Fintype.equivFin _).symm j), mul_zero]
    rw [Equiv.apply_symm_apply, hj, Fin.val_last, hT]; rfl
  simp only [Equiv.self_trans_symm, Equiv.Perm.sign_refl, one_smul] at k
  simp only [← k]
  rw [closed_cube c0, Fintype.sum_sum_type, Fintype.sum_eq_zero (α := L), add_zero]
  · refine Finset.sum_congr rfl fun d _ => ?_
    congr 2 <;> funext T <;> by_cases h : .inl d ∈ T <;> simp only [side, Set.mem_preimage, h, if_true, if_false] <;>
      refine Prod.ext (congrArg (_ : Set D → Y) ?_) ?_ <;> ext <;> simp
  intro i
  rw [cube_eq, cube_eq, Fintype.sum_eq_zero, Fintype.sum_eq_zero, sub_zero] <;> intro π
  · rw [hc]
    refine smul_eq_zero_of_right _ (mul_eq_zero_of_right _ (cl (fun j => side _ _ (Sum.inr i) (· \ {Sum.inr i}) {x | (π x).1 < j})
      (fun j j' h l => ?_) fun j => (Set.ne_univ_iff_exists_notMem _).2 ⟨i, ?_⟩)) <;> simp only [side, apply_ite Prod.snd, ite_self]
    exacts [And.imp_left fun k => Nat.lt_of_lt_of_le k h, fun h => h.2 rfl]
  · rw [hc, Fintype.sum_eq_zero, mul_zero, smul_zero]
    exact fun j => mul_eq_zero_of_right _ (deg _ i (by simp [side, apply_ite Prod.snd]))

theorem integral_shift {f : (D → ℝ) → ℂ} (h : ∀ d, Periodic f (Pi.single d 1)) (a : D → ℝ) : ∫ τ in Set.Icc 0 1, f (τ + a) = ∫ τ in Set.Icc 0 1, f τ := by
  have F := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ D) volume
  have : Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ D))).toAddSubgroup := inferInstanceAs (Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ D))))
  have e : ZSpan.fundamentalDomain (Pi.basisFun ℝ D) =ᵐ[volume] Set.Icc (0 : D → ℝ) 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun]; exact Measure.univ_pi_Ico_ae_eq_Icc
  rw [← setIntegral_congr_set e, ← setIntegral_congr_set e, F.setIntegral_eq (F.vadd_of_comm a) (f := f)]
  · simp only [add_comm _ a]
    exact ((measurePreserving_add_left volume a).setIntegral_image_emb (measurableEmbedding_addLeft a) f _).symm
  exact fun g x => (congrArg f (add_comm _ _)).trans (Submodule.span_induction (p := fun g _ => Periodic f g) (Set.forall_mem_range.2 fun d => Pi.basisFun_apply ℝ D d ▸ h d)
    (periodic_with_period_zero f) (fun _ _ _ _ => .add_period) (fun n _ _ h => h.zsmul n) g.2 x)

theorem indicator_insert (T : Set D) (d : D) (h : D → ℝ) : (insert d T).indicator h = (T \ {d}).indicator h + Pi.single d (h d) := by
  ext x; by_cases e : x = d <;> simp [Set.indicator_apply, e]

theorem Closed.density {K : (Set D → D → ℝ) → ℂ} (cl : Closed K) (per : ∀ v d, K (fun T => v T + Pi.single d 1) = K v)
    (ct : ∀ v : Set D → D → ℝ, Continuous fun τ => K (τ + v ·)) {M : (D → ℝ) → (D → ℝ) → ℂ} (cM : Continuous (uncurry M))
    (hM : ∀ h τ : D → ℝ, K (τ + ·.indicator h) = (∏ d, (h d : ℂ)) * M h τ) : ∫ τ in Set.Icc 0 1, K (τ + ·.indicator 1) = ∫ τ in Set.Icc 0 1, M 0 τ := by
  let A (v : Set D → D → ℝ) := ∫ τ in Set.Icc 0 1, K (τ + v ·)
  have sh (v w a) (h : ∀ T, w T = v T + a) : A w = A v := by
    refine Eq.trans ?_ (integral_shift (fun d τ => ?_) a)
    · simp only [A, h, add_assoc, add_comm a]
    · simp only [add_right_comm τ (Pi.single d 1), per]
  have it (v) := (ct v).integrableOn_Icc (a := 0) (b := 1) (μ := volume)
  have cA : Closed A := fun v w => by
    simp only [A, ← integral_sub (it _) (it _)]
    rw [← integral_finsetSum]; swap; · exact fun _ _ => (it _).sub (it _)
    refine congrArg _ (funext fun τ => (cl _ _).trans ?_)
    unfold side; simp only [add_ite]
  have hA (h) : A (·.indicator h) = (∏ d, (h d : ℂ)) * ∫ τ in Set.Icc 0 1, M h τ := by simp only [A, hM, integral_const_mul]
  have ad (h d a b) : A (·.indicator (update h d (a + b))) = A (·.indicator (update h d a)) + A (·.indicator (update h d b)) := by
    rw [← sub_eq_iff_eq_add', cA, Fintype.sum_eq_single d, sh (·.indicator (update h d b)) (side _ _ _ _) (Pi.single d a),
      sh (·.indicator (update h d 0)) (side _ _ _ _) 0, hA (update h d 0), Finset.prod_eq_zero (Finset.mem_univ d) (by simp), zero_mul, sub_zero]
    iterate 2 intro T; ext x; by_cases e : x = d <;> by_cases k : d ∈ T <;> simp [side, Set.indicator_apply, e, k, add_comm]
    exact fun x e => sub_eq_zero.2 (sh _ _ (Pi.single x (h x)) fun T => by simp only [side, indicator_insert, update_of_ne e, ite_add])
  let B : MultilinearMap ℕ (fun _ : D => ℝ) ℂ := .mk' (fun h => A (·.indicator h)) ad fun h d => map_nsmul (AddMonoidHom.mk' (fun a => A (·.indicator (update h d a))) (ad h d))
  refine tendsto_nhds_unique (tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn => ?_)
    (((continuous_parametric_integral_of_continuous cM isCompact_Icc).tendsto 0).comp (tendsto_pi_nhds.2 fun _ => tendsto_inv_atTop_nhds_zero_nat))
  have n0 : n ≠ 0 := by omega
  change _ = A _
  simpa [B, hA, n0, Pi.one_def] using (B.map_smul_univ (fun _ => n) fun _ => (n : ℝ)⁻¹).symm

end ArtinAllFields.EF.Op.StraightCycle
