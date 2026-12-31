import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.BigCell
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.Shapiro
noncomputable section
open scoped Classical Pointwise TensorProduct
open Matrix Function Topology Filter
namespace ArtinAllFields.Cx
open Ch Lc Blk
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] {X : Side p K} {S : Set (Pl K)}
  {b : Bool} {π : Submodule R (GA K n → W)} {χ : (Af K)ˣ →* Rˣ} {𝓘 : Types}

namespace End
open EndAndLeviPositions (lo lo_succ lo_of_subset lo_ext pos_subset spec_iff sl)
open ArtinSoluble.Z.K.Ad (ev_idem ev_ext)
variable {F : CoordSubspace K (n + 1)} {a a' : GA K (n + 1)} {v : Pl K}

theorem pos_local (e : evG v a = evG v a') : X.pos F a v = X.pos F a' v := by rw [Side.pos, Side.pos, ← val_evalGL, e, val_evalGL]

theorem lo_end {I : Finset ℕ} (le : I ⊆ .range (n + 1)) (c : I.card = (endType n b).card) (i) :
    if b then lo I i ≤ lo (endType n b) i else lo (endType n b) i ≤ lo I i := by
  have l (I : Finset ℕ) : lo I i ≤ I.card := Finset.card_le_card Finset.inter_subset_left
  cases b
  · by_cases h : n < i
    · exact (l _).trans (c.symm.trans (lo_of_subset le h).symm).le
    · simp [lo, endType, h]
  · have := lo_le I 0 i
    have := (l I).trans c.le
    simp_all [lo, endType]

theorem evalGL_nu (w : Fin n → Af K) : evG v (nu S b w) = if v ∈ S then evG v (rad false (sg K b • w)) else evG v (rad b w) := evalGL_mix ..

theorem nat_rad_eq (lev : IsLev p S) (w : Fin n → Af K) :
    X.nat (rad b w) = nu S b (idem (X.cellPlaces S b) • w) * part S (rad true (-sg K b • idem (X.cellPlaces S b)ᶜ • w)) := ga_ext fun v => by
  have le : v ∈ X.P → v ∈ S := fun h => lev.wild (X.nonempty.2.le h)
  rw [nat_rad]
  cases b <;> by_cases h : v ∈ X.P <;> by_cases k : v ∈ S <;> simp [evalGL_nu, sg, rad_neg, ← part_rad, -evalGL_rad, Side.cellPlaces, h, k] at le ⊢

theorem cell_eq (lev : IsLev p S) {w} (h : w ∈ supportedOnPlaces (Fin n) (X.cellPlaces S b)) (m) : X.cell b w m = nu S b w * levi m := by
  obtain ⟨w, rfl⟩ := h
  simp [Side.cell, nat_rad_eq lev, smul_smul, idem_mul]

theorem nu_idem (T : Set (Pl K)) (w : Fin n → Af K) : nu S b (idem T • w) = part T (nu S b w) := by
  simp only [nu, smul_comm (sg K b) (idem T), ← part_rad, mix_eq, map_mul, part_part, Set.inter_comm]

theorem mem_cellPlaces (lev : IsLev p S) : v ∈ X.cellPlaces S b ↔ (v ∈ S → (v ∈ X.P ↔ b)) := by
  have le : v ∈ X.P → v ∈ S := fun h => lev.wild (X.nonempty.2.le h)
  cases b <;> simp [Side.cellPlaces] <;> tauto

variable [Algebra ℤ_[p] R] (h : X.IsStep S π χ 𝓘)
include h

theorem apply_cell {f} (hf : f ∈ coef S (cong p K _) (X.ind S π χ)) (w m) : f (X.cell b w m) = f (nu S b (idem (X.cellPlaces S b) • w) * levi m) := by
  obtain ⟨z, e⟩ := conj_rad (b := true) m (-sg K b • idem (X.cellPlaces S b)ᶜ • w)
  rw [← (ind_iff.1 hf.1 (nu S b _ * _)).1 z, e, Side.cell, nat_rad_eq h.lev]
  exact congrArg f (part_ext S (by simp [part_part, mul_assoc]) (by simp [part_part]))

theorem allows_or_std (st : IsStd S (X.pos F a) (endType n b)) (e : ∀ v ∈ S, ¬ (v ∈ X.P ↔ b) → evG v a' = evG v a) :
    X.Allows (X.allow S (step n 𝓘 ∅)) F a' ∨ IsStd S (X.pos F a') (endType n b) := by
  have c (v) := (EndAndLeviPositions.card_pos X F a' v).trans (h.finrank_of_std st)
  have t : X.HasType S (X.pos F a') (endType n b) := spec_iff.2 fun v hv => ⟨(c v).symm, fun i => by
    by_cases k : v ∈ X.P ↔ b
    · have := lo_end (pos_subset ..) (c v) i
      cases b <;> simpa [sl, k] using this
    · rw [pos_local (e v hv k), st v hv]⟩
  exact or_iff_not_imp_right.2 fun no => .inr (.inr ⟨⟨_, EndAndLeviPositions.end_all b _, t⟩, fun T s => (no (X.type_unique h.lev s t ▸ s)).elim⟩)

theorem not_allows_big (st : IsStd S (X.pos F a) (endType n b)) (e : ∀ v ∈ S, (v ∈ X.P ↔ b) → evG v a' = evG v a) :
    ¬ X.Allows (X.allow S (step n 𝓘 ∅)) F a' := fun al => by
  obtain ⟨T, t, -⟩ := (EndAndLeviPositions.allows_iff h.lev).1 al
  obtain ⟨u, hu, ku⟩ : ∃ u ∈ S, u ∈ X.P ↔ b := by
    obtain ⟨u, hu, w, hw, k⟩ := EndAndLeviPositions.sides X h.lev
    cases b
    exacts [⟨w, hw, by simp [k]⟩, ⟨u, hu, by simp [k]⟩]
  refine h.not_allows (b := b) (fun v hv => ?_) al
  by_cases k : v ∈ X.P ↔ b
  · rw [pos_local (e v hv k), st v hv]
  refine lo_ext fun i => ?_
  have h₁ := (spec_iff.1 t u hu).2 i
  have h₂ := (spec_iff.1 t v hv).2 i
  have h₃ := lo_end (pos_subset ..) ((EndAndLeviPositions.card_pos X F a' v).trans (h.finrank_of_std st)) i
  rw [pos_local (e u hu ku), st u hu] at h₁
  cases b <;> simp at k <;> simp [sl, k, ku] at h₁ h₂ h₃ <;> omega

open ArtinSoluble.Z.K.Ad in
theorem exists_bound {f} (hf : f ∈ coef S (cong p K _) (X.ind S π χ)) (z : ∀ a, X.Allows (X.allow S (step n 𝓘 ∅)) (endSub n K b) a → f a = 0) :
    ∃ C, IsCompact C ∧ ∀ w ∈ supportedOnPlaces (Fin n) (X.cellPlaces S b), ∀ m, f (X.cell b w m) ≠ 0 → w ∈ C := by
  obtain ⟨-, -, sm, C, c, off⟩ := hf
  obtain ⟨D, _, d, -, le⟩ := par_proper b c
  obtain ⟨q, q0, small⟩ := (hasBasis_box (0 : Fin n → Af K)).eventually_iff.1 (((continuous_rad true).tendsto' 0 1 (rad_zero _)).eventually sm)
  refine ⟨_, (isCompact_box 0 (q : K)⁻¹).add d, fun w hw m ne => ⟨idem S • w, mem_box.2 fun i v _ => ?_, idem Sᶜ • w, (le _ (pm Sᶜ m) ?_).1,
    by simp [← add_smul, idem_add_compl]⟩⟩
  swap
  · simpa only [cell_eq h.lev hw, map_mul, compl_nu, part_rad, part_levi_eq_levi_partPair] using not_imp_comm.1 (off _) ne
  by_contra! big
  have hv : v ∈ S := not_not.1 fun k => by simp [val_eq, ev_idem, k] at big
  replace big : (v.valuation K q)⁻¹ < Valued.v (Cx.ev v (w i)) := by simpa [val_eq, ev_idem, hv] using big
  have nz : Cx.ev v (w i) ≠ 0 := fun k => by simp [k] at big
  have side : v ∈ X.P ↔ b := (mem_cellPlaces h.lev).1 (not_not.1 fun k => nz (by rw [← mem_supportedOnPlaces.1 hw]; simp [ev_idem, k])) hv
  obtain ⟨x, x₁, x₂⟩ : ∃ x : Af K, Cx.ev v x = -Cx.ev v (sg K b) * (Cx.ev v (w i))⁻¹ ∧ ∀ u ≠ v, Cx.ev u x = 0 :=
    ⟨RestrictedProduct.single (fun v : Pl K => v.adicCompletionIntegers K) v (-Cx.ev v (sg K b) * (Cx.ev v (w i))⁻¹), 
      RestrictedProduct.single_eq_same (fun v : Pl K => v.adicCompletionIntegers K) v _,
      fun u k => RestrictedProduct.single_eq_of_ne (fun v : Pl K => v.adicCompletionIntegers K) _ k⟩
  have sing (u) : Cx.ev u ∘ Pi.single i x = Pi.single i (Cx.ev u x) := funext fun j => by by_cases e : j = i <;> simp [e]
  rw [← small (x := Pi.single i x) (mem_box.2 fun j u _ => ?_)] at ne
  swap
  · by_cases e : j = i
    · obtain rfl | k := eq_or_ne u v
      · cases b <;> simpa [e, val_eq, x₁, sg] using inv_le_of_inv_le₀ (by simpa [zero_lt_iff] using q0) big.le
      · simp [e, val_eq, x₂ u k]
    · simp [e]
  obtain ⟨w', hw', m', y, u, -, e⟩ := (X.isStd_iff_cell h.lev b _).1 <| (allows_or_std h (isStd_cell h.lev hw m)
    (a' := rad true (Pi.single i x) * X.cell b w m) fun u _ k => by simp [sing, x₂ u fun e => k (e ▸ side)]).resolve_left fun k => ne (z _ k)
  have key {k : Type} [Field k] {x w w' y : Fin n → k} {m m'} (e : rad true x * (rad false w * levi m) = rad false w' * levi m' * rad true y) :
      1 + w ⬝ᵥ x ≠ 0 := fun z => m'.1.det_ne_zero <| by
    have : (1 + replicateCol (Fin 1) x * replicateRow (Fin 1) w) * m.1.val = m'.1.val := by
      simpa [fromBlocks_multiply, Matrix.add_mul, Matrix.mul_assoc] using congr((bl $e).toBlocks₁₁)
    rw [← this, det_mul]
    exact mul_eq_zero_of_left (by convert (det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) x w).trans z) _
  replace e := congrArg (evG v) e
  simp only [cell_eq h.lev hw, cell_eq h.lev hw', map_mul, evalGL_nu, evalGL_part, Set.mem_compl_iff, hv, if_true, not_true, if_false, mul_one, evalGL_rad, evalGL_levi] at e
  exact key e (by rw [sing, x₁]; cases b <;> simp [sg, nz])
end End

open End in
theorem Side.IsStep.range_cell [Algebra ℤ_[p] R] (h : X.IsStep S π χ 𝓘) (b) (k : (Fin n → Af K) × GA K n × GA K 1 → W) :
    (∃ f ∈ (X.parSys S b π χ 𝓘).sub [], k = fun z => X.cellWt R S b z.2 • f (X.cell b z.1 z.2)) ↔
      (fun z => k (z.2.1, z.1)) ∈ schwartzTensor (supportedOnPlaces (Fin n) (X.cellPlaces S b))
        (.span R {h : _ × _ → W | ∃ f ∈ coef S (cong p K n) π, ∃ g ∈ X.ps R S fun _ : Fin 1 => χ, h = fun a => g a.2 • f a.1}) ∧
      (∀ w m, k (idem (X.cellPlaces S b) • w, m) = k (w, m)) ∧
      ∀ w w' m, ∀ u ∈ cong p K _, X.cell b w' m = X.cell b w m * part Sᶜ u → k (w', m) = k (w, m) := by
  rw [parSys_sub (s := []) (by simp [Shares]), End.mem_schwartzTensor_iff_locallyConstant]
  constructor
  · rintro ⟨f, ⟨hf, z⟩, rfl⟩
    obtain ⟨C, c, le⟩ := exists_bound h hf z
    refine ⟨⟨(IsLocallyConstant.iff_eventually_eq _).2 fun w => ?_, .intro (c.image continuous_toPl_supportedOnPlaces) fun w no => funext fun m => ?_,
      fun w => (isRes_iff h.toIsChar b).1 (isRes_of_mem hf (X.nat (rad b w.1)))⟩, fun w m => ?_, fun w w' m u hu e => ?_⟩
    · have c := (continuous_nat X).comp' ((continuous_rad b).comp' (continuous_subtype_val (p := (· ∈ supportedOnPlaces (Fin n) (X.cellPlaces S b)))))
      refine (((c.mul_const (X.nat (rad b w.1))⁻¹).tendsto' w 1 (mul_inv_cancel _)).eventually hf.2.2.1).mono fun x e => funext fun m => congrArg (X.cellWt R S b m • ·) ?_
      simpa [Side.cell, mul_assoc] using e (X.cell b w m)
    · exact smul_eq_zero_of_right _ (not_not.1 fun ne => no ⟨_, le w w.2 m ne, toPl_val_eq_self w⟩)
    · simp only [apply_cell h hf, smul_smul, idem_sq]
    · simp only [e, hf.2.1 u hu]
  rintro ⟨⟨lc, cs, mem⟩, dep, lat⟩
  let B : Set (Fin n → Af K) := ArtinSoluble.Z.K.box .univ 0 (1 : K)
  let κ : LocallyConstant (Fin n → Af K) (LeviBlockGroup n (Af K) → W) := .indicator
    ⟨_, (lc.comp_continuous continuous_toPl_supportedOnPlaces).comp fun g m => (wtHom n R X S b m)⁻¹ • g m⟩
    ((ArtinSoluble.Z.K.Ad.isClopen_box .univ 0 one_ne_zero : IsClopen B).preimage (continuous_const_smul (idem (X.cellPlaces S b)ᶜ)))
  have hκ (w) : κ w = if idem (X.cellPlaces S b)ᶜ • w ∈ B then fun m => (wtHom n R X S b m)⁻¹ • k (w, m) else 0 := by
    simp [κ, Set.indicator, val_toPl_eq_idem_smul, dep, B]
  clear_value κ
  have onl (w : Fin n → Af K) : idem (X.cellPlaces S b) • w ∈ supportedOnPlaces _ (X.cellPlaces S b) := ⟨w, rfl⟩
  have sub : Sᶜ ⊆ X.cellPlaces S b := fun v hv => (mem_cellPlaces h.lev).2 (absurd · hv)
  obtain ⟨f, hf, val, supp⟩ := exists_extension (X := X) (π := π) (χ := χ) (b := b) (κ := ⇑κ) h.lev.finite κ.2
    (.intro ((cs.image continuous_subtype_val).add (ArtinSoluble.Z.K.Ad.isCompact_box 0 1)) fun w no => by
      rw [hκ, ite_eq_right_iff]
      refine fun i => funext fun m => smul_eq_zero_of_right _ (not_not.1 fun ne => no ⟨_, ⟨toSupportedOnPlaces _ w, subset_tsupport _ fun e => ne ?_, rfl⟩, _, i, ?_⟩)
      · exact (dep w m).symm.trans (congrFun e m)
      · simp [val_toPl_eq_idem_smul, ← add_smul, idem_add_compl])
    (fun w => by
      rw [hκ]; split_ifs
      · rw [isRes_iff h.toIsChar b]
        simpa only [cellWt_eq, ← Units.smul_def, smul_inv_smul, val_toPl_eq_idem_smul, dep] using mem (toSupportedOnPlaces _ w)
      · exact .zero)
    (fun w w' m u hu e => by
      have e₁ : part S (nu S b w') = part S (nu S b w) := by simpa [part_part] using congrArg (part S) e
      have e₂ : idem S • w' = idem S • w := by cases b <;> simpa [part_nu, part_rad, (rad_injective _).eq_iff, sg] using e₁
      have e₃ := congrArg (idem (X.cellPlaces S b)ᶜ • ·) e₂
      simp only [smul_smul, idem_mul, Set.inter_eq_left.2 (Set.compl_subset_comm.1 sub)] at e₃
      suffices k (w', m) = k (w, m) by rw [hκ, hκ, e₃]; split_ifs <;> simp only [this]
      rw [← dep w, ← dep w']
      refine lat _ _ m u hu ?_
      simp only [cell_eq h.lev (onl _), nu_idem]
      refine part_ext S ?_ ?_
      · simpa [part_part, Set.inter_comm] using congrArg (part (X.cellPlaces S b)) e₁
      · simpa [part_part, Set.inter_eq_left.2 sub] using congrArg (part Sᶜ) e)
  refine ⟨f, ⟨hf, fun a al => not_not.1 fun ne => ?_⟩, funext fun z => ?_⟩
  · obtain ⟨w, m, q, hq, rfl⟩ := supp a ne
    obtain ⟨⟨y, hy⟩, -⟩ := mem_fixer.1 hq
    refine not_allows_big h ((X.isStd_iff_cell h.lev b _).2 ⟨_, onl w, m, y, 1, one_mem _, rfl⟩) (fun v hv e => ?_) al
    simp [cell_eq h.lev (onl w), nu_idem, hy, hv, (mem_cellPlaces h.lev).2 fun _ => e]
  · rw [apply_cell h hf, val, hκ, if_pos (by simpa [smul_smul, idem_mul] using ArtinSoluble.Z.K.Ad.mem_box_self _ _), dep, cellWt_eq, ← Units.smul_def, smul_inv_smul]

end ArtinAllFields.Cx
