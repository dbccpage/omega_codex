import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.Block
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.Functions
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Positions.Ends
noncomputable section
open scoped Classical Pointwise TensorProduct
open Matrix Function Topology Filter
namespace ArtinAllFields.EF.Sh.Face
open Ch _root_.ArtinAllFields.Cx Lc
variable {p n n' : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)} {b : Bool} {E E' : Set Bool} {π : Submodule R (GA K (n + n') → W)} {σ : Submodule R (LeviGroup n n' (Af K) → W)}
open EndAndLeviPositions (lo lo_of_subset lo_ext pos_subset spec_iff sl jumps stp lo_jumps card_jumps jumps_subset ann bc)
open Cx.End (lo_le)
open Module (finrank)

theorem mem_endType {i} : i ∈ endType n n' b ↔ i < n + n' ∧ (i < n ↔ b) := by cases b <;> simp [endType] <;> omega

theorem lo_endType (i) : lo (endType n n' b) i = if b then min n i else min (n + n') i - n := by
  cases b <;> simp only [lo, endType, Finset.range_eq_Ico, if_true, Bool.false_eq_true, if_false, Finset.Ico_inter_Ico, Nat.card_Ico] <;> omega

theorem lo_facts {I : Finset ℕ} (le : I ⊆ .range (n + n')) (i) :
    lo I i ≤ i ∧ lo I i ≤ I.card ∧ I.card ≤ lo I i + (n + n' - i) ∧ lo I n ≤ lo I i + (n - i) ∧ lo I i ≤ lo I n + (i - n) :=
  ⟨by simpa [lo] using lo_le I 0 i, Finset.card_le_card Finset.inter_subset_left, lo_of_subset le le_rfl ▸ lo_le .., lo_le .., lo_le ..⟩

theorem lo_end {I : Finset ℕ} (le : I ⊆ .range (n + n')) (c : I.card = (endType n n' b).card) (i) :
    if b then lo I i ≤ lo (endType n n' b) i else lo (endType n n' b) i ≤ lo I i := by
  have := lo_facts le i
  cases b <;> simp [endType] at c <;> simp only [lo_endType, if_true, Bool.false_eq_true, if_false] <;> omega

theorem eq_endType {I : Finset ℕ} (le : I ⊆ .range (n + n')) : I = endType n n' b ↔ I.card = (endType n n' b).card ∧ lo I n = if b then n else 0 := by
  refine ⟨by rintro rfl; simp [lo_endType], fun h => lo_ext fun i => ?_⟩
  have := lo_facts le i
  cases b <;> simp [endType] at h <;> simp only [lo_endType, if_true, Bool.false_eq_true, if_false] <;> omega

section
variable {k : Type} [Field k]

theorem single_mem {i : Fin (n + n')} (h : i.1 ∈ endType n n' b) : Pi.single i 1 ∈ endSub n n' k b :=
  fun j hj => Pi.single_eq_of_ne (M := fun _ => k) (fun e : j = i => hj (e ▸ h)) _

theorem finrank_end (b) : finrank k (endSub n n' k b) = (endType n n' b).card := by
  rw [← card_jumps]
  refine congrArg _ (Finset.ext fun i => (EndAndLeviPositions.mem_jumps _).trans ⟨fun ⟨l, x, m, ne, _⟩ => not_not.1 fun h => ne (m ⟨i, l⟩ h), fun h => ?_⟩)
  exact ⟨(mem_endType.1 h).1, _, single_mem (i := ⟨i, (mem_endType.1 h).1⟩) h, by simp, fun j l => by simp [l.ne']⟩

theorem ann_end (b) : ann (endSub n n' k b) = endSub n n' k (!b) := Submodule.ext fun x => EndAndLeviPositions.mem_ann.trans <| by
  have c (i : Fin (n + n')) : i.1 ∉ endType n n' (!b) ↔ i.1 ∈ endType n n' b := by cases b <;> simp [mem_endType]
  refine ⟨fun h i hi => show x i = 0 by simpa using h _ (single_mem ((c i).1 hi)), fun h y hy => Finset.sum_eq_zero fun i _ => ?_⟩
  by_cases m : i.1 ∈ endType n n' b
  exacts [mul_eq_zero_of_left (h i ((c i).2 m)) _, mul_eq_zero_of_right _ (hy i m)]

theorem baseChange_endSub [Algebra K k] (b) : bc k (endSub n n' K b) = endSub n n' k b := Submodule.ext fun x => EndAndLeviPositions.mem_baseChange_iff₂.trans
  ⟨fun h i hi => (Module.forall_dual_apply_eq_zero_iff K (x i)).1 fun φ => h φ i hi, fun h φ i hi => (congrArg φ (h i hi)).trans φ.map_zero⟩

theorem flagStep_eq_endSub : stp (n + n') k n = endSub n n' k true := Submodule.ext fun x => EndAndLeviPositions.mem_stp_iff_apply_eq_zero.trans <|
  show _ ↔ ∀ i : Fin (n + n'), i.1 ∉ endType n n' true → x i = 0 by simp [endType]

theorem jumps_end (g : GeneralLinearOver k (n + n')) : jumps ((endSub n n' k b).comap g.val.mulVecLin) = endType n n' b ↔
    IsUnit (bl g).toBlocks₁₁ ∧ (b → (bl g).toBlocks₂₁ = 0) := by
  rw [eq_endType (jumps_subset _), card_jumps, EndAndLeviPositions.finrank_pre, and_iff_right (finrank_end b), lo_jumps, flagStep_eq_endSub]
  cases b
  · rw [if_neg (by simp), Submodule.finrank_eq_zero, inf_comm, Submodule.eq_bot_iff, sp.symm.surjective.forall, ← mulVec_injective_iff_isUnit,
      ← coe_mulVecLin, injective_iff_map_eq_zero]
    simp [mem_endSub, sp_mulVec_eq_toBlocks]
  · have e : finrank k (endSub n n' k true) = n := (finrank_end _).trans (Finset.card_range n)
    trans g ∈ par (endSub n n' k true)
    · rw [mem_par]
      exact ⟨fun h => inf_eq_right.1 (Submodule.eq_of_le_of_finrank_eq inf_le_right (h.trans e.symm)), fun h => by rw [inf_eq_right.2 (by exact h)]; exact e⟩
    · rw [mem_par_end]
      exact ⟨by rintro ⟨w, m, rfl⟩; simp [fromBlocks_multiply], fun h => exists_rad_levi_iff.2 (h.2 rfl)⟩
end

variable {F F' : CoordSubspace K (n + n')} {a a' g : GA K (n + n')} {v : Pl K}

theorem pos_end : X.pos (endSub n n' K b) a v = endType n n' b ↔
    IsUnit (bl (evG v a)).toBlocks₁₁ ∧ (¬ (v ∈ X.P ↔ b) → (bl (evG v a)).toBlocks₂₁ = 0) := by
  rw [EndAndLeviPositions.pos_eq, EndAndLeviPositions.localSubspaceInFrame_eq_comap, EndAndLeviPositions.loc_eq]
  split_ifs with h
  · have c : Finset.range (n + n') \ endType n n' b = endType n n' (!b) := by ext; cases b <;> simp +contextual [mem_endType]
    rw [sdiff_eq_comm (jumps_subset _) fun i m => Finset.mem_range.2 (mem_endType.1 m).1, c, eq_comm, ann_end, baseChange_endSub, jumps_end]; simp [h]
  · rw [baseChange_endSub, jumps_end]; simp [h]

theorem iwasawa_end (b) (a : GA K (n + n')) : ∃ w m, ∃ u ∈ cong 1 K _, a = rad b w * levi m * u := by
  have up (a : GA K (n + n')) : ∃ w m, ∃ u ∈ cong 1 K _, a = rad true w * levi m * u := by
    obtain ⟨u, hu, t⟩ := EndAndLeviPositions.iwasawa a
    obtain ⟨w, m, e⟩ := (exists_rad_levi_iff (b := true) (γ := a * u⁻¹)).2 (Matrix.ext fun i j => t (.natAdd n i) (.castAdd n' j) (Nat.lt_add_right _ j.2))
    exact ⟨w, m, u, hu, eq_mul_of_mul_inv_eq e⟩
  cases b
  swap; exact up a
  obtain ⟨w, m, u, hu, e⟩ := up (inverseTranspose₇ a)
  exact ⟨-w, (inverseTranspose₇ m.1, inverseTranspose₇ m.2), _, contra_mem_cong hu, by simpa [inverseTranspose_unipotentRadical, inverseTranspose_levi, contra_eq] using congrArg inverseTranspose₇ e⟩

variable (X) in
theorem isStd_iff_cell (lev : IsLev p S) (b) (a : GA K (n + n')) : IsStd S (X.pos (endSub n n' K b) a) (endType n n' b) ↔
    ∃ w ∈ supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b), ∃ m w', ∃ u ∈ cong p K _, a = cell X b w m * part S (rad true w') * part Sᶜ u := by
  simp only [IsStd, pos_end]
  refine ⟨fun st => ?_, ?_⟩
  swap
  · rintro ⟨w, hw, m, y, u, -, rfl⟩ v hv
    rw [cell_eq lev hw, ← mem_supportedOnPlaces.1 hw, nu_idem]
    by_cases k : v ∈ X.P ↔ b <;> simp only [map_mul, evalGL_part, mem_cellPlaces lev, k] <;> simp [localComponent_nu_eq_ite, hv, fromBlocks_multiply]
  have unit {x : Af K} (h : ∀ v, ev v x ≠ 0 ∧ (v ∉ S → ev v x = 1)) : IsUnit x := by
    have e (v : Pl K) : x v = ev v x := rfl
    simp only [IsDedekindDomain.FiniteAdeleRing.isUnit_iff, e]
    exact ⟨fun v => (h v).1, lev.finite.eventually_cofinite_notMem.mono fun v hv => by rw [(h v).2 hv, map_one]⟩
  obtain ⟨w₁, m₁, y, e₁⟩ := exists_block_lu_decomposition (g := part S a) <| (isUnit_iff_isUnit_det _).2 <| unit fun v => by
    have e (g : GA K (n + n')) : (ev v).mapMatrix (bl g).toBlocks₁₁ = (bl (evG v g)).toBlocks₁₁ := rfl
    rw [RingHom.map_det, e, evalGL_part]
    split_ifs with hv
    · exact ⟨((isUnit_iff_isUnit_det _).1 (st v hv).1).ne_zero, absurd hv⟩
    · rw [← rad_zero true, toBlockMatrix_unipotentRadical]; simp [-fromBlocks_one]
  obtain ⟨w₂, m₂, u, hu, e₂⟩ := iwasawa_end b a
  have hw : idem (X.cellPlaces S b) • (idem S • sg K b • w₁ + idem Sᶜ • w₂) ∈ supportedOnPlaces _ (X.cellPlaces S b) := ⟨_, rfl⟩
  refine ⟨_, hw, pm S m₁ * pm Sᶜ m₂, y, _, part_mem_cong_of_tame (T := Sᶜ) (fun v h k => h (lev.wild k)) hu, ga_ext fun v => ?_⟩
  have ss : sg K b • sg K b • w₁ = w₁ := by cases b <;> simp [sg]
  simp only [cell_eq lev hw, nu_idem, nu_add, map_mul, ← part_levi_eq_levi_leviPart, evalGL_part, localComponent_nu_eq_ite, ss, mem_cellPlaces lev]
  by_cases hv : v ∈ S
  swap; simp [hv, e₂]
  replace e₁ := congrArg (evG v) e₁
  rw [evalGL_part, if_pos hv] at e₁
  by_cases k : v ∈ X.P ↔ b
  · simp [hv, k, e₁]
  have : ev v ∘ w₁ = 0 := by simpa [e₁, fromBlocks_multiply, Matrix.mul_assoc] using congr($((st v hv).2 k) * (evG v m₁.1)⁻¹.val)
  simp [hv, k, e₁, this]

theorem hasType_iff : X.HasType S (X.pos F a) (endType n n' b) ↔
    ∀ v ∈ S, finrank K F = (endType n n' b).card ∧ (¬ (v ∈ X.P ↔ b) → X.pos F a v = endType n n' b) := spec_iff.trans <| forall₂_congr fun v _ => by
  rw [← EndAndLeviPositions.card_pos X F a v, eq_comm]
  refine and_congr_right fun c => ?_
  have l := lo_end (pos_subset ..) c
  by_cases k : v ∈ X.P ↔ b
  · cases b <;> simpa [sl, k] using l
  refine ⟨fun h _ => lo_ext fun i => ?_, fun h i => by rw [h k]⟩
  specialize h i; specialize l i
  cases b <;> simp at k <;> simp [sl, k] at h l <;> omega

theorem mem_allow (lev : IsLev p S) {I} : I ∈ X.allow S (types n n' E) ↔
    ∃ b, X.HasType S I (endType n n' b) ∧ (IsStd S I (endType n n' b) → endType n n' b ∈ endType n n' '' E) := by
  refine ⟨by rintro ⟨⟨_, ⟨b, rfl⟩, t⟩, s⟩; exact ⟨b, t, s _⟩, fun ⟨b, t, s⟩ => ⟨⟨_, ⟨b, rfl⟩, t⟩, fun T k => ?_⟩⟩
  obtain rfl := X.type_unique lev k t
  exact s k

variable (X S) in
def Keeps (g : GA K (n + n')) : Prop := ∀ E F a, X.Allows (X.allow S (types n n' E)) F (a * g) ↔ X.Allows (X.allow S (types n n' E)) F a

theorem pos_mem_iff (lev : IsLev p S) (h : ∀ v ∈ S, (bl (evG v g)).toBlocks₂₁ = 0) (E F a) :
    X.pos F (a * g) ∈ X.allow S (types n n' E) ↔ X.pos F a ∈ X.allow S (types n n' E) := by
  have e (b v) (hv : v ∈ S) : X.pos F (a * g) v = endType n n' b ↔ X.pos F a v = endType n n' b := by
    suffices lo (X.pos F (a * g) v) n = lo (X.pos F a v) n by rw [eq_endType (pos_subset ..), eq_endType (pos_subset ..), this, X.card_pos, X.card_pos]
    have m := Submodule.comap_map_eq_of_injective (f := (evG v g).val.mulVecLin) (mulVec_injective_of_isUnit (evG v g).isUnit) (endSub n n' _ true)
    rw [show Submodule.map _ _ = _ from (mem_par_end true).2 (exists_rad_levi_iff.2 (h v hv))] at m
    have e : lo (jumps (EndAndLeviPositions.localSubspaceInFrame X F (a * g) v)) n = lo (jumps (EndAndLeviPositions.localSubspaceInFrame X F a v)) n := by
      rw [lo_jumps, lo_jumps, ← EndAndLeviPositions.finrank_pre (EndAndLeviPositions.localSubspaceInFrame X F a v ⊓ _) (evG v g), flagStep_eq_endSub, Submodule.comap_inf, m, EndAndLeviPositions.localSubspaceInFrame_eq_comap, EndAndLeviPositions.localSubspaceInFrame_eq_comap, map_mul,
        Units.val_mul, mulVecLin_mul, Submodule.comap_comp]
    have c (a) := EndAndLeviPositions.lo_compl (jumps_subset (EndAndLeviPositions.localSubspaceInFrame X F a v)) n
    have := c a; have := c (a * g)
    rw [EndAndLeviPositions.pos_eq, EndAndLeviPositions.pos_eq]; split_ifs <;> omega
  simp +contextual only [mem_allow lev, hasType_iff, IsStd, e]

theorem keeps (lev : IsLev p S) (h : ∀ v ∈ S, (bl (evG v g)).toBlocks₂₁ = 0) : Keeps X S g :=
  fun E F a => or_congr_right (or_congr_right (pos_mem_iff lev h E F a))

theorem allow_diff (lev : IsLev p S) (E) : X.allow S (types n n' E) \ X.allow S (types n n' ∅) = {I | ∃ b ∈ E, IsStd S I (endType n n' b)} := by
  refine Set.ext fun I => ⟨fun ⟨m, k⟩ => ?_, fun ⟨b, hb, s⟩ => ⟨(mem_allow lev).2 ⟨b, EndAndLeviPositions.std_type s, fun _ => ⟨b, hb, rfl⟩⟩, fun m => (m.2 _ s).choose_spec.1⟩⟩
  obtain ⟨b, t, s⟩ := (mem_allow lev).1 m
  have st : IsStd S I (endType n n' b) := not_not.1 fun no => k ((mem_allow lev).2 ⟨b, t, (absurd · no)⟩)
  obtain ⟨c, hc, e⟩ := s st
  exact ⟨c, hc, e ▸ st⟩

theorem IsStep.eq_of_std (h : IsStep X S π σ) {c} (st : IsStd S (X.pos F a) (endType n n' b)) (t : X.HasType S (X.pos F' a) (endType n n' c))
    (le : F ≤ F' ∨ F' ≤ F) : b = c ∧ F = F' := by
  obtain ⟨v, hv, k⟩ : ∃ v ∈ S, ¬ (v ∈ X.P ↔ c) := by
    obtain ⟨u, hu, w, hw, k⟩ := EndAndLeviPositions.sides X h.lev
    cases c
    exacts [⟨u, hu, by simp [k]⟩, ⟨w, hw, by simp [k]⟩]
  obtain ⟨r, e⟩ := hasType_iff.1 t v hv
  have sub := le.imp (EndAndLeviPositions.pos_mono X · a v) (EndAndLeviPositions.pos_mono X · a v)
  rw [st v hv, e k] at sub
  have inj {b c} (l : endType n n' b ⊆ endType n n' c) : b = c := by
    have := h.pos; have := h.pos'
    have := @l (if b then 0 else n)
    cases b <;> cases c <;> simp [endType] at this ⊢ <;> omega
  obtain rfl : b = c := sub.elim inj fun l => (inj l).symm
  rw [← st v hv, X.card_pos] at r
  exact ⟨rfl, le.elim (Submodule.eq_of_le_of_finrank_eq · r.symm) fun l => (Submodule.eq_of_le_of_finrank_eq l r).symm⟩

end ArtinAllFields.EF.Sh.Face
