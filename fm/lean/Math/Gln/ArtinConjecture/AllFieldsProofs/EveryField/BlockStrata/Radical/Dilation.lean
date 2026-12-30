import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Parabolic.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open Function CategoryTheory ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.Cx.FlagStrata ArtinAllFields.EF.Sh ArtinAllFields.EF.Sh.Par
open ArtinSoluble.Z.K.Ad (ev_ext ev_idem integralFiniteAdeles₈)

variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

namespace UnipotentRadicalQuotient

theorem v_nat (v : Pl K) (m : ℕ) : Valued.v ((m : ℕ) : v.adicCompletion K) = v.valuation K m := by
  rw [← ArtinSoluble.Z.K.Ad.val_nat, ArtinSoluble.Z.K.Ad.val_eq, map_natCast (ev v)]

theorem mem_lvl {T : Set (Pl K)} {m : ℕ} {g : GA K M} : g ∈ lvl T m ↔ part T g = g ∧ g ∈ cong m K M :=
  ⟨by rintro ⟨u, h, rfl⟩; exact ⟨by rw [part_part, Set.inter_self], part_mem_cong _ h⟩, fun h => ⟨g, h.2, h.1⟩⟩

theorem conj_cong {m : ℕ} {a b : GA K M} (ha : a ∈ cong 1 K M) (hb : b ∈ cong m K M) : a⁻¹ * b * a ∈ cong m K M := by
  obtain ⟨u, -, rfl⟩ := ha
  obtain ⟨w, hw, rfl⟩ := hb
  exact ⟨u⁻¹ * w * u, (MonoidHom.normal_ker _).conj_mem' w hw u, by simp only [map_mul, map_inv]⟩

theorem conj_lvl {T : Set (Pl K)} {m : ℕ} {a b : GA K M} (ha : a ∈ lvl T 1) (hb : b ∈ lvl T m) : a⁻¹ * b * a ∈ lvl T m := by
  rw [mem_lvl] at ha hb ⊢
  exact ⟨by rw [map_mul, map_mul, map_inv, ha.1, hb.1], conj_cong ha.2 hb.2⟩

theorem det_one {F : Type} [CommRing F] (A : Matrix (Fin M) (Fin M) F) (Q : Fin M → Prop)
    (h : ∀ a b, ¬ (Q a ∧ ¬ Q b) → A a b = if a = b then 1 else 0) : A.det = 1 := by
  rw [Matrix.twoBlockTriangular_det A Q fun i a j b => (h i j (a ·.1)).trans (if_neg fun (e : i = j) => a (e ▸ b))]
  have e1 : A.toSquareBlockProp Q = 1 := Matrix.ext fun i j => by
    rw [Matrix.toSquareBlockProp_def, Matrix.of_apply, h _ _ fun k => k.2 j.2, Matrix.one_apply]; simp [Subtype.ext_iff]
  have e2 : A.toSquareBlockProp (fun i => ¬ Q i) = 1 := Matrix.ext fun i j => by
    rw [Matrix.toSquareBlockProp_def, Matrix.of_apply, h _ _ fun k => i.2 k.1, Matrix.one_apply]; simp [Subtype.ext_iff]
  rw [e1, e2]; simp

variable (X : Side p K) (B : Blk N M K) (fin : B.V.Finite) (S : Set (Pl K))

theorem tri_levi (g : GA K M) : B.IsTri X (blockLeviEmbedding B fin g) (part B.V g) 1 := isTri_iff.2 fun v => by
  have e := (blockLeviEmbedding_spec B fin).2 v g
  by_cases h : v ∈ B.V
  swap; · simp [e, h, Matrix.blockTriangular_one]
  rw [if_pos h] at e
  have out (i j : Fin N) (n : ¬ (B.Has v i ∧ B.Has v j)) : (evG v (blockLeviEmbedding B fin g)).val i j = (1 : Matrix (Fin N) (Fin N) (v.adicCompletion K)) i j := by
    rw [e]
    rcases not_and_or.1 n with n | n
    · simp [Matrix.mul_apply, fun k => show i ≠ B.idx v k from fun e => n (e ▸ has_idx h k)]
    · simp [Matrix.mul_apply, fun k => show B.idx v k ≠ j from fun e => n (e ▸ has_idx h k)]
  refine ⟨fun i j l => (out i j (lab_lt_lab_iff.1 l).2).trans (Matrix.one_apply_ne (lab_lt_lab_iff.1 l).1.ne'), Matrix.ext fun i j => ?_, fun i => ?_⟩
  · simp [h, bl, e, Matrix.mul_apply, Matrix.one_apply, (idx_mono B v).injective.eq_iff]
  · by_cases k : B.Has v i <;> simp [dl, k, out]

theorem part_levi (le : B.V ⊆ S) (g : GA K M) : part S (blockLeviEmbedding B fin g) = blockLeviEmbedding B fin g := ga_ext fun v => by
  rw [evalGL_part, ite_eq_left_iff]
  exact fun n => Units.ext (((blockLeviEmbedding_spec B fin).2 v g).trans (if_neg fun h => n (le h))).symm

theorem part_levi' (le : B.V ⊆ S) (g : GA K M) : part Sᶜ (blockLeviEmbedding B fin g) = 1 := by
  rw [← part_levi B fin S le, part_part, Set.compl_inter_self, part_empty]

theorem mem_stabAt {J : Subgroup (GA K M)} {b : GA K N} :
    b ∈ stabAt X B fin S J ↔ part Sᶜ b ∈ cong p K N ∧ ∃ g ∈ J, ∃ t, B.IsTri X (part S b) g t := by
  constructor
  · rintro ⟨⟨-, c⟩, y, hy, e⟩
    exact ⟨c, _, hy, _, (show y.1 = part S b from e) ▸ isTri_blockProjection X B fin y⟩
  · rintro ⟨c, g, hg, t, tri⟩
    refine ⟨⟨tri_mem tri, c⟩, ⟨_, tri_mem tri⟩, ?_, rfl⟩
    show blockProjection₃ X B fin ⟨_, tri_mem tri⟩ ∈ J
    rwa [(tri_unique (isTri_blockProjection X B fin ⟨_, tri_mem tri⟩) tri).1]

theorem chi_eq {R : Type} [CommRing R] [Algebra ℤ_[p] R] (δ : Fin N → (Af K)ˣ →* Rˣ) {J : Subgroup (GA K M)} {b : GA K N}
    (h : b ∈ stabAt X B fin S J) {g t} (tri : B.IsTri X (part S b) g t) :
    chiAt X B fin S R δ J ⟨b, h⟩ = X.wt S δ t * (Par.nu R X B g)⁻¹ := by
  obtain ⟨rfl, rfl⟩ := tri_unique (isTri_blockProjection X B fin (stabToParabolic X B fin S J ⟨b, h⟩)) tri
  rfl

theorem tri_conj (le : B.V ⊆ S) {κ : GA K M} (hκ : part B.V κ = κ) {b g t} (tri : B.IsTri X (part S b) g t) :
    B.IsTri X (part S ((blockLeviEmbedding B fin κ)⁻¹ * b * blockLeviEmbedding B fin κ)) (κ⁻¹ * g * κ) t := by
  have := tri_mul (tri_mul (tri_levi X B fin κ⁻¹) tri) (tri_levi X B fin κ)
  rwa [one_mul, mul_one, map_inv, map_inv, hκ, ← part_levi B fin S le κ, ← map_inv, ← map_mul, ← map_mul] at this

theorem conj_mem (le : B.V ⊆ S) {m : ℕ} {κ : GA K M} (hκ : κ ∈ lvl B.V 1) {b} (h : b ∈ stabAt X B fin S (lvl B.V m)) :
    (blockLeviEmbedding B fin κ)⁻¹ * b * blockLeviEmbedding B fin κ ∈ stabAt X B fin S (lvl B.V m) := by
  obtain ⟨c, g, hg, t, tri⟩ := (mem_stabAt X B fin S).1 h
  refine (mem_stabAt X B fin S).2 ⟨?_, _, conj_lvl hκ hg, t, tri_conj X B fin S le (mem_lvl.1 hκ).1 tri⟩
  rwa [map_mul, map_mul, map_inv, part_levi' B fin S le, inv_one, one_mul, mul_one]

theorem conj_iff (le : B.V ⊆ S) {m : ℕ} {κ : GA K M} (hκ : κ ∈ lvl B.V 1) {b} :
    (blockLeviEmbedding B fin κ)⁻¹ * b * blockLeviEmbedding B fin κ ∈ stabAt X B fin S (lvl B.V m) ↔ b ∈ stabAt X B fin S (lvl B.V m) :=
  ⟨fun h => by simpa [mul_assoc] using conj_mem X B fin S le (inv_mem hκ) h, conj_mem X B fin S le hκ⟩

def Ent (m : ℕ) (v : Pl K) (i j : Fin N) (lo : Prop) (x : v.adicCompletion K) : Prop :=
  if v ∈ S then (if B.Has v i ∧ B.Has v j then Valued.v (x - if i = j then 1 else 0) ≤ v.valuation K m else (lo → x = 0))
  else Valued.v x ≤ 1

theorem ent_of_mem {m : ℕ} {b} (h : b ∈ stabAt X B fin S (lvl B.V m)) (v i j) : Ent B S m v i j (j < i) (ev v (b.1 i j)) := by
  obtain ⟨c, g, hg, t, tri⟩ := (mem_stabAt X B fin S).1 h
  unfold Ent
  by_cases a : v ∈ S
  · rw [if_pos a]
    by_cases k : B.Has v i ∧ B.Has v j
    · rw [if_pos k]
      obtain ⟨⟨i, rfl⟩, j, rfl⟩ := k.imp exists_idx exists_idx
      have e := tri.block v k.1.1 i j
      rw [ev_part', if_pos a] at e
      have := (mem_cong.1 (mem_lvl.1 hg).2).2 i j v
      rw [ArtinSoluble.Z.K.Ad.val_eq, Matrix.sub_apply, map_sub, Matrix.one_apply, apply_ite (ev v), map_one, map_zero] at this
      simpa only [e, (idx_mono B v).injective.eq_iff] using this
    · rw [if_neg k]
      intro l
      have e : ev v ((part S b).1 i j) = 0 := tri_mem tri v (lab_lt_lab_iff.2 ⟨l, k⟩)
      rwa [ev_part', if_pos a] at e
  · rw [if_neg a]
    have := entry_mem_integers_of_mem_cong c i j v
    rwa [ArtinSoluble.Z.K.Ad.val_eq, ev_part', if_pos (Set.mem_compl a)] at this

theorem mem_of_ent (le : B.V ⊆ S) (lv : IsLev p S) {m : ℕ} {b : GA K N} (h : ∀ v i j, Ent B S m v i j (j < i) (ev v (b.1 i j)))
    (h' : ∀ v i j, Ent B S m v i j (j < i) (ev v (b⁻¹.1 i j))) : b ∈ stabAt X B fin S (lvl B.V m) := by
  have int {g : GA K N} (h : ∀ v i j, Ent B S m v i j (j < i) (ev v (g.1 i j))) (i j) : (part Sᶜ g).1 i j ∈ integralFiniteAdeles₈ K := fun v => by
    rw [ArtinSoluble.Z.K.Ad.val_eq, ev_part']
    split_ifs with a
    · exact (if_neg a).mp (h v i j)
    all_goals simp
  have pr {g : GA K N} (h : ∀ v i j, Ent B S m v i j (j < i) (ev v (g.1 i j))) : part S g ∈ blockParabolicSubgroup₃ B := fun v i j l => by
    show ev v ((part S g).1 i j) = 0
    rw [lab_lt_lab_iff] at l
    rw [ev_part', if_neg l.1.ne']
    split_ifs with a
    exacts [(if_neg l.2).mp ((if_pos a).mp (h v i j)) l.1, rfl]
  have near {g : GA K N} (h : ∀ v i j, Ent B S m v i j (j < i) (ev v (g.1 i j))) {u t} (tri : B.IsTri X (part S g) u t) (i j v) :
      ArtinSoluble.Z.K.Ad.val v ((u.val - 1) i j) ≤ v.valuation K m := by
    rw [ArtinSoluble.Z.K.Ad.val_eq, Matrix.sub_apply, map_sub, Matrix.one_apply, apply_ite (ev v), map_one, map_zero]
    by_cases a : v ∈ B.V
    · have e := tri.block v a i j
      rw [ev_part', if_pos (le a)] at e
      have := (if_pos ⟨has_idx a i, has_idx a j⟩).mp ((if_pos (le a)).mp (h v (B.idx v i) (B.idx v j)))
      simpa only [e, (idx_mono B v).injective.eq_iff] using this
    · rw [← tri.at_, ev_part', if_neg a]; simp
  have tri := isTri_blockProjection X B fin ⟨_, pr h⟩
  have tri' := isTri_blockProjection X B fin ⟨_, pr h⟩⁻¹
  rw [map_inv (blockProjection₃ X B fin), Subgroup.coe_inv, Subgroup.coe_mk, ← map_inv] at tri'
  refine (mem_stabAt X B fin S).2 ⟨?_, _, mem_lvl.2 ⟨tri.at_, mem_cong.2 ⟨fun i j => ?_, near h tri⟩⟩, _, tri⟩
  · simpa only [part_part, Set.inter_self] using part_mem_cong_of_tame (T := Sᶜ) (fun v h k => h (lv.wild k))
      (mem_cong_one.2 ⟨int h, by simpa only [map_inv] using int h'⟩)
  · have := add_mem (show _ ∈ integralFiniteAdeles₈ K from fun v => (near h' tri' i j v).trans (valuation_nat_le v m)) (entry_mem_integers_of_mem_cong (cong m K M).one_mem i j)
    rwa [Matrix.sub_apply, Units.val_one, sub_add_cancel] at this

theorem ent_swap {m : ℕ} {v : Pl K} {i j : Fin N} {lo : Prop} {x} : Ent B S m v i j lo x ↔ Ent B S m v j i lo x := by
  simp only [Ent, and_comm (a := B.Has v i), eq_comm (a := i)]

theorem nat_mem' (le : B.V ⊆ S) (lv : IsLev p S) {m : ℕ} (g : GA K N) : X.nat g ∈ stabAt X B fin S (lvl B.V m) ↔
    (∀ v i j, Ent B S m v i j (Low X v i j) (ev v (g.1 i j))) ∧ ∀ v i j, Ent B S m v i j (Low X v i j) (ev v (g⁻¹.1 i j)) := by
  have one {g : GA K N} (h : X.nat g ∈ stabAt X B fin S (lvl B.V m)) (v i j) : Ent B S m v i j (Low X v i j) (ev v (g.1 i j)) := by
    unfold Low
    split_ifs with b
    · have := ent_of_mem X B fin S (inv_mem h) v j i
      rwa [← map_inv, FlagStrata.ev_nat, if_pos b, inv_inv, ent_swap] at this
    · have := ent_of_mem X B fin S h v i j
      rwa [FlagStrata.ev_nat, if_neg b] at this
  have two {g : GA K N} (h : ∀ v i j, Ent B S m v i j (Low X v i j) (ev v (g.1 i j)))
      (k : ∀ v i j, Ent B S m v i j (Low X v i j) (ev v (g⁻¹.1 i j))) (v i j) : Ent B S m v i j (j < i) (ev v ((X.nat g).1 i j)) := by
    rw [FlagStrata.ev_nat]
    split_ifs with b
    · have := k v j i
      rwa [Low, if_pos b, ent_swap] at this
    · have := h v i j
      rwa [Low, if_neg b] at this
  refine ⟨fun h => ⟨one h, one (by rw [map_inv]; exact inv_mem h)⟩, fun ⟨h, k⟩ => mem_of_ent X B fin S le lv (two h k) ?_⟩
  rw [← map_inv]
  exact two k (by rwa [inv_inv])

variable (T : Fin N → Set (Pl K))

theorem toCell_un' (m z) : (toCell' X S B T (un _ m)).1 z = idem (blockCoordinatePlaces X S B T z) * m z.1 z.2 := ev_ext fun v => by
  by_cases h : v ∈ blockCoordinatePlaces X S B T z
  · simp only [toCell', map_mul, ev_unipotent_entry, if_pos h.1]
  · simp [toCell', ev_idem, h]


theorem toCell_smul' (u : (Af K)ˣ) (m) : toCell' X S B T (un _ (u.1 • m)) = u • toCell' X S B T (un _ m) :=
  Subtype.ext <| funext fun z => by
    show _ = u.1 * (toCell' X S B T (un _ m)).1 z
    rw [toCell_un', toCell_un', mul_left_comm]; rfl

theorem smul_mem_cellLattice {m : ℕ} {t : (Af K)ˣ} (ht : IsSUnit (S \ B.V) t) {q : cell' X S B T} (hq : q ∈ cellLattice X S B T m) :
    t • q ∈ cellLattice X S B T m := fun z v hv => by
  have h := hq z v hv
  have e : ev v ((t • q).1 z) = ev v t.1 * ev v (q.1 z) := map_mul (ev v) _ _
  have u (n : v ∉ S \ B.V) : Valued.v (ev v t.1) = 1 := by rw [← ArtinSoluble.Z.K.Ad.val_eq]; exact ht v n
  rw [e]
  unfold RadicalEntryCondition at h ⊢
  split_ifs at h ⊢ with a b
  · rwa [map_mul, u fun k => k.2 b.1.1, one_mul]
  · intro l; rw [h l, mul_zero]
  · rwa [map_mul, u fun k => a k.1, one_mul]

def dil (t : (Af K)ˣ) : cell' X S B T ≃ₜ+ cell' X S B T :=
  { DistribMulAction.toAddEquiv (cell' X S B T) t with
    continuous_toFun := continuous_const_smul t
    continuous_invFun := continuous_const_smul t⁻¹ }

theorem dil_apply (t : (Af K)ˣ) (q) : dil X B S T t q = t • q := rfl

theorem isSUnit_inv {S' : Set (Pl K)} {t : (Af K)ˣ} (ht : IsSUnit S' t) : IsSUnit S' t⁻¹ :=
  fun v h => by rw [map_units_inv, ht v h, inv_one]

theorem map_dil {m : ℕ} {t : (Af K)ˣ} (ht : IsSUnit (S \ B.V) t) :
    (cellLattice X S B T m).map (dil X B S T t : cell' X S B T →+ cell' X S B T) = cellLattice X S B T m := by
  refine le_antisymm ?_ fun q hq => ⟨t⁻¹ • q, smul_mem_cellLattice X B S T (isSUnit_inv ht) hq, smul_inv_smul t q⟩
  rintro _ ⟨q, hq, rfl⟩
  exact smul_mem_cellLattice X B S T ht hq

theorem continuous_blockProjection : Continuous (blockProjection₃ X B fin) := (Classical.choose_spec (Classical.choose_spec (Par.exists_proj X fin))).1
theorem continuous_offBlockDiagonal : Continuous (offBlockDiagonal X B fin) := (Classical.choose_spec (Classical.choose_spec (Par.exists_proj X fin))).2.1

theorem isClosed_stabAt {J : Subgroup (GA K M)} (hJ : IsCompactOpenSubgroupAt B.V J) : IsClosed (stabAt X B fin S J : Set (GA K N)) := by
  have a : IsClosed (((J.comap (blockProjection₃ X B fin)).map (Par.blockParabolicSubgroup₃ B).subtype : Subgroup (GA K N)) : Set (GA K N)) :=
    isClosed_parabolic.isClosedEmbedding_subtypeVal.isClosedMap _ (hJ.compact.isClosed.preimage (continuous_blockProjection X B fin))
  exact ((isClosed_parabolic.preimage (continuous_part S)).inter ((isCompact_cong (p := p)).isClosed.preimage (continuous_part Sᶜ))).inter
    (a.preimage (continuous_part S))

theorem lc_chiAt {R : Type} [CommRing R] [Algebra ℤ_[p] R] {δ : Fin N → (Af K)ˣ →* Rˣ} (hδ : IsChar p S δ) (J : Subgroup (GA K M)) :
    IsLocallyConstant (chiAt X B fin S R δ J) := by
  have c : Continuous (stabToParabolic X B fin S J) := ((continuous_part S).comp continuous_subtype_val).subtype_mk _
  exact ((wt_smooth X hδ.nil hδ.smooth).comp_continuous ((continuous_offBlockDiagonal X B fin).comp c)).mul
    ((nu_smooth X fin hδ.nil).comp_continuous ((continuous_blockProjection X B fin).comp c)).inv

theorem tri_pow {b : GA K N} {g : GA K M} {t} (h : B.IsTri X b g t) (n : ℕ) : B.IsTri X (b ^ n) (g ^ n) (t ^ n) := by
  induction n with
  | zero => simpa using tri_one
  | succ n ih => simpa only [pow_succ] using tri_mul ih h

theorem tri_diag {s : Fin N → (Af K)ˣ} {g : GA K M} {t} (h : B.IsTri X (part S (X.nat (diag s))) g t) (i : Fin N) :
    t i = part {v | v ∈ S ∧ ¬ B.Has v i} (s i) := idele_ext fun v => localValue_eq_iff.1 <| by
  rw [(isTri_iff.1 h v).2.2 i, localValue_part, dl]
  by_cases k : B.Has v i
  · simp [k]
  · rw [if_neg k]
    show ev v ((part S (X.nat (diag s))).1 i i) = _
    rw [ev_part', Par.ev_nat]
    simp [k]

theorem diag_mem₁ (le : B.V ⊆ S) (lv : IsLev p S) {u : (Af K)ˣ} (hu : IsSUnit (S \ B.V) u) :
    X.nat (diag fun i => part (T i) u) ∈ stabAt X B fin S (lvl B.V 1) := by
  have ok {u : (Af K)ˣ} (hu : IsSUnit (S \ B.V) u) (v i j) :
      Ent B S 1 v i j (Low X v i j) (ev v ((diag fun i => part (T i) u).1 i j)) := by
    have un (n : v ∉ S \ B.V) : Valued.v (ev v ((diag fun i => part (T i) u).1 i j)) ≤ 1 := by
      have := hu v n
      rw [ArtinSoluble.Z.K.Ad.val_eq] at this
      by_cases e : i = j <;> by_cases t : v ∈ T j <;> simp [val_diag, e, ev_part, t, this]
    unfold Ent
    split_ifs with a b
    · rw [Nat.cast_one, map_one]
      exact (Valuation.map_sub _ _ _).trans (max_le (un fun k => k.2 b.1.1) (by simp))
    · rw [Nat.cast_one, map_one, sub_zero]
      exact un fun k => k.2 b.1.1
    · intro l
      have n : i ≠ j := by rintro rfl; simp [Low] at l
      simp [val_diag, n]
    · exact un fun k => a k.1
  refine (nat_mem' X B fin S le lv _).2 ⟨ok hu, ?_⟩
  rw [← map_inv, Pi.inv_def]
  simp only [← map_inv]
  exact ok (isSUnit_inv hu)

theorem eps_pow {R : Type} [CommRing R] [Algebra ℤ_[p] R] {x : Rˣ}
    (hx : x ∈ (Units.map (algebraMap ℤ_[p] R).toMonoidHom).range) (n : ℕ) : ∃ t : R, (x : R) ^ (n * (p - 1)) = 1 + p * t := by
  obtain ⟨y, rfl⟩ := hx
  have h : (y : ℤ_[p]) ^ (n * (p - 1)) - 1 ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
    have ne : PadicInt.toZMod (y : ℤ_[p]) ≠ 0 := (y.isUnit.map _).ne_zero
    rw [RingHom.mem_ker, map_sub, map_pow, map_one, mul_comm, pow_mul, ZMod.pow_card_sub_one_eq_one ne, one_pow, sub_self]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at h
  obtain ⟨a, e⟩ := h
  refine ⟨algebraMap _ R a, ?_⟩
  have := congrArg (algebraMap ℤ_[p] R) e
  rw [map_mul, map_natCast, map_sub, map_pow, map_one] at this
  show algebraMap ℤ_[p] R y ^ _ = _
  linear_combination -this

include fin in
theorem wt_nu {R : Type} [CommRing R] [Algebra ℤ_[p] R] (δ : Fin N → (Af K)ˣ →* Rˣ) (t) (g : GA K M) :
    ∃ x ∈ (Units.map (algebraMap ℤ_[p] R).toMonoidHom).range,
      (X.wt S δ t * (Par.nu R X B g)⁻¹)⁻¹ = (∏ i, δ i (part S (t i))) * x := by
  have ep (T' : Set (Pl K)) (a) : eps p T' R a ∈ (Units.map (algebraMap ℤ_[p] R).toMonoidHom).range := ⟨_, rfl⟩
  refine ⟨(∏ i : Fin N, eps p X.P R (part S (t i)) ^ i.1 * eps p X.Pᶜ R (part S (t i)) ^ i.rev.1) * Par.nu R X B g,
    mul_mem (prod_mem fun i _ => mul_mem (pow_mem (ep _ _) _) (pow_mem (ep _ _) _)) ?_, ?_⟩
  · rw [nu_eq X fin]
    exact prod_mem fun v _ => pow_mem (ep _ _) _
  · rw [mul_inv, inv_inv, ← mul_assoc, ← Finset.prod_mul_distrib, Side.wt, MonoidHom.finsetProd_apply, ← Finset.prod_inv_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by simp [mul_assoc]

theorem index_ne {V : Set (Pl K)} {J J' : Subgroup (GA K M)} (hJ : IsCompactOpenSubgroupAt V J) (hJ' : IsCompactOpenSubgroupAt V J') : (J'.subgroupOf J).index ≠ 0 := by
  have : CompactSpace J := isCompact_iff_compactSpace.1 hJ.compact
  have o : IsOpen (J'.subgroupOf J : Set J) := by
    convert hJ'.isOpen.preimage (continuous_subtype_val (p := (· ∈ J))) using 1
    ext x
    simp [Subgroup.mem_subgroupOf, hJ.at_ _ x.2]
  have := Subgroup.quotient_finite_of_isOpen _ o
  exact Subgroup.index_ne_zero_of_finite

theorem zeta {m : ℕ} (hm : m ≠ 0) : ∃ n₀ > 0, ∀ (fin : B.V.Finite) (R : Type) [CommRing R] [Algebra ℤ_[p] R] (S : Set (Pl K))
    (δ : Fin N → (Af K)ˣ →* Rˣ), B.V ⊆ S → IsLev p S → ∀ (T : Fin N → Set (Pl K)) (u : (Af K)ˣ), IsSUnit (S \ B.V) u →
    ∀ κ ∈ lvl B.V 1, ∃ h : (blockLeviEmbedding B fin κ)⁻¹ * X.nat (diag fun i => part (T i) (u ^ n₀)) * blockLeviEmbedding B fin κ ∈
      stabAt X B fin S (lvl B.V m), ∃ t : R, (((chiAt X B fin S R δ (lvl B.V m) ⟨_, h⟩)⁻¹ : Rˣ) : R) =
        (∏ i, (δ i (part {v | (v ∈ S ∧ v ∈ T i) ∧ ¬ B.Has v i} u) : R)) ^ n₀ + p * t := by
  refine ⟨((lvl (M := M) B.V m).subgroupOf (lvl B.V 1)).index * (p - 1),
    Nat.mul_pos (Nat.pos_of_ne_zero (index_ne (isCompactOpenSubgroupAt_lvl _ one_ne_zero) (isCompactOpenSubgroupAt_lvl _ hm))) (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt),
    fun fin R _ _ S δ le lv T u hu κ hκ => ?_⟩
  obtain ⟨c, g, hg, t, tri⟩ := (mem_stabAt X B fin S).1 (diag_mem₁ X B fin S T le lv hu)
  have := lvl_normal (M := M) B.V hm
  have mg : g ^ ((lvl (M := M) B.V m).subgroupOf (lvl B.V 1)).index ∈ lvl B.V m :=
    Subgroup.pow_index_mem (H := (lvl (M := M) B.V m).subgroupOf (lvl B.V 1)) ⟨g, hg⟩
  generalize ((lvl (M := M) B.V m).subgroupOf (lvl B.V 1)).index = n at mg
  replace mg : g ^ (n * (p - 1)) ∈ lvl B.V m := by rw [pow_mul]; exact pow_mem mg _
  have e : X.nat (diag fun i => part (T i) (u ^ (n * (p - 1)))) = X.nat (diag fun i => part (T i) u) ^ (n * (p - 1)) := by
    rw [← map_pow, ← map_pow]; congr 2; funext i; exact map_pow _ _ _
  have tri' := tri_pow X B tri (n * (p - 1))
  rw [← map_pow, ← e] at tri'
  have h : X.nat (diag fun i => part (T i) (u ^ (n * (p - 1)))) ∈ stabAt X B fin S (lvl B.V m) :=
    (mem_stabAt X B fin S).2 ⟨by rw [e, map_pow]; exact pow_mem c _, _, mg, _, tri'⟩
  refine ⟨conj_mem X B fin S le hκ h, ?_⟩
  rw [chi_eq X B fin S δ _ (tri_conj X B fin S le (mem_lvl.1 hκ).1 tri')]
  obtain ⟨x, hx, ex⟩ := wt_nu X B fin S δ t g
  obtain ⟨r, hr⟩ := eps_pow hx n
  have e2 : (X.wt S δ (t ^ (n * (p - 1))) * (Par.nu R X B (κ⁻¹ * g ^ (n * (p - 1)) * κ))⁻¹)⁻¹ =
      ((X.wt S δ t * (Par.nu R X B g)⁻¹)⁻¹) ^ (n * (p - 1)) := by
    rw [map_mul, map_mul, map_inv, inv_mul_cancel_comm, map_pow, map_pow, inv_pow, mul_pow, inv_pow]
  have e3 (i) : part S (t i) = part {v | (v ∈ S ∧ v ∈ T i) ∧ ¬ B.Has v i} u := by
    rw [tri_diag X B S tri i, part_part, part_part]
    congr 2
    ext; simp; tauto
  rw [e2, ex, mul_pow, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hr, Units.coe_prod]
  simp only [e3]
  exact ⟨_ * r, by rw [mul_add, mul_one, mul_left_comm]⟩

end UnipotentRadicalQuotient
end ArtinAllFieldsProofs.StrataBlockAnnihilation
