import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Parabolic.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open Function CategoryTheory ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.Cx.FlagStrata ArtinAllFields.EF.Sh ArtinAllFields.EF.Sh.Par
open ArtinSoluble.Z.K.Ad (ev_ext ev_idem integralFiniteAdeles₈)
variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem conj_mem_cong {m : ℕ} {a c : GA K M} (ha : a ∈ cong m K M) (hc : c ∈ cong 1 K M) : c * a * c⁻¹ ∈ cong m K M := by
  obtain ⟨a₀, h₀, rfl⟩ := Subgroup.mem_map.1 ha
  obtain ⟨c₀, -, rfl⟩ := Subgroup.mem_map.1 hc
  exact Subgroup.mem_map.2 ⟨c₀ * a₀ * c₀⁻¹, (MonoidHom.normal_ker _).conj_mem a₀ h₀ c₀, by simp only [map_mul, map_inv]⟩

theorem conj_mem_lvl {V : Set (Pl K)} {m : ℕ} {a c : GA K M} (ha : a ∈ lvl V m) (hc : c ∈ lvl V 1) : c * a * c⁻¹ ∈ lvl V m := by
  obtain ⟨a₀, h₀, rfl⟩ := Subgroup.mem_map.1 ha
  obtain ⟨c₀, k₀, rfl⟩ := Subgroup.mem_map.1 hc
  exact Subgroup.mem_map.2 ⟨c₀ * a₀ * c₀⁻¹, conj_mem_cong h₀ k₀, by simp only [map_mul, map_inv]⟩

theorem part_of_mem_lvl {V : Set (Pl K)} {m : ℕ} {g : GA K M} (h : g ∈ lvl V m) : part V g = g := by
  obtain ⟨a, -, rfl⟩ := Subgroup.mem_map.1 h
  rw [part_part, Set.inter_self]

theorem isClosed_ball (v : Pl K) (a : v.adicCompletion K) : IsClosed {x : v.adicCompletion K | Valued.v x ≤ Valued.v a} := by
  simpa [Valuation.restrict_le_iff] using Valued.isClosed_closedBall (v.adicCompletion K) (Valued.v.restrict a)

theorem natVal_le_one (v : Pl K) (m : ℕ) : Valued.v ((m : ℕ) : v.adicCompletion K) ≤ 1 := by
  rw [← map_natCast (algebraMap K (v.adicCompletion K)) m]
  exact (IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _).trans_le (valuation_nat_le v m)

theorem mem_cong_ev {m : ℕ} {g : GA K M} : g ∈ cong m K M ↔ ∀ v i j,
    Valued.v (ev v ((g.val - 1) i j)) ≤ Valued.v ((m : ℕ) : v.adicCompletion K) ∧
    Valued.v (ev v ((g⁻¹.val - 1) i j)) ≤ Valued.v ((m : ℕ) : v.adicCompletion K) := by
  have e (v : Pl K) : v.valuation K m = Valued.v ((m : ℕ) : v.adicCompletion K) := by
    rw [← map_natCast (algebraMap K (v.adicCompletion K)) m]
    exact (IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _).symm
  refine ⟨fun h v i j => ⟨e v ▸ (mem_cong.1 h).2 i j v, e v ▸ (mem_cong.1 (inv_mem h)).2 i j v⟩, fun h => mem_cong.2 ⟨fun i j => ?_, fun i j v => ?_⟩⟩
  · have : (g⁻¹.val - 1) i j ∈ integralFiniteAdeles₈ K := fun v => by rw [ArtinSoluble.Z.K.Ad.val_eq]; exact (h v i j).2.trans (natVal_le_one v m)
    simpa using add_mem this (entry_mem_integers_of_mem_cong (cong 1 K M).one_mem i j)
  · rw [ArtinSoluble.Z.K.Ad.val_eq, e]; exact (h v i j).1

theorem mem_lvl_iff {V : Set (Pl K)} {m : ℕ} {g : GA K M} (fix : part V g = g) : g ∈ lvl V m ↔ g ∈ cong m K M :=
  ⟨fun h => by obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.1 h; exact part_mem_cong _ ha, fun h => Subgroup.mem_map.2 ⟨g, h, fix⟩⟩

variable (X : Side p K) (B : Blk N M K) (fin : B.V.Finite)

section lemmas
variable {R : Type} [CommRing R] [Algebra ℤ_[p] R] {S : Set (Pl K)} {δ : Fin N → (Af K)ˣ →* Rˣ}

theorem isTri_blockLeviEmbedding (κ : GA K M) : B.IsTri X (blockLeviEmbedding B fin κ) (part B.V κ) 1 := by
  have e := (blockLeviEmbedding_spec B fin).2
  refine isTri_iff.2 fun v => ?_
  by_cases h : v ∈ B.V
  swap; · simp [e, h, Matrix.blockTriangular_one, bl, dl, Blk.Has]
  have out (i j : Fin N) (n : ¬ (B.Has v i ∧ B.Has v j)) : (evG v (blockLeviEmbedding B fin κ)).val i j = (1 : Matrix (Fin N) (Fin N) (v.adicCompletion K)) i j := by
    rw [e, if_pos h]
    rcases not_and_or.1 n with n | n
    · simp [Matrix.mul_apply, fun k => show i ≠ B.idx v k from fun e => n (e ▸ has_idx h k)]
    · simp [Matrix.mul_apply, fun k => show B.idx v k ≠ j from fun e => n (e ▸ has_idx h k)]
  refine ⟨fun i j l => (out i j (lab_lt_lab_iff.1 l).2).trans (Matrix.one_apply_ne (lab_lt_lab_iff.1 l).1.ne'), Matrix.ext fun i j => ?_, fun i => ?_⟩
  · simp [h, bl, e, Matrix.mul_apply, Matrix.one_apply, (idx_mono B v).injective.eq_iff]
  · by_cases k : B.Has v i <;> simp [dl, k, out]

theorem prj_tri {b : Par.blockParabolicSubgroup₃ B} {g : GA K M} {t : Fin N → (Af K)ˣ} (h : B.IsTri X b g t) : blockProjection₃ X B fin b = g ∧ offBlockDiagonal X B fin b = t :=
  tri_unique (isTri_blockProjection X B fin b) h

theorem mem_stabAt_iff {J : Subgroup (GA K M)} {b : GA K N} : b ∈ stabAt X B fin S J ↔
    part Sᶜ b ∈ cong p K N ∧ ∃ h : part S b ∈ Par.blockParabolicSubgroup₃ B, blockProjection₃ X B fin ⟨_, h⟩ ∈ J := by
  constructor
  · rintro ⟨⟨-, c⟩, ⟨a, ha⟩, m, e⟩
    change a = part S b at e
    subst e
    exact ⟨c, ha, m⟩
  · rintro ⟨c, h, m⟩
    exact ⟨⟨h, c⟩, ⟨⟨_, h⟩, m, rfl⟩⟩

theorem evG_prjB_val (b : Par.blockParabolicSubgroup₃ B) (v) : (evG v (blockProjection₃ X B fin b)).val = bl B v (evG v b.1).val :=
  (isTri_iff.1 (isTri_blockProjection X B fin b) v).2.1

theorem conj_stabAt (le : B.V ⊆ S) {m : ℕ} {κ : GA K M} (hκ : κ ∈ lvl B.V 1) {b : GA K N}
    (hb : b ∈ stabAt X B fin S (lvl B.V m)) :
    ∃ h : blockLeviEmbedding B fin κ * b * (blockLeviEmbedding B fin κ)⁻¹ ∈ stabAt X B fin S (lvl B.V m),
      chiAt X B fin S R δ (lvl B.V m) ⟨_, h⟩ = chiAt X B fin S R δ (lvl B.V m) ⟨b, hb⟩ := by
  have tu : B.IsTri X (blockLeviEmbedding B fin κ) κ 1 := by simpa only [part_of_mem_lvl hκ] using isTri_blockLeviEmbedding X B fin κ
  have sS : part S (blockLeviEmbedding B fin κ) = blockLeviEmbedding B fin κ := ga_ext fun v => by
    rw [evalGL_part, ite_eq_left_iff]
    exact fun n => Units.ext (by simp [(blockLeviEmbedding_spec B fin).2, show v ∉ B.V from fun a => n (le a)])
  generalize blockLeviEmbedding B fin κ = u at tu sS
  have sC : part Sᶜ u = 1 := by rw [← sS, part_part, Set.compl_inter_self, part_empty]
  obtain ⟨c, h, q⟩ := (mem_stabAt_iff X B fin).1 hb
  have up : u ∈ Par.blockParabolicSubgroup₃ B := tri_mem tu
  obtain ⟨pu, du⟩ := prj_tri X B fin (b := ⟨u, up⟩) tu
  have hS : part S (u * b * u⁻¹) = u * part S b * u⁻¹ := by rw [map_mul, map_mul, map_inv, sS]
  have h' : part S (u * b * u⁻¹) ∈ Par.blockParabolicSubgroup₃ B := hS ▸ mul_mem (mul_mem up h) (inv_mem up)
  have es : (⟨_, h'⟩ : Par.blockParabolicSubgroup₃ B) = ⟨u, up⟩ * ⟨_, h⟩ * ⟨u, up⟩⁻¹ := Subtype.ext hS
  refine ⟨(mem_stabAt_iff X B fin).2 ⟨by simpa [sC] using c, h', ?_⟩, ?_⟩
  · rw [es, map_mul, map_mul, map_inv, pu]; exact conj_mem_lvl q hκ
  · show X.wt S δ (offBlockDiagonal X B fin ⟨_, h'⟩) * (Par.nu R X B (blockProjection₃ X B fin ⟨_, h'⟩))⁻¹ =
      X.wt S δ (offBlockDiagonal X B fin ⟨_, h⟩) * (Par.nu R X B (blockProjection₃ X B fin ⟨_, h⟩))⁻¹
    rw [es]
    simp only [map_mul, map_inv, pu, du, one_mul, inv_one, mul_one, mul_inv_cancel_comm]

theorem ev_nat' {v : Pl K} (g : GA K N) (i j : Fin N) :
    ev v ((X.nat g).val i j) = if v ∈ X.P then ev v (g⁻¹.val j i) else ev v (g.val i j) :=
  FlagStrata.ev_nat X g

def CongruenceEntryCondition (S : Set (Pl K)) (m : ℕ) (g : GA K N) (v : Pl K) (i j : Fin N) : Prop := RadicalEntryCondition X S B m v i j (ev v ((g.val - 1) i j))

theorem nat_mem' (lv : IsLev p S) (le : B.V ⊆ S) (m : ℕ) (g : GA K N) : X.nat g ∈ stabAt X B fin S (lvl B.V m) ↔
    (∀ v i j, CongruenceEntryCondition X B S m g v i j) ∧ ∀ v i j, CongruenceEntryCondition X B S m g⁻¹ v i j := by
  have blk {b : GA K N} (h : part S b ∈ Par.blockParabolicSubgroup₃ B) {v} (hv : v ∈ B.V) (i j : Fin M) :
      ev v (((blockProjection₃ X B fin ⟨_, h⟩).val - 1) i j) = ev v ((b.val - 1) (B.idx v i) (B.idx v j)) := by
    have := congrFun₂ (evG_prjB_val X B fin ⟨_, h⟩ v) i j
    simp only [bl, if_pos hv, evalGL_part, if_pos (le hv), Matrix.submatrix_apply, val_evalGL, Matrix.map_apply] at this
    simp [Matrix.sub_apply, this, Matrix.one_apply, (idx_mono B v).injective.eq_iff, apply_ite (ev v)]
  have fix (b : Par.blockParabolicSubgroup₃ B) : part B.V (blockProjection₃ X B fin b) = blockProjection₃ X B fin b := (isTri_blockProjection X B fin b).at_
  have off (g : GA K N) {v i j} (ne : i ≠ j) : ev v ((g.val - 1) i j) = ev v (g.val i j) := by simp [Matrix.one_apply_ne ne]
  have one {g : GA K N} (hm : X.nat g ∈ stabAt X B fin S (lvl B.V m)) (v i j) : CongruenceEntryCondition X B S m g v i j := by
    unfold CongruenceEntryCondition RadicalEntryCondition
    split_ifs with a k
    · obtain ⟨⟨i, rfl⟩, j, rfl⟩ := k.imp exists_idx exists_idx
      have bd {g : GA K N} (hm : X.nat g ∈ stabAt X B fin S (lvl B.V m)) (i j) :
          Valued.v (ev v (((X.nat g).val - 1) (B.idx v i) (B.idx v j))) ≤ Valued.v ((m : ℕ) : v.adicCompletion K) := by
        obtain ⟨-, h, q⟩ := (mem_stabAt_iff X B fin).1 hm
        exact blk h k.1.1 i j ▸ (mem_cong_ev.1 ((mem_lvl_iff (fix _)).1 q) v i j).1
      by_cases P : v ∈ X.P
      · have t := bd (g := g⁻¹) (by simpa using hm) j i
        simp only [Matrix.sub_apply, map_sub, ev_nat', if_pos P, inv_inv] at t
        simpa [Matrix.one_apply, eq_comm] using t
      · simpa [ev_nat', P, Matrix.one_apply] using bd hm i j
    · intro l
      have tri {g : GA K N} (hm : X.nat g ∈ stabAt X B fin S (lvl B.V m)) {i j : Fin N} (l : j < i) (k : ¬ (B.Has v i ∧ B.Has v j)) :
          ev v ((X.nat g).val i j) = 0 := by
        obtain ⟨-, h, -⟩ := (mem_stabAt_iff X B fin).1 hm
        have := h v (lab_lt_lab_iff.2 ⟨l, k⟩)
        rwa [val_evalGL, Matrix.map_apply, ev_part', if_pos a] at this
      unfold Low at l
      split_ifs at l with P
      · have t := tri (g := g⁻¹) (by simpa using hm) l fun c => k c.symm
        rw [ev_nat', if_pos P, inv_inv] at t
        rwa [off g l.ne]
      · rw [off g l.ne']; simpa [ev_nat', P] using tri hm l k
    · have := entry_mem_integers_of_mem_cong ((mem_stabAt_iff X B fin).1 hm).1 i j v
      rw [ArtinSoluble.Z.K.Ad.val_eq, ev_part', if_pos (Set.mem_compl a), ev_nat', if_neg (HeckeOperators.notMem_P X lv a)] at this
      simp only [Matrix.sub_apply, map_sub]
      refine (Valuation.map_sub _ _ _).trans (max_le this ?_)
      by_cases e : i = j <;> simp [Matrix.one_apply, e]
  refine ⟨fun hm => ⟨one hm, one (by simpa using hm)⟩, fun ⟨h, k⟩ => (mem_stabAt_iff X B fin).2 ?_⟩
  have tri : part S (X.nat g) ∈ Par.blockParabolicSubgroup₃ B := fun v i j l => by
    obtain ⟨l, n⟩ := lab_lt_lab_iff.1 l
    rw [val_evalGL, Matrix.map_apply, ev_part', ev_nat', if_neg l.ne']
    split_ifs with a P
    · have := k v j i
      simp only [CongruenceEntryCondition, RadicalEntryCondition, if_pos a, if_neg (fun c => n (And.symm c) : ¬ (B.Has v j ∧ B.Has v i))] at this
      rw [← off g⁻¹ l.ne]; exact this ((if_pos P).mpr l)
    · have := h v i j
      simp only [CongruenceEntryCondition, RadicalEntryCondition, if_pos a, if_neg n] at this
      rw [← off g l.ne']; exact this ((if_neg P).mpr l)
    · rfl
  refine ⟨?_, tri, (mem_lvl_iff (fix _)).2 ?_⟩
  · have int {g : GA K N} (h : ∀ v i j, CongruenceEntryCondition X B S m g v i j) (i j) : (part Sᶜ (X.nat g)).val i j ∈ integralFiniteAdeles₈ K := fun v => by
      rw [ArtinSoluble.Z.K.Ad.val_eq, ev_part']
      split_ifs with a
      · rw [ev_nat', if_neg (HeckeOperators.notMem_P X lv a), show g.val i j = (g.val - 1) i j + (1 : Matrix (Fin N) (Fin N) (Af K)) i j by simp, map_add]
        have := h v i j
        simp only [CongruenceEntryCondition, RadicalEntryCondition, if_neg (show v ∉ S from a)] at this
        refine (Valuation.map_add _ _ _).trans (max_le this ?_)
        by_cases e : i = j <;> simp [Matrix.one_apply, e]
      all_goals simp
    simpa only [part_part, Set.inter_self] using part_mem_cong_of_tame (T := Sᶜ) (fun v h k => h (lv.wild k))
      (mem_cong_one.2 ⟨int h, by simpa only [map_inv] using int k⟩)
  · have bd {g : GA K N} (h : ∀ v i j, CongruenceEntryCondition X B S m g v i j) (k : ∀ v i j, CongruenceEntryCondition X B S m g⁻¹ v i j) (t : part S (X.nat g) ∈ Par.blockParabolicSubgroup₃ B) (v : Pl K) (i j) :
        Valued.v (ev v (((blockProjection₃ X B fin ⟨_, t⟩).val - 1) i j)) ≤ Valued.v ((m : ℕ) : v.adicCompletion K) := by
      by_cases hv : v ∈ B.V
      · rw [blk t hv]
        have both := And.intro (has_idx (B := B) hv i) (has_idx (B := B) hv j)
        by_cases P : v ∈ X.P
        · have := k v (B.idx v j) (B.idx v i)
          simp only [CongruenceEntryCondition, RadicalEntryCondition, if_pos (le hv), if_pos both.symm] at this
          simpa [ev_nat', P, Matrix.one_apply, eq_comm] using this
        · have := h v (B.idx v i) (B.idx v j)
          simp only [CongruenceEntryCondition, RadicalEntryCondition, if_pos (le hv), if_pos both] at this
          simpa [ev_nat', P, Matrix.one_apply] using this
      · have := congrFun₂ (evG_prjB_val X B fin ⟨_, t⟩ v) i j
        simp only [bl, if_neg hv, val_evalGL, Matrix.map_apply] at this
        simp [Matrix.sub_apply, this, Matrix.one_apply, apply_ite (ev v)]
    refine mem_cong_ev.2 fun v i j => ⟨bd h k tri v i j, ?_⟩
    have e : (blockProjection₃ X B fin ⟨_, tri⟩)⁻¹ = blockProjection₃ X B fin ⟨_, show part S (X.nat g⁻¹) ∈ Par.blockParabolicSubgroup₃ B by simpa using inv_mem tri⟩ := by
      rw [← map_inv]; exact congrArg _ (Subtype.ext (by simp))
    rw [e]
    exact bd k (by simpa using h) _ v i j

variable (T : Fin N → Set (Pl K))

theorem ev_unipotent_sub_one {v : Pl K} (q) (i j : Fin N) :
    ev v (((un (prj_sq T) q).1.val - 1) i j) = if v ∈ T i ∧ v ∉ T j then ev v (q i j) else 0 := by
  rw [Matrix.sub_apply, map_sub, ev_unipotent_entry]
  by_cases e : i = j <;> by_cases a : v ∈ T i <;> by_cases b : v ∈ T j <;> simp_all [Matrix.one_apply]

theorem toCell_unipotent (q z) : (toCell' X S B T (un _ q)).1 z = idem (blockCoordinatePlaces X S B T z) * q z.1 z.2 := ev_ext fun v => by
  by_cases h : v ∈ blockCoordinatePlaces X S B T z
  · simp only [toCell', map_mul, ev_unipotent_entry, if_pos h.1]
  · simp [toCell', ev_idem, h]

theorem triv_nat (lv : IsLev p S) (le : B.V ⊆ S) (J : Subgroup (GA K M)) (q) (h : X.nat (un (prj_sq T) q).1 ∈ stabAt X B fin S J) :
    chiAt X B fin S R δ J ⟨_, h⟩ = 1 := by
  have mul : ∀ b : Par.blockParabolicSubgroup₃ B, b.1 = part S (X.nat (un (prj_sq T) q).1) →
      offBlockDiagonal X B fin b = 1 ∧ Par.nu R X B (blockProjection₃ X B fin b) = 1 := by
    intro b e
    have t := isTri_iff.1 (isTri_blockProjection X B fin b)
    have ent (v i j) : (evG v b.1).val i j = if v ∈ S then (if v ∈ X.P then ev v ((un (prj_sq T) q).1⁻¹.val j i)
        else ev v ((un (prj_sq T) q).1.val i j)) else if i = j then 1 else 0 := by
      rw [e, val_evalGL, Matrix.map_apply, ev_part', ev_nat']
    simp only [← Subgroup.coe_inv, ← AddChar.map_neg_eq_inv, ev_unipotent_entry] at ent
    have one (v i) : (evG v b.1).val i i = 1 := by
      rw [ent]
      by_cases hT : v ∈ T i <;> simp [hT]
    have zero (v i j) (ne : i ≠ j) (n : ¬ if v ∈ X.P then (v ∈ T j ∧ v ∉ T i) else (v ∈ T i ∧ v ∉ T j)) : (evG v b.1).val i j = 0 := by
      rw [ent]
      by_cases hP : v ∈ X.P <;> simp only [hP, if_true, if_false] at n ⊢ <;> simp [n, ne, ne.symm]
    constructor
    · refine funext fun i => idele_ext fun v => localValue_eq_iff.1 (((t v).2.2 i).trans ?_)
      simp [dl, one]
    · rw [nu_eq X fin]
      refine Finset.prod_eq_one fun v hv => ?_
      rw [fin.mem_toFinset] at hv
      have d : (evG v (blockProjection₃ X B fin b)).val.det = 1 := by
        rw [(t v).2.1, bl, if_pos hv]
        let c : Fin M → ℕ := fun i => if v ∈ T (B.idx v i) then (if v ∈ X.P then 1 else 0) else (if v ∈ X.P then 0 else 1)
        have bt : ((evG v b.1).val.submatrix (B.idx v) (B.idx v)).BlockTriangular c := fun i j l => by
          refine zero v _ _ (fun e => absurd l ((congrArg c ((idx_mono B v).injective e)).le.not_gt)) fun n => ?_
          simp only [c] at l
          by_cases hP : v ∈ X.P <;> simp_all
        rw [bt.det]
        refine Finset.prod_eq_one fun a _ => ?_
        suffices ((evG v b.1).val.submatrix (B.idx v) (B.idx v)).toSquareBlock c a = 1 by rw [this, Matrix.det_one]
        refine Matrix.ext fun ⟨i, hi⟩ ⟨j, hj⟩ => ?_
        have hij : c i = c j := hi.trans hj.symm
        simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.submatrix_apply, Matrix.one_apply, Subtype.mk.injEq]
        split_ifs with eq
        · subst eq; exact one v _
        · refine zero v _ _ ((idx_mono B v).injective.ne eq) fun n => ?_
          simp only [c] at hij
          by_cases hP : v ∈ X.P <;> simp_all
      have : part {v} (X.cls (blockProjection₃ X B fin b)) = 1 := idele_ext fun w => by
        rw [evalUnits_part, map_one, ite_eq_right_iff]
        intro hw
        rw [Set.mem_singleton_iff.1 hw, evalUnits_cls, show (evG v (blockProjection₃ X B fin b)).det = 1 from Units.ext d, inv_one, ite_self]
      simp [eps, this]
  obtain ⟨d, n⟩ := mul (stabToParabolic X B fin S J ⟨_, h⟩) rfl
  simp [chiAt, d, n]

theorem isPar_nat (le : B.V ⊆ S) (lv : IsLev p S) (m : ℕ) :
    ArtinAllFields.Cx.FlagStrata.IsPar (chiAt X B fin S R δ (lvl B.V m)) (X.nat.comp (parab (prj_sq T)).subtype) (lev (prj_sq T)) (ofCell' X S B T)
      (toCell' X S B T) (cellLattice X S B T m) where
  cν := (continuous_nat X).comp continuous_subtype_val
  continuousLevi := continuous_lev _
  cn := (continuous_unipotent₃ _).comp (continuous_matrix fun i j => (continuous_apply (i, j)).comp continuous_subtype_val)
  cpr := (continuous_pi fun z => ((Units.continuous_val.comp continuous_subtype_val).matrix_elem _ _).const_mul _).subtype_mk _
  lev_lev := lev_lev _
  lev_mem x hm := by
    have ok (x : parab (prj_sq T)) (h : ∀ v i j, CongruenceEntryCondition X B S m x.1 v i j) (v i j) : CongruenceEntryCondition X B S m (lev _ x).1 v i j := by
      have e : ev v (((lev (prj_sq T) x).1.val - 1) i j) =
          if (v ∈ T i ↔ v ∈ T j) then ev v ((x.1.val - 1) i j) else 0 := by
        rw [Matrix.sub_apply, map_sub, Matrix.sub_apply, map_sub, val_lev', ]
        have hx : ∀ w, w ∈ T j → w ∉ T i → ev w (x.1.val i j) = 0 := fun w a b => by
          have := congrArg (fun y => ev w (y i j)) x.2.1
          simpa [prj, ev_idem, a, b] using this.symm
        by_cases a : v ∈ T i <;> by_cases b : v ∈ T j <;> by_cases c : i = j <;> simp_all [prj, ev_idem]
      unfold CongruenceEntryCondition
      rw [e]
      split_ifs with c
      · exact h v i j
      · unfold RadicalEntryCondition; split_ifs <;> simp
    rw [MonoidHom.comp_apply, Subgroup.subtype_apply, nat_mem' X B fin lv le, ← Subgroup.coe_inv] at hm ⊢
    rw [← map_inv]
    exact hm.imp (ok x) (ok x⁻¹)
  lev_n _ := levi_unipotent _ _
  proj_section_eq q := Subtype.ext (funext fun z => (toCell_unipotent X B T _ z).trans (q.2 z))
  projMul x y a b := by
    obtain ⟨x, rfl⟩ := exists_unipotent_of_levi_eq_one _ a
    obtain ⟨y, rfl⟩ := exists_unipotent_of_levi_eq_one _ b
    exact Subtype.ext (funext fun z => by simp only [← AddChar.map_add_eq_mul, Submodule.coe_add, Pi.add_apply, toCell_unipotent, Matrix.add_apply, mul_add])
  mem x a := by
    obtain ⟨q, rfl⟩ := exists_unipotent_of_levi_eq_one _ a
    have ok (q) : (∀ v i j, CongruenceEntryCondition X B S m (un (prj_sq T) q).1 v i j) ↔ toCell' X S B T (un _ q) ∈ cellLattice X S B T m := by
      show _ ↔ ∀ z, ∀ v ∈ blockCoordinatePlaces X S B T z, RadicalEntryCondition X S B m v z.1 z.2 (ev v ((toCell' X S B T (un _ q)).1 z))
      refine ⟨fun h z v hv => ?_, fun h v i j => ?_⟩
      · have := h v z.1 z.2
        rw [CongruenceEntryCondition, ev_unipotent_sub_one, if_pos hv.1] at this
        simpa [toCell_unipotent, ev_idem, hv] using this
      · rw [CongruenceEntryCondition, ev_unipotent_sub_one]
        by_cases hv : v ∈ blockCoordinatePlaces X S B T (i, j)
        · rw [if_pos hv.1]
          simpa [toCell_unipotent, ev_idem, hv] using h (i, j) v hv
        · simp only [blockCoordinatePlaces, Set.mem_setOf_eq] at hv
          split_ifs with c
          · unfold RadicalEntryCondition; split_ifs <;> simp_all
          · unfold RadicalEntryCondition; split_ifs <;> simp
    rw [MonoidHom.comp_apply, Subgroup.subtype_apply, nat_mem' X B fin lv le, ← Subgroup.coe_inv, ← AddChar.map_neg_eq_inv, ok, ok]
    refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
    rwa [show toCell' X S B T (un _ (-q)) = -toCell' X S B T (un _ q) from Subtype.ext (funext fun z => by simp [toCell_unipotent]), neg_mem_iff]
  triv x a h := by
    obtain ⟨q, rfl⟩ := exists_unipotent_of_levi_eq_one _ a
    exact triv_nat X B fin T lv le _ q h
  compact := by
    have cl : IsClosed {x : _ → Af K | ∀ z, idem (blockCoordinatePlaces X S B T z) * x z = x z} := by
      rw [Set.setOf_forall]; exact isClosed_iInter fun z => isClosed_eq ((continuous_apply z).const_mul _) (continuous_apply z)
    have co := cl.isClosedEmbedding_subtypeVal.isCompact_preimage (Adic.co_lat (K := K) (J := Fin N × Fin N)).1
    refine co.of_isClosed_subset ?_ fun q hq => Adic.mem_lat.2 fun z v => ?_
    · show IsClosed {q : cell' X S B T | ∀ z, ∀ v ∈ blockCoordinatePlaces X S B T z, RadicalEntryCondition X S B m v z.1 z.2 (ev v (q.1 z))}
      simp only [Set.setOf_forall]
      refine isClosed_iInter fun z => isClosed_iInter fun v => isClosed_iInter fun hv => ?_
      have c : Continuous fun q : cell' X S B T => ev v (q.1 z) :=
        (RestrictedProduct.continuous_eval v).comp ((continuous_apply z).comp continuous_subtype_val)
      unfold RadicalEntryCondition
      split_ifs with a k
      · exact (isClosed_ball v ((m : ℕ) : v.adicCompletion K)).preimage c
      · simp only [hv.2 a |>.resolve_right k, forall_const]
        exact isClosed_eq c continuous_const
      · have := (isClosed_ball v (1 : v.adicCompletion K)).preimage c
        rw [map_one] at this
        exact this
    · rw [ArtinSoluble.Z.K.Ad.val_eq]
      by_cases hv : v ∈ blockCoordinatePlaces X S B T z
      · have := hq z v hv
        unfold RadicalEntryCondition at this
        split_ifs at this with a k
        · exact this.trans (natVal_le_one v m)
        · simp [this ((hv.2 a).resolve_right k)]
        · exact this
      · rw [← q.2 z]; simp [ev_idem, hv]

end lemmas

section statements
variable {R : Type} [CommRing R] [IsSt p R] [Algebra ℤ_[p] R] {S : Set (Pl K)} {δ : Fin N → (Af K)ˣ →* Rˣ}

theorem isPar' (hδ : IsChar p S δ) (le : B.V ⊆ wild p K) (lv : IsLev p S) (T : Fin N → Set (Pl K)) (m : ℕ) (hm : m ≠ 0)
    (κ : GA K M) (hκ : κ ∈ lvl B.V 1) :
    ArtinAllFields.Cx.FlagStrata.IsPar (chiAt X B fin S R δ (lvl B.V m)) (nuK X B fin T κ) (lev (prj_sq T)) (ofCell' X S B T) (toCell' X S B T) (cellLattice X S B T m) := by
  have le' : B.V ⊆ S := le.trans lv.wild
  have b := isPar_nat X B fin (R := R) (δ := δ) T le' lv m
  have e (x) : nuK X B fin T κ x = (blockLeviEmbedding B fin κ)⁻¹ * X.nat x.1 * blockLeviEmbedding B fin κ := by simp [nuK, MulAut.conj_apply]
  have e' (x) : nuK X B fin T κ x = blockLeviEmbedding B fin κ⁻¹ * X.nat x.1 * (blockLeviEmbedding B fin κ⁻¹)⁻¹ := by rw [e, map_inv, inv_inv]
  have iff (x) : nuK X B fin T κ x ∈ stabAt X B fin S (lvl B.V m) ↔ X.nat x.1 ∈ stabAt X B fin S (lvl B.V m) := by
    refine ⟨fun h => ?_, fun h => e' x ▸ (conj_stabAt X B fin (R := R) (δ := δ) le' (inv_mem hκ) h).1⟩
    obtain ⟨h', -⟩ := conj_stabAt X B fin (R := R) (δ := δ) le' hκ h
    simpa [e, mul_assoc] using h'
  exact {
    cν := by
      have : Continuous fun x : parab (prj_sq T) => (blockLeviEmbedding B fin κ)⁻¹ * X.nat x.1 * blockLeviEmbedding B fin κ := (b.cν.const_mul _).mul_const _
      simpa only [← e] using this
    continuousLevi := b.continuousLevi
    cn := b.cn
    cpr := b.cpr
    lev_lev := b.lev_lev
    lev_mem := fun x h => (iff _).2 (b.lev_mem x ((iff x).1 h))
    lev_n := b.lev_n
    proj_section_eq := b.proj_section_eq
    projMul := b.projMul
    mem := fun x a => (iff x).trans (b.mem x a)
    triv := fun x a h => by
      have h0 := (iff x).1 h
      obtain ⟨h', c⟩ := conj_stabAt X B fin (R := R) (δ := δ) le' (inv_mem hκ) h0
      refine (congrArg _ (Subtype.ext (e' x))).trans (c.trans (b.triv x a h0))
    compact := b.compact }

end statements
end ArtinAllFieldsProofs.StrataBlockAnnihilation
