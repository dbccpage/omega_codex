import Gln.ArtinConjecture.AllFields.EveryField.Operators.StandardFlagCohomology.SupportFlags
import Gln.ArtinConjecture.AllFields.EveryField.Operators.StandardFlagCohomology.ShrinkingSupports
noncomputable section
open scoped Classical
open Matrix Module
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.Op.StandardFlagCohomology
open Ch ArtinAllFields.Cx EndAndLeviPositions
variable {p j N a b a₀ : ℕ} {k K R : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [CommRing R] {𝒜 ℬ D D' : Set ℕ}

variable (K N) in
abbrev GG := GeneralLinearOver K N × GeneralLinearOver K N

scoped instance actMat : MulAction (GG N K) (Mat K N N) where
  smul := move .univ
  one_smul _ := MayerVietoris₅.move_one
  mul_smul γ δ _ := MayerVietoris₅.move_mul γ δ

scoped instance : SMul (GG N K) (Mat K N N) := actMat.toSMul
scoped instance : ContinuousConstSMul (GG N K) (Mat K N N) := ⟨MayerVietoris₅.continuous_move⟩

scoped instance : SecondCountableTopology (Mat K N N) := by
  have : Countable K := (finBasis ℚ K).equivFun.injective.countable
  have := (ArtinSoluble.Z.K.Ad.dense_diag (k := K) (n := Fin N)).separableSpace'
  have := (ArtinSoluble.Z.K.Ad.hasBasis_box (0 : Fin N → Af K)).isCountablyGenerated
  have H (A : Type) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [TopologicalSpace.SeparableSpace A]
      [(nhds (0 : A)).IsCountablyGenerated] : SecondCountableTopology A :=
    let := IsTopologicalAddGroup.rightUniformSpace A
    have : (_root_.uniformity A).IsCountablyGenerated := Filter.comap.isCountablyGenerated ..
    UniformSpace.secondCountable_of_separable A
  have := H (Fin N → Af K)
  exact inferInstanceAs (SecondCountableTopology (Fin N → Fin N → Af K))

scoped instance actSub : MulAction (GG N K) (Submodule k (SquareMatrix₁₃ N K)) where
  smul γ U := U.map (LinearMap.mulLeftRight k (γ.2.val, γ.1⁻¹.val))
  one_smul _ := by ext; simp [HSMul.hSMul]
  mul_smul γ δ _ := by ext; simp [HSMul.hSMul, mul_assoc, -coe_units_inv]

scoped instance actPair : MulAction (GG N K) (CoordSubspace K N × CoordSubspace K N) where
  smul γ F := (F.1.map γ.1.val.mulVecLin, F.2.map γ.2.val.mulVecLin)
  one_smul _ := by simp [HSMul.hSMul]
  mul_smul γ δ _ := by simp [HSMul.hSMul, Submodule.map_comp]

def mv (γ : GG N K) (l : SquareMatrix₁₃ N K) : SquareMatrix₁₃ N K := γ.2.val * l * γ.1⁻¹.val

def Split (F : CoordSubspace K N × CoordSubspace K N) (U : Submodule k (SquareMatrix₁₃ N K)) : Prop := ∀ l ∈ U, ∃ l' ∈ U, l' ∈ parab (⊤, F.2) ∧ l - l' ∈ parab (F.1, ⊥)

section
variable (γ : GG N K) {F : CoordSubspace K N × CoordSubspace K N} {U : Submodule k (SquareMatrix₁₃ N K)} {l : SquareMatrix₁₃ N K}

theorem mv_parab (h : l ∈ parab F) : mv γ l ∈ parab (γ • F) := by
  rintro _ ⟨x, m, rfl⟩; exact ⟨_, h x m, by simp [mv, -coe_units_inv]⟩

theorem mv_top (h : l ∈ parab (⊤, F.2)) : mv γ l ∈ parab (⊤, (γ • F).2) := fun x _ => mv_parab γ h x ⟨γ.1⁻¹.val *ᵥ x, trivial, by simp [-coe_units_inv]⟩
theorem mv_bot (h : l ∈ parab (F.1, ⊥)) : mv γ l ∈ parab ((γ • F).1, ⊥) := fun x m => (Submodule.map_bot γ.2.val.mulVecLin).le (mv_parab γ h x m)
theorem mv_nilrad (h : l ∈ nilrad F) : mv γ l ∈ nilrad (γ • F) := ⟨mv_bot γ h.1, mv_top γ h.2⟩

theorem Btw.smul (h : Btw F U) : Btw (γ • F) (γ • U) :=
  ⟨fun l m => ⟨mv γ⁻¹ l, h.1 (by simpa using mv_nilrad γ⁻¹ m), by simp [mv, mul_assoc, -coe_units_inv]⟩, by rintro _ ⟨l, m, rfl⟩; exact mv_parab γ (h.2 m)⟩

theorem Split.smul (h : Split F U) : Split (γ • F) (γ • U) := by
  rintro _ ⟨l, m, rfl⟩
  obtain ⟨l', m, a, b⟩ := h l m
  exact ⟨_, ⟨l', m, rfl⟩, mv_top γ a, by rw [← map_sub]; exact mv_bot γ b⟩

theorem near_smul {T} {y : Mat K N N} : Near T (parab (γ • F)) (γ • y) ↔ Near T (parab F) y := by
  have (γ : GG N K) (F) (y : Mat K N N) : Near T (parab F) y → Near T (parab (γ • F)) (γ • y) := MayerVietoris₅.near_move γ (Set.subset_univ _) fun _ => mv_parab γ
  exact ⟨fun h => by simpa using this γ⁻¹ _ _ h, this γ F y⟩
end

variable (N K) in
def st (a : ℕ) : CoordSubspace K N × CoordSubspace K N := (stp N K a, stp N K a)

def par (𝒜 : Set ℕ) : Subgroup (GG N K) := ⨅ a ∈ 𝒜, MulAction.stabilizer _ (st N K a)

theorem mem_par {γ : GG N K} : γ ∈ par 𝒜 ↔ ∀ a ∈ 𝒜, γ • st N K a = st N K a := by simp [par]

variable (p j N k K) in
def area (a₀ : ℕ) (ℬ : Set ℕ) : Area (GG N K) (MatrixSiteVertex k K N) (Mat K N N) where
  H := par (insert a₀ ℬ)
  vx := ⟨{v | v.1 • st N K a₀ = st N K a₀ ∧ (∀ a ∈ insert a₀ ℬ, Btw (st N K a) v.2) ∧ Split (st N K a₀) v.2}, fun γ v ⟨a, b, c⟩ =>
    have h := mem_par.1 γ.2
    ⟨(mul_smul γ.1 v.1 _).trans (by rw [a, h _ (.inl rfl)]), fun a m => h a m ▸ (b a m).smul γ.1, h _ (.inl rfl) ▸ c.smul γ.1⟩⟩
  O := ⟨{y ∈ dom p j K N | ∀ a ∈ ℬ, ¬ Near (wild p K) (parab (st N K a)) y}, fun γ y h =>
    ⟨MayerVietoris₅.move_mem_dom γ.1 h.1, fun a m n => h.2 a m ((near_smul γ.1).1 (by rwa [mem_par.1 γ.2 a (.inr m)]))⟩⟩

variable (p j) in
def sup (D : Set ℕ) (s : List (MatrixSiteVertex k K N)) : Set (Mat K N N) := {y | Has p j (⨆ v ∈ s, v.2) y ∧ Kills j (⨅ v ∈ s, v.2) y ∧
  ∀ F : CoordSubspace K N × CoordSubspace K N, finrank K F.1 ∈ D → (∀ v ∈ s, Btw F v.2) → Near (wild p K) (parab F) y}

theorem stp_eq_top_of_le (h : N ≤ a) : stp N K a = ⊤ := top_unique fun _ _ => mem_stp_iff_apply_eq_zero.2 (by omega)
theorem stp_zero_eq_bot : stp N K 0 = ⊥ := bot_unique fun _ h => funext fun i => mem_stp_iff_apply_eq_zero.1 h i (by simp)

section
variable [Fact p.Prime] [Fact j.Prime] {χ : GG N K →* R}

variable (p j N k K a₀ D) in
theorem ok (fin : ℬ.Finite) : (area p j N k K a₀ ℬ).Ok (sup p j D) := by
  have o : IsOpen ((area p j N k K a₀ ℬ).O : Set (Mat K N N)) := MayerVietoris₅.isOpen_dom.inter
    (isOpen_iff_eventually.2 fun y h => fin.eventually_all.2 fun a m => MayerVietoris₅.isClosed_near.compl_mem_nhds (h a m))
  have i (γ : GG N K) (s : List (MatrixSiteVertex k K N)) (y) (h : y ∈ sup p j D s) : γ • y ∈ sup p j D (s.map (γ • ·)) := by
    refine ⟨MayerVietoris₅.near_mono (SetLike.coe_mono (Submodule.map_le_iff_le_comap.2 (iSup₂_le fun v m => Submodule.map_le_iff_le_comap.1
      (le_iSup₂_of_le (γ • v) (List.mem_map_of_mem m) le_rfl)))) (MayerVietoris₅.has_move γ (Set.subset_univ _) h.1),
      MayerVietoris₅.kills_anti (fun l m => ?_) (MayerVietoris₅.kills_move γ (Set.subset_univ _) h.2.1), (MulAction.surjective γ).forall.2 fun F d b => (near_smul γ).2 (h.2.2 F ?_ fun v m => ?_)⟩
    · refine ⟨mv γ⁻¹ l, ?_, by simp [mv, mul_assoc, -coe_units_inv]⟩
      simp only [SetLike.mem_coe, Submodule.mem_iInf, List.forall_mem_map] at m ⊢
      exact fun v h => (inv_smul_smul γ v.2).le ⟨l, m v h, rfl⟩
    · rwa [← (GeneralLinearGroup.toLin γ.1).toLinearEquiv.finrank_map_eq]
    · simpa using (b _ (List.mem_map_of_mem m)).smul γ⁻¹
  refine ⟨fun γ v h => mul_eq_right.1 (congrArg Prod.fst h), fun s t l y h => ⟨MayerVietoris₅.near_mono (SetLike.coe_mono (biSup_mono l)) h.1, MayerVietoris₅.kills_anti (biInf_mono l) h.2.1,
    fun F d b => h.2.2 F d fun v m => b v (l m)⟩, fun γ s y => ⟨fun h => by simpa [Function.comp_def] using i γ⁻¹ _ _ h, i γ s y⟩, o,
    fun s => isOpen_iff_eventually.2 fun y h => (o.eventually_mem h.1).and (Filter.not_frequently.1 fun f => h.2 ⟨?_, not_not.1 fun n => ?_, fun F d b => ?_⟩)⟩
  · exact (f.mono fun _ h => h.1).mem_of_closed MayerVietoris₅.isClosed_near
  · exact f (((MayerVietoris₅.isOpen_not_kills (p := p)).eventually_mem ⟨h.1.1, n⟩).mono fun _ a b => a.2 b.2.1)
  · exact (f.mono fun _ h => h.2.2 F d b).mem_of_closed MayerVietoris₅.isClosed_near

theorem to_of {ℬ'} (h : ℬ ⊆ ℬ') (d : D' ⊆ D) : To ((area p j N k K a₀ ℬ).site (sup p j D) χ) ((area p j N k K a₀ ℬ').site (sup p j D') χ) :=
  ⟨fun _ l v m => ⟨(l v m).1, fun a n => (l v m).2.1 a (n.imp_right (h ·)), (l v m).2.2⟩, fun _ o => ⟨o.1, fun a m => o.2 a (h m)⟩,
    fun _ _ z => ⟨z.1, z.2.1, fun F m => z.2.2 F (d m)⟩, Set.image_mono fun _ g => mem_par.2 fun a n => mem_par.1 g a (n.imp_right (h ·))⟩

theorem cut (fin : ℬ.Finite) (le : a ≤ N) : (area p j N k K a₀ ℬ).Cut (area p j N k K a₀ (insert a ℬ)) (sup p j D) (sup p j (insert a D)) χ := by
  have al {P : ℕ → Prop} (h : P a) (k : ∀ b ∈ insert a₀ ℬ, P b) : ∀ b ∈ insert a₀ (insert a ℬ), P b := by simp_all
  have me : a ∈ insert a₀ (insert a ℬ) := by simp
  refine ⟨ok _ _ _ _ _ _ _ fin, (ok _ _ _ _ _ _ D (fin.insert a)).isOpen, to_of (by simp) subset_rfl, fun s l => Set.disjoint_left.2 fun y o z =>
    o.2 a (.inl rfl) (z.2.2 _ (.inl (finrank_standardStep le)) fun v m => (l v m).2.1 a me), fun s ne l y o z n => ?_, fun s ne l y o z γ g l' => ?_⟩
  · obtain ⟨F, d, b, n⟩ : ∃ F : CoordSubspace K N × CoordSubspace K N, finrank K F.1 = a ∧ (∀ v ∈ s, Btw F v.2) ∧ ¬ Near (wild p K) (parab F) y := by
      contrapose! n; exact ⟨z.1, z.2.1, fun F m => m.elim (n F) (z.2.2 F)⟩
    have ch : IsChain (· ≤ ·) {F | ∀ v ∈ s, Btw F v.2} := fun _ b _ b' _ => btw_total o.1 z.1 z.2.1 b ne b'
    obtain ⟨γ, h⟩ : ∃ γ : GG N K, ∀ F, (∀ v ∈ s, Btw F v.2) → γ • F = st N K (finrank K F.1) := by
      obtain ⟨γ, h⟩ := exists_adapted (monotone_fst.isChain_image ch)
      obtain ⟨δ, k⟩ := exists_adapted (monotone_snd.isChain_image ch)
      exact ⟨(γ, δ)⁻¹, fun F b => inv_smul_eq_iff.2 (.symm (Prod.ext (h _ ⟨F, b, rfl⟩) (by rw [(btw_rank o.1 z.1 z.2.1 b).2]; exact k _ ⟨F, b, rfl⟩)))⟩
    have g (b) (m : b ∈ insert a₀ ℬ) : γ • st N K b = st N K b := (h _ fun v k => (l v k).2.1 b m).trans (by
      change st N K (finrank K (stp N K b)) = _
      obtain l | l := le_total b N
      · rw [finrank_standardStep l]
      · rw [stp_eq_top_of_le l]; simp [st, stp_eq_top_of_le, l])
    have e := d ▸ h F b
    exact ⟨γ, mem_par.2 g, fun v m => have t := (area p j N k K a₀ ℬ).vx.smul_mem ⟨γ, mem_par.2 g⟩ (l v m); ⟨t.1, al (e ▸ (b v m).smul γ) t.2.1, t.2.2⟩,
      ((area p j N k K a₀ ℬ).O.smul_mem ⟨γ, mem_par.2 g⟩ o).imp_right fun t => Set.forall_mem_insert.2 ⟨by rwa [← e, near_smul], t⟩⟩
  refine mem_par.2 (al (eq_inv_smul_iff.1 ?_) (mem_par.1 g))
  have b (v m) := (l v m).2.1 a me
  have b' (v : MatrixSiteVertex k K N) (m : v ∈ s) : Btw (γ⁻¹ • st N K a) v.2 := by simpa using ((l' v m).2.1 a me).smul γ⁻¹
  have e : finrank K (γ⁻¹ • st N K a).1 = finrank K (st N K a).1 := (GeneralLinearGroup.toLin γ⁻¹.1).toLinearEquiv.finrank_map_eq _
  have e' := (btw_rank o.1 z.1 z.2.1 b').2.symm.trans (e.trans (btw_rank o.1 z.1 z.2.1 b).2)
  obtain h | h := btw_total o.1 z.1 z.2.1 b ne b'
  · exact Prod.ext (Submodule.eq_of_le_of_finrank_eq h.1 e.symm) (Submodule.eq_of_le_of_finrank_eq h.2 e'.symm)
  · exact .symm (Prod.ext (Submodule.eq_of_le_of_finrank_eq h.1 e) (Submodule.eq_of_le_of_finrank_eq h.2 e'))
end

def Root (𝒜 : Set ℕ) (r c : Fin N) : Prop := ∃ a ∈ 𝒜, r.1 < a ∧ a ≤ c.1

variable (k) in
def off (S : Fin N → Fin N → Prop) : Submodule k (SquareMatrix₁₃ N K) where
  carrier := {l | ∀ r c, S r c → l r c = 0}
  zero_mem' := by simp
  add_mem' := by simp +contextual
  smul_mem' := by simp +contextual

variable (k) in
def upper (𝒜 : Set ℕ) : Submodule k (SquareMatrix₁₃ N K) := off k fun r c => Root 𝒜 c r

variable {l : SquareMatrix₁₃ N K} {U : Submodule k (SquareMatrix₁₃ N K)}

theorem mem_parab : l ∈ parab (stp N K a, stp N K b) ↔ ∀ r c : Fin N, c.1 < a → b ≤ r.1 → l r c = 0 := by
  change stp N K a ≤ (stp N K b).comap l.mulVecLin ↔ _
  rw [standardStep_eq_span, Submodule.span_le]; simp [Set.subset_def, mem_stp_iff_apply_eq_zero]; grind

theorem mem_nilrad : l ∈ nilrad (st N K a) ↔ ∀ r c : Fin N, l r c ≠ 0 → r.1 < a ∧ a ≤ c.1 := by
  simp only [nilrad, st, ← stp_zero_eq_bot, ← stp_eq_top_of_le le_rfl, Set.mem_inter_iff, mem_parab]; grind

theorem single_nilrad {r c : Fin N} (h : r.1 < a ∧ a ≤ c.1) (x) : single r c x ∈ nilrad (st N K a) := mem_nilrad.2 (by simp [single_apply]; grind)

theorem mem_upper : l ∈ upper k 𝒜 ↔ ∀ a ∈ 𝒜, l ∈ parab (st N K a) :=
  ⟨fun h a m => mem_parab.2 fun r c x y => h r c ⟨a, m, x, y⟩, fun h r c ⟨a, m, x, y⟩ => mem_parab.1 (h a m) r c x y⟩

theorem smul_st {γ : GG N K} : γ • st N K a = st N K a ↔ γ.1.val ∈ parab (st N K a) ∧ γ.2.val ∈ parab (st N K a) := by
  have (γ : GeneralLinearOver K N) : (stp N K a).map γ.val.mulVecLin = stp N K a ↔ γ.val ∈ parab (st N K a) := ⟨fun h x m => h.le ⟨x, m, rfl⟩, fun h =>
    Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 h) ((GeneralLinearGroup.toLin γ).toLinearEquiv.finrank_map_eq _)⟩
  exact Prod.ext_iff.trans ((this γ.1).and (this γ.2))

theorem left_mem {γ : GeneralLinearOver K N} (h : γ.val ∈ upper k 𝒜) : (1, γ) ∈ par 𝒜 := mem_par.2 fun a m => smul_st.2 ⟨by simp [parab, st], mem_upper.1 h a m⟩

theorem btw_iff : (∀ a ∈ 𝒜, Btw (st N K a) U) ↔ off k (¬ Root 𝒜 · ·) ≤ U ∧ U ≤ upper k 𝒜 := by
  refine ⟨fun h => ⟨fun l n => ?_, fun l u => mem_upper.2 fun a m => (h a m).2 u⟩, fun h a m =>
    ⟨fun l n => h.1 fun r c => not_imp_comm.1 fun z => ⟨a, m, mem_nilrad.1 n r c z⟩, fun l u => mem_upper.1 (h.2 u) a m⟩⟩
  rw [matrix_eq_sum_single l]
  refine sum_mem fun r _ => sum_mem fun c _ => ?_
  by_cases z : Root 𝒜 r c
  · exact z.elim fun a m => (h a m.1).1 (single_nilrad m.2 _)
  · simp [n r c z]

end ArtinAllFields.EF.Op.StandardFlagCohomology
