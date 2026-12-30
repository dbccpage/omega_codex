import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section23.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section23.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.N.LimitField₂
open Filter
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (PadicAlgCl p) Ω] {v : AbsoluteValue Ω ℝ} {L : LimitField₂ p v} {a b : ℕ → Ω} {k l : L.K}
omit [Algebra (PadicAlgCl p) Ω]
theorem HasLimitInField.add (h : L.HasLimitInField a k) (h' : L.HasLimitInField b l) : L.HasLimitInField (a + b) (k + l) := ⟨add_mem h.1 h'.1, by rw [← h.2, ← h'.2, ← map_add]; rfl⟩
theorem HasLimitInField.mul (h : L.HasLimitInField a k) (h' : L.HasLimitInField b l) : L.HasLimitInField (a * b) (k * l) := ⟨mul_mem h.1 h'.1, by rw [← h.2, ← h'.2, ← map_mul]; rfl⟩
theorem HasLimitInField.neg (h : L.HasLimitInField a k) : L.HasLimitInField (-a) (-k) := ⟨neg_mem h.1, by rw [← h.2, ← map_neg]; rfl⟩
theorem HasLimitInField.sub (h : L.HasLimitInField a k) (h' : L.HasLimitInField b l) : L.HasLimitInField (a - b) (k - l) := ⟨sub_mem h.1 h'.1, by rw [← h.2, ← h'.2, ← map_sub]; rfl⟩
theorem HasLimitInField.pow (h : L.HasLimitInField a k) (n : ℕ) : L.HasLimitInField (a ^ n) (k ^ n) := ⟨pow_mem h.1 n, by rw [← h.2, ← map_pow]; rfl⟩
theorem hasLimitInField_intCast (n : ℤ) : L.HasLimitInField n n := ⟨intCast_mem _ n, by rw [← map_intCast L.r]; rfl⟩
theorem hasLimitInField_zero : L.HasLimitInField 0 0 := ⟨zero_mem _, map_zero L.r⟩
theorem hasLimitInField_one : L.HasLimitInField 1 1 := ⟨one_mem _, map_one L.r⟩
theorem HasLimitInField.uq (h : L.HasLimitInField a k) (h' : L.HasLimitInField a l) : k = l := h.2.symm.trans h'.2
theorem HasLimitInField.nrm (h : L.HasLimitInField a k) : Tendsto (fun n => v (a n) ^ p ^ n) L.F (nhds ‖k‖) := h.2 ▸ L.nrm ⟨a, h.1⟩
theorem exists_hasLimitInField_norm_le {C : ℝ} (h : ∀ᶠ n in L.F, v (a n) ^ p ^ n ≤ C) : ∃ k, L.HasLimitInField a k ∧ ‖k‖ ≤ C := ⟨_, ⟨(L.mem a).2 ⟨C, h⟩, rfl⟩, le_of_tendsto (L.nrm _) h⟩
theorem hasLimitInField_zero_of_tendsto (h : Tendsto (fun n => v (a n) ^ p ^ n) L.F (nhds 0)) : L.HasLimitInField a 0 := by
  obtain ⟨k, hk, -⟩ := exists_hasLimitInField_norm_le (h.eventually (ge_mem_nhds one_pos))
  exact norm_eq_zero.1 (tendsto_nhds_unique hk.nrm h) ▸ hk
theorem HasLimitInField.cg (h : L.HasLimitInField a k) (e : ∀ᶠ n in L.F, a n = b n) : L.HasLimitInField b k := by
  have : L.HasLimitInField (b - a) 0 := hasLimitInField_zero_of_tendsto (tendsto_const_nhds.congr' (e.mono fun n hn => by simp [hn, (Fact.out : p.Prime).ne_zero]))
  simpa using h.add this
theorem HasLimitInField.ne (h : L.HasLimitInField a k) (k0 : k ≠ 0) : ∀ᶠ n in L.F, a n ≠ 0 :=
  (h.nrm.eventually (lt_mem_nhds (norm_pos_iff.2 k0))).mono fun n hn e => by simp [e, (Fact.out : p.Prime).ne_zero] at hn
theorem HasLimitInField.inv (h : L.HasLimitInField a k) (k0 : k ≠ 0) : L.HasLimitInField a⁻¹ k⁻¹ := by
  obtain ⟨l, hl, -⟩ := exists_hasLimitInField_norm_le (L := L) (a := a⁻¹) (((h.nrm.inv₀ (norm_ne_zero_iff.2 k0)).eventually (ge_mem_nhds (lt_add_one _))).mono fun n hn => by simpa using hn)
  exact eq_inv_of_mul_eq_one_right (((h.mul hl).cg ((h.ne k0).mono fun n hn => by simp [hn])).uq hasLimitInField_one) ▸ hl
theorem HasLimitInField.div (h : L.HasLimitInField a k) (h' : L.HasLimitInField b l) (l0 : l ≠ 0) : L.HasLimitInField (a / b) (k / l) := by simp only [div_eq_mul_inv]; exact h.mul (h'.inv l0)
theorem hasLimitInField_sum {I : Type} (s : Finset I) {a : I → ℕ → Ω} {k : I → L.K} (h : ∀ i ∈ s, L.HasLimitInField (a i) (k i)) : L.HasLimitInField (∑ i ∈ s, a i) (∑ i ∈ s, k i) :=
  Finset.sum_induction (fun i => (a i, k i)) (fun x => L.HasLimitInField x.1 x.2) (fun _ _ => HasLimitInField.add) hasLimitInField_zero h |> fun o => by simpa [Prod.fst_sum, Prod.snd_sum] using o
theorem hasLimitInField_prod {I : Type} (s : Finset I) {a : I → ℕ → Ω} {k : I → L.K} (h : ∀ i ∈ s, L.HasLimitInField (a i) (k i)) : L.HasLimitInField (∏ i ∈ s, a i) (∏ i ∈ s, k i) :=
  Finset.prod_induction (fun i => (a i, k i)) (fun x => L.HasLimitInField x.1 x.2) (fun _ _ => HasLimitInField.mul) hasLimitInField_one h |> fun o => by simpa [Prod.fst_prod, Prod.snd_prod] using o
theorem HasLimitInField.sq (h : L.HasLimitInField (a ^ 2) k) : ∃ l, L.HasLimitInField a l := by
  refine (exists_hasLimitInField_norm_le (C := ‖k‖ + 2) ((h.nrm.eventually (ge_mem_nhds (lt_add_one _))).mono fun n hn => ?_)).imp fun _ o => o.1
  rw [Pi.pow_apply, map_pow, ← pow_mul, mul_comm, pow_mul] at hn
  nlinarith [sq_nonneg (v (a n) ^ p ^ n - 1), norm_nonneg k]
theorem HasLimitInField.lt (h : L.HasLimitInField a k) (h' : L.HasLimitInField b l) (o : ‖k‖ < ‖l‖) : ∀ᶠ n in L.F, v (a n) < v (b n) :=
  (h.nrm.eventually_lt h'.nrm o).mono fun _ => lt_of_pow_lt_pow_left₀ _ (v.nonneg _)
open Classical in
variable (L) in
def lm (a : ℕ → Ω) : L.K := if h : ∃ k, L.HasLimitInField a k then h.choose else 0
theorem HasLimitInField.lm (h : L.HasLimitInField a k) : L.lm a = k := by rw [LimitField₂.lm, dif_pos ⟨k, h⟩]; exact HasLimitInField.uq (Exists.choose_spec (⟨k, h⟩ : ∃ k, L.HasLimitInField a k)) h
end ProPGrothendieck.CurveTowers.U.N.LimitField₂
namespace ProPGrothendieck.CurveTowers.U.M
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.V ProPGrothendieck.CurveTowers.U.N ProPGrothendieck.CurveTowers.U.W Multiplicative Finset
open ProPGrothendieck.CurveTowers.A.P (Su)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {t t' : Y.Q →* Multiplicative ℤ_[p]} {e : El T} {α : ℕ → Qb p} {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] {v : AbsoluteValue Ω ℝ} {L : LimitField₂ p v}
  {ι : ℕ → T.KK →ₐ[Qb p] Ω} {f g : ℕ → T.KK} {k l : L.K} {d : Y.Q}
theorem IsTowerLimit.of {F : ℕ → Ω} (h : L.HasLimitInField F k) (o : ∀ a, F a = ι a (f a) := by intro; simp) : IsTowerLimit L ι f k := by rw [IsTowerLimit, ← funext o]; exact h
theorem IsTowerLimit.add (h : IsTowerLimit L ι f k) (h' : IsTowerLimit L ι g l) : IsTowerLimit L ι (f + g) (k + l) := .of (LimitField₂.HasLimitInField.add h h')
theorem IsTowerLimit.mul (h : IsTowerLimit L ι f k) (h' : IsTowerLimit L ι g l) : IsTowerLimit L ι (f * g) (k * l) := .of (LimitField₂.HasLimitInField.mul h h')
theorem IsTowerLimit.sub (h : IsTowerLimit L ι f k) (h' : IsTowerLimit L ι g l) : IsTowerLimit L ι (f - g) (k - l) := .of (LimitField₂.HasLimitInField.sub h h')
theorem IsTowerLimit.neg (h : IsTowerLimit L ι f k) : IsTowerLimit L ι (-f) (-k) := .of (LimitField₂.HasLimitInField.neg h)
theorem IsTowerLimit.pow (h : IsTowerLimit L ι f k) (n : ℕ) : IsTowerLimit L ι (f ^ n) (k ^ n) := .of (LimitField₂.HasLimitInField.pow h n)
theorem IsTowerLimit.div (h : IsTowerLimit L ι f k) (h' : IsTowerLimit L ι g l) (l0 : l ≠ 0) : IsTowerLimit L ι (f / g) (k / l) := .of (LimitField₂.HasLimitInField.div h h' l0)
theorem IsTowerLimit.zsmul (h : IsTowerLimit L ι f k) (n : ℤ) : IsTowerLimit L ι (n • f) (n * k) := .of ((LimitField₂.hasLimitInField_intCast n).mul h)
theorem IsTowerLimit.cg (h : IsTowerLimit L ι f k) (o : ∀ᶠ a in L.F, f a = g a) : IsTowerLimit L ι g k := LimitField₂.HasLimitInField.cg h (o.mono fun _ => congrArg _)
theorem IsTowerLimit.uq (h : IsTowerLimit L ι f k) (h' : IsTowerLimit L ι f l) : k = l := LimitField₂.HasLimitInField.uq h h'
theorem isTowerLimit_sum {I : Type} (s : Finset I) {f : I → ℕ → T.KK} {k : I → L.K} (h : ∀ i ∈ s, IsTowerLimit L ι (f i) (k i)) : IsTowerLimit L ι (∑ i ∈ s, f i) (∑ i ∈ s, k i) := .of (LimitField₂.hasLimitInField_sum s h)
theorem isTowerLimit_prod {I : Type} (s : Finset I) {f : I → ℕ → T.KK} {k : I → L.K} (h : ∀ i ∈ s, IsTowerLimit L ι (f i) (k i)) : IsTowerLimit L ι (∏ i ∈ s, f i) (∏ i ∈ s, k i) := .of (LimitField₂.hasLimitInField_prod s h)
theorem isTowerLimit_algebraMap_iff {c : ℕ → Qb p} : IsTowerLimit L ι (fun a => algebraMap _ _ (c a)) k ↔ L.Lc c k := by simp [IsTowerLimit, LimitField₂.Lc]
theorem tower_action_algebraMap (d : Y.Q) (c : Qb p) : T.af d (algebraMap _ _ c) = algebraMap _ _ c := T.lin.1 d c
def towerActionAlgHom (d : Y.Q) : T.KK →ₐ[Qb p] T.KK := { (T.af d).toRingHom with commutes' := tower_action_algebraMap d }
theorem tower_action_smul₂ (d : Y.Q) (c : Qb p) (x : T.KK) : T.af d (c • x) = c • T.af d x := map_smul (towerActionAlgHom d) c x
theorem tower_mem_fixedField_iff₂ {U : Subgroup Y.Q} {x : T.KK} : x ∈ fx (Qb p) T.af U ↔ ∀ d ∈ U, T.af d x = x := by
  refine ⟨fun h d hd => ?_, fun h => IntermediateField.subset_adjoin _ _ h⟩
  induction h using IntermediateField.adjoin_induction with
  | mem x hx => exact hx d hd
  | algebraMap c => exact tower_action_algebraMap d c
  | add x y _ _ h h' => rw [map_add, h, h']
  | inv x _ h => rw [map_inv₀, h]
  | mul x y _ _ h h' => rw [map_mul, h, h']
variable (ι) in
def tl (d : Y.Q) (a : ℕ) : T.KK →ₐ[Qb p] Ω := (ι a).comp (towerActionAlgHom d)
theorem li_tl_iff_li_af_comp : IsTowerLimit L (tl ι d) f k ↔ IsTowerLimit L ι (T.af d ∘ f) k := Iff.rfl
theorem tl_tl (d d' : Y.Q) : tl (tl ι d) d' = tl ι (d * d') := funext fun _ => AlgHom.ext fun x => by simp [tl, towerActionAlgHom]
theorem translate_embedding_one : tl ι 1 = ι := funext fun _ => AlgHom.ext fun x => by simp [tl, towerActionAlgHom]
theorem sm_fx_of_absoluteValue_comp_af {w w' : AbsoluteValue T.KK ℝ} {D} {U : Subgroup Y.Q} {s} (hd : d ∈ U) (o : ∀ x, w' x = w (T.af d x)) (h : IsSmoothWithCoordinate w D (fx (Qb p) T.af U) s) : IsSmoothWithCoordinate w' D (fx (Qb p) T.af U) s := by
  have q : ∀ x ∈ fx (Qb p) T.af U, w' x = w x := fun x hx => by rw [o, tower_mem_fixedField_iff₂.1 hx d hd]
  obtain ⟨⟨a1, a2, a3⟩, h2, h3, h4, h5⟩ := h
  refine ⟨⟨a1, by rwa [q s a1], fun b hb => by rw [q _ (sub_mem a1 (pow_mem hb _))]; exact a3 b hb⟩, fun A => ?_, fun a ha hb => ?_, h4, fun a ha => ⟨(h5 a ha).1, by rw [q _ (h5 a ha).1, q a ha, q _ (h5 s a1).1]; exact (h5 a ha).2⟩⟩
  · obtain ⟨N, ϖ, n1, n2, n3, n4⟩ := h2 A
    refine ⟨N, ϖ, n1, n2, n3, fun a ha => ?_⟩
    rw [q a (n1 ha)]
    refine ⟨(n4 a ha).1, fun h => ((n4 a ha).2 h).imp fun b hb => ?_⟩
    rwa [q _ (sub_mem (n1 ha) (sum_mem fun i _ => mul_mem (pow_mem a1 _) (pow_mem (n1 (b i).2) _)))]
  · refine (h3 (T.af d a) (o a ▸ ha) fun n => (hb n).imp fun b hb => ⟨hb.1, ?_⟩).imp fun c hc => by rwa [o, map_sub, tower_action_algebraMap]
    have := hb.2; rwa [o, map_sub, map_pow, tower_mem_fixedField_iff₂.1 hb.1 d hd] at this
def lvO (ab : IsUnramifiedClassBasis T t t') (a k : ℕ) : OpenSubgroup Y.Q := ⟨TowerLevelSubgroup t t' a k, (isOpen_setOf_pow_dvd₂ (continuous_toAdd.comp ab.2.1) a).inter (isOpen_setOf_pow_dvd₂ (continuous_toAdd.comp ab.2.2.1) k) |> fun o => by convert o using 1; ext; exact mem_lv_iff_pow_dvd⟩
theorem ker_inf_ker_le_level (a k : ℕ) : t.ker ⊓ t'.ker ≤ TowerLevelSubgroup t t' a k := fun d h => mem_lv_iff_pow_dvd.2 (by rw [(MonoidHom.mem_ker.1 h.1 :), (MonoidHom.mem_ker.1 h.2 :)]; simp)
theorem mem_level_zero_of_eq_one (h : t d = 1) (a : ℕ) : d ∈ TowerLevelSubgroup t t' a 0 := mem_lv_iff_pow_dvd.2 (by simp [h])
theorem level_antitone₂ (a : ℕ) {k k' : ℕ} (h : k ≤ k') : TowerLevelSubgroup t t' a k' ≤ TowerLevelSubgroup t t' a k := fun _ o => mem_lv_iff_pow_dvd.2 ⟨(mem_lv_iff_pow_dvd.1 o).1, (pow_dvd_pow _ h).trans (mem_lv_iff_pow_dvd.1 o).2⟩
variable (ab : IsUnramifiedClassBasis T t t') (ok : e.EllipticSubgroupCondition (t.ker ⊓ t'.ker))
include ab ok
theorem coordinates_mem_fixedField_level (a k : ℕ) : xs t t' e α k a ∈ fx (Qb p) T.af (TowerLevelSubgroup t t' a k) ∧ ys t t' e α k a ∈ fx (Qb p) T.af (TowerLevelSubgroup t t' a k) :=
  (coordinates_mem_fixed ok (U := lvO ab a k) (ker_inf_ker_le_level a k)).imp (IntermediateField.smul_mem _ ·) (IntermediateField.smul_mem _ ·)
theorem IsGenericPointOfLimitCurve.tl (h : IsGenericPointOfLimitCurve t t' e α L ι 0) (hd : t d = 1) : IsGenericPointOfLimitCurve t t' e α L (tl ι d) 0 :=
  ⟨h.1.imp fun _ o => ⟨li_tl_iff_li_af_comp.2 (o.1.cg (.of_forall fun a => (tower_mem_fixedField_iff₂.1 (coordinates_mem_fixedField_level ab ok a 0).1 d (mem_level_zero_of_eq_one hd a)).symm)), o.2⟩, h.2.mono fun a => .imp fun _ => sm_fx_of_absoluteValue_comp_af (mem_level_zero_of_eq_one hd a) fun _ => rfl⟩
theorem FamilyLimitCondition.tl (h : FamilyLimitCondition t t' e α L f k) (hd : t d = 1) : FamilyLimitCondition t t' e α L (T.af d ∘ f) k := ⟨h.1, fun _ o => li_tl_iff_li_af_comp.1 (h.2 _ (o.tl ab ok hd))⟩
omit ab ok
theorem FamilyLimitCondition.add (h : FamilyLimitCondition t t' e α L f k) (h' : FamilyLimitCondition t t' e α L g l) : FamilyLimitCondition t t' e α L (f + g) (k + l) :=
  ⟨h.1.elim fun a o => h'.1.elim fun b o' => ⟨a + b, (LimitField₂.HasLimitInField.add o o').cg (.of_forall fun _ => by simp)⟩, fun ι o => (h.2 ι o).add (h'.2 ι o)⟩
theorem FamilyLimitCondition.zsmul (h : FamilyLimitCondition t t' e α L f k) (n : ℤ) : FamilyLimitCondition t t' e α L (n • f) (n * k) := ⟨h.1.elim fun a o => ⟨n • a, ((LimitField₂.hasLimitInField_intCast n).mul o).cg (.of_forall fun _ => by simp)⟩, fun ι o => (h.2 ι o).zsmul n⟩
theorem FamilyLimitCondition.cg (h : FamilyLimitCondition t t' e α L f k) (o : ∀ᶠ a in L.F, f a = g a) : FamilyLimitCondition t t' e α L g k := ⟨h.1, fun ι i => (h.2 ι i).cg o⟩
theorem FamilyLimitCondition.sub (h : FamilyLimitCondition t t' e α L f k) (h' : FamilyLimitCondition t t' e α L g l) : FamilyLimitCondition t t' e α L (f - g) (k - l) := by simpa [sub_eq_add_neg] using h.add (h'.zsmul (-1))
theorem nullSequence_cs (h : ∀ᶠ a in L.F, EllipticElementCondition T (f a)) (o : IsTowerLimit L ι f k) : FamilyLimitCondition t t' e α L f k := by
  classical
  have q : ∀ᶠ a in L.F, f a = algebraMap _ _ (if h : EllipticElementCondition T (f a) then h.choose else 0) := h.mono fun a ha => by rw [dif_pos ha]; exact ha.choose_spec
  have := isTowerLimit_algebraMap_iff.1 (o.cg q)
  exact ⟨⟨_, this⟩, fun _ _ => (isTowerLimit_algebraMap_iff.2 this).cg (q.mono fun _ => .symm)⟩
theorem nullSequence_sum {I : Type} (s : Finset I) {f : I → ℕ → T.KK} {k : I → L.K} (h : ∀ i ∈ s, FamilyLimitCondition t t' e α L (f i) (k i)) : FamilyLimitCondition t t' e α L (∑ i ∈ s, f i) (∑ i ∈ s, k i) :=
  Finset.sum_induction (fun i => (f i, k i)) (fun x => FamilyLimitCondition t t' e α L x.1 x.2) (fun _ _ => FamilyLimitCondition.add) ⟨⟨0, LimitField₂.hasLimitInField_zero.cg (.of_forall fun _ => by simp)⟩, fun _ _ => .of LimitField₂.hasLimitInField_zero⟩ h |> fun o => by simpa [Prod.fst_sum, Prod.snd_sum] using o
end ProPGrothendieck.CurveTowers.U.M
