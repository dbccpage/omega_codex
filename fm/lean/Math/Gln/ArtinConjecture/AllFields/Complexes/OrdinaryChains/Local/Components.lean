import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.AdelicCoordinates
noncomputable section
open scoped Classical
open Matrix NumberField Topology
namespace ArtinAllFields.Cx
open Ch
open ArtinSoluble.Z.K.Ad (ev_ext ev_idem integralFiniteAdeles₈ val val_eq)
variable {p N : ℕ} {K B : Type} [Field K] [NumberField K] [Ring B] [Algebra (Af K) B] (X : Side p K) (T T' : Set (Pl K)) (v : Pl K)

namespace Lc

theorem idem_compl : idem Tᶜ = 1 - idem T := eq_sub_of_add_eq' (idem_add_compl T)
theorem idem_univ : idem (.univ : Set (Pl K)) = 1 := by simpa using idem_compl (∅ : Set (Pl K))
theorem idem_sq : idem T * idem T = idem T := by rw [idem_mul, Set.inter_self]
theorem val_part (x : Bˣ) : (part T x).val = idem T • x.val + idem Tᶜ • 1 := rfl
theorem val_part' (x : Bˣ) : (part T x).val = 1 + idem T • (x.val - 1) := by rw [val_part, idem_compl]; module
@[scoped simp] theorem part_empty (x : Bˣ) : part (∅ : Set (Pl K)) x = 1 := Units.ext (by simp [val_part'])
@[scoped simp] theorem part_univ (x : Bˣ) : part (.univ : Set (Pl K)) x = x := Units.ext (by simp [val_part', idem_univ])

theorem part_eq_iff {T : Set (Pl K)} {x y : Bˣ} : part T x = part T y ↔ idem T • x.val = idem T • y.val := by
  rw [Units.ext_iff, val_part, val_part, add_left_inj]

theorem mix_eq (x y : Bˣ) : mix T (x, y) = part T x * part Tᶜ y :=
  Units.ext (by simp [val_mix, val_part, add_mul, mul_add, smul_smul, idem_mul, add_comm])

def evG : GA K N →* GL (Fin N) (v.adicCompletion K) := GeneralLinearGroup.map (ev v)
def evU : (Af K)ˣ →* (v.adicCompletion K)ˣ := Units.map (ev v)

theorem val_evalGL (a : GA K N) : (evG v a).val = a.val.map (ev v) := rfl
theorem val_evalUnits (x : (Af K)ˣ) : (evU v x).val = ev v x.val := rfl

theorem mat_ext {m n : Type} {a b : Matrix m n (Af K)} (h : ∀ v, a.map (ev v) = b.map (ev v)) : a = b :=
  Matrix.ext fun i j => ev_ext fun v => congrFun₂ (h v) i j

theorem ga_ext {a b : GA K N} (h : ∀ v, evG v a = evG v b) : a = b := Units.ext (mat_ext fun v => congrArg Units.val (h v))
theorem idele_ext {a b : (Af K)ˣ} (h : ∀ v, evU v a = evU v b) : a = b := Units.ext (ev_ext fun v => congrArg Units.val (h v))

section dual
variable {A A' : Type} [CommRing A] [CommRing A']

def inverseTranspose₇ : GL (Fin N) A →* GL (Fin N) A := MonoidHom.toHomUnits ⟨⟨fun a => a⁻¹.valᵀ, by simp⟩, by simp [-coe_units_inv]⟩

theorem val_inverseTranspose (a : GL (Fin N) A) : (inverseTranspose₇ a).val = a⁻¹.valᵀ := rfl
theorem contra_eq (a : GA K N) : contra a = inverseTranspose₇ a := rfl
@[simp] theorem inverseTranspose_inverseTranspose₇ (a : GL (Fin N) A) : inverseTranspose₇ (inverseTranspose₇ a) = a := rfl
theorem map_inverseTranspose₃ (f : A →+* A') (a : GL (Fin N) A) : (inverseTranspose₇ a).map f = inverseTranspose₇ (a.map f) := rfl
@[simp] theorem det_inverseTranspose (a : GL (Fin N) A) : (inverseTranspose₇ a).det = a.det⁻¹ := Units.ext (det_transpose _)
end dual

theorem map_idem_smul {m n : Type} (a : Matrix m n (Af K)) : (idem T • a).map (ev v) = if v ∈ T then a.map (ev v) else 0 := by
  split_ifs with h <;> refine Matrix.ext fun i j => ?_ <;> simp [ev_idem, h]

@[simp] theorem evalGL_mix (a : GA K N × GA K N) : evG v (mix T a) = if v ∈ T then evG v a.1 else evG v a.2 := by
  split_ifs with h <;> refine Units.ext (Matrix.ext fun i j => ?_) <;> simp [val_evalGL, val_mix, ev_idem, h]

@[simp] theorem evalUnits_mix (a : (Af K)ˣ × (Af K)ˣ) : evU v (mix T a) = if v ∈ T then evU v a.1 else evU v a.2 := by
  split_ifs with h <;> refine Units.ext ?_ <;> simp [val_evalUnits, val_mix, ev_idem, h]

@[simp] theorem evalGL_part (a : GA K N) : evG v (part T a) = if v ∈ T then evG v a else 1 := by simp [part]
@[simp] theorem evalUnits_part (a : (Af K)ˣ) : evU v (part T a) = if v ∈ T then evU v a else 1 := by simp [part]
@[simp] theorem evalGL_contra (a : GA K N) : evG v (contra a) = inverseTranspose₇ (evG v a) := rfl
@[simp] theorem evalGL_rat (γ : GeneralLinearOver K N) : evG v (rat γ) = γ.map (algebraMap K _) := rfl
@[simp] theorem evalUnits_princ (x : Kˣ) : evU v (princ x) = Units.map (algebraMap K (v.adicCompletion K)) x := rfl
@[simp] theorem evalUnits_det (a : GA K N) : evU v a.det = (evG v a).det := Units.ext ((ev v).map_det a.val)
@[simp] theorem evalGL_nat (a : GA K N) : evG v (X.nat a) = if v ∈ X.P then inverseTranspose₇ (evG v a) else evG v a := by simp [Side.nat]

@[simp] theorem evalGL_emb (γ : GeneralLinearOver K N) : evG v (X.emb γ) = (if v ∈ X.P then inverseTranspose₇ γ else γ).map (algebraMap K _) := by
  split_ifs with h <;> simp [Side.emb, h, map_inverseTranspose₃]

@[simp] theorem evalUnits_cls (a : GA K N) : evU v (X.cls a) = if v ∈ X.P then (evG v a).det⁻¹ else (evG v a).det := by
  split_ifs with h <;> simp [Side.cls, h]

theorem ev_alg (x : K) : ev v (algebraMap K (Af K) x) = algebraMap K _ x := rfl

theorem ev_part (x : (Af K)ˣ) : ev v (part T x).val = if v ∈ T then ev v x.val else 1 := by
  rw [← val_evalUnits, evalUnits_part]; split_ifs <;> rfl

theorem valuation_part (x : (Af K)ˣ) : val v (part T x).val = if v ∈ T then val v x.val else 1 := by
  rw [val_eq, ev_part]; split_ifs <;> simp [val_eq]

theorem map_part (a : GA K N) : (part T a).val.map (ev v) = if v ∈ T then a.val.map (ev v) else 1 := by
  rw [← val_evalGL, evalGL_part]; split_ifs <;> rfl

theorem map_nat (a : GA K N) : (X.nat a).val.map (ev v) = if v ∈ X.P then (a⁻¹.val.map (ev v))ᵀ else a.val.map (ev v) := by
  rw [← val_evalGL, evalGL_nat]; split_ifs <;> rfl

theorem map_emb (γ : GeneralLinearOver K N) : (X.emb γ).val.map (ev v) = (if v ∈ X.P then γ⁻¹.valᵀ else γ.val).map (algebraMap K _) := by
  rw [← val_evalGL, evalGL_emb]; split_ifs <;> rfl

theorem val_diag (t : Fin N → (Af K)ˣ) : (Cx.diag t).val = diagonal fun i => (t i).val := rfl

theorem map_diag (t : Fin N → (Af K)ˣ) : (Cx.diag t).val.map (ev v) = diagonal fun i => ev v (t i).val := by simp [val_diag]
theorem det_diag (t : Fin N → (Af K)ˣ) : (Cx.diag t).det = ∏ i, t i := Units.ext (by simp [val_diag])
theorem contra_diag (t : Fin N → (Af K)ˣ) : contra (Cx.diag t) = Cx.diag t⁻¹ := Units.ext (diagonal_transpose _)

theorem mix_diag (t t' : Fin N → (Af K)ˣ) : mix T (Cx.diag t, Cx.diag t') = Cx.diag fun i => mix T (t i, t' i) :=
  Units.ext (Matrix.ext fun i j => by by_cases h : i = j <;> simp [val_mix, val_diag, h])

theorem part_diag (t : Fin N → (Af K)ˣ) : part T (Cx.diag t) = Cx.diag fun i => part T (t i) := by simpa [part] using mix_diag T t 1

theorem nat_diag (t : Fin N → (Af K)ˣ) : X.nat (Cx.diag t) = Cx.diag fun i => mix X.P ((t i)⁻¹, t i) :=
  (congrArg (fun a => mix X.P (a, Cx.diag t)) (contra_diag t)).trans (mix_diag ..)

theorem det_part (a : GA K N) : GeneralLinearGroup.det (part T a) = part T a.det := idele_ext fun v => by by_cases v ∈ T <;> simp [*]
theorem cls_part (a : GA K N) : X.cls (part T a) = part T (X.cls a) := idele_ext fun v => by by_cases v ∈ T <;> simp [*]
theorem cls_nat (a : GA K N) : X.cls (X.nat a) = a.det := idele_ext fun v => by by_cases v ∈ X.P <;> simp [*]

theorem valuation_unif (w : Pl K) : val w (unif v).val = if w = v then WithZero.exp (-1) else 1 := by
  rw [unif, valuation_part]
  by_cases h : w = v
  · obtain ⟨x, hx⟩ := v.valuation_exists_uniformizer K
    simpa [h, princ] using Classical.epsilon_spec (p := fun x : Kˣ => v.valuation K x = WithZero.exp (-1))
      ⟨.mk0 x ((v.valuation K).ne_zero_iff.1 (by simp [hx])), hx⟩
  · simp [h]

theorem mem_wild {v : Pl K} : v ∈ wild p K ↔ v.valuation K p < 1 := by
  simpa [wild] using (v.valuation_lt_one_iff_mem (K := K) (p : 𝓞 K)).symm

theorem valuation_nat_le (n : ℕ) : v.valuation K n ≤ 1 := by simpa using v.valuation_le_one (K := K) (n : 𝓞 K)
theorem valuation_tame {v : Pl K} (h : v ∉ wild p K) : v.valuation K p = 1 := (valuation_nat_le v p).eq_of_not_lt (mt mem_wild.2 h)

variable (p K) in
theorem finite_wild [NeZero p] : (wild p K).Finite := by
  simpa [wild] using Ideal.finite_factors (I := Ideal.span {(p : 𝓞 K)}) (by simp [NeZero.ne])

instance instTotallyDisconnectedSpaceAf_artinConjecture : TotallyDisconnectedSpace (Af K) :=
  ⟨isTotallyDisconnected_of_image (f := fun x v => ev v x) (continuous_pi ArtinSoluble.Z.K.Ad.continuous_ev).continuousOn
    (fun _ _ h => ev_ext (congrFun h)) (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

instance instLocallyCompactSpaceAf_artinConjecture : LocallyCompactSpace (Af K) :=
  ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles.locallyCompactSpace_of_mem_nhds_of_addGroup (ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂.mem_nhds (integralFiniteAdeles₈ K).zero_mem)

instance {n : ℕ} : TotallyDisconnectedSpace (Mat K n N) := inferInstanceAs (TotallyDisconnectedSpace (Fin N → Fin n → Af K))
instance {n : ℕ} : LocallyCompactSpace (Mat K n N) := inferInstanceAs (LocallyCompactSpace (Fin N → Fin n → Af K))

instance instTotallyDisconnectedSpaceUnits {M : Type} [Monoid M] [TopologicalSpace M] [TotallyDisconnectedSpace M] : TotallyDisconnectedSpace Mˣ :=
  ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn Units.val_injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

theorem continuous_of_val {G M : Type} [Group G] [TopologicalSpace G] [ContinuousInv G] [Monoid M] [TopologicalSpace M] {f : G →* Mˣ}
    (h : Continuous fun x => (f x).val) : Continuous f :=
  Units.continuous_iff.2 ⟨h, (h.comp continuous_inv).congr fun x => by simp⟩

theorem isCompact_units {M : Type} [Monoid M] [TopologicalSpace M] [T1Space M] [ContinuousMul M] {C : Set M} (c : IsCompact C) :
    IsCompact {x : Mˣ | x.val ∈ C ∧ x⁻¹.val ∈ C} :=
  Units.isClosedEmbedding_embedProduct.isCompact_preimage (c.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.2 c))

@[fun_prop] theorem continuous_mix [TopologicalSpace B] [IsTopologicalRing B] : Continuous (mix (B := B) T) :=
  continuous_of_val (by simp only [val_mix, Algebra.smul_def]; fun_prop)

@[fun_prop] theorem continuous_part [TopologicalSpace B] [IsTopologicalRing B] : Continuous (part (B := B) T) :=
  (continuous_mix T).comp (.prodMk_left 1)

@[fun_prop] theorem continuous_contra : Continuous (contra : GA K N → _) := continuous_of_val Units.continuous_coe_inv.matrix_transpose
@[fun_prop] theorem continuous_nat : Continuous (X.nat (N := N)) := (continuous_mix X.P).comp (continuous_contra.prodMk continuous_id)
@[fun_prop] theorem continuous_cls : Continuous (X.cls (N := N)) := GeneralLinearGroup.continuous_det.comp (continuous_nat X)
@[fun_prop] theorem continuous_diag_adelicGL : Continuous (Cx.diag : _ → GA K N) := continuous_of_val (by simp only [val_diag]; fun_prop)
@[fun_prop] theorem continuous_evalGL : Continuous (evG (N := N) v) := continuous_of_val (Units.continuous_val.matrix_map (ArtinSoluble.Z.K.Ad.continuous_ev v))
@[fun_prop] theorem continuous_evalUnits : Continuous (evU v) := continuous_of_val ((ArtinSoluble.Z.K.Ad.continuous_ev v).comp Units.continuous_val)

theorem exists_eq_mul {x : Af K} : (∃ y ∈ integralFiniteAdeles₈ K, x = p * y) ↔ ∀ v, val v x ≤ v.valuation K p := by
  refine ⟨fun ⟨y, hy, e⟩ v => by rw [e, map_mul, ArtinSoluble.Z.K.Ad.val_nat]; exact mul_le_of_le_one_right' (hy v), fun h => ?_⟩
  by_cases hp : p = 0
  · exact ⟨0, zero_mem _, ev_ext fun v => by simpa [hp, val_eq] using h v⟩
  refine ⟨algebraMap K _ (p : K)⁻¹ * x, fun v => ?_, ?_⟩
  · rw [map_mul, ArtinSoluble.Z.K.Ad.val_alg, map_inv₀]; exact inv_mul_le_one_of_le₀ (h v) zero_le'
  · rw [← mul_assoc, ← map_natCast (algebraMap K (Af K)), ← map_mul, mul_inv_cancel₀ (mod_cast hp), map_one, one_mul]

variable {a b : GA K N}

theorem entry_mem_integers_of_mem_cong (h : a ∈ cong p K N) (i j) : a.val i j ∈ integralFiniteAdeles₈ K := by obtain ⟨a, -, rfl⟩ := h; exact (a.val i j).2

theorem mem_cong : a ∈ cong p K N ↔ (∀ i j, a⁻¹.val i j ∈ integralFiniteAdeles₈ K) ∧ ∀ i j v, val v ((a.val - 1) i j) ≤ v.valuation K p := by
  have key (u : GL (Fin N) (integralFiniteAdeles₈ K)) : u.map (Ideal.Quotient.mk (.span {(p : integralFiniteAdeles₈ K)})) = 1 ↔
      ∀ i j v, val v (((u.map (integralFiniteAdeles₈ K).subtype).val - 1) i j) ≤ v.valuation K p := by
    rw [← map_one (GeneralLinearGroup.map (Ideal.Quotient.mk (.span {(p : integralFiniteAdeles₈ K)}))), GeneralLinearGroup.ext_iff,
      ← map_one (integralFiniteAdeles₈ K).subtype.mapMatrix]
    refine forall₂_congr fun i j => (Ideal.Quotient.eq.trans Ideal.mem_span_singleton).trans (.trans ?_ exists_eq_mul)
    exact ⟨fun ⟨y, e⟩ => ⟨y, y.2, congrArg Subtype.val e⟩, fun ⟨y, h, e⟩ => ⟨⟨y, h⟩, Subtype.ext e⟩⟩
  refine ⟨fun h => ⟨entry_mem_integers_of_mem_cong (inv_mem h), by obtain ⟨u, h, rfl⟩ := h; exact (key u).1 h⟩, fun ⟨h, h'⟩ => ?_⟩
  have m (i j) : a.val i j ∈ integralFiniteAdeles₈ K := by
    simpa using add_mem (show (a.val - 1) i j ∈ integralFiniteAdeles₈ K from fun v => (h' i j v).trans (valuation_nat_le v p)) (entry_mem_integers_of_mem_cong (cong p K N).one_mem i j)
  have inj : Function.Injective ((integralFiniteAdeles₈ K).subtype.mapMatrix (m := Fin N)) := Matrix.map_injective Subtype.val_injective
  exact ⟨⟨of fun i j => ⟨_, m i j⟩, of fun i j => ⟨_, h i j⟩, inj (by rw [map_mul, map_one]; exact a.mul_inv),
    inj (by rw [map_mul, map_one]; exact a.inv_mul)⟩, (key _).2 h', rfl⟩

theorem mem_cong_one : a ∈ cong 1 K N ↔ (∀ i j, a.val i j ∈ integralFiniteAdeles₈ K) ∧ ∀ i j, a⁻¹.val i j ∈ integralFiniteAdeles₈ K :=
  ⟨fun h => ⟨entry_mem_integers_of_mem_cong h, entry_mem_integers_of_mem_cong (inv_mem h)⟩, fun h => mem_cong.2 ⟨h.2, fun i j v => by
    simpa using sub_mem (h.1 i j) (entry_mem_integers_of_mem_cong (cong 1 K N).one_mem i j) v⟩⟩

theorem mem_cong_of_local (h : ∀ v : Pl K, ∃ q : ℕ, v.valuation K q ≤ v.valuation K p ∧ ∃ b ∈ cong q K N, evG v a = evG v b) : a ∈ cong p K N := by
  choose q hq b hb e using h
  refine mem_cong.2 ⟨fun i j v => le_of_eq_of_le (congrArg (fun x => Valued.v (x⁻¹.val i j)) (e v)) ((mem_cong.1 (hb v)).1 i j v),
    fun i j v => (le_of_eq_of_le ?_ ((mem_cong.1 (hb v)).2 i j v)).trans (hq v)⟩
  have : ev v (a.val i j) = ev v ((b v).val i j) := congrArg (fun x => x.val i j) (e v)
  simp [val_eq, this]

theorem cong_anti {q : ℕ} (h : p ∣ q) : cong q K N ≤ cong p K N := fun a ha =>
  mem_cong_of_local fun v => ⟨q, by simpa using ArtinSoluble.Z.K.Ad.v_dvd (w := v) (Nat.cast_dvd_cast h), a, ha, rfl⟩

theorem mix_mem_cong (ha : a ∈ cong p K N) (hb : b ∈ cong p K N) : mix T (a, b) ∈ cong p K N :=
  mem_cong_of_local fun v => ⟨p, le_rfl, if h : v ∈ T then ⟨a, ha, by simp [h]⟩ else ⟨b, hb, by simp [h]⟩⟩

theorem part_mem_cong (ha : a ∈ cong p K N) : part T a ∈ cong p K N := mix_mem_cong T ha (one_mem _)

theorem part_mem_cong_of_tame {T : Set (Pl K)} (hT : ∀ v ∈ T, v ∉ wild p K) (ha : a ∈ cong 1 K N) : part T a ∈ cong p K N :=
  mem_cong_of_local fun v => if h : v ∈ T then ⟨1, by simp [valuation_tame (hT v h)], a, ha, by simp [h]⟩ else ⟨p, le_rfl, 1, one_mem _, by simp [h]⟩

theorem contra_mem_cong (ha : a ∈ cong p K N) : contra a ∈ cong p K N :=
  mem_cong.2 ⟨fun i j => entry_mem_integers_of_mem_cong ha j i, fun i j => by rw [← transpose_one]; exact (mem_cong.1 (inv_mem ha)).2 j i⟩

theorem nat_mem_cong (ha : a ∈ cong p K N) : X.nat a ∈ cong p K N := mix_mem_cong X.P (contra_mem_cong ha) ha

theorem isSUnit_of_mem {x : (Af K)ˣ} (h : x.val ∈ integralFiniteAdeles₈ K) (h' : x⁻¹.val ∈ integralFiniteAdeles₈ K) : IsSUnit T x := fun v _ =>
  eq_one_of_one_le_mul_left (h v) (h' v) (by rw [← map_mul, x.mul_inv, map_one])

theorem isSUnit_det (ha : a ∈ cong p K N) : IsSUnit T a.det := by
  obtain ⟨a, -, rfl⟩ := ha
  rw [GeneralLinearGroup.map_det]
  exact isSUnit_of_mem T a.det.val.2 a.det⁻¹.val.2

theorem isSUnit_cls (ha : a ∈ cong p K N) : IsSUnit T (X.cls a) := isSUnit_det T (nat_mem_cong X ha)

theorem mem_cong_box : a ∈ cong p K N ↔ a⁻¹.val ∈ (integralFiniteAdeles₈ K : Set (Af K)).matrix ∧
    (fun i : Fin N × Fin N => a.val i.1 i.2) ∈ ArtinSoluble.Z.K.box .univ (fun i => (1 : Mat K N N) i.1 i.2) (p : K) :=
  mem_cong.trans (and_congr_right' (by simp [ArtinSoluble.Z.K.Ad.mem_box]))

theorem isOpen_cong [NeZero p] : IsOpen (cong p K N : Set (GA K N)) := by
  rw [show (cong p K N : Set (GA K N)) = {a | _} from Set.ext fun a => mem_cong_box]
  exact (ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂.matrix.preimage Units.continuous_coe_inv).inter
    ((ArtinSoluble.Z.K.Ad.isClopen_box _ _ (NeZero.ne (p : K))).2.preimage (continuous_pi fun i => Units.continuous_val.matrix_elem _ _))

theorem isCompact_cong [NeZero p] : IsCompact (cong p K N : Set (GA K N)) :=
  (isCompact_units ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles.matrix).of_isClosed_subset (Subgroup.isClosed_of_isOpen _ isOpen_cong)
    fun _ h => ⟨entry_mem_integers_of_mem_cong h, entry_mem_integers_of_mem_cong (inv_mem h)⟩

theorem hasBasis_cong : (𝓝 (1 : GA K N)).HasBasis (fun q : ℕ => q ≠ 0) fun q => (cong q K N : Set (GA K N)) := by
  refine ⟨fun U => ⟨fun h => ?_, fun ⟨q, h, le⟩ => have : NeZero q := ⟨h⟩; mem_nhds_iff.2 ⟨_, le, isOpen_cong, one_mem _⟩⟩⟩
  obtain ⟨q, hq⟩ := exists_subset_nhds_of_isCompact (V := fun q : ℕ+ => (cong q K N : Set (GA K N))) (U := U)
    (fun q r => ⟨q * r, cong_anti (dvd_mul_right _ _), cong_anti (dvd_mul_left _ _)⟩) (fun q => isCompact_cong) <| mem_nhdsSet_iff_forall.2 fun a ha => by
      have := ((ArtinSoluble.Z.K.Ad.hasBasis_box _).specializes_iff.2 fun q hq => (mem_cong_box.1 (Set.mem_iInter.1 ha ⟨q, Nat.pos_of_ne_zero hq⟩)).2).eq
      rwa [show a = 1 from Units.ext (Matrix.ext fun i j => congrFun this (i, j))]
  exact ⟨q, q.ne_zero, hq⟩

end Lc
open Lc

theorem part_part (x : Bˣ) : part T (part T' x) = part (T ∩ T') x := Units.ext (by simp [val_part', smul_smul, idem_mul])

theorem part_mul_compl (x : Bˣ) : part T x * part Tᶜ x = x :=
  Units.ext (by rw [← mix_eq, val_mix, ← add_smul, idem_add_compl, one_smul])

theorem part_commute (h : Disjoint T T') (x y : Bˣ) : Commute (part T x) (part T' y) :=
  Units.ext (by simp [val_part', add_mul, mul_add, smul_smul, idem_mul, h.inter_eq, h.symm.inter_eq, add_right_comm])

theorem Side.nat_nat (a : GA K N) : X.nat (X.nat a) = a := ga_ext fun v => by by_cases v ∈ X.P <;> simp [*]
theorem Side.nat_part (a : GA K N) : X.nat (part T a) = part T (X.nat a) := ga_ext fun v => by by_cases v ∈ T <;> simp [*]
theorem Side.cls_emb (γ : GeneralLinearOver K N) : X.cls (X.emb γ) = princ γ.det := (cls_nat X _).trans (GeneralLinearGroup.map_det ..)

variable [Fact p.Prime]

theorem isLv_congruence_group : IsLevelSubgroup p (cong p K N) := ⟨isOpen_cong, le_rfl, fun T _ => part_mem_cong T⟩

theorem IsLevelSubgroup.isCompact {U : Subgroup (GA K N)} (h : IsLevelSubgroup p U) : IsCompact (U : Set (GA K N)) :=
  isCompact_cong.of_isClosed_subset (U.isClosed_of_isOpen h.isOpen) h.le

end ArtinAllFields.Cx
