import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.Sequences
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.SmoothFunctions
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.AlgebraicCharacterExistence
noncomputable section
namespace ArtinSoluble.L.Fam.LimitFieldTwists
open Filter Topology
open Z (IsFieldSeq IsSetSeq los los_eventually_forall los_eventually_imp)
open Vec.Smooth (exists_pow_sub add_le)
variable {p : ℕ} [hp : Fact p.Prime] {L : LimitField p} {G : ℕ → Subgroup GQ} {S : Set (Place p)} {z : ℂ_[p]} {δ : ℝ}

theorem norm_pow_sub (h : ‖z - 1‖ ≤ δ) (k : ‖(p : ℂ_[p])‖ ≤ δ) (d1 : δ ≤ 1) (n : ℕ) : ‖z ^ p ^ n - 1‖ ≤ δ ^ n := by
  have d0 := (norm_nonneg _).trans h
  refine le_trans ?_ (pow_le_pow_of_le_one d0 d1 n.le_succ)
  induction n with
  | zero => simpa
  | succ n ih =>
    obtain ⟨r, hr, e⟩ := exists_pow_sub (b := 1) (ih.trans (pow_le_of_le_one d0 d1 (by simp))) (by simpa) d1 p
    rw [one_pow] at e
    rw [pow_succ, pow_mul, e, pow_succ']; exact norm_mul_le_of_le (add_le k hr) ih

theorem tendsto_pow (h : ‖z - 1‖ < 1) : Tendsto (fun n : ℕ => z ^ p ^ n) atTop (𝓝 1) :=
  have d := max_lt h (Z.norm_p_lt_one (p := p))
  tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (norm_pow_sub le_sup_left le_sup_right d.le) (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) d))

theorem pow_eq_one (f : IsOfFinOrder z) (h : ‖z - 1‖ < 1) : ∀ᶠ n : ℕ in atTop, z ^ p ^ n = 1 :=
  roots_eq 1 (tendsto_pow h) tendsto_const_nhds f.orderOf_pos (.of_forall fun _ => by rw [pow_right_comm, pow_orderOf_eq_one]; simp)

theorem finite_torsion {C : Set ℂ_[p]} (c : IsCompact C) : {z ∈ C | IsOfFinOrder z}.Finite := by
  have p1 := Z.norm_p_lt_one (p := p)
  have key : ∀ (n : ℕ) (z : ℂ_[p]), z ^ p ^ n = 1 → ‖z - 1‖ < ‖(p : ℂ_[p])‖ → z = 1 := Nat.rec (by simp +contextual) fun n ih z e h => by
    obtain ⟨r, hr, k⟩ := exists_pow_sub (a := z) (b := 1) le_rfl (by simp) (h.trans p1).le p
    rw [one_pow] at k
    rw [ih (z ^ p) (by rwa [← pow_mul, ← pow_succ']) (k ▸ (norm_mul_le_of_le (add_le p1.le (hr.trans (h.trans p1).le)) le_rfl).trans_lt
      (by rwa [one_mul])), sub_self, zero_eq_mul, sub_eq_zero, add_eq_zero_iff_eq_neg] at k
    exact k.resolve_left fun e => h.not_ge (by rwa [e, norm_neg])
  obtain ⟨t, -, f, le⟩ := c.finite_cover_balls (e := ‖(p : ℂ_[p])‖) (norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.out.ne_zero))
  refine (f.biUnion (t := fun x => {z ∈ Metric.ball x ‖(p : ℂ_[p])‖ | IsOfFinOrder z}) fun x _ => Set.Subsingleton.finite fun a ha b hb => ?_).subset
    fun z h => let ⟨x, m, k⟩ := Set.mem_iUnion₂.1 (le h.1); Set.mem_iUnion₂.2 ⟨x, m, k, h.2⟩
  have : ‖a / b - 1‖ < ‖(p : ℂ_[p])‖ := by
    rw [div_sub_one hb.2.isUnit.ne_zero, norm_div, hb.2.norm_eq_one, div_one, ← mem_ball_iff_norm, ← IsUltrametricDist.ball_eq_of_mem hb.1]; exact ha.1
  obtain ⟨n, e⟩ := (pow_eq_one (div_eq_mul_inv a b ▸ ha.2.mul (by simpa [isOfFinOrder_iff_pow_eq_one] using hb.2)) (this.trans p1)).exists
  exact eq_of_div_eq_one (key n _ e this)

theorem exists_cl (χ : L.toSubgroup →ₜ* ℂ_[p]ˣ) (h : ∀ g, ‖(χ g).1 - 1‖ < 1) (u : Z.UnrOut S χ) :
    ∃ ξ : Cl L.toSubgroup S →ₜ* ℂ_[p]ˣ, ∀ x, ξ (toCl _ S x) = χ x := BaseAux.descend _ (by exact QuotientGroup.mk_surjective) χ fun x hx => by
  have c : Continuous fun g => (χ g).1 - 1 := (Units.continuous_val.comp χ.continuous).sub continuous_const
  obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty c.norm.continuousOn
  obtain ⟨δ, k, d1⟩ := exists_between (max_lt (h a) (Z.norm_p_lt_one (p := p)))
  rw [max_lt_iff] at k
  have d0 := (norm_nonneg _).trans_lt k.1
  refine Units.ext (eq_of_norm_sub_le_zero (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one d0.le d1) fun n => ?_))
  have n1 := fun g => Vec.Smooth.norm_unit (h g)
  let U : Subgroup L.toSubgroup := .ofDiv {g | ‖(χ g).1 - 1‖ ≤ δ ^ n} ⟨1, by simp [d0.le]⟩ fun a ha b hb => by
    simpa [← div_eq_mul_inv, div_sub_one, n1] using add_le ha ((norm_sub_rev _ _).trans_le hb)
  have le : χ.toMonoidHom.ker ≤ U := fun g (e : χ g = 1) => show ‖(χ g).1 - 1‖ ≤ δ ^ n by simp [e, d0.le]
  exact Subgroup.mem_sInf.1 ((QuotientGroup.eq_one_iff (N := clKer L.toSubgroup S) x).1 hx) U
    ⟨U.isOpen_of_mem_nhds ((c.norm.tendsto 1).eventually_le_const (u := δ ^ n) (by simp [d0])), (Abelianization.commutator_subset_ker _).trans le,
      ⟨n, fun g => show ‖(χ _).1 - 1‖ ≤ δ ^ n by simpa using norm_pow_sub (le_trans (ha (Set.mem_univ g)) k.1.le) k.2.le d1.le n⟩,
      fun w hw g hg => le (u w hw g hg)⟩

def hom {H : Subgroup GQ} {T} {α : GQ → ℂ_[p]} (h : Z.IsChar H T α) : H →ₜ* ℂ_[p]ˣ :=
  ⟨MonoidHom.toHomUnits ⟨⟨fun g => α g, h.one⟩, fun a b => h.mul a a.2 b b.2⟩,
    Units.continuous_iff.2 ⟨h.cont.restrict, Continuous.comp (g := fun g : H => α g) h.cont.restrict continuous_inv⟩⟩

variable {ω : ℕ → GQ → ℂ_[p]} {R : Set ℂ_[p]} (fin : R.Finite) (tor : ∀ z ∈ R, IsOfFinOrder z) (hG : IsFieldSeq L.toSubgroup G)
  (hS : IsPrimeSet L.toSubgroup S) (N : OpenSubgroup GQ)
  (h : ∀ᶠ m in NatHyperfilter, Z.IsChar (G m) .univ (ω m) ∧ ∀ g ∈ G m, ω m g ∈ R ∧ (g ∈ N → ‖ω m g - 1‖ < 1))
  (unr : ∀ v, Place.ofSeq p v ∉ S → ∀ᶠ m in NatHyperfilter, ∀ g ∈ G m, g ∈ (v m).I → ω m g = 1)
include fin tor hG hS h unr

theorem exists_kernel : ∃ M : GaloisSeq p, ∀ᶠ m in NatHyperfilter, ∀ g ∈ M.U m, g ∈ G m ∧ ω m g = 1 := by
  classical
  obtain ⟨M, hM⟩ := GaloisSeq.exists_field_subset L.mem_nhds_one
  have le : ∀ᶠ m in NatHyperfilter, M.U m ≤ G m := los_eventually_forall fun s k => (hG s).1 (hM ((M.ofSeq_mem_field s).2 k))
  obtain ⟨F, hF⟩ := hS.finite.exists_finset
  have u : ∀ᶠ m in NatHyperfilter, ∀ v : QPlace, v.char ∉ F.image (fun c : Germ (NatHyperfilter : Filter ℕ) ℕ => Quotient.out c m) → ∀ g ∈ G m, g ∈ v.I → ω m g = 1 := los_eventually_forall fun v k => unr v fun m => by
    obtain ⟨i, a, b⟩ := (k.and (Germ.coe_eq.1 ((Quotient.out_eq _).trans (Place.char_ofSeq (p := p) v)))).exists
    exact a (Finset.mem_image.2 ⟨_, (hF _).2 ⟨_, m, rfl⟩, b⟩)
  obtain ⟨e, he⟩ := (fin.eventually_all.2 fun z m => eventually_imp_distrib_left.2 (pow_eq_one (tor z m))).exists
  obtain ⟨b, hb⟩ := M.bdd_index
  obtain ⟨r, hr⟩ := M.bdd_ram
  obtain ⟨P, oP, hP⟩ := M.pro_p
  obtain ⟨Y, hY, H⟩ := (le.and (u.and h)).exists_mem
  have core : ∀ V : OpenSubgroup GQ, IsOpen (V.toSubgroup.normalCore : Set GQ) := fun V =>
    have : V.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ V.isClosed)
  suffices k : ∀ m, ∃ U : Subgroup GQ, U.Normal ∧ IsOpen (U : Set GQ) ∧ U.index ≤ (Nat.card R * b).factorial ∧
      (∃ T : Finset ℕ, T.card ≤ r + F.card ∧ ∀ v : QPlace, v.char ∉ T → v.I ≤ U) ∧
      (∀ g ∈ P ⊓ N.toSubgroup.normalCore, ∃ n : ℕ, g ^ p ^ n ∈ U) ∧ (m ∈ Y → ∀ g ∈ U, g ∈ G m ∧ ω m g = 1) by
    choose U h1 h2 h3 h4 h5 h6 using k
    exact ⟨⟨U, h1, h2, ⟨_, h3⟩, ⟨_, h4⟩, P ⊓ N.toSubgroup.normalCore, oP.inter (core N), h5⟩, mem_of_superset hY h6⟩
  intro m
  by_cases hm : m ∈ Y
  swap; exact ⟨⊤, inferInstance, isOpen_univ, Subgroup.index_top.trans_le (Nat.factorial_pos _), ⟨∅, by simp⟩, by simp [hm]⟩
  obtain ⟨le, u, ch, val⟩ := H m hm
  let f := (Units.coeHom _).comp (hom (Z.PadicHeckeCharacter.char_res ch le)).toMonoidHom
  have := fin.to_subtype
  have lc : IsLocallyConstant f := ((IsLocallyConstant.iff_continuous (Y := R) fun g : M.U m => ⟨f g, (val g (le g.2)).1⟩).2
    ((ch.cont.mono le).restrict.subtype_mk _)).comp Subtype.val
  let V : OpenSubgroup GQ := ⟨f.ker.map (M.U m).subtype, (M.isOpen m).isOpenMap_subtype_val _ (lc {1})⟩
  obtain ⟨T, cT, hT⟩ := hr m
  refine ⟨V.toSubgroup.normalCore, inferInstance, core V, ?_, ⟨T ∪ F.image (fun c : Germ (NatHyperfilter : Filter ℕ) ℕ => Quotient.out c m),
    (Finset.card_union_le ..).trans (add_le_add cT Finset.card_image_le), fun v n g hg a => ?_⟩, fun g hg => ?_, fun _ g hg => ?_⟩
  · have := V.toSubgroup.quotient_finite_of_isOpen V.isOpen
    rw [Subgroup.normalCore_eq_ker, Subgroup.index_ker]
    refine (Subgroup.card_le_card_group _).trans (Nat.card_perm.trans_le (Nat.factorial_le ((Subgroup.index_map_subtype f.ker).trans_le ?_)))
    rw [← f.ker_toHomUnits, Subgroup.index_ker]
    exact Nat.mul_le_mul (Set.ncard_le_ncard_of_injOn (s := .range f.toHomUnits) Units.val (Set.forall_mem_range.2 fun g => (val g (le g.2)).1)
      Units.val_injective.injOn fin) (hb m)
  · rw [Finset.notMem_union] at n
    have k := (M.normal m).conj_mem g (hT v n.1 hg) a
    exact ⟨⟨_, k⟩, u (a • v) (by rw [QPlace.char_smul]; exact n.2) _ (le k) (by simpa [QPlace.mem_I_smul, mul_assoc]), rfl⟩
  · obtain ⟨n, hn⟩ := hP m g hg.1
    refine ⟨n + e, fun a => ?_⟩
    have k := (M.normal m).conj_mem _ hn a
    exact ⟨⟨_, k⟩ ^ p ^ e, (map_pow f _ _).trans (he _ (val _ (le k)).1 ((val _ (le k)).2 (N.toSubgroup.normalCore.pow_mem hg.2 _ a))),
      by simp [pow_add, pow_mul]⟩
  · obtain ⟨g, e, rfl⟩ := V.toSubgroup.normalCore_le hg
    exact ⟨le g.2, e⟩

theorem exists_limit : ∃ χ : L.toSubgroup →ₜ* ℂ_[p]ˣ, (∀ᶠ x in 𝓝 1, χ x = 1) ∧ App (fun x => (χ x).1) ω := by
  obtain ⟨M, hM⟩ := exists_kernel fin tor hG hS N h unr
  have : M.field.toSubgroup.Normal := by first | infer_instance | exact?
  have le : M.field ≤ L := LimitField.le_of_ofSeq fun s k => (hG s).2 ((hM.and ((M.ofSeq_mem_field s).1 k)).mono fun _ a => (a.1 _ a.2).1)
  let q := QuotientGroup.mk' M.field.toSubgroup
  choose s hs using fun x : L.toSubgroup => M.field.exists_ofSeq x
  have es : ∀ x, q (ofSeq p (s x)) = q x := fun x => (QuotientGroup.eq.2 (hs x)).symm
  have ms := fun x : L.toSubgroup => (hG _).1 ((L.toSubgroup.mul_mem_cancel_left x⁻¹.2).1 (le (hs x)))
  choose f _ hf using fun x => (Ultrafilter.eventually_exists_mem_iff (P := fun z m => ω m (s x m) = z) fin).1
    ((h.and (ms x)).mono fun _ a => ⟨_, (a.1.2 _ a.2).1, rfl⟩)
  have key : ∀ t (x : L.toSubgroup), q (ofSeq p t) = q x → ∀ᶠ m in NatHyperfilter, ω m (t m) = f x := fun t x e => by
    filter_upwards [h, hM, hf x, ms x, (M.ofSeq_mem_field ((s x)⁻¹ * t)).1 (by rw [map_mul, map_inv]; exact QuotientGroup.eq.1 ((es x).trans e.symm))]
      with m h k a b c
    have := h.1.mul _ b _ (k _ c).1
    rw [(k _ c).2, a] at this; simpa using this
  have one : ∀ᶠ x in 𝓝 1, f x = 1 := mem_of_superset (continuous_subtype_val.tendsto (1 : L.toSubgroup) M.field.mem_nhds_one) fun x m =>
    let ⟨_, a, b⟩ := (h.and (key 1 x (QuotientGroup.eq.2 (by simpa using m)))).exists; b.symm.trans a.1.one
  let χ := MonoidHom.toHomUnits ⟨⟨f, one.self_of_nhds⟩, fun x y => (eventually_const (f := (NatHyperfilter : Filter ℕ))).1 (by
    filter_upwards [h, ms x, ms y, hf x, hf y, key (s x * s y) (x * y) (by simp [es])] with m h a b c d e
    exact e.symm.trans ((h.1.mul _ a _ b).trans (congrArg₂ _ c d)))⟩
  have : ∀ᶠ x in 𝓝 1, χ x = 1 := one.mono fun _ h => Units.ext h
  exact ⟨⟨χ, continuous_of_continuousAt_one χ (EventuallyEq.continuousAt this)⟩, this, fun s m => key s ⟨_, m⟩ rfl⟩

end ArtinSoluble.L.Fam.LimitFieldTwists
