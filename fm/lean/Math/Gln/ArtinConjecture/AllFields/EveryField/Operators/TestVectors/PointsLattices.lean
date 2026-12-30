import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestOperatorDefs
noncomputable section
open scoped Classical Pointwise
open Matrix Module Topology Function
namespace ArtinAllFields.EF.Op.TestVectors₂
open Ch ArtinAllFields.Cx Lc
open scoped ArtinAllFields.Cx.Tr
open Tr (off mem_off)
variable {p N : ℕ} {K : Type} [Field K] [NumberField K] (X : Side p K) {S T T' 𝔲 : Set (Pl K)} {U : Subgroup (GA K N)} {y : Mat K N N} {a b g u : GA K N}

theorem rel_mono (h : Tr.Rel S y g) (le : T ⊆ S) : Tr.Rel T y g := mat_ext fun v => by
  simp only [map_idem_smul]; split_ifs with m; exacts [h.map (le m), rfl]

theorem gOf_eq (h : Tr.Rel S y g) (le : T ⊆ S) : gOf T y = part T g :=
  part_eq_iff.2 (Eq.trans (Eq.symm (Classical.epsilon_spec (p := Tr.Rel T y) ⟨g, rel_mono h le⟩)) (rel_mono h le))

theorem exists_rel (fin : S.Finite) (h : y ∈ invOn N S) : ∃ g, Tr.Rel S y g := let ⟨_, _, r⟩ := Tr.exists_lift (N := N) fin; ⟨_, r ⟨y, h⟩⟩

theorem continuousAt_gOf (fin : S.Finite) (le : T ⊆ S) (h : y ∈ invOn N S) : ContinuousAt (gOf T) y := by
  obtain ⟨L, c, r⟩ := Tr.exists_lift (N := N) fin
  refine (continuousOn_iff_continuous_restrict.2 ?_).continuousAt ((Tr.isOpen_invOn fin).mem_nhds h)
  exact ((continuous_part T).comp c).congr fun y => (gOf_eq (r y) le).symm

theorem move_one : move T 1 y = y := by simp [move]
theorem move_mul (γ δ) : move T (γ * δ) y = move T γ (move T δ y) := by
  simp only [move, Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev, map_mul, Units.val_mul, mul_assoc]

variable (T) in
def moveHomeo (γ : GeneralLinearOver K N × GeneralLinearOver K N) : Mat K N N ≃ₜ Mat K N N :=
  ⟨⟨move T γ, move T γ⁻¹, fun _ => by simp [← move_mul, move_one], fun _ => by simp [← move_mul, move_one]⟩,
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const, (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const⟩

theorem move_invOn (γ) : move T γ y ∈ invOn N S ↔ y ∈ invOn N S := forall₂_congr fun v _ => by
  have (a : GA K N) : ev v a.val.det ≠ 0 := ((isUnits_det_units _).map _).ne_zero
  simp only [move, det_mul, map_mul, ne_eq, mul_eq_zero, this, false_or, or_false]

theorem rel_move (h : Tr.Rel S y g) (T γ) : Tr.Rel S (move T γ y) (part T (rat γ.2) * g * part T (rat γ.1⁻¹)) := (h.left _).mul _

theorem mv_one (z : Pt N N K) : mv X 𝔲 1 z = z := by simp [mv, move_one]
theorem mv_mul (γ δ) (z : Pt N N K) : mv X 𝔲 (γ * δ) z = mv X 𝔲 γ (mv X 𝔲 δ z) := by simp [mv, move_mul, mul_assoc]

theorem nat_move (h : Tr.Rel S y g) (le : T ⊆ S \ 𝔲) (γ) : X.nat (gOf T (move 𝔲ᶜ γ y)) = part T (X.emb γ.2 * X.nat g * (X.emb γ.1)⁻¹) := by
  rw [gOf_eq (rel_move h _ γ) fun _ m => (le m).1]
  simp [part_part, X.nat_part, Set.inter_eq_left.2 (show T ⊆ 𝔲ᶜ from fun _ m => (le m).2), Side.emb]

theorem lat_mv (fin : S.Finite) (le : T ⊆ S \ 𝔲) {z : Pt N N K} (h : z.2 ∈ invOn N S) (γ j) :
    lat X T U (γ.2 • j) (mv X 𝔲 γ z) = X.latAct γ.1 (lat X T U j z) := by
  obtain ⟨g, h⟩ := exists_rel fin h
  change _ = X.emb γ.1 • lat X T U j z
  simp only [lat, mv]
  rw [nat_move X h le, gOf_eq h fun _ m => (le m).1, smul_smul, show (γ.2 • j).g = γ.2 * j.g from rfl]
  congr 1
  rw [Tr.eq_iff T]; simp [mul_assoc, part_part, X.nat_part]

variable (T U) in
def back (b : GA K N) (j : SubspaceFlagVertex K N) : Set (GA K N) := {g | part T (b⁻¹ * (X.nat g)⁻¹ * X.emb j.g) ∈ U}

theorem clopen_back (o : IsOpen (U : Set (GA K N))) (b j) : IsClopen (back X T U b j) :=
  IsClopen.preimage ⟨U.isClosed_of_isOpen o, o⟩ ((continuous_part T).comp (((continuous_nat X).inv.const_mul b⁻¹).mul_const (X.emb j.g)))

theorem part_mem_back {j} : part T g ∈ back X T U b j ↔ g ∈ back X T U b j := by simp [back, X.nat_part, part_part]

theorem finite_cosets (o : IsOpen (U : Set (GA K N))) {C : Set (GA K N)} (c : IsCompact C) : ((· • (U : Set (GA K N))) '' C).Finite := by
  have := QuotientGroup.discreteTopology o
  refine ((c.image (QuotientGroup.continuous_mk (N := U))).finite_of_discrete.image fun q => q.out • (U : Set (GA K N))).subset ?_
  rintro _ ⟨a, m, rfl⟩
  exact ⟨_, ⟨a, m, rfl⟩, (leftCoset_eq_iff _).2 (QuotientGroup.eq.1 (QuotientGroup.out_eq' _))⟩

theorem isSch_stdTest : IsSch .univ (stdTest : Mat K N N → ℤ) := by
  let O : Subring (Mat K N N) := (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K).matrix
  have cpt : IsCompact (O : Set (Mat K N N)) := ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles.matrix
  convert Lc.IsSch.ite ⟨cpt, ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂.matrix, Set.subset_univ _⟩ (1 : ℤ) using 2
  unfold stdTest; congr

variable (S) in
def st (b : GA K N) (y : Mat K N N) (a : GA K N) : ℤ := stdTest (idem Sᶜ • (b⁻¹.val * y * a.val))

theorem st_mul {v} (hu : u ∈ off S (cong p K N)) (hv : v ∈ off S (cong p K N)) : st S (b * v) y (a * u) = st S b y a := by
  let O : Subring (Mat K N N) := (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K).matrix
  have m {u} (h : u ∈ cong p K N) : u.val ∈ O := Lc.entry_mem_integers_of_mem_cong h
  have inv {u v} (hu : u ∈ cong p K N) (hv : v ∈ cong p K N) (y : Mat K N N) : (stdTest (v.val * y * u.val) : ℤ) = stdTest y := by
    refine if_congr (?_ : v.val * y * u.val ∈ O ↔ y ∈ O) rfl rfl
    exact ⟨fun h => by simpa [-coe_units_inv, mul_assoc] using O.mul_mem (O.mul_mem (m (inv_mem hv)) h) (m (inv_mem hu)),
      fun h => O.mul_mem (O.mul_mem (m hv) h) (m hu)⟩
  refine .trans (congrArg stdTest ?_) (inv (mem_off.1 hu) (mem_off.1 (inv_mem hv)) _)
  simp only [val_part]
  simp [-coe_units_inv, add_mul, mul_add, smul_smul, idem_mul, mul_assoc]

theorem st_congr {a' b'} (hb : part Sᶜ b' = part Sᶜ b) (ha : part Sᶜ a' = part Sᶜ a) : st S b' y a' = st S b y a := by
  simpa using st_mul (p := 1) (S := S) (y := y) (a := a) (b := b) (u := a⁻¹ * a') (v := b⁻¹ * b') (by simp [mem_off, ha]) (by simp [mem_off, hb])

theorem st_conj (u v : GA K N) : st S b (v.val * y * u.val) a = st S (v⁻¹ * b) y (u * a) := by simp [st, -coe_units_inv, mul_assoc]

theorem st_smooth (b a : GA K N) : IsLocallyConstant (st S b · a) :=
  isSch_stdTest.1.comp_continuous (((continuous_const_mul b⁻¹.val).mul_const a.val).const_smul (idem Sᶜ))

variable (S) in
theorem st_compact (b a : GA K N) : ∃ C, IsCompact C ∧ ∀ y, st S b y a ≠ 0 → idem Sᶜ • y ∈ C :=
  ⟨_, isSch_stdTest.2.image ((continuous_const_mul b.val).mul_const a⁻¹.val), fun y n => ⟨_, subset_tsupport stdTest n, by simp [-coe_units_inv, mul_assoc]⟩⟩

variable [Fact p.Prime]

theorem st_move (lev : IsLev p S) (le : 𝔲 ⊆ S) (γ) : st S (X.emb γ.2 * b) (move 𝔲ᶜ γ y) (X.emb γ.1 * a) = st S b y a := by
  have (γ : GeneralLinearOver K N) (a) : part Sᶜ ((part 𝔲ᶜ (rat γ))⁻¹ * (X.emb γ * a)) = part Sᶜ a := ga_ext fun v => by
    by_cases h : v ∈ S
    · simp [h]
    · simp [h, mt (@le v) h, mt (fun m : v ∈ X.P => lev.wild (X.nonempty.2.1 m)) h]
  rw [move, st_conj, map_inv, map_inv]
  exact st_congr (this _ _) (this _ _)

variable (T) in
theorem lat_fin (o : IsOpen (U : Set (GA K N))) (s : List (SubspaceFlagVertex K N)) : ∃ F : Finset _, ∀ z, ∃ γ, s.map (fun j => X.latAct γ (lat X T U j z)) ∈ F := by
  let e (j : SubspaceFlagVertex K N) := part T (X.emb j.g)
  obtain ⟨F, hF⟩ := X.finite_classes (U := ⨅ j ∈ s, U.comap (MulAut.conj (e j)).symm.toMonoidHom) (by
    simp only [Subgroup.coe_iInf]
    exact s.finite_toSet.isOpen_biInter fun j _ => o.preimage ((continuous_const_mul (e j)⁻¹).mul_const (e j)))
  refine ⟨F.image fun t => s.map fun j => (t * e j) • (U : Set (GA K N)), fun z => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, ∀ j, lat X T U j z = (x * e j) • (U : Set (GA K N)) := ⟨mix T ((X.nat (gOf T z.2))⁻¹, z.1), fun j => by
    unfold lat; congr 1; rw [Tr.eq_iff T]; simp [e, part_part]⟩
  obtain ⟨γ, u, hu, m⟩ := hF x
  refine ⟨γ, Finset.mem_image.2 ⟨_, m, List.map_congr_left fun j hj => Eq.symm ?_⟩⟩
  change X.emb γ • lat X T U j z = _
  rw [hx, smul_smul, leftCoset_eq_iff]
  simpa [mul_assoc] using Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hu j) hj

namespace IsLvl
variable {X} (h : IsLvl X S 𝔲 U)
include h

theorem part_mem (le : T ⊆ 𝔲ᶜ) : part T u ∈ U ↔ part T u ∈ cong p K N := by
  rw [h.mem]; simp [part_part, Set.inter_eq_right.2 le, (Set.subset_compl_iff_disjoint_left.1 le).inter_eq]

theorem split : u ∈ U ↔ part (S \ 𝔲) u ∈ U ∧ u ∈ off (S \ 𝔲) U := by
  refine ⟨fun m => ?_, fun m => part_mul_compl (S \ 𝔲) u ▸ U.mul_mem m.1 m.2⟩
  have le : S \ 𝔲 ⊆ 𝔲ᶜ := fun _ m => m.2
  have := (h.part_mem (u := u) le).2 (by simpa only [part_part, Set.inter_eq_left.2 le] using part_mem_cong (S \ 𝔲) ((h.mem u).1 m).2)
  exact ⟨this, (U.mul_mem_cancel_left this).1 (by rwa [part_mul_compl])⟩

theorem off_le (m : u ∈ off (S \ 𝔲) U) : u ∈ off S (cong p K N) := by
  have := part_mem_cong Sᶜ ((h.mem _).1 (mem_off.1 m)).2
  rwa [part_part, Set.inter_eq_left.2 (Set.compl_subset_compl.2 h.le), part_part, Set.inter_eq_left.2 (Set.compl_subset_compl.2 Set.diff_subset)] at this

theorem lat_eq {j z} : lat X (S \ 𝔲) U j z = b • (U : Set (GA K N)) ↔ gOf (S \ 𝔲) z.2 ∈ back X (S \ 𝔲) U b j ∧ b⁻¹ * z.1 ∈ off (S \ 𝔲) U := by
  rw [eq_comm, lat, leftCoset_eq_iff, h.split]
  simp [back, mem_off, mul_assoc]

end IsLvl

theorem isLvl_cong (lev : IsLev p S) (le : 𝔲 ⊆ S) : IsLvl X S 𝔲 (cong p K N) :=
  ⟨lev, le, isOpen_cong, isCompact_cong, fun u => ⟨fun m => ⟨part_mem_cong _ m, part_mem_cong _ m⟩, fun m => part_mul_compl 𝔲 u ▸ mul_mem m.1 m.2⟩,
    X.coset_good isOpen_cong le_rfl⟩

end ArtinAllFields.EF.Op.TestVectors₂
