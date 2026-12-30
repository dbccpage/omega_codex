import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.MayerVietoris.AdelicDomains
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaLattices
noncomputable section
open scoped Classical
open Matrix Filter Topology Function
namespace ArtinAllFields.EF.Op.EulerCycleRatio
open Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc
open _root_.ArtinAllFields.Kron (IsTest IsDist)
open ArtinSoluble.Z.K.Ad (val)
variable {p N : ℕ} {k K R M I : Type} [Field k] [Field K] [NumberField K] [Algebra k K] [CommRing R] [Fintype I] {S T : Set (Pl K)}
  {𝒜 : Set (Mat K N N → R)} {y : Mat K N N} {g : GA K N} {h φ : Mat K N N → R}

theorem exists_rel (fin : S.Finite) (h : y ∈ invOn N S) : ∃ g, Tr.Rel S y g := (Tr.exists_lift fin).elim fun _ e => ⟨_, e.2 ⟨y, h⟩⟩

theorem rel_mono (h : Tr.Rel S y g) (le : T ⊆ S) : Tr.Rel T y g := by
  rw [Tr.Rel, ← MayerVietoris₅.idem_mul le, mul_smul, mul_smul, h]

theorem val_rel (h : Tr.Rel S y g) : idem S • (y - 1) + 1 = (part S g).val := by rw [val_part', smul_sub, smul_sub, h, add_comm]

theorem det_near {U : Set (SquareMatrix₁₃ N K)} (h : Near T U y) (sing : ∀ l ∈ U, ¬ IsUnit l) {v} (hv : v ∈ T) : ev v y.det = 0 := by
  have e (y : Mat K N N) : ev v (idem T • y).det = ev v y.det := by
    simp only [RingHom.map_det, RingHom.mapMatrix_apply, map_idem_smul, if_pos hv]
  refine (e y).symm.trans (closure_minimal ?_ (isClosed_eq (MayerVietoris₅.continuous_det v) continuous_const) h)
  rintro _ ⟨l, m, rfl⟩
  have : l.det = 0 := by simpa [isUnit_iff_isUnit_det] using sing l m
  exact (e _).trans (by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, this, map_zero, map_zero])

theorem wild_nonempty {j : ℕ} (hj : j.Prime) : (wild j K).Nonempty := by
  obtain ⟨m, hm, h⟩ := exists_max_ideal_of_mem_nonunits (a := (j : NumberField.RingOfIntegers K)) fun u =>
    (Nat.prime_iff_prime_int.1 hj).not_unit (.of_map (algebraMap ℤ (NumberField.RingOfIntegers K)) _ (by simpa using u))
  exact ⟨⟨m, hm.isPrime, fun e => hj.ne_zero (by simpa [e] using h)⟩, h⟩

variable (k) in
def parabSub (F : CoordSubspace K N × CoordSubspace K N) : Submodule k (SquareMatrix₁₃ N K) where
  carrier := parab F
  zero_mem' _ _ := by simp
  add_mem' a b x m := by rw [add_mulVec]; exact add_mem (a x m) (b x m)
  smul_mem' c _ a x m := by rw [smul_mulVec]; exact F.2.smul_of_tower_mem c (a x m)

theorem IsDegenerateHomSimplex.anti {r t : List (MatrixSiteVertex k K N)} (h : IsDegenerateHomSimplex r) (le : t ⊆ r) : IsDegenerateHomSimplex t :=
  h.imp fun _ => .imp (.imp_right fun h v m => h v (le m)) (.imp_right fun h v m => h v (le m))

theorem dead_empty_list [NeZero N] : IsDegenerateHomSimplex ([] : List (MatrixSiteVertex k K N)) := ⟨⊥, .inl ⟨bot_ne_top, by simp⟩⟩

theorem IsDegenerateHomSimplex.disjoint {r : List (MatrixSiteVertex k K N)} (h : IsDegenerateHomSimplex r) {j : ℕ} (hj : j.Prime) : Disjoint (dom p j K N) (supp p j T r) := by
  refine Set.disjoint_left.2 fun y ⟨inv, v, hv, ne⟩ ⟨a, b, _⟩ => ?_
  obtain ⟨F, ⟨n, h⟩ | ⟨n, h⟩⟩ := h
  · refine ne (det_near a (fun l m u => n (eq_top_iff.2 fun x _ => ?_)) hv)
    obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 u x
    exact (iSup₂_le h : ⨆ v ∈ r, v.2 ≤ parabSub k (⊤, F)) m x trivial
  · have := Fact.mk hj
    obtain ⟨v, hv⟩ := wild_nonempty (K := K) hj
    obtain ⟨g, hg⟩ := exists_rel (y := y) (MayerVietoris₅.finite_wild (p := j)) fun v m => inv v (MayerVietoris₅.wild_mul.ge (.inr m))
    rw [Kills, val_rel hg, ← coe_units_inv] at b
    refine ((GeneralLinearGroup.det (part (wild j K) g)⁻¹).isUnit.map (ev v)).ne_zero (det_near b (fun ξ m u => ?_) hv)
    obtain ⟨f, hf, f0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ((mulVec_injective_of_isUnit u).ne f0)
    have := m (vecMulVec f (Pi.single i ((ξ *ᵥ f) i)⁻¹)) (by
      simp only [Submodule.mem_iInf]
      exact fun v m => h v m fun x _ => by rw [vecMulVec_mulVec, op_smul_eq_smul]; exact F.smul_mem _ hf)
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_single, mul_inv_cancel₀ (by simpa using hi), ← map_one (algebraMap ℚ K), Algebra.trace_algebraMap] at this
    exact (Module.finrank_pos (R := ℚ) (M := K)).ne' (by simpa using this)

theorem ev_det_congr {y' : Mat K N N} (h : idem S • y = idem S • y') {v} (hv : v ∈ S) : ev v y.det = ev v y'.det := by
  simpa only [RingHom.map_det, RingHom.mapMatrix_apply, map_idem_smul, if_pos hv] using congrArg (ev v ·.det) h

theorem detOn_eq (h : idem S • y = idem S • g.val) : detOn S y = part S g.det := by
  have : idem S * (y.det - 1) + 1 = (part S g.det).val := by
    refine DFunLike.ext _ _ fun v => show ev v (idem S * (y.det - 1) + 1) = ev v (part S g.det).val from ?_
    rw [ev_part, map_add, map_mul, ArtinSoluble.Z.K.Ad.ev_idem]
    split_ifs with m
    exacts [by simp [ev_det_congr h m], by simp]
  simp [detOn, this]

theorem continuousAt_cl (fin : S.Finite) (x) (h : y ∈ invOn N S) : ContinuousAt (cl S x) y := by
  obtain ⟨L, c, e⟩ := Tr.exists_lift (N := N) fin
  refine continuousAt_const.div' (ContinuousOn.continuousAt (continuousOn_iff_continuous_restrict.2 ?_) ((Tr.isOpen_invOn fin).mem_nhds h))
  exact Continuous.congr (f := fun y => part S (L y).det) (by fun_prop) fun y => (detOn_eq (e y)).symm

theorem move_univ (γ : GeneralLinearOver K N × GeneralLinearOver K N) : move .univ γ y = (rat γ.2).val * y * (rat γ.1⁻¹).val := by simp only [move, part_univ]

theorem det_rat (γ : GeneralLinearOver K N) : (rat γ).det = princ γ.det := GeneralLinearGroup.map_det ..

theorem cl_mul (x u) : cl S (x * u) y = cl S x y * part Sᶜ u := by rw [cl, map_mul, mul_div_right_comm]; rfl

theorem cl_translate (fin : S.Finite) (h : y ∈ invOn N S) (x) (a b : GA K N) : cl S x (a.val * y * b.val) = cl S x y / part S (a.det * b.det) := by
  obtain ⟨g, h⟩ := exists_rel fin h
  rw [cl, cl, detOn_eq h, detOn_eq ((h.left a).mul b), div_div]
  simp only [map_mul, mul_assoc, mul_left_comm]

theorem cl_move (fin : S.Finite) (h : y ∈ invOn N S) (x) (γ : GeneralLinearOver K N × GeneralLinearOver K N) :
    cl S (x * princ (γ.1.det / γ.2.det)) (move .univ γ y) = cl S x y * princ (γ.1.det / γ.2.det) := by
  rw [cl_mul, move_univ, cl_translate fin h, det_rat, det_rat, ← map_mul, map_inv, ← div_eq_mul_inv, ← inv_div γ.1.det, map_inv, map_inv, div_inv_eq_mul,
    mul_assoc, part_mul_compl]

theorem det_move (x : (Af K)ˣ) (γ : GeneralLinearOver K N × GeneralLinearOver K N) : (x * princ (γ.1.det / γ.2.det)).val * (move .univ γ y).det = x.val * y.det := by
  have : x * princ (γ.1.det / γ.2.det) * (rat γ.2).det * (rat γ.1⁻¹).det = x := by simp [det_rat, ← mul_div_assoc]
  conv_rhs => rw [← this]
  simp only [move_univ, det_mul, Units.val_mul, GeneralLinearGroup.val_det_apply]
  ring

theorem exists_test (m : h ∈ locs S 𝒜) : ∃ Y, IsTest (invOn N S) Y ∧ support h ⊆ Y := by
  induction m using Submodule.span_induction with
  | mem _ h => obtain ⟨U, t, a, -, rfl⟩ := h; exact ⟨U, t, Set.support_indicator_subset⟩
  | zero => exact ⟨∅, .empty, by simp⟩
  | add _ _ _ _ a b => exact a.elim fun _ a => b.elim fun _ b => ⟨_, a.1.union b.1, (support_add _ _).trans (Set.union_subset_union a.2 b.2)⟩
  | smul _ _ _ a => exact a.imp fun _ => .imp_right (support_const_smul_subset _ _).trans

theorem invOn_of_ne (m : h ∈ locs S 𝒜) (n : h y ≠ 0) : y ∈ invOn N S := (exists_test m).elim fun _ h => h.1.3 (h.2 n)

theorem exists_germ (m : h ∈ locs S 𝒜) (y) : ∃ a ∈ Submodule.span R 𝒜, h =ᶠ[𝓝 y] a := by
  induction m using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨U, t, a, m, rfl⟩ := h
    by_cases c : y ∈ U
    · exact ⟨a, Submodule.subset_span m, (t.2.eventually_mem c).mono fun _ c => Set.indicator_of_mem c _⟩
    · exact ⟨0, zero_mem _, (t.isClopen.compl.2.eventually_mem c).mono fun _ c => Set.indicator_of_notMem c _⟩
  | zero => exact ⟨0, zero_mem _, .rfl⟩
  | add _ _ _ _ a b => exact a.elim fun _ a => b.elim fun _ b => ⟨_, add_mem a.1 b.1, a.2.add b.2⟩
  | smul c _ _ a => exact a.elim fun _ a => ⟨_, Submodule.smul_mem _ c a.1, a.2.const_smul c⟩

theorem indicator_mem {U} (t : IsTest (invOn N S) U) (m : h ∈ Submodule.span R 𝒜) : U.indicator h ∈ locs S 𝒜 := by
  induction m using Submodule.span_induction with
  | mem _ h => exact Submodule.subset_span ⟨U, t, _, h, rfl⟩
  | zero => simp
  | add _ _ _ _ a b => rw [Set.indicator_add']; exact add_mem a b
  | smul c f _ a => exact (congrArg (· ∈ locs S 𝒜) (Set.indicator_const_smul U c f)).mpr (Submodule.smul_mem _ c a)

theorem isDist_ind (O : Set (Mat K N N)) (h : Mat K N N → R) : IsDist O (·.indicator h) := fun _ _ _ _ d => Set.indicator_union_of_disjoint d _

theorem mem_locs_iff_compact_support_locally_span (fin : S.Finite) {h} : h ∈ locs S 𝒜 ↔
    (∃ Y ⊆ invOn N S, IsCompact Y ∧ support h ⊆ Y) ∧ ∀ y ∈ invOn N S, ∃ a ∈ Submodule.span R 𝒜, h =ᶠ[𝓝 y] a := by
  refine ⟨fun m => ⟨(exists_test m).imp fun _ h => ⟨h.1.3, h.1.1, h.2⟩, fun y _ => exists_germ m y⟩, fun ⟨⟨Y, le, c, su⟩, loc⟩ => ?_⟩
  have o := Tr.isOpen_invOn (N := N) fin
  choose! U t m using fun y (m : y ∈ Y) => Kron.exists_test (o.mem_nhds (le m))
  obtain ⟨s, hs, cov⟩ := c.elim_nhds_subcover U fun y h => (t y h).2.mem_nhds (m y h)
  have t := Kron.IsTest.biUnion fun y m => t y (hs y m)
  rw [← Set.indicator_eq_self.2 (su.trans cov)]
  refine (isDist_ind _ h).mem_of_local t (Q := (locs S 𝒜).toAddSubgroup) fun y m => ?_
  obtain ⟨a, ha, e⟩ := loc y (t.3 m)
  refine Kron.eventually_smallTestSets.2 ⟨_, inter_mem e (o.mem_nhds (t.3 m)), fun V v => ?_⟩
  rw [Set.indicator_congr (g := a) fun _ m => (v.3 m).1]
  exact indicator_mem (v.mono Set.inter_subset_right) ha

theorem mul_mem_locs_of_locally_constant (fin : S.Finite) {φ h} (sm : ∀ y ∈ invOn N S, ∀ᶠ y' in 𝓝 y, φ y' = φ y) (m : h ∈ locs S 𝒜) : φ * h ∈ locs S 𝒜 :=
  (mem_locs_iff_compact_support_locally_span fin).2 ⟨(exists_test m).imp fun _ h => ⟨h.1.3, h.1.1, (support_mul_subset_right _ _).trans h.2⟩, fun y c =>
    (exists_germ m y).elim fun _ a => ⟨_, Submodule.smul_mem _ (φ y) a.1, EventuallyEq.mul (g := fun _ => φ y) (sm y c) a.2⟩⟩

theorem mul_mem_of {𝒜'} (e : ∀ a ∈ 𝒜, ∃ b ∈ 𝒜', (invOn N S).EqOn (φ * a) b) (m : h ∈ locs S 𝒜) : φ * h ∈ locs S 𝒜' := by
  refine (Submodule.span_le (p := (locs S 𝒜').comap (LinearMap.mulLeft R φ))).2 ?_ m
  rintro _ ⟨U, t, a, m, rfl⟩
  obtain ⟨b, m, e⟩ := e a m
  exact Submodule.subset_span ⟨U, t, b, m, .trans (funext fun _ => (Set.indicator_mul_right ..).symm) (Set.indicator_congr (e.mono t.3))⟩

def mulHomeo (a b : GA K N) : Mat K N N ≃ₜ Mat K N N := ⟨a.mulLeft.trans b.mulRight,
  (continuous_const.mul continuous_id).mul continuous_const, continuous_const.mul (continuous_id.mul continuous_const)⟩

theorem translate_mem_locs (a b : GA K N) (st : ∀ α ∈ 𝒜, (fun y => α (a.val * y * b.val)) ∈ 𝒜) (m : h ∈ locs S 𝒜) : (fun y => h (a.val * y * b.val)) ∈ locs S 𝒜 := by
  refine (Submodule.span_le (p := (locs S 𝒜).comap (LinearMap.funLeft R R (mulHomeo a b)))).2 ?_ m
  rintro _ ⟨U, t, α, m, rfl⟩
  exact Submodule.subset_span ⟨mulHomeo a b ⁻¹' U, ⟨(mulHomeo a b).isCompact_preimage.2 t.1, t.2.preimage (mulHomeo a b).continuous,
    fun y m v c e => t.3 m v c (show ev v (a.val * y * b.val).det = 0 by simp [e])⟩, _, st α m, rfl⟩

theorem smooth_cl (fin : S.Finite) {ξ : (Af K)ˣ → M} (sm : IsLocallyConstant ξ) (x) : ∀ y ∈ invOn N S, ∀ᶠ y' in 𝓝 y, ξ (cl S x y') = ξ (cl S x y) :=
  fun _ m => (continuousAt_cl fin x m).eventually (sm.eventually_eq _)

theorem smul_invOn (z : (Af K)ˣ) : z.val • y ∈ invOn N S ↔ y ∈ invOn N S := forall₂_congr fun v _ => by simp [(z.isUnit.map (ev v)).ne_zero]

theorem cl_smul (fin : S.Finite) (h : y ∈ invOn N S) (x z : (Af K)ˣ) : cl S x (z.val • y) = cl S x y * part S z⁻¹ ^ N := by
  have := cl_translate fin h x (GeneralLinearGroup.scalar _ z) 1
  rw [Units.val_one, mul_one] at this
  rw [Algebra.smul_def]
  exact this.trans (by simp [div_eq_mul_inv])

end ArtinAllFields.EF.Op.EulerCycleRatio
