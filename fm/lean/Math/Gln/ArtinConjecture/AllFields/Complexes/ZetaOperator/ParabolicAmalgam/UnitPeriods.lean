import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ParabolicAmalgam.DistributionCochains
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ParabolicAmalgam.EndCoordinates
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Trace
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KroneckerKernel
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.ParabolicAmalgam
open Matrix Ch ArtinAllFields.Cx Lc AmalgamFibre Topology
open Blk (ad LeviBlockGroup val_ad)
open ArtinSoluble.Z.K.Ad (integralFiniteAdeles₈ ev_ext ev_idem)
open Kron (IsTest IsDist)
attribute [-simp] coe_units_inv
open Kron (kuhn)
open scoped Pointwise
variable {p n : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S T : Set (Pl K)}
  {χ : (Af K)ˣ →* Rˣ} {a : LeviBlockGroup n (Af K)} {b : Bool} {s : List (AmalgamVertex n K)} {c : List (AmalgamVertex n K) → Set (Fin n → Af K) → R} {U U' : Set (Fin n → Af K)}
  {x : AmalgamVertex n K} {w : Fin n → Af K} {u : Kron.Rat K (Fin n)}

theorem vec_ext {w w' : Fin n → Af K} (h : ∀ v i, ev v (w i) = ev v (w' i)) : w = w' := funext fun i => ev_ext fun v => h v i

theorem closed_val : IsClosedEmbedding (Subtype.val : supportedOnPlaces (Fin n) T → _) :=
  Function.LeftInverse.isClosedEmbedding Blk.toPl_val_eq_self Blk.continuous_toPl_supportedOnPlaces continuous_subtype_val

theorem test_val (h : IsTest .univ U) : IsTest .univ {q : supportedOnPlaces (Fin n) T | q.1 ∈ U} :=
  ⟨closed_val.isCompact_preimage h.1, h.2.preimage continuous_subtype_val, Set.subset_univ _⟩

theorem smul_val (q : supportedOnPlaces (Fin n) T) (S) : idem S • q.1 = idem (S ∩ T) • q.1 := by rw [← idem_mul, mul_smul, Blk.mem_supportedOnPlaces.1 q.2]

variable (X b n) in
theorem adic_half (h : ∀ v ∈ wild p K, v ∈ T ↔ v ∈ sd X b) :
    ∃ e : supportedOnPlaces (Fin n) T →+ Fin (deg K * n) → ℚ_[p], IsAdic p e ∧ ∀ q, e q = 0 ↔ idem (wild p K) • q = 0 := by
  refine (exists_adic (fun _ => T) (supportedOnPlaces (Fin n) T) (fun _ => Blk.mem_supportedOnPlaces.trans funext_iff) ?_).imp fun _ h => ⟨h.1, h.2.1⟩
  rw [finsum_mem_inter_support_eq' _ T (sd X b) fun v z => h v (by_contra fun k => z (by simp [locDeg, valuation_tame k])),
    show ∑ᶠ v ∈ sd X b, locDeg p v = deg K by cases b; exacts [X.sum_locDeg.2, X.sum_locDeg.1]]
  simp [mul_comm]

open Kron.EulerLocalisation (ω) in
theorem unit_lat {Q N V : Type} [AddCommGroup Q] [TopologicalSpace Q] [AddCommGroup N] [AddAction N V] {g} {e : Q →+ Fin g → ℚ_[p]} (ad : IsAdic p e)
    (nil : IsNilpotent (p : R)) {π : N →+ Q} {c : Set Q → List V → R} (h : Tori.IsTr π c) {v : V} {ts : List N} {U} (u : IsTest .univ U)
    (fix : ∀ t ∈ ts, π t +ᵥ U = U) (un : IsUnit (ω v ts (c U))) : ∃ M : AddSubgroup Q, IsOpen (M : Set Q) ∧ e.ker ≤ M ∧ (∀ t ∈ ts, π t ∈ M) ∧
      ∀ L ≤ M, Tori.Lat L → (∀ t ∈ ts, π t ∈ L) → IsUnit (ω v ts (c L)) := by
  have := ad.group
  have := ad.t2
  rcases U.eq_empty_or_nonempty with rfl | ⟨x, mx⟩
  · rw [h.dist.empty, map_zero] at un
    exact ⟨⊤, isOpen_univ, le_top, by simp, fun _ _ _ _ => isUnit_of_dvd_unit (dvd_zero _) un⟩
  have o := AddSubgroup.isOpen_of_mem_nhds _ (Kron.EulerLocalisation.stab_mem u)
  have l : Tori.Lat (AddAction.stabilizer Q U) := ⟨(Kron.EulerLocalisation.test_preimage u (.addRight x)).1.of_isClosed_subset (AddSubgroup.isClosed_of_isOpen _ o)
    fun y m => (AddAction.mem_stabilizer_set.1 m x).2 mx, o, by simp⟩
  obtain ⟨s, hs⟩ := Kron.EulerLocalisation.exists_cosets l u le_rfl
  rw [h.ω_cosets v l fix hs, nsmul_eq_mul] at un
  obtain ⟨M, l, fix, un⟩ : ∃ M, Tori.Lat M ∧ (∀ t ∈ ts, π t ∈ M) ∧ IsUnit (ω v ts (c M)) := ⟨_, l, fix, isUnit_of_mul_isUnit_right un⟩
  refine ⟨M ⊔ e.ker, AddSubgroup.isOpen_mono le_sup_left l.2, le_sup_right, fun t m => AddSubgroup.mem_sup_left (fix t m), fun L le k m => ?_⟩
  have i (t) (j : t ∈ ts) : π t ∈ M ⊓ L := ⟨fix t j, m t j⟩
  rw [h.ω_index v l (Tori.lat_inf l k.2) inf_le_left i, nsmul_eq_mul] at un
  rw [h.ω_index v k (Tori.lat_inf l k.2) inf_le_right i, nsmul_eq_mul, AddSubgroup.inf_relIndex_right]
  refine .mul (.natCast_of_isNilpotent_of_coprime nil ((Fact.out : p.Prime).coprime_iff_not_dvd.2 fun dv => ?_)) (isUnit_of_mul_isUnit_right un)
  have : Finite (L ⧸ M.addSubgroupOf L) := Nat.finite_of_card_ne_zero (Tori.relIndex_ne k l)
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := L ⧸ M.addSubgroupOf L) p dv
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y, hy, z, hz, eq⟩ := AddSubgroup.mem_sup.1 (le x.2)
  obtain ⟨r, nd, hr⟩ := ad.tame ⟨M, l.2⟩ z hz
  refine nd (hx ▸ addOrderOf_dvd_of_nsmul_eq_zero ((QuotientAddGroup.eq_zero_iff (r • x)).2 (show r • x.1 ∈ M from ?_)))
  rw [← eq, smul_add]
  exact add_mem (nsmul_mem hy _) hr

theorem unit_period_latt_test_set {N V : Type} [AddCommGroup N] [AddAction N V] (hw : wild p K ⊆ S) (hT : ∀ v ∈ wild p K, v ∈ T ↔ v ∈ sd X b) (nil : IsNilpotent (p : R))
    {π : N →+ supportedOnPlaces (Fin n) T} {c : _ → List V → R} (h : Tori.IsTr π c) {v : V} {g} {t : Fin g → N} {U} (u : IsTest .univ U)
    (fix : ∀ j, (π (t j) + ·) '' U = U) (un : IsUnit (Kron.EulerLocalisation.ω v (.ofFn t) (c U))) {A} (m : ∀ j, (π (t j)).1 ∈ latticeOffS S A) :
    ∃ L : AddSubgroup (Fin n → Af K), Tori.Lat L ∧ (∀ j, idem S • (π (t j)).1 ∈ L) ∧ IsUnit (Kron.EulerLocalisation.ω v (.ofFn t) (c {q | q.1 ∈ latticeOffS S A ∧ idem S • q.1 ∈ L})) := by
  obtain ⟨e, ad, ker⟩ := adic_half n X b hT
  obtain ⟨M, o, le, i, k⟩ := unit_lat ad nil h u (List.forall_mem_ofFn_iff.2 fix) un
  obtain ⟨r, r0, bx⟩ := ArtinSoluble.Z.K.Ad.exists_subset_box (Set.finite_range fun j => idem S • (π (t j)).1).isCompact
  have eq (q : supportedOnPlaces (Fin n) T) : toSupportedOnPlaces T (idem S • q.1) ∈ M ↔ q ∈ M := by
    rw [map_smul, Blk.toPl_val_eq_self, ← sub_add_cancel (idem S • q) q]
    exact add_mem_cancel_left (le ((ker _).2 (by rw [smul_sub, smul_smul, idem_mul, Set.inter_eq_left.2 hw, sub_self])))
  let L := ArtinSoluble.Z.K.Ad.boxGrp (Fin n) .univ (r : K)⁻¹ ⊓ M.comap (toSupportedOnPlaces T).toAddMonoidHom
  have l : Tori.Lat L := Tori.lat_inf ⟨ArtinSoluble.Z.K.Ad.isCompact_box _ _, (ArtinSoluble.Z.K.Ad.isClopen_box _ _ (by simpa)).2, Set.subset_univ _⟩ (o.preimage Blk.continuous_toPl_supportedOnPlaces)
  have j (j) : idem S • (π (t j)).1 ∈ L := ⟨bx ⟨j, rfl⟩, (eq _).2 (i _ (by simp))⟩
  exact ⟨L, l, j, k ((latticeOffS S A ⊓ L.comap (DistribSMul.toAddMonoidHom _ (idem S))).comap (supportedOnPlaces (Fin n) T).subtype.toAddMonoidHom) (fun q m => (eq q).1 m.2.2)
    (test_val (isTest_latt_inter_preimage l)) (List.forall_mem_ofFn_iff.2 fun i => ⟨m i, j i⟩)⟩

theorem IsCh.congr {T} (h : IsCh X T c) (o : IsRationalAmalgamSimplex X T s) (u : IsTest .univ U) (u' : IsTest .univ U') (e : ∀ w ∈ AmalgamFibre.supp X .univ s, w ∈ U ↔ w ∈ U') : c s U = c s U' := by
  rw [← (h.dist s o).inter_add_diff u u'.isClopen, ← (h.dist s o).inter_add_diff u' u.isClopen, Set.inter_comm,
    h.supp s _ o (u.diff u'.isClopen) (Set.disjoint_left.2 fun w m k => m.2 ((e w k).1 m.1)),
    h.supp s _ o (u'.diff u.isClopen) (Set.disjoint_left.2 fun w m k => m.2 ((e w k).2 m.1))]

variable (b c) in
def period (v : SubspaceFlagVertex K n) (u : GeneralLinearOver K 1) (t : Fin (deg K * n) → Fin n → K) (U : Set (Fin n → Af K)) : R :=
  kuhn (c · U) fun T => ⟨v, u, endPos n b, inj b (∑ i ∈ T, t i)⟩

variable (X S a b c) in
def Monic : Prop := ∃ v u t U, IsTest .univ U ∧ (∀ j, IsInt X S a (inj b (t j))) ∧ (∀ j w, Kron.pt X.P (inj b (t j)) + w ∈ U ↔ w ∈ U) ∧ IsUnit (period b c v u t U)

theorem fix_iff {Q : Type} [AddCommGroup Q] {t : Q} {U : Set Q} : (t + ·) '' U = U ↔ ∀ w, t + w ∈ U ↔ w ∈ U := AddAction.mem_stabilizer_set (a := t) (s := U)

theorem monic_kronecker_of_isNilpotent (κ : X.KroneckerData R) (nil : IsNilpotent (p : R)) (pos : n ≠ 0) : Monic (n := n) X .univ 1 b (kc κ) := by
  have := monic κ (if b then ⊥ else ⊤ : CoordSubspace K n)
  rw [Fintype.card_fin, mul_comm] at this
  obtain ⟨t, U, u, h, r, e⟩ := this
  have k (j) : inj b (cmp b (t j)) = t j := by
    cases b
    · exact Prod.ext (dotProduct_eq_zero _ fun f => (h j).1.1 f trivial).symm rfl
    · exact Prod.ext rfl (Eq.symm (h j).1.2)
  refine ⟨.plain 1, 1, fun j => cmp b (t j), U, u, by simp, fun j => (k j).symm ▸ fix_iff.1 (h j).2, ?_⟩
  convert ((Commute.all _ r).isNilpotent_mul_right nil).isUnit_add_one
  rw [← e, sub_add_cancel]
  refine (Kron.kuhn_map _ AmalgamVertex.kron (κ.c _ · U)).trans (congrArg _ (funext fun T => ?_))
  simp only [map_sum, k]
  cases b <;> simp [AmalgamVertex.kron, endPos, pos, Prod.mk_one_one]

theorem Monic.scale (k : Monic X .univ 1 b c) (h : IsCh X {endPos n b} c) (hw : wild p K ⊆ S) (a) : Monic X S a b c := by
  obtain ⟨v, u, t, U, hU, -, fix, un⟩ := k
  obtain ⟨r, r0, ab⟩ := ArtinSoluble.Z.K.Ad.absorb (Set.finite_range fun j => dg (t j)).isCompact (isClopen_coe_latt.2.mem_nhds (latticeOffS S (ad b a)).zero_mem)
  have this (γ : GeneralLinearOver K n) : ∃ m, ad b m = γ := ⟨(if b then γ else inverseTranspose₇ γ, 1), Units.ext (by cases b <;> simp [val_ad, ← val_inverseTranspose])⟩
  obtain ⟨m, hm⟩ := this (GeneralLinearGroup.scalar _ (.mk0 (r : K) (by simpa)))
  have e (t) : onRat m (inj b t) = inj b (r • t) := by
    rw [← oth_add_inj_cmp (b := b) (t := onRat m _), oth_onRat_comm, cmp_onRat, hm, oth_inj_eq_zero, map_zero, zero_add]
    congr 1; funext; simp
  refine ⟨m.1 • v, m.2 * u, fun j => r • t j, Aff.mv X ⟨0, m⟩ '' U, hU.image (mvHomeo X _) (Set.mapsTo_univ ..), fun j => ?_, fun j w => ?_, ?_⟩
  · have := ab _ ⟨j, rfl⟩
    cases b <;> simpa [isInt_iff hw, -nsmul_eq_mul] using this
  · simp only [← e, image_mv]
    simp [Aff.mv, onRat_apply, ← Kron.act_pt, Kron.act_add, fix]
  refine isUnit_of_mul_isUnit_right (x := (eps p X.P R (princ (onW m).det) : R)) ?_
  convert un
  refine .trans ?_ (Kron.kuhn_congr fun s _ i => h.sym ⟨0, m⟩ s U (ok_singleton_endPos (t := 0) fun x j => by obtain ⟨T, rfl⟩ := i x j; simp) hU)
  rw [Kron.kuhn_const_mul, Kron.kuhn_map _ (AmalgamVertex.move ⟨0, m⟩) (c · _)]
  simp only [AmalgamVertex.move, e, zero_add, period, Finset.smul_sum]

variable (b) in
def base : List (AmalgamVertex n K) → Kron.Rat K (Fin n)
  | [] => 0
  | x :: _ => oth b x.t

theorem base_eq (o : Ok X S a {endPos n b} s) (i : x ∈ s) : base b s = oth b x.t := by
  cases s
  exacts [(List.not_mem_nil i).elim, oth_eq_of_atEnd o (atEnd_of o) (by simp) i]

theorem base_sub (o : Ok X S a {endPos n b} s) {t} (l : t ⊆ s) (ne : t ≠ []) : base b t = base b s :=
  (base_eq (admissible_mono l o) (List.head_mem ne)).trans (base_eq o (l (List.head_mem ne))).symm

theorem isInt_inj (h : IsInt X S a u) (b) : IsInt X S a (inj b (cmp b u)) := by
  cases b
  exacts [⟨(intGrp X S a).zero_mem.1, h.2⟩, ⟨h.1, (intGrp X S a).zero_mem.2⟩]

end ArtinAllFields.Zeta.ParabolicAmalgam
