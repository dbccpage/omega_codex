import Gln.ArtinConjecture.AllFields.EveryField.Operators.KernelFaces.ContinuousTrace
import Gln.ArtinConjecture.AllFields.EveryField.Operators.ThetaDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaLattices
noncomputable section
open scoped Classical
open Matrix Function Topology
namespace ArtinAllFields.EF.Op.KernelFaces
open Ch ArtinAllFields.Cx KernelFaceDefs
open Lc (IsSch)
open Kron (IsTest IsDist)
variable {K A Y Z k : Type} {p j a b N : ℕ} [Field K] [NumberField K] [CommRing A] (X : Side p K) {S T : Set (Pl K)} {y : Mat K N N} {g : GA K N}

structure IsInv [TopologicalSpace Y] (O : Set Y) (n : Y → Y) : Prop where
  isOpen : IsOpen O
  mem : ∀ {y}, n y ∈ O ↔ y ∈ O
  inv : ∀ {y}, y ∈ O → n (n y) = y
  cont : ContinuousOn n O

namespace IsInv
variable [TopologicalSpace Y] [TopologicalSpace Z] {O U : Set Y} {n : Y → Y} (h : IsInv O n)
include h
theorem prod {O' : Set Z} {n'} (k : IsInv O' n') : IsInv (O ×ˢ O') (Prod.map n n') :=
  ⟨h.1.prod k.1, and_congr h.mem k.mem, fun m => Prod.ext (h.inv m.1) (k.inv m.2), h.cont.prodMap k.cont⟩
theorem pre (le : U ⊆ O) : n ⁻¹' U = n '' U := Set.ext fun y => ⟨fun m => ⟨_, m, h.inv (h.mem.1 (le m))⟩, by rintro ⟨x, m, rfl⟩; rwa [Set.mem_preimage, h.inv (le m)]⟩
theorem test (t : IsTest O U) : IsTest O (n ⁻¹' U) :=
  ⟨h.pre t.3 ▸ t.1.image_of_continuousOn (h.cont.mono t.3), h.cont.isOpen_preimage h.1 (fun _ m => h.mem.1 (t.3 m)) t.2, fun _ m => h.mem.1 (t.3 m)⟩
theorem isSchwartz_comp [T2Space Y] {f : Y → A} (s : IsSch O f) : IsSch O fun y => f (n y) :=
  s.induction (P := fun f => IsSch O fun y => f (n y)) .zero (fun _ _ => .add) fun _ _ t => IsSch.ite (h.test t) _
end IsInv

theorem isSch_mul [TopologicalSpace Y] {O : Set Y} {f d : Y → A} (s : IsSch O f) (e : ∀ y ∈ O, ∀ᶠ z in 𝓝 y, d z = d y) : IsSch O fun y => d y * f y := by
  refine s.of_le ((IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_) (by simp +contextual)
  by_cases h : f y = 0
  · exact (s.1.eventually_eq y).mono fun z e => by simp [e, h]
  · filter_upwards [s.1.eventually_eq y, e y (s.sub h)] with z a b using by rw [a, b]

theorem exists_rel (fin : T.Finite) (h : y ∈ invOn N T) : ∃ g, Tr.Rel T y g := let ⟨_, _, e⟩ := Tr.exists_lift (N := N) fin; ⟨_, e ⟨y, h⟩⟩
theorem splice_eq_of_rel (h : Tr.Rel T y g) (z) : sp T y z = sp T g.val z := congrArg (· + _) h
theorem rel_inv (h : Tr.Rel T y g) : (idem T • (y - 1) + 1)⁻¹ = sp T g⁻¹.val 1 := inv_eq_left_inv <| by rw [sp_eq, splice_eq_of_rel h, splice_mul_splice, g.inv_mul, mul_one, splice_self]
theorem rel_det (h : Tr.Rel T y g) : (part T g.det).val = idem T * (y.det - 1) + 1 := by
  have := congrArg det (splice_eq_of_rel h 1)
  rw [det_splice, det_splice, det_one, ← sp_eq] at this; exact this.symm
theorem rel_move (h : Tr.Rel T y g) (γ) : Tr.Rel T (move .univ γ y) (rat γ.2 * g * rat γ.1⁻¹) := move_univ γ y ▸ (h.left _).mul _
theorem ev_move (γ v) : ev v (move T γ y).det = 0 ↔ ev v y.det = 0 := by
  have k (g : GA K N) : ev v g.val.det ≠ 0 := (g.det.isUnit.map (ev v)).ne_zero
  simp only [move, det_mul, map_mul, mul_eq_zero, k, or_false, false_or]
theorem move_invOn {γ} : move T γ y ∈ invOn N S ↔ y ∈ invOn N S := by simp [invOn, ev_move]
theorem move_dom {γ} : move T γ y ∈ dom p j K N ↔ y ∈ dom p j K N := by simp [dom, ev_move]

theorem wild_mul : wild (p * j) K = wild p K ∪ wild j K := Set.ext fun v => by simp [wild, v.isPrime.mul_mem_iff_mem_or_mem]
theorem dom_wild (h : y ∈ dom p j K N) : y ∈ invOn N (wild p K) ∧ y ∈ invOn N (wild j K) := ⟨fun v m => h.1 v (wild_mul.ge (.inl m)), fun v m => h.1 v (wild_mul.ge (.inr m))⟩

variable {X} in
theorem nat_eq (h : Tr.Rel X.P y g) : natMat X y = sp X.P g⁻¹.valᵀ y := by rw [natMat, rel_inv h]; exact splice_splice_left X.P g⁻¹.valᵀ 1ᵀ y

variable [Fact p.Prime] [Algebra ℤ_[p] A]
theorem finite_sidePlaces : X.P.Finite := (Lc.finite_wild p K).subset X.nonempty.2.1
theorem dom_P (h : y ∈ dom p j K N) : y ∈ invOn N X.P := fun v m => (dom_wild h).1 v (X.nonempty.2.1 m)

theorem isInv_nat {O : Set (Mat K N N)} (o : IsOpen O) (le : O ⊆ invOn N X.P) (e : ∀ y z : Mat K N N, (∀ v, ev v y.det = 0 ↔ ev v z.det = 0) → (y ∈ O ↔ z ∈ O)) :
    IsInv O (natMat X) := by
  have d (x y : Mat K N N) (v) : ev v (sp X.P xᵀ y).det = if v ∈ X.P then ev v x.det else ev v y.det := by
    rw [det_splice]; by_cases h : v ∈ X.P <;> simp [sp, ArtinSoluble.Z.K.Ad.ev_idem, h]
  refine ⟨o, fun {y} => ?_, fun m => ?_, .mono ?_ le⟩
  · by_cases m : y ∈ invOn N X.P
    · obtain ⟨g, h⟩ := exists_rel (finite_sidePlaces X) m
      refine e _ _ fun v => ?_
      rw [nat_eq h, d]; split_ifs with k
      exacts [iff_of_false (g⁻¹.det.isUnit.map (ev v)).ne_zero (m v k), .rfl]
    refine iff_of_false (fun h => m fun v k z => le h v k ((d ..).trans ?_)) fun h => m (le h)
    rw [if_pos k, sp_eq, det_nonsing_inv, Ring.inverse_non_unit, map_zero]
    exact fun u => (u.map (ev v)).ne_zero ((d yᵀ 1 v).trans (by rw [if_pos k, det_transpose, z]))
  · obtain ⟨g, h⟩ := exists_rel (finite_sidePlaces X) (le m)
    rw [nat_eq h, nat_eq (X := X) (y := sp X.P g⁻¹.valᵀ _) (g := contra g) (idem_smul_splice ..), right_stability, ← map_inv]
    exact (splice_eq_of_rel h _).symm.trans (splice_self ..)
  obtain ⟨L, c, h⟩ := Tr.exists_lift (N := N) (finite_sidePlaces X)
  exact continuousOn_iff_continuous_restrict.2 ((((Units.continuous_coe_inv.comp c).matrix_transpose.const_smul (idem X.P)).add
    (continuous_subtype_val.const_smul (idem X.Pᶜ))).congr fun y => (nat_eq (h y)).symm)

theorem isInv_dom [NeZero j] : IsInv (dom p j K N) (natMat X) := by
  refine isInv_nat X ((Tr.isOpen_invOn (Lc.finite_wild (p * j) K)).and (isOpen_iff_eventually.2 fun y ⟨v, m, h⟩ => ?_)) (fun _ => dom_P X) fun y z h => by simp [dom, h]
  exact (((ArtinSoluble.Z.K.Ad.continuous_ev v).comp continuous_id.matrix_det).continuousAt.eventually_ne h).mono fun _ h => ⟨v, m, h⟩

theorem invOn_le (lt : wild (p * j) K ⊂ S) : invOn N S ⊆ dom p j K N := fun _ h => ⟨fun v m => h v (lt.1 m), (Set.exists_of_ssubset lt).imp fun v m => ⟨m.2, h v m.1⟩⟩

theorem nat_move (m : y ∈ invOn N X.P) (γ) : natMat X (move .univ γ y) = X.mvMat γ (natMat X y) := by
  obtain ⟨g, h⟩ := exists_rel (finite_sidePlaces X) m
  rw [nat_eq h, nat_eq (rel_move h γ), mvMat_splice, move_univ γ.swap]
  simp [mul_assoc, -coe_units_inv]

variable (A) in
def dens (y : Mat K N N) : Aˣ := if h : IsUnit (idem X.P * (y.det - 1) + 1) then eps p X.P A h.unit else 1

theorem rel_eps (h : Tr.Rel T y g) (u : IsUnit (idem T * (y.det - 1) + 1)) : eps p T A u.unit = eps p T A g.det := by
  rw [← show _ = u.unit from Units.ext (rel_det h), ← eps_part, part_part, Set.inter_self, eps_part]
theorem dens_eq (h : Tr.Rel X.P y g) : dens A X y = eps p X.P A g.det := (dif_pos ⟨_, rel_det h⟩).trans (rel_eps h _)
theorem dens_move (m : y ∈ invOn N X.P) (γ) : dens A X (move .univ γ y) = rho A X γ * dens A X y := by
  obtain ⟨g, h⟩ := exists_rel (finite_sidePlaces X) m
  have d (g : GeneralLinearOver K N) : (rat g).det = princ g.det := GeneralLinearGroup.map_det ..
  simp only [dens_eq X h, dens_eq X (rel_move h γ), rho, map_mul, map_inv, d, div_eq_mul_inv]; exact mul_right_comm ..
theorem dens_smooth (nil : IsNilpotent (p : A)) (m : y ∈ invOn N X.P) : ∀ᶠ z in 𝓝 y, dens A X z = dens A X y := by
  obtain ⟨L, c, h⟩ := Tr.exists_lift (N := N) (finite_sidePlaces X)
  rw [← map_nhds_subtype_coe_eq_nhds m ((Tr.isOpen_invOn (finite_sidePlaces X)).mem_nhds m)]
  exact Filter.eventually_map.2 ((((eps_smooth X.P nil).comp_continuous (GeneralLinearGroup.continuous_det.comp c)).eventually_eq ⟨y, m⟩).mono fun z e =>
    (dens_eq X (h z)).trans (e.trans (dens_eq X (h ⟨y, m⟩)).symm))

variable (A) in
def toKerIntegrand (U : Set (Mat K N N)) (y : Mat K N N) : A :=
  if h : IsUnit (idem X.P * (y.det - 1) + 1) ∧ natMat X y ∈ U then ((eps p X.P A h.1.unit⁻¹ ^ N : Aˣ) : A) else 0

theorem toKerIntegrand_eq [NeZero j] {U} (le : U ⊆ dom p j K N) : toKerIntegrand A X U = fun y => ((dens A X y)⁻¹ ^ N : Aˣ) * if natMat X y ∈ U then (1 : A) else 0 := funext fun y => by
  by_cases m : natMat X y ∈ U
  · obtain ⟨g, h⟩ := exists_rel (finite_sidePlaces X) (dom_P X ((isInv_dom X).mem.1 (le m)))
    have u : IsUnit _ := ⟨_, rel_det h⟩
    simp only [toKerIntegrand, dens, u, m, and_self, dif_pos, if_true, mul_one, map_inv]
  · simp [toKerIntegrand, m]

theorem isKer_nat [NeZero j] (nil : IsNilpotent (p : A)) : IsKer (dom p j K N) (dom p j K N) (toKerIntegrand A X) := by
  refine ⟨fun y U W u w d => ?_, fun U t => ?_⟩
  · simp only [toKerIntegrand_eq X u.3, toKerIntegrand_eq X w.3, toKerIntegrand_eq X (u.union w).3]
    by_cases m : natMat X y ∈ U
    exacts [by simp [m, d.notMem_of_mem_left m], by simp [m]]
  · rw [toKerIntegrand_eq X t.3]; exact isSch_mul ((isInv_dom X).isSchwartz_comp (.ite t 1)) fun y m => (dens_smooth X nil (dom_P X m)).mono fun z e => by rw [e]

theorem integ_nat [NeZero j] (nil : IsNilpotent (p : A)) {μ : _ → A} (d : IsDist (dom p j K N) μ) {f : _ → A} (s : IsSch (dom p j K N) f) :
    integ (fun U => integ μ (toKerIntegrand A X U)) f = integ μ fun y => ((dens A X y)⁻¹ ^ N : Aˣ) * f (natMat X y) := by
  rw [(isKer_nat X nil).integ d s]; congr 1; funext y
  rw [Lc.integ_congr s fun U t _ => congrFun (toKerIntegrand_eq X t.3) y, integ, finsum_eq_single _ (f (natMat X y)) fun w h => by simp [h.symm]]; simp

theorem near_mono {U U' : Set (SquareMatrix₁₃ N K)} (h : Near T U y) (le : U ⊆ U') : Near T U' y := closure_mono (Set.image_mono le) h

theorem near_parab {F} (h : Near T (parab F) y) {v} (m : v ∈ T) : (EndAndLeviPositions.bc _ F.1).map (y.map (ev v)).mulVecLin ≤ EndAndLeviPositions.bc _ F.2 := by
  refine (Submodule.map_span_le ..).2 (Set.forall_mem_image.2 fun x hx => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).1 fun φ z => ?_)
  have c := φ.continuous_on_pi.comp (((continuous_id (X := Mat K N N)).matrix_map (ArtinSoluble.Z.K.Ad.continuous_ev v)).matrix_mulVec (continuous_const (y := algebraMap K _ ∘ x)))
  have := closure_minimal (Set.image_subset_iff.2 fun l hl => ?_) (isClosed_eq c (continuous_const (y := 0))) h
  · simpa [Lc.map_idem_smul, m] using this
  refine (Submodule.mem_dualAnnihilator φ).1 z _ (Submodule.subset_span ⟨_, hl x hx, ?_⟩)
  simp only [id, Lc.map_idem_smul, if_pos m]; exact funext (RingHom.map_mulVec _ _ _)

theorem flip_le [Field k] {g : GeneralLinearOver k N} {U U' : CoordSubspace k N} (h : U.map g.val.mulVecLin ≤ U') :
    Module.finrank k U ≤ Module.finrank k U' ∧ (Module.finrank k U' ≤ Module.finrank k U → U'.map g⁻¹.val.mulVecLin ≤ U) := by
  rw [Submodule.map_le_iff_le_comap] at h ⊢
  rw [← EndAndLeviPositions.finrank_pre U' g]
  exact ⟨Submodule.finrank_mono h, fun le x m => by simpa [Submodule.eq_of_le_of_finrank_le h le, -coe_units_inv] using m⟩

variable [Field k] [Algebra k K]
variable (k) in
def parabS (F : CoordSubspace K N × CoordSubspace K N) : Submodule k (SquareMatrix₁₃ N K) where
  carrier := parab F
  zero_mem' _ _ := by simp
  add_mem' a b x m := by rw [add_mulVec]; exact add_mem (a x m) (b x m)
  smul_mem' r _ a x m := by rw [smul_mulVec]; exact F.2.smul_of_tower_mem r (a x m)

theorem stable_nat [Fact j.Prime] {s : List (MatrixSiteVertex k K N)} (d : y ∈ dom p j K N) (h : y ∈ supp p j (wild p K) s) {F}
    (e : ∀ v ∈ s, nilrad F ⊆ v.2 ∧ (v.2 : Set (SquareMatrix₁₃ N K)) ⊆ parab F) : X.Stable .univ F (natMat X y) := by
  have hj : Near (wild j K) (parab F.swap) _ := near_mono h.2.1 fun ξ z x m => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).1 fun φ hφ => by_contra fun ne => by
    obtain ⟨f, rfl⟩ := (dotProductEquiv K (Fin N)).surjective φ
    have hf : ∀ w ∈ F.1, f ⬝ᵥ w = 0 := (Submodule.mem_dualAnnihilator _).1 hφ
    have := z (vecMulVec x ((f ⬝ᵥ ξ *ᵥ x)⁻¹ • f)) <| by
      simp only [Submodule.mem_iInf]
      refine fun v hv => (e v hv).1 ⟨fun w hw => ?_, fun w _ => ?_⟩ <;> rw [vecMulVec_mulVec, op_smul_eq_smul]
      exacts [by simp [hf w hw], F.2.smul_mem _ m]
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm, smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ (by exact ne), ← (algebraMap ℚ K).map_one, Algebra.trace_algebraMap] at this
    simp [Module.finrank_pos.ne'] at this
  obtain ⟨g, r⟩ := exists_rel (finite_sidePlaces X) (dom_P X d)
  obtain ⟨g', r'⟩ := exists_rel (Lc.finite_wild j K) (dom_wild d).2
  have J (v) (m : v ∈ wild j K) := flip_le (g := Lc.evG v g'⁻¹) (U := EndAndLeviPositions.bc _ F.2) (U' := EndAndLeviPositions.bc _ F.1) <| by
    have := near_parab hj m; rwa [rel_inv r', ev_splice, if_pos m] at this
  have P (v) (m : v ∈ X.P) := flip_le (g := Lc.evG v g) (U := EndAndLeviPositions.bc _ F.1) (U' := EndAndLeviPositions.bc _ F.2) <| by
    have := near_parab (h.2.2 F e) (X.nonempty.2.1 m); rwa [r.map m] at this
  simp only [EndAndLeviPositions.finrank_baseChange₂] at J P
  intro v _
  suffices (X.loc F.1 v).map ((natMat X y).map (ev v)).mulVecLin ≤ X.loc F.2 v from fun x m => this ⟨x, m, rfl⟩
  rw [EndAndLeviPositions.loc_eq, EndAndLeviPositions.loc_eq, nat_eq r, ev_splice]
  split_ifs with m
  · rw [EndAndLeviPositions.bc_ann_comm, EndAndLeviPositions.bc_ann_comm]
    rintro _ ⟨f, hf, rfl⟩
    refine EndAndLeviPositions.mem_ann.2 fun x hx => ?_
    rw [mulVecLin_apply, transpose_map, mulVec_transpose, ← dotProduct_mulVec]
    exact EndAndLeviPositions.mem_ann.1 hf _ ((P v m).2 (J _ (EpsilonCharacter.wild_nonempty j K).some_mem).1 ⟨x, hx, rfl⟩)
  by_cases w : v ∈ wild (p * j) K
  · rcases wild_mul.le w with w | w
    exacts [near_parab (h.2.2 F e) w, r'.map w ▸ (J v w).2 (P _ X.nonempty.1.some_mem).1]
  · exact near_parab (near_mono h.1 (iSup₂_le (a := parabS k F) fun v m => (e v m).2)) w

theorem mem_toMV_iff_forall_mem_parab {v : Kx N N K} {l} : l ∈ (filteredMapsVertex k v).2 ↔ ∀ F ∈ v.fl, l ∈ parab F :=
  ⟨fun h F m => Submodule.mem_span.1 h (parabS k F) (Set.biInter_subset_of_mem (t := parab) m), fun h => Submodule.subset_span (Set.mem_iInter₂.2 h)⟩

theorem nilrad_subset_toMV_subset_parab {v : Kx N N K} {F} (m : F ∈ v.fl) : nilrad F ⊆ (filteredMapsVertex k v).2 ∧ ((filteredMapsVertex k v).2 : Set (SquareMatrix₁₃ N K)) ⊆ parab F :=
  ⟨fun _ h => mem_toMV_iff_forall_mem_parab.2 fun G n x hx => (v.3.total m n).elim (·.2 (h.2 x trivial)) fun le => bot_le (a := G.2) (h.1 x (le.1 hx)), fun _ h => mem_toMV_iff_forall_mem_parab.1 h F m⟩

theorem toMV_movePairVertex_eq_act (γ) (v : Kx N N K) : filteredMapsVertex k (Tr.movePairVertex γ v) = (filteredMapsVertex k v).act γ := by
  have bij : Bijective (LinearMap.mulLeftRight k (γ.2.val, γ.1⁻¹.val)) := (γ.2.mulLeft.trans γ.1⁻¹.mulRight).bijective
  refine Prod.ext rfl (SetLike.ext' ((Set.preimage_eq_iff_eq_image bij).1 (Set.ext fun l => mem_toMV_iff_forall_mem_parab.trans (.trans ?_ mem_toMV_iff_forall_mem_parab.symm))))
  refine Set.forall_mem_image.trans (forall₂_congr fun F _ => Set.forall_mem_image.trans (forall₂_congr fun x _ => ?_))
  change (γ.2.val * l * γ.1⁻¹.val) *ᵥ γ.1.val *ᵥ x ∈ γ.2.val.mulVec '' F.2 ↔ _
  rw [mulVec_mulVec, Units.inv_mul_cancel_right, ← mulVec_mulVec]; exact (mulVec_injective_of_isUnit γ.2.isUnit).mem_set_image

theorem toKerIntegrand_move [NeZero j] {U} (le : U ⊆ dom p j K N) (γ y) : toKerIntegrand A X (X.mvMat γ '' U) (move .univ γ y) = ((rho A X γ)⁻¹ ^ N : Aˣ) * toKerIntegrand A X U y := by
  have I := isInv_dom (j := j) (N := N) X
  have le' : X.mvMat γ '' U ⊆ dom p j K N := Set.image_subset_iff.2 fun x m => by
    rw [Set.mem_preimage, ← I.inv (le m), ← nat_move X (dom_P X (I.mem.2 (le m))), I.mem, move_dom, I.mem]; exact le m
  simp only [toKerIntegrand_eq X le, toKerIntegrand_eq X le']
  by_cases m : y ∈ dom p j K N
  · simp only [nat_move X (dom_P X m), dens_move X (dom_P X m), Injective.mem_set_image (f := X.mvMat γ) (Tr.mvHomeo X γ).injective, mul_inv, mul_pow, Units.val_mul, mul_assoc]
  · rw [if_neg fun h => m (move_dom.1 (I.mem.1 (le' h))), if_neg fun h => m (I.mem.1 (le h))]; simp

variable [Fact j.Prime] (nil : IsNilpotent (p : A)) (lt : wild (p * j) K ⊂ S) {χ : Kˣ →* A} {c c' : List (MatrixSiteVertex k K N) → Set (Mat K N N) → A}

theorem toKer_eq : toKer X c = cupIntegral 0 (filteredMapsVertex k) c fun _ => toKerIntegrand A X := by funext s U; simp only [cupIntegral, cup, Nat.sub_zero, List.take_length]; rfl
theorem ori_mul_mul_rho_inv_pow_cancel (γ : GeneralLinearOver K N × GeneralLinearOver K N) (r : A) : X.orientationGenerator A (X.emb γ.1) (X.emb γ.2) * r * ((rho A X γ)⁻¹ ^ N : Aˣ) = r := by
  rw [ori_emb_eq_rho_pow, inv_pow, mul_right_comm, Units.mul_inv, one_mul]

include nil lt
theorem isFam_nat : IsFam (zetaSite N X S χ) (site p j k N χ (wild p K)) (filteredMapsVertex k) fun _ => toKerIntegrand A X := by
  have I := isKer_nat (j := j) (N := N) X nil
  refine ⟨fun _ _ => ⟨trivial, trivial⟩, fun _ => ⟨fun y => (I.1 y).mono (invOn_le lt), fun U t => I.2 U (t.mono (invOn_le lt))⟩, fun s _ _ t le _ _ U _ d y m h => ?_, ?_⟩
  · exact dif_neg fun e => d.notMem_of_mem_left e.2 fun F sh => stable_nat X m h (List.forall_mem_map.2 fun v hv => nilrad_subset_toMV_subset_parab (sh v (le hv)))
  rintro _ ⟨γ, rfl⟩
  exact ⟨_, ⟨γ, rfl⟩, (moveHomeo _ γ).surjective, (Group.isUnit _).map χ, _, ori_mul_mul_rho_inv_pow_cancel X γ _, fun s _ =>
    ⟨fun v _ => toMV_movePairVertex_eq_act γ v, fun U y t => toKerIntegrand_move X (t.3.trans (invOn_le lt)) γ y⟩⟩

theorem toKer_cochain (h : (site p j k N χ (wild p K)).IsCochain c) : (zetaSite N X S χ).IsCochain (toKer X c) := toKer_eq (c := c) X ▸ (isFam_nat X nil lt).cochain h

theorem toKer_cob (h : (site p j k N χ (wild p K)).IsCochain c) (s) {U} (t : IsTest (invOn N S) U) : cob (toKer X c · U) s = toKer X (fun s U => cob (c · U) s) s U := by
  simp only [toKer, ArtinSoluble.Z.K.cob_map]
  exact (Lc.integ_cob (fun _ _ => h.dist _ trivial) ((isKer_nat X nil).sch U (t.mono (invOn_le lt)))).symm

theorem toKer_cocycle {n} (h : (site p j k N χ (wild p K)).IsCocycle n c) : (zetaSite N X S χ).IsCocycle n (toKer X c) :=
  ⟨toKer_cochain X nil lt h.1, fun s l => funext fun U => by rw [toKer, h.deg _ (by simpa using l)]; simp [integ], fun s U _ t => (toKer_cob X nil lt h.1 s t).trans <|
    Lc.integ_eq_zero ((isKer_nat X nil).sch U (t.mono (invOn_le lt))) fun W w _ => h.closed _ W trivial w⟩

theorem toKer_exact (h : (site p j k N χ (wild p K)).IsCochain c) (h' : (site p j k N χ (wild p K)).IsCochain c') (e : (site p j k N χ (wild p K)).IsExact (c - c')) :
    (zetaSite N X S χ).IsExact (toKer X c - toKer X c') := by
  obtain ⟨b, hb, e⟩ := e
  refine ⟨_, toKer_cochain X nil lt hb, fun s U _ t => .trans ?_ (toKer_cob X nil lt hb s t).symm⟩
  have sc := (isKer_nat X nil).sch U (t.mono (invOn_le lt))
  exact (Lc.integ_sub_left (h.dist _ trivial).empty (h'.dist _ trivial).empty sc).symm.trans (Lc.integ_congr sc fun W w _ => e _ W trivial w)

end ArtinAllFields.EF.Op.KernelFaces
