import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.PoleLemma.ContinuousComplement
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.ArithmeticLattices
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Zeta.Pol
open Matrix Ch ArtinAllFields.Cx Lc Topology Filter
open ArtinSoluble.Z.K.Ad (ev_ext ev_idem)
attribute [-simp] coe_units_inv
variable {p n : ℕ} [hp : Fact p.Prime] {K Q G R : Type} [Field K] [NumberField K] [CommGroup Q] [Group G] [CommRing R] {S : Set (Pl K)} {θ : (Af K)ˣ →* Q}

variable (p) in
theorem exists_sylow (N : Subgroup G) [N.FiniteIndex] : ∃ Δ : Subgroup G, ¬ p ∣ Δ.index ∧ ∀ γ ∈ Δ, ∃ k, γ ^ p ^ k ∈ N := by
  have P : Sylow p (G ⧸ N.normalCore) := default
  refine ⟨P.1.comap (QuotientGroup.mk' _), ?_, fun γ m => (P.2 ⟨_, m⟩).imp fun k e => N.normalCore_le ((QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val e))⟩
  rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]
  exact P.not_dvd_index

theorem fix_of_pow {ζ : K} (hζ : IsPrimitiveRoot ζ p) {A : Matrix (Fin n) (Fin n) K} (h : ∀ ζ : K, IsPrimitiveRoot ζ p → (A - ζ • 1).det ≠ 0) {x}
    (e : (A ^ p) *ᵥ x = x) : A *ᵥ x = x := by
  have : (detMonoidHom.comp (Polynomial.aeval A).toMonoidHom) (Polynomial.cyclotomic p K) ≠ 0 := by
    rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζ, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun ζ m => by simpa [Algebra.algebraMap_eq_smul_one] using h ζ (isPrimitiveRoot_of_mem_primitiveRoots m)
  have : (∑ i ∈ Finset.range p, A ^ i).det ≠ 0 := by simpa [Polynomial.cyclotomic_prime] using this
  have := eq_zero_of_mulVec_eq_zero this (v := (A - 1) *ᵥ x) (by rw [mulVec_mulVec, geom_sum_mul]; simp [sub_mulVec, e])
  rwa [sub_mulVec, one_mulVec, sub_eq_zero] at this

theorem exists_isNeat_not_dvd_relIndex {ζ : K} (hζ : IsPrimitiveRoot ζ p) {Γ N : Subgroup (GeneralLinearOver K n)} (nt : IsNeat N) (c : Γ.Commensurable N)
    (h : ∀ γ ∈ Γ, ∀ ζ : K, IsPrimitiveRoot ζ p → (γ.val - ζ • 1).det ≠ 0) : ∃ Δ ≤ Γ, ¬ p ∣ Δ.relIndex Γ ∧ IsNeat Δ := by
  have : (N.subgroupOf Γ).FiniteIndex := ⟨c.2.relIndex_ne_zero⟩
  obtain ⟨Δ, i, pw⟩ := exists_sylow p (N.subgroupOf Γ)
  have i : ¬ p ∣ (Δ.map Γ.subtype).relIndex Γ := by rwa [Subgroup.relIndex, Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective Γ.subtype_injective]
  refine ⟨_, (Subgroup.map_subtype_le Δ), i, .trans ⟨⟨fun e => i (e ▸ dvd_zero p)⟩, ⟨by simp [Subgroup.relIndex_eq_one.2 (Subgroup.map_subtype_le Δ)]⟩⟩ (c.trans nt.arith), ?_⟩
  rintro _ ⟨γ, m, rfl⟩ j x e
  obtain ⟨k, mem⟩ := pw γ m
  have := nt.neat (γ.1 ^ p ^ k) mem j x (by rw [pow_right_comm]; exact (MulAction.stabilizer (GeneralLinearOver K n) x).pow_mem (x := γ.1 ^ (j + 1)) e _)
  clear mem
  induction k with
  | zero => simpa using this
  | succ k ih => exact ih (fix_of_pow hζ (h _ (pow_mem γ.2 _)) (by simpa [pow_succ, pow_mul] using this))

section
variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem exists_between {T : ℕ → Subgroup G} (t : Ind.Tower T) {C : Subgroup G} (c : IsCompact (C : Set G)) {W : Set G} (o : IsOpen W) (le : ↑C ⊆ W) :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧ IsCompact (U : Set G) ∧ C ≤ U ∧ ↑U ⊆ W := by
  obtain ⟨V, nh, sub⟩ := compact_open_separated_mul_right c o le
  obtain ⟨k, hk⟩ := t.small V nh
  obtain ⟨V', nh', sub'⟩ := compact_open_separated_mul_left (c.mul (t.isCompact k)) (t.isOpen k).mul_left subset_rfl
  have op : IsOpen (MulAction.stabilizer G ((C : Set G) * T k) : Set G) := Subgroup.isOpen_of_mem_nhds _ (g := 1) (by
    filter_upwards [nh', inv_mem_nhds_one G nh'] with g a b
    exact ((Set.smul_set_subset_mul a).trans sub').antisymm (Set.subset_smul_set_iff.2 ((Set.smul_set_subset_mul (Set.mem_inv.1 b)).trans sub')))
  have le : (MulAction.stabilizer G ((C : Set G) * T k) : Set G) ⊆ C * T k := fun g m =>
    (Eq.subset m) ⟨1, ⟨1, C.one_mem, 1, (T k).one_mem, mul_one 1⟩, mul_one g⟩
  exact ⟨_, op, (c.mul (t.isCompact k)).of_isClosed_subset (Subgroup.isClosed_of_isOpen _ op) le,
    fun g m => by rw [MulAction.mem_stabilizer_iff, ← smul_mul_assoc, smul_coe_set m], le.trans ((Set.mul_subset_mul_left hk).trans sub)⟩

theorem relIndex_ne {U C : Subgroup G} (o : IsOpen (U : Set G)) (c : IsCompact (C : Set G)) : U.relIndex C ≠ 0 :=
  have : CompactSpace C := isCompact_iff_compactSpace.1 c
  have := Subgroup.quotient_finite_of_isOpen (U.subgroupOf C) (o.preimage continuous_subtype_val)
  Subgroup.index_ne_zero_of_finite
end

variable (X : Side p K)

def rankOneInvolution : (Af K)ˣ →* (Af K)ˣ := (mix X.P).comp (invMonoidHom.prod (.id _))

@[simp] theorem evU_flip (v h) : evU v (rankOneInvolution X h) = if v ∈ X.P then (evU v h)⁻¹ else evU v h := by simp [rankOneInvolution]
@[simp] theorem flip_flip_eq_self (h) : rankOneInvolution X (rankOneInvolution X h) = h := idele_ext fun v => by by_cases v ∈ X.P <;> simp [*]
theorem flip_det (a : GA K n) : rankOneInvolution X a.det = X.cls a := idele_ext fun v => by simp

theorem ev_flp_princ (v) (ζ : Kˣ) : ev v (rankOneInvolution X (princ ζ)).val = algebraMap K _ (if v ∈ X.P then ζ.val⁻¹ else ζ.val) := by
  rw [← val_evalUnits]; by_cases v ∈ X.P <;> simp [*]

theorem map_char {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (M : Matrix (Fin n) (Fin n) A) (t : A) : f (M - t • 1).det = (M.map f - f t • 1).det := by
  rw [RingHom.map_det]; congr 1; ext i j; by_cases i = j <;> simp [*]

theorem exists_level (hθ : IsTheta S θ) (root : ∀ ζ : Kˣ, IsPrimitiveRoot ζ.val p → θ (rankOneInvolution X (princ ζ)) ≠ 1) :
    ∃ U : Subgroup (GA K (n + 1)), IsOpen (U : Set (GA K (n + 1))) ∧ IsCompact (U : Set (GA K (n + 1))) ∧ amb p n S θ ≤ U ∧
      ∀ a γ, a⁻¹ * X.emb γ * a ∈ U → ∀ ζ : K, IsPrimitiveRoot ζ p → (γ.val - ζ • 1).det ≠ 0 := by
  obtain ⟨s, sc, se⟩ := hθ.exists_sec p n
  have cl : IsClosed (hyperplaneStabiliser p n S θ : Set (GA K (n + 1))) := QuotientGroup.t1Space_iff.1 (t1Space_of_injective_of_continuous (Function.LeftInverse.injective se) sc)
  have fin : {ζ : Kˣ | IsPrimitiveRoot ζ.val p}.Finite :=
    ((primitiveRoots p K).finite_toSet.preimage Units.val_injective.injOn).subset fun _ h => (mem_primitiveRoots hp.1.pos).2 h
  refine (exists_between BorelIwasawa.tower (C := amb p n S θ)
    (isCompact_cong.inter_right (cl.inter (isClosed_eq (f := fun g : GA K (n + 1) => g.val * eH n S) (by cts []) continuous_const)))
    (fin.isOpen_biInter (f := fun ζ => {g : GA K (n + 1) | (g.val - (rankOneInvolution X (princ ζ)).val • 1).det ≠ 0})
      fun ζ _ => isOpen_ne_fun (Units.continuous_val.sub continuous_const).matrix_det continuous_const) ?_).imp
    fun U h => ⟨h.1, h.2.1, h.2.2.1, fun a γ m ζ hζ z => ?_⟩
  · rintro g ⟨-, ⟨-, h, t, row⟩, (col : g.val * eH n S = eH n S)⟩
    refine Set.mem_iInter₂.2 fun ζ hζ z => root ζ hζ ?_
    rw [← t, ← hθ.part, ← hθ.part h]
    refine congrArg θ (idele_ext fun v => ?_)
    rw [evalUnits_part, evalUnits_part]
    refine ite_congr rfl (fun m => Units.ext ?_) fun _ => rfl
    have col (i j) (ne : j ≠ .last n) : ev v (g.val i j) = if i = j then 1 else 0 := by
      by_cases e : i = j <;> simpa [eH, ev_idem, m, ne, e] using congrArg (ev v) (congrFun₂ col i j)
    have row : ev v (g.val (.last n) (.last n)) = ev v h.val := by simpa [eL, ev_idem, m] using congrArg (ev v) (congrFun₂ row (.last n) (.last n))
    have ne : ev v (rankOneInvolution X (princ ζ)).val ≠ 1 := by
      rw [ev_flp_princ, map_ne_one_iff _ (RingHom.injective _)]; split_ifs <;> simpa using IsPrimitiveRoot.ne_one hζ hp.1.one_lt
    have := congrArg (ev v) z
    rw [map_char, det_of_upperTriangular fun i j (lt : j < i) => by simp [col i j (Fin.ne_last_of_lt lt), lt.ne']] at this
    exact Eq.symm (by simpa [Fin.prod_univ_castSucc, col, row, sub_eq_zero, ne.symm, val_evalUnits, -evU_flip] using this)
  obtain ⟨ζ, rfl⟩ := hζ.isUnit hp.1.ne_zero
  refine Set.mem_iInter₂.1 (h.2.2.2 m) ζ hζ ?_
  rw [← det_units_conj a, show a.val * _ * a⁻¹.val = (X.emb γ).val - (rankOneInvolution X (princ ζ)).val • 1 from ?_]; swap
  · simp [mul_sub, sub_mul, mul_assoc]
  refine ev_ext fun v => ?_
  rw [map_char, map_emb, ev_flp_princ, ← map_char, map_zero, map_eq_zero]
  split_ifs; swap; exact z
  rw [← det_transpose, show (γ⁻¹.valᵀ - ζ.val⁻¹ • 1)ᵀ = (-ζ.val⁻¹ • γ⁻¹.val) * (γ.val - ζ.val • 1) by simp [mul_sub, smul_sub, neg_add_eq_sub], det_mul, z, mul_zero]

abbrev act₁ : MulAction (GeneralLinearOver K (n + 1)) (space p n S θ) := .compHom _ ((MonoidHom.inl _ (GA K (n + 1))).comp (X.emb (N := n + 1)))

variable (R n S θ) in
def rep₁ : Representation R (GeneralLinearOver K (n + 1)) (space p n S θ → R) := letI := act₁ (n := n) (S := S) (θ := θ) X; rep R _ _ R

open Fn in
theorem IsFrame.bounds [Fintype S] {E s} (F : IsFrame (p := p) (n := n) (S := S) (θ := θ) E s) (hθ : IsTheta S θ)
    (root : ∀ ζ : Kˣ, IsPrimitiveRoot ζ.val p → θ (rankOneInvolution X (princ ζ)) ≠ 1) (ch : (p : R) = 0) {Δ₀ : Subgroup (GeneralLinearOver K (n + 1))} (nt : IsNeat Δ₀) {k}
    (l : dimX K (n + 1) ≤ k) {x} (hx : IsCh (fib K (n + 1) (n + 1)) (rep₁ n R S θ X) (schwartzFunctions₂ R _) (k + 1) x) (cl : ∀ t, del (fib K (n + 1) (n + 1)) x t = 0)
    (tr : k = dimX K (n + 1) → ∀ h : ∀ v : S, v.1.adicCompletion K, (∀ v, h v ≠ 0) → ∀ z,
      (fun t => E.δ R .univ h (x t) z) ∈ triv R (dimX K (n + 1)) Δ₀ (X.isFund (n + 1) (n + 1)).valid) :
    ∃ w, IsCh (fib K (n + 1) (n + 1)) (rep₁ n R S θ X) (schwartzFunctions₂ R _) (k + 2) w ∧ ∀ t, x t = del (fib K (n + 1) (n + 1)) w t := by
  have := X.totallyComplex
  obtain ⟨U, op, cp, le, eig⟩ := exists_level (n := n) X hθ root
  obtain ⟨ℓ, inv, lab⟩ := F.exists_label hθ op le
  have comm (g h z) : E.sc h (((g, 1) : GA K (n + 1) × GA K (n + 1)) • z) = ((g, 1) : GA K (n + 1) × GA K (n + 1)) • E.sc h z := by
    obtain ⟨ι, -, e⟩ := exists_adele hθ.fin
    rw [show h = fun v : S => ev v.1 (ι h) from funext fun v => by simp [e]]
    exact Subtype.ext (by simp [F.sc, val_smul, F.smul, mul_assoc])
  let α := (MulAction.toPermHom _ (GA K (n + 1) ⧸ U)).comp (X.emb (N := n + 1))
  have st (a : GA K (n + 1)) : stab α [a] = U.comap ((MulAut.conj a).symm.toMonoidHom.comp X.emb) := by
    ext γ; rw [mem_stab₁, eq_comm]; simp [α, QuotientGroup.eq, mul_assoc]
  have cm (a) : (stab α [a]).Commensurable Δ₀ := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    refine .trans ?_ ((X.coset_good isOpen_cong le_rfl a).arith.trans nt.arith.symm)
    rw [st, show stab X.latAct _ = (cong p K (n + 1)).comap ((MulAut.conj a).symm.toMonoidHom.comp X.emb) from ?_]
    · exact ⟨⟨Subgroup.relIndex_comap_ne_zero _ (relIndex_ne op isCompact_cong)⟩, ⟨Subgroup.relIndex_comap_ne_zero _ (relIndex_ne isOpen_cong cp)⟩⟩
    · ext γ; rw [mem_stab₁, eq_comm]; simp [Side.latAct, smul_smul, leftCoset_eq_iff, mul_assoc]
  let _ := act₁ (n := n) (S := S) (θ := θ) X
  refine E.bounds (α := α) (fun v => isUnif v.1) ⟨(X.isFund _ _).valid, fun γ z m => ⟨fun v e => m v ?_, (lab z m).1 _⟩, cm, fun a => ?_⟩
    (fun γ b m => IsSch.precomp m (Homeomorph.smul ((X.emb γ⁻¹, 1) : GA K (n + 1) × GA K (n + 1))).isClosedEmbedding) (fun γ => comm _) inv (fun z m => (lab z m).2) l
    hx cl tr
  · have : E.sc (Function.update 1 v 0) (γ • z) = γ • z :=
      (congrArg (E.set · _) (funext fun w => by obtain rfl | k := eq_or_ne w v; simp [e]; simp [k])).trans (E.set_t _)
    rw [← smul_left_cancel γ ((comm _ _ _).symm.trans this)]; simp [Lines.sc]
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨Δ, le, nd, nt⟩ := exists_isNeat_not_dvd_relIndex X.mu.choose_spec nt (cm a) fun γ m => eig a γ ((st a).le m)
  obtain ⟨f, h⟩ := PD.exists_fund_fib (n + 1) (MulAction.toPermHom (GeneralLinearOver K (n + 1)) (_ ⧸ Δ))
  have e : stab (MulAction.toPermHom (GeneralLinearOver K (n + 1)) (_ ⧸ Δ)) [(1 : GeneralLinearOver K (n + 1))] = Δ := by ext; simp [mem_stab₁, QuotientGroup.eq]
  refine ⟨Δ, le, fun e => nd (e ▸ dvd_zero p), ?_, f [(1 : GeneralLinearOver K (n + 1))], ?_⟩
  · simpa [ch, isCoprime_zero_left] using (hp.1.coprime_iff_not_dvd.2 nd).cast (R := R)
  · simpa only [e] using h.dual (1 : GeneralLinearOver K (n + 1)) (by rwa [Set.mem_setOf, e])

end ArtinAllFields.Zeta.Pol
