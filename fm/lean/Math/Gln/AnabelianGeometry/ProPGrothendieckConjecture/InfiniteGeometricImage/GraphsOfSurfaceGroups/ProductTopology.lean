import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.ClassStabilizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Levels.InnerOnDeeperLevel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.Part02.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleEquations.Main

noncomputable section
namespace ProPGrothendieck.SO.SurfaceGraphMultiplier
open Multiplicative MulAut
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup MarkedGroupWithDouble)
open ProPGrothendieck.SO.U (Og)
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] (τ : Multiplicative ℤ_[p] →* MulAut Q)
@[reducible] def flT : TopologicalSpace (Q ⋊[τ] Multiplicative ℤ_[p]) := .induced SemidirectProduct.equivProd inferInstance
attribute [local instance] flT
theorem isInducing_semidirectProduct_equivProd : Topology.IsInducing (SemidirectProduct.equivProd (φ := τ)) := ⟨rfl⟩
theorem continuous_semidirectProduct_left : Continuous (SemidirectProduct.left (φ := τ)) := continuous_fst.comp (isInducing_semidirectProduct_equivProd τ).continuous
theorem continuous_semidirectProduct_right : Continuous (SemidirectProduct.right (φ := τ)) := continuous_snd.comp (isInducing_semidirectProduct_equivProd τ).continuous
theorem compactSpace_semidirectProduct_padicInt : CompactSpace (Q ⋊[τ] Multiplicative ℤ_[p]) := (SemidirectProduct.equivProd.toHomeomorphOfIsInducing (isInducing_semidirectProduct_equivProd τ)).symm.compactSpace
theorem t2Space_semidirectProduct_padicInt [T2Space Q] : T2Space (Q ⋊[τ] Multiplicative ℤ_[p]) := (SemidirectProduct.equivProd.toHomeomorphOfIsInducing (isInducing_semidirectProduct_equivProd τ)).symm.t2Space
theorem continuous_semidirectProduct_inr : Continuous (SemidirectProduct.inr (φ := τ)) := (isInducing_semidirectProduct_equivProd τ).continuous_iff.2 (continuous_const.prodMk continuous_id)
def flK : Q ⋊[τ] Multiplicative ℤ_[p] →* MulAut Q := SemidirectProduct.lift conj τ fun z => MonoidHom.ext fun q => MulEquiv.ext fun y => by simp
theorem flK_eq_conj_mul (e) : flK τ e = conj e.left * τ e.right := rfl
variable (c : Continuous fun z : Multiplicative ℤ_[p] × Q => τ z.1 z.2)
include c
theorem isTopologicalGroup_semidirectProduct_padicInt : IsTopologicalGroup (Q ⋊[τ] Multiplicative ℤ_[p]) :=
  { continuous_mul := (isInducing_semidirectProduct_equivProd τ).continuous_iff.2 (((continuous_semidirectProduct_left τ).fst'.mul (c.comp ((continuous_semidirectProduct_right τ).fst'.prodMk (continuous_semidirectProduct_left τ).snd'))).prodMk ((continuous_semidirectProduct_right τ).fst'.mul (continuous_semidirectProduct_right τ).snd'))
    continuous_inv := (isInducing_semidirectProduct_equivProd τ).continuous_iff.2 ((c.comp ((continuous_semidirectProduct_right τ).inv.prodMk (continuous_semidirectProduct_left τ).inv)).prodMk (continuous_semidirectProduct_right τ).inv) }
theorem continuous_flK_uncurry : Continuous fun z : (Q ⋊[τ] Multiplicative ℤ_[p]) × Q => flK τ z.1 z.2 :=
  ((continuous_semidirectProduct_left τ).fst'.mul (c.comp ((continuous_semidirectProduct_right τ).fst'.prodMk continuous_snd))).mul (continuous_semidirectProduct_left τ).fst'.inv
theorem exists_openSubgroup_mem_iff_left_mem {O : Subgroup Q} (o : IsOpen (O : Set Q)) (k : ∀ z, ∀ y ∈ O, τ z y ∈ O) : ∃ H : OpenSubgroup (Q ⋊[τ] Multiplicative ℤ_[p]), ∀ e, e ∈ H ↔ e.left ∈ O :=
  ⟨⟨⟨⟨⟨{e | e.left ∈ O}, fun a b => mul_mem a (k _ _ b)⟩, one_mem O⟩, fun a => k _ _ (inv_mem a)⟩, o.preimage (continuous_semidirectProduct_left τ)⟩, fun _ => Iff.rfl⟩
end
section
variable {p : ℕ} [Fact p.Prime] (M : MarkedGroupWithDouble p)
def flG : Subgroup (MulAut M.Q) where
  carrier := {k | ∃ v w, M.RaisesMarksToPower k v w}
  mul_mem' := fun ⟨_, _, a⟩ ⟨_, _, b⟩ => ⟨_, _, MarkedSurfaceGroups.actsOnSecondHomologyBy_mul a b⟩
  one_mem' := ⟨1, fun _ => 1, continuous_id, fun c => by simp [(M.lop c).2]⟩
  inv_mem' := fun ⟨_, _, a⟩ => ⟨_, _, MarkedSurfaceGroups.actsOnSecondHomologyBy_inv a⟩
theorem actsOnSecondHomologyBy_conj_one (d : M.Q) : M.RaisesMarksToPower (conj d) 1 fun _ => d := ⟨show Continuous fun y => d * y * d⁻¹ by fun_prop, fun c => by simp [(M.lop c).2]⟩
end
theorem mulAut_mul_conj_mul_inv {Q : Type} [Group Q] (φ : MulAut Q) (y : Q) : φ * conj y * φ⁻¹ = conj (φ y) := MulEquiv.ext fun t => by simp
theorem ofAdd_one_pow_padicInt {p : ℕ} [Fact p.Prime] (k : ℕ) : (ofAdd (1 : ℤ_[p])) ^ k = ofAdd (k : ℤ_[p]) := by rw [← ofAdd_nsmul, nsmul_one]
theorem exists_conj_mul_line_eq_conjugate {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] (τ : Multiplicative ℤ_[p] →* MulAut Q) (φ : MulAut Q) (h : ∀ z, ∃ y z', φ * τ z * φ⁻¹ = conj y * τ z') (y z) : ∃ y' z', φ * (conj y * τ z) * φ⁻¹ = conj y' * τ z' := by
  obtain ⟨y1, z1, e1⟩ := h z
  exact ⟨φ y * y1, z1, by rw [map_mul, mul_assoc (conj _), ← e1, ← mulAut_mul_conj_mul_inv]; group⟩
attribute [local instance] flT in
theorem invariantFamilyOnLevel_of_familyNormalizer (ae : A.CyclicClassFiniteOrbit) (ng : FiniteOrbitFamilyNormalizer) (hx : M.MarkExponentIsMultiplier) : InvariantFamilyOnLevel := by
  intro p _ M τ s q u ⟨⟨cτ, cs, rel⟩, ⟨ws, bs⟩, bτ⟩ nq l cr ni
  have cG : ∀ e : flG M, Continuous e.1 := fun e => e.2.elim fun _ h => h.elim fun _ b => b.1
  have ko : TowerLevels₃.IsStableUnderAction (flG M).subtype l.O := fun e => cr.2 _ (cG e)
  obtain ⟨α, ha⟩ := IR.exists_action_on_level₂ l (κ := (flG M).subtype) cG (fun e => e.2.elim fun _ h => h.elim fun _ b => MarkedSurfaceGroups.map_mem_sUnion_In_of_By M b) ko
  have ac : ∀ (e : flG M) (o : l.O.toSubgroup), l.q ⟨e.1 o, ko e _ o.2⟩ = α e (l.q o) := fun e o => ((ha e).2 _).2 rfl o _ rfl
  have mτ : ∀ z, τ z ∈ flG M := fun z => ⟨1, bτ z⟩
  have ms : s ∈ flG M := ⟨u, ws, bs⟩
  have mc : ∀ d, conj d ∈ flG M := fun d => ⟨1, _, actsOnSecondHomologyBy_conj_one M d⟩
  have ai : ∀ o : l.O.toSubgroup, α ⟨conj o.1, mc _⟩ = conj (l.q o) := fun o => MulEquiv.ext (l.sur.forall.2 fun y =>
    (ac _ y).symm.trans ((congrArg l.q (Subtype.ext rfl : (⟨conj o.1 y.1, ko ⟨conj o.1, mc _⟩ _ y.2⟩ : l.O.toSubgroup) = o * y * o⁻¹)).trans (by simp)))
  have h2 : ∀ (e : flG M) v w, M.RaisesMarksToPower e.1 v w → HasMultiplier₂ (Y := l.Y) (α e) v := fun e v w b =>
    ⟨(ha e).1, hx p M l _ _ _ _ b (fun y => ⟨fun m => by simpa using ko e⁻¹ _ m, ko e y⟩) (((ha e).2 _).2 rfl)⟩
  have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.isClosed.isCompact
  have ct : ∀ {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T] (f : T → flG M), (Continuous fun z : T × M.Q => (f z.1).1 z.2) → Continuous fun z : T × l.Y.Q => α (f z.1) z.2 := fun f cf =>
    ((continuous_id.prodMap l.con).isClosedMap.isQuotientMap (continuous_id.prodMap l.con) (Function.surjective_id.prodMap l.sur)).continuous_iff.2
      ((l.con.comp ((cf.comp (continuous_id.prodMap continuous_subtype_val)).subtype_mk _)).congr fun z => ac (f z.1) z.2)
  have inn : ∀ (k : ℕ) (e : flG M), k ≠ 0 → e.1 = τ (ofAdd (k : ℤ_[p])) → α e ∉ In l.Y := fun k e k0 he ⟨y', hy'⟩ =>
    ni k k0 y' (he ▸ ((ha e).2 _).2 (congrArg DFunLike.coe hy'))
  have kτ : ∀ z, ∀ y ∈ l.O.toSubgroup, τ z y ∈ l.O.toSubgroup := fun z => cr.2 _ (cG ⟨_, mτ z⟩)
  obtain ⟨n, n0, y₀, hy₀, k1⟩ : ∃ n : ℕ, n ≠ 0 ∧ ∃ y₀ ∈ l.O.toSubgroup, s * τ (ofAdd 1 ^ n) * s⁻¹ = conj y₀ * τ (ofAdd (q : ℤ_[p]) ^ n) := by
    have := isTopologicalGroup_semidirectProduct_padicInt τ cτ
    have := compactSpace_semidirectProduct_padicInt τ
    obtain ⟨H, hH⟩ := exists_openSubgroup_mem_iff_left_mem τ cτ cr.1 kτ
    obtain ⟨d, hd⟩ := rel 1
    have k0 : flK τ ⟨d, ofAdd (q : ℤ_[p])⟩ = s * τ (ofAdd 1) * s⁻¹ := by
      rw [flK_eq_conj_mul, hd, mul_one, inv_mul_cancel_right]
    have := H.toSubgroup.quotient_finite_of_isOpen H.isOpen
    obtain ⟨n, n0, -, hn⟩ := H.toSubgroup.exists_pow_mem_of_index_ne_zero H.toSubgroup.index_ne_zero_of_finite (⟨d, ofAdd (q : ℤ_[p])⟩ : M.Q ⋊[τ] Multiplicative ℤ_[p])
    refine ⟨n, n0.ne', _, (hH _).1 hn, ?_⟩
    rw [map_pow, ← conj_pow, ← k0, ← map_pow, flK_eq_conj_mul]
    exact congrArg (fun z => _ * τ z) (map_pow SemidirectProduct.rightHom _ n)
  let τ₁ : Multiplicative ℤ_[p] →* flG M := τ.codRestrict (flG M) mτ
  obtain ⟨x, x1, n', n'0, hx'⟩ := ae p l.Y ((α.comp τ₁).comp (powMonoidHom n)) (α ⟨s, ms⟩) q u
    ⟨ct (fun z => τ₁ (z ^ n)) (cτ.comp ((continuous_pow n).prodMap continuous_id)), h2 ⟨s, ms⟩ u ws bs, nq,
      ⟨l.q ⟨y₀, hy₀⟩, by
        rw [← ai ⟨y₀, hy₀⟩, show (⟨conj y₀, mc y₀⟩ : flG M) = ⟨s, ms⟩ * τ₁ (ofAdd 1 ^ n) * ⟨s, ms⟩⁻¹ * (τ₁ (ofAdd (q : ℤ_[p]) ^ n))⁻¹ from Subtype.ext (eq_mul_inv_of_mul_eq k1.symm)]
        simp only [map_mul, map_inv]; rfl⟩,
      fun m m0 => by
        rw [← map_pow]
        exact inn (n * m) _ (mul_ne_zero n0 m0) (show τ ((ofAdd 1 ^ m) ^ n) = _ by rw [← pow_mul, ofAdd_one_pow_padicInt, mul_comm])⟩
  obtain ⟨g, hg⟩ := hx' _ (Or.inr rfl)
  have cN : Continuous fun z : Multiplicative ℤ_[p] × M.Q => (τ.comp (powMonoidHom (n * n'))) z.1 z.2 := cτ.comp ((continuous_pow (n * n')).prodMap continuous_id)
  have := isTopologicalGroup_semidirectProduct_padicInt _ cN
  have := compactSpace_semidirectProduct_padicInt (τ.comp (powMonoidHom (n * n')))
  have := t2Space_semidirectProduct_padicInt (τ.comp (powMonoidHom (n * n')))
  let κ₂ : M.Q ⋊[τ.comp (powMonoidHom (n * n'))] Multiplicative ℤ_[p] →* flG M := (flK _).codRestrict (flG M) fun e => mul_mem (mc _) (mτ _)
  have ke : ∀ e, (κ₂ e).1 = conj e.left * τ (e.right ^ (n * n')) := fun _ => rfl
  have ca := ct κ₂ (continuous_flK_uncurry _ cN)
  have il : ∀ o : l.O.toSubgroup, α (κ₂ (.inl o.1)) = conj (l.q o) := fun o => (congrArg α (Subtype.ext (by rw [ke]; simp))).trans (ai o)
  obtain ⟨V, hV⟩ := exists_openSubgroup_mem_iff_left_mem _ cN cr.1 fun z => kτ _
  obtain ⟨H', cH', hH'⟩ := SO.M.mk_H (α := α.comp κ₂) ca x (O := ⊤) isClosed_univ fun _ _ _ => trivial
  have r1 : (.inr (ofAdd 1) : M.Q ⋊[τ.comp (powMonoidHom (n * n'))] Multiplicative ℤ_[p]) ∈ H' := (hH' _).2 ⟨g, trivial, SO.M.mem_cyc_conj_iff₅.1 (by
    have e1 : (α.comp κ₂) (.inr (ofAdd 1)) = ((α.comp τ₁).comp (powMonoidHom n)) (ofAdd 1) ^ n' := by
      rw [← map_pow]
      exact congrArg α (Subtype.ext (by rw [ke, SemidirectProduct.left_inr, map_one, one_mul, SemidirectProduct.right_inr, mul_comm n n', pow_mul]; rfl))
    rw [e1]; exact hg)⟩
  have r2 : ∀ z : ℤ_[p], (.inr (ofAdd z) : M.Q ⋊[τ.comp (powMonoidHom (n * n'))] Multiplicative ℤ_[p]) ∈ H' := fun z =>
    PadicInt.denseRange_natCast.induction_on z (cH'.preimage ((continuous_semidirectProduct_inr _).comp continuous_ofAdd)) fun k => by
      rw [← ofAdd_one_pow_padicInt, map_pow]; exact pow_mem r1 k
  obtain ⟨S, s1, s2, s3, s4⟩ := ng p l.Y _ (α.comp κ₂) V ca
    (by rintro _ ⟨y, rfl⟩; obtain ⟨o, rfl⟩ := l.sur y; exact ⟨.inl o.1, il o⟩)
    (by_contra fun z => by
      obtain ⟨m, m0, -, hm⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero z (a := (α.comp κ₂) (.inr (ofAdd 1))) ⟨_, rfl⟩
      have e2 : (α.comp κ₂) (.inr (ofAdd 1)) ^ m = α (κ₂ (.inr (ofAdd 1 ^ m))) := by simp only [map_pow, MonoidHom.comp_apply]
      exact inn (n * n' * m) (κ₂ (.inr (ofAdd 1 ^ m))) (mul_ne_zero (mul_ne_zero n0 n'0) m0.ne')
        (by rw [ke, SemidirectProduct.left_inr, map_one, one_mul, SemidirectProduct.right_inr, ← pow_mul, mul_comm m, ofAdd_one_pow_padicInt]) (e2 ▸ hm.1))
    (fun e => by
      obtain ⟨w, b⟩ := bτ (e.right ^ (n * n'))
      exact h2 (κ₂ e) 1 _ (mul_one (1 : ℤ_[p]ˣ) ▸ MarkedSurfaceGroups.actsOnSecondHomologyBy_mul (actsOnSecondHomologyBy_conj_one M e.left) b))
    x x1 fun e m => by
      have : e ∈ H' := by
        rw [← SemidirectProduct.inl_left_mul_inr_right e]
        exact mul_mem ((hH' _).2 ⟨l.q ⟨e.left, (hV e).1 m⟩, trivial, by rw [MonoidHom.comp_apply, il ⟨e.left, (hV e).1 m⟩]; simpa [mul_assoc] using SO.M.self_mem_cyc₆ x⟩) (r2 e.right.toAdd)
      obtain ⟨q', -, h'⟩ := (hH' e).1 this
      exact ⟨q', SO.M.mem_cyc_conj_iff₅.2 h'⟩
  have rg : ∀ h : flG M, h ∈ κ₂.range ↔ ∃ y z, h.1 = conj y * (τ.comp (powMonoidHom (n * n'))) z :=
    fun h => ⟨fun ⟨e', h'⟩ => ⟨e'.left, e'.right, h' ▸ rfl⟩, fun ⟨y, z, h'⟩ => ⟨⟨y, z⟩, Subtype.ext h'.symm⟩⟩
  have nm : ∀ e : flG M, (∀ z, ∃ y z', e.1 * (τ.comp (powMonoidHom (n * n'))) z * e.1⁻¹ = conj y * (τ.comp (powMonoidHom (n * n'))) z') →
      (∀ z, ∃ y z', e.1⁻¹ * (τ.comp (powMonoidHom (n * n'))) z * e.1⁻¹⁻¹ = conj y * (τ.comp (powMonoidHom (n * n'))) z') → α e ∈ Subgroup.normalizer ((α.comp κ₂).range : Set (MulAut l.Y.Q)) := fun e a b => by
    rw [MonoidHom.range_comp]
    refine Subgroup.le_normalizer_map α ⟨e, Subgroup.mem_normalizer_iff.2 fun h => ⟨fun m => ?_, fun m => ?_⟩, rfl⟩
    · obtain ⟨y, z, o⟩ := (rg h).1 m
      exact (rg _).2 (by simpa [o] using exists_conj_mul_line_eq_conjugate _ e.1 a y z)
    · obtain ⟨y, z, o⟩ := (rg _).1 m
      obtain ⟨y', z', o'⟩ := exists_conj_mul_line_eq_conjugate _ e.1⁻¹ b y z
      exact (rg h).2 ⟨y', z', by rw [← o', ← o]; simp [mul_assoc]⟩
  have pz : ∀ z : Multiplicative ℤ_[p], z ^ (n * n') = ofAdd ((n * n') • z.toAdd) := fun z => rfl
  have nP : (conj.range ⊔ .closure {s, τ (ofAdd 1)} : Subgroup (MulAut M.Q)) ≤ ((Subgroup.normalizer ((α.comp κ₂).range : Set (MulAut l.Y.Q))).comap α).map (flG M).subtype := by
    have cd : ∀ (d : M.Q) z, ∃ y z', conj d * (τ.comp (powMonoidHom (n * n'))) z * (conj d)⁻¹ = conj y * (τ.comp (powMonoidHom (n * n'))) z' := fun d z =>
      ⟨d * ((τ.comp (powMonoidHom (n * n'))) z d)⁻¹, z, MulEquiv.ext fun t => by simp [mul_assoc]⟩
    have tc : ∀ a z, ∃ y z', τ a * (τ.comp (powMonoidHom (n * n'))) z * (τ a)⁻¹ = conj y * (τ.comp (powMonoidHom (n * n'))) z' := fun a z =>
      ⟨1, z, by rw [MonoidHom.comp_apply, ← map_inv τ, ← map_mul, ← map_mul, mul_inv_cancel_comm, map_one, one_mul]⟩
    refine sup_le ?_ ((Subgroup.closure_le _).2 (Set.insert_subset ?_ (Set.singleton_subset_iff.2 ?_)))
    · rintro _ ⟨d, rfl⟩
      exact ⟨⟨conj d, mc d⟩, nm _ (cd d) fun z => by simpa using cd d⁻¹ z, rfl⟩
    · refine ⟨⟨_, ms⟩, nm _ (fun z => ?_) fun z => ?_, rfl⟩
      · obtain ⟨d, hd⟩ := rel ((n * n') • z.toAdd)
        exact ⟨d, ofAdd (q * z.toAdd), by
          rw [MonoidHom.comp_apply, MonoidHom.comp_apply, powMonoidHom_apply, powMonoidHom_apply, pz, pz, toAdd_ofAdd, ← mul_smul_comm, hd, inv_mul_cancel_right]⟩
      · obtain ⟨d, hd⟩ := rel ((n * n') • (((q⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * z.toAdd))
        refine ⟨s⁻¹ d⁻¹, ofAdd (((q⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * z.toAdd), ?_⟩
        rw [mul_smul_comm, ← mul_assoc, Units.mul_inv, one_mul] at hd
        rw [MonoidHom.comp_apply, MonoidHom.comp_apply, powMonoidHom_apply, powMonoidHom_apply, pz, pz, toAdd_ofAdd, ← mulAut_mul_conj_mul_inv, map_inv, hd]
        group
    · exact ⟨⟨_, mτ _⟩, nm _ (tc _) fun z => by
        show ∃ y z', (τ (ofAdd 1))⁻¹ * _ * (τ (ofAdd 1))⁻¹⁻¹ = _
        rw [← map_inv τ]; exact tc _ z, rfl⟩
  refine ⟨S, s1, s2, s3, fun k hk o o' ho m => ?_⟩
  obtain ⟨e, he, rfl⟩ := nP hk
  rw [show l.q o' = α e (l.q o) from ((ha e).2 _).2 rfl o o' ho]
  exact s4 _ he (ha e).1 _ m
end ProPGrothendieck.SO.SurfaceGraphMultiplier
