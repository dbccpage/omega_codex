import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart11.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart12.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.FreeSubgroupKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CharacterTransfer.InvariantCharacter

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions MulAut
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.IR (ContinuousTwistedCocycles mem_Zc_iff_continuous_cocycle)
open AbsoluteGrothendieck.L0 (Qb)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime] {g n : ℕ} {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] {X : Mx (cy p K Ω) g n P E} {ι : Ω →+* Qb p} {Y : LocalTripod X ι}
variable (Y) in
structure TailLayer where
  q : ℕ
  q3 : 2 < q
  α : P →* Multiplicative (ZMod q)
  a : P
  (A b : α.ker)
  u : ℤ_[p]ˣ
  i : Y.D →* α.ker
  lc : IsLocallyConstant α
  aa : α a = ofAdd 1
  hi : ∀ d, (i d).1 = Y.i d
  hA : A.1 = a ^ q
  f0 : ThirdAuxCondition p ![a, b, Y.i (Y.c 1)]
  fv : ThirdAuxCondition p fun j : Option (Fin 2 × Fin q) => j.elim A fun j => conjNormal (a ^ j.2.1) (![b, i (Y.c 1)] j.1)
  c0 : i (Y.T.c 0 (ofAdd u.1)) = conjNormal a b * b⁻¹
  cu : ∀ y, y ∈ ⋃₀ CuspGroups₄ X.S ↔ ∃ k ≠ 0, ∃ t, IsConj (Y.i (Y.T.c k t)) y
  lo : ∀ᶠ σ in 𝓝 1, ∃ e, (e, σ) ∈ PairsOverPlace X.π.toMonoidHom ι ∧ ActionSetCondition X e (Set.range Y.i) ∧ ActionSetCondition X e (closure (Subgroup.closure {a, b.1} : Set P))
omit [Pf E] [Pf P] in
theorem mem_of_isClosed_of_two_cusp_generators_mem (z : Fin 3) (u : Fin 2 → ℤ_[p]ˣ) (H : Subgroup Y.D) (c : IsClosed (H : Set Y.D)) (m : ∀ j, Y.T.c (z.succAbove j) (ofAdd (u j).1) ∈ H) (d) : d ∈ H :=
  Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 (Set.range_subset_iff.2 fun j => by simpa using ofAdd_mul_mem_of_isClosed c _ (m j) (u j)⁻¹.1)) c ((topologicalClosure_marks_succAbove_eq_top Y.T z 1).ge trivial)
omit [Pf E] in
theorem nonempty_tailLayer_of_isFreeTailCase (p2 : p ≠ 2) (h : IsFreeTailCase Y) : Nonempty (TailLayer Y) := by
  obtain ⟨a, b, u, fe, c0, cu, lo⟩ := h
  obtain ⟨α, ⟨lc, v⟩, -⟩ := free_basis_of_isFreeProPOn_top fe (Multiplicative (ZMod (p ^ 1))) (.of_card (n := 1) (by simp)) ![ofAdd 1, 1, 1]
  have v1 : α b = 1 := v 1
  have m := mem_of_isClosed_of_two_cusp_generators_mem 2 ![u, 1] (α.comp Y.i.toMonoidHom).ker ((lc.comp_continuous Y.i.continuous).isClosed_fiber 1) (Fin.forall_fin_two.2 ⟨(congrArg α c0).trans (by simp [v1]), v 2⟩)
  have F := fv_of_fe (AbsoluteGenusZero.fs_holds p 1 P _ ⊤ α.ker _ (α.comp (Subgroup.subtype _)) (AbsoluteGenusZero.l2_eqv (finSuccEquiv 2).symm fe) (lc.comp_continuous continuous_subtype_val)
    (fun i y e => ((congrArg α e).trans (v _)).trans (by rcases i with _ | i; rfl; fin_cases i <;> rfl)) (by ext; simp))
  exact ⟨⟨p ^ 1, by have := hp.1.two_le; simp; omega, α, a, ⟨a ^ p ^ 1, by rw [MonoidHom.mem_ker, map_pow, show α a = ofAdd 1 from v 0, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self]; rfl⟩, ⟨b, v1⟩, u, Y.i.toMonoidHom.codRestrict _ m, lc, v 0, fun _ => rfl, rfl, free_basis_of_isFreeProPOn_top fe,
    by convert F with j; rcases j with _ | ⟨j, i⟩; rfl; fin_cases j <;> rfl, Subtype.ext c0, cu, lo⟩⟩
namespace TailLayer
variable (Z : TailLayer Y)
instance : NeZero Z.q := ⟨Z.q3.ne_bot⟩
abbrev O := Z.α.ker
abbrev x := Z.i (Y.c 1)
def T : Subgroup P := (Subgroup.closure {Z.a, Z.b.1}).topologicalClosure
def w (j : Option (Fin 2 × Fin Z.q)) : Z.O := j.elim Z.A fun j => conjNormal (Z.a ^ j.2.1) (![Z.b, Z.x] j.1)
def ok (k : Fin 2) (j : Option (Fin 2 × Fin Z.q)) : Prop := ∀ i, j = some (1, i) → i.1 ≠ 0 ∧ i.1 ≠ k + 1
def R (k : Fin 2) : Subgroup P := (Subgroup.closure ((fun j => (Z.w j).1) '' {j | Z.ok k j})).topologicalClosure
def cm (s : P) : Z.O →* Z.O := MulEquiv.toMonoidHom (M := Z.O) (N := Z.O) (conjNormal s)
omit [Pf E]
theorem wv (j i) : (Z.w (some (j, i))).1 = Z.a ^ i.1 * (![Z.b, Z.x] j).1 * (Z.a ^ i.1)⁻¹ := rfl
theorem op : IsOpen (Z.O : Set P) := Z.lc.isOpen_fiber 1
instance : CompactSpace Z.O := isCompact_iff_compactSpace.1 (Z.lc.isClosed_fiber 1).isCompact
theorem pP (X : Mx (cy p K Ω) g n P E) : ProP p P := fun N o _ => X.S.pro ⟨N, o⟩
theorem pO : ProP p Z.O := fun N o _ => (X.S.pro ⟨N.map Z.O.subtype, Z.op.isOpenMap_subtype_val _ o⟩).elim fun e h =>
  ((Nat.dvd_prime_pow hp.1).1 (h ▸ Dvd.intro _ (Subgroup.index_map_subtype N).symm)).imp fun _ => And.right
theorem ci : Continuous Z.i := continuous_induced_rng.2 (Y.i.continuous.congr fun d => (Z.hi d).symm)
theorem cc (s : P) : Continuous (conjNormal (H := Z.O) s) := continuous_induced_rng.2 (show Continuous fun y : Z.O => s * y * s⁻¹ by fun_prop)
theorem gn (H : Subgroup Z.O) (c : IsClosed (H : Set Z.O)) (m : ∀ j, Z.w j ∈ H) (y) : y ∈ H := mem_closed_subgroup_of_basis_mem₂ Z.pO Z.fv H c m y
theorem sp (s : P) : s * (Z.a ^ (Z.α s).toAdd.val)⁻¹ ∈ Z.O := by simp [Z.aa, ← ofAdd_nsmul]
theorem hc {M : Type} [CommGroup M] (ε : Z.O →* M) {s t : P} (h : Z.α s = Z.α t) (y) : ε (conjNormal s y) = ε (conjNormal t y) := by
  obtain ⟨o, e⟩ : ∃ o : Z.O, conjNormal s y = o * conjNormal t y * o⁻¹ := ⟨⟨s * t⁻¹, by simp [h]⟩, Subtype.ext (by simp [mul_assoc])⟩
  simp [e]
theorem rg (k) (H : Subgroup Z.O) (c : IsClosed (H : Set Z.O)) (m : ∀ j, Z.ok k j → Z.w j ∈ H) : Z.R k ≤ H.map Z.O.subtype :=
  Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 (by rintro _ ⟨j, o, rfl⟩; exact ⟨_, m j o, rfl⟩)) ((Z.lc.isClosed_fiber 1).isClosedMap_subtype_val _ c)
theorem rw {k j} (o : Z.ok k j) : (Z.w j).1 ∈ Z.R k := Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨j, o, rfl⟩)
theorem aT : Z.a ∈ Z.T ∧ Z.b.1 ∈ Z.T := ⟨Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (by simp)), Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (by simp))⟩
theorem tr (k) {t} (m : t ∈ Z.T) (o : t ∈ Z.O) : t ∈ Z.R k := by
  obtain ⟨ρ, c, v⟩ := exists_continuous_lift_of_free_basis (pP X) Z.f0 (pP X) ![Z.a, Z.b, 1]
  have v0 : ρ Z.a = Z.a := v 0
  have v1 : ρ Z.b = Z.b := v 1
  rw [← show ρ t = t from Subgroup.topologicalClosure_minimal (t := ρ.eqLocus (.id _)) _ ((Subgroup.closure_le _).2 (Set.pair_subset v0 v1)) (isClosed_eq c continuous_id) m]
  refine Z.gn ((Z.R k).comap (ρ.comp Z.O.subtype)) ((Subgroup.isClosed_topologicalClosure _).preimage (c.comp continuous_subtype_val)) ?_ ⟨t, o⟩
  rintro (_ | ⟨j, i⟩)
  · simpa [w, Z.hA, v0] using Z.rw (k := k) (j := none) nofun
  fin_cases j
  · simpa [wv, v0, v1] using Z.rw (k := k) (j := some (0, i)) (by simp [ok])
  · simp [wv, Z.hi, show ρ (Y.i (Y.c 1)) = 1 from v 2]
theorem cT (s : ℤ_[p]) : Y.i (Y.T.c 0 (ofAdd s)) ∈ Z.T := by
  simpa using ofAdd_mul_mem_of_isClosed (H := Z.T) (Subgroup.isClosed_topologicalClosure _) (Y.i.comp (Y.T.c 0)) (s := Z.u.1) (show Y.i (Y.T.c 0 (ofAdd Z.u.1)) ∈ _ by
    rw [← Z.hi, Z.c0]; exact mul_mem (mul_mem (mul_mem Z.aT.1 Z.aT.2) (inv_mem Z.aT.1)) (inv_mem Z.aT.2)) (s * Z.u⁻¹.1)
theorem dr (k : Fin 2) {t} (m : t ∈ Z.T) (h : (Z.α t).toAdd.val ≠ 0 ∧ (Z.α t).toAdd.val ≠ k + 1) (d) : t * Y.i d * t⁻¹ ∈ Z.R k := by
  refine mem_of_isClosed_of_two_cusp_generators_mem 2 1 ((Z.R k).comap ((conj t).toMonoidHom.comp Y.i.toMonoidHom)) ((Subgroup.isClosed_topologicalClosure _).preimage (show Continuous fun d => t * Y.i d * t⁻¹ by fun_prop)) (Fin.forall_fin_two.2
    ⟨Z.tr k (mul_mem (mul_mem m (Z.cT 1)) (inv_mem m)) (Z.α.normal_ker.conj_mem _ (Z.hi _ ▸ (Z.i _).2) t), show t * Y.i (Y.c 1) * t⁻¹ ∈ Z.R k from ?_⟩) d
  have o := Z.tr k (mul_mem m (inv_mem (pow_mem Z.aT.1 _))) (Z.sp t)
  simpa [wv, Z.hi, mul_assoc] using mul_mem (mul_mem o (Z.rw (j := some (1, ⟨_, ZMod.val_lt (Z.α t).toAdd⟩)) (by simpa [ok] using h))) (inv_mem o)
theorem rc {s} (h : s ∉ Z.O) : ∃ (k : _) (o : Z.O), ∀ d, (o⁻¹ * conjNormal s (Z.i d) * o).1 ∈ Z.R k := by
  have v : (Z.α s).toAdd.val ≠ 0 := fun o => h ((ZMod.val_eq_zero _).1 o)
  obtain ⟨k, e⟩ : ∃ k : Fin 2, (Z.α s).toAdd.val ≠ k + 1 := Fin.exists_fin_two.2 (by simp; omega)
  exact ⟨k, ⟨_, Z.sp s⟩, fun d => by simpa [Z.hi, mul_assoc] using Z.dr k (pow_mem Z.aT.1 (Z.α s).toAdd.val) (by simpa [Z.aa, -ZMod.val_eq_zero] using ⟨v, e⟩) d⟩
def PreservesLayerAndMarks (e : E) : Prop := (∀ y, Z.α (KernelConj X e y) = Z.α y) ∧ (p : ℤ_[p]) ∣ cy p K Ω (X.π e) - 1 ∧ ∀ k ≠ 0, ∃ o ∈ Z.O, KernelConj X e (Y.i (Y.c k)) = o * Y.i (Y.T.c k (ofAdd (cy p K Ω (X.π e) : ℤ_[p]))) * o⁻¹
variable [Pf E] {Z} {e : E} (h : Z.PreservesLayerAndMarks e)
def κ : Z.O →* Z.O := ((KernelConj X e).toMonoidHom.comp Z.O.subtype).codRestrict _ fun y => (h.1 y).trans y.2
theorem ck : Continuous (κ h) := (continuous_kernelConj_apply X continuous_const continuous_subtype_val).subtype_mk _
theorem cj {x y : Z.O} : ActionSendsTo X e x y ↔ y = κ h x := (conj_relation_iff_eq_action X).trans (Subtype.ext_iff (a2 := κ h x)).symm
include h
theorem nm : ActionSetCondition X e Z.O := fun x y c => (conj_relation_iff_eq_action X).1 c ▸ (h.1 x).congr_left.symm
theorem nr (d : ActionSetCondition X e (Set.range Y.i)) (t : ActionSetCondition X e Z.T) (k) : ∀ y ∈ Z.R k, KernelConj X e y ∈ Z.R k := fun y m => by
  have t' {y} (m : y ∈ Z.T) : KernelConj X e y ∈ Z.T := (t y _ ((conj_relation_iff_eq_action X).2 rfl)).1 m
  obtain ⟨y, m', rfl⟩ := Z.rg k ((Z.R k).comap (Z.O.subtype.comp (κ h))) ((Subgroup.isClosed_topologicalClosure _).preimage (continuous_subtype_val.comp (ck h))) (by
    rintro (_ | ⟨j, i⟩) o
    · exact Z.tr k (t' (show Z.A.1 ∈ _ from Z.hA ▸ pow_mem Z.aT.1 _)) (κ h _).2
    fin_cases j
    · exact Z.tr k (t' (mul_mem (mul_mem (pow_mem Z.aT.1 _) Z.aT.2) (inv_mem (pow_mem Z.aT.1 _)))) (κ h _).2
    · obtain ⟨c, v⟩ := (d _ _ ((conj_relation_iff_eq_action X).2 rfl)).1 ⟨Y.c 1, rfl⟩
      have := Z.dr k (t' (pow_mem Z.aT.1 i)) (by rw [h.1]; simpa [Z.aa, ZMod.val_cast_of_lt i.2, -ZMod.val_eq_zero] using o i rfl) c
      rwa [v, ← map_inv, ← map_mul, ← map_mul, ← Z.hi] at this) m
  exact m'
theorem ce (ε : Z.O →* Multiplicative ℤ_[p]) (c : Continuous ε) (m : ℕ) (y) : (ε (κ h y)).toAdd - (ε (conjNormal (Z.a ^ m)⁻¹ (κ h y))).toAdd = cy p K Ω (X.π e) * ((ε y).toAdd - (ε (conjNormal (Z.a ^ m)⁻¹ y)).toAdd) := by
  let δ : Z.O →* Multiplicative ℤ_[p] := .mk' (fun y => ofAdd ((ε (κ h y)).toAdd - cy p K Ω (X.π e) * (ε y).toAdd)) fun y z => congrArg ofAdd (by simp only [map_mul, toAdd_mul, toAdd_ofAdd]; ring)
  have cδ : Continuous δ := continuous_ofAdd.comp ((continuous_toAdd.comp (c.comp (ck h))).sub (continuous_const.mul (continuous_toAdd.comp c)))
  have k (s y) : ε (κ h (conjNormal s y)) = ε (conjNormal s (κ h y)) := (congrArg ε (Subtype.ext (by simp [κ]))).trans (Z.hc ε (h.1 s) _)
  have de (y) : (δ y).toAdd = (ε (κ h y)).toAdd - cy p K Ω (X.π e) * (ε y).toAdd := rfl
  clear_value δ
  have d1 (s j) (n : j ≠ 0) : δ (conjNormal s (Z.i (Y.c j))) = 1 := by
    obtain ⟨o, m, v⟩ := h.2.2 j n
    have u : (ε (conjNormal s (Z.i (Y.T.c j (ofAdd _))))).toAdd = _ * (ε (conjNormal s (Z.i (Y.c j)))).toAdd := padicInt_hom_apply_eq_mul ((ε.comp ((Z.cm s).comp Z.i)).comp (Y.T.c j).toMonoidHom)
      ((c.comp ((Z.cc s).comp Z.ci)).comp (Y.T.c j).continuous) (cy p K Ω (X.π e) : ℤ_[p])
    rw [← toAdd_eq_zero, de, k, ← u, show κ h (Z.i (Y.c j)) = ⟨o, m⟩ * Z.i _ * ⟨o, m⟩⁻¹ from Subtype.ext ((congrArg _ (Z.hi _)).trans (v.trans (by rw [← Z.hi]; rfl)))]
    simp
  have d (s d) : δ (conjNormal s (Z.i d)) = 1 := mem_of_isClosed_of_two_cusp_generators_mem 0 1 (δ.comp ((Z.cm s).comp Z.i)).ker (isClosed_singleton.preimage (cδ.comp ((Z.cc s).comp Z.ci))) (fun j => d1 s _ (Fin.succAbove_ne 0 j)) d
  have a : ∀ y, δ (conjNormal Z.a y) = δ y := Z.gn ((δ.comp (Z.cm Z.a)).eqLocus δ) (isClosed_eq (cδ.comp (Z.cc _)) cδ) (by
    rintro (_ | ⟨j, i⟩)
    · exact congrArg δ (Subtype.ext (by simp [cm, w, Z.hA, (Commute.self_pow Z.a Z.q).eq]))
    refine (congrArg δ (show conjNormal Z.a (conjNormal (Z.a ^ i.1) (![Z.b, Z.x] j)) = conjNormal (Z.a ^ i.1) (conjNormal Z.a (![Z.b, Z.x] j)) from DFunLike.congr_fun ((Commute.self_pow Z.a i.1).map conjNormal).eq _)).trans ?_
    fin_cases j
    · simpa [w, Z.c0, mul_inv_eq_one, -map_pow] using d (Z.a ^ i.1) (Y.T.c 0 (ofAdd Z.u.1))
    · rw [← MulAut.mul_apply, ← map_mul]; exact (d _ _).trans (d _ _).symm)
  have b (y) : δ (conjNormal (Z.a ^ m) y) = δ y := by
    induction m with
    | zero => simp
    | succ m I => rw [pow_succ', map_mul, MulAut.mul_apply, a, I]
  have := congrArg toAdd (b (conjNormal (Z.a ^ m)⁻¹ y))
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at this
  rw [de, de, k] at this
  linear_combination this
end TailLayer
end ProPGrothendieck.MotivicMarkedExtensions.G
