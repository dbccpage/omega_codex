import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.Faithful

namespace AbsoluteGrothendieck.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

structure e3_Ext (T : Pre A) (ac : ArithSemidirectProduct₂ A →* RingAut T.KK) : Prop where
  inj : Function.Injective ac
  semi : ∀ (f : ArithSemidirectProduct₂ A) (s : Qb p), ac f (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK (galoisComponent₂ f s)
  cont : ∀ z : T.KK, ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧
    IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ f : ArithSemidirectProduct₂ A, f.left ∈ N → galoisComponent₂ f ∈ U → ac f z = z
  nat : ∀ (e : T.E) (z : T.KK), ac (e : ArithSemidirectProduct₂ A) z = T.act e z
  opn : IsOpen (T.D : Set X.F)

def e3_Mv (T : Pre A) (ac : ArithSemidirectProduct₂ A →* RingAut T.KK) (d : X.F) (O O' : Place (Qb p) T.KK) : Prop :=
  ∀ z : T.KK, z ∈ O.1 ↔ ac (SemidirectProduct.inl d) z ∈ O'.1

variable {T : Pre A} {ac : ArithSemidirectProduct₂ A →* RingAut T.KK}

theorem e3_ac_mul (d d' : X.F) (z : T.KK) :
    ac (SemidirectProduct.inl (d * d')) z = ac (SemidirectProduct.inl d) (ac (SemidirectProduct.inl d') z) := by
  rw [map_mul, map_mul]; rfl

theorem e3_ac_one (z : T.KK) : ac (SemidirectProduct.inl (1 : X.F)) z = z := by
  rw [map_one, map_one]; rfl

theorem e3_ac_const (h : e3_Ext T ac) (d : X.F) (s : Qb p) :
    ac (SemidirectProduct.inl d) (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T.KK s := by
  rw [h.semi]; rfl

theorem towerAction_eq_extended_action_inl (h : e3_Ext T ac) {d : X.F} (hd : d ∈ T.D) (z : T.KK) :
    T.a d z = ac (SemidirectProduct.inl d) z := by
  have hE : SemidirectProduct.inl d ∈ T.E := hd
  rw [Pre0.a, dif_pos hE]
  exact (h.nat ⟨_, hE⟩ z).symm

theorem mv_iff_mem_and_extended_mv (h : e3_Ext T ac) (d : X.F) (O O' : Place (Qb p) T.KK) :
    T.MapsPlaceTo₃ d O O' ↔ d ∈ T.D ∧ e3_Mv T ac d O O' := by
  refine and_congr_right fun hd => forall_congr' fun z => ?_
  rw [towerAction_eq_extended_action_inl h hd]

theorem e3_mv_mul {d d' : X.F} {O O' O'' : Place (Qb p) T.KK} (h1 : e3_Mv T ac d O' O'')
    (h2 : e3_Mv T ac d' O O') : e3_Mv T ac (d * d') O O'' := fun z => by
  rw [e3_ac_mul]; exact (h2 z).trans (h1 _)

theorem e3_mv_inv {d : X.F} {O O' : Place (Qb p) T.KK} (h1 : e3_Mv T ac d O O') : e3_Mv T ac d⁻¹ O' O :=
  fun z => by rw [h1, ← e3_ac_mul, mul_inv_cancel, e3_ac_one]

theorem e3_mv_pow {d : X.F} {O : Place (Qb p) T.KK} (h1 : e3_Mv T ac d O O) (n : ℕ) :
    e3_Mv T ac (d ^ n) O O := by
  induction n with
  | zero => intro z; rw [pow_zero, e3_ac_one]
  | succ n ih => rw [pow_succ]; exact e3_mv_mul ih h1

theorem e3_mv_ex (h : e3_Ext T ac) (d : X.F) (O : Place (Qb p) T.KK) : ∃ O', e3_Mv T ac d O O' := by
  refine ⟨⟨O.1.comap (ac (SemidirectProduct.inl d⁻¹) : T.KK →+* T.KK), fun c => ?_, fun ht => O.2.2 ?_⟩,
    fun z => ?_⟩
  · show ac (SemidirectProduct.inl d⁻¹) (algebraMap (Qb p) T.KK c) ∈ O.1
    rw [e3_ac_const h]; exact O.2.1 c
  · rw [eq_top_iff]
    intro z _
    have hz : ac (SemidirectProduct.inl d) z ∈ O.1.comap (ac (SemidirectProduct.inl d⁻¹) : T.KK →+* T.KK) := by
      rw [ht]; trivial
    have hz' : ac (SemidirectProduct.inl d⁻¹) (ac (SemidirectProduct.inl d) z) ∈ O.1 := hz
    rwa [← e3_ac_mul, inv_mul_cancel, e3_ac_one] at hz'
  · show _ ↔ ac (SemidirectProduct.inl d⁻¹) (ac (SemidirectProduct.inl d) z) ∈ O.1
    rw [← e3_ac_mul, inv_mul_cancel, e3_ac_one]

theorem mul_comm_of_mem_cyc_of_commute {c b : X.F} (h : c * b = b * c) {a : X.F} (ha : a ∈ Cyc c) : a * b = b * a := by
  have hcl : IsClosed ((Subgroup.centralizer {b} : Subgroup X.F) : Set X.F) := by
    have : ((Subgroup.centralizer {b} : Subgroup X.F) : Set X.F) = {g | g * b = b * g} := by
      ext g; exact Subgroup.mem_centralizer_singleton_iff
    rw [this]; exact isClosed_eq (by fun_prop) (by fun_prop)
  have hle : Cyc c ≤ Subgroup.centralizer {b} :=
    Subgroup.topologicalClosure_minimal _
      (Subgroup.zpowers_le.2 (Subgroup.mem_centralizer_singleton_iff.2 h)) hcl
  exact Subgroup.mem_centralizer_singleton_iff.1 (hle ha)

theorem e3_cyc_comm {c a b : X.F} (ha : a ∈ Cyc c) (hb : b ∈ Cyc c) : a * b = b * a :=
  mul_comm_of_mem_cyc_of_commute (mul_comm_of_mem_cyc_of_commute rfl hb).symm ha

theorem e3_cyc_conj (t : X.F) {c a : X.F} (ha : a ∈ Cyc c) : t * a * t⁻¹ ∈ Cyc (t * c * t⁻¹) := by
  have hcl : IsClosed (((Cyc (t * c * t⁻¹)).comap (MulAut.conj t).toMonoidHom : Subgroup X.F) : Set X.F) := by
    have k : IsClosed ((Cyc (t * c * t⁻¹) : Subgroup X.F) : Set X.F) := Subgroup.isClosed_topologicalClosure _
    exact k.preimage (f := fun v : X.F => t * v * t⁻¹) (by fun_prop)
  have hle : Cyc c ≤ (Cyc (t * c * t⁻¹)).comap (MulAut.conj t).toMonoidHom :=
    Subgroup.topologicalClosure_minimal _
      (Subgroup.zpowers_le.2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))) hcl
  exact hle ha

theorem exists_cusp_mem_cyc_conj_of_mv_self (O : Place (Qb p) T.KK) :
    ∃ (c : Fin X.n) (t : X.F), ∀ d, T.MapsPlaceTo₃ d O O → d ∈ Cyc (t * X.x c * t⁻¹) := by
  obtain ⟨c, t, h⟩ := T.cusp O
  refine ⟨c, t, fun d hd => ?_⟩
  have hE : SemidirectProduct.inl d ∈ T.E := hd.1
  refine h ⟨_, hE⟩ rfl fun z => ?_
  have := hd.2 z
  rwa [Pre0.a, dif_pos hE] at this

end
end AbsoluteGrothendieck.CrossedProductTowers.E3
