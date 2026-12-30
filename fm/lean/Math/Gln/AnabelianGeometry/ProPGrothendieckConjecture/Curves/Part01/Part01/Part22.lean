import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part24
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.Splitting.OpenComplement

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
open scoped Classical
section
variable {Q X A : Type} [Group Q] [MulAction Q X] [CommGroup A]
def M2c (F : Q → X → A) : Prop := ∀ g h x, F (g * h) x = F g x * F h (g⁻¹ • x)
variable {F G : Q → X → A} (f : M2c F)
include f
theorem m2_c1 (x) : F 1 x = 1 := by simpa using f 1 1 x
theorem m2_ci (g x) : F g⁻¹ x * F g (g • x) = 1 := by simpa [m2_c1 f] using (f g⁻¹ g x).symm
theorem cocycle_conj_eq_smul {g d : Q} {x : X} (h : d⁻¹ • g • x = g • x) : F (g⁻¹ * d * g) x = F d (g • x) := by
  rw [mul_assoc, f, f, inv_inv, h, mul_left_comm, m2_ci f, mul_one]
theorem cocycle_pow_eq_one {c : Q} (h : F c = 1) (n : ℕ) (x) : F (c ^ n) x = 1 := by
  induction n with
  | zero => rw [pow_zero, m2_c1 f]
  | succ n i => rw [pow_succ, f, i, h, one_mul, Pi.one_apply]
end
variable {p : ℕ} [Fact p.Prime] {Y : Su p} {r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q)
theorem m2_rel {D : Type} [Group D] (u v : Fin 1 → D) (w : Fin (r + 1) → D) : CuspidalExtension.rel u v w = 1 ↔ w 0 = (u 0 * v 0 * (u 0)⁻¹ * (v 0)⁻¹)⁻¹ * (List.ofFn fun i : Fin r => w i.succ).prod⁻¹ := by
  rw [CuspidalExtension.rel, List.ofFn_succ (f := w), List.prod_cons, List.ofFn_succ, List.ofFn_zero, List.prod_singleton, mul_eq_one_iff_inv_eq, eq_mul_inv_iff_mul_eq, eq_comm]
theorem m2_cs {D : Type} [Group D] (u v : D) (w : Fin r → D) : CuspidalExtension.rel (fun _ : Fin 1 => u) (fun _ => v) (Fin.cons ((u * v * u⁻¹ * v⁻¹)⁻¹ * (List.ofFn w).prod⁻¹) w : Fin (r + 1) → D) = 1 := (m2_rel _ _ _).2 rfl
theorem m2_top (H : Subgroup Y.Q) (c : IsClosed (H : Set Y.Q)) (a : S.a 0 ∈ H) (b : S.b 0 ∈ H) (h : ∀ i : Fin r, S.c i.succ (ofAdd 1) ∈ H) (x) : x ∈ H := by
  have : Pf Y.Q := {}
  refine closure_minimal ((Subgroup.closure_le H).2 ?_) c (S.dense x)
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact Subsingleton.elim 0 i ▸ a
  · exact Subsingleton.elim 0 i ▸ b
  refine Fin.cases ?_ h i
  show S.c 0 (ofAdd 1) ∈ H
  rw [(m2_rel _ _ _).1 S.one]
  exact mul_mem (inv_mem (mul_mem (mul_mem (mul_mem a b) (inv_mem a)) (inv_mem b))) (inv_mem (list_prod_mem (List.forall_mem_ofFn_iff.2 h)))
theorem m2_ext {X : Type} [MulAction Y.Q X] {F G : Y.Q → X → Multiplicative ℤ_[p]} (f : M2c F) (g : M2c G) (c : Continuous F) (c' : Continuous G) (a : F (S.a 0) = G (S.a 0)) (b : F (S.b 0) = G (S.b 0))
    (h : ∀ i : Fin r, F (S.c i.succ (ofAdd 1)) = G (S.c i.succ (ofAdd 1))) (x) : F x = G x :=
  m2_top S { carrier := {x | F x = G x}, one_mem' := funext fun x => (m2_c1 f x).trans (m2_c1 g x).symm
             mul_mem' := fun {u v} (a : F u = G u) (b : F v = G v) => funext fun x => by rw [f, g, a, b]
             inv_mem' := fun {u} (a : F u = G u) => funext fun x => mul_right_cancel ((m2_ci f u x).trans (a ▸ (m2_ci g u x).symm)) } (isClosed_eq c c') a b h x
theorem m2_sh {X : Type} [MulAction Y.Q X] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul Y.Q X] (α β : X → Multiplicative ℤ_[p]) :
    ∃ F : Y.Q → X → Multiplicative ℤ_[p], M2c F ∧ Continuous F ∧ F (S.a 0) = α ∧ F (S.b 0) = β ∧ ∀ i : Fin r, F (S.c i.succ (ofAdd 1)) = 1 := by
  have : Pf Y.Q := {}
  have := (padicPowersInProPGroups_holds p).1
  have : Pf (X → Multiplicative ℤ_[p]) := {}
  let D := (X → Multiplicative ℤ_[p]) ⋊[mulAutArrow] Y.Q
  let q : D ≃ _ × _ := SemidirectProduct.equivProd
  let _ := q.topologicalSpace
  have c1 : Continuous fun e : D => e.left := q.homeomorph.continuous.fst
  have c2 : Continuous fun e : D => e.right := q.homeomorph.continuous.snd
  have c : Continuous fun z : Y.Q × (X → Multiplicative ℤ_[p]) => mulAutArrow z.1 z.2 := continuous_pi fun x =>
    (continuous_prod_of_discrete_right.2 fun y => continuous_apply y : Continuous fun w : (X → Multiplicative ℤ_[p]) × X => w.1 w.2).comp (continuous_snd.prodMk (continuous_fst.inv.smul continuous_const))
  have : Pf D :=
    { continuous_mul := continuous_induced_rng.2 ((c1.fst'.mul (c.comp (c2.fst'.prodMk c1.snd'))).prodMk (c2.fst'.mul c2.snd'))
      continuous_inv := continuous_induced_rng.2 ((c.comp (c2.inv.prodMk c1.inv)).prodMk c2.inv)
      toCompactSpace := q.homeomorph.symm.compactSpace
      toTotallyDisconnectedSpace := q.homeomorph.symm.totallyDisconnectedSpace }
  have pp : CuspidalExtension.IsProPGroup₃ p (X → Multiplicative ℤ_[p]) := Pp_of_pow_prime_pow_mem_nhds fun x O o => by
    have : Tendsto (fun k : ℕ => x ^ p ^ k) atTop (nhds 1) := tendsto_pi_nhds.2 fun i => by
      have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p])).2 dvd_rfl)).mul_const (x i).toAdd
      rw [zero_mul] at this
      exact ((continuous_ofAdd.tendsto _).comp this).congr fun k => toAdd.injective (by simp)
    exact (this.eventually o).exists
  obtain ⟨s, ⟨s1, s2, s3⟩, -⟩ := surfaceUniversalProperty_holds p 1 (r + 1) Y.Q S D (MarkedExtensions₂.proP_of_extension_of_proP ⟨SemidirectProduct.inl, continuous_induced_rng.2 (Continuous.prodMk_left _)⟩ ⟨SemidirectProduct.rightHom, c2⟩ S.pro pp
    SemidirectProduct.rightHom_surjective fun y => (SetLike.ext_iff.1 SemidirectProduct.range_inl_eq_ker_rightHom y).symm) (fun _ => ⟨α, S.a 0⟩) (fun _ => ⟨β, S.b 0⟩)
    _ (m2_cs _ _ fun i => ⟨1, S.c i.succ (ofAdd 1)⟩)
  have ts : ∀ x, (s x).right = x := m2_top S ((SemidirectProduct.rightHom.comp s.toMonoidHom).eqLocus (.id _)) (isClosed_eq (c2.comp s.continuous) continuous_id)
    (congrArg SemidirectProduct.right (s1 0)) (congrArg SemidirectProduct.right (s2 0)) fun i => congrArg SemidirectProduct.right (s3 i.succ)
  refine ⟨fun x => (s x).left, fun g h x => ?_, c1.comp s.continuous, congrArg SemidirectProduct.left (s1 0), congrArg SemidirectProduct.left (s2 0), fun i => congrArg SemidirectProduct.left (s3 i.succ)⟩
  simp only [map_mul]
  exact congrArg (fun k => (s g).left x * (s h).left (k⁻¹ • x)) (ts g)
theorem exists_norm_of_class_trivial_on_marks (O U : OpenSubgroup Y.Q) (le : O.toSubgroup ≤ U.toSubgroup) (l : U.toSubgroup →* Multiplicative ℤ_[p]) (c : Continuous l) (h : ∀ (i : Fin r) q, ∃ m : cu S i.succ q ∈ U.toSubgroup, l ⟨_, m⟩ = 1) :
    ∃ e : O.toSubgroup →* Multiplicative ℤ_[p], Continuous e ∧ (∀ (i : Fin r) q (n : ℕ) (d : O.toSubgroup), d = cu S i.succ q ^ n → e d = 1) ∧ ∀ (n : ℕ) (g : ℕ → Y.Q), (∀ j, g j ∈ U.toSubgroup) →
      (∀ i < n, ∀ j < n, (g i)⁻¹ * g j ∈ O.toSubgroup → i = j) → (∀ u ∈ U.toSubgroup, ∃ j < n, (g j)⁻¹ * u ∈ O.toSubgroup) → ∀ (d : U.toSubgroup) (d' : ℕ → O.toSubgroup), (∀ j, d' j = (g j)⁻¹ * d * g j) →
        l d = ∏ j ∈ Finset.range n, e (d' j) := by
  have : DiscreteTopology (Y.Q ⧸ O.toSubgroup) := QuotientGroup.discreteTopology O.isOpen
  have : DiscreteTopology (Y.Q ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
  have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen
  have := Fintype.ofFinite (Y.Q ⧸ O.toSubgroup)
  have fx : ∀ (V : Subgroup Y.Q) (g d : Y.Q), g⁻¹ * d * g ∈ V → d⁻¹ • (g : Y.Q ⧸ V) = g := fun V g d m => QuotientGroup.eq.2 (by simpa using m)
  let π := Subgroup.quotientMapOfLE le
  have πe : ∀ (g : Y.Q) x, π (g • x) = g • π x := fun g => QuotientGroup.mk_surjective.forall.2 fun _ => rfl
  have k : ∀ (g : Y.Q) (y : Y.Q ⧸ U.toSubgroup), y.out⁻¹ * g * (g⁻¹ • y).out ∈ U.toSubgroup := fun g y => by
    rw [mul_assoc, ← QuotientGroup.eq, ← smul_eq_mul, MulAction.Quotient.coe_smul_out, smul_inv_smul, QuotientGroup.out_eq']
  let G : Y.Q → Y.Q ⧸ U.toSubgroup → Multiplicative ℤ_[p] := fun g y => l ⟨_, k g y⟩
  let P : (Y.Q ⧸ O.toSubgroup → Multiplicative ℤ_[p]) → Y.Q ⧸ U.toSubgroup → Multiplicative ℤ_[p] := fun a y => ∏ x with π x = y, a x
  have sj : ∀ b, ∃ a, P a = b := fun b => ⟨fun x => if x = (π x).out then b (π x) else 1, funext fun y => by
    have e : π y.out = y := y.out_eq'
    refine (Finset.prod_eq_single (y.out : Y.Q ⧸ O.toSubgroup) (fun x m n => if_neg ?_) fun n => (n (by simpa using e)).elim).trans (by simp only [e, if_true])
    rwa [(Finset.mem_filter.1 m).2]⟩
  obtain ⟨α, a⟩ := sj (G (S.a 0))
  obtain ⟨β, b⟩ := sj (G (S.b 0))
  obtain ⟨F, f, fc, rfl, rfl, f3⟩ := m2_sh S α β
  have key := m2_ext S (F := fun g => P (F g)) (G := G) (fun g h y => by
      simp only [P, f g h, Finset.prod_mul_distrib]
      exact congrArg _ (Finset.prod_equiv (MulAction.toPerm g⁻¹) (fun x => by simp [πe]) fun _ _ => rfl))
    (fun g h y => (congrArg l (Subtype.ext (by simp [mul_smul, mul_assoc]))).trans (l.map_mul _ _))
    (continuous_pi fun y => continuous_finsetProd _ fun x _ => (continuous_apply x).comp fc)
    (continuous_pi fun y => c.comp (Continuous.subtype_mk ((continuous_const_mul _).mul ((continuous_of_discreteTopology (f := fun y : Y.Q ⧸ U.toSubgroup => y.out)).comp (f := fun g : Y.Q => g⁻¹ • y) (continuous_inv.smul continuous_const))) _)) a b
    fun i => funext fun y => by
      obtain ⟨m, e⟩ := h i y.out⁻¹
      have := fx _ y.out _ (by simpa only [cu, inv_inv] using m)
      rw [QuotientGroup.out_eq'] at this
      simp only [P, f3, Pi.one_apply, Finset.prod_const_one]
      exact e.symm.trans (congrArg l (Subtype.ext (by simp only [cu, inv_inv, this])))
  have cj : ∀ g d : Y.Q, g⁻¹ * d * g ∈ O.toSubgroup → F (g⁻¹ * d * g) (1 : Y.Q) = F d g := fun g d m => by
    have e : g • ((1 : Y.Q) : Y.Q ⧸ O.toSubgroup) = g := congrArg QuotientGroup.mk (mul_one g)
    rw [cocycle_conj_eq_smul f (by rw [e]; exact fx _ _ _ m), e]
  refine ⟨.mk' (fun d => F d (1 : Y.Q)) fun u v => (f _ _ _).trans (by rw [fx _ 1 u (by simp)]), ((continuous_apply _).comp fc).comp continuous_subtype_val, fun i q n d e => ?_, fun n g g1 g2 g3 d d' e => ?_⟩
  · rw [cu, conj_pow, ← inv_inv q, inv_inv q⁻¹] at e
    show F d _ = 1
    rw [e, cj _ _ (e ▸ d.2), cocycle_pow_eq_one f (f3 i)]
  have o : ((1 : Y.Q) : Y.Q ⧸ U.toSubgroup).out ∈ U.toSubgroup := by simpa using QuotientGroup.eq.1 (QuotientGroup.out_eq' ((1 : Y.Q) : Y.Q ⧸ U.toSubgroup)).symm
  have : G d (1 : Y.Q) = l d := (congrArg l (Subtype.ext (show _ = ((⟨_, o⟩⁻¹ * d * ⟨_, o⟩ : U.toSubgroup) : Y.Q) from congrArg (fun y : Y.Q ⧸ U.toSubgroup => _ * y.out) (fx _ 1 d (by simp))))).trans (by simp)
  rw [← this, ← key]
  refine (Finset.prod_nbij (fun j => (g j : Y.Q ⧸ O.toSubgroup)) (fun j _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, (QuotientGroup.eq (s := U.toSubgroup) (a := g j) (b := 1)).2 (by simpa using g1 j)⟩)
    (fun i a j b q => g2 i (Finset.mem_range.1 a) j (Finset.mem_range.1 b) (QuotientGroup.eq.1 q)) (QuotientGroup.mk_surjective.forall.2 fun u m => ?_) fun j _ => ?_).symm
  · obtain ⟨j, a, b⟩ := g3 u (by simpa using (QuotientGroup.eq (s := U.toSubgroup) (a := u) (b := 1)).1 (Finset.mem_filter.1 m).2)
    exact ⟨j, Finset.mem_coe.2 (Finset.mem_range.2 a), QuotientGroup.eq.2 b⟩
  · show F (d' j) _ = _
    rw [e, cj _ _ (e j ▸ (d' j).2)]
theorem m2_kl (O : OpenSubgroup Y.Q) (e : O.toSubgroup →* Multiplicative ℤ_[p]) (c : Continuous e) (a : ℕ) (h : ∀ (i : Fin r) q, ∃ m : cu S i.succ q ^ p ^ a ∈ O.toSubgroup, e ⟨_, m⟩ = 1) : KillsSubgroup (MarkPowerSubgroup S a) e := by
  have : MarkPowerSubgroup S a ≤ e.ker.map O.toSubgroup.subtype := Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun z m => by
    obtain ⟨_, ⟨i, rfl⟩, o⟩ := Group.mem_conjugatesOfSet_iff.1 m
    obtain ⟨q, rfl⟩ := isConj_iff.1 o
    obtain ⟨n, k⟩ := h i q
    exact ⟨_, k, conj_pow⟩) (O.isClosed.isClosedMap_subtype_val _ (isClosed_eq c continuous_const))
  exact ⟨this.trans (Subgroup.map_subtype_le _), fun d m => (Subgroup.mem_map_iff_mem Subtype.val_injective).1 (this m)⟩
section
open IntermediateField ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)
theorem prod_range_mul_eq_prod_prod_add_mul₃ {M : Type} [CommMonoid M] (h : ℕ → M) (n m : ℕ) : ∏ j ∈ Finset.range (n * m), h j = ∏ j ∈ Finset.range n, ∏ i ∈ Finset.range m, h (j + n * i) := by
  induction m with
  | zero => simp
  | succ m i => rw [Nat.mul_succ, Finset.prod_range_add, i]; simp only [Finset.prod_range_succ, Finset.prod_mul_distrib, add_comm (n * m)]
variable (T : BranchedGaloisCover (Qb p) Y.Q)
def openStabilizerIn (U : OpenSubgroup Y.Q) (u : T.KK) : OpenSubgroup Y.Q := U ⊓ ⟨(MulAction.stabilizer _ u).comap T.af, T.lin.2 u⟩
variable {T} {U : OpenSubgroup Y.Q} {τ : Y.Q}
theorem mem_openStabilizerIn_iff {u d} : d ∈ (openStabilizerIn T U u).toSubgroup ↔ d ∈ U.toSubgroup ∧ T.af d u = u := Iff.rfl
theorem m2_lin (a) (c : Qb p) (b) : T.af a (c • b) = c • T.af a b := by rw [Algebra.smul_def, map_mul, T.lin.1, ← Algebra.smul_def]
theorem m2_ap (a b z) : T.af (a * b) z = T.af a (T.af b z) := by rw [map_mul, RingAut.mul_apply]
theorem act_pow_eq_pow_smul_of_eigenvector {u} {θ : Qb p} (h : T.af τ u = θ • u) (n : ℕ) : T.af (τ ^ n) u = θ ^ n • u := by
  induction n with
  | zero => simp
  | succ n o => rw [pow_succ, m2_ap, h, m2_lin, o, smul_smul, pow_succ']
theorem m2_eq {u a b} (c : a ∈ U.toSubgroup) (d : b ∈ U.toSubgroup) : a⁻¹ * b ∈ (openStabilizerIn T U u).toSubgroup ↔ T.af b u = T.af a u := by
  rw [mem_openStabilizerIn_iff, and_iff_right (mul_mem (inv_mem c) d), m2_ap, map_inv]
  exact (T.af a).symm_apply_eq
theorem m2_nr {u} {θ : Qb p} (h : ∀ d ∈ U.toSubgroup, ∃ j : ℕ, T.af d u = θ ^ j • u) {g d} (a : g ∈ U.toSubgroup) (b : d ∈ (openStabilizerIn T U u).toSubgroup) : g⁻¹ * d * g ∈ (openStabilizerIn T U u).toSubgroup := by
  obtain ⟨j, e⟩ := h g a
  rw [mul_assoc, m2_eq a (mul_mem b.1 a), m2_ap, e, m2_lin, (mem_openStabilizerIn_iff.1 b).2]
variable {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} (na : IsNonarchimedean v) (cv : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (tU : τ ∈ U.toSubgroup)
include na cv tU
theorem m2_up (a : ℕ) : ∀ (u : T.KK) (θ : Qb p), IsPrimitiveRoot θ (p ^ a) → u ≠ 0 → T.af τ u = θ • u → (∀ d ∈ U.toSubgroup, ∃ j : ℕ, T.af d u = θ ^ j • u) → CurveTowers.F.IsSmoothWithCoordinate v D (fx _ T.af U.toSubgroup) (u ^ p ^ a - 1) →
    CurveTowers.F.IsSmoothWithCoordinate v D (fx _ T.af (openStabilizerIn T U u).toSubgroup) (u - 1) ∧ ∀ f ∈ fx (Qb p) T.af (openStabilizerIn T U u).toSubgroup, ∀ N ψ, f ≠ 0 → N = ∏ j ∈ Finset.range (p ^ a), T.af (τ ^ j) f → ψ = D N / N / (p ^ a * (D u / u)) → v ψ = 1 →
      v ((D f / f / (D u / u)) ^ p ^ a - ψ) < 1 := by
  have pp : p.Prime := Fact.out
  induction a with
  | zero =>
    intro u θ z _ _ h sm
    have : (openStabilizerIn T U u).toSubgroup = U.toSubgroup := inf_eq_left.2 fun d m => (h d m).elim fun j e => show T.af d u = u by rw [e, ← pow_one θ, show θ ^ 1 = 1 from z.pow_eq_one, one_pow, one_smul]
    rw [this]
    exact ⟨by simpa using sm, by rintro f - _ _ - rfl rfl -; simp⟩
  | succ a ih =>
    intro u θ z u0 t h sm
    have h' : ∀ {d} {j : ℕ}, T.af d u = θ ^ j • u → T.af d (u ^ p) = (θ ^ p) ^ j • u ^ p := fun e => by rw [map_pow, e, smul_pow, pow_right_comm]
    have z' := z.pow (pow_pos pp.pos _) (pow_succ' p a)
    have z1 := z.pow (pow_pos pp.pos _) (pow_succ p a)
    obtain ⟨s1, s2⟩ := ih (u ^ p) (θ ^ p) z' (pow_ne_zero _ u0) (by rw [map_pow, t, smul_pow]) (fun d m => (h d m).imp fun _ => h') (by rwa [← pow_mul, ← pow_succ'])
    have tp : (τ ^ p ^ a) ^ p ∈ (openStabilizerIn T U u).toSubgroup := mem_openStabilizerIn_iff.2 ⟨pow_mem (pow_mem tU _) _, by rw [← pow_mul, act_pow_eq_pow_smul_of_eigenvector t, ← pow_succ, z.pow_eq_one, one_smul]⟩
    have e : (openStabilizerIn T U (u ^ p)).toSubgroup = Subgroup.zpowers (τ ^ p ^ a) ⊔ (openStabilizerIn T U u).toSubgroup := by
      refine le_antisymm (fun d m => ?_) (sup_le (Subgroup.zpowers_le.2 (mem_openStabilizerIn_iff.2 ⟨pow_mem tU _, by rw [h' (act_pow_eq_pow_smul_of_eigenvector t _), z'.pow_eq_one, one_smul]⟩)) fun d m => mem_openStabilizerIn_iff.2 ⟨m.1, by rw [map_pow, (mem_openStabilizerIn_iff.1 m).2]⟩)
      obtain ⟨j, o⟩ := h d m.1
      obtain ⟨i, rfl⟩ := z'.dvd_of_pow_eq_one j (smul_left_injective _ (pow_ne_zero p u0) ((h' o).symm.trans ((mem_openStabilizerIn_iff.1 m).2.trans (one_smul _ _).symm)))
      rw [← mul_inv_cancel_left ((τ ^ p ^ a) ^ i) d]
      exact Subgroup.mul_mem_sup (Subgroup.npow_mem_zpowers _ _) ((m2_eq (pow_mem (pow_mem tU _) _) m.1).2 (by rw [o, ← pow_mul, act_pow_eq_pow_smul_of_eigenvector t]))
    have ad := adjoin_eigenvector_eq_fixedField T (openStabilizerIn T U u).isOpen (Subgroup.mem_normalizer_iff''.2 fun d => ⟨m2_nr h (pow_mem tU _), fun m => by simpa [mul_assoc] using m2_nr h (inv_mem (pow_mem tU (p ^ a))) m⟩) tp z1
      ((tower_mem_fixedField_iff T _ _).2 fun _ m => (mem_openStabilizerIn_iff.1 m).2) u0 (act_pow_eq_pow_smul_of_eigenvector t _)
    rw [e] at s1 s2
    let σ : T.KK ≃ₐ[fx (Qb p) T.af (Subgroup.zpowers (τ ^ p ^ a) ⊔ (openStabilizerIn T U u).toSubgroup)] T.KK := AlgEquiv.ofRingEquiv (f := T.af (τ ^ p ^ a)) fun m => (tower_mem_fixedField_iff T _ _).1 m.2 _ (Subgroup.mem_sup_left (Subgroup.mem_zpowers _))
    have sn : ∀ (n : ℕ) b, (σ ^ n) b = T.af ((τ ^ p ^ a) ^ n) b := fun n => by
      induction n with
      | zero => simp
      | succ n o => exact fun b => by rw [pow_succ, pow_succ (τ ^ p ^ a), m2_ap, AlgEquiv.mul_apply, o]; rfl
    have n1 := (g2_nz z1).1
    have sp : IsRadicialStep v D _ _ 1 (u ^ p - 1) u (u - 1) σ := ⟨z1, by rwa [norm_one], norm_one.le, s1, by simp, by simp, act_pow_eq_pow_smul_of_eigenvector t _⟩
    refine ⟨(st_of s0_holds p _ v D _ Y.odd na cv _ _ _ _ _ σ _ _ sp ad.symm rfl).1, fun f m N ψ f0 hN hψ v1 => ?_⟩
    obtain ⟨n, hn⟩ : ∃ n, n = ∏ i ∈ Finset.range p, T.af ((τ ^ p ^ a) ^ i) f := ⟨_, rfl⟩
    have fm := (tower_mem_fixedField_iff T _ _).1 m
    have q := s2 n ((tower_mem_fixedField_iff T _ _).2 fun d o => (sup_le (Subgroup.zpowers_le.2 ?_) fun d o => ?_ : _ ≤ (MulAction.stabilizer (RingAut T.KK) n).comap T.af) o) N ψ
      (hn ▸ Finset.prod_ne_zero_iff.2 fun _ _ => (map_ne_zero _).2 f0) (by simp only [hN, hn, pow_succ p, prod_range_mul_eq_prod_prod_add_mul₃, map_prod, pow_add τ, pow_mul τ, m2_ap]) (by rw [hψ, g2_dp D u0, pow_succ, mul_assoc]) v1
    · rw [g2_dp D u0, ← mul_div_assoc] at q
      have q1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) (pow_ne_zero a pp.ne_zero)).1 ((map_pow v _ _).symm.trans (g2_one na q v1))
      have q2 := CurveTowers.F.meanOfTwoLeadingTerms_of s0_holds (kummerNormalForm_of s0_holds) (st_of s0_holds) p _ v D _ Y.odd na cv _ _ _ _ _ σ sp (by rwa [norm_one, one_pow]) f (ad.ge m) n (by simp only [sn, hn])
        (by rw [map_div₀] at q1; exact eq_of_div_eq_one q1)
      have := g2_ad na (abv_pow_sub_pow_lt_one na (g2_one na q2 q1).le q1.le q2 (p ^ a)) q
      rwa [sub_add_sub_cancel, ← pow_mul, ← pow_succ'] at this
    · have := (Finset.prod_range_succ' (fun i => T.af ((τ ^ p ^ a) ^ i) f) p).symm.trans (Finset.prod_range_succ _ p)
      rw [fm _ tp, fm _ (by rw [pow_zero]; exact one_mem _), mul_left_inj' f0, ← hn] at this
      refine Eq.trans ?_ this
      simp only [hn, pow_succ', m2_ap]
      exact map_prod (T.af _) _ _
    · show T.af d n = n
      rw [hn, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      conv_rhs => rw [← fm _ (m2_nr h (pow_mem (pow_mem tU (p ^ a)) i) o), ← m2_ap, ← mul_assoc, mul_inv_cancel_left, m2_ap]
end
open ProPGrothendieck.CurveTowers.F AbsoluteGrothendieck.L0 in
theorem m2_of (ls : P.LayersAreSmooth) (ku : P.OrdinaryKummerFormExists) (_ : P.OrdinaryDiscs) (_ : P.A0) (_ : P.A1) (_ : P.A3) (_ : P.A4) (_ : P.D1) (_ : B0) (_ : ClassesWithTwoPoles) (bf : MarkedFrameLemma) (_ : P.D2) : M2 := by
  intro p _ Y T v D x fl na cv xm dx ζ r S z mk t U m m' R R' a rt tk ⟨iU, l₀, ⟨y, ky, hm⟩, ld, _⟩ ⟨_, l', ⟨y', ky', hm'⟩, ld', cl⟩ r0
  obtain ⟨oy, ci, -⟩ := bf p Y T v D x fl na cv xm dx ζ r S z mk
  have pp : p.Prime := Fact.out
  have vp := g2_v1 cv (z 1).1
  have ht : ∀ d, t d = 1 ↔ ∀ a, v a ≤ 1 → v (T.af d a - a) < 1 := Set.ext_iff.1 tk
  rw [← mk.1] at rt
  have rd := lead_comp_inclusion ls ku p Y T v D ζ t x na cv z rt oy.2.1 ht oy.1.1 dx U
  have sb := gh_sub ls ku p Y T v D ζ t x na cv z rt oy.2.1 ht oy.1.1 dx U
  replace ku := ku p Y T v D ζ t x na cv z rt oy.2.1 ht oy.1.1 dx
  replace ls := (ls p Y T v D ζ t x na cv z rt oy.2.1 ht oy.1.1 dx).2
  have sx := (oy.2.2.1 U iU).1
  have fU : ∀ {e : U.toSubgroup →* Multiplicative ℤ_[p]} {k y}, Km T ζ e k y → y ^ p ^ k ∈ fx (Qb p) T.af U.toSubgroup := fun k => (tower_mem_fixedField_iff T _ _).2 fun d m => (g2_kf z (isKummerRoot_pow z k _) ⟨d, m⟩).2 (by simp)
  have le : ∀ {e : U.toSubgroup →* Multiplicative ℤ_[p]} {y}, Km T ζ e 1 y → v (p * D y / y) ≤ 1 := fun k => by simpa [dx, g2_dp D k.1, mul_div_assoc, -Derivation.leibniz_pow, -map_div₀, -map_mul] using abv_mul_logDeriv_le_abv_mul_deriv sx (fU k) 1
  have m1 : v m ≤ 1 := hm ▸ le ky
  have m2 : v m' ≤ 1 := hm' ▸ le ky'
  have kl : ∀ (i : Fin r) q, ∃ n : cu S i.succ q ∈ U.toSubgroup, l' ⟨_, n⟩ = 1 := fun i q => ⟨iU (ci _ _), (cl _ q _ rfl).2 fun o => i.succ_ne_zero (r0 _ _ o)⟩
  obtain rfl | ⟨b, rfl⟩ := a.eq_zero_or_eq_succ_pred.imp_right fun o => (⟨_, o⟩ : ∃ b, a = b + 1)
  · exact ⟨m', ⟨m2, U, l', inf_le_right, m2_kl S U l' ld'.1 0 (by simpa using kl), ld'⟩, by simp⟩
  have P1 : 1 < p ^ (b + 1) := Nat.one_lt_pow b.succ_ne_zero pp.one_lt
  by_cases s : v (m ^ (p ^ (b + 1) - 1) * m') < 1
  · exact ⟨0, ⟨by simp, U, 1, inf_le_right, m2_kl S U 1 continuous_const _ fun i q => ⟨pow_mem (kl i q).1 _, rfl⟩, ((ku U 1 x 0 continuous_const sx).2 1).2 (fun _ _ => rfl) one_pos⟩,
      by rwa [zero_pow (by omega), zero_sub, v.map_neg]⟩
  replace m2 : v m' = 1 := m2.eq_or_lt.resolve_right fun o => s (abv_mul_lt_one_of_le_one_of_lt_one (g2_p1 m1 _) o)
  replace m1 : v m = 1 := m1.eq_or_lt.resolve_right fun o => s (by rw [map_mul, m2, mul_one, map_pow]; exact pow_lt_one₀ (v.nonneg _) o (by omega))
  obtain ⟨l, l1, l2⟩ : ∃ l : U.toSubgroup →* Multiplicative ℤ_[p], (∀ d : U.toSubgroup, d.1 ∈ t.range → l d = 1) ∧ IsLeadApproximation T v D ζ l m 1 := by
    let f := l₀.comp ((t.comp U.toSubgroup.subtype).codRestrict U.toSubgroup fun d => by
      simpa using U.toSubgroup.mul_mem d.2 (iU ((ht (d.1⁻¹ * t d)).1 (by rw [map_mul, map_inv, rt.2.1, inv_mul_cancel]))))
    have c : Continuous f := ld.1.comp ((rt.1.comp continuous_subtype_val).subtype_mk _)
    refine ⟨l₀ / f, fun d ⟨a, b⟩ => div_eq_one.2 (congrArg l₀ (Subtype.ext (show d.1 = t d.1 by rw [← b, rt.2.1]))), ?_⟩
    simpa using sb l₀ f m 0 ld (((ku U f x 0 c sx).2 1).2 (fun d a => (congrArg l₀ (Subtype.ext a)).trans l₀.map_one) one_pos)
  obtain ⟨u, k, u1⟩ : ∃ u, Km T ζ l (b + 1) u ∧ v u = 1 := by
    obtain ⟨u, k⟩ := (ku U l x (b + 1) l2.1 sx).1
    obtain ⟨s, o⟩ := (ls (openStabilizerIn T U u)).1
    obtain ⟨c, e⟩ := C.exists_val_smul_eq_one cv o ((tower_mem_fixedField_iff T _ _).2 fun _ m => (mem_openStabilizerIn_iff.1 m).2) k.1
    exact ⟨c • u, ⟨fun o => by simp [o] at e, fun d => by rw [m2_lin, k.2, smul_comm]⟩, e⟩
  have r1 := (rd U le_rfl l m l2).1 x _ u sx (by rw [dx, mul_one, pow_succ]; exact abv_mul_lt_one_of_le_one_of_lt_one (g2_p1 vp.le _) vp) k
  rw [mul_div_assoc] at r1
  have a1 := g2_one na r1 m1
  obtain ⟨d, hd⟩ : ∃ d, ¬ (p : ℤ_[p]) ^ 1 ∣ (l d).toAdd := not_forall.1 fun a => by
    have := abv_mul_logDeriv_le_abv_mul_deriv sx ((tower_mem_fixedField_iff T _ _).2 fun d m => (g2_kf z (isKummerRoot_pow z k (p ^ b)) ⟨d, m⟩).2 (add_comm 1 b ▸ (pow_add_dvd_toAdd_pow_prime_pow_iff l 1 b _).2 (a _))) p
    rw [g2_dp D k.1, ← mul_assoc, Nat.cast_pow, ← pow_succ', a1, dx, mul_one] at this
    exact this.not_gt vp
  rw [pow_one, ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, IsLocalRing.notMem_maximalIdeal] at hd
  obtain ⟨c, hc⟩ := hd.exists_left_inv
  obtain ⟨τ, tU, tu⟩ : ∃ τ ∈ U.toSubgroup, T.af τ u = ζ (b + 1) • u := ⟨_, (d ^ c.appr (b + 1)).2, (k.2 _).trans (by
    rw [g2_ap (z _).1.1 (a := 1), pow_one]
    rw [map_pow, toAdd_pow, nsmul_eq_mul, Nat.cast_one, ← hc, ← sub_mul]
    exact (dvd_sub_comm.1 (g2_as c _)).mul_right _)⟩
  have h : ∀ d ∈ U.toSubgroup, ∃ j : ℕ, T.af d u = ζ (b + 1) ^ j • u := fun d m => ⟨_, k.2 ⟨d, m⟩⟩
  have s0 := ((s0_holds p _ v D _ Y.odd na cv x sx).2 _ (sub_mem (fU k) (one_mem _))).2
  obtain ⟨s1, s2⟩ := m2_up na cv tU _ u _ (z _).1 k.1 tu h (s0.2 ((s0.1 (by simpa [u1, ← sub_eq_add_neg] using na (u ^ p ^ (b + 1)) (-1))).2 (by
    rw [← Nat.cast_pow, ← g2_dp D k.1, map_div₀, map_pow v, u1, one_pow, div_one] at a1
    rw [map_sub, D.map_one_eq_zero, sub_zero, a1, dx, map_one])))
  have lO : (openStabilizerIn T U u).toSubgroup ≤ U.toSubgroup := fun _ m => m.1
  obtain ⟨e, ec, e1, e2⟩ := exists_norm_of_class_trivial_on_marks S (openStabilizerIn T U u) U lO l' ld'.1 kl
  replace e2 := e2 (p ^ (b + 1)) (τ ^ ·) (pow_mem tU) (fun i a j c o => (z _).1.pow_inj a c (smul_left_injective _ k.1 ((act_pow_eq_pow_smul_of_eigenvector tu i).symm.trans (((m2_eq (pow_mem tU _) (pow_mem tU _)).1 o).symm.trans (act_pow_eq_pow_smul_of_eigenvector tu j)))))
    fun d m => ⟨_, PadicInt.appr_lt _ _, (m2_eq (pow_mem tU _) m).2 ((k.2 ⟨d, m⟩).trans (act_pow_eq_pow_smul_of_eigenvector tu _).symm)⟩
  obtain ⟨M, M1⟩ := (g2_ev vp (D (u - 1))).exists
  obtain ⟨w, kw⟩ := (ku _ e _ M ec s1).1
  obtain ⟨W, hW⟩ : ∃ W, W = ∏ j ∈ Finset.range (p ^ (b + 1)), T.af (τ ^ j) w := ⟨_, rfl⟩
  have kW : Km T ζ (l'.comp (Subgroup.inclusion lO)) M W := ⟨hW ▸ Finset.prod_ne_zero_iff.2 fun _ _ => (map_ne_zero _).2 kw.1, fun d => by
    show _ = g2c (z M).1.1 (l' (Subgroup.inclusion lO d)) • W
    rw [e2 _ (fun j => ⟨_, m2_nr h (pow_mem tU j) d.2⟩) fun _ => rfl, hW, map_prod, map_prod, ← Finset.prod_smul]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← m2_lin]
    refine Eq.trans ?_ (congrArg _ (kw.2 _))
    rw [← m2_ap, ← m2_ap, ← mul_assoc, mul_inv_cancel_left]⟩
  have r2 := (rd _ lO l' m' ld').1 _ M W s1 M1 kW
  rw [mul_div_assoc, ← Nat.cast_pow, ← g2_dp D kW.1] at r2
  have a2 := g2_one na r2 m2
  have q := s2 (w ^ p ^ M) ((tower_mem_fixedField_iff T _ _).2 fun d m => (g2_kf z (isKummerRoot_pow z kw _) ⟨d, m⟩).2 (by simp)) (W ^ p ^ M) _ (pow_ne_zero _ kw.1) (by simp only [hW, map_pow (T.af _), Finset.prod_pow]) rfl
    (by rw [map_div₀, a1, a2, div_one])
  have L := ((ku _ _ _ M (ec.pow _) s1).2 1).1 _ (isKummerRoot_pow z kw (p ^ (b + 1))) M1
  have p0 : (p : T.KK) ^ (b + 1) ≠ 0 := fun o => by simp [o] at a1
  rw [← mul_div_mul_left _ (D u / u) p0, g2_dp D kw.1, Nat.cast_pow, mul_left_comm] at q
  rw [mul_div_assoc, g2_dp D kw.1, Nat.cast_pow] at L
  generalize (p : T.KK) ^ M * (p ^ (b + 1) * (D w / w)) = μ at q L
  generalize (p : T.KK) ^ (b + 1) * (D u / u) = α at q r1 a1
  generalize D (W ^ p ^ M) / W ^ p ^ M = β at q r2 a2
  have α0 : α ≠ 0 := fun o => by simp [o] at a1
  have fin : v (μ ^ p ^ (b + 1) - m ^ (p ^ (b + 1) - 1) * m') < 1 := by
    generalize p ^ (b + 1) = n at q P1
    convert g2_ad na (abv_mul_lt_one_of_le_one_of_lt_one (g2_p1 a1.le n) q) (g2_ad na (abv_mul_lt_one_of_le_one_of_lt_one a2.le (abv_pow_sub_pow_lt_one na a1.le m1.le r1 (n - 1))) (abv_mul_lt_one_of_le_one_of_lt_one (g2_p1 m1.le (n - 1)) r2)) using 2
    rw [div_pow, ← pow_sub_one_mul (show n ≠ 0 by omega) α]
    field_simp
    ring
  refine ⟨μ, ⟨((pow_eq_one_iff_of_nonneg (v.nonneg _) (by omega)).1 ((map_pow v μ _).symm.trans (g2_one na fin (by simp [m1, m2])))).le, openStabilizerIn T U u, _,
    fun d m => mem_openStabilizerIn_iff.2 ⟨m.2, (g2_kf z k ⟨d, m.2⟩).2 (by simp [l1 ⟨d, m.2⟩ m.1])⟩, m2_kl S _ _ (ec.pow _) _ fun i q => ⟨mem_openStabilizerIn_iff.2 ⟨pow_mem (kl i q).1 _, (g2_kf z k (⟨_, (kl i q).1⟩ ^ p ^ (b + 1))).2 (by rw [map_pow]; simp)⟩, ?_⟩, L⟩, fin⟩
  rw [MonoidHom.pow_apply, e1 i q _ _ rfl, one_pow]
end ProPGrothendieck.CurveTowers.A.P
