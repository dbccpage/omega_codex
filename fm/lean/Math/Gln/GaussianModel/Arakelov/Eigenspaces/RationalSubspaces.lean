import Gln.GaussianModel.Arakelov.Eigenspaces.FrameExchange
import Gln.GaussianModel.Arakelov.Eigenspaces.LowCoefficientDigits
import Gln.GaussianModel.Arakelov.MatrixModules.ExternalProduct

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Eigen
open GaussianCohomology Matrix Filter Topology GaussianVarieties Setting Ground GaussianFoundations GaussianFoundations.Laurent
open RankTwoForms.Planes (Adm)
open Arakelov.Transfer (Link Ruler Generic Val pascal Allowed letter Letter)
open GaussianVarieties.Transfer (Term)
open Fintype (card)
open scoped Kronecker
variable [Ground] [Plain] {J Λ ν α : Type} [Fintype J] [Fintype Λ] [DecidableEq Λ] [Fintype ν] [DecidableEq ν] {S : Set Site} {h ε : ℝ} {U : Ruler}

theorem adm_map {x : τ → Qbar} (h : Adm x) (σ : Qbar →+* Qbar) : Adm (σ <| x ·) := admissible_iff_adm.1 ((admissible_iff_adm.2 h).map σ)

def twist (σ : Qbar →+* Qbar) : Action Ops (Adm (τ := τ)) := admissibleSiteAction.hom.comp ((Arakelov.Legs.mapRing fun _ => σ).restrict _ _ fun _ h => Arakelov.Legs.map_mem h _ (adm_map · σ))

theorem twist_mat {V W : τ → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] (σ l) (P : Place Λ V) (Q : Place Λ W) {f} (h : Entries Adm f) :
    (twist σ).mat l P Q f = admissibleSiteAction.mat l P Q (f · |>.map σ) := Matrix.ext fun p q =>
  ((twist σ).op_eq (Place.mat_mem P Q h p q)).trans ((admissibleSiteAction.op_eq _).symm.trans (congrArg _ (Place.mat_mapRing ..)))

theorem entries_map {V W : τ → Type} {f : ∀ i, Matrix (V i) (W i) Qbar} (h : Entries Adm f) (σ : Qbar →+* Qbar) : Entries Adm (f · |>.map σ) :=
  h.map₂ h (fun x _ => σ x) (fun h _ => adm_map h σ) fun _ p q => ⟨p, q, p, q, rfl⟩

theorem generic (σ l) {b} (ι : Link τ U b) : Generic (twist σ) l (ι.place Λ ν) (Subtype.val (p := Entries Adm)) := by
  have rank {V W : τ → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] (P : Place Λ V) (Q : Place Λ W) {f} (h : Entries Adm f) :
      Tendsto (fun i => ((f i).rank / τ.N i ^ card Λ : ℝ)) τ.𝒰 (𝓝 (mrank ((twist σ).mat l P Q f))) := by
    simpa only [twist_mat _ _ _ _ h, GaussianVarieties.Transfer.rank_map] using tendsto_rank l P Q (entries_map h σ)
  have one : (twist σ).mat l (ι.place Λ ν) (ι.place Λ ν) (fun _ => 1) = 1 := by simp [Action.mat, place_one]
  refine ⟨fun P Q _ h => (tendsto_nhds_unique (rank P Q h) ((Transfer.tendsto_share Q _).congr fun _ => by rw [GaussianVarieties.Transfer.rank_rows]; rfl)).le, one, Subtype.prop, fun A => ?_⟩
  classical
  obtain ⟨a, e⟩ := Transfer.mat_subst one Subtype.prop A
  simpa only [Transfer.frank, e, Transfer.Discrete.mrank_eq] using rank ((ι.place Λ ν).copies _) ((ι.place Λ ν).copies _) a

variable (J Λ U) in
structure Scene where
  {b : J → ℕ}
  link (j : J) : Link τ U (b j)
  z : J → Z
  scale : ∃ β > 0, ∀ j, b j = β * modulus (z j)
  legs : Λ ↪ Site
  plain : ¬U.free

variable (Λ ν U) in
abbrev Mats := ∀ u, Matrix (ν × (Λ → Fin (U.w u))) (ν × (Λ → Fin (U.w u))) Qbar

namespace Scene
variable (𝔖 : Scene J Λ U) {A B : Mats Λ ν U}

variable (ν) in
abbrev κ (j) := ν × (Λ → Fin (𝔖.b j))
variable (ν) in
abbrev M := ∀ j, Matrix (𝔖.κ ν j) (𝔖.κ ν j) Ops

def filter : Filter U := ⨆ j, map (𝔖.link j) τ.𝒰

theorem eventually {p : U → Prop} : (∀ᶠ u in 𝔖.filter, p u) ↔ ∀ j, ∀ᶠ i in τ.𝒰, p (𝔖.link j i) := eventually_iSup
theorem dvd {K : ℕ} (p : 0 < K) : ∀ᶠ u in 𝔖.filter, K ∣ U.w u := 𝔖.eventually.2 fun j => (Ground.dvd ⟨K, p⟩).mono fun i h => (𝔖.link j).eq i ▸ h.mul_left _

variable (ν) in
def adm : Subring (Mats Λ ν U) where
  carrier := {A | ∀ j, Entries Adm fun i => A (𝔖.link j i)}
  zero_mem' _ := .zero
  one_mem' _ := .one (Adm.const 1)
  neg_mem' h j := (h j).neg
  add_mem' h k j := (h j).add (k j)
  mul_mem' h k j := (h j).mul (k j) ((𝔖.link j).place Λ ν).poly Adm.mul

def act (A : Mats Λ ν U) : 𝔖.M ν := fun j => (twist (gal (𝔖.z j))).mat 𝔖.legs ((𝔖.link j).place Λ ν) ((𝔖.link j).place Λ ν) fun i => A (𝔖.link j i)

def hom : 𝔖.adm ν →+* 𝔖.M ν := .mk' ⟨⟨(𝔖.act ·), funext fun j => (generic _ _ (𝔖.link j)).one⟩, fun A B => funext fun j => by
    simp only [act, Pi.mul_apply]; exact (Action.mat_mul _ _ _ _ (A.2 j) (B.2 j)).symm⟩
  fun A B => funext fun j => Action.mat_add _ _ _ (A.2 j) (B.2 j)

theorem jet_mem (m : Λ × Qbar × ℝ) : (fun _ => 1 ⊗ₖ Line.jet _ m) ∈ 𝔖.adm ν := fun j => (Entries.one (Adm.const 1)).kronecker (Transfer.adm_jet (𝔖.link j).short m) Adm.mul
theorem act_mul (a : A ∈ 𝔖.adm ν) (b : B ∈ 𝔖.adm ν) : 𝔖.act (A * B) = 𝔖.act A * 𝔖.act B := 𝔖.hom.map_mul ⟨A, a⟩ ⟨B, b⟩
theorem act_add (a : A ∈ 𝔖.adm ν) (b : B ∈ 𝔖.adm ν) : 𝔖.act (A + B) = 𝔖.act A + 𝔖.act B := funext fun j => by
  simp only [act, Pi.add_apply]; exact Action.mat_add _ _ _ (a j) (b j)
@[simp] theorem act_zero : 𝔖.act (ν := ν) 0 = 0 := by simpa using 𝔖.act_add (ν := ν) (zero_mem _) (zero_mem _)
theorem act_neg (a : A ∈ 𝔖.adm ν) : 𝔖.act (-A) = -𝔖.act A := eq_neg_of_add_eq_zero_left (by rw [← 𝔖.act_add (neg_mem a) a, neg_add_cancel, act_zero])
@[simp] theorem act_one : 𝔖.act (ν := ν) 1 = 1 := 𝔖.hom.map_one
theorem act_congr (h : ∀ᶠ u in 𝔖.filter, A u = B u) : 𝔖.act A = 𝔖.act B := funext fun j => Action.mat_congr _ _ _ (𝔖.eventually.1 h j)

theorem isUnit (adm : A ∈ 𝔖.adm ν) (h : ∀ᶠ u in 𝔖.filter, IsUnit (A u)) : IsUnit (𝔖.act A) := Pi.isUnit_iff.2 fun j => by
  have : mrank (𝔖.act A j) = card (𝔖.κ ν j) := (congrArg _ (twist_mat _ _ _ _ (adm j))).trans <| tendsto_nhds_unique (tendsto_rank _ _ _ (entries_map (adm j) _))
    ((generic (.id _) 𝔖.legs (𝔖.link j)).tendsto_card.congr' ((𝔖.eventually.1 h j).mono fun _ h => by beta_reduce; rw [GaussianVarieties.Transfer.rank_map, rank_of_isUnit _ h]))
  obtain ⟨y, e⟩ := vecMul_surjective_iff_exists_left_inverse.1 ((surjective_iff_linearMapRealRank (f := (𝔖.act A j).vecMulLinear)).2 (this.ge.trans' (by simp)))
  exact isUnit_iff_exists.2 ⟨y, ext_iff_vecMul.2 fun v => (injective_iff_linearMapRealRank (f := (𝔖.act A j).vecMulLinear)).2 (this.ge.trans' (by simp)) (by simp [mul_assoc, e]), e⟩

inductive Light (S : Set Site) : ℝ → (𝔖.M ν)ˣ → Prop
  | of {x : (𝔖.M ν)ˣ} {D : L.Div} : 0 ≤ D → (∀ j p q, Lies S (x.1 j p q) ∧ (toMap (x.1 j p q)).Mor 0 fun _ => D) → Light S (ddeg D) x
  | inv {a x} : Light S a x → Light S a x⁻¹
  | mul {a b x y} : Light S a x → Light S b y → Light S (a + b) (x * y)
  | le {a b x} : Light S a x → a ≤ b → Light S b x

theorem eventually_light [Fintype α] {I : Type} {n w : I → ℕ} {x : α → I → Qbar} (h : ∀ v, Slow n w (x v)) (C : ℕ) (pos : 0 < ε) : ∀ᶠ K : ℕ in atTop, ∀ A : Mats Λ ν U,
    (∀ᶠ u in 𝔖.filter, IsUnit (A u) ∧ ∀ p q, A u p q = 0 ∨ ∃ v a, K * n a ≤ C * U.w u ∧ w a ≤ C * U.w u ∧ x v a = A u p q) →
      A ∈ 𝔖.adm ν ∧ ∃ d, 𝔖.Light (.range 𝔖.legs) ε d ∧ d.1 = 𝔖.act A := by
  obtain ⟨δ, p, small⟩ := exists_pos_mul_lt pos (card (J × α))
  choose D nonneg le size using fun k : J × α => ((h k.2).map (gal (𝔖.z k.1)).toRingHom).size (C * 𝔖.b k.1) p
  filter_upwards [eventually_all.2 size] with K size A e
  suffices k : ∀ j, Entries (matrices.Size (∑ k, D k)) fun i => (A (𝔖.link j i)).map (gal (𝔖.z j)) by
    have adm : A ∈ 𝔖.adm ν := fun j => (entries_map ((k j).imp (·.adm)) (gal (𝔖.z j)).symm).congr (.of_forall fun _ => by ext; simp)
    refine ⟨adm, (𝔖.isUnit adm (e.mono fun _ => And.left)).unit, .le (.of (Fintype.sum_nonneg nonneg) fun j p q => ?_)
      (le_trans (by simpa using Finset.sum_le_sum (s := .univ) fun k _ => le k) small.le), rfl⟩
    rw [IsUnit.unit_spec, act, twist_mat _ _ _ _ (adm j)]
    exact ⟨lies_admissibleSiteAction (Place.mat_mem _ _ (entries_map (adm j) _) ..), mor_admissibleSiteAction (Place.mat_mem _ _ (k j) ..)⟩
  intro j y m
  obtain z | z := τ.𝒰.em (0 = y ·)
  · exact .congr (.mono (.const 0) (Fintype.sum_nonneg nonneg)) z
  obtain ⟨v, h⟩ := (Ultrafilter.eventually_exists_iff (P := fun v i => ∃ a, K * n a ≤ C * 𝔖.b j * τ.N i ∧ w a ≤ C * 𝔖.b j * τ.N i ∧ gal (𝔖.z j) (x v a) = y i)).1 <| by
    filter_upwards [z, m, 𝔖.eventually.1 e j] with i z ⟨p, q, m⟩ e
    simpa [← m, mul_assoc, ← (𝔖.link j).eq] using (e.2 p q).resolve_left fun k => z (by simp [← m, k])
  exact (size (j, v) y (h.mono fun _ => .inr)).mono (Finset.single_le_sum (fun k _ => nonneg k) (by simp))

def IsLight (S : Set Site) (ε : ℝ) (r : ∀ j, F →+* Matrix (𝔖.κ ν j) (𝔖.κ ν j) Ops) : Prop := ∃ x, 𝔖.Light S ε x ∧ ∀ j, ∃ u : Opsˣ, Lies S u.1 ∧ IsLow ε u ∧
  ∀ y, r j y * x.1 j = x.1 j * scalar _ (u * toOps (actOp (𝔖.z j) y) * u⁻¹.1)

variable (ν S) in
structure Descent where
  ℱ : Filter (∀ j, F →+* Matrix (𝔖.κ ν j) (𝔖.κ ν j) Ops)
  neBot : ℱ.NeBot
  light : ∀ ε > 0, ∀ᶠ r in ℱ, 𝔖.IsLight S ε r
  units (u v : ν) : 𝔖.act (fun _ => single u v 1 ⊗ₖ 1) ∈ ops ℱ
  jets (m : Λ × Qbar × ℝ) : 𝔖.act (fun _ => 1 ⊗ₖ Line.jet _ m) ∈ ops ℱ

def _root_.Arakelov.Eigen.conj {M : Type} [Ring M] (u : Mˣ) : M →+* M := MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct u)
@[simp] theorem _root_.Arakelov.Eigen.conj_apply {M : Type} [Ring M] (u : Mˣ) (x) : conj u x = u * x * u⁻¹.1 := rfl

theorem _root_.Arakelov.Eigen.norm_sub_conj (u : Opsˣ) (x y : Ops) : ‖x - u * y * u⁻¹.1‖ ≤ ‖u⁻¹.1 * x * u - y‖ :=
  le_trans (by simp [mul_sub, sub_mul, mul_assoc]) ((Neumann.mul_le_left _ u⁻¹.1).trans (Neumann.mul_le_right u.1 _))

theorem _root_.Arakelov.Eigen.map_jet (σ : Qbar →+* Qbar) (w : ℕ) (m : Λ × Qbar × ℝ) :
    ((1 : Matrix ν ν Qbar) ⊗ₖ Line.jet (fun _ => w) m).map σ = 1 ⊗ₖ Line.jet _ (m.1, σ m.2.1, m.2.2) := by
  ext; simp [jet_apply, one_apply, apply_ite σ, Line.rem, ← Polynomial.coeff_map, Polynomial.map_modByMonic _ (Transfer.monic_pow ..)]

theorem _root_.Arakelov.Eigen.actOp_const (z) (c : R) : actOp z (const c) = const c := onOps_const z _

set_option maxHeartbeats 600000 in
theorem nonempty_descent [Nonempty ν] (big : Sᶜ.Countable) (on : .range 𝔖.legs ⊆ S) : Nonempty (𝔖.Descent ν S) := by
  classical
  obtain ⟨e⟩ : Nonempty (Option Λ × Site ↪ ↥(Sᶜ ∪ .range 𝔖.legs)ᶜ) := by
    rw [← Cardinal.le_def, Cardinal.mk_compl_of_infinite _ ((big.union (Set.countable_range _)).le_aleph0.trans_lt Cardinal.aleph0_lt_mk), ← Cardinal.mul_def]
    exact (Cardinal.mul_le_max ..).trans (by simpa using (Cardinal.mk_le_aleph0 (α := Option Λ)).trans (Cardinal.aleph0_le_mk Site))
  obtain ⟨two⟩ : Nonempty (Bool ↪ Site) := inferInstance
  have mem (k) : (e k).1 ∈ S := not_not.1 fun h => (e k).2 (.inl h)
  obtain ⟨c, home, flip⟩ := exists_flip ν (U := U) 𝔖.legs ((Function.Embedding.prodMap (.refl _) two).trans (e.trans (.subtype _))) fun a _ h => (e _).2 (.inr ⟨a, h⟩)
  choose W G T width sites sq plain units jets using fun j => flip (𝔖.link j)
  obtain ⟨β, pβ, scale⟩ := 𝔖.scale
  suffices ∀ p : Finset (Qbar × ℝ) × ℕ, letI ε : ℝ := 1 / (p.2 + 1); ∃ r, 𝔖.IsLight S ε r ∧ (∀ u v j, 𝔖.act (fun _ => single u v 1 ⊗ₖ 1) j = r j (const (c u v))) ∧
      ∀ k, ∀ m ∈ p.1, ∃ y, ∀ j, mrank (𝔖.act (fun _ => 1 ⊗ₖ Line.jet _ (k, m)) j - r j y) ≤ ε by
    choose r light units jets using this
    have small {ε : ℝ} (p : 0 < ε) := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p).prod_inr (atTop : Filter (Finset (Qbar × ℝ)))
    exact ⟨map r (atTop ×ˢ atTop), inferInstance, fun ε p => (small p).mono fun n l => (light n).imp fun _ h => ⟨h.1.le l, fun j => (h.2 j).imp fun _ h => ⟨h.1, h.2.1.mono le_rfl l, h.2.2⟩⟩,
      fun u v ε p => eventually_map.2 (.of_forall fun n => ⟨const (c u v), by simp [units n, p.le]⟩),
      fun m ε p => ((small p).and ((eventually_ge_atTop {m.2}).prod_inl _)).mono fun n h => (jets n m.1 m.2 (h.2 (by simp))).imp fun _ k j => (k j).trans h.1⟩
  rintro ⟨s, n⟩
  obtain ⟨δ, p, small⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 fun j => (GaussianVarieties.Transfer.Setup.small n.one_div_pos_of_nat (card Λ * modulus (𝔖.z j))).and
    (GaussianVarieties.Transfer.Setup.small n.one_div_pos_of_nat (card (𝔖.κ ν j))))).exists
  choose y hy move using fun k : Λ => Places.exists_remainders (Subtype.val : s → _) pβ p (S := .range fun t => (e (k, t)).1) fun h =>
    not_countable (α := Site) (Set.countable_univ_iff.1 (Set.preimage_range _ ▸ h.preimage (f := fun t => (e (k, t)).1) (Subtype.val_injective.comp (e.2.comp (Prod.mk_right_injective _)))))
  have lin (j) : (W j).Linear := ⟨_, .of_forall fun i => (width j i).le⟩
  choose u lies bdl low near using fun j k => move k (𝔖.z j) (G j k) ((tendsto_const_nhds.congr fun i => by simp [width, ← scale, (τ.N_pos i).ne']).limUnder_eq)
    ((sites j k).trans_le (Set.range_subset_iff.2 fun _ => ⟨_, rfl⟩))
  choose v on' cheap same using fun j => exists_product (by rintro a b ne _ ⟨_, rfl⟩ ⟨_, h⟩; exact ne (by simpa using congr($(e.2 (Subtype.ext h)).1))) (lies j) fun k => Places.smallHeight_zero_iff.2 ⟨bdl j k, low j k⟩
  have back {j x y} (h : x * T j = T j * y) : x = T j * y * T j := by rw [← h, mul_assoc, sq, mul_one]
  refine ⟨fun j => (conj ⟨T j, T j, sq j, sq j⟩).comp ((scalar _).comp ((conj (v j)).comp (toOps.toRingHom.comp (actOp (𝔖.z j)).toRingHom))),
    ⟨⟨T, T, funext sq, funext sq⟩, .le (.of le_rfl fun j p q => (plain j p q).imp_left (·.mono (Set.union_subset on (Set.range_subset_iff.2 fun _ => mem _)))) (by simp; positivity),
      fun j => ⟨v j, (on' j).mono (by simp [Set.range_subset_iff, mem]), (cheap j).mono le_rfl (by linarith [(small j).1]), fun _ => (mul_assoc ..).trans ((congrArg _ (sq j)).trans (mul_one _))⟩⟩,
    fun a b j => ?_, fun k m h => ⟨y k ⟨m, h⟩, fun j => ?_⟩⟩
  · have := commute (on' j) ((home a b).mono (Set.range_subset_iff.2 fun _ => by simp [Subtype.val_inj]))
    refine (twist_mat _ _ _ _ ((𝔖.link j).adm_constant _)).trans (.trans (congrArg _ (by ext; simp [Transfer.constant, single_apply, one_apply, apply_ite (gal _)])) ((back (units j a b)).trans ?_))
    exact congrArg (T j * scalar _ · * T j) (by simp [actOp_const, this.eq])
  rw [act, twist_mat _ _ _ _ (𝔖.jet_mem _ j)]
  simp only [map_jet, RingHom.comp_apply, conj_apply, Units.inv_mk]
  rw [back (jets j _)]
  grw [← sub_mul, ← mul_sub, mrank_mul_le_left, mrank_mul_le_right, ← map_sub, same j k _ (by simpa using (hy k _).2), scalar_apply, mrank_diagonal, norm_sub_conj, ← (small j).2, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (near j k ⟨m, h⟩) (Nat.cast_nonneg _)

def Stands (Y : ∀ u, Submodule Qbar (ν × (Λ → Fin (U.w u)) → Qbar)) (Y' : ∀ j, Submodule Ops (𝔖.κ ν j → Ops)) : Prop :=
  ∀ j, Val (twist (gal (𝔖.z j))) 𝔖.legs ((𝔖.link j).place Λ ν) (Subtype.val (p := Entries Adm)) (fun i => Y (𝔖.link j i)) (Y' j)

theorem stands_im (h : A ∈ 𝔖.adm ν) : 𝔖.Stands (im <| A ·) (im <| 𝔖.act A ·) := fun j => by
  simpa only [Term.eval, act] using Val.term (ρ := twist (gal (𝔖.z j))) (l := 𝔖.legs) (P := (𝔖.link j).place Λ ν) (X := Subtype.val (p := Entries Adm)) (.range ⟨_, h j⟩)
theorem stands_ker (h : A ∈ 𝔖.adm ν) : 𝔖.Stands (ker <| A ·) (ker <| 𝔖.act A ·) := fun j => by
  simpa only [Term.eval, act] using Val.term (ρ := twist (gal (𝔖.z j))) (l := 𝔖.legs) (P := (𝔖.link j).place Λ ν) (X := Subtype.val (p := Entries Adm)) (.ker ⟨_, h j⟩)

variable {𝔖} (𝒟 : 𝔖.Descent ν S)

def Descent.ring : Subring (Mats Λ ν U) where
  carrier := {A | A ∈ 𝔖.adm ν ∧ 𝔖.act A ∈ ops 𝒟.ℱ}
  zero_mem' := ⟨zero_mem _, by simp⟩
  one_mem' := ⟨one_mem _, by simp⟩
  neg_mem' h := ⟨neg_mem h.1, by rw [𝔖.act_neg h.1]; exact neg_mem h.2⟩
  add_mem' h k := ⟨add_mem h.1 k.1, by rw [𝔖.act_add h.1 k.1]; exact add_mem h.2 k.2⟩
  mul_mem' h k := ⟨mul_mem h.1 k.1, by rw [𝔖.act_mul h.1 k.1]; exact mul_mem h.2 k.2⟩

theorem Descent.letter_mem (s : Letter Qbar ν Λ) (h : Allowed U.free (.ker s)) : (fun _ => letter _ s) ∈ 𝒟.ring := by
  suffices k : ∀ p : ν × ν, (fun u => 1 ⊗ₖ (s p.1 p.2).elim (Line.jet fun _ => U.w u) (· • 1)) ∈ 𝒟.ring by
    convert 𝒟.ring.sum_mem (t := .univ) fun (p : ν × ν) _ => 𝒟.ring.mul_mem (x := fun _ => single p.1 p.2 1 ⊗ₖ 1) ⟨fun j => by exact (𝔖.link j).adm_constant (σ := Λ) (single p.1 p.2 1), 𝒟.units p.1 p.2⟩ (k p)
    ext; simp [← mul_kronecker_mul, Matrix.sum_apply, single_apply, Fintype.sum_prod_type, ite_and, letter]
  intro p
  rcases e : s p.1 p.2 with m | c
  · exact ⟨𝔖.jet_mem m, 𝒟.jets m⟩
  obtain rfl | rfl := (h _ _ _ e).resolve_left 𝔖.plain <;> simp [← Pi.zero_def, ← Pi.one_def]

theorem Descent.isSub {Y Y'} (mem : (pascal Qbar ν Λ U).Mem Y) (h : 𝔖.Stands Y Y') : IsSub 𝒟.ℱ Y' := .limit fun ε pos => by
  have good := 𝒟.letter_mem
  have term (t) (h : Allowed U.free t) : ∃ Z, IsSub 𝒟.ℱ Z ∧ 𝔖.Stands (fun _ => Transfer.value t _) Z := by
    induction t with
    | top => exact ⟨_, .top, fun _ => .term .top⟩
    | bot => exact ⟨_, .bot, fun _ => .term .bot⟩
    | ker s => exact ⟨_, .ker (good s h).2, 𝔖.stands_ker (good s h).1⟩
    | range s => exact ⟨_, .im (good s h).2, 𝔖.stands_im (good s h).1⟩
    | sup _ _ a b => obtain ⟨⟨_, a, x⟩, _, b, y⟩ := h.imp a b; exact ⟨_, a.sup b, fun j => (x j).sup (y j)⟩
    | inf _ _ a b => obtain ⟨⟨_, a, x⟩, _, b, y⟩ := h.imp a b; exact ⟨_, a.inf b, fun j => (x j).inf (y j)⟩
  obtain ⟨δ, p, small⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 fun j => GaussianVarieties.Transfer.Setup.small pos (𝔖.b j ^ card Λ * card ν))).exists
  obtain ⟨t, a, near⟩ := mem δ p
  refine (term t a).imp fun Z k => ⟨k.1, fun j => ?_⟩
  have := (𝔖.link j).gap_le (ε := card ν * δ) (near.mono fun _ l => l.trans_eq (by simp [Transfer.dim]; ring))
  rw [(generic _ _ _).gap_eq (h j) (k.2 j)]; linarith [small j]

end Scene
end Arakelov.Eigen
