import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ParabolicAmalgam.Group
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.ParabolicAmalgam
open Matrix Ch ArtinAllFields.Cx Lc AmalgamFibre Topology
open Blk (ad LeviBlockGroup val_ad)
open ArtinSoluble.Z.K.Ad (integralFiniteAdeles₈ ev_ext ev_idem)
open Kron (IsTest IsDist)
attribute [-simp] coe_units_inv
variable {p n : ℕ} [Fact p.Prime] {K M N : Type} [Field K] [NumberField K] [AddCommGroup M] [AddCommGroup N] {X : Side p K} {S : Set (Pl K)} {a : LeviBlockGroup n (Af K)}
  {T : Set (Fin (n + 1))} {b : Bool} {s : List (AmalgamVertex n K)} {x y : AmalgamVertex n K} {u : Fin n → K} {t : Kron.Rat K (Fin n)} {m : LeviBlockGroup n K} {F : CoordSubspace K n}

variable (X b) in
def sd : Set (Pl K) := if b then X.P else X.Pᶜ

variable (b) in
def sg : M →+ M := if b then -.id _ else .id _

@[simp] theorem sign_true_eq_neg (z : M) : sg true z = -z := rfl
@[simp] theorem sign_false_eq_self (z : M) : sg false z = z := rfl
@[simp] theorem sign_sign_eq_self (z : M) : sg b (sg b z) = z := by cases b <;> simp

variable (b) in
def inj : (Fin n → K) →+ Kron.Rat K (Fin n) := if b then .inl _ _ else .inr _ _

@[simp] theorem inj_true : inj true u = (u, 0) := rfl
@[simp] theorem inj_false : inj false u = (0, u) := rfl
@[simp] theorem cmp_inj : cmp b (inj b u) = u := by cases b <;> rfl

variable (b) in
def oth : Kron.Rat K (Fin n) →+ Kron.Rat K (Fin n) := (inj !b).comp (cmp !b)

theorem oth_add_inj_cmp : oth b t + inj b (cmp b t) = t := by cases b <;> simp [oth]
@[simp] theorem oth_inj_eq_zero : oth b (inj b u) = 0 := by cases b <;> rfl
@[simp] theorem cmp_oth_eq_zero : cmp b (oth b t) = 0 := by cases b <;> rfl
theorem oth_onRat_comm : oth b (onRat m t) = onRat m (oth b t) := by cases b <;> simp [oth, onRat_apply, Kron.actRat]
theorem pt_inj : Kron.pt X.P (inj b u) = idem (sd X b) • dg u := by cases b <;> simp [pt_eq, sd]
theorem mat_inj : mat (inj b u) = rad b (sg b u) := by cases b <;> simp [mat]

variable (X b) in
def pe : (Fin n → Af K) →+ Fin n → Af K := idem (sd X b) • sg b

theorem pe_dg_sg_eq_pt_inj : pe X b (dg (sg b u)) = Kron.pt X.P (inj b u) := by rw [pt_inj]; cases b <;> simp [pe]

theorem atEnd_of (h : Ok X S a {endPos n b} s) : AtEnd b s := fun x m => (h x m).1

theorem oth_eq_of_atEnd (h : Ok X S a T s) (e : AtEnd b s) (i : x ∈ s) (j : y ∈ s) : oth b x.t = oth b y.t := by
  rcases eq_or_ne n 0 with rfl | pos
  · exact Subsingleton.elim _ _
  have no : ¬ AtEnd (!b) s := fun f => by have := (e x i).symm.trans (f x i); cases b <;> simp [endPos, pos] at this
  have := ((h x i).2.2 y j).2
  cases b
  · simp [oth, this.1.resolve_right no]
  · simp [oth, this.2.resolve_right no]

theorem sub_eq_inj (h : Ok X S a T s) (e : AtEnd b s) (i : x ∈ s) (j : y ∈ s) : x.t - y.t = inj b (cmp b x.t - cmp b y.t) := by
  rw [← oth_add_inj_cmp (b := b) (t := x.t - y.t), map_sub, oth_eq_of_atEnd h e i j, sub_self, zero_add, map_sub]

theorem ok_singleton_endPos (h : ∀ x ∈ s, x.k = endPos n b ∧ IsInt X S a x.t ∧ oth b x.t = t) : Ok X S a {endPos n b} s := fun x i =>
  ⟨(h x i).1, (h x i).2.1, fun y j => ⟨by simp [(h x i).1, (h y j).1], by
    have e : AtEnd b s := fun x i => (h x i).1
    have := (h x i).2.2.trans (h y j).2.2.symm
    cases b <;> simp [oth] at this <;> simp [e, this]⟩⟩

theorem supp_end (h : Ok X S a {endPos n b} s) (i : x ∈ s) {S' w} (l : X.P ⊆ S') :
    w ∈ supp X S' s ↔ idem (S' \ sd X b) • (w - Kron.pt X.P (oth b x.t)) = 0 := by
  have e : S' \ sd X b = if b then S' \ X.P else X.P := by cases b <;> simp [sd, l]
  have f : idem (S' \ sd X b) • Kron.pt X.P x.t = idem (S' \ sd X b) • Kron.pt X.P (oth b x.t) := by
    conv_lhs => rw [← oth_add_inj_cmp (b := b) (t := x.t)]
    simp [Kron.pt_add, pt_inj, smul_smul, idem_mul]
  rw [mem_supp h i, smul_sub, ← f, ← smul_sub, e]
  refine ⟨fun k => k b (atEnd_of h), fun k c j => funext fun z => ?_⟩
  obtain rfl : b = c := by have := (j x i).symm.trans (h x i).1; cases b <;> cases c <;> simp [endPos, z.pos.ne'] at this ⊢
  rw [k]

theorem mem_lift {z : Fin (n + 1) → K} : z ∈ AmalgamFibre.lift b F ↔ (fun i => z i.castSucc) ∈ F ∧ (b → z (.last n) = 0) :=
  and_congr .rfl (by cases b <;> simp [mem_endSub])

theorem lift_end : AmalgamFibre.lift b (if b then ⊤ else ⊥) = endSub n K b := by ext; cases b <;> simp [mem_lift, mem_endSub, funext_iff]

theorem end_mem_high (h : x.k = endPos n b) : endSub n K b ∈ (x.high t).fl := by
  cases b
  · exact ⟨false, ⊥, by simp, lift_end (b := false), by simp [h, endPos]⟩
  · exact ⟨true, ⊤, by simp, lift_end (b := true), by simp [h, endPos]⟩

theorem shares_high (h : AtEnd b s) : Shares (s.map (AmalgamVertex.high t)) (endSub n K b) := List.forall_mem_map.2 fun x i => end_mem_high (h x i)

theorem move_lift : CoordSubspace.move (levi m) (AmalgamFibre.lift b F) = AmalgamFibre.lift b (CoordSubspace.move m.1 F) := by
  ext z
  have := left_ne_zero_of_mul_eq_one (inv_mul_one m.2)
  simp only [CoordSubspace.move_coe, Kron.mem_map_gl, mem_lift, ← map_inv]
  unfold mulVec
  simp [dotProduct, Fin.sum_univ_castSucc, -map_inv, this]

theorem move_ends (γ : GeneralLinearOver K n) (v : SubspaceFlagVertex K n) : insert ⊥ (insert ⊤ (γ • v).fl) = CoordSubspace.move γ '' insert ⊥ (insert ⊤ v.fl) := by
  have : CoordSubspace.move γ ⊤ = ⊤ := by ext; simp only [CoordSubspace.move_coe, Kron.mem_map_gl, Submodule.mem_top]
  rw [Set.image_insert_eq, Set.image_insert_eq, this, show CoordSubspace.move γ ⊥ = ⊥ from Submodule.map_bot _]; rfl

theorem levi_mat : levi m * mat t = mat (onRat m t) * levi m := by
  rw [mat, ← mul_assoc, Blk.levi_rad, mul_assoc, Blk.levi_rad, ← mul_assoc, mulVec_neg, mat, ← cmp_true (u := onRat m t), ← cmp_false (u := onRat m t), cmp_onRat, cmp_onRat]
  rfl

theorem high_move (g : Aff n K) : (x.move g).high (y.move g).t = levi g.m • x.high y.t := by
  ext1
  · change mat _ * _ = levi g.m * (mat _ * _)
    rw [← mul_assoc, levi_mat, mul_assoc, ← map_mul, AmalgamVertex.move_t, AmalgamVertex.move_t, add_sub_add_left_eq_sub, ← map_sub]; rfl
  have r (F : CoordSubspace K n) : Module.finrank K (CoordSubspace.move g.m.1 F) = Module.finrank K F :=
    (Submodule.equivMapOfInjective g.m.1.val.mulVecLin (mulVec_injective_of_isUnit g.m.1.isUnit) F).finrank_eq.symm
  ext G
  constructor
  · rintro ⟨b, F, i, rfl, l⟩
    obtain ⟨F, j, rfl⟩ := (move_ends g.m.1 x.v).le i
    exact ⟨_, ⟨b, F, j, rfl, by rwa [r] at l⟩, move_lift⟩
  · rintro ⟨_, ⟨b, F, i, rfl, l⟩, rfl⟩
    exact ⟨b, _, (move_ends g.m.1 x.v).ge ⟨F, i, rfl⟩, move_lift.symm, by rwa [r]⟩

theorem high_base (h : Ok X S a T s) (e : AtEnd b s) (i : x ∈ s) (j : y ∈ s) {z} (k : z ∈ s) :
    rad b (sg b (cmp b y.t - cmp b x.t)) • z.high y.t = z.high x.t := by
  ext1
  · change rad _ _ * (mat _ * _) = mat _ * _
    rw [sub_eq_inj h e k i, sub_eq_inj h e k j, mat_inj, mat_inj, ← mul_assoc, ← rad_add, ← map_add, sub_add_sub_cancel']
  generalize sg b (cmp b y.t - cmp b x.t) = u
  refine Set.EqOn.image_eq_self ?_
  rintro _ ⟨c, F, -, rfl, l⟩
  refine mem_par.2 fun z => ?_
  rw [e _ k] at l
  cases b <;> cases c <;> simp [endPos] at l <;> simp +contextual [mem_lift, mulVec, dotProduct, Fin.sum_univ_castSucc]
  · simp +contextual [l, funext_iff]
  · simp [Submodule.eq_of_le_of_finrank_le (le_top (a := F)) (by simpa)]

end ArtinAllFields.Zeta.ParabolicAmalgam
