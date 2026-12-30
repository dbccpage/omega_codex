import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ParabolicAmalgam.UnitPeriods
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.ParabolicAmalgam
open Matrix Ch ArtinAllFields.Cx Lc AmalgamFibre Topology
open Blk (ad LeviBlockGroup val_ad)
open ArtinSoluble.Z.K.Ad (integralFiniteAdeles₈ ev_ext ev_idem)
open Kron (IsTest IsDist)
attribute [-simp] coe_units_inv
open Kron (kuhn)
variable {p n : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
  {χ : (Af K)ˣ →* Rˣ} {a : LeviBlockGroup n (Af K)} {b : Bool} {s : List (AmalgamVertex n K)} {c : List (AmalgamVertex n K) → Set (Fin n → Af K) → R} {U : Set (Fin n → Af K)}
  {x : AmalgamVertex n K} {w : Fin n → Af K} {u : Kron.Rat K (Fin n)}

variable (X S χ a b) in
abbrev endModTranslations := (uni X S χ a {endPos n b}).res (Aff.levi.comp (grp X S a).subtype).ker.subtype

theorem endModTranslations_valid : (endModTranslations X S χ a b).Valid := uni_valid.res _ Subtype.val_injective

namespace Tr
section
variable (X S a b)
abbrev Δ := Multiplicative (intGrp X S a)

instance : MulAction (Δ X S a) (AmalgamVertex n K) where
  smul δ x := ⟨x.v, x.u, x.k, δ.toAdd.1 + x.t⟩
  one_smul _ := AmalgamVertex.ext rfl rfl rfl (zero_add _)
  mul_smul _ _ _ := AmalgamVertex.ext rfl rfl rfl (add_assoc ..)

def τ (δ : Δ X S a) : supportedOnPlaces (Fin n) (S ∩ sd X b) := toSupportedOnPlaces _ (Kron.pt X.P δ.toAdd.1)

theorem exists_retr : ∃ r : Kron.Rat K (Fin n) → Kron.Rat K (Fin n), r 0 = 0 ∧ (∀ t, r t ∈ intGrp X S a) ∧ ∀ u ∈ intGrp X S a, ∀ t, r (u + t) = u + r t := by
  obtain ⟨r, h, k⟩ := Tori.exists_rep (intGrp X S a).toIntSubmodule
  exact ⟨fun t => (r 0 - 0) - (r t - t), sub_self _, fun t => sub_mem (h 0) (h t), fun u m t => by simp only [k u m]; abel⟩

def rv (x : AmalgamVertex n K) : AmalgamVertex n K := ⟨x.v, x.u, endPos n b, inj b (cmp b ((exists_retr X S a).choose x.t))⟩

def Near (w : Fin n → Af K) : Prop := idem (S \ sd X b) • w ∈ ArtinSoluble.Z.K.box .univ 0 (1 : K)

def E (V : Set (supportedOnPlaces (Fin n) (S ∩ sd X b))) : Set (Fin n → Af K) := {w | w ∈ latticeOffS S (ad false a) ∧ Near X S b w ∧ toSupportedOnPlaces _ w ∈ V}

variable (R) in
def ex : (Unit × supportedOnPlaces (Fin n) (S ∩ sd X b) → R) →ₗ[R] (Fin n → Af K) → R where
  toFun h w := if Near X S b w then h ((), toSupportedOnPlaces _ w) else 0
  map_add' _ _ := funext fun _ => ite_add_zero
  map_smul' _ _ := by funext; simp

variable (R) in
def sys : Sys R (Δ X S a) (AmalgamVertex n K) (Unit × supportedOnPlaces (Fin n) (S ∩ sd X b) → R) :=
  ⟨(· • ·), fun δ h z => h (z.1, z.2 - τ X S a b δ), fun _ => schwartzTensor _ ⊤, fun _ => vanish R R {z | z.1 ∈ Set.univ}⟩

def rs (s : List (AmalgamVertex n K)) (φ : (Fin n → Af K) → R) (z : Unit × supportedOnPlaces (Fin n) (S ∩ sd X b)) : R := φ (Kron.pt X.P (base b s) + z.2)
end

variable {V : Set (supportedOnPlaces (Fin n) (S ∩ sd X b))} {δ : Δ X S a}

theorem smul_def : δ • x = ⟨x.v, x.u, x.k, δ.toAdd.1 + x.t⟩ := rfl
theorem τ_mul (δ δ') : τ X S a b (δ * δ') = τ X S a b δ + τ X S a b δ' := by simp [τ, Kron.pt_add]

theorem toPl_pt_inj_cmp : toSupportedOnPlaces (S ∩ sd X b) (Kron.pt X.P (inj b (cmp b u))) = toSupportedOnPlaces _ (Kron.pt X.P u) :=
  Subtype.ext (by simp only [Blk.val_toPl_eq_idem_smul]; cases b <;> simp [pt_eq, sd, smul_smul, idem_mul, Set.inter_assoc])

theorem near_inj {t} : Near X S b (-Kron.pt X.P (inj b t) + w) ↔ Near X S b w := by simp [Near, pt_inj, smul_smul, idem_mul]

theorem inv_shift : (⟨u, 1⟩ : Aff n K)⁻¹.mv X w = -Kron.pt X.P u + w := by simp [Aff.mv, Kron.pt_neg]

theorem dense (hw : wild p K ⊆ S) : IsDense p (τ X S a b) where
  mul := τ_mul
  div := by
    have p0 := (Fact.out : p.Prime).ne_zero
    refine ⟨pow_left_injective p0, fun δ => ⟨.ofAdd ⟨(p : K)⁻¹ • δ.toAdd.1, (isInt_iff hw).2 fun b i => ?_⟩, Multiplicative.toAdd.injective (Subtype.ext ?_)⟩⟩
    · rw [show dg (cmp b ((p : K)⁻¹ • δ.toAdd.1)) = algebraMap K (Af K) (p : K)⁻¹ • dg (cmp b δ.toAdd.1) by
        cases b <;> exact funext fun _ => map_mul (algebraMap K (Af K)) _ _, mulVec_smul]
      exact mul_mem (mem_adelesIntegralOffS.2 fun v h => by rw [ArtinSoluble.Z.K.Ad.val_alg, map_inv₀, valuation_tame (mt (hw ·) h), inv_one]) ((isInt_iff hw).1 δ.toAdd.2 b i)
    · simp [← Nat.cast_smul_eq_nsmul K, -nsmul_eq_mul, p0]
  dense := dense_iff_inter_open.2 fun O o ⟨q, m⟩ => by
    obtain ⟨t, i, j⟩ : ∃ t, dg t ∈ latticeOffS S (ad b a) ∧ toSupportedOnPlaces _ (dg t) ∈ O := ArtinSoluble.Z.K.Ad.dense_diag.exists_mem_open (isClopen_coe_latt.2.inter (o.preimage Blk.continuous_toPl_supportedOnPlaces))
      ⟨q, (mem_latt_congr_of_idem_smul_eq (by rw [smul_val]; simp [← Set.inter_assoc])).1 (zero_mem _), by simpa⟩
    exact ⟨_, j, .ofAdd ⟨inj b t, (isInt_iff hw).2 (by cases b <;> simpa)⟩, Subtype.ext (by simp only [τ, toAdd_ofAdd, Blk.val_toPl_eq_idem_smul, pt_inj, smul_smul, idem_mul, Set.inter_assoc, Set.inter_self])⟩

theorem ok_map_rv_endPos : Ok X S a {endPos n b} (s.map (rv X S a b)) :=
  ok_singleton_endPos (List.forall_mem_map.2 fun _ _ => ⟨rfl, isInt_inj ((exists_retr X S a).choose_spec.2.1 _) b, oth_inj_eq_zero⟩)

theorem vertex_smul_eq_move : rv X S a b (δ • x) = (rv X S a b x).move ⟨inj b (cmp b δ.toAdd.1), 1⟩ := by
  simp only [rv, smul_def, (exists_retr X S a).choose_spec.2.2 _ δ.toAdd.2]
  generalize (exists_retr X S a).choose = r
  ext1 <;> simp

theorem rv_eq_of_isInt (h : IsInt X S a x.t) : rv X S a b x = ⟨x.v, x.u, endPos n b, inj b (cmp b x.t)⟩ := by
  have := (exists_retr X S a).choose_spec.2.2 _ h 0
  rw [(exists_retr X S a).choose_spec.1, add_zero] at this
  rw [rv, this]

theorem idem_smul_eq_zero_of_mem_supp_rv {S'} (l : X.P ⊆ S') (ne : s ≠ []) (m : w ∈ supp X S' (s.map (rv X S a b))) : idem (S' \ sd X b) • w = 0 := by
  simpa only [rv, oth_inj_eq_zero, Kron.pt_zero, sub_zero] using (supp_end ok_map_rv_endPos (List.mem_map_of_mem (List.head_mem ne)) l).1 m

theorem halves : idem (S \ sd X b) • w + (toSupportedOnPlaces (S ∩ sd X b) w).1 = idem S • w :=
  vec_ext fun v i => by by_cases v ∈ S <;> by_cases v ∈ sd X b <;> simp [Blk.val_toPl_eq_idem_smul, ev_idem, *]

theorem smul_self (q : supportedOnPlaces (Fin n) (S ∩ sd X b)) : idem S • q.1 = q := by rw [smul_val, ← Set.inter_assoc, Set.inter_self, Blk.mem_supportedOnPlaces.1 q.2]

theorem test_E (h : IsTest .univ V) : IsTest .univ (E X S a b V) := by
  have c := (ArtinSoluble.Z.K.Ad.isClopen_box .univ (0 : Fin n → Af K) (one_ne_zero' K)).preimage (continuous_const_smul (idem (S \ sd X b)))
  have : IsClopen (E X S a b V) := ((isClopen_coe_latt (S := S) (A := ad false a)).inter (c.inter (h.isClopen.preimage Blk.continuous_toPl_supportedOnPlaces)) :)
  exact ⟨(isCompact_latt_inter_preimage (S := S) (A := ad false a) ((ArtinSoluble.Z.K.Ad.isCompact_box 0 1).add (h.1.image continuous_subtype_val))).of_isClosed_subset this.1
    fun w m => ⟨m.1, _, m.2.1, _, ⟨_, m.2.2, rfl⟩, halves⟩, this.2, Set.subset_univ _⟩

theorem cocycle (h : IsDistributionCocycle X {endPos n b} c) (hw : wild p K ⊆ S) (a) :
    (transSite R (· • ·) (τ X S a b)).IsCocycle (deg K * n) fun s V => c (s.map (rv X S a b)) (E X S a b V) where
  nil := funext fun _ => congrFun h.nil _
  dist s _ V V' v v' z := .trans (congrArg _ (by ext; simp only [E, Set.mem_union, Set.mem_setOf, and_or_left]))
    (h.dist _ (al_of_ok ok_map_rv_endPos) _ _ (test_E v) (test_E v') (Set.disjoint_left.2 fun _ i j => Set.disjoint_left.1 z i.2.2 j.2.2))
  supp s V _ v z := h.supp _ _ (al_of_ok ok_map_rv_endPos) (test_E v) (Set.disjoint_left.2 fun _ i _ => Set.disjoint_left.1 z i.2.2 trivial)
  deg s l := funext fun _ => congrFun (h.deg _ (by simpa)) _
  closed s V _ v := (ArtinSoluble.Z.K.cob_map ..).symm.trans (h.closed _ _ (al_of_ok ok_map_rv_endPos) (test_E v))
  sym := by
    rintro _ ⟨δ, rfl⟩ s V - v
    rw [← h.sym ⟨inj b (cmp b δ.toAdd.1), 1⟩ _ _ (al_of_ok ok_map_rv_endPos) (test_E v)]
    refine congrArg₂ _ (by simp) (congrArg₂ c (by simp [vertex_smul_eq_move]) (Set.ext fun w => ?_))
    simp [image_mv, inv_shift, E, near_inj, toPl_pt_inj_cmp, τ, add_mem_cancel_left (neg_mem (pt_mem hw (isInt_inj δ.toAdd.2 b)))]

theorem torus_period (h : IsDistributionCocycle X {endPos n b} c) (v u) {t : Fin (deg K * n) → Fin n → K} (int : ∀ j, IsInt X S a (inj b (t j))) (hV : IsTest .univ V) (hU : IsTest .univ U)
    (e : ∀ w q, q.1 = idem S • w → (w ∈ U ↔ w ∈ latticeOffS S (ad false a) ∧ q ∈ V)) :
    torus (Δ := Δ X S a) (· • ·) (⟨v, u, 0, 0⟩ : AmalgamVertex n K) (fun j => .ofAdd ⟨_, int j⟩) (fun s => c (s.map (rv X S a b)) (E X S a b V)) = period b c v u t U := by
  refine (Kron.kuhn_congr fun s l _ => h.congr (al_of_ok ok_map_rv_endPos) (test_E hV) hU fun w m => ?_).trans ((Kron.kuhn_map _ (rv X S a b) (c · U)).trans (congrArg _ (funext fun T => ?_)))
  · have z : idem (S \ sd X b) • w = 0 := by
      simpa [smul_smul, idem_mul, ← Set.inter_diff_assoc] using congrArg (idem S • ·) (idem_smul_eq_zero_of_mem_supp_rv (Set.subset_univ _) (List.ne_nil_of_length_eq_add_one l) m)
    rw [e w (toSupportedOnPlaces _ w) (by rw [← halves (X := X) (b := b), z, zero_add])]
    simp [E, Near, z, ArtinSoluble.Z.K.Ad.mem_box_self]
  · rw [vertex_smul_eq_move, rv_eq_of_isInt (X := X) (S := S) (a := a) (x := ⟨v, u, 0, 0⟩) (intGrp X S a).zero_mem]; ext1 <;> simp

theorem unit (h : IsDistributionCocycle X {endPos n b} c) (k : Monic X .univ 1 b c) (hw : wild p K ⊆ S) (nil : IsNilpotent (p : R)) (a) :
    ∃ (i : AmalgamVertex n K) (t : Fin (deg K * n) → Δ X S a) (V : _), IsTest .univ V ∧ (∀ j, (τ X S a b (t j) + ·) '' V = V) ∧
      IsUnit (torus (· • ·) i t fun s => c (s.map (rv X S a b)) (E X S a b V)) := by
  obtain ⟨v, u, t, U, hU, int, fix, un⟩ := k.scale h.1 hw a
  have e {S a t} (i) : (τ (n := n) X S a b (.ofAdd ⟨inj b t, i⟩)).1 = idem S • Kron.pt X.P (inj b t) := by
    simp only [τ, toAdd_ofAdd, Blk.val_toPl_eq_idem_smul, pt_inj, smul_smul, idem_mul, Set.inter_assoc, Set.inter_self]
  have de := dense (n := n) (X := X) (a := 1) (b := b) (Set.subset_univ _)
  have e' (j) : (Tori.hom de ((Additive.ofMul ∘ fun j => (.ofAdd ⟨inj b (t j), isInt_univ⟩ : Δ X .univ 1)) j)).1 = Kron.pt X.P (inj b (t j)) :=
    (e _).trans (by simp [idem_univ])
  have per {U} (hU : IsTest .univ U) := torus_period (S := .univ) (a := 1) (t := t) h v u (fun _ => isInt_univ) (test_val hU) hU fun w q e => by simp [e, idem_univ]
  simp only [Tori.torus_eq] at per
  rw [← per hU] at un
  obtain ⟨L, l, m, un⟩ := unit_period_latt_test_set (X := X) (b := b) hw (by simp) nil (Tori.isTr de (cocycle h (Set.subset_univ _) 1)) (test_val hU)
    (fun j => fix_iff.2 fun q => by rw [Set.mem_setOf, Submodule.coe_add, e']; exact fix j _) un fun j => (e' j).symm ▸ pt_mem hw (int j)
  simp only [e'] at m
  refine ⟨⟨v, u, 0, 0⟩, fun j => .ofAdd ⟨_, int j⟩, _, test_val l, fun j => fix_iff.2 fun q => L.add_mem_cancel_left ((e (int j)).symm ▸ m j), ?_⟩
  rwa [torus_period h v u int (test_val l) (isTest_latt_inter_preimage (S := S) (A := ad false a) l) fun w q e => by simp [e], ← per (isTest_latt_inter_preimage l)]

theorem valid : (sys R X S a b).Valid where
  act_one := one_smul _
  act_mul := mul_smul
  free _ _ h := Multiplicative.toAdd.injective (Subtype.ext (add_eq_right.1 (congrArg AmalgamVertex.t h)))
  lin _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  ρ_one _ := by simp [sys, τ]
  ρ_mul _ _ _ := by simp [sys, τ_mul, sub_sub]
  sub_anti _ _ _ _ := le_rfl
  null_anti _ _ _ _ := le_rfl
  sub_act δ _ _ h := mem_schwartzTensor.2 ⟨(mem_schwartzTensor.1 h).1.precomp (Homeomorph.subRight (τ X S a b δ)).isClosedEmbedding, fun _ => trivial⟩
  null_act _ _ _ h _ _ := h _ trivial

@[elab_as_elim] theorem tests_induction {Q : Type} [TopologicalSpace Q] {P : (Unit × Q → R) → Prop} {f} (m : f ∈ schwartzTensor Q (⊤ : Submodule R _))
    (gen : ∀ V r, IsTest .univ V → P fun z => if z.2 ∈ V then r else 0)
    (comb : ∀ r : R, ∀ f ∈ schwartzTensor Q (⊤ : Submodule R _), ∀ g ∈ schwartzTensor Q (⊤ : Submodule R _), P f → P g → P (r • f + g)) : P f := by
  have z : P 0 := by convert gen ∅ 0 .empty; simp
  induction m using Submodule.span_induction with
  | mem _ h => obtain ⟨f, -, V, v, rfl⟩ := h; exact gen V (f ()) v
  | zero => exact z
  | add f g i j h k => simpa using comb 1 f i g j h k
  | smul r f i h => simpa using comb r f i 0 (zero_mem _) h z

theorem ex_mem {f} (m : f ∈ (sys R X S a b).sub s) : ex R X S b f ∈ (endModTranslations X S χ a b).sub (s.map (rv X S a b)) := by
  refine mem_ite_bot.2 (.inr ⟨ok_map_rv_endPos, ?_⟩)
  refine tests_induction m (fun V r v => mem_sch_iff_isSchwartzOnS.2 ⟨_, .ite (test_E (a := a) v) r, funext fun w => ?_⟩) fun r f _ g _ i j => ?_
  · have i : idem S • w ∈ latticeOffS S (ad false a) := (mem_latt_congr_of_idem_smul_eq (by simp [smul_smul])).1 (zero_mem _)
    have j : idem S • toSupportedOnPlaces (S ∩ sd X b) w = toSupportedOnPlaces _ w := Subtype.ext (smul_self _)
    simp [ex, E, i, j, Near, smul_smul, idem_mul, Set.inter_eq_left.2 Set.diff_subset, ite_and]
    rfl
  · rw [map_add, map_smul]; exact add_mem (Submodule.smul_mem _ r i) j

theorem isMap (χ : (Af K)ˣ →* Rˣ) : (sys R X S a b).IsMap (endModTranslations X S χ a b) (fun δ => ⟨⟨_, shift_mem (isInt_inj δ.toAdd.2 b)⟩, rfl⟩) (rv X S a b) (ex R X S b) where
  act _ _ := vertex_smul_eq_move
  lin _ _ := ⟨by simp, by simp⟩
  eqv δ _ _ f _ := by funext w; simp [ex, sys, inv_shift, near_inj, toPl_pt_inj_cmp, τ, sub_eq_neg_add]
  sub _ _ _ := ex_mem
  null _ _ f _ z := by rw [show f = 0 from funext fun _ => z _ trivial, map_zero]; exact zero_mem _

theorem rs_mem_sub {φ} (m : φ ∈ (endModTranslations X S χ a b).sub s) : rs X S b s φ ∈ (sys R X S a b).sub s := by
  obtain rfl | ⟨-, m⟩ := mem_ite_bot.1 m
  · exact zero_mem _
  obtain ⟨ψ, h, e⟩ := (mem_sch_iff_isSchwartzOnS.1 m).shift (Kron.pt X.P (base b s))
  refine mem_schwartzTensor.2 ⟨?_, fun _ => trivial⟩
  simp only [rs, congrFun e, smul_self]
  exact (h.precomp closed_val).comp (fun r (_ : Unit) => r) rfl

theorem exists_sec (hw : wild p K ⊆ S) (z : (endModTranslations X S χ a b).Ch) (cl : d z = 0) : ∃ y, d y = 0 ∧ (sys R X S a b).map _ (rv X S a b) (ex R X S b) y = z := by
  have co : (endModTranslations X S χ a b).IsCo fun s φ => (sys R X S a b).of s (rs X S b s φ) := by
    refine ⟨by simp, fun s => .of_comb fun r φ i ψ j => ((Sys.isCo_of _).lin s).comb r (rs_mem_sub i) (rs_mem_sub j), ?_, fun g => ?_⟩ <;>
      rintro (_ | ⟨x, s⟩) φ i j
    · simp
    · obtain rfl | ⟨o, -⟩ := mem_ite_bot.1 i
      · exact Sys.of_zero
      refine Sys.of_null fun q _ => j _ ((supp_end o List.mem_cons_self (side_le X hw)).2 ?_)
      rw [base, add_sub_cancel_left, smul_val, Set.disjoint_sdiff_inter.inter_eq]; simp
    · simp
    obtain ⟨⟨⟨t, m⟩, mem⟩, (rfl : m = 1)⟩ := g
    rw [← valid.of_act (.ofAdd ⟨t, (grp_iff.1 mem).1⟩) (rs_mem_sub i)]
    refine congrArg₂ _ (List.map_congr_left fun x _ => by ext1 <;> simp [sys, smul_def]) (funext fun q => ?_)
    refine (congrArg (· * _) wt_one).trans ((one_mul _).trans ?_)
    obtain rfl | ⟨-, i⟩ := mem_ite_bot.1 i
    · rfl
    refine (mem_sch_iff_isSchwartzOnS.1 i).congr ?_
    simp only [Subgroup.coe_subtype, inv_shift, List.map_cons, base, Submodule.coe_sub, τ, Blk.val_toPl_eq_idem_smul]
    generalize q.2.1 = w
    refine vec_ext fun v i => ?_
    by_cases h : v ∈ S <;> by_cases k : v ∈ X.P <;> cases b <;> simp [ev_idem, h, k, Kron.pt, oth, sd] <;> abel
  have hom := co.isHom (e := 0) endModTranslations_valid (fun _ _ _ => Sys.of_mem (by simp)) fun s _ φ i => by
    refine (valid.d_of (rs_mem_sub i)).trans (ArtinSoluble.Z.K.cob_congr fun t l _ => ?_)
    obtain rfl | ⟨o, -⟩ := mem_ite_bot.1 i
    · rfl
    rcases eq_or_ne t [] with rfl | ne
    · simp
    unfold rs; rw [base_sub o l ne]
  refine ⟨_, (hom.comm z).trans (by rw [cl, map_zero]), ?_⟩
  refine LinearMap.congr_fun (Sys.hom_ext (f := _ ∘ₗ _) (g := .id) fun s ne φ i => ?_) z
  obtain rfl | ⟨o, j⟩ := mem_ite_bot.1 i
  · simp only [Sys.of_zero, map_zero]
  have int : IsInt X S a (base b s) := by rw [base_eq o (List.head_mem ne)]; exact isInt_inj (o _ (List.head_mem ne)).2.1 _
  let g : (Aff.levi.comp (grp X S a).subtype).ker := ⟨⟨_, shift_mem ((intGrp X S a).neg_mem int)⟩, rfl⟩
  have e : s.map ((endModTranslations X S χ a b).act g) = s.map (rv X S a b) := List.map_congr_left fun x m => by
    rw [rv_eq_of_isInt (o x m).2.1]; ext1 <;> simp [g, atEnd_of o x m, base_eq o m, neg_add_eq_iff_eq_add, oth_add_inj_cmp]
  have i' := endModTranslations_valid.sub_act g _ _ i
  rw [LinearMap.comp_apply, co.desc_of i, (isMap χ).map_of (rs_mem_sub i), ← endModTranslations_valid.of_act g i]
  rw [e] at i' ⊢
  refine sub_eq_zero.1 ((((Sys.isCo_of _).lin _).lm.map_sub ⟨_, ex_mem (rs_mem_sub i)⟩ ⟨_, i'⟩).symm.trans (Sys.of_null (mem_vanish.2 fun w m => sub_eq_zero.2 ?_)))
  have z := idem_smul_eq_zero_of_mem_supp_rv (side_le X hw) ne m
  simp [ex, Near, z, ArtinSoluble.Z.K.Ad.mem_box_self, g, inv_shift, Kron.pt_neg]
  exact ((mem_sch_iff_isSchwartzOnS.1 j).shift _).congr (by rw [smul_self, ← halves (X := X) (b := b), z, zero_add])

end Tr

open Tr in
theorem IsDistributionCocycle.isTrace (h : IsDistributionCocycle X {endPos n b} c) (k : Monic X .univ 1 b c) (hw : wild p K ⊆ S) (nil : IsNilpotent (p : R)) :
    (endModTranslations X S χ a b).IsTrace (Cx.deg K * n) (latticeIntegral S (ad false a) c) ⊤ := by
  obtain ⟨e, adic, -⟩ := adic_half n X b (T := S ∩ sd X b) fun v m => and_iff_right (hw m)
  have af : IsAffSys p (sys R X S a b) ⊤ .univ id fun δ (_ : Unit) => τ X S a b δ :=
    ⟨nil, valid, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, isTopologicalBasis_isClopen, by simp, fun _ _ => ⟨.univ, isCompact_univ, by simp⟩,
      fun _ => continuous_const, fun _ => dense hw⟩
  have tr := af.isTrace adic _ (fun _ => cocycle h hw a) (fun _ _ _ => .const _) fun _ => unit h k hw nil a
  have co : (endModTranslations X S χ a b).IsCo (latticeIntegral S (ad false a) c) := h.isCo _ (fun g => mv_mem_latt_iff_of_mem_grp hw g.1.2) fun g => by simp [show g.1.1.m = 1 from g.2]
  have hom := (isMap (X := X) (S := S) (a := a) (b := b) χ).isHom valid endModTranslations_valid
  let j : R →ₗ[R] _ := (vanish R R (.univ : Set Unit)).mkQ ∘ₗ .pi fun _ => .id
  obtain ⟨η, tr, hη⟩ : ∃ η, (sys R X S a b).IsTrace (Cx.deg K * n) η (.map (vanish R R (.univ : Set Unit)).mkQ ⊤) ∧
    ∀ s f, η s f = j (integ (fun V => c (s.map (rv X S a b)) (E X S a b V)) fun q => f ((), q)) := ⟨_, tr, fun _ _ => rfl⟩
  have eq : Sys.desc _ η = j ∘ₗ (endModTranslations X S χ a b).desc (latticeIntegral S (ad false a) c) ∘ₗ (sys R X S a b).map _ (rv X S a b) (ex R X S b) := Sys.hom_ext fun s _ f m => by
    rw [tr.desc_of m, LinearMap.comp_apply (f := j), LinearMap.comp_apply (f := Sys.desc _ _), (isMap χ).map_of m, co.desc_of (ex_mem m)]
    refine tests_induction m (fun V r v => ?_) fun r f i g k u v => ?_
    · rw [hη, integ_ite ((cocycle h hw a).dist s trivial).empty, ← integ_ite (h.dist _ (al_of_ok ok_map_rv_endPos)).empty]
      exact congrArg (fun f => j (integ _ f)) (funext fun w => by
        by_cases i : w ∈ latticeOffS S (ad false a) <;> by_cases k : Near X S b w <;> simp [onLat, ex, E, i, k])
    · rw [(tr.lin s).comb r i k, map_add, map_smul, (co.lin _).comb r (ex_mem i) (ex_mem k), u, v, map_add, map_smul]
  refine ⟨co, fun s l _ _ => gval_eq_zero_of_apply_eq_zero (h.deg s l), fun _ _ _ => trivial, fun _ _ => h.uni_closed (χ := χ), fun z cl e => ?_, fun r _ => ?_⟩
  · obtain ⟨y, cl', rfl⟩ := exists_sec hw z cl
    obtain ⟨x, rfl⟩ := tr.inj y cl' (by rw [eq]; exact (congrArg j e).trans j.map_zero)
    exact ⟨_, hom.comm x⟩
  · obtain ⟨y, cl, e⟩ := tr.surj (j r) ⟨_, trivial, rfl⟩
    rw [eq] at e
    exact ⟨_, (hom.comm y).trans (by rw [cl, map_zero]), sub_eq_zero.1 ((Submodule.Quotient.eq _).1 e () trivial)⟩

end ArtinAllFields.Zeta.ParabolicAmalgam
