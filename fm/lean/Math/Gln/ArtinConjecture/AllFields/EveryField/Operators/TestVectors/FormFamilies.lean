import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.PartialKernel.Main
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.IdelicFormFamily
import Gln.ArtinConjecture.AllFields.EveryField.Operators.CutTestVectorDefs
noncomputable section
open scoped Classical Pointwise
open Matrix Module Topology Function
namespace ArtinAllFields.EF.Op.TestVectors₂
open Ch ArtinAllFields.Cx Lc
open scoped ArtinAllFields.Cx.Tr
open Tr (off mem_off)
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad)
open ArtinSoluble.C.Rec (Pole)
open IsLocalRing (maximalIdeal)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} [NeZero N]
  [Fact (7 ≤ p)] {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ] [Algebra (Witt p) Λ]
  {𝔰 : Stage Q K F} {A R B 𝒟 : Type} [CommRing A] [Algebra Λ A] [CommRing R] [Ring B] [Algebra R B] [AddCommGroup 𝒟] {u : P} {τ : 𝔰.Twist Λ A} {S : Set (Pl K)} {M : ℕ}
  {C : Submodule Λ A} {j : Z2 p →+* R} {J : Subgroup (GL (Fin N) (𝒦 u))} {σ H : GL (Fin N) (𝒦 u) → B} {t : (Af K)ˣ → A → Pole p ((F u).Idx N) → B}
open PartialKernel Filter
open Finsupp (liftAddHom)

variable (N 𝔰 u) in
def dt : GL (Fin N) (𝒦 u) →* (Af K)ˣ := (𝔰.X.inc u).toMonoidHom.comp GeneralLinearGroup.det

theorem inc_det (g h : GL (Fin N) (𝒦 u)) : 𝔰.X.inc u (g * h).det⁻¹ = dt N 𝔰 u (g⁻¹ * h⁻¹) :=
  congrArg (𝔰.X.inc u) (by simp only [map_mul, map_inv, mul_inv])

theorem inc_π (x : (Af K)ˣ) : 𝔰.X.inc u (x.map (𝔰.X.π u)) = part {𝔰.X.pl u} x := Units.ext <| ArtinSoluble.Z.K.Ad.ev_ext fun w => by
  rw [Lc.ev_part, 𝔰.X.inc_eq]
  split_ifs with h
  · obtain rfl : w = _ := h
    exact (ArtinSoluble.L.Op.AdelicRules.ev_idele _).trans ((𝔰.X.iso u).symm_apply_eq.2 (𝔰.X.π_eq _ _))
  · exact ArtinSoluble.L.Op.AdelicRules.ev_idele_ne h _

variable {L : At N (GL (Fin N) (𝒦 u)) {𝔰.X.pl u}}

theorem dt_loc_eq_part_det (hL : L.loc = GeneralLinearGroup.map (𝔰.X.π u)) (a) : dt N 𝔰 u (L.loc a) = part {𝔰.X.pl u} a.det := by
  rw [← inc_π, hL]; exact congrArg (𝔰.X.inc u) (GeneralLinearGroup.map_det _ _)

theorem det_inc (X : Side p K) (hL : L.loc = GeneralLinearGroup.map (𝔰.X.π u)) (g) : (L.inc g).det = dt N 𝔰 u g := by
  have e (a : GA K N) : a.det = X.cls (X.nat a) := by rw [Side.cls, MonoidHom.comp_apply, X.nat_nat]
  conv_rhs => rw [← L.loc_inc g, dt_loc_eq_part_det hL, e, ← cls_part, ← X.nat_part, L.part_inc, ← e]

theorem tame_mul (x y) : τ.tame (x * y) = τ.tame x * τ.tame y := by simp only [Stage.Twist.tame, map_mul, Units.val_mul]

theorem tame_part (x) : τ.tame (part {𝔰.X.pl u} x) = 1 := by
  rw [Stage.Twist.tame, part_part, Set.inter_singleton_eq_empty.2 (Set.notMem_compl_iff.2 ((mem_wild 𝔰).2 ⟨u, rfl⟩))]; simp

theorem isTw_tame (h : τ.IsGlobal S) : IsTwFn S τ.χ τ.tame where
  smooth := h.smooth
  princ x γ := by
    have := h.princ γ
    rw [← part_mul_compl (wild p K) (princ γ), map_mul] at this
    rw [tame_mul, mul_comm]; exact congrArg (·.val * _) (eq_inv_of_mul_eq_one_right this)
  unram x u k := by
    simp only [Stage.Twist.tame, map_mul, part_part, Set.inter_eq_right.2 (Set.compl_subset_compl.2 (wild_le h.1)), h.unram u k, mul_one]

variable (τ) in
structure Piece (i : 𝒟 →+ bdd Λ A (Pole p ((F u).Idx N))) where
  inj : Injective i
  r : Representation ℤ (GL (Fin N) (𝒦 u) × GL (Fin N) (𝒦 u)) 𝒟
  hr : ∀ g D, i (r g D) = rep N Λ (F u) (psi 𝔰 τ.ψ u) g (i D)
  s : Representation ℤ (Af K)ˣ 𝒟
  hs : ∀ x D, i (s x D) = τ.tame x • i D

variable {i : 𝒟 →+ bdd Λ A (Pole p ((F u).Idx N))}

theorem nonempty_piece (inj : Injective i) (a : ∀ x D, ∃ E, i E = (τ.ψ x).val • i D) (b : ∀ g h D, ∃ E, i E = operatorDatum Λ A (F u) g h (i D)) : Nonempty (Piece τ i) := by
  obtain ⟨r, hr⟩ := exists_restrict (rep N Λ (F u) (psi 𝔰 τ.ψ u)) inj fun g D => by
    obtain ⟨E, e⟩ := b g.2 g.1⁻¹ D
    rw [rep_apply, ← e]; exact a _ E
  obtain ⟨s, hs⟩ := exists_restrict ((Module.toModuleEnd A (S := A) (bdd Λ A (Pole p ((F u).Idx N)))).toMonoidHom.comp
    ((Units.coeHom A).comp (τ.ψ.comp (part (wild p K)ᶜ)))) inj fun _ => a _
  exact ⟨inj, r, hr, s, hs⟩

def Piece.ι (e : Piece τ i) (x : (Af K)ˣ) : 𝒟 →+ (Af K)ˣ →₀ 𝒟 := (Finsupp.singleAddHom x).comp (e.s x).toAddMonoidHom

theorem Piece.ι_apply (e : Piece τ i) (x D) : e.ι x D = .single x (e.s x D) := rfl

theorem Piece.s_congr (e : Piece τ i) {x y} (h : τ.tame x = τ.tame y) (D) : e.s x D = e.s y D := e.inj (by rw [e.hs, e.hs, h])

theorem Piece.isCl (e : Piece τ i) (X : Side p K) (hL : L.loc = GeneralLinearGroup.map (𝔰.X.π u)) (h : τ.IsGlobal S) {ρ : Representation ℤ (GeneralLinearOver K N × GeneralLinearOver K N) 𝒟}
    (hρ : ∀ γ D, τ.χ (γ.1.det / γ.2.det) • i (ρ γ D) = rep N Λ (F u) (psi 𝔰 τ.ψ u) (L.loc (rat γ.1), L.loc (rat γ.2)) (i D))
    {w : (Af K)ˣ → 𝒟 →+ B} (cl : IsClassFn S w) : IsCl X S (L.nat X) (spread (dt N 𝔰 u) e.r) (liftAddHom w) e.ι ρ := by
  refine ⟨?_, fun x y k g D => ?_, fun γ x g D => ?_⟩ <;> simp only [ι_apply, spread_single, Finsupp.liftAddHom_apply_single]
  · refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    filter_upwards [(uniform X cl).eventually_eq x, h.smooth.eventually_eq x] with y a b
    exact funext₂ fun g D => by rw [e.s_congr b, mul_comm y, mul_comm x, funext_iff.1 a]
  · rw [mul_right_comm, cl.unram _ _ k, e.s_congr ((isTw_tame h).unram _ _ k)]
  have n (γ : GeneralLinearOver K N) : (L.nat X).loc (X.emb γ) = L.loc (rat γ) := congrArg L.loc (X.nat_nat _)
  have a : dt N 𝔰 u (L.loc (rat γ.2) * (L.loc (rat γ.1))⁻¹) = part {𝔰.X.pl u} (princ (γ.1.det / γ.2.det))⁻¹ := by
    rw [← div_eq_mul_inv, ← map_div, ← map_div, dt_loc_eq_part_det hL, ← map_inv princ, inv_div, ← map_div]
    exact congrArg _ (GeneralLinearGroup.map_det _ _)
  have b (y : (Af K)ˣ) : x * part {𝔰.X.pl u}ᶜ y = x * part {𝔰.X.pl u} y⁻¹ * y := by
    rw [mul_assoc, mul_right_inj, map_inv, eq_inv_mul_iff_mul_eq, part_mul_compl]
  rw [n, n, a, b, mul_right_comm _ (princ _), cl.princ]
  refine congrArg _ (congrArg _ (e.inj ?_))
  rw [e.hs, e.hr, e.hs, (isTw_tame h).princ, tame_mul, tame_part, mul_one, mul_comm, mul_smul, hρ, LinearMap.map_smul]

variable (C) in
def incl (ι : Type) : (ι → C) →+ bdd Λ A ι := if fg : C.FG then .mk' (fun D => ⟨(D ·), C, fg, fun α => (D α).2⟩) fun _ _ => rfl else 0

theorem incl_apply (fg : C.FG) {ι : Type} (D α) : (incl C ι D).1 α = D α := by rw [incl, dif_pos fg]; rfl

theorem exists_incl (fg : C.FG) {ι : Type} {D : bdd Λ A ι} (h : ∀ α, D.1 α ∈ C) : ∃ E, incl C ι E = D :=
  ⟨fun α => ⟨_, h α⟩, Subtype.ext (funext (incl_apply fg _))⟩

theorem piece_incl (fg : C.FG) (int : ∀ x, ∀ a ∈ C, τ.ψ x * a ∈ C) : Nonempty (Piece τ (incl C (Pole p ((F u).Idx N)))) := by
  have m (D α) : (incl C (Pole p ((F u).Idx N)) D).1 α ∈ C := incl_apply fg D α ▸ (D α).2
  exact nonempty_piece (fun D E e => funext fun α => Subtype.ext (by rw [← incl_apply fg, e, incl_apply fg]))
    (fun x D => exists_incl fg fun α => int x _ (m D α)) fun g h D => exists_incl fg fun α => fs_smul_mem (nul_cofinite_mx ..) fg (m D)

variable [TopologicalSpace B] [DiscreteTopology B] {ι : Type}

def Sums (t : 𝒟 → ι → B) (φ : (ι → 𝒟) →+ B) : Prop := ∀ D : ι → 𝒟, HasSum (fun α => t (D α) α) (φ D)

def sumForm (t : 𝒟 → ι → B) : (ι → 𝒟) →+ B := Classical.epsilon (Sums t)

theorem sumForm_eq {t : 𝒟 → ι → B} (φ) (h : Sums t φ) : sumForm t = φ := AddMonoidHom.ext fun D => (Classical.epsilon_spec (p := Sums t) ⟨φ, h⟩ D).unique (h D)

variable (C t) in
def forms (x : (Af K)ˣ) : (Pole p ((F u).Idx N) → C) →+ B := sumForm fun a : C => t x a

namespace IsVec
variable (ht : IsVec τ S M C j J σ t)
include ht

theorem classFn : IsClassFn S (forms C t) := ⟨ht.cls.1.comp sumForm, fun x γ => congrArg sumForm (ht.cls.2 x γ), fun x u k => congrArg sumForm (ht.cls.3 x u k)⟩

theorem sums (x) : Sums (fun a : C => t x a) (forms C t x) := by
  have (D : Pole p ((F u).Idx N) → C) : ∃ y, HasSum (fun α => t x (D α) α) y :=
    summable_of_hasFiniteSupport (eventually_cofinite.1 ((ht.null x).mono fun α h => h _ (D α).2))
  choose y h using this
  rwa [forms, sumForm_eq (t := fun a : C => t x a) (.mk' y fun D D' => (h _).unique (by simpa [ht.add] using (h D).add (h D'))) h]

variable (fg : C.FG) (int : ∀ x, ∀ a ∈ C, τ.ψ x * a ∈ C) (e : Piece τ (incl C (Pole p ((F u).Idx N))))
include fg int

theorem sums_shift (g h x) (D : Pole p ((F u).Idx N) → C) : HasSum (fun α => shift τ j t g h x (D α : C) α) (forms C t (x * dt N 𝔰 u (g⁻¹ * h⁻¹)) (e.r (h, g⁻¹) D)) := by
  obtain ⟨E, m, e₁, e₂⟩ : ∃ E : _ → A, (∀ β, E β ∈ C) ∧ (∀ β, τ.ψ (dt N 𝔰 u (g⁻¹ * h⁻¹)) * (D β).1 = E β) ∧
      ∀ α, (e.r (h, g⁻¹) D α).1 = fs Λ fun β => mx Λ (F u) g⁻¹ h⁻¹ α β • E β := by
    refine ⟨_, fun β => int (dt N 𝔰 u (g⁻¹ * h⁻¹)) _ (D β).2, fun _ => rfl, fun α => ?_⟩
    rw [← incl_apply fg, e.hr, rep_apply, ← LinearMap.map_smul, opr_apply_eq_fs_mx_smul]
    simp only [Submodule.coe_smul, Pi.smul_apply, incl_apply fg]; rfl
  simp only [shift, inc_det, e₁]
  generalize x * dt N 𝔰 u (g⁻¹ * h⁻¹) = x
  obtain ⟨s, hs⟩ := (eventually_cofinite.1 (ht.null x)).exists_finset
  have z (α) (n : α ∉ s) := not_not.1 (mt (hs α).2 n)
  rw [(ht.sums x _).unique (hasSum_sum_of_ne_finset_zero (s := s) fun α n => z α n _ (Subtype.prop _))]
  refine HasSum.congr_fun (hasSum_sum fun α _ => ?_) fun β => finsum_eq_sum_of_eq_zero s fun α n => by rw [z α n _ (m β), smul_zero]
  obtain ⟨n, c⟩ := ht.cts x
  have ev (n : ℕ) := ((nul_cofinite_mx (Λ := Λ) (F u) g⁻¹ h⁻¹ α).mem n).mono fun β k => Submodule.smul_mem_smul k (m β)
  obtain ⟨s, hs⟩ := (eventually_cofinite.1 (ev n)).exists_finset
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop s).mono fun s' le => ?_)
  have k := c _ ((fs_spec fg ev).2 n s' fun β n => not_not.1 fun k => n (le ((hs β).2 k)))
  let φ : C →+ B := .mk' (t x · α) fun a b => congrFun (ht.add x _ a.2 _ b.2) α
  have : φ (e.r (h, g⁻¹) D α - ∑ β ∈ s', mx Λ (F u) g⁻¹ h⁻¹ α β • ⟨_, m β⟩) = 0 := by
    simp only [φ, AddMonoidHom.mk'_apply, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, e₂]; exact congrFun k α
  rw [map_sub, map_sum, sub_eq_zero] at this
  have sm := ht.smul x
  simp only [← WittRing.coe_alg, toWitt_coe₂] at sm
  exact this.trans (Finset.sum_congr rfl fun β _ => congrFun (sm _ _ (m β)) α)

theorem isForm : IsForm (spread (dt N 𝔰 u) e.r) J σ (liftAddHom (forms C t)) := isForm_spread.2 fun g a h b x D =>
  (((ht.sums_shift fg int e g h x D).mul_left _).mul_right _).unique ((ht.sums x D).congr_fun fun α => ht.act g a h b x _ (D α).2 α)

theorem forms_conv (o : IsOpen (J : Set (GL (Fin N) (𝒦 u)))) (c : HasCompactSupport H) : ∀ D,
    liftAddHom (forms C (conv τ j J H t)) D = ∑ᶠ q : _ ⧸ J, H q.out⁻¹ * liftAddHom (forms C t) (spread (dt N 𝔰 u) e.r (q.out⁻¹, 1) D) := by
  obtain ⟨s, hs⟩ := exists_cosets o (IsCompact.inv c)
  replace hs (q) (n : q ∉ s) : H q.out⁻¹ = 0 := image_eq_zero_of_notMem_tsupport (hs q n)
  refine conv_spread hs fun x D => ?_
  rw [forms, sumForm_eq (∑ q ∈ s, (AddMonoidHom.mulLeft (H q.out⁻¹)).comp ((forms C t (x * dt N 𝔰 u q.out)).comp (e.r (q.out⁻¹, 1)).toAddMonoidHom)),
    AddMonoidHom.finset_sum_apply]; rfl
  intro D
  rw [AddMonoidHom.finset_sum_apply]
  refine HasSum.congr_fun (hasSum_sum fun q _ => ?_) fun β => finsum_eq_sum_of_eq_zero s fun q n => by rw [hs q n, zero_mul]
  have := (ht.sums_shift fg int e 1 q.out⁻¹ x D).mul_left (H q.out⁻¹)
  rwa [inv_one, one_mul, inv_inv] at this

end ArtinAllFields.EF.Op.TestVectors₂.IsVec
