import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.Defs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.RankOneCyclic
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Duality.Boundary
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ComplexDefs
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.EF.Rat.CompressionRigidity.ScalarExistence
open Ch _root_.ArtinAllFields.Cx
open Sh (Oper functionChainComplex)
open ArtinAllFields.Zeta (latOne mass)
open ArtinAllFields.Zeta.RankOneChains
open scoped ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients
open MC.MainConjecturePropagation.ThetaPropagation.RankOneTheta (Big hk hk_eq)
open ArtinAllFields.EF.Op.DualOperator (tf dl)
variable {p : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R]

theorem exists_vec {M : Type} [AddCommGroup M] [Module R M] [DifferentialGrading M] (h : IsDifferentialGraded R M) {v : M} (m : v ∈ DifferentialGrading.X 0) (ℓ : M →ₗ[R] R) (z : ∀ x, ℓ (d x) = 0) (one : ℓ v = 1) :
    ∃ c : RankInduction₂.Vec h.cx 0, ∀ f : Module.End R M, IsHom 0 f → c.val (h.toHom h f) = ℓ (f v) :=
  ⟨⟨⟨v, m⟩, ℓ ∘ₗ h.val 0, (Pat.RankOne₂.cx_pos h one_pos).elim _ _, LinearMap.ext fun x => (congrArg ℓ (Pat.RankOne₂.val_dif h (j := 0 - 1) (k := 0) rfl x)).trans (z _), one⟩,
    fun _ k => congrArg ℓ (h.val_toHom h k _)⟩

variable [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)} {T : Oper 1 R X S} {r : R}

variable (R X S) in
abbrev triv : X.Coef 1 R S := ⟨R, X.principalSeriesAt R S fun _ => 1, .univ, fun _ _ _ _ => trivial⟩

def ac : Oper 1 R X S →ₐ[R] Module.End R (X.one S (1 : _ →* Rˣ)).Ch := (Pi.evalAlgHom R _ (triv R X S)).comp Oper.ch

theorem ac_eq : ac T = T.ch (triv R X S) := rfl

theorem ac_hom (T : Oper 1 R X S) : IsHom 0 (ac T) := T.isHom_zero_operator_ch (triv R X S)

theorem isSc_iff : IsSc T r ↔ ∀ x, mass R X S (ac T x) = r * mass R X S x := by rw [IsSc, EF.Op.DualOperator.lin_eq T (triv R X S).supp, ac_eq]

theorem flip_one (T : Oper 1 R X S) : T.flip = T.dual := by
  rw [Oper.flip_eq, show EF.Op.DualOperator.ep p K R (1 - (1 : ℕ)) = 1 from MonoidHom.ext fun _ => zpow_zero _, Oper.twistBy_one]

variable (ok : Ok p S (1 : (Af K)ˣ →* Rˣ))
include ok

theorem ac_hecke {v} (hv : v ∉ S) (k) : ac (Oper.hecke X S v k) = (if k = 0 then 1 else if k = 1 then -1 else 0 : R) • tr X S (1 : _ →* Rˣ) (MC.MainConjecturePropagation.KatzOperator.shift v ^ k) := by
  rw [ac_eq, Oper.ch_hecke_eq_hecke_sy ok.lev hv]
  refine (hecke_eq X ok hv k).trans ?_
  split_ifs with a b
  · rw [a, pow_zero, one_smul]; exact LinearMap.ext fun x => by rw [ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients.tr_lat X ok (one_mem _), Module.End.one_apply]
  · rw [b, pow_one]; exact (neg_one_smul R _).symm
  · rw [zero_smul]

theorem big (T : Oper 1 R X S) : Big (LinearMap.ker (mass R X S ∘ₗ ac T)) :=
  ⟨fun x => (congrArg (mass R X S) ((ac_hom T).comm x)).symm.trans (mass_d X ok _), fun i n x k => mass_deg X ok (by omega) ((ac_hom T).deg k)⟩

theorem sc (h : ∀ v, (T * Oper.hecke X S v 1 - Oper.hecke X S v 1 * T).Null) : ∃ r, IsSc T r := by
  obtain ⟨r, e⟩ : ∃ r, mass R X S (ac T (gen X S 1 1 [default])) = r := ⟨_, rfl⟩
  have b : Big (LinearMap.ker (mass R X S)) := ⟨mass_d X ok, fun _ n _ => mass_deg X ok n⟩
  obtain ⟨P, m⟩ : ∃ P : Submodule R _, ∀ x, x ∈ P ↔ mass R X S (ac T x) = r * mass R X S x := ⟨LinearMap.eqLocus (mass R X S ∘ₗ ac T) (r • mass R X S), fun _ => .rfl⟩
  have z {x} (a : x ∈ LinearMap.ker (mass R X S ∘ₗ ac T)) (b : x ∈ LinearMap.ker (mass R X S)) : x ∈ P := by rwa [m, LinearMap.mem_ker.1 b, mul_zero]
  refine ⟨r, isSc_iff.2 fun x => (m x).1 (MC.MainConjecturePropagation.ThetaPropagation.RankOneTheta.cyclic X ok P ⟨fun x => z ((big ok T).d x) (b.d x), fun i n x k => z ((big ok T).deg i n x k) (b.deg i n x k)⟩
    (by rw [m, e, mass_gen X ok]; simp) (fun v x k => ?_) x)⟩
  have t {T U : Oper 1 R X S} (h : (T - U).Null) : Htpy R 0 (ac T) (ac U) := let ⟨_, _, k⟩ := Oper.null_sub.1 h; ⟨_, k (triv R X S)⟩
  have := b.htpy X.valid_sys.isDifferentialGraded₂ (t (h v.1)) x
  have eig (x) : mass R X S (hk S _ v x) = -mass R X S x := by rw [hk_eq X ok, LinearMap.neg_apply, LinearMap.map_neg, mass_tr X ok]
  rw [map_mul, map_mul, show ac (Oper.hecke X S v.1 1) = hk (R := R) S _ v from congrFun (Oper.ch_hecke_eq_hecke_sy ok.lev v.2 1) (triv R X S), Module.End.mul_apply, Module.End.mul_apply] at this
  rw [m, this, eig, eig, (m x).1 k, mul_neg]

theorem sc_flip (h : IsSc T r) : IsSc T.flip r := by
  have e : EF.Op.DualOperator.fn rfl (X.principalSeriesAt R S fun _ : Fin 1 => (1 : _ →* Rˣ)) = X.principalSeriesAt R S fun _ => 1 := by
    rw [EF.Op.DualOperator.fn_flagged_eq_flagged_chr]; exact congrArg _ (funext fun _ => MonoidHom.ext fun _ => by simp [EF.Op.DualOperator.chr])
  have su := (triv R X S).supp
  have key {π π' : Submodule R (GA K 1 → R)} (e : EF.Op.DualOperator.fn rfl π = π') : EF.Op.DualOperator.sys rfl (X.sys (coef S (cong p K 1) π) .univ) = X.sys (coef S (cong p K 1) π') .univ ∧
      ∀ x, EF.Op.DualOperator.D rfl _ _ (T.dual.lin π .univ x) = T.lin π' .univ (EF.Op.DualOperator.D rfl _ _ x) := by
    have k : EF.Op.DualOperator.Supp (rfl : 1 = 1) X .univ .univ := by apply EF.Op.DualOperator.supp_univ
    subst e; exact ⟨EF.Op.DualOperator.sys_sys k, EF.Op.DualOperator.lin_dual T .rfl su su k⟩
  have lat {a : GA K 1} (m : a ∈ latOne p S) : dl rfl a ∈ latOne p S := Subgroup.mem_comap.2 (by rw [← EF.Op.DualOperator.dl_part_comm]; apply EF.Op.DualOperator.dl_mem_cong; exact Subgroup.mem_comap.1 m)
  have m := ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients.gen_ext X ok (mass R X S) (mass R X S ∘ₗ EF.Op.DualOperator.D rfl _ _) fun ℓ s => by
    rw [mass_gen X ok, ← s.length_map (EF.Op.DualOperator.vx rfl), ← mass_gen X ok (dl rfl ℓ), LinearMap.comp_apply, ArtinAllFields.Zeta.RankOneChains.gen, ArtinAllFields.Zeta.RankOneChains.gen,
      EF.Op.DualOperator.D_of (Ψ := X.one S 1) (Ψ' := X.one S 1) (key e).1 (ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients.delta_mem X ok ℓ)]
    refine congrArg _ (congrArg _ (funext fun a => if_congr ⟨fun h => by simpa using lat h, fun h => by simpa using lat h⟩ ?_ rfl))
    simp only [MonoidHom.inv_apply, MonoidHom.one_apply]
  rw [flip_one]
  exact fun x => (m _).trans ((congrArg (mass R X S) ((key e).2 x)).trans ((h _).trans (congrArg (r * ·) (m x).symm)))

variable (X) (full : ∀ x, ∃ y u, IsSUnit S (x / y ^ p / princ u))
include full

theorem exists_avg : ∃ v ∈ DifferentialGrading.X 0, mass R X S v = 1 ∧ ∀ μ : _ →ₗ[R] R, Big (LinearMap.ker μ) → ∀ a, μ (tr X S (1 : _ →* Rˣ) a v) = μ v := by
  obtain ⟨u, e⟩ := (MC.MainConjecturePropagation.KatzOperator.IsGlob.isUnit X (R := R) (χ := 1) (ψ := 1) ⟨ok, full, Pat.cls_const 1, by simp, by simp⟩).exists_left_inv
  have := finite_pic X S
  have := Fintype.ofFinite (Pic X S)
  refine ⟨u • ∑ c : Pic X S, gen X S 1 c.out [default], X.valid_sys.isDifferentialGraded₂.smul_mem u (sum_mem fun _ _ => Sys.of_mem rfl), by simpa [mass_gen X ok] using e, fun μ b a => ?_⟩
  have pt (a v) : μ (gen X S 1 a [v]) = μ (gen X S 1 a [default]) := by simpa [d_gen X ok, ArtinSoluble.Z.K.cob_cons, sub_eq_zero] using b.d (gen X S 1 a [default, v])
  obtain ⟨G, hG⟩ : ∃ G : Pic X S → R, ∀ a v, μ (gen X S 1 a [v]) = G a := ⟨fun c => μ (gen X S 1 c.out [default]), fun a v => by
    obtain ⟨γ, e⟩ := (ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients.pic_eq X).1 (QuotientGroup.out_eq' (a : Pic X S))
    rw [← gen_move X ok (ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients.lt_eq.1 e), MonoidHom.one_apply, Units.val_one, one_smul, List.map_singleton, pt]⟩
  simp only [LinearMap.map_smul, map_sum, tr_gen X ok, hG, QuotientGroup.mk_mul, QuotientGroup.out_eq']
  exact congrArg _ (Equiv.sum_comp (.mulLeft ((a⁻¹ : GA K 1) : Pic X S)) G)

omit ok full in
theorem ord_eq {ξ : (Af K)ˣ →* Rˣ} {δ : Fin 1 → (Af K)ˣ →* Rˣ} (e : ∀ a, δ 0 (part S a) = (ξ (part S a))⁻¹) : X.ord S δ ∅ R = X.one S ξ⁻¹ := by
  have : X.wt S δ = X.wt S fun _ => ξ⁻¹ := Finset.prod_congr rfl <| Fin.forall_fin_one.2 fun _ => MonoidHom.ext fun t => by
    simp only [MonoidHom.comp_apply, MonoidHom.inv_apply, MonoidHom.mul_apply, e]
  rw [← Pat.RankOne₂.ord_one X S (fun _ => ξ⁻¹) ∅]; simp only [Side.ord, Side.ps, Side.principalSeriesAt, this]

omit ok full in
theorem isMap_twistFn {a b ψ : (Af K)ˣ →* Rˣ} (cl : IsClassFn S ψ) (e : ∀ x, b x * ψ x = a x) : (X.one S a).IsMap (X.one S b) id id (tf X ψ) := by
  obtain rfl : b * ψ = a := MonoidHom.ext e
  exact X.isMap_twist (δ := fun _ : Fin 1 => b) (A := .univ) (W := R) cl

omit ok full in
theorem tw_comm {ξ : (Af K)ˣ →* Rˣ} (cl : IsClassFn S ξ) (C : X.Coef 1 R S) {π A} (su) (f : (Sh.ExactFreeChains.sy C).IsMap (X.sys (coef S (cong p K 1) π) A) id id (tf X ξ)) (T : Oper 1 R X S) (v) :
    (Sh.ExactFreeChains.sy C).map (X.sys (coef S (cong p K 1) π) A) id (tf X ξ) ((Oper.twistBy ξ T).ch C v) = T.ch ⟨C.W, π, A, su⟩ ((Sh.ExactFreeChains.sy C).map (X.sys (coef S (cong p K 1) π) A) id (tf X ξ) v) := by
  have e (f : GA K 1 → C.W) : locOp S (fun f => f 1) f = f := by funext a; simp [locOp]
  rw [Oper.ch_twistBy_eq_tt _ cl]
  exact EF.Op.DualOperator.tt_comm cl C T.isNat_operator_ch (C' := ⟨C.W, π, A, su⟩) f (fun f => f 1) (fun _ _ _ _ => e _) v

set_option maxHeartbeats 600000 in
omit ok full in
theorem vec_conj {M : Type} [AddCommGroup M] [Module R M] [DifferentialGrading M] (C : X.Coef 1 R S) {F : M →ₗ[R] (Sh.ExactFreeChains.sy C).Ch} {G : (Sh.ExactFreeChains.sy C).Ch →ₗ[R] M} (f : IsHom 0 F) (g : IsHom 0 G)
    (back : ∀ x, G (F x) = x) {v : M} (deg : v ∈ DifferentialGrading.X 0) (ℓ : M →ₗ[R] R) (z : ∀ x, ℓ (d x) = 0) (one : ℓ v = 1) :
    ∃ c : RankInduction₂.Vec (functionChainComplex X S C.π C.A) 0, ∀ (T : Oper 1 R X S) w, F w = T.ch C (F v) → c.val (T.1 C) = ℓ w := by
  have m := f.deg deg
  rw [add_zero] at m
  have dg : IsDifferentialGraded R (Sh.ExactFreeChains.sy C).Ch := X.valid_sys.isDifferentialGraded₂
  obtain ⟨c, h⟩ := exists_vec dg m (ℓ ∘ₗ G) (fun x => by rw [ℓ.comp_apply, ← g.comm, z]) (by rw [ℓ.comp_apply, back, one])
  refine ⟨c, fun T w e => ?_⟩
  have := h (T.ch C) (T.isHom_zero_operator_ch C)
  rw [← e, ℓ.comp_apply, back] at this
  exact (congrArg c.val (T.toHom_chainMap C)).symm.trans this

set_option maxHeartbeats 600000 in
omit ok full in
theorem vec_twist {ξ : (Af K)ˣ →* Rˣ} (cl : IsClassFn S ξ) (C : X.Coef 1 R S) {π} (f : (Sh.ExactFreeChains.sy C).IsMap (X.sys (coef S (cong p K 1) π) ∅) id id (tf X ξ))
    (g : (X.sys (coef S (cong p K 1) π) ∅).IsMap (Sh.ExactFreeChains.sy C) id id (tf X ξ⁻¹)) {v} (deg : v ∈ DifferentialGrading.X (M := (Sh.ExactFreeChains.sy C).Ch) 0) (ℓ : (Sh.ExactFreeChains.sy C).Ch →ₗ[R] R) (z : ∀ x, ℓ (d x) = 0) (one : ℓ v = 1) :
    ∃ c : RankInduction₂.Vec (functionChainComplex X S π ∅) 0, ∀ T, c.val (Oper.on T π ∅) = ℓ ((Oper.twistBy ξ T).ch C v) := by
  have su : X.IsSupp S ∅ := fun _ h => h.elim
  obtain ⟨c, h⟩ := vec_conj X ⟨C.W, π, ∅, su⟩ (f.isHom X.valid_sys X.valid_sys) (g.isHom X.valid_sys X.valid_sys) (EF.Op.DualOperator.map_twistFun_inv_map_twistFun X.valid_sys f g) deg ℓ z one
  simp only [Oper.on, dif_pos su]
  exact ⟨c, fun T => h T _ (tw_comm X cl C su f T v)⟩

set_option maxHeartbeats 500000 in
theorem exists_stage {ξ : (Af K)ˣ →* Rˣ} (cl : IsClassFn S ξ) : ∃ m : Oper 1 R X S → R, (∀ T r, IsSc (Oper.twistBy ξ T) r → m T = r) ∧
    (∀ v ∉ S, ∀ k T, ∀ U ∈ [T * Oper.hecke X S v k, Oper.hecke X S v k * T], m U = (if k = 0 then 1 else if k = 1 then -(ξ (unif v))⁻¹.val else 0) * m T) ∧
    ∀ δ : Fin 1 → (Af K)ˣ →* Rˣ, (∀ a, δ 0 (part S a) = (ξ (part S a))⁻¹) → ∃ c : RankInduction₂.Vec (functionChainComplex X S (X.principalSeriesAt R S δ) ∅) 0, ∀ T, c.val (T.on _ _) = m T := by
  obtain ⟨v, deg, one, inv⟩ := exists_avg X ok full
  refine ⟨fun T => mass R X S (ac (Oper.twistBy ξ T) v), fun T r h => (isSc_iff.1 h v).trans (by rw [one, mul_one]), fun w hw k T => ?_, fun δ e => ?_⟩
  · have t : Oper.twistBy ξ (Oper.hecke X S w k : Oper 1 R X S) = (ξ (unif w))⁻¹.val ^ k • Oper.hecke X S w k := by
      conv_rhs => rw [← Oper.twistBy_hecke ok.lev cl, map_smul, smul_smul, ← mul_pow, Units.inv_mul, one_pow, one_smul]
    have i := inv _ (big ok (Oper.twistBy ξ T))
    simp only [LinearMap.comp_apply] at i
    simp only [List.forall_mem_cons, map_mul, t, map_smul, ac_hecke ok hw, Module.End.mul_apply, LinearMap.smul_apply, i, mass_tr X ok]
    generalize mass R X S (ac _ v) = z
    obtain _ | _ | k := k <;> simp
  have f := isMap_twistFn X (a := 1) (b := ξ⁻¹) cl fun _ => inv_mul_cancel _
  have g := isMap_twistFn X (a := ξ⁻¹) (b := 1) (ψ := ξ⁻¹) (Pat.cls_comp cl Inv.inv) fun _ => one_mul _
  rw [← ord_eq X e] at f g
  simp only [ac_eq]
  exact vec_twist X cl (triv R X S) (π := X.principalSeriesAt R S δ) f g deg (mass R X S) (mass_d X ok) one

end ArtinAllFields.EF.Rat.CompressionRigidity.ScalarExistence
