import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.RankOneCyclic
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Stage
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical TensorProduct
namespace ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation.RankOneTheta
open Sh _root_.ArtinAllFields.Cx Ch Function
open ArtinAllFields.Zeta (latOne mass)
open ArtinAllFields.Zeta.RankOneChains
open scoped ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients
open Th (stageThetaOperator ch_zop_eq_coeff)
open ArtinAllFields.EF.Op (coeff)
variable {p : ℕ} [hp : Fact p.Prime] {K A R C : Type} [Field K] [NumberField K] [CommRing A] [CommRing R] [CommRing C] [Algebra ℤ_[p] A] [Algebra ℤ_[p] R] [Algebra ℤ_[p] C]
  {X : Side p K} {S M : Set (Pl K)} {χ : (Af K)ˣ →* Rˣ} {ω : Kˣ →* A} {c : Ker 1 1 K A} {la : (Af K)ˣ → A}

variable (χ) in
def act : Oper 1 R X S →ₐ[R] Module.End R (X.one S χ).Ch :=
  (Pi.evalAlgHom R _ (⟨R, X.principalSeriesAt R S fun _ => χ, .univ, fun _ _ _ _ => trivial⟩ : X.Coef 1 R S)).comp Oper.ch

theorem act_eq {T : Oper 1 R X S} {Z} (h : T.ch = Z) : act χ T = Z ⟨R, X.principalSeriesAt R S fun _ => χ, .univ, fun _ _ _ _ => trivial⟩ := h ▸ rfl

theorem act_zop_eq_coeff_one (h : EF.Op.IsZeta X M ω c la) (le : S ⊆ M) (ℓ : A →+ R) : act χ (stageThetaOperator X S M c la ℓ) = coeff X M c la ℓ (X.one S χ) := act_eq (ch_zop_eq_coeff h le ℓ)

theorem act_null {T U : Oper 1 R X S} (h : (T - U).Null) : Ch.Htpy R 0 (act χ T) (act χ U) :=
  let ⟨_, _, k⟩ := Oper.null_sub.1 h; ⟨_, k ⟨R, X.principalSeriesAt R S fun _ => χ, .univ, fun _ _ _ _ => trivial⟩⟩

def ms : Oper 1 R X S →ₗ[R] R := mass R X S ∘ₗ (act 1).toLinearMap.flip (gen X S 1 1 [default])

theorem operatorMass_eq_mass_act (T : Oper 1 R X S) : ms T = mass R X S (act 1 T (gen X S 1 1 [default])) := rfl

section
variable (lev : IsLev p S) (nil : IsNilpotent (p : R))
include lev nil

theorem admissible_trivial_char : Ok p S (1 : (Af K)ˣ →* Rˣ) := ⟨lev, nil, fun _ => .const 1⟩

theorem ms_eq_of_sub_null {T U : Oper 1 R X S} (h : (T - U).Null) : ms T = ms U := by
  rw [operatorMass_eq_mass_act, operatorMass_eq_mass_act]
  exact Big.htpy (μ := mass R X S) ⟨mass_d X (admissible_trivial_char lev nil), fun _ n _ => mass_deg X (admissible_trivial_char lev nil) n⟩ X.valid_sys.isDifferentialGraded₂ (act_null h) _

variable (h : EF.Op.IsZeta X M ω c la) (le : S ⊆ M) (ℓ : A →+ R)
include h le

theorem operatorMass_zetaOperator_map (z : R →+* C) : ms (stageThetaOperator X S M c la (z.toAddMonoidHom.comp ℓ)) = z (ms (stageThetaOperator X S M c la ℓ)) := by
  have ok := admissible_trivial_char lev nil
  have e (x) : z ((1 : (Af K)ˣ →* Rˣ) (Cx.part S x)) = (1 : (Af K)ˣ →* Cˣ) (Cx.part S x) := z.map_one
  rw [operatorMass_eq_mass_act, operatorMass_eq_mass_act, act_zop_eq_coeff_one h le, act_zop_eq_coeff_one h le, ← chg_gen X ok e,
    h.change ℓ (Pat.RankOne₂.isOrd X le h.lev 1) (Pat.RankOne₂.isOrd X le h.lev 1) (ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients.isChange X ok e)]
  generalize coeff X M c la ℓ (X.one S 1) _ = x
  revert x
  refine gen_ind X ok (fun a c s => ?_) fun x y a b => by simp only [LinearMap.map_add, z.map_add, a, b]
  rw [LinearMap.map_smulₛₗ, chg_gen X ok e, LinearMap.map_smul, LinearMap.map_smul, mass_gen X ok, mass_gen X (ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients.isRankOneCharacter_map ok e)]
  split_ifs <;> simp

theorem ms_zop_level_independent : ms (stageThetaOperator X S M c la ℓ) = ms (stageThetaOperator X M M c la ℓ) := by
  have ok := admissible_trivial_char lev nil
  obtain ⟨φ, m, e⟩ := ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients.exists_sum X ok (admissible_trivial_char h.lev nil) le
  have g (a s) : Sys.map _ (X.one M 1) id (locOp M φ) (gen X S (1 : _ →* Rˣ) a s) = gen X M 1 a s := by
    rw [ArtinAllFields.Zeta.RankOneChains.gen, m.map_of (ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients.delta_mem X ok a), e, ArtinAllFields.Zeta.RankOneChains.gen, List.map_id]
  have k := ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients.gen_ext X ok (mass R X S) (mass R X M ∘ₗ Sys.map _ _ id (locOp M φ)) fun a s => by
    rw [mass_gen X ok, LinearMap.comp_apply, g, mass_gen X (admissible_trivial_char h.lev nil)]
  rw [operatorMass_eq_mass_act, operatorMass_eq_mass_act, act_zop_eq_coeff_one h le, act_zop_eq_coeff_one h le_rfl, k, ← g]
  exact (congrArg (mass R X M) (LinearMap.congr_fun (h.natural ℓ (Pat.RankOne₂.isOrd X le h.lev 1) (Pat.RankOne₂.isOrd X le_rfl h.lev 1) le_rfl m) _)).symm
end

variable {z : R →+* C} {ψ : (Af K)ˣ →* Cˣ}

variable (ψ) in
structure Dens (μ : (X.one S χ).Ch →ₛₗ[z] C) : Prop where
  big : Big (LinearMap.ker μ)
  val : ∀ a s, μ (gen X S χ a s) = ψ (Cx.part Sᶜ (X.cls a)) * if s.length = 1 then 1 else 0
  const : ∀ {A : Type} [CommRing A] [Algebra ℤ_[p] A] {M ω} {c : Ker 1 1 K A} {la}, EF.Op.IsZeta X M ω c la → S ⊆ M → ∀ (ℓ : A →+ R) (w : C), (∀ x, la x ≠ 0 → ψ x = w) →
    μ (act χ (stageThetaOperator X S M c la ℓ) (gen X S χ 1 [default])) = w * z (ms (stageThetaOperator X S M c la ℓ))

theorem exists_tensor (ℓ : A →+ C) : ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℤ_[p] B) (i : A →+* B) (j : C → B) (l : B →+ C), l.comp i.toAddMonoidHom = ℓ ∧ ∀ c b, l (j c * b) = c * l b := by
  refine ⟨A ⊗[ℤ] C, inferInstance, inferInstance, Algebra.TensorProduct.includeLeftRingHom, (1 ⊗ₜ ·), (TensorProduct.lift (LinearMap.mul ℤ C ∘ₗ ℓ.toIntLinearMap)).toAddMonoidHom,
    by ext; simp, fun c b => ?_⟩
  induction b <;> simp_all [mul_add, mul_left_comm]

variable (ok : Ok p S χ)
include ok

variable (X) in
theorem exists_dens (cl : IsClassFn S ψ) (e : ∀ x, z (χ (Cx.part S x)) = ψ (Cx.part S x)) : ∃ μ : (X.one S χ).Ch →ₛₗ[z] C, Dens ψ μ := by
  have ok' := ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients.isRankOneCharacter_map ok e
  have o := admissible_trivial_char ok.lev ok'.nil
  have m : (X.one S ψ).IsMap (X.one S 1) id id (X.twist fun x => (ψ x).1) := by
    simpa only [one_mul] using X.isMap_twist (δ := fun _ : Fin 1 => 1) (A := .univ) (W := C) cl
  have tg (ℓ s) : (X.one S ψ).map (X.one S 1) id (X.twist fun x => (ψ x).1) (gen X S ψ ℓ s) = (ψ (Cx.part Sᶜ (X.cls ℓ))).1 • gen X S 1 ℓ s := by
    rw [ArtinAllFields.Zeta.RankOneChains.gen, m.map_of (ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients.delta_mem X ok' ℓ),
      ArtinAllFields.Zeta.RankOneChains.gen, List.map_id, ← ((X.one S 1).isCo_of.lin s).smul _ _ (ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients.delta_mem X o ℓ)]
    refine congrArg _ (funext fun a => ?_)
    obtain ⟨u, rfl⟩ := mul_left_surjective ℓ a
    simp only [Side.twist, ArtinAllFields.Zeta.RankOneChains.delta, Pi.smul_apply, inv_mul_cancel_left, smul_eq_mul]
    split_ifs with k
    swap; simp only [mul_zero]
    have := cl.unram (Cx.part Sᶜ (X.cls ℓ)) _ ((ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients.mem_latOne X ok.lev).1 k)
    rw [← map_mul, ← map_mul] at this
    refine Eq.trans ?_ ((congrArg Units.val this).trans (mul_one _).symm)
    rw [MonoidHom.inv_apply, Units.mul_inv_eq_iff_eq_mul, ← Units.val_mul, ← map_mul, mul_comm (Cx.part _ _), part_mul_compl]
  have hom : IsHom 0 _ := (m.isHom X.valid_sys X.valid_sys).comp (isHom_chg X ok e)
  refine ⟨(mass C X S ∘ₗ (X.one S ψ).map _ id (X.twist fun x => (ψ x).1)).comp (chg X S χ z ψ), ⟨fun x => (congrArg (mass C X S) (hom.comm x)).symm.trans (mass_d X o _),
    fun i n x k => mass_deg X o (by omega) (hom.deg k)⟩, fun ℓ s => ?_, fun {A _ _ M ω c la} h le ℓ w hw => ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, chg_gen X ok e, tg, LinearMap.map_smul, mass_gen X o, smul_eq_mul]
  have ord := Pat.RankOne₂.isOrd (R := C) X le h.lev
  obtain ⟨B, _, _, i, j, l, li, lj⟩ := exists_tensor (p := p) (z.toAddMonoidHom.comp ℓ)
  have cj := Pat.cls_comp (Pat.RankOne₂.cls_mono cl le) (j ·.1)
  have tw := (h.map i).twist l (ord 1) (ord ψ) (ξ := (Units.coeHom _).comp ψ) (Pat.cls_comp (Pat.RankOne₂.cls_mono cl le) Units.val) cj (fun _ => lj _) m
  have sm := congrArg (act 1) (Th.zop_smul_eq_comp_mulLeft (h.map i) le l (j w))
  rw [show l.comp (.mulLeft (j w)) = w • l from AddMonoidHom.ext (lj w), (Th.isLinearMap_zop (h.map i) le).map_smul, map_smul, act_zop_eq_coeff_one (h.map i) le,
    act_zop_eq_coeff_one (la := j w • (i ∘ la)) (ω := i.toMonoidHom.comp ω) (by have := (h.map i).mul (Pat.cls_const (j w)) 1; simp only [mul_one] at this; exact this) le] at sm
  rw [show i ∘ la * _ = j w • (i ∘ la) from funext fun x => ?_, sm, h.coeff_map (ord 1), h.coeff_map (ord ψ), li] at tw
  swap; by_cases k : la x = 0; simp [k]; simp [hw x k, mul_comm]
  rw [← operatorMass_zetaOperator_map ok.lev ok.nil h le, operatorMass_eq_mass_act, act_zop_eq_coeff_one h le, act_zop_eq_coeff_one h le, LinearMap.comp_apply, LinearMap.comp_apply,
    ← h.change ℓ (Pat.RankOne₂.isOrd X le h.lev χ) (ord ψ) (ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients.isChange X ok e), chg_gen X ok e, ← smul_eq_mul, ← LinearMap.map_smul]
  have := LinearMap.congr_fun tw (gen X S ψ 1 [default])
  simp only [show ⇑((Units.coeHom C).comp ψ) = fun x => (ψ x).1 from rfl, LinearMap.comp_apply, tg, MonoidHom.map_one, Units.val_one, one_smul] at this
  exact congrArg _ this.symm

variable {μ : (X.one S χ).Ch →ₛₗ[z] C} (h : Dens ψ μ)
include h

theorem Dens.hk (v) : ∀ x, μ (hk S (X.one S χ) v x) = -(ψ (unif v.1)).1 * μ x := by
  rw [hk_eq X ok]
  refine gen_ind X ok (fun a c s => ?_) fun x y a b => by simp only [LinearMap.map_add, mul_add, a, b]
  rw [LinearMap.map_smul, μ.map_smulₛₗ, μ.map_smulₛₗ, LinearMap.neg_apply, μ.map_neg, tr_gen X ok, h.val, h.val, X.cls.map_mul, MonoidHom.map_mul, KatzOperator.cls_shift X ok.lev v.2, ψ.map_mul]
  simp only [smul_eq_mul, Units.val_mul]; ring

omit ok in
theorem Dens.one : μ (gen X S χ 1 [default]) = 1 := by simp [h.val]

end ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation.RankOneTheta
