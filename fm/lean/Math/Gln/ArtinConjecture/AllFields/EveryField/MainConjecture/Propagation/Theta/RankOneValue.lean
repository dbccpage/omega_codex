import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.EigenvalueSystem
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.Defs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Patching
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation.RankOneTheta
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter
open ArtinSoluble.L.Op (Witt)
open ArtinAllFields.Cx (Af Pl IsClassFn IsLev IsChar)
open Sh (Oper)
open Th (stageThetaOperator idelicThetaOperator)
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {𝔫 : Sh.Num F} {B : L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫)
  {W A R C : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W] [CommRing A] [Algebra ℤ_[p] A] [CommRing R] [Algebra ℤ_[p] R] [CommRing C] {V : Set (Pl 𝔫.K)}

theorem on_eq {T : Oper 1 R 𝔫.X V} {Z : ∀ Ψ : Cx.OrdinaryCoefficientSystem 1 𝔫.K R R, Module.End R Ψ.Ch} (δ : Fin 1 → (Af 𝔫.K)ˣ →* Rˣ) (h : ∀ su, T.ch ⟨R, 𝔫.X.principalSeriesAt R V δ, ∅, su⟩ = Z _) :
    T.on (𝔫.X.principalSeriesAt R V δ) ∅ = (Pat.isDG_ordinaryChains 𝔫.X V δ ∅).toHom (Pat.isDG_ordinaryChains 𝔫.X V δ ∅) (Z _) := by
  have su : 𝔫.X.IsSupp V ∅ := fun _ h => h.elim
  rw [Oper.on, dif_pos su, ← Oper.toHom_chainMap, h]

theorem exists_scalar {M ω} {c : Cx.Ker 1 1 𝔫.K A} {la} (h : EF.Op.IsZeta 𝔫.X M ω c la) (lev : IsLev p V) (le : V ⊆ M) (ℓ : A →+ R) {δ : Fin 1 → (Af 𝔫.K)ˣ →* Rˣ} {e}
    (r : Rigid (hk V (𝔫.X.one V (δ 0))) e) : ∃ s, (act (δ 0) (stageThetaOperator 𝔫.X V M c la ℓ) e = 0 → s = 0) ∧
    (∀ (C : Type) [CommRing C] (z : R →+* C) (μ : _ →ₛₗ[z] C), Eigen (hk V (𝔫.X.one V (δ 0))) e μ → μ (act (δ 0) (stageThetaOperator 𝔫.X V M c la ℓ) e) = z s) ∧ IsScalar δ (stageThetaOperator 𝔫.X V M c la ℓ) s := by
  obtain ⟨s, a, b, k⟩ := r.exists_scalar 𝔫.X.valid_sys.isDifferentialGraded₂ (h.isHom ℓ (Pat.RankOne₂.isOrd 𝔫.X le h.lev _)) fun v => h.hecke_comm ℓ lev le (Pat.RankOne₂.isOrd 𝔫.X le_rfl lev _) v.2 1
  rw [act_zop_eq_coeff_one h le]
  have tr (Ψ) (e : Ψ = 𝔫.X.one V (δ 0)) (dg : Ch.IsDifferentialGraded R Ψ.Ch) (T) (hT : T = dg.toHom dg (EF.Op.coeff 𝔫.X M c la ℓ Ψ)) (U : Pl 𝔫.K → _) (hU : ∀ v ∉ V, U v = dg.toHom dg (Cx.hecke v 1 Ψ))
      (y) (m : ∀ v ∉ V, y ∈ (KatzOperator.H₀ (U v)).maxGenEigenspace (-1)) : KatzOperator.H₀ T y = s • y := by
    subst e hT; exact k y fun v => by have := m v.1 v.2; rwa [hU v.1 v.2] at this
  exact ⟨s, a, b, tr _ (Pat.RankOne₂.ord_one 𝔫.X V δ ∅) _ _ (on_eq (Z := EF.Op.coeff 𝔫.X M c la ℓ) δ fun _ => congrFun (Th.ch_zop_eq_coeff h le ℓ) _)
    (fun v => (Oper.hecke 𝔫.X V v 1).on (𝔫.X.principalSeriesAt R V δ) ∅) fun v hv => on_eq (Z := Cx.hecke v 1) δ fun _ => congrFun (Oper.ch_hecke_eq_hecke_sy lev hv 1) _⟩

variable (W) in
theorem one_eq {c : ThetaCoefficientIndex F} (md : Mod 𝔬.X c.S) (j) : algebraMap W (Sh.TruncatedStageRing W j) (c.of (𝔬.one W)) = ms (𝔬.patchedTheta.op (Sh.TruncatedStageRing W j) 0 (𝔫.lev c.S 0) c) :=
  Classical.epsilon_spec (ThetaEigenvalueSystem.exists_isOne 𝔬 (IsScal.p_mem (O := W))) c md j

theorem map_ms_raw_op_eq_of_one [Algebra (Witt p) A] (nil : IsNilpotent (p : A)) {c : ThetaCoefficientIndex F} (md : Mod 𝔬.X c.S) (lev : IsLev p V) (le : V ⊆ 𝔫.lev c.S 0) (z : A →+* C) (f : W →+* C)
    (w : ∀ w : Witt p, z (algebraMap _ _ w) = f (algebraMap _ _ w)) : z (ms (𝔬.raw.op A 0 V c)) = f (c.of (𝔬.one W)) := by
  obtain ⟨_⟩ : Nonempty (Algebra ℤ_[p] C) := ⟨(f.comp (algebraMap _ _)).toAlgebra⟩
  obtain ⟨_, hf⟩ : ∃ _ : Algebra (Witt p) C, ∀ w : Witt p, f (algebraMap _ _ w) = algebraMap _ _ w := ⟨(f.comp (algebraMap _ _)).toAlgebra, fun _ => rfl⟩
  have nc : IsNilpotent (p : C) := by simpa using nil.map z
  have ad := Th.adm_fixed 𝔬 md (𝔫.isLev c.S 0) le_rfl
  have key {A : Type} [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A] (nil : IsNilpotent (p : A)) (z : A →+* C) (w : ∀ w : Witt p, z (algebraMap _ _ w) = f (algebraMap _ _ w)) {V}
      (lev : IsLev p V) (le : V ⊆ 𝔫.lev c.S 0) : z (ms (𝔬.raw.op A 0 V c)) = ms (𝔬.raw.op C 0 (𝔫.lev c.S 0) c) := by
    have := ms_eq_of_sub_null ad.lev nc (ad.push (n := 0) nil z (RingHom.ext fun a => (w a).trans (hf a)) 1 c.k)
    rw [Th.coeffReading_one, Th.coeffReading_one, Th.gop_eq_zop_ker nil, Th.push_zop_eq_zop_comp (ad.isZeta nil _ 0) le_rfl _ _ le_rfl, operatorMass_zetaOperator_map ad.lev nil (ad.isZeta nil _ 0) le_rfl] at this
    rwa [Th.op_eq, Th.op_eq, Th.gop_eq_zop_ker nil, ms_zop_level_independent lev nil (ad.isZeta nil _ 0) le]
  obtain ⟨j, k⟩ : ∃ j : ℕ, RingHom.ker f = maximalIdeal W ^ j := by
    have := IsScal.isDomain (O := W); have := IsScal.isDVR (O := W); have := IsScal.charZero (O := W)
    obtain ⟨n, e⟩ := nc
    exact exists_maximalIdeal_pow_eq_of_principal W inferInstance _ fun b => pow_ne_zero n (Nat.cast_ne_zero.2 hp.1.ne_zero) (Ideal.mem_bot.1 (b.le (by simpa using e)))
  obtain ⟨g, hg⟩ : ∃ g : Sh.TruncatedStageRing W j →+* C, ∀ a, g (algebraMap W _ a) = f a := ⟨Ideal.Quotient.lift _ f ((Ideal.pow_le_pow_right j.le_succ).trans k.ge), fun _ => rfl⟩
  have nw := Th.nil_st W (PComplete.mem_maximalIdeal p W) j
  rw [key nil z w lev le, ← hg, one_eq 𝔬 W md, ms_eq_of_sub_null ad.lev nw (Th.op_null (n := 0) 𝔬 nw md ad.lev le_rfl), key nw g (fun w => hg (algebraMap _ _ w)) ad.lev le_rfl]

end ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation.RankOneTheta
