import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.RankOneMass
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Fixed
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Duality.Eigenvalue
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.UnitDistributions
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.ArtinMap
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation.RankOneTheta.ThetaEigenvalueSystem
open Sh (Oper TruncatedStageRing)
open ArtinAllFields.Cx (Af Pl IsLev)
open ArtinSoluble.L.Op (Witt)
open IsLocalRing Filter
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra ℤ_[p] R]

section
open _root_.ArtinAllFields.Cx Ch ArtinAllFields.Zeta.RankOneChains
open ArtinAllFields.Zeta (mass)
open scoped ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients
variable {K : Type} [Field K] [NumberField K] {X : Side p K} {S : Set (Pl K)}

def Plain (T : Oper 1 R X S) : Prop := ∃ Z : ∀ Ψ : OrdinaryCoefficientSystem 1 K R R, Module.End R Ψ.Ch, ∀ π A su, T.ch ⟨R, π, A, su⟩ = Z _

theorem Plain.one : Plain (1 : Oper 1 R X S) := ⟨1, fun _ _ _ => by rw [map_one]; rfl⟩
theorem Plain.mul {T U : Oper 1 R X S} : Plain T → Plain U → Plain (T * U) := fun ⟨Y, a⟩ ⟨Z, b⟩ => ⟨Y * Z, fun _ _ _ => by rw [map_mul, Pi.mul_apply, a, b]; rfl⟩

theorem vec_of {M : Type} [AddCommGroup M] [Module R M] [DifferentialGrading M] (h : IsDifferentialGraded R M) {x : M} (ℓ : M →ₗ[R] R) (z : ∀ x, ℓ (d x) = 0) (one : ℓ x = 1) (m : x ∈ DifferentialGrading.X (-0)) (cy : d x = 0) :
    ∃ y : RankInduction₂.Vec h.cx 0, ∀ T : Module.End R M, IsHom 0 T → y.val (h.toHom h T) = ℓ (T x) := by
  obtain ⟨v, rfl⟩ : ∃ v, h.val 0 v = x := ⟨⟨x, m⟩, rfl⟩
  refine ⟨⟨v, ℓ ∘ₗ h.val 0, h.val_injective (by rw [h.val_d rfl, cy, map_zero]), LinearMap.ext fun y => ?_, one⟩, fun T k => congrArg ℓ (h.val_toHom h k ..)⟩
  exact (congrArg ℓ (h.val_d (by omega) y)).trans (z _)

variable (lev : IsLev p S) (nil : IsNilpotent (p : R))
include lev nil

theorem mass_one₂ : ms (1 : Oper 1 R X S) = 1 := by rw [operatorMass_eq_mass_act, map_one]; exact mass_gen X (admissible_trivial_char lev nil) _ _

variable (X) in
theorem exists_vec (δ : Fin 1 → (Af K)ˣ →* Rˣ) (e : δ = fun _ => 1) :
    ∃ y : RankInduction₂.Vec (Sh.functionChainComplex X S (X.principalSeriesAt R S δ) ∅) 0, ∀ T : Oper 1 R X S, Plain T → y.val (T.on _ _) = ms T := by
  subst e
  have ok := admissible_trivial_char (R := R) lev nil
  have tr (Ψ : OrdinaryCoefficientSystem 1 K R R) (e : Ψ = X.one S 1) (dg : IsDifferentialGraded R Ψ.Ch) : ∃ y : RankInduction₂.Vec dg.cx 0, ∀ Z : ∀ Ψ : OrdinaryCoefficientSystem 1 K R R, Module.End R Ψ.Ch, IsHom 0 (Z Ψ) →
      y.val (dg.toHom dg (Z Ψ)) = mass R X S (Z _ (gen X S 1 1 [default])) := by
    subst e
    exact (vec_of dg (x := gen X S 1 1 [default]) _ (mass_d X ok) (mass_gen X ok _ _) (Sys.of_mem rfl)
      (by rw [d_gen X ok]; exact (ArtinSoluble.Z.K.cob_congr fun t _ e => Sys.of_eq_zero (.inl (by simpa using e))).trans ArtinSoluble.Z.K.cob_zero)).imp fun _ h _ => h _
  refine (tr _ (Pat.RankOne₂.ord_one X S (fun _ => 1) ∅) X.valid_sys.isDifferentialGraded₂).imp fun y h T ⟨Z, e⟩ => ?_
  have su : X.IsSupp S ∅ := fun _ h => h.elim
  rw [Oper.on, dif_pos su, ← Oper.toHom_chainMap, e, operatorMass_eq_mass_act, act_eq rfl, e (X.principalSeriesAt R S fun _ => 1) .univ fun _ _ _ _ => trivial]
  exact h Z ((congrArg (fun f : Module.End R _ => IsHom 0 f) (e _ ∅ su)).mp (Oper.isHom_zero_operator_ch T _))

theorem ms_hecke_mul_eq_coeff_mul {v} (hv : v ∉ S) (k) (T : Oper 1 R X S) : ms (Oper.hecke X S v k * T) = (1 - .X : Polynomial R).coeff k * ms T := by
  obtain _ | _ | k := k
  · simp [MC.OperatorDuality.hecke_zero lev hv]
  · rw [operatorMass_eq_mass_act, map_mul, (act_eq (Oper.ch_hecke_eq_hecke_sy lev hv 1)).trans (hk_eq X (admissible_trivial_char lev nil) ⟨v, hv⟩), Module.End.mul_apply, LinearMap.neg_apply, LinearMap.map_neg,
      mass_tr X (admissible_trivial_char lev nil), ← operatorMass_eq_mass_act]
    simp [Polynomial.coeff_one]
  · rw [MC.OperatorDuality.hecke_big lev hv (by omega)]; simp [Polynomial.coeff_one, Polynomial.coeff_X]
end

variable {E : ArtinSoluble.ImagQuad p} {F : Fld E} {𝔫 : Sh.Num F} {B : ArtinSoluble.L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫) [Algebra (Witt p) R] {c : ThetaCoefficientIndex F} {V : Set (Pl 𝔫.K)}

section
variable (nil : IsNilpotent (p : R)) (md : Mod 𝔬.X c.S) (lev : IsLev p V) (le : V ⊆ 𝔫.lev c.S 0)
include nil md lev le

theorem plain_raw_op : Plain (𝔬.raw.op R 0 V c) := by
  rw [Th.op_eq, Th.gop_eq_zop_ker nil]
  exact ⟨EF.Op.coeff 𝔫.X _ _ _ _, fun _ _ _ => congrFun (Th.ch_zop_eq_coeff ((Th.adm_fixed 𝔬 md lev le).isZeta nil _ 0) le _) _⟩

theorem map_mass₂ {C : Type} [CommRing C] [Algebra ℤ_[p] C] [Algebra (Witt p) C] (z : R →+* C) (w : ∀ w : Witt p, z (algebraMap _ _ w) = algebraMap _ _ w) :
    z (ms (𝔬.raw.op R 0 V c)) = ms (𝔬.raw.op C 0 (𝔫.lev c.S 0) c) := by
  have ad := Th.adm_fixed 𝔬 md (𝔫.isLev c.S 0) le_rfl
  have := ms_eq_of_sub_null ad.lev (by simpa using nil.map z) (ad.push (n := 0) nil z (RingHom.ext w) 1 c.k)
  rw [Th.coeffReading_one, Th.coeffReading_one, Th.gop_eq_zop_ker nil, Th.push_zop_eq_zop_comp (ad.isZeta nil _ 0) le_rfl _ _ le_rfl, operatorMass_zetaOperator_map ad.lev nil (ad.isZeta nil _ 0) le_rfl] at this
  rwa [Th.op_eq, Th.op_eq, Th.gop_eq_zop_ker nil, ms_zop_level_independent lev nil (ad.isZeta nil _ 0) le]
end

variable [ArtinSoluble.CA.IsCNL R] (pm : (p : R) ∈ maximalIdeal R) {Θ : Sys F R}

def IsOne (Θ : Sys F R) : Prop := ∀ c : ThetaCoefficientIndex F, Mod 𝔬.X c.S → ∀ j, algebraMap R (TruncatedStageRing R j) (c.of Θ) = ms (𝔬.patchedTheta.op (TruncatedStageRing R j) 0 (𝔫.lev c.S 0) c)

include pm
theorem ms_zet_op_eq_ms_raw_op (md : Mod 𝔬.X c.S) (j) : ms (𝔬.patchedTheta.op (TruncatedStageRing R j) 0 (𝔫.lev c.S 0) c) = ms (𝔬.raw.op (TruncatedStageRing R j) 0 (𝔫.lev c.S 0) c) :=
  ms_eq_of_sub_null (𝔫.isLev _ 0) (Th.nil_st R pm j) (Th.op_null (n := 0) 𝔬 (Th.nil_st R pm j) md (𝔫.isLev _ 0) le_rfl)

omit pm in
open ArtinAllFields.EF.Op.BoundaryOperators (st_eq) in
theorem exists_lim (v : ∀ j, TruncatedStageRing R j) (e : ∀ i j (φ : TruncatedStageRing R j →+* TruncatedStageRing R i), (∀ x, φ (algebraMap R _ x) = algebraMap R _ x) → φ (v j) = v i) : ∃ a, ∀ j, algebraMap R _ a = v j := by
  choose x hx using fun j => (Ideal.Quotient.mk_surjective (v j) : ∃ x, algebraMap R (TruncatedStageRing R j) x = v j)
  have k {i j} (le : i ≤ j) : algebraMap R _ (x j) = v i := by
    rw [← e i j (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ le))) fun _ => rfl, ← hx]; rfl
  obtain ⟨a, ha⟩ := IsPrecomplete.prec' (I := maximalIdeal R) x fun {i j} le => by
    simpa [SModEq.sub_mem] using Ideal.pow_le_pow_right i.le_succ (st_eq.1 ((k le_rfl).trans (k le).symm))
  exact ⟨a, fun j => (st_eq.2 (by simpa [SModEq.sub_mem] using ha (j + 1))).symm.trans (k j.le_succ)⟩

theorem exists_isOne : ∃ Θ : Sys F R, IsOne 𝔬 Θ := by
  suffices ∀ S, Mod 𝔬.X S → ∃ θ : 𝔸 R S.LevelClassGroup, ∀ U g k j, algebraMap R (TruncatedStageRing R j) (co θ U g k) = ms (𝔬.raw.op (TruncatedStageRing R j) 0 (𝔫.lev S 0) ⟨S, U, g, k⟩) by
    choose! Θ h using this
    exact ⟨Θ, fun c md j => (h _ md _ _ _ j).trans (ms_zet_op_eq_ms_raw_op 𝔬 pm md j).symm⟩
  intro S md
  have nil := Th.nil_st R pm
  have lev := 𝔫.isLev S 0
  choose a ha using fun U g k => exists_lim (fun j => ms (𝔬.raw.op (TruncatedStageRing R j) 0 (𝔫.lev S 0) ⟨S, U, g, k⟩)) fun i j φ e =>
    map_mass₂ (c := ⟨S, U, g, k⟩) 𝔬 (nil j) md lev le_rfl φ fun w => e (algebraMap _ _ w)
  have eq (j) (U : OpenSubgroup S.LevelClassGroup) (g k) : 𝔬.raw.op (TruncatedStageRing R j) 0 (𝔫.lev S 0) ⟨S, U, g, k⟩ =
      Th.idelicThetaOperator 𝔬 _ 0 _ (𝔫.lev S 0) (fun a => ((𝔫.limCl S fun _ => a : S.LevelClassGroup) : S.LevelClassGroup ⧸ U.toSubgroup) = (g : S.LevelClassGroup)) (LaurentRing₃.coeff k) := by
    simp only [Th.op_eq, QuotientGroup.eq_iff_div_mem]; rfl
  have (U : OpenSubgroup S.LevelClassGroup) := Fintype.ofFinite (S.LevelClassGroup ⧸ U.toSubgroup)
  refine (Th.exists_meas (fun U q => a U q.out) (fun U q j => ?_) fun U V s q k h => ?_).imp fun θ h U g k j => by rw [h, ha, eq, eq, QuotientGroup.out_eq']
  · obtain ⟨e, o⟩ := ArtinSoluble.IsFiniteZpModule.exists_pow_mem U
    obtain ⟨δ, ch, one⟩ : ∃ δ : Fin 1 → _ →* (TruncatedStageRing R j)ˣ, ArtinAllFields.Cx.IsChar p (𝔫.lev S 0) δ ∧ δ = fun _ => 1 :=
      haveI := ArtinSoluble.PComplete.of_mem _ pm; ⟨_, Th.isChar (n := 0) (O := R) (δ := 1) 𝔫 md.fixed (by simp) j, by simp⟩
    obtain ⟨k₀, z⟩ := Th.exists_polar_htpy_on_flagged_zero 𝔬 _ ch e
    obtain ⟨y, hy⟩ := exists_vec 𝔫.X lev (nil j) δ one
    refine (eventually_lt_atBot k₀).mono fun k lt => Th.mem_of_st ((ha ..).trans ?_)
    rw [← hy _ (plain_raw_op (c := ⟨S, U, _, k⟩) 𝔬 (nil j) md lev le_rfl), Th.val_htpy y (z _ (Th.raw_op_mem_polar (n := 0) (c := ⟨S, U, _, k⟩) 𝔬 _ md lev le_rfl (e := e) o lt))]
  refine EF.Op.BoundaryOperators.eq_of_st (x := a V q.out k) (y := ∑ x ∈ s, a U x.out k) (.id R) fun j _ _ φ _ => congrArg φ ?_
  simp only [map_sum, ha, eq, QuotientGroup.out_eq']
  rw [← map_sum, ← (Th.adm_fixed (c := ⟨S, U, 1, k⟩) 𝔬 md lev le_rfl).sum (nil j) _ (Th.cls_fixed 𝔫 md.fixed U) s]
  simp only [h]

theorem isEig (h : IsOne 𝔬 Θ) : 𝔬.patchedTheta.IsEig (n := 0) (Q := Gal.wildLev F) 1 1 Θ := by
  refine (Th.isEig_zet_iff_isEig_raw 𝔬 pm).2 ⟨0, by simp, fun j => ?_⟩
  have nil := Th.nil_st R pm j
  have lev := 𝔫.isLev (Gal.wildLev F) 0
  refine (exists_vec 𝔫.X lev nil _ (by simp)).imp fun y hy w c md => ?_
  refine (fun T r (h : Plain T ∧ ms T = r) => (hy T h.1).trans h.2) _ _ ?_
  induction w with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_mul]
    obtain _ | c := c
    · exact ⟨.one, mass_one₂ lev nil⟩
    have m : Mod 𝔬.X c.S := ⟨le_sup_left.trans (md c rfl).1, (md c rfl).2⟩
    have le := 𝔫.lev_mono _ (le_sup_right.trans (md c rfl).1) 0
    exact ⟨plain_raw_op 𝔬 nil m lev le, (map_mass₂ 𝔬 nil m lev le (.id _) fun _ => rfl).trans ((h c m j).trans (ms_zet_op_eq_ms_raw_op 𝔬 pm m j)).symm⟩
  | cons a w ih =>
    have hv : 𝔫.pl a.1.1 0 ∉ 𝔫.lev (Gal.wildLev F) 0 := fun m => a.1.2.2 <| by
      obtain ⟨u, e⟩ := EF.Op.EulerCycleRatio.RatioDeterminant.exists_eq_pr_of_isFixed 𝔫 a.1.2.1
      rw [e, EF.Op.EulerCycleRatio.RatioDeterminant.pl_pr_eq_self] at m
      exact e ▸ (EF.Op.EulerCycleRatio.RatioDeterminant.mem_level_iff₂ (S := Gal.wildLev F) 𝔫 fun w m => Th.X_fixed 𝔬 w (𝔬.X.isLevel.2 m)).1 m
    simp only [List.map_cons, List.prod_cons, mul_assoc]
    refine ⟨.mul ⟨ArtinAllFields.Cx.hecke _ a.2, fun _ _ _ => congrFun (Oper.ch_hecke_eq_hecke_sy lev hv _) _⟩ ih.1, (ms_hecke_mul_eq_coeff_mul lev nil hv _ _).trans ((congrArg₂ (· * ·) ?_ ih.2).trans (map_mul ..).symm)⟩
    rw [← Polynomial.coeff_map]; congr 1; simp [Matrix.charpolyRev]

end ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation.RankOneTheta.ThetaEigenvalueSystem
