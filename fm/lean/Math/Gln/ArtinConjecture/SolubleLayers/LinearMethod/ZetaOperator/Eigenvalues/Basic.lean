import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.CohomologyClasses
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Adeles
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op.ZetaEigenvalues
open Z.K (cob cob_add cob_smul cob_zero cob_apply map_cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open C.Rec (Pole M)
open Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}
  {K : IntermediateField ℚ Qb} [NumberField K] [Algebra k K] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ}
  {R δ δ' : Type} [CommRing R] [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ'] (X : Frame Q K 𝒦) {𝒱 : Weight N} {w : AllEmbeddings 𝒦 → ℤ} {s : Bool} {U U₁ : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {hU : IsNeat U} {ϰ : U →* ℂ_[p]ˣ}
  {S : Set (RamanujanSelberg.Pl K)} {χ : (FiniteAdeles₈ K)ˣ →ₜ* ℂ_[p]ˣ} {Φ : ∀ v, GL (Fin N) (𝒦 v) → ℂ_[p]}
open AdelicRules

def coboundaryLinearMap : AdelicCochain K N R δ →ₗ[R] AdelicCochain K N R δ := ⟨⟨cob, fun _ _ => funext fun _ => cob_add⟩, fun r _ => funext fun _ => cob_smul r⟩

def co (L : Level K N R δ) : Submodule R (AdelicCochain K N R δ) where
  carrier := {η | L.IsCo η}
  zero_mem' := ⟨rfl, by simp, by simp⟩
  add_mem' a b := ⟨by simp [a.1, b.1], by simp [a.2, b.2], fun _ _ _ => by simp [a.3, b.3, add_vecMul]⟩
  smul_mem' _ _ a := ⟨by simp [a.1], by simp [a.2], fun _ _ _ => by simp [a.3, smul_vecMul]⟩

def cx (V : GL (Fin N) K →* Matrix δ δ ℂ) (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) : Submodule ℂ (AdelicCochain K N ℂ δ) where
  carrier := {η | IsComplexCochain V U η}
  zero_mem' := ⟨rfl, by simp, by simp⟩
  add_mem' a b := ⟨by simp [a.1, b.1], by simp [a.2, b.2, add_vecMul], by simp +contextual [a.3, b.3]⟩
  smul_mem' _ _ a := ⟨by simp [a.1], by simp [a.2, smul_vecMul], by simp +contextual [a.3]⟩

def bd (L : Level K N R δ) : Submodule R (AdelicCochain K N R δ) := (co L).map coboundaryLinearMap

def capBilinearMap₂ (f : Chain K N) : Ker K N R δ δ' →ₗ[R] AdelicCochain K N R δ' →ₗ[R] AdelicCochain K N R δ := by
  refine .mk₂ R (cap f) ?_ ?_ ?_ ?_ <;> intro r _ _ <;> funext s a <;> obtain ⟨_, _, _, _, _, -, e⟩ := exists_cap_eq f s <;>
    simp only [Pi.add_apply, Pi.smul_apply, e, add_vecMul, vecMul_add, smul_add, Finset.sum_add_distrib, smul_vecMul, vecMul_smul,
      Finset.smul_sum] <;> simp only [smul_comm r]

def tr (x : FiniteAdelicGeneralLinear₂ K N) : AdelicCochain K N R δ →ₗ[R] AdelicCochain K N R δ := ⟨⟨fun η t a => η t (a * x), fun _ _ => rfl⟩, fun _ _ => rfl⟩

@[simp] theorem tr_apply (x : FiniteAdelicGeneralLinear₂ K N) (η : AdelicCochain K N R δ) (t a) : tr x η t a = η t (a * x) := rfl

theorem cob_tr (x : FiniteAdelicGeneralLinear₂ K N) (η : AdelicCochain K N R δ) : cob (tr x η) = tr x (cob η) := by funext t a; rw [tr_apply, cob_apply, cob_apply]; rfl

theorem tr_mem {L : Level K N R δ} {x : FiniteAdelicGeneralLinear₂ K N} (c : ∀ y, y * x = x * y) {η} (h : η ∈ bd L) : tr x η ∈ bd L := by
  obtain ⟨θ, h, rfl⟩ := h
  refine ⟨tr x θ, ⟨funext fun _ => congrFun h.1 _, fun γ t a => by simp [mul_assoc, h.2], fun u t a => ?_⟩, cob_tr x θ⟩
  rw [tr_apply, mul_assoc, c, ← mul_assoc]; exact h.3 ..

theorem scalar_comm (b : (FiniteAdeles₈ K)ˣ) (y : FiniteAdelicGeneralLinear₂ K N) : y * GeneralLinearGroup.scalar _ b = GeneralLinearGroup.scalar _ b * y :=
  Units.ext (scalar_commute _ (Commute.all _) _).symm

theorem nebentypusIndicator_of_mem₂ {ϰ : U →* Rˣ} {a} (h : a ∈ U) : nebentypusIndicator U ϰ a = (ϰ ⟨a, h⟩)⁻¹.val := Subtype.val_injective.extend_apply _ _ (⟨a, h⟩ : U)

theorem nebentypusIndicator_of_not_mem {ϰ : U →* Rˣ} {a} (h : a ∉ U) : nebentypusIndicator U ϰ a = 0 := Function.extend_apply' _ _ _ fun ⟨u, e⟩ => h (e ▸ u.2)

@[simp] theorem nebentypusIndicator_one {ϰ : U →* Rˣ} : nebentypusIndicator U ϰ 1 = 1 := (nebentypusIndicator_of_mem₂ U.one_mem).trans (show (ϰ 1)⁻¹.val = 1 by simp)

theorem nebentypusIndicator_mul₂ {ϰ : U →* Rˣ} {a b} (h : a ∈ U ∨ b ∈ U) : nebentypusIndicator U ϰ (a * b) = nebentypusIndicator U ϰ a * nebentypusIndicator U ϰ b := by
  by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
  · rw [nebentypusIndicator_of_mem₂ ha, nebentypusIndicator_of_mem₂ hb, nebentypusIndicator_of_mem₂ (mul_mem ha hb), ← Units.val_mul, ← mul_inv, ← map_mul]; rfl
  · rw [nebentypusIndicator_of_not_mem hb, nebentypusIndicator_of_not_mem ((mul_mem_cancel_left ha).not.2 hb), mul_zero]
  · rw [nebentypusIndicator_of_not_mem ha, nebentypusIndicator_of_not_mem ((mul_mem_cancel_right hb).not.2 ha), zero_mul]
  · tauto

theorem pl_not_mem_tame (v) : X.pl v ∉ tame p K := X.range_place.le ⟨v, rfl⟩

theorem map_π (v) (a : FiniteAdelicGeneralLinear₂ K N) : a.map (X.π v) = (cpt (X.pl v) a).map (X.iso v).toRingHom := Units.ext (Matrix.ext fun _ _ => X.π_eq _ _)

open Classical in
theorem map_part (v) (a : FiniteAdelicGeneralLinear₂ K N) : GeneralLinearGroup.map (X.π v) (part S a) = if X.pl v ∈ S then a.map (X.π v) else 1 := by
  rw [map_π, map_π, cpt_part]; split_ifs <;> simp

theorem prod_inc (a : FiniteAdelicGeneralLinear₂ K N) : ∏ v, X.inc v (a.map (X.π v)).det = part (tame p K)ᶜ a.det := Units.ext <| ev_ext fun w => by
  simp only [Units.coe_prod, map_prod, Units.coe_map, ev_adelicProj, X.inc_eq]
  split_ifs with h
  · obtain ⟨v, rfl⟩ := X.range_place.ge h
    rw [Fintype.prod_eq_single v fun u n => ev_idele_ne (X.pl.injective.ne n.symm) _, ev_idele]
    exact (X.iso v).symm_apply_eq.2 (((X.π v).map_det _).symm.trans (X.π_eq _ _))
  · exact Finset.prod_eq_one fun v _ => ev_idele_ne (fun e => h (by rw [e]; exact pl_not_mem_tame X v)) _

theorem tensor_local_eq_character_smul_rep (a : FiniteAdelicGeneralLinear₂ K N) : ZetaOperatorExistence.sigmaTensorMatrix (fun v => 𝒱.loc (χ.comp (X.inc v)) (a.map (X.π v))) = toChar χ (part (tame p K)ᶜ a.det) • X.rep 𝒱 a := by
  ext x y
  rw [← prod_inc X]
  simp only [ZetaOperatorExistence.sigmaTensorMatrix, Frame.rep, Weight.twist, Weight.tens, MonoidHom.coe_mk, OneHom.coe_mk, of_apply, Matrix.smul_apply, smul_eq_mul, map_prod,
    Finset.prod_mul_distrib, MonoidHom.one_apply, Units.val_one, one_mul, Fintype.prod_sigma]
  rfl

def fp (Φ : ∀ v, GL (Fin N) (𝒦 v) → R) (a : FiniteAdelicGeneralLinear₂ K N) : R := ∏ v, Φ v (a.map (X.π v))

theorem fp_part (Φ : ∀ v, GL (Fin N) (𝒦 v) → R) (h : ∀ v, X.pl v ∈ S) (a) : fp X Φ (part S a) = fp X Φ a := by simp only [fp, map_part, h, if_true]

theorem exists_lift : ∃ j : (∀ v, GL (Fin N) (𝒦 v)) → FiniteAdelicGeneralLinear₂ K N, Continuous j ∧ ∀ g, part (tame p K) (j g) = 1 ∧ ∀ v, (j g).map (X.π v) = g v := by
  have (T : Finset P) : ∃ j : (∀ v, GL (Fin N) (𝒦 v)) → FiniteAdelicGeneralLinear₂ K N, Continuous j ∧ ∀ g v, (j g).map (X.π v) = if v ∈ T then g v else 1 := by
    induction T using Finset.induction with
    | empty => exact ⟨1, continuous_const, by simp⟩
    | insert u T n ih =>
      obtain ⟨j, c, e⟩ := ih
      have : Continuous (X.iso u).symm := (X.iso u).toEquiv.continuous_symm_iff.2 (X.homeo u).isOpenMap
      refine ⟨fun g => finitePlaceInclusion₂ (X.pl u) ((g u).map (X.iso u).symm.toRingHom) * j g,
        ((continuous_localEmbedding₅ _).comp ((Continuous.units_map _ (continuous_id.matrix_map this)).comp (continuous_apply u))).mul c, fun g v => ?_⟩
      rw [map_mul, e, map_π]
      by_cases h : v = u
      · subst h; rw [component_localEmbedding₃, if_neg n, if_pos (by simp), mul_one]
        exact Units.ext (Matrix.ext fun _ _ => (X.iso v).apply_symm_apply _)
      · simp [cpt_jF_of_ne (X.pl.injective.ne h), h]
  obtain ⟨j, c, e⟩ := this .univ
  exact ⟨fun g => part (tame p K)ᶜ (j g), (continuous_part _).comp c, fun g => ⟨by simp [part_part], by simp [map_part, pl_not_mem_tame, e]⟩⟩

theorem cc_tr {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {f : G → R} (h : IsCc f) (a b) : IsCc fun x => f (a * x * b) :=
  ⟨h.smooth.comp_continuous (by fun_prop), h.compact.comp_homeomorph ((Homeomorph.mulLeft a).trans (.mulRight b))⟩

variable {X} (pos : ∀ v, (F v).PosOn s 𝒱 (χ.comp (X.inc v)))

theorem null_t : Null (X.t F s 𝒱 χ Φ) := null_tprod fun _ => Model.null_t

include pos

theorem act_t (h : ∀ v, IsCc (Φ v)) (a b : FiniteAdelicGeneralLinear₂ K N) (α) :
    toChar χ (part (tame p K)ᶜ (a * b).det) • (X.rep 𝒱 b * X.act a b (X.t F s 𝒱 χ Φ) α * X.rep 𝒱 a) =
      X.t F s 𝒱 χ (fun v g => Φ v (a.map (X.π v) * g * b.map (X.π v))) α := by
  rw [Frame.t, X.act_tprod fun _ => Model.null_t]
  refine .trans ?_ (congrArg ZetaOperatorExistence.sigmaTensorMatrix (funext fun v => (pos v).act_t (h v) (a.map (X.π v)) (b.map (X.π v)) (subPole (fun i => (⟨v, i⟩ : Idx F N)) α)))
  rw [← ZetaOperatorExistence.sigmaTensorMatrix_mul, ← ZetaOperatorExistence.sigmaTensorMatrix_mul, tensor_local_eq_character_smul_rep, tensor_local_eq_character_smul_rep]
  simp only [map_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rfl

theorem t_congr {Ψ : ∀ v, GL (Fin N) (𝒦 v) → ℂ_[p]} (h : ∀ v, IsCc (Φ v)) (h' : ∀ v, IsCc (Ψ v)) {c : ℂ_[p]} (c0 : c ≠ 0)
    (e : ∀ g : ∀ v, GL (Fin N) (𝒦 v), c * ∏ v, Ψ v (g v) = ∏ v, Φ v (g v)) (α) : c • X.t F s 𝒱 χ Ψ α = X.t F s 𝒱 χ Φ α := by
  have sm (d : P → ℂ_[p]) : X.t F s 𝒱 χ (fun v => d v • Ψ v) α = (∏ v, d v) • X.t F s 𝒱 χ Ψ α := by
    ext; simp only [Frame.t, Op.tprod, (pos _).t_smul (h' _), of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  have zero {Φ : ∀ v, GL (Fin N) (𝒦 v) → ℂ_[p]} (z : ∀ g : ∀ v, GL (Fin N) (𝒦 v), ∏ v, Φ v (g v) = 0) : X.t F s 𝒱 χ Φ α = 0 := by
    obtain ⟨v, hv⟩ : ∃ v, ∀ g, Φ v g = 0 := by
      by_contra! n; choose g n using n
      exact Finset.prod_ne_zero_iff.2 (fun v _ => n v) (z g)
    ext; refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    dsimp only
    rw [show Φ v = (0 : ℂ_[p]) • Ψ v by ext; simp [hv], (pos v).t_smul (h' v)]; simp
  by_cases! z : ∀ g : ∀ v, GL (Fin N) (𝒦 v), ∏ v, Ψ v (g v) = 0
  · rw [zero z, zero fun g => by rw [← e, z, mul_zero], smul_zero]
  obtain ⟨g, n⟩ := z
  have (v : P) : ∃ d : ℂ_[p], Φ v = d • Ψ v := by
    have n' : ∏ u ∈ .univ \ {v}, Φ u (g u) ≠ 0 := Finset.prod_ne_zero_iff.2 fun u _ => Finset.prod_ne_zero_iff.1 (e g ▸ mul_ne_zero c0 n) u (by simp)
    refine ⟨(c * ∏ u ∈ .univ \ {v}, Ψ u (g u)) / ∏ u ∈ .univ \ {v}, Φ u (g u), funext fun x => ?_⟩
    have := e (Function.update g v x)
    simp only [Function.apply_update Ψ, Function.apply_update Φ, Finset.prod_update_of_mem (Finset.mem_univ v)] at this
    rw [Pi.smul_apply, smul_eq_mul]; field_simp; linear_combination -this
  choose d hd using this
  rw [funext hd, sm]
  congr 1
  exact mul_right_cancel₀ n (by simp [e, hd, Finset.prod_mul_distrib])

theorem isVec_t (hΦ : ∀ v, IsCc (Φ v)) (h : IsCor (X.level 𝒱 hU ϰ) (X.level 𝒱 hU ϰ) (X.cor 𝒱 ϰ Φ)) :
    X.IsVec (X.level 𝒱 hU ϰ) (X.level 𝒱 hU ϰ) (toChar χ) (X.t F s 𝒱 χ Φ) := ⟨null_t, fun (u : U) (u' : U) e e' α => by
  rcases subsingleton_or_nontrivial (Matrix (AllEmbeddings 𝒦 → 𝒱.d) (AllEmbeddings 𝒦 → 𝒱.d) ℂ_[p]) with _ | _
  · exact Subsingleton.elim _ _
  have σ (u : U) : (X.level 𝒱 hU ϰ).σ u = (ϰ u : ℂ_[p]) • X.rep 𝒱 u := rfl
  replace e : part (tame p K) u.1 = 1 := e
  replace e' : part (tame p K) u'.1 = 1 := e'
  refine .trans ?_ (t_congr pos hΦ (fun v => cc_tr (hΦ v) (u.1.map (X.π v)) (u'.1.map (X.π v))) (ϰ u * ϰ u').ne_zero (fun g => ?_) α)
  · have := part_mul_compl (tame p K) (u.1 * u'.1)
    rw [map_mul, e, e', one_mul, one_mul] at this
    rw [← act_t pos hΦ, ← det_part, this, smul_comm, σ, σ]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; rfl
  · obtain ⟨j, -, hj⟩ := exists_lift (N := N) X
    have : ((ϰ u' : ℂ_[p]) • X.rep 𝒱 u') * X.cor 𝒱 ϰ Φ (u * j g * u') * ((ϰ u : ℂ_[p]) • X.rep 𝒱 u) = _ := h.eqv u u' (j g)
    simp only [Frame.cor, smul_mul_smul_comm, ← map_mul (X.rep 𝒱), show u'.1 * (u * j g * u')⁻¹ * u = (j g)⁻¹ by group] at this
    have := smul_left_injective ℂ_[p] ((Group.isUnit _).map (X.rep 𝒱)).ne_zero this
    simp only [map_mul, e, e', hj, one_mul, nebentypusIndicator_one] at this
    rw [← this, Units.val_mul]; ring⟩

end ArtinSoluble.L.Op.ZetaEigenvalues
