import Gln.AnabelianGeometry.CoveringTowers.Forms.Unimodular.Newton
import Gln.AnabelianGeometry.CoveringTowers.Forms.Unimodular.Similitude
import Gln.AnabelianGeometry.CoveringTowers.Traces.Interpolant

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Forms.Unimodular

open Iwasawa Nat

variable {p g k : ℕ} [hp : Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G} {V : Family p X.group} {χ : Layer X.kernel →* PadicAlgCl p} {e e' : X.group}

theorem isUnit_natCast_iff {n : ℕ} : IsUnit (n : ℤ_[p]) ↔ p.Coprime n :=
  PadicInt.isUnit_iff.trans PadicInt.norm_natCast_eq_one_iff

theorem isUnit_factorial (h : Standing ρ X) {n : ℕ} (hn : n ≤ 2 * g) : IsUnit (n ! : ℤ_[p]) :=
  isUnit_natCast_iff.2 (hp.out.coprime_factorial_of_lt (by have := h.genus; have := h.prime; omega))

variable (V χ e) in
def memberDet : PadicAlgCl p := ((2 * g - 2)! : PadicAlgCl p)⁻¹ *
  newton (2 * g - 2) fun j => V.member (χ.comp (Layer.mk X.kernel).toMonoidHom) (e ^ j)

variable (V e) in
def detMeasure : Iwasawa p (Layer X.kernel) := Ring.inverse ((2 * g - 2)! : ℤ_[p]) •
  newton (2 * g - 2) fun j => V.interpolant X.kernel (e ^ j)

variable (hV : IsIntegralFamily ρ X V)
include hV

section Member

variable (hχ : IsOpen (χ.ker : Set (Layer X.kernel)))
include hχ

theorem continuous_memberDet : Continuous (memberDet V χ) :=
  continuous_const.mul (continuous_newton fun j =>
    (hV.continuous_member (.refl _) (isOpen_ker_comp hχ _)).comp (continuous_pow j))

theorem memberDet_conj (a e : X.group) :
    memberDet V χ (a * e * a⁻¹) = memberDet V (χ.comp (act a).toMonoidHom) e := by
  refine congrArg (_ * ·) (newton_congr fun j _ => ?_)
  rw [conj_pow]
  exact hV.member_conj (.refl _) (isOpen_ker_comp (isOpen_ker_comp hχ _) _) a (by simp) (fun _ => rfl) _

variable (hχ₁ : χ ≠ 1)
include hχ₁

theorem exists_representation :
    ∃ r : stabilizer χ →ₜ* Matrix (Fin (2 * g - 2)) (Fin (2 * g - 2)) (PadicAlgCl p),
      (∀ x : X.kernel, r ⟨x, le_characterStabilizer _ x.2⟩ = χ (Layer.mk _ x) • 1) ∧
      (∀ e he, V.member (χ.comp (Layer.mk _).toMonoidHom) e = (r ⟨e, he⟩).trace) ∧
      ∀ e he, memberDet V χ e = (r ⟨e, he⟩).det := by
  obtain ⟨r, hx, hr⟩ := hV.exists_representation (.refl _) (isOpen_ker_comp hχ (Layer.mk _))
    (Layer.comp_mk_eq_one_iff.not.2 hχ₁) (n := 2 * g - 2) (by rw [Subgroup.relIndex_self, mul_one])
  refine ⟨r, hx, fun e he => hr ⟨e, he⟩, fun e he => ?_⟩
  rw [memberDet, inv_mul_eq_iff_eq_mul₀ (cast_ne_zero.2 (factorial_ne_zero _)),
    ← newton_trace _ (Fintype.card_fin _)]
  exact newton_congr fun j _ => (hr (⟨e, he⟩ ^ j)).trans (by rw [map_pow])

theorem exists_eigenvalues (he : e ∈ stabilizer χ) : ∃ s : Multiset (PadicAlgCl p),
    s.card = 2 * g - 2 ∧ memberDet V χ e = s.prod ∧
      ∀ j : ℕ, V.member (χ.comp (Layer.mk _).toMonoidHom) (e ^ j) = (s.map (· ^ j)).sum := by
  obtain ⟨r, -, ht, hd⟩ := exists_representation hV hχ hχ₁
  refine ⟨_, (card_roots_charpoly _).trans (Fintype.card_fin _),
    (hd e he).trans (Matrix.det_eq_prod_roots_charpoly _), fun j => ?_⟩
  rw [← Charpoly.trace_pow_eq_sum_roots, ← map_pow]
  exact ht _ (pow_mem he j)

theorem memberDet_mul (he : e ∈ stabilizer χ) (he' : e' ∈ stabilizer χ) :
    memberDet V χ (e * e') = memberDet V χ e * memberDet V χ e' := by
  obtain ⟨r, -, -, hd⟩ := exists_representation hV hχ hχ₁
  rw [hd e he, hd e' he', ← Matrix.det_mul, ← map_mul]
  exact hd _ (mul_mem he he')

theorem memberDet_ne_zero (he : e ∈ stabilizer χ) : memberDet V χ e ≠ 0 := by
  obtain ⟨r, -, -, hd⟩ := exists_representation hV hχ hχ₁
  exact hd e he ▸ ((Matrix.isUnit_iff_isUnit_det _).1 ((Group.isUnit _).map r)).ne_zero

theorem memberDet_coe (x : X.kernel) : memberDet V χ x = χ (Layer.mk _ x) ^ (2 * g - 2) := by
  obtain ⟨r, hx, -, hd⟩ := exists_representation hV hχ hχ₁
  simp [hd x (le_characterStabilizer _ x.2), hx]

theorem memberDet_ne_neg (h : Standing ρ X) (he : e ∈ stabilizer χ) :
    memberDet V χ e ≠ -algebraMap ℤ_[p] _ (ρ.multiplier (X.proj e)) ^ (g - 1) := fun hneg => by
  have hg := h.genus
  obtain ⟨s, hcard, hprod, hs⟩ := exists_eigenvalues hV hχ hχ₁ he
  choose a ha ha₁ using fun j : ℕ =>
    hV.exists_interpolates (.refl _) (characterStabilizer_le_normalizer _ (pow_mem he j))
  let c := ρ.multiplier (X.proj e)
  let Y := newton (2 * g) fun j => 1 + algebraMap ℤ_[p] _ c ^ j + a j
  have h₁ : augmentation p _ Y = (2 * g)! * c ^ g := algebraMap_padicAlgCl_injective p <| by
    rw [map_mul, map_natCast, ← det_hom, RingHom.map_det, ← newton_trace _ (by simp [two_mul]),
      map_newton, map_newton]
    refine newton_congr fun j _ => ?_
    have := ha₁ j
    rw [hV.member_one (.refl _), hV.base, map_pow, map_pow, map_pow] at this
    rw [← map_pow (RingHom.mapMatrix _), RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace]
    exact .trans (by simp [c]) this.symm
  have h₂ : eval p χ hχ Y = (2 * g)! * (1 ::ₘ algebraMap ℤ_[p] _ c ::ₘ s).prod := by
    rw [← newton_sum_pow (by simp only [Multiset.card_cons]; omega), map_newton]
    refine newton_congr fun j _ => ?_
    rw [map_add, ha j χ hχ hχ₁ (pow_mem he j), hs]
    simp [add_assoc]
  have hu : IsUnit (Y + algebraMap ℤ_[p] _ ((2 * g)! * c ^ g)) := by
    rw [isUnit_iff_isUnit_augmentation, map_add, h₁, AlgHom.commutes, Algebra.algebraMap_self_apply,
      ← two_mul]
    exact .mul (by simpa using isUnit_factorial h (n := 2) (by omega))
      ((isUnit_factorial h le_rfl).mul (((Group.isUnit _).map _).pow _))
  refine (hu.map (eval p χ hχ)).ne_zero ?_
  simp [h₂, ← hprod, hneg, c, mul_pow_sub_one (by omega : g ≠ 0)]

theorem eval_detMeasure (h : Standing ρ X) (he : e ∈ layerCentralizer X.kernel) :
    eval p χ hχ (detMeasure V e) = memberDet V χ e := by
  rw [detMeasure, map_smul, Algebra.smul_def, map_newton]
  refine congrArg₂ _ (eq_inv_of_mul_eq_one_left ?_)
    (newton_congr fun j _ => hV.eval_interpolant (.top X) (pow_mem he j) χ hχ hχ₁)
  rw [← map_natCast (algebraMap ℤ_[p] (PadicAlgCl p)), ← map_mul,
    Ring.inverse_mul_cancel _ (isUnit_factorial h (sub_le _ _)), map_one]

end Member

variable (h : Standing ρ X)
include h

theorem detMeasure_mul (he : e ∈ layerCentralizer X.kernel) (he' : e' ∈ layerCentralizer X.kernel) :
    detMeasure V (e * e') = detMeasure V e * detMeasure V e' := by
  have := isFree_layer h
  have := nontrivial_layer h
  refine ext_eval_ne_one fun χ hχ hχ₁ => ?_
  simp only [map_mul, eval_detMeasure hV hχ hχ₁ h, he, he', mul_mem]
  exact memberDet_mul hV hχ hχ₁ (layerCentralizer_le_characterStabilizer χ he)
    (layerCentralizer_le_characterStabilizer χ he')

theorem detMeasure_coe (x : X.kernel) : detMeasure V x = of p (Layer.mk _ x ^ (2 * g - 2)) := by
  have := isFree_layer h
  have := nontrivial_layer h
  refine ext_eval_ne_one fun χ hχ hχ₁ => ?_
  rw [eval_detMeasure hV hχ hχ₁ h (le_layerCentralizer _ x.2), memberDet_coe hV hχ hχ₁, eval_of, map_pow]

theorem detMeasure_conj (a : X.group) (he : e ∈ layerCentralizer X.kernel) :
    detMeasure V (a * e * a⁻¹) = map p (act a) (detMeasure V e) := by
  simp only [detMeasure, map_smul, map_newton, conj_pow]
  exact congrArg _ (newton_congr fun j _ =>
    hV.interpolant_conj h (.top X) ⟨a, Cover.mem_normalizer _ a⟩ (pow_mem he j))

theorem continuous_detMeasure {Y : Type} [TopologicalSpace Y] {f : Y → X.group} (hf : Continuous f)
    (he : ∀ y, f y ∈ layerCentralizer X.kernel) : Continuous fun y => detMeasure V (f y) :=
  (continuous_newton fun j => (hV.continuousOn_interpolant h (.top X)).comp_continuous (hf.fun_pow j)
    fun y => pow_mem (he y) j).const_smul (Ring.inverse ((2 * g - 2)! : ℤ_[p]))

theorem augmentation_detMeasure (he : ρ.hom (X.proj e) = 1) : augmentation p _ (detMeasure V e) = 1 := by
  have key {e : X.group} (he : ρ.hom (X.proj e) = 1) :
      augmentation p _ (V.interpolant X.kernel e) = 2 * g - 2 := by
    have := hV.member_one_eq_augmentation h (.top X) (mem_layerCentralizer_of_eq_one h he)
    rw [hV.member_one (.refl _), hV.base, he, multiplier_eq_one ρ (two_pos.trans_le h.genus)
      (he ▸ one_mem _), Matrix.trace_one, Fintype.card_sum, Fintype.card_fin, cast_add] at this
    have : (g + g : ℤ_[p]) = 1 + 1 + augmentation p _ (V.interpolant X.kernel e) :=
      algebraMap_padicAlgCl_injective p this
    linear_combination -this
  have : augmentation p _ (detMeasure V e) = augmentation p _ (detMeasure V (1 : X.kernel)) := by
    simp only [detMeasure, map_smul, map_newton]
    exact congrArg _ (newton_congr fun j _ => (key (by simp [he])).trans (key (by simp)).symm)
  rw [this, detMeasure_coe hV h, augmentation_of]

end MainClauses.AnabelianReciprocity.Tower.Forms.Unimodular
