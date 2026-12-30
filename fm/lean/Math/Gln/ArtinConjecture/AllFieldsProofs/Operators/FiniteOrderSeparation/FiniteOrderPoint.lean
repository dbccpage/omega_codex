import Gln.ArtinConjecture.AllFields.EveryField.Operators.Measure
import Gln.ArtinConjecture.AllFieldsProofs.Operators.FiniteOrderSeparation.CompleteQuotient
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical TensorProduct
open Filter Topology Function IsLocalRing

namespace ArtinAllFieldsProofs.FlatBoundarySeparation
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.Iwasawa

variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]

def ev (U : OpenSubgroup G) (φ : G ⧸ U.toSubgroup →* ℂ_[p]) : ArtinSoluble.Iwasawa (Z2 p) G →+* ℂ_[p] :=
  (MonoidAlgebra.liftNCRingHom (algebraMap (Z2 p) ℂ_[p]) φ fun _ _ => Commute.all _ _).comp (proj U).toRingHom

variable (U : OpenSubgroup G) (φ : G ⧸ U.toSubgroup →* ℂ_[p])

theorem lift_eq_sum [Fintype (G ⧸ U.toSubgroup)] (y : MonoidAlgebra (Z2 p) (G ⧸ U.toSubgroup)) :
    MonoidAlgebra.liftNCRingHom (algebraMap (Z2 p) ℂ_[p]) φ (fun _ _ => Commute.all _ _) y =
      ∑ h, algebraMap (Z2 p) ℂ_[p] (y.coeff h) * φ h := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, MonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
  | single h c =>
    rw [MonoidAlgebra.liftNCRingHom_single, MonoidAlgebra.coeff_single, Finset.sum_eq_single h]
    · rw [Finsupp.single_eq_same]
    · intro b _ hb; simp [Ne.symm hb]
    · intro hh; exact absurd (Finset.mem_univ h) hh

theorem ev_of (g : G) : ev U φ (of (Z2 p) g) = φ g := by simp [ev, proj_of]

theorem ev_algebraMap (z : Z2 p) : ev U φ (algebraMap _ _ z) = algebraMap (Z2 p) ℂ_[p] z := by
  simp [ev]

theorem norm_φ (h : G ⧸ U.toSubgroup) : ‖φ h‖ = 1 := by
  have hn : 0 < Nat.card (G ⧸ U.toSubgroup) := Nat.card_pos
  have e : φ h ^ Nat.card (G ⧸ U.toSubgroup) = 1 := by rw [← map_pow, pow_card_eq_one', map_one]
  have := congrArg norm e
  rw [norm_pow, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 this

theorem norm_algebraMap_le (z : Z2 p) : ‖algebraMap (Z2 p) ℂ_[p] z‖ ≤ 1 := by
  show ‖((z : PadicAlgCl p) : ℂ_[p])‖ ≤ 1
  rw [PadicComplex.norm_extends]
  have hz : (z : PadicAlgCl p) ∈ Q2 p ∧ ‖(z : PadicAlgCl p)‖ ≤ 1 := z.2
  exact hz.2

theorem norm_lt_one_of_mem {z : Z2 p} (hz : z ∈ maximalIdeal (Z2 p)) : ‖algebraMap (Z2 p) ℂ_[p] z‖ < 1 := by
  show ‖((z : PadicAlgCl p) : ℂ_[p])‖ < 1
  rw [PadicComplex.norm_extends]
  have hz2 : (z : PadicAlgCl p) ∈ Q2 p ∧ ‖(z : PadicAlgCl p)‖ ≤ 1 := z.2
  refine lt_of_le_of_ne hz2.2 fun h1 => (mem_nonunits_iff.1 ((mem_maximalIdeal z).1 hz)) ?_
  have hz0 : (z : PadicAlgCl p) ≠ 0 := fun h => by rw [h, norm_zero] at h1; exact zero_ne_one h1
  have hmem : (z : PadicAlgCl p)⁻¹ ∈ Q2 p := inv_mem hz2.1
  have hnorm : ‖(z : PadicAlgCl p)⁻¹‖ ≤ 1 := by rw [norm_inv, h1, inv_one]
  let w : Z2 p := ⟨(z : PadicAlgCl p)⁻¹, ⟨hmem, hnorm⟩⟩
  exact isUnit_iff_exists_inv.2 ⟨w, Subtype.ext (by simp [w, hz0])⟩

theorem norm_ev_le (a : ArtinSoluble.Iwasawa (Z2 p) G) : ‖ev U φ a‖ ≤ 1 := by
  have := Fintype.ofFinite (G ⧸ U.toSubgroup)
  show ‖MonoidAlgebra.liftNCRingHom (algebraMap (Z2 p) ℂ_[p]) φ (fun _ _ => Commute.all _ _) (proj U a)‖ ≤ 1
  rw [lift_eq_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun h _ => ?_
  rw [norm_mul, norm_φ]; simpa using norm_algebraMap_le _

def Jlt : Ideal (ArtinSoluble.Iwasawa (Z2 p) G) where
  carrier := {a | ‖ev U φ a‖ < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, norm_mul] at *
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_ev_le U φ c)).trans_lt ha

theorem radical_Jlt {x : ArtinSoluble.Iwasawa (Z2 p) G} (hx : x ∈ (Jlt U φ).radical) : x ∈ Jlt U φ := by
  obtain ⟨k, hk⟩ := hx
  change ‖ev U φ (x ^ k)‖ < 1 at hk
  change ‖ev U φ x‖ < 1
  rw [map_pow, norm_pow] at hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp at hk
  · exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hk0.ne').1 hk

theorem max_le_Jlt : maximalIdeal (ArtinSoluble.Iwasawa (Z2 p) G) ≤ Jlt U φ := by
  rw [maximalIdeal_eq]
  refine sup_le (Ideal.map_le_iff_le_comap.2 fun z hz => ?_) (augIdeal_le.2 fun g _ => ?_)
  · change ‖ev U φ (algebraMap _ _ z)‖ < 1
    rw [ev_algebraMap]; exact norm_lt_one_of_mem hz
  · have hp : ((p : ArtinSoluble.Iwasawa (Z2 p) G)) ∈ Jlt U φ := by
      change ‖ev U φ (p : ArtinSoluble.Iwasawa (Z2 p) G)‖ < 1
      rw [← map_natCast (algebraMap (Z2 p) (ArtinSoluble.Iwasawa (Z2 p) G)), ev_algebraMap]
      exact norm_lt_one_of_mem (PComplete.mem_maximalIdeal p (Z2 p))
    obtain ⟨n, hn⟩ := IsFiniteZpModule.pow_mem U g
    refine radical_Jlt U φ (sub_one_mem_radical_of_pow (Fact.out : p.Prime) hp (n := n) ?_)
    change ‖ev U φ (of (Z2 p) g ^ p ^ n - 1)‖ < 1
    rw [← map_pow, map_sub, ev_of, map_one, (QuotientGroup.eq_one_iff _).2 hn, map_one, sub_self, norm_zero]
    exact zero_lt_one

theorem ker_proj_le : RingHom.ker (proj (A := Z2 p) U) ≤ RingHom.ker (ev U φ) := fun a ha => by
  rw [RingHom.mem_ker] at ha ⊢
  simp [ev, ha]

theorem proj_eq_zero {a : ArtinSoluble.Iwasawa (Z2 p) G} (h : ∀ φ : G ⧸ U.toSubgroup →* ℂ_[p], ev U φ a = 0) : proj U a = 0 := by
  have := Fintype.ofFinite (G ⧸ U.toSubgroup)
  have : NeZero (Monoid.exponent (G ⧸ U.toSubgroup)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have li := (linearIndependent_monoidHom (G ⧸ U.toSubgroup →* ℂ_[p]) ℂ_[p]).comp
    (fun h : G ⧸ U.toSubgroup => MonoidHom.eval h) fun a b e =>
    (CommGroup.forall_apply_eq_apply_iff (G ⧸ U.toSubgroup) (M := ℂ_[p])).1 fun φ =>
      Units.ext (DFunLike.congr_fun e ((Units.coeHom ℂ_[p]).comp φ))
  have key := Fintype.linearIndependent_iff.1 li (fun h => algebraMap (Z2 p) ℂ_[p] ((proj U a).coeff h))
    (funext fun χ => by
      have := h χ
      simp only [ev, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, lift_eq_sum] at this
      simpa [Finset.sum_apply, Algebra.smul_def] using this)
  refine MonoidAlgebra.ext (Finsupp.ext fun h => ?_)
  have := key h
  have hinj : Function.Injective (algebraMap (Z2 p) ℂ_[p]) := fun x y e =>
    Subtype.ext ((algebraMap (PadicAlgCl p) ℂ_[p]).injective e)
  simpa using hinj (this.trans (map_zero _).symm)

abbrev Pt : Type := ArtinSoluble.Iwasawa (Z2 p) G ⧸ RingHom.ker (ev U φ)

theorem ker_ne_top : RingHom.ker (ev U φ) ≠ ⊤ := RingHom.ker_ne_top _

theorem finite_pt : Module.Finite (Z2 p) (Pt U φ) := by
  have := Fintype.ofFinite (G ⧸ U.toSubgroup)
  refine ⟨⟨Finset.univ.image fun h : G ⧸ U.toSubgroup => Ideal.Quotient.mk _ (of (Z2 p) h.out), ?_⟩⟩
  rw [eq_top_iff]
  rintro x -
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have e : Ideal.Quotient.mk (RingHom.ker (ev U φ)) a =
      Ideal.Quotient.mk _ (∑ h, algebraMap (Z2 p) _ ((proj U a).coeff h) * of (Z2 p) h.out) := by
    rw [Ideal.Quotient.eq]
    refine ker_proj_le U φ ?_
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    refine MonoidAlgebra.ext (Finsupp.ext fun g => ?_)
    simp [map_sum, proj_of, MonoidAlgebra.single_mul_single]
  rw [e, map_sum]
  refine Submodule.sum_mem _ fun h _ => ?_
  rw [map_mul, Ideal.Quotient.mk_algebraMap, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ h))))

theorem isPoint_pt [IsLocalRing (Pt U φ)] [IsNoetherianRing (Pt U φ)] : IsPoint (RingHom.kerLift (ev U φ)) := by
  refine isPoint_of_norm (fun o => ?_) (fun o ho => ?_)
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective o
    rw [RingHom.kerLift_mk]; exact norm_ev_le U φ a
  · rw [quot_maximalIdeal] at ho
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 ho
    rw [RingHom.kerLift_mk]; exact max_le_Jlt U φ ha

theorem pt_pow (g : G) :
    (Ideal.Quotient.mk (RingHom.ker (ev U φ)) (of (Z2 p) g)) ^ Nat.card (G ⧸ U.toSubgroup) = 1 := by
  rw [← map_pow, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, ← map_pow]
  refine ker_proj_le U φ ?_
  rw [ker_proj]
  refine of_sub_one_mem_augIdeal ?_
  show g ^ Nat.card (G ⧸ U.toSubgroup) ∈ U.toSubgroup
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, pow_card_eq_one']

end ArtinAllFieldsProofs.FlatBoundarySeparation
