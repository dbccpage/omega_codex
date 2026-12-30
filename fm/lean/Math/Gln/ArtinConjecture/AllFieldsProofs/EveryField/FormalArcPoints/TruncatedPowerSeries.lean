import Gln.ArtinConjecture.AllFields.EveryField.Companions.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped PowerSeries
namespace ArtinAllFieldsProofs.FormalArcTruncation
open PowerSeries
variable {p : ℕ} [Fact p.Prime] (C : ArtinAllFields.EF.Companions₂.CompleteFieldOverPadicComplex p) (k : ℕ)

def Tr : Type := C⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : C⟦X⟧) ^ (k + 1)}

namespace Tr
instance instCommRing : CommRing (Tr C k) := inferInstanceAs (CommRing (C⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : C⟦X⟧) ^ (k + 1)}))
instance : Algebra C (Tr C k) := inferInstanceAs (Algebra C (C⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : C⟦X⟧) ^ (k + 1)}))
instance : Algebra ℂ_[p] (Tr C k) := ((algebraMap C (Tr C k)).comp (algebraMap ℂ_[p] C)).toAlgebra
instance : IsScalarTower ℂ_[p] C (Tr C k) := IsScalarTower.of_algebraMap_eq fun _ => rfl

def q : C⟦X⟧ →ₐ[C] Tr C k := Ideal.Quotient.mkₐ C _

theorem q_surj : Function.Surjective (q C k) := Ideal.Quotient.mkₐ_surjective C _

theorem q_eq_zero (a : C⟦X⟧) : q C k a = 0 ↔ PowerSeries.X ^ (k + 1) ∣ a :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

def lift (a : Tr C k) : C⟦X⟧ := (q_surj C k a).choose

theorem q_lift (a : Tr C k) : q C k (lift C k a) = a := (q_surj C k a).choose_spec

def coFun (a : Tr C k) : Fin (k + 1) → C := fun i => coeff (i : ℕ) (lift C k a)

theorem coFun_q (f : C⟦X⟧) (i : Fin (k + 1)) : coFun C k (q C k f) i = coeff (i : ℕ) f := by
  have h := (q_eq_zero C k (lift C k (q C k f) - f)).1 (by rw [map_sub, q_lift, sub_self])
  exact sub_eq_zero.1 (by simpa [coFun] using X_pow_dvd_iff.1 h i i.2)

def co : Tr C k →ₗ[C] (Fin (k + 1) → C) where
  toFun := coFun C k
  map_add' a b := by
    obtain ⟨f, rfl⟩ := q_surj C k a
    obtain ⟨g, rfl⟩ := q_surj C k b
    ext i; simp [← map_add, coFun_q]
  map_smul' c a := by
    obtain ⟨f, rfl⟩ := q_surj C k a
    ext i; simp [← map_smul, coFun_q]

theorem co_q (f : C⟦X⟧) (i : Fin (k + 1)) : co C k (q C k f) i = coeff (i : ℕ) f := coFun_q C k f i

theorem co_inj : Function.Injective (co C k) := fun a b e => by
  obtain ⟨f, rfl⟩ := q_surj C k a
  obtain ⟨g, rfl⟩ := q_surj C k b
  rw [← sub_eq_zero, ← map_sub, q_eq_zero, X_pow_dvd_iff]
  intro i hi
  simpa [co_q, sub_eq_zero] using congrFun e ⟨i, hi⟩

theorem co_surj : Function.Surjective (co C k) := fun v => by
  refine ⟨q C k (PowerSeries.mk fun n => if h : n < k + 1 then v ⟨n, h⟩ else 0), ?_⟩
  ext i; simp only [co_q, coeff_mk, dif_pos i.2]

def e : Tr C k ≃ₗ[C] (Fin (k + 1) → C) := LinearEquiv.ofBijective (co C k) ⟨co_inj C k, co_surj C k⟩

instance : NormedAddCommGroup (Tr C k) := NormedAddCommGroup.induced (Tr C k) (Fin (k + 1) → C) (co C k).toAddMonoidHom (co_inj C k)

theorem norm_eq (a : Tr C k) : ‖a‖ = ‖co C k a‖ := rfl

theorem norm_mul_le' (a b : Tr C k) : ‖a * b‖ ≤ ‖a‖ * ‖b‖ := by
  obtain ⟨f, rfl⟩ := q_surj C k a
  obtain ⟨g, rfl⟩ := q_surj C k b
  have h0 : 0 ≤ ‖q C k f‖ * ‖q C k g‖ := by positivity
  rw [norm_eq C k (q C k f * q C k g), ← map_mul, pi_norm_le_iff_of_nonneg h0]
  intro i
  rw [co_q, coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  have h1 : x.1 < k + 1 := by omega
  have h2 : x.2 < k + 1 := by omega
  refine norm_mul_le_of_le ?_ ?_
  · simpa [norm_eq, co_q] using norm_le_pi_norm (co C k (q C k f)) ⟨x.1, h1⟩
  · simpa [norm_eq, co_q] using norm_le_pi_norm (co C k (q C k g)) ⟨x.2, h2⟩

instance instNormedCommRing : NormedCommRing (Tr C k) :=
  { (inferInstance : NormedAddCommGroup (Tr C k)), (inferInstance : CommRing (Tr C k)) with
    dist_eq := fun a b => NormedAddCommGroup.dist_eq a b
    norm_mul_le := norm_mul_le' C k }

theorem norm_smul_eq (c : C) (a : Tr C k) : ‖c • a‖ = ‖c‖ * ‖a‖ := by
  rw [norm_eq, map_smul, norm_smul, norm_eq]

instance : NormedAlgebra C (Tr C k) :=
  { (inferInstance : Algebra C (Tr C k)) with norm_smul_le := fun c a => (norm_smul_eq C k c a).le }

instance : NormedAlgebra ℂ_[p] (Tr C k) :=
  { (inferInstance : Algebra ℂ_[p] (Tr C k)) with
    norm_smul_le := fun c a => by rw [← algebraMap_smul C c a, norm_smul_eq, norm_algebraMap'] }

instance instCompleteSpace : CompleteSpace (Tr C k) := by
  have h : Isometry (e C k) := AddMonoidHomClass.isometry_of_norm _ fun a => rfl
  exact (completeSpace_congr (e := (e C k).toEquiv) h.isUniformInducing.isUniformEmbedding).2 inferInstance

instance : IsUltrametricDist (Tr C k) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun a b => by
    rw [norm_eq C k (a + b), map_add, pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg a))]
    intro i
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (norm_le_pi_norm (co C k a) i) (norm_le_pi_norm (co C k b) i))

instance : Module.Finite C (Tr C k) := Module.Finite.equiv (e C k).symm

instance : NormOneClass (Tr C k) where
  norm_one := by
    rw [norm_eq, ← map_one (q C k)]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_) ?_
    · rw [co_q, coeff_one]; split <;> simp
    · refine le_of_eq_of_le ?_ (norm_le_pi_norm (co C k (q C k 1)) 0)
      rw [co_q, Fin.val_zero, coeff_zero_one, norm_one]

def fa : ArtinAllFields.EF.Companions₂.FiniteBanachAlgebra C where
  A := Tr C k

end Tr

theorem exists_trunc : ∃ (A : ArtinAllFields.EF.Companions₂.FiniteBanachAlgebra C) (q : C⟦X⟧ →ₐ[C] A), Function.Surjective q ∧
    ∀ a, q a = 0 ↔ PowerSeries.X ^ (k + 1) ∣ a :=
  ⟨Tr.fa C k, Tr.q C k, Tr.q_surj C k, Tr.q_eq_zero C k⟩

end ArtinAllFieldsProofs.FormalArcTruncation
