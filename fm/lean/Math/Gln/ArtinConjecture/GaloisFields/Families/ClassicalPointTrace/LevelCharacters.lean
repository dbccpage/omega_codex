import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointTrace.Statements
import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointTrace.DiscreteQuotientCharacters
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnramifiedCoeffCharacters
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {χ : Arith D} {n : ℕ}

theorem discreteTopology_weightDiamondModPow {m : ℕ} (b : WeightGroup D ≃ₜ* Multiplicative (Fin m → ℤ_[B.p])) (n : ℕ) :
    DiscreteTopology (WeightDiamondModPow D n) :=
  QuotientGroup.discreteTopology
    (isOpen_prodPow (isOpen_powRange b n) (isOpen_powRange (ContinuousMulEquiv.refl (Dg D)) n))

theorem norm_breve_le_one (o : c.Br) : ‖(o : ℂ_[B.p])‖ ≤ 1 := by
  let S : Subring ℂ_[B.p] :=
    { carrier := {z | ‖z‖ ≤ 1}
      one_mem' := norm_one.le
      zero_mem' := norm_zero.le.trans zero_le_one
      add_mem' := fun ha hb => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
      neg_mem' := fun {x} hx => (norm_neg x).le.trans hx
      mul_mem' := fun ha hb => (norm_mul_le _ _).trans (mul_le_one₀ ha (norm_nonneg _) hb) }
  refine Subring.topologicalClosure_minimal _ (t := S) (Subring.closure_le.2 ?_)
    (isClosed_le continuous_norm continuous_const) o.2
  rintro z (⟨a, ha, rfl⟩ | ⟨k, hk, hz⟩)
  · exact le_of_eq_of_le (PadicComplex.norm_extends _ a) (ArtinGaloisProofs.F8R_S.mem_Oof.1 ha).2
  · show ‖z‖ ≤ 1
    rcases eq_or_ne k 0 with rfl | hk0
    · exact absurd ((Nat.coprime_zero_left _).1 hk) B.fp.out.ne_one
    · exact ((pow_eq_one_iff_of_nonneg (norm_nonneg z) hk0).1 (by rw [← norm_pow, hz, norm_one])).le

def theta (χ : Arith D) : WeightGroup D × Dg D →* ℂ_[B.p]ˣ :=
  (Units.map (algebraMap (Ql B.p) ℂ_[B.p]).toMonoidHom).comp
    (χ.μ.comp (MonoidHom.fst _ _) * χ.δ.comp (MonoidHom.snd _ _))

theorem theta_apply (χ : Arith D) (g : WeightGroup D × Dg D) :
    (theta χ g : ℂ_[B.p]) = algebraMap (Ql B.p) ℂ_[B.p] ((χ.μ g.1 : Ql B.p) * χ.δ g.2) := rfl

theorem theta_kills (hμ : χ.μ ^ (B.p ^ n) = 1) (hδ : χ.δ ^ (B.p ^ n) = 1) :
    (powMonoidHom (B.p ^ n) : WeightGroup D × Dg D →* WeightGroup D × Dg D).range ≤ (theta χ).ker := by
  rintro _ ⟨x, rfl⟩
  rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow]
  refine Units.ext ?_
  rw [Units.val_pow_eq_pow_val, theta_apply, ← map_pow, mul_pow, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
    ← MonoidHom.pow_apply, ← MonoidHom.pow_apply, hμ, hδ]
  simp

theorem isEvalByCharacter_le {m : ℕ} (b : WeightGroup D ≃ₜ* Multiplicative (Fin m → ℤ_[B.p])) {e : Sbr D c n →+* ℂ_[B.p]}
    (he : IsEvalByCharacter χ n e) (s : Sbr D c n) : ‖e s‖ ≤ 1 := by
  have := discreteTopology_weightDiamondModPow b n
  refine val_le e (fun a => ?_) (pow_ne_zero n B.fp.out.ne_zero) (fun g => ?_) s
  · exact le_of_eq_of_le (congrArg norm (he.1 a)) (norm_breve_le_one a)
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
    exact (QuotientGroup.eq_one_iff _).2 ⟨x, rfl⟩

theorem exists_isEvalByCharacter (c : Coef B) {m : ℕ} (b : WeightGroup D ≃ₜ* Multiplicative (Fin m → ℤ_[B.p]))
    (hμ : χ.μ ^ (B.p ^ n) = 1) (hδ : χ.δ ^ (B.p ^ n) = 1) : ∃ e : Sbr D c n →+* ℂ_[B.p], IsEvalByCharacter χ n e := by
  have := discreteTopology_weightDiamondModPow b n
  obtain ⟨e, h1, h2⟩ := exists_quot_val (A := c.Br) (powMonoidHom (B.p ^ n) : WeightGroup D × Dg D →* WeightGroup D × Dg D).range
    (Subring.subtype _) (theta χ) (theta_kills hμ hδ)
  exact ⟨e, h1, h2⟩

set_option maxHeartbeats 800000 in
theorem evalByCharacter_toBr {m : ℕ} (b : WeightGroup D ≃ₜ* Multiplicative (Fin m → ℤ_[B.p])) {e : Sbr D c n →+* ℂ_[B.p]}
    {g : LevelWeightDiamondAlgebra D c n →+* Ql B.p} (he : IsEvalByCharacter χ n e) (hg : EvS χ n g) (s : LevelWeightDiamondAlgebra D c n) :
    e (toBreveLevelRing D c n s) = algebraMap (Ql B.p) ℂ_[B.p] (g s) := by
  have := discreteTopology_weightDiamondModPow b n
  let ι := algebraMap (Ql B.p) ℂ_[B.p]
  let g' : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) →+* ℂ_[B.p] :=
    { toFun := fun y => ι (g y)
      map_one' := (congrArg ι (map_one g)).trans (map_one ι)
      map_mul' := fun x y => (congrArg ι (map_mul g x y)).trans (map_mul ι _ _)
      map_zero' := (congrArg ι (map_zero g)).trans (map_zero ι)
      map_add' := fun x y => (congrArg ι (map_add g x y)).trans (map_add ι _ _) }
  have hC : ∀ ε > 0, ∃ U : OpenSubgroup (WeightGroup D), ∀ x : WeightIwasawaAlgebra D c, ArtinSoluble.Iwasawa.proj U x = 0 →
      ‖g' (algebraMap (WeightIwasawaAlgebra D c) (MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) x)‖ ≤ ε := fun ε hε => by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε
      (inv_lt_one_of_one_lt₀ (show (1 : ℝ) < B.p by exact_mod_cast B.fp.out.one_lt))
    obtain ⟨U, hU⟩ := hg.1.2.2 k
    exact ⟨U, fun x hx => (le_of_eq_of_le (PadicComplex.norm_extends _ _) (hU x hx)).trans hk.le⟩
  refine Eq.trans (congrArg (fun z => e (iwasawaAlgebraMap (integersToCompletedUnramified c)
    (QuotientGroup.mk' (powMonoidHom (B.p ^ n) : WeightGroup D × Dg D →* WeightGroup D × Dg D).range) QuotientGroup.continuous_mk z))
    (ArtinGaloisProofs.F8R_S.levelLift_eq_iwasawaSectionLift s)) ?_
  exact val_lift (integersToCompletedUnramified c) (QuotientGroup.mk' (powMonoidHom (B.p ^ n) : WeightGroup D × Dg D →* WeightGroup D × Dg D).range)
    QuotientGroup.continuous_mk e g' (fun o => ι o) (fun w => ι (χ.μ w)) (fun d => ι (χ.δ (diamondRepresentativeLift d))) (diamondRepresentativeLift (D := D))
    (fun a => (he.1 (integersToCompletedUnramified c a)).trans rfl)
    (fun w => (he.2 (w, 1)).trans (congrArg ι (by rw [map_one, Units.val_one, mul_one])))
    (fun d => (he.2 (1, diamondRepresentativeLift d)).trans (congrArg ι (by rw [map_one, Units.val_one, one_mul])))
    (fun a => congrArg ι (hg.1.1 a)) (fun w => congrArg ι (hg.1.2.1 w)) (fun d => congrArg ι (hg.2 d)) hC s

end ArtinGaloisProofs.UnramifiedCoeffCharacters

namespace ArtinGalois.Fam.F8t_cl
open ArtinGalois.Fam ArtinGaloisProofs.UnramifiedCoeffCharacters

theorem pChar_holds : ArtinGalois.Fam.F8t_cl.BreveLevelCharacterProperties := by
  unfold ArtinGalois.Fam.F8t_cl.BreveLevelCharacterProperties
  intro _ hS B D c χ
  obtain ⟨m, ⟨b⟩⟩ := (hS B D c).1
  refine ⟨fun n hμ hδ => exists_isEvalByCharacter c b hμ hδ, fun n e g he hg s => evalByCharacter_toBr b he hg s,
    fun n e he s => isEvalByCharacter_le b he s, fun hμ => ?_⟩
  have : T2Space (WeightGroup D) := b.toHomeomorph.symm.t2Space
  have : ArtinSoluble.IsFiniteZpModule B.p (WeightGroup D) :=
    ArtinSoluble.IsFiniteZpModule.of_surjective (b.symm : Multiplicative (Fin m → ℤ_[B.p]) →ₜ* WeightGroup D) b.symm.surjective
  obtain ⟨-, a, ha⟩ := ArtinGaloisProofs.F8R_S.finOrder_cont b χ.μ hμ
  obtain ⟨-, a', ha'⟩ := ArtinGaloisProofs.F8R_S.finOrder_cont (ContinuousMulEquiv.refl (Dg D)) χ.δ χ.fδ
  have : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), max a a' ≤ n := Filter.Eventually.filter_mono hyperfilter_le_cofinite
    (by rw [Nat.cofinite_eq_atTop]; exact eventually_ge_atTop _)
  refine this.mono fun n hn => ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_of_max_le_left hn)
  obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le (le_of_max_le_right hn)
  refine ⟨MonoidHom.ext fun g => ?_, MonoidHom.ext fun g => ?_⟩
  · rw [MonoidHom.pow_apply, hk, pow_add, pow_mul, ← map_pow, ha, one_pow, MonoidHom.one_apply]
  · rw [MonoidHom.pow_apply, hk', pow_add, pow_mul, ← map_pow, ha', one_pow, MonoidHom.one_apply]

end ArtinGalois.Fam.F8t_cl
