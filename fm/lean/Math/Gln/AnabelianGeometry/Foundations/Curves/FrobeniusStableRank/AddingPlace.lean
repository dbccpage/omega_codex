import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusStableRank.Statements
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusStableRank.OneDimensionalKernel
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusStableRank.KernelAction

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B
open Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exists_split_riemannRochAddLocalSubmodule (C : Set (HPlace k F)) (x : HPlace k F) :
    ∃ S S' : Set (HPlace k F), (∀ V, V ∈ S ∨ V ∈ S') ∧ x ∈ S ∧ x ∉ S' ∧
      ∀ E f, f ∈ riemannRochAddLocalSubmodule k C E ↔ ∃ a b, HasOrderGeOn S E a ∧ HasOrderGeOn S' E b ∧ a + b = f := by
  by_cases hx : x ∈ C
  · exact ⟨C, Cᶜ, fun V => _root_.em (V ∈ C), hx, fun h => h hx, fun E f => mem_riemannRochAddLocalSubmodule_iff_compl_right⟩
  · exact ⟨Cᶜ, C, fun V => (_root_.em (V ∈ C)).symm, hx, hx, fun E f => mem_riemannRochAddLocalSubmodule_iff_compl_left⟩

theorem exists_isFrobeniusPowerOperator (p al : ℕ) (hp : p.Prime) [CharP F p] (σ : k ≃+* k)
    (hσ : ∀ c, σ c = c ^ (p ^ al)) (C : Set (HPlace k F)) {D E : HDiv k F} {H : F}
    (hH : InL ((((p ^ al : ℕ) : ℤ) - 1) • D) H) (hDE : ∀ V, D V ≤ E V) :
    ∃ T : DualCohomologyQuotient k C E →+ DualCohomologyQuotient k C E, IsFrobeniusPowerOperator C E (p ^ al) H T := by
  haveI := Fact.mk hp
  let φ : F →ₛₗ[(σ : k →+* k)] F :=
    { toFun := fun f => H * f ^ (p ^ al)
      map_add' := fun f g => by
        show H * (f + g) ^ (p ^ al) = H * f ^ (p ^ al) + H * g ^ (p ^ al)
        rw [add_pow_char_pow, mul_add]
      map_smul' := fun c f => by
        simp only [RingHom.coe_coe, hσ, Algebra.smul_def, mul_pow, map_pow]
        ring }
  have hle : riemannRochAddLocalSubmodule k C (-E) ≤ (riemannRochAddLocalSubmodule k C (-E)).comap φ := fun f hf =>
    mul_frobenius_pow_mem_localSubmodule (fun E f => mem_riemannRochAddLocalSubmodule_iff_compl_left) p al hp hH hDE hf
  exact ⟨(Submodule.mapQ _ _ φ hle).toAddMonoidHom, fun f => rfl⟩

theorem frobeniusPowerOperator_map_smul (p al : ℕ) (σ : k ≃+* k) (hσ : ∀ c, σ c = c ^ (p ^ al))
    (C : Set (HPlace k F)) {E : HDiv k F} {H : F} (T : DualCohomologyQuotient k C E →+ DualCohomologyQuotient k C E)
    (hT : IsFrobeniusPowerOperator C E (p ^ al) H T) : ∀ (c : k) (ξ : DualCohomologyQuotient k C E), T (c • ξ) = σ c • T ξ := by
  intro c ξ
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  rw [← Submodule.Quotient.mk_smul, hT, hT, ← Submodule.Quotient.mk_smul]
  congr 1
  rw [hσ, Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow]
  ring

theorem stableRankAddPlace_holds : StableRankAddPlace := by
  intro k L _ _ _ p al C hdat D H hD hH
  obtain ⟨hk, hp, hc, hal, hF, hCf, hCn⟩ := hdat
  haveI := hk
  haveI := hc
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  have hq : 1 ≤ p ^ al := Nat.one_le_pow _ _ hp.pos
  have hH' : InL ((((p ^ al : ℕ) : ℤ) - 1) • D) H := by
    have := mem_LSp_iff_inL.1 hH
    push_cast
    exact this
  let σ : k ≃+* k := iterateFrobeniusEquiv k p al
  have hσ : ∀ c, σ c = c ^ (p ^ al) := fun c => by
    simp [σ, coe_iterateFrobeniusEquiv, iterateFrobenius_def]
  refine ⟨exists_isFrobeniusPowerOperator p al hp σ hσ C hH' (fun V => le_rfl), ?_⟩
  rintro x r r' ⟨T, hT, rfl⟩ ⟨T', hT', rfl⟩
  obtain ⟨⟨g, hg⟩, hunif, -, -, -, h1, -⟩ := PadicSections.V.CBaseT_base k L hF
  have hdeg : HDiv.deg (D + Finsupp.single x 1 : HDiv k L) = D.deg + 1 := by
    have e : HDiv.deg (D + Finsupp.single x 1 : HDiv k L) =
        D.deg + HDiv.deg (Finsupp.single x 1 : HDiv k L) := (degHom k L).map_add D _
    rw [e, deg_single_of_forall_deg_eq_one h1]
  obtain ⟨hfd, hdim⟩ := dualCohomologyDimension_holds k L hF g hg C hCf hCn D hD
  obtain ⟨hfd', hdim'⟩ := dualCohomologyDimension_holds k L hF g hg C hCf hCn (D + Finsupp.single x 1) (by omega)
  haveI := hfd
  haveI := hfd'
  have hle : riemannRochAddLocalSubmodule k C (-(D + Finsupp.single x 1)) ≤ (riemannRochAddLocalSubmodule k C (-D)).comap LinearMap.id := by
    intro f hf
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_riemannRochAddLocalSubmodule_iff_compl_left.1 hf
    exact mem_riemannRochAddLocalSubmodule_iff_compl_left.2 ⟨a, b, hasOrderGeOn_mono neg_add_single_apply_le ha, hasOrderGeOn_mono neg_add_single_apply_le hb, rfl⟩
  let π : DualCohomologyQuotient k C (D + Finsupp.single x 1) →ₗ[k] DualCohomologyQuotient k C D := Submodule.mapQ _ _ LinearMap.id hle
  have hπ : Function.Surjective π := by
    intro ξ
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
    exact ⟨Submodule.Quotient.mk f, rfl⟩
  have hcm : ∀ v, π (T' v) = T (π v) := by
    intro v
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    rw [hT' f]
    exact (hT f).symm
  have hdimeq : Module.finrank k (DualCohomologyQuotient k C (D + Finsupp.single x 1)) =
      Module.finrank k (DualCohomologyQuotient k C D) + 1 := by omega
  have hstart : ∀ v ∈ LinearMap.ker π, ∃ S S' : Set (HPlace k L), (∀ V, V ∈ S ∨ V ∈ S') ∧ x ∈ S ∧
      (∀ E f, f ∈ riemannRochAddLocalSubmodule k C E ↔ ∃ a b, HasOrderGeOn S E a ∧ HasOrderGeOn S' E b ∧ a + b = f) ∧
      ∃ a, HasOrderGeOn S (-D) a ∧ v = Submodule.Quotient.mk a := by
    intro v hv
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    have hf : f ∈ riemannRochAddLocalSubmodule k C (-D) := by
      rw [LinearMap.mem_ker] at hv
      exact (Submodule.Quotient.mk_eq_zero _).1 hv
    obtain ⟨S, S', hcov, hxS, hxS', hM⟩ := exists_split_riemannRochAddLocalSubmodule C x
    obtain ⟨a, ha, hfa⟩ := exists_hasOrderGeOn_sub_mem_add_single hM hxS' hf
    exact ⟨S, S', hcov, hxS, hM, a, ha, (Submodule.Quotient.eq _).2 hfa⟩
  refine stableRank_eq_add_ite_of_ker σ T' T (frobeniusPowerOperator_map_smul p al σ hσ C T' hT') π hπ hcm hdimeq _ ?_ ?_
  · intro hP v hv h0
    obtain ⟨S, S', hcov, hxS, hM, a, ha, rfl⟩ := hstart v hv
    have hP' : HasPoleOrderAt x H ((((p ^ al : ℕ) : ℤ) - 1) * D x) := by push_cast; exact hP
    rw [hT'] at h0
    obtain ⟨u, hu⟩ := hunif x
    have hm := (Submodule.Quotient.mk_eq_zero _).1 h0
    exact (Submodule.Quotient.mk_eq_zero _).2
      (mem_add_single_of_mul_pow_mem hM hxS (eq_zero_of_hasOrderGeOn_cover hF hcov hD) hu hq hH' hP' ha hm)
  · intro hP v hv
    obtain ⟨S, S', hcov, hxS, hM, a, ha, rfl⟩ := hstart v hv
    have hP' : ¬ HasPoleOrderAt x H ((((p ^ al : ℕ) : ℤ) - 1) * D x) := by push_cast; exact hP
    rw [hT']
    exact (Submodule.Quotient.mk_eq_zero _).2 (mul_pow_mem_add_single_of_not_hasPoleOrderAt hM hq hH' hP' ha)

end G
end PadicSections
