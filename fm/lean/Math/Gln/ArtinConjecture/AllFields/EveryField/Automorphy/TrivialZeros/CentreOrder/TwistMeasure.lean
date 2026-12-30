import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Primitive
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.TwistedLineCharacter
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter
open Iwasawa
variable {p : ℕ} [Fact p.Prime] {R G : Type} [CommRing R] [IsCNL R] [PComplete p R] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {χ : G →* Rˣ}

variable (R) in
def cf (k : ℤ) : 𝕆 R →+ R := .mk' (𝕆.coeff k) (𝕆.isLinear_coeff k).1

theorem coeff_algebraMap_mul₂ (k) (r : R) (x : 𝕆 R) : cf R k (algebraMap R _ r * x) = r * cf R k x := by rw [← Algebra.smul_def]; exact (𝕆.isLinear_coeff k).2 r x

theorem co_eq (x : 𝔸 R G) (U g k) : co x U g k = cf R k ((proj U x).coeff (g : G ⧸ U.toSubgroup)) := rfl

theorem ext_co {a b : 𝔸 R G} (h : ∀ U g k, co a U g k = co b U g k) : a = b :=
  ext_coeff fun U => QuotientGroup.mk_surjective.forall.2 fun g => 𝕆.ext (h U g)

variable (sm : ∀ g, (χ g).1 - 1 ∈ maximalIdeal R)
include sm

set_option maxHeartbeats 800000 in
theorem co_tw {I : Ideal R} {U : OpenSubgroup G} (h : ∀ g ∈ U, (χ g).1 - 1 ∈ I) (x : 𝔸 R G) (g k) : co (tw χ x) U g k - χ g * co x U g k ∈ I := by
  obtain ⟨a, b, -⟩ := Det.tw_spec sm
  obtain ⟨Δ, e⟩ : ∃ Δ : 𝔸 R G →+ R, ∀ x, Δ x = co (tw χ x) U g k - χ g * co x U g k :=
    ⟨.mk' (fun x => co (tw χ x) U g k - χ g * co x U g k) fun _ _ => by simp [co_eq]; ring, fun _ => rfl⟩
  have ker (x) (m : x ∈ RingHom.ker (proj (A := 𝕆 R) U)) : Δ x ∈ I := by
    rw [ker_proj] at m
    induction m using Submodule.closure_induction with
    | zero => simp
    | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
    | smul_mem y _ m =>
      obtain ⟨u, m, rfl⟩ := m
      have o : proj U (of (𝕆 R) u) = 1 := by rw [proj_of, (QuotientGroup.eq_one_iff u).2 m]; rfl
      have : proj U (tw χ (y * (of _ u - 1))) = algebraMap R (𝕆 R) (χ u - 1) • proj U (tw χ y) := by
        simp only [map_mul, map_sub, map_one, b, o, AlgHom.commutes, Algebra.smul_def]; ring
      rw [e, smul_eq_mul, co_eq, co_eq, this, map_mul (proj U), map_sub (proj U), o, map_one, sub_self, mul_zero]
      rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, coeff_algebraMap_mul₂]
      exact sub_mem (I.mul_mem_right _ (h u m)) (by simp)
  obtain ⟨y, q, m⟩ : ∃ y, proj U y = proj U x ∧ Δ y ∈ I := by
    induction proj U x using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add _ _ u v => obtain ⟨⟨a, rfl, i⟩, b, rfl, j⟩ := And.intro u v; exact ⟨a + b, map_add (proj U) a b, by rw [Δ.map_add]; exact add_mem i j⟩
    | single u r =>
      obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective u
      have (r : 𝕆 R) : proj U (algebraMap _ _ r * of (𝕆 R) u) = .single (u : G ⧸ U.toSubgroup) r := by simp
      refine ⟨_, this r, ?_⟩
      rw [e, map_mul (tw χ), a, b, ← mul_assoc, ← map_mul (algebraMap (𝕆 R) _), co_eq, co_eq, this, this, mul_comm r]
      by_cases q : (g : G ⧸ U.toSubgroup) = u
      · simpa [q, coeff_algebraMap_mul₂, mul_sub, sub_mul] using I.mul_mem_right (cf R k r) (I.mul_mem_left (χ g) (h _ (QuotientGroup.eq.1 q)))
      · simp [q]
  simpa [← e] using add_mem (ker (x - y) (by simp [q])) m

theorem eq_tw [IsDomain R] (hp : (p : R) ∈ maximalIdeal R) {d : R} (ne : d ≠ 0) {x y : 𝔸 R G}
    (h : ∀ e : ℕ, ∃ V, ∀ U ≤ V, ∀ g k, d * (co y U g k - χ g * co x U g k) ∈ maximalIdeal R ^ e) : y = tw χ x := ext_co fun U g k => by
  refine sub_eq_zero.1 ((mul_eq_zero.1 (Adic.eq_zero (maximalIdeal R) fun e => ?_)).resolve_left ne)
  obtain ⟨⟨V, a⟩, V', b⟩ := And.intro (h e) (AdicCont.of_sub_one_mem hp sm e)
  have sub (U g) : co y U g k - co (tw χ x) U g k = co (y - tw χ x) U g k := by simp [co_eq]
  have (g : G) := sub_mem (a (V ⊓ V' ⊓ U) (fun _ m => m.1.1) g k) (Ideal.mul_mem_left _ d (co_tw sm (U := V ⊓ V' ⊓ U) (fun g m => b g m.1.2) x g k))
  simp only [← mul_sub, sub_sub_sub_cancel_right, sub] at this ⊢
  generalize y - tw χ x = z at this ⊢
  rw [co_eq, ← transition_proj (inf_le_right : V ⊓ V' ⊓ U ≤ U)]
  change d * cf R k (Finsupp.mapDomain _ (proj _ z).coeff _) ∈ _
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, map_sum, Finset.mul_sum]
  refine sum_mem (QuotientGroup.forall_mk.2 fun g _ => ?_)
  rw [Finsupp.single_apply]; split_ifs; exacts [this g, by simp]

end ArtinAllFields.EF.MC.TwistedLineCharacter
