import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.MackeyFormula.ResidueDegree
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_mackey
open ArtinGalois.Pair

section gen
variable {F K₁ K₂ : Type} [Field F] [NumberField F] [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂]
  [Algebra F K₁] [Algebra F K₂] {r : ℕ} {L : Fin r → Type} [∀ i, Field (L i)] [∀ i, NumberField (L i)]
  [∀ i, Algebra K₁ (L i)] [∀ i, Algebra K₂ (L i)]

theorem dvd_and_div {fx f₂ fy f₁ m : ℕ} (h₁ : 0 < f₁) (h₂ : 0 < f₂) (hx : 0 < fx) (he : fx * f₂ = fy * f₁)
    (hl : fx * f₂ = Nat.lcm f₁ f₂) : (fx ∣ m ↔ f₁ ∣ f₂ * m) ∧ (fx ∣ m → fy * (m / fx) = f₂ * m / f₁) := by
  refine ⟨⟨fun ⟨k, hk⟩ => ⟨fy * k, ?_⟩, fun h => ?_⟩, fun ⟨k, hk⟩ => ?_⟩
  · rw [hk, ← mul_assoc, mul_comm f₂, he, mul_comm fy, mul_assoc]
  · have h2 : fx * f₂ ∣ m * f₂ := by rw [hl]; exact Nat.lcm_dvd (mul_comm f₂ m ▸ h) (dvd_mul_left _ _)
    exact Nat.dvd_of_mul_dvd_mul_right h₂ h2
  · subst hk
    rw [Nat.mul_div_cancel_left _ hx, ← mul_assoc, mul_comm f₂, he, mul_comm fy f₁, mul_assoc, Nat.mul_div_cancel_left _ h₁]

theorem mackey_gen (hc : AlgebraMapsAgreeOnBase F K₁ K₂ L) (hu : Univ F K₁ K₂ L) (b : Dat K₁) :
    EqAtAlmostAllPlaces (res K₂ (ind F b)) (∑ i, ind K₂ (res (L i) b)) := by
  obtain ⟨D, D0, hD⟩ := denom hc hu
  have hgood : ∀ i, ∀ᶠ x : RamanujanSelberg.Pl (L i) in cofinite,
      x.asIdeal.ramificationIdx (𝓞 K₂) = 1 ∧ (D : 𝓞 (L i)) ∉ x.asIdeal := by
    intro i
    refine RamanujanSelberg.CuspFormVectorClauses.e_ae.and ?_
    have h0 : Ideal.span {(D : 𝓞 (L i))} ≠ ⊥ := by simpa using D0
    filter_upwards [(Ideal.finite_factors h0).compl_mem_cofinite] with x hx c
    exact hx (Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 c))
  have h1 : ∀ᶠ w : RamanujanSelberg.Pl K₂ in cofinite, ∀ u : RamanujanSelberg.Pl K₁, u.under (𝓞 F) = w.under (𝓞 F) →
      u.asIdeal.ramificationIdx (𝓞 F) = 1 := by
    have h := RamanujanSelberg.CuspFormVectorClauses.eventually_cofinite_forall_under_eq₂ (F := F) (RamanujanSelberg.CuspFormVectorClauses.e_ae (F := F) (K := K₁))
    refine eventually_cofinite.2 (((eventually_cofinite.1 h).biUnion fun v _ => RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K₂) v).subset ?_)
    intro w hw
    exact Set.mem_biUnion (x := w.under (𝓞 F)) hw rfl
  have h2 : ∀ᶠ w : RamanujanSelberg.Pl K₂ in cofinite, ∀ i, ∀ x : RamanujanSelberg.Pl (L i), x.under (𝓞 K₂) = w →
      x.asIdeal.ramificationIdx (𝓞 K₂) = 1 ∧ (D : 𝓞 (L i)) ∉ x.asIdeal :=
    eventually_all.2 fun i => RamanujanSelberg.CuspFormVectorClauses.eventually_cofinite_forall_under_eq₂ (hgood i)
  show ∀ᶠ w in cofinite, _
  filter_upwards [h1, h2] with w hw1 hw2 m _
  set f₂ := fd F w with hf₂
  let v := w.under (𝓞 F)
  let U := (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K₁) v).toFinset
  let S : Finset (Σ i, RamanujanSelberg.Pl (L i)) := Finset.univ.sigma fun i => (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := L i) w).toFinset
  have memS : ∀ s : Σ i, RamanujanSelberg.Pl (L i), s ∈ S ↔ s.2.under (𝓞 K₂) = w := fun s => by simp [S]
  have hU : ∀ s ∈ S, s.2.under (𝓞 K₁) ∈ U := fun s hs => by
    rw [Set.Finite.mem_toFinset]
    show (s.2.under (𝓞 K₁)).under (𝓞 F) = v
    rw [under_comm hc, (memS s).1 hs]
  let S' : RamanujanSelberg.Pl K₁ → Finset (Σ i, RamanujanSelberg.Pl (L i)) := fun u => S.filter fun s => s.2.under (𝓞 K₁) = u
  have hle : ∀ u ∈ U, ∑ s ∈ S' u, fd K₂ s.2 ≤ fd F u := fun u _ => res_le hc hD u w (S' u) fun s hs => by
    obtain ⟨hs, hsu⟩ := Finset.mem_filter.1 hs
    exact ⟨(hw2 _ _ ((memS s).1 hs)).2, hsu, (memS s).1 hs⟩
  have htot : ∑ u ∈ U, ∑ s ∈ S' u, fd K₂ s.2 = ∑ u ∈ U, fd F u := by
    rw [Finset.sum_fiberwise_of_maps_to hU (fun s => fd K₂ s.2), Finset.sum_sigma]
    have e₁ : ∑ u ∈ U, fd F u = Module.finrank F K₁ :=
      RamanujanSelberg.CuspFormVectorClauses.sum_f v fun u hu => hw1 u hu
    rw [e₁, ← rank_sum hc hu]
    exact Finset.sum_congr rfl fun i _ => RamanujanSelberg.CuspFormVectorClauses.sum_f w fun x hx => (hw2 i x hx).1
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 htot
  have eL : res K₂ (ind F b) w m =
      ∑ u ∈ U, if fd F u ∣ f₂ * m then (fd F u : ℂ) * b u (f₂ * m / fd F u) else 0 :=
    finsum_mem_eq_finite_toFinset_sum _ _
  have eR : (∑ i, ind K₂ (res (L i) b)) w m = ∑ s ∈ S,
      if fd K₂ s.2 ∣ m then (fd K₂ s.2 : ℂ) * b (s.2.under (𝓞 K₁)) (fd K₁ s.2 * (m / fd K₂ s.2)) else 0 := by
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => finsum_mem_eq_finite_toFinset_sum _ _
  rw [eL, eR, ← Finset.sum_fiberwise_of_maps_to hU]
  refine Finset.sum_congr rfl fun u huU => ?_
  have key : ∀ s ∈ S' u,
      (if fd K₂ s.2 ∣ m then (fd K₂ s.2 : ℂ) * b (s.2.under (𝓞 K₁)) (fd K₁ s.2 * (m / fd K₂ s.2)) else 0) =
      (fd K₂ s.2 : ℂ) * (if fd F u ∣ f₂ * m then b u (f₂ * m / fd F u) else 0) := by
    intro s hs
    obtain ⟨hs, hsu⟩ := Finset.mem_filter.1 hs
    obtain ⟨he, hl⟩ := res_deg hc hD s.1 s.2 (hw2 _ _ ((memS s).1 hs)).2
    rw [hsu, (memS s).1 hs] at he hl
    obtain ⟨i₁, i₂⟩ := dvd_and_div (m := m) (fd_pos F u) (fd_pos F w) (fd_pos K₂ s.2) he hl
    by_cases h : fd K₂ s.2 ∣ m
    · rw [if_pos h, if_pos (i₁.1 h), hsu, i₂ h]
    · rw [if_neg h, if_neg (mt i₁.2 h), mul_zero]
  rw [Finset.sum_congr rfl key, ← Finset.sum_mul, ← Nat.cast_sum, heq u huU]
  split_ifs <;> simp

end gen
end ArtinGaloisProofs.e_mackey

namespace ArtinGalois.EN
theorem nMackey_holds : NMackey := by
  intro F K₁ K₂ _ _ _ _ _ _ _ _
  refine ⟨ArtinGaloisProofs.e_mackey.dec_exists, fun d b => ?_⟩
  letI := d.nf
  letI := d.a₁
  letI := d.a₂
  exact ArtinGaloisProofs.e_mackey.mackey_gen (L := fun i => d.M i) d.comm d.univ b
end ArtinGalois.EN
