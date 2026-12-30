import Gln.AbelianVarieties.ThetaFunctions.Ramification.InertAbove
import Gln.AbelianVarieties.ThetaFunctions.Galois.Generators
import Gln.AbelianVarieties.ThetaFunctions.Galois.CoprimePart
import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.PadicNorms
import Gln.AbelianVarieties.ThetaFunctions.Places.RamifiedPlaces
import Gln.AbelianVarieties.ThetaFunctions.Uniformization.TorsionImage
import Gln.AbelianVarieties.ThetaFunctions.Uniformization.DivisibleTorsion

open Five ThetaGeometricPoints TorusPolarisation.T AnalyticThetaSeries.K ThetaAlgebraization ConjugateThetaModels Matrix Module
noncomputable section
namespace ThetaUniformization.UniformizationLemmas

variable {K M : Fld} {A B C : AbVar K} {e : Qb →+* ℂ} {ε : ℚ → Qb} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : RationalVectorPair (Fin g) →+ ThetaGeometricPoints.Geo A}

theorem exists_inertAbove_fixes_finset [NumberField K] (Y : Finset Qb) :
    ∃ m, ∀ g : Gal K, InertAbove m g.1 → ∀ z ∈ Y, g.1 z = z := by
  have f := finite_ramified (N := (Five.Fix (Y : Set Qb)).comap (Gal K).subtype) ⟨Y, fun _ a => a⟩
  let E₀ := fun w : FinitePrime₄ K => (emb_nonempty w).some
  refine ⟨f.toFinset.sup fun w => (E₀ w).p, fun g ⟨p, hp, e, lt, i⟩ => by_contra fun c => ?_⟩
  let E : Emb (ArithmeticLemmas.prime (e.comp (algebraMap K Qb))) := ⟨p, e, fun _ => Iff.rfl⟩
  have a := Finset.le_sup (f := fun w => (E₀ w).p) (f.mem_toFinset.2 ⟨g, ⟨E, i⟩, c⟩)
  have b := ((E₀ _).placeDivides_iff_dvd _).1 ((E.placeDivides_iff_dvd p).2 dvd_rfl)
  rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq (E₀ _).prime.out hp.out] at b
  exact (b ▸ a).not_gt lt

theorem QuotientThetaModel.img (h : QuotientThetaModel A X π) (σ : Gal K) (a) : ∃ a', σ • π a = π a' := by
  obtain ⟨n, n0, k⟩ := quotientThetaModel_exists_nsmul_eq_zero h a
  obtain ⟨a', e⟩ := h.onto (σ • π a) (isOfFinAddOrder_iff_nsmul_eq_zero.2
    ⟨n, Nat.pos_of_ne_zero n0, by rw [← smul_comm, k, smul_zero]⟩)
  exact ⟨a', e.symm⟩

theorem QuotientThetaModel.two (h : QuotientThetaModel A X π) {j : ℕ} {P : ThetaGeometricPoints.Geo A} (p : 2 ^ j • P = 0) : ∃ a, π a = P :=
  h.onto P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, p⟩)

theorem QuotientThetaModel.unr [NumberField K] [NumberField M] (h : QuotientThetaModel A X π) : ∃ m, ∀ σ : Gal K, InertAbove m σ.1 →
    ∀ (j : ℕ) (P : ThetaGeometricPoints.Geo A), 2 ^ j • P = 0 → σ • P = P := by
  obtain ⟨S, hS⟩ := Five.GeneratorExistence.exists_generators M
  obtain ⟨m₁, h₁⟩ := exists_inertAbove_fixes_finset (K := K) S
  obtain ⟨m₂, h₂⟩ := X.av.unr
  obtain ⟨n, n0, hn⟩ := h.ker.2
  obtain ⟨k, c, hc, d⟩ := TorusPolarisation.T.CoprimePart.part (r := 2) n n0
  refine ⟨max m₁ m₂, fun σ i j P p => ?_⟩
  obtain ⟨a, rfl⟩ := h.two p
  let D : ThetaGeometricPoints.Geo A →+ ThetaGeometricPoints.Geo A := DistribSMul.toAddMonoidHom _ σ - AddMonoidHom.id _
  have hD : ∀ P, D P = σ • P - P := fun _ => rfl
  rw [← sub_eq_zero, ← hD]
  refine eq_zero_on_two_pow_torsion_of_bounded_order π D hc d (exists_eq_nsmul_ratVector (by positivity)) (fun j a p => ?_) j a p
  obtain ⟨a', e⟩ := h.img σ a
  obtain ⟨γ, hγ⟩ : ∃ γ : Gal M, σ.1 = γ.1 :=
    ⟨⟨σ.1, hS _ (h₁ σ (inertAbove_mono i (le_max_left ..)))⟩, rfl⟩
  have u := h.gal γ σ hγ a a' e
  rw [h₂ γ (hγ ▸ inertAbove_mono i (le_max_right ..)) j _ (by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact h.ker.1 ((map_nsmul π _ _).trans p))] at u
  rw [hD, e, ← map_sub, ← map_nsmul]
  exact hn _ (QuotientAddGroup.eq_iff_sub_mem.1 u.symm)

end ThetaUniformization.UniformizationLemmas

end
