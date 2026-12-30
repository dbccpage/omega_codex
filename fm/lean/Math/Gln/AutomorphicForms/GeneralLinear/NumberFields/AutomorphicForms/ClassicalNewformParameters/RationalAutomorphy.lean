import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.ParameterSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.Theorem

open NumberField Filter RamanujanSelberg
open GaussianFoundations LanglandsGroupTheory
open ModelCorollaries.Statement (Corresponds)

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.RationalAutomorphy
open GeneralLinearForms.Local
variable {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Integers.Cover Θ Z} (Λ : Labels N ℚ) {d : ℕ}

theorem top (z : Z) : z ∈ Λ.group := by
  rw [Subgroup.index_eq_one.1 (Λ.3.trans (Module.finrank_self ℚ))]; trivial

def incl : Λ.group →ₜ* Z := ⟨Λ.group.subtype, continuous_subtype_val⟩
def into : Z →ₜ* Λ.group := ⟨(MonoidHom.id Z).codRestrict _ (top Λ), continuous_id.subtype_mk _⟩

theorem roots_conj (a b : Matrix.unitaryGroup (Fin d) ℂ) : (a * b * a⁻¹).1.charpoly = b.1.charpoly := by
  rw [Submonoid.coe_mul, Matrix.charpoly_mul_comm, ← Submonoid.coe_mul, inv_mul_cancel_left]

theorem place : ∃ e : Nat.Primes ≃ Pl ℚ, ∀ p, Ideal.absNorm (e p).asIdeal = p ∧ ((p : ℕ) : 𝓞 ℚ) ∈ (e p).asIdeal :=
  Main.Top.rational_places_aux_one.imp fun _ h p => ⟨(h p).1, ((h p).2 p).1.2 dvd_rfl⟩

theorem corr (ρ : Rep Z d) (β : ℕ → Multiset ℂ) :
    Corresponds Λ (ρ.comp (incl Λ)) (sys β) ↔ ∀ᶠ p in cofinite, (ρ (frob N p)).1.charpoly.roots = β p := by
  obtain ⟨e, he⟩ := place
  have key : ∀ᶠ p in cofinite, ∃ u, Λ.IsFrob (e p) u ∧ (ρ u).1.charpoly = (ρ (frob N p)).1.charpoly := by
    filter_upwards [Λ.cycles] with p hc
    obtain ⟨g, -, hu⟩ := hc _ (isFrobenius_frob N p)
    have m := Maass.Legs.mem_primesAbove.2 (he p).2
    obtain ⟨u, hu, cu⟩ := hu ⟨e p, m⟩
    have one : primeDegree (e p) = 1 := by
      show ArithmeticFunction.cardFactors (Ideal.absNorm (e p).asIdeal) = 1
      rw [(he p).1, ArithmeticFunction.cardFactors_apply_prime p.2]
    rw [one, pow_one] at hu
    refine ⟨u, ⟨cu, p, _, m, (isFrobenius_frob N p).conj (g ⟨e p, m⟩)⁻¹, by rw [one, pow_one, inv_inv, hu]⟩, ?_⟩
    rw [hu, map_mul, map_mul, map_inv, ← roots_conj (ρ (g ⟨e p, m⟩))⁻¹ (ρ (frob N p)), inv_inv]
  constructor
  · intro h
    filter_upwards [key, e.injective.tendsto_cofinite.eventually h] with p ⟨u, f, k⟩ h
    rw [← k]
    exact (h.2 u f).trans (by rw [sys, (he p).1])
  · intro h
    filter_upwards [e.symm.injective.tendsto_cofinite.eventually (key.and h), Λ.eventually_conj (ρ.comp (incl Λ)) (FiniteCoverTheory.Join.lie_unitary d)] with v ⟨⟨u, f, k⟩, h⟩ c
    obtain ⟨p, rfl⟩ := e.surjective v
    rw [e.symm_apply_apply] at f k h
    refine ⟨⟨u, f⟩, fun w fw => ?_⟩
    obtain ⟨g, hg⟩ := c u w f fw
    rw [hg, map_mul, map_mul, map_inv, roots_conj, sys, (he p).1, ← h, ← k]; rfl

theorem rank {Y : RealIsobaricSum ℚ} {γ} (h : Has Y γ) (c : ∀ᶠ v in cofinite, (γ v).card = d) : Y.rank = d := by
  obtain ⟨e, -⟩ := place
  have := Infinite.of_injective _ e.injective
  obtain ⟨v, ⟨b, hb, eb⟩, c⟩ := (h.2.and c).exists
  rw [← c, eb, Multiset.card_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Multiset.card_map, (hb i).1]

include Λ in
theorem aut (hE : Equipped L) (a : IsAbsolute N) (R : MainTheorems₃.Result) (d) (ρ : Rep Z d) (β : ℕ → Multiset ℂ)
    (h : ∀ᶠ p in cofinite, (ρ (frob N p)).1.charpoly.roots = β p) :
    ∃ Y, Has Y (sys β) ∧ Y.rank = d ∧ ((ModelCorollaries.Statement.IsIrreducible fun z => (ρ z).1) → Y.r = 1) := by
  obtain ⟨⟨-, -, -, _, _, P⟩, -⟩ := R
  obtain ⟨-, wa, -, cor⟩ := P.covers ℚ
  have k := (corr Λ ρ β).2 h
  have c : ∀ᶠ v in cofinite, (sys β v).card = d := k.mono fun v ⟨⟨u, f⟩, k⟩ => by
    rw [← k u f]; simp [IsAlgClosed.card_roots_eq_natDegree]
  suffices ∃ Y, Has Y (sys β) ∧ ((ModelCorollaries.Statement.IsIrreducible fun z => (ρ z).1) → Y.r = 1) from this.imp fun Y y => ⟨y.1, rank y.1 c, y.2⟩
  by_cases i : ModelCorollaries.Statement.IsIrreducible fun z => (ρ z).1
  · obtain ⟨e, he⟩ := ((cor.3 L Θ Z N hE a).2 Λ).1 d i.1
    let r : {r : ModelCorollaries.Statement.Rep Λ.group d // ModelCorollaries.Statement.IsIrreducible fun g => (r g).1} :=
      ⟨ρ.comp (incl Λ), i.1, fun V s => i.2 V fun z => s (into Λ z)⟩
    obtain ⟨⟨f⟩, hf⟩ := e.surjective (Quot.mk _ r)
    obtain ⟨g, hg⟩ := (LanglandsGroupStatements.s_eig ℚ).2 d i.1 (Link.ofReleaseK f)
    refine ⟨⟨1, fun _ => g, 0⟩, ⟨fun _ => rfl, ?_⟩, fun _ => rfl⟩
    filter_upwards [k, (he f r).1 hf, (Link.ofReleaseK f).S.eventually_cofinite_notMem] with v ⟨⟨u, fr⟩, k⟩ k' n
    exact (LocalInverseRoots.sat_iff fun _ => rfl).2 ⟨fun _ => _, fun _ => hg v n, by rw [← k u fr]; exact (k'.2 u fr).trans (Fin.sum_univ_one fun _ => _).symm⟩
  · exact (LocalInverseRoots.has ((wa L Θ hE _).1 ⟨Z, N, Λ, d, _, k.mono fun _ => And.right⟩)).imp fun _ y => ⟨y, fun j => (i j).elim⟩

end GeneralLinearForms.ClassicalNewforms.RationalAutomorphy
