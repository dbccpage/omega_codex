import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.HeckePolynomialSplitting
set_option autoImplicit false
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGaloisProofs.FamilyInductionStep
open ArtinGalois.Fam
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)

theorem comm_mem {K1 K2 : Fld} {l : ℕ} (hc : ArtinGalois.Data.CycExt l K1 K2) {a b : AbsGaloisRat} (ha : a ∈ Gal K1) (hb : b ∈ Gal K1) :
    a * b * a⁻¹ * b⁻¹ ∈ Gal K2 := by
  obtain ⟨-, -, -, hn, σ, hσ, hcyc⟩ := hc
  have pres : ∀ g ∈ Gal K1, ∀ x ∈ K2, g x ∈ K2 := hn
  obtain ⟨m1, e1⟩ := hcyc a ha
  obtain ⟨m2, e2⟩ := hcyc b hb
  obtain ⟨m3, e3⟩ := hcyc a⁻¹ (inv_mem ha)
  obtain ⟨m4, e4⟩ := hcyc b⁻¹ (inv_mem hb)
  have spres : ∀ k : ℕ, ∀ x ∈ K2, (σ ^ k) x ∈ K2 := fun k x hx => pres _ (pow_mem hσ k) x hx
  have ea : ∀ x ∈ K2, (σ ^ (m1 + m3)) x = x := by
    intro x hx
    have h : a (a⁻¹ x) = x := by simp
    rw [e3 x hx, e1 _ (spres _ _ hx)] at h
    rw [pow_add, AlgEquiv.mul_apply]
    exact h
  have eb : ∀ x ∈ K2, (σ ^ (m2 + m4)) x = x := by
    intro x hx
    have h : b (b⁻¹ x) = x := by simp
    rw [e4 x hx, e2 _ (spres _ _ hx)] at h
    rw [pow_add, AlgEquiv.mul_apply]
    exact h
  rintro ⟨x, hx⟩
  show (a * b * a⁻¹ * b⁻¹) x = x
  simp only [AlgEquiv.mul_apply]
  rw [e4 x hx, e3 _ (spres _ _ hx), e2 _ (spres _ _ (spres _ _ hx)), e1 _ (spres _ _ (spres _ _ (spres _ _ hx)))]
  simp only [← AlgEquiv.mul_apply, ← pow_add]
  have : m1 + (m2 + (m3 + m4)) = (m1 + m3) + (m2 + m4) := by omega
  rw [this, pow_add, AlgEquiv.mul_apply, eb x hx, ea x hx]

theorem sol_step {K1 K2 K : Fld} {l : ℕ} (hc : ArtinGalois.Data.CycExt l K1 K2) (hs : Sol K2 K) : Sol K1 K := by
  obtain ⟨m, hm⟩ := hs
  have hle : K1 ≤ K2 := hc.1
  have key : ∀ n, (derivedSeries (Gal K1) (n + 1)).map (Gal K1).subtype ≤ (derivedSeries (Gal K2) n).map (Gal K2).subtype := by
    intro n
    induction n with
    | zero =>
      rw [derivedSeries_succ, derivedSeries_zero, Subgroup.map_le_iff_le_comap, Subgroup.commutator_le]
      intro a _ b _
      rw [derivedSeries_zero, Subgroup.mem_comap]
      refine ⟨⟨a.1 * b.1 * a.1⁻¹ * b.1⁻¹, comm_mem hc a.2 b.2⟩, Subgroup.mem_top _, rfl⟩
    | succ n ih =>
      rw [derivedSeries_succ, Subgroup.map_commutator, derivedSeries_succ (Gal K2), Subgroup.map_commutator]
      exact Subgroup.commutator_mono ih ih
  exact ⟨m + 1, (key m).trans hm⟩

theorem prod_eq_multiset {L : Type} [Field L] {N : ℕ} (a b : Fin N → L)
    (h : ∏ i, (1 - C (a i) * X) = ∏ i, (1 - C (b i) * X)) :
    Multiset.map a Finset.univ.val = Multiset.map b Finset.univ.val := by
  have hr : ∀ α : Fin N → L, reflect N (∏ i, (1 - C (α i) * X)) = ∏ i, (X - C (α i)) := by
    intro α
    have hd : (∏ i, (X - C (α i))).natDegree = N := by
      rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (α i))]
      simp
    rw [← ArtinGaloisProofs.FamilyInductionBase.rev_prod, reverse, hd, reflect_reflect]
  have e := congrArg (reflect N) h
  rw [hr, hr] at e
  have := congrArg Polynomial.roots e
  have hp : ∀ α : Fin N → L, ∏ i, (X - C (α i)) = ((Multiset.map α Finset.univ.val).map fun z => X - C z).prod := by
    intro α; rw [Multiset.map_map]; rfl
  rwa [hp, hp, roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at this

theorem powRoots_trans {S T : Type} [CommRing S] [CommRing T] {N f1 f2 : ℕ} (j : S →+* T) {P1 : T[X]}
    {P2 R2 : S[X]} (h1 : PowRoots N f1 P1 (P2.map j)) (h2 : PowRoots N f2 P2 R2) :
    PowRoots N (f1 * f2) P1 (R2.map j) := by
  intro L _ _ y
  obtain ⟨α, hα1, hα2⟩ := h1 L y
  obtain ⟨β, hβ1, hβ2⟩ := h2 L (y.comp j)
  have e : ∏ i, (1 - C (α i ^ f1) * X) = ∏ i, (1 - C (β i) * X) := by
    rw [← hα2, ← hβ1, Polynomial.map_map]
  have hm := prod_eq_multiset _ _ e
  refine ⟨α, hα1, ?_⟩
  rw [Polynomial.map_map, hβ2]
  have h3 : ∀ γ : Fin N → L, ∏ i, (1 - C (γ i ^ f2) * X) =
      ((Multiset.map γ Finset.univ.val).map fun z => 1 - C (z ^ f2) * X).prod := by
    intro γ; rw [Multiset.map_map]; rfl
  rw [h3, ← hm, Multiset.map_map]
  simp only [Function.comp_def, ← pow_mul]
  rfl
end ArtinGaloisProofs.FamilyInductionStep
