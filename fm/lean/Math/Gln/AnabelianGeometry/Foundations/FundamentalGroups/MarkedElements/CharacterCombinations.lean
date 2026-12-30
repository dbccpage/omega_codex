import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerCocycles.DualCharacters
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerCocycles.InertiaGenerators

noncomputable section

namespace PadicSections
namespace G
namespace MarkedDualCharacters

open B GenusZeroPrimeToP HR

def charLinearCombination {G : Type} [Group G] {N : ℕ} (s t : ZMod N) (φ ψ : G →* Multiplicative (ZMod N)) :
    G →* Multiplicative (ZMod N) where
  toFun σ := Multiplicative.ofAdd (s * Multiplicative.toAdd (φ σ) + t * Multiplicative.toAdd (ψ σ))
  map_one' := by simp
  map_mul' σ τ := by
    simp only [map_mul, toAdd_mul]
    rw [← ofAdd_add]
    congr 1
    ring

theorem charLinearCombination_apply {G : Type} [Group G] {N : ℕ} (s t : ZMod N)
    (φ ψ : G →* Multiplicative (ZMod N)) (σ : G) :
    Multiplicative.toAdd (charLinearCombination s t φ ψ σ) =
      s * Multiplicative.toAdd (φ σ) + t * Multiplicative.toAdd (ψ σ) := rfl

theorem charLinearCombination_cont {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {N : ℕ}
    (s t : ZMod N) (φ ψ : G →* Multiplicative (ZMod N)) (hφ : Continuous φ) (hψ : Continuous ψ) :
    Continuous (charLinearCombination s t φ ψ) := by
  apply ContinuousDualCharacters.cont_of_ker
  apply Subgroup.isOpen_mono (H₁ := φ.ker ⊓ ψ.ker)
  · intro σ hσ
    rw [Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.mem_ker] at hσ
    rw [MonoidHom.mem_ker]
    apply Multiplicative.toAdd.injective
    rw [charLinearCombination_apply, hσ.1, hσ.2]
    simp
  · rw [Subgroup.coe_inf]
    exact (ContinuousDualCharacters.ker_open φ hφ).inter (ContinuousDualCharacters.ker_open ψ hψ)

theorem isUnit_of_isUnit_castHom_prime_pow (l c : ℕ) (hl : l.Prime) (hc : c ≠ 0) (y : ZMod (l ^ c))
    (hy : IsUnit (ZMod.castHom (dvd_pow_self l hc) (ZMod l) y)) : IsUnit y := by
  have : NeZero (l ^ c) := ⟨pow_ne_zero _ hl.ne_zero⟩
  rw [← ZMod.natCast_zmod_val y] at hy ⊢
  rw [map_natCast, ZMod.isUnit_iff_coprime] at hy
  rw [ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.pow_right c hy


theorem isUnit_character_marked_two (k' : Type) [Field k'] [IsAlgClosed k'] (l n : ℕ) (a : Fin n → Option k')
    (hl : l.Prime) (hlk : (l : k') ≠ 0) (hn : 3 ≤ n) (hP : HR.PtNorm a) (x : Fin n → HR.MarkedLineGaloisGroup l a)
    (hx : PuncturedLineFrobeniusOrbits.AreInertiaGenerators l a x) (c : ℕ) (hc : 1 ≤ c)
    (ψ : HR.MarkedLineGaloisGroup l a →* Multiplicative (ZMod (l ^ c))) (hψ : Continuous ψ) (j : Fin n) (hj : j.1 ≠ 2)
    (hv : ∀ m : Fin n, m.1 ≠ 2 → ψ (x m) = Multiplicative.ofAdd (if j = m then (1 : ZMod (l ^ c)) else 0)) :
    IsUnit (Multiplicative.toAdd (ψ (x ⟨2, by omega⟩))) := by
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨ζ, r, ch, -, -, -, -, -, -, hcomb, hin⟩ := HR.kummerCharactersOfPuncturedLine_holds k' l hlk n hn a hP
  choose W hW hWx using hx
  have hxW : ∀ m, x m ∈ twStab (W m) := fun m => by
    rw [← hWx m]; exact Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
  choose e he1 he2 he3 using fun m => hin m (W m) (hW m) (x m) (hxW m)
  have heU : ∀ m, IsUnit (e m) := fun m => (he3 m).mpr (hWx m)
  have hc0 : c ≠ 0 := by omega
  let ρ : ZMod (l ^ c) →+* ZMod l := ZMod.castHom (dvd_pow_self l hc0) (ZMod l)
  let χ : HR.MarkedLineGaloisGroup l a →* Multiplicative (ZMod l) := (ρ.toAddMonoidHom.toMultiplicative).comp ψ
  have hχx : ∀ σ, Multiplicative.toAdd (χ σ) = ρ (Multiplicative.toAdd (ψ σ)) := fun σ => rfl
  have hχo : IsOpen (χ.ker : Set (HR.MarkedLineGaloisGroup l a)) := by
    apply Subgroup.isOpen_mono _ (ContinuousDualCharacters.ker_open ψ hψ)
    intro σ hσ
    rw [MonoidHom.mem_ker] at hσ ⊢
    apply Multiplicative.toAdd.injective
    rw [hχx, hσ]
    simp
  obtain ⟨v, hv'⟩ := hcomb χ hχo
  have hm : ∀ (m : Fin n) (hm : m.1 ≠ 2),
      ρ (Multiplicative.toAdd (ψ (x m))) = v ⟨m, hm⟩ * PadicInt.toZMod (e m) := by
    intro m hm
    rw [← hχx, hv' (x m)]
    have h2 : ∀ i : {i : Fin n // i.1 ≠ 2},
        v i * PadicInt.toZMod (Multiplicative.toAdd (ch i (x m))) =
          if i = ⟨m, hm⟩ then v ⟨m, hm⟩ * PadicInt.toZMod (e m) else 0 := by
      intro i
      rw [he1 m i]
      by_cases h : i = ⟨m, hm⟩
      · subst h; simp
      · have h' : ¬ i.1 = m := fun h' => h (Subtype.ext h')
        simp [h', hm, h]
    simp only [h2, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h2' : ∀ i, Multiplicative.toAdd (ch i (x ⟨2, by omega⟩)) = e ⟨2, by omega⟩ := fun i => by
    rw [he1 _ i]; simp
  have hvj : v ⟨j, hj⟩ * PadicInt.toZMod (e j) = 1 := by
    rw [← hm j hj, hv j hj, if_pos rfl, toAdd_ofAdd, map_one]
  have hvo : ∀ i, i ≠ ⟨j, hj⟩ → v i = 0 := by
    intro i hi
    have h1 := hm i.1 i.2
    have hji : j ≠ i.1 := fun h => hi (Subtype.ext h.symm)
    rw [hv i.1 i.2] at h1
    simp only [hji, if_false, toAdd_ofAdd, map_zero] at h1
    exact ((heU i.1).map PadicInt.toZMod).mul_left_eq_zero.mp h1.symm
  have hx2 : ρ (Multiplicative.toAdd (ψ (x ⟨2, by omega⟩))) =
      v ⟨j, hj⟩ * PadicInt.toZMod (e ⟨2, by omega⟩) := by
    rw [← hχx, hv' (x _)]
    simp only [h2']
    rw [Finset.sum_eq_single ⟨j, hj⟩ (fun i _ hi => by rw [hvo i hi, zero_mul]) (by simp)]
  have hu : IsUnit (ρ (Multiplicative.toAdd (ψ (x ⟨2, by omega⟩)))) := by
    rw [hx2]; exact (IsUnit.of_mul_eq_one _ hvj).mul ((heU _).map _)
  exact isUnit_of_isUnit_castHom_prime_pow l c hl hc0 _ hu

end MarkedDualCharacters
end G
end PadicSections
