import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Lemmas.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Lemmas.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open Multiplicative
open ProPGrothendieck.MotivicMarkedExtensions.T1.G (IsInjectiveModPOn)
variable {p : ℕ} [hp : Fact p.Prime]
theorem level_dividedLattice_inclusion_eq_smul {X : Fr p} (J : Subgroup X.P) (O : OpenSubgroup X.P) (Λ : Submodule ℤ_[p] (O.toSubgroup → ℤ_[p])) (j : ℕ) (hc : ∀ E ∈ Λ, Continuous E ∧ ∀ a b, E (a * b) = E a + E b) (ij : IsInjectiveModPOn (J : Set X.P) Λ) :
    ∃ (O' : OpenSubgroup X.P) (le : O'.toSubgroup ≤ O.toSubgroup), ClassesDivisibleByPow Λ j O'.toSubgroup ∧ IsOpenNormalOfPrimePowerIndex p (O'.toSubgroup.subgroupOf O.toSubgroup) ∧ O'.toSubgroup.relIndex O.toSubgroup = p ^ (Module.finrank ℤ_[p] Λ * j) ∧
      (∀ u ∈ O.toSubgroup, ∃ d ∈ J, d ∈ O.toSubgroup ∧ u * d⁻¹ ∈ O'.toSubgroup) ∧ Module.finrank ℤ_[p] (restrictedClassesDividedByPow Λ (Subgroup.inclusion le) j) = Module.finrank ℤ_[p] Λ ∧
      ∀ JB : Set O'.toSubgroup, (∀ x : O'.toSubgroup, x.1 ∈ J → x ∈ JB) → ∀ E' ∈ restrictedClassesDividedByPow Λ (Subgroup.inclusion le) j, (∀ x ∈ JB, (p : ℤ_[p]) ∣ E' x) → ∃ E'' ∈ restrictedClassesDividedByPow Λ (Subgroup.inclusion le) j, E' = (p : ℤ_[p]) • E'' := by
  have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  obtain ⟨a0, b0, sf0⟩ := X.sq.2 O p hp.out
  have fin : Module.Finite ℤ_[p] Λ := fr_fin sf0 fun E m => Submodule.subset_span (hc E m)
  let b := Module.finBasis ℤ_[p] Λ
  have hom : ∀ E ∈ Λ, ∀ a b, E (a * b) = E a + E b := fun E m => (hc E m).2
  have componentMatrix : ∀ E ∈ Λ, (∀ d ∈ J.subgroupOf O.toSubgroup, (p : ℤ_[p]) ∣ E d) → ∃ E' ∈ Λ, E = (p : ℤ_[p]) • E' := fun E m h =>
    let ⟨E', m', e⟩ := ij E m fun d hd => h d hd
    ⟨E', m', by rw [e, Nat.cast_smul_eq_nsmul]⟩
  let UA : Subgroup O.toSubgroup :=
    { carrier := {d | ∀ E ∈ Λ, (p : ℤ_[p]) ^ j ∣ E d}
      mul_mem' := fun h h' E m => by rw [hom E m]; exact dvd_add (h E m) (h' E m)
      one_mem' := fun E m => by rw [additiveClass_apply_one_eq_zero (hom E m)]; exact dvd_zero _
      inv_mem' := fun h E m => by rw [additive_apply_inv (hom E m)]; exact (dvd_neg).2 (h E m) }
  obtain ⟨nU, iU, onU⟩ := level_normal_and_index_eq_pow hom b (J.subgroupOf O.toSubgroup) componentMatrix j UA fun _ => Iff.rfl
  have fi : UA.FiniteIndex := ⟨by rw [iU]; exact pow_ne_zero _ hp.out.ne_zero⟩
  have cU : IsClosed (UA : Set O.toSubgroup) := by
    have e : (UA : Set O.toSubgroup) = ⋂ E ∈ Λ, E ⁻¹' Set.range fun z : ℤ_[p] => (p : ℤ_[p]) ^ j * z := Set.ext fun d =>
      ⟨fun h => Set.mem_iInter₂.2 fun E m => let ⟨z, e⟩ := h E m; ⟨z, e.symm⟩, fun h E m => let ⟨z, e⟩ := Set.mem_iInter₂.1 h E m; ⟨z, e.symm⟩⟩
    rw [e]
    exact isClosed_biInter fun E m => (isCompact_range (continuous_const.mul continuous_id)).isClosed.preimage (hc E m).1
  have oU : IsOpen (UA : Set O.toSubgroup) := UA.isOpen_of_isClosed_of_finiteIndex cU
  let O' : OpenSubgroup X.P := ⟨UA.map O.toSubgroup.subtype, O.isOpen.isOpenMap_subtype_val _ oU⟩
  have le : O'.toSubgroup ≤ O.toSubgroup := by rintro _ ⟨d, -, rfl⟩; exact d.2
  have so : O'.toSubgroup.subgroupOf O.toSubgroup = UA := Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _) UA
  have mem : ∀ d (m : d ∈ O.toSubgroup), d ∈ O'.toSubgroup ↔ (⟨d, m⟩ : O.toSubgroup) ∈ UA := fun d m =>
    ⟨by rintro ⟨x, hx, e⟩; exact (show x = ⟨d, m⟩ from Subtype.ext e) ▸ hx, fun h => ⟨_, h, rfl⟩⟩
  have r1 : ∀ x : O'.toSubgroup, ∀ E ∈ Λ, (p : ℤ_[p]) ^ j ∣ E (Subgroup.inclusion le x) := fun x E m => (mem x.1 (le x.2)).1 x.2 E m
  have r2 : ∀ d : O.toSubgroup, (∀ E ∈ Λ, (p : ℤ_[p]) ^ j ∣ E d) → ∃ x, Subgroup.inclusion le x = d := fun d h => ⟨⟨d.1, ⟨d, h, rfl⟩⟩, rfl⟩
  refine ⟨O', le, fun d => ⟨fun h => ⟨le h, (mem d (le h)).1 h⟩, fun ⟨m, h⟩ => (mem d m).2 h⟩, so ▸ ⟨oU, nU, _, iU⟩, by rw [Subgroup.relIndex, so, iU], fun u hu => ?_, finrank_dividedLattice hom (Subgroup.inclusion le) j r1 r2,
    fun JB hJ E' m h => exists_eq_smul_of_dvd_dividedLattice hom (Subgroup.inclusion le) j r1 r2 b (J.subgroupOf O.toSubgroup) componentMatrix JB (fun x hx => hJ x hx) m h⟩
  obtain ⟨d, dJ, e⟩ := onU ⟨u, hu⟩
  exact ⟨d.1, dJ, d.2, ⟨_, e, rfl⟩⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
