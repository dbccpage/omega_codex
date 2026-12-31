import Gln.ArtinConjecture.GaloisFields.Statements.KTypes.Basic
import Gln.ArtinConjecture.GaloisFields.RealGroups.KTypes.PositiveRootCount
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.PositiveRootIndex
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

def positiveRootIndex₃ (p : PositiveRootIndex₂ D j) : WeightBasisIndex₂ D j := (⟨p.1.1, p.2.1⟩, p.1.2.1, p.1.2.2)

theorem toIx_injective : Function.Injective (positiveRootIndex₃ D j) := by
  intro p q h
  simp only [positiveRootIndex₃, Prod.mk.injEq, Subtype.mk.injEq] at h
  exact Subtype.ext (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))

theorem pv_toIx_eq_rv (p : PositiveRootIndex₂ D j) : pv D j (positiveRootIndex₃ D j p) = rv D j p := rfl

theorem exists_weightVector_eq_diagonal (p : WeightBasisIndex₂ D j) (hd : p.2.1 = p.2.2) : ∃ t : T0 D, pv D j p = dg D t := by
  let f : (D.K →+* ℂ) → Fin D.N → ℂ := fun ι =>
    if ι = p.1.1 then Pi.single p.2.1 1 else if ι = cj D p.1.1 then -Pi.single p.2.1 1 else 0
  have hne : cj D p.1.1 ≠ p.1.1 := conjEmbedding_ne_of_phi D j p.1.2
  have hcc : ∀ ι : D.K →+* ℂ, cj D (cj D ι) = ι := fun ι => by ext x; simp [cj]
  have hf : f ∈ T0 D := by
    simp only [T0, LinearMap.mem_ker, funext_iff, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.proj_apply,
      Pi.zero_apply]
    intro ι a
    by_cases h1 : ι = p.1.1
    · subst h1
      simp [f, hne]
    by_cases h2 : ι = cj D p.1.1
    · subst h2
      simp [f, hne, hcc]
    have h3 : cj D ι ≠ p.1.1 := fun e => h2 (by rw [← e, hcc])
    have h4 : cj D ι ≠ cj D p.1.1 := fun e => h1 (by rw [← hcc ι, e, hcc])
    simp [f, h1, h2, h3, h4]
  refine ⟨⟨f, hf⟩, ?_⟩
  funext ι
  simp only [pv, dg, f, ← hd]
  split_ifs <;> simp [Matrix.diagonal_single, ← Pi.single_neg, Matrix.single_neg]

theorem exists_perm {k m : ℕ} (g : Fin m → Fin (m + k)) (hg : Function.Injective g) :
    ∃ π : Equiv.Perm (Fin (m + k)), ∀ i, π (Fin.castAdd k i) = g i := by
  have hc : Function.Injective (Fin.castAdd k : Fin m → Fin (m + k)) := Fin.castAdd_injective m k
  refine ⟨((Equiv.ofInjective _ hc).symm.trans (Equiv.ofInjective g hg)).extendSubtype, fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem _ _ ⟨i, rfl⟩]
  simp [Equiv.ofInjective_symm_apply]

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem cochain_eq_zero_of_no_negative_root (k : ℕ) (ω : Alt D V (D.β + k)) (hres : ∀ t, res D j k ω t = 0)
    (X : Fin (D.β + k) → WeightBasisIndex₂ D j) (hinj : Function.Injective X)
    (hpos : ∀ p : WeightBasisIndex₂ D j, p.2.1 < p.2.2 → p ∈ Set.range X)
    (hneg : ∀ m, ¬ (X m).2.2 < (X m).2.1) : ω (fun m => pv D j (X m)) = 0 := by
  have hne := nonempty_equiv_positiveRootIndex D j
  have hg : ∀ m : Fin D.β, ∃ i, X i = positiveRootIndex₃ D j (hne.some m) := fun m => hpos _ (hne.some m).2.2
  choose g hg using hg
  have ginj : Function.Injective g := fun a b h => by
    apply hne.some.injective
    apply toIx_injective D j
    rw [← hg, ← hg, h]
  obtain ⟨π, hπ⟩ := exists_perm g ginj
  have hd : ∀ i : Fin k, ∃ t : T0 D, pv D j (X (π (Fin.natAdd D.β i))) = dg D t := by
    intro i
    apply exists_weightVector_eq_diagonal
    rcases lt_trichotomy (X (π (Fin.natAdd D.β i))).2.1 (X (π (Fin.natAdd D.β i))).2.2 with h | h | h
    · exfalso
      let q : PositiveRootIndex₂ D j := ⟨((X (π (Fin.natAdd D.β i))).1.1, (X (π (Fin.natAdd D.β i))).2),
        (X (π (Fin.natAdd D.β i))).1.2, h⟩
      have e1 : X (π (Fin.castAdd k (hne.some.symm q))) = X (π (Fin.natAdd D.β i)) := by
        rw [hπ, hg, Equiv.apply_symm_apply]
        rfl
      have e2 := congrArg Fin.val (π.injective (hinj e1))
      simp only [Fin.val_castAdd, Fin.val_natAdd] at e2
      omega
    · exact h
    · exact absurd h (hneg _)
  choose t ht using hd
  have e : (fun m => pv D j (X (π m))) = Fin.append (positiveRootVector D j) (fun i => dg D (t i)) := by
    funext m
    refine Fin.addCases (fun i => ?_) (fun i => ?_) m
    · rw [Fin.append_left, hπ, hg, pv_toIx_eq_rv, positiveRootVector, dif_pos hne]
    · rw [Fin.append_right, ht]
  have h0 : ω ((fun m => pv D j (X m)) ∘ π) = 0 := by
    show ω (fun m => pv D j (X (π m))) = 0
    rw [e]
    exact hres t
  rw [AlternatingMap.map_perm] at h0
  exact (smul_eq_zero_iff_eq _).1 h0

end ArtinGaloisProofs.PositiveRootIndex
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs in
theorem ArtinGalois.HarmonicFormComparison.kTypeInjectiveOfVanishing_holds : ArtinGalois.HarmonicFormComparison.KTypeInjectiveOfVanishing := by
  unfold ArtinGalois.HarmonicFormComparison.KTypeInjectiveOfVanishing
  intro hCore hWt hDecT hP B D j wt V _ _ σ ρi hwt hext U Uw S f A hn hlev hsph hreg hsat hGE k _ ω hω hres
  rcases subsingleton_or_nontrivial V with hV | hV
  · apply AlternatingMap.ext
    intro X
    funext x
    exact Subsingleton.elim _ _
  obtain ⟨ν, hν⟩ := hDecT D j wt σ ρi hwt hext hV
  refine hCore D j wt σ ρi hwt hext U Uw S f A hn hlev hsph hreg hsat hGE ν hν (D.β + k) ω hω ?_
  intro X ν' ℓ hℓ hinj hw x
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · rfl
  obtain ⟨hpos, hneg, -⟩ := hWt D j ν ν' _ X hinj (hν.2 ν' ⟨ℓ, hℓ0, hℓ⟩) hw
  rw [ArtinGaloisProofs.PositiveRootIndex.cochain_eq_zero_of_no_negative_root D j k ω hres X hinj hpos hneg]
  exact map_zero ℓ
