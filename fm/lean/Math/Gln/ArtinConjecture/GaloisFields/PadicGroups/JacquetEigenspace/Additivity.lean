import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetEigenspace.JointEigenspace
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetModules.Admissibility
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGaloisProofs.GenEigenPartAdditive
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGalois.PrincipalSeriesJacquet
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem smooth_resR_of_le_principalSeries {C : Fin n → (x.Kˣ →* ℂˣ)} {W : Submodule ℂ (GL (Fin n) x.K → ℂ)} (h : Stab W) (hW : W ≤ PS C) :
    IsSmoothRepresentation (restrictedRightTranslation W h) := by
  intro a
  let S : Subgroup (GL (Fin n) x.K) :=
    { carrier := {g | restrictedRightTranslation W h g a = a}
      one_mem' := by simp
      mul_mem' := fun {p q} hp hq => show restrictedRightTranslation W h (p * q) a = a by
        rw [map_mul, Module.End.mul_apply, show restrictedRightTranslation W h q a = a from hq]; exact hp
      inv_mem' := fun {p} hp => show restrictedRightTranslation W h p⁻¹ a = a by
        conv_lhs => rw [← (show restrictedRightTranslation W h p a = a from hp)]
        simp }
  obtain ⟨O, hO, h1, hfix⟩ : ∃ O : Set (GL (Fin n) x.K), IsOpen O ∧ 1 ∈ O ∧
      ∀ g ∈ O, rr g a.1 = a.1 := by
    refine Submodule.span_induction
      (p := fun f _ => ∃ O : Set (GL (Fin n) x.K), IsOpen O ∧ 1 ∈ O ∧ ∀ g ∈ O, rr g f = f) ?_ ?_ ?_ ?_ (hW a.2)
    · rintro f ⟨hf, -⟩
      exact ⟨_, hf, fun g => by rw [mul_one], fun g hg => funext hg⟩
    · exact ⟨Set.univ, isOpen_univ, trivial, fun g _ => map_zero _⟩
    · rintro f f' - - ⟨O, hO, h1, hf⟩ ⟨O', hO', h1', hf'⟩
      exact ⟨O ∩ O', hO.inter hO', ⟨h1, h1'⟩, fun g hg => by rw [map_add, hf g hg.1, hf' g hg.2]⟩
    · rintro c f - ⟨O, hO, h1, hf⟩
      exact ⟨O, hO, h1, fun g hg => by rw [map_smul, hf g hg]⟩
  exact S.isOpen_of_mem_nhds (g := 1)
    (Filter.mem_of_superset (hO.mem_nhds h1) fun g hg => Subtype.ext (hfix g hg))

theorem series {C : Fin n → (x.Kˣ →* ℂˣ)} {m : ℕ} {τ : Fin m → LocalCorrespondence.Irr x n}
    (W : Fin (m + 1) → Submodule ℂ (GL (Fin n) x.K → ℂ)) (h0 : W 0 = ⊥) (hm : W (Fin.last m) = PS C)
    (hf : ∀ k : Fin m, IsFac (W k.castSucc) (W k.succ) (τ k)) (i : ℕ) (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ)
    (A : Fin i → x.K →*₀ ℂ) (B : Fin (n - i) → x.K →*₀ ℂ) (q : Fin (m + 1)) (h : Stab (W q)) :
    FiniteDimensional ℂ (JacquetEigenspaceOfRep (restrictedRightTranslation (W q) h) i χ) ∧ Module.finrank ℂ (JacquetGenEigenspaceOfRep (restrictedRightTranslation (W q) h) ϖ χ i A B) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < q.val), Module.finrank ℂ (JacquetGenEigenspace (τ k) ϖ χ i A B) := by
  have mono : Monotone W := Fin.monotone_iff_le_succ.2 fun k => (hf k).1
  have le : ∀ q, W q ≤ PS C := fun q => hm ▸ mono (Fin.le_last q)
  induction q using Fin.induction with
  | zero =>
    have : Subsingleton (W 0) := by rw [h0]; infer_instance
    have : Subsingleton (JacquetModuleOfRep (restrictedRightTranslation (W 0) h) i) := (Submodule.Quotient.mk_surjective _).subsingleton
    refine ⟨inferInstance, ?_⟩
    rw [Module.finrank_zero_of_subsingleton, Finset.sum_eq_zero]
    intro k hk
    simp at hk
  | succ k ih =>
    obtain ⟨hle, s1, -, T, hsurj, hker, heq⟩ := hf k
    obtain ⟨f1, e1⟩ := ih s1
    let P : W k.succ →ₗ[ℂ] (τ k).V := T ∘ₗ (W k.succ).subtype
    have hT : Eqv (restrictedRightTranslation (W k.castSucc) s1) (restrictedRightTranslation (W k.succ) h) (Submodule.inclusion hle) := fun g a => rfl
    have hP : Eqv (restrictedRightTranslation (W k.succ) h) (τ k).π P := fun g a => heq g a.1 a.2
    have hs : Function.Surjective P := fun v => by
      obtain ⟨f, hf', e⟩ := hsurj.ge (Set.mem_univ v)
      exact ⟨⟨f, hf'⟩, e⟩
    have hx : Function.Exact (Submodule.inclusion hle) P := fun f =>
      ⟨fun e => ⟨⟨f.1, (hker f.1 f.2).1 e⟩, rfl⟩, fun ⟨w, hw⟩ => hw ▸ (hker w.1 (hle w.2)).2 w.2⟩
    have : FiniteDimensional ℂ (JacquetEigenspaceOfRep (τ k).π i χ) := ArtinGaloisProofs.JacquetAdmissibility.jacAdm (τ k) i χ
    obtain ⟨f2, e2⟩ := jacquetGenEigenspaceOfRep_add hT hP (smooth_resR_of_le_principalSeries s1 (le _)) (smooth_resR_of_le_principalSeries h (le _)) (Submodule.inclusion_injective hle)
      hs hx ϖ A B (i := i) (χ := χ)
    refine ⟨f2, ?_⟩
    have es : Finset.univ.filter (fun l : Fin m => l.val < k.succ.val) =
        insert k (Finset.univ.filter fun l : Fin m => l.val < k.castSucc.val) := by
      ext l
      simp [Fin.ext_iff]
      omega
    rw [e2, e1, es, Finset.sum_insert (by simp), add_comm]
    rfl

end ArtinGaloisProofs.GenEigenPartAdditive

namespace ArtinGalois.PrincipalSeriesJacquet
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule

theorem genEigenspaceDimAdditive_holds : ArtinGalois.PrincipalSeriesJacquet.GenEigenspaceDimAdditive := by
  intro x n C m τ ⟨W, h0, hm, hf⟩ h i c ϖ χ _ _ _ A B _ _
  have key : ∀ W' : Submodule ℂ (GL (Fin n) x.K → ℂ), W' = PS C → ∀ h', 
      Module.finrank ℂ (JacquetGenEigenspaceOfRep (restrictedRightTranslation W' h') ϖ χ i A B) = Module.finrank ℂ (JacquetGenEigenspaceOfRep (restrictedRightTranslation (PS C) h) ϖ χ i A B) := by
    rintro _ rfl h'
    rfl
  have hl : Stab (W (Fin.last m)) := hm ▸ h
  have e := (ArtinGaloisProofs.GenEigenPartAdditive.series W h0 hm hf i ϖ χ A B (Fin.last m) hl).2
  rw [key _ hm hl, Finset.filter_true_of_mem fun k _ => by simp] at e
  exact e.symm

end ArtinGalois.PrincipalSeriesJacquet
