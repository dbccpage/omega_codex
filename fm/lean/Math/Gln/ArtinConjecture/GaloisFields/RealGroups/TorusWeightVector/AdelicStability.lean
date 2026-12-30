import Gln.ArtinConjecture.GaloisFields.RealGroups.TorusWeightVector.Eigenvector
import Gln.ArtinConjecture.GaloisFields.Statements.KTypes.TorusProjection
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix
noncomputable section
namespace ArtinGaloisProofs.OnePlaceTorusProjection

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (w0 : AutomorphicRepresentationsGL.CP K) (k : Fin N → ℤ)

def IsUnitaryGroupStable (M : Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ)) : Prop :=
  ∀ t ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N), ∀ F ∈ M, SymplecticTransfer.rt (AutomorphicRepresentationsGL.jC w0 t) F ∈ M
def WtG (F : AutomorphicRepresentationsGL.GA K (Fin N) → ℂ) : Prop :=
  ∀ t : GL (Fin N) ℂ, IsUnitaryTorusElement t → SymplecticTransfer.rt (AutomorphicRepresentationsGL.jC w0 t) F = (∏ a, (t.val a a) ^ (k a)) • F
def KSl (W : Submodule ℂ (GL (Fin N) ℂ → ℂ)) : Prop := ∀ t ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N), ∀ f ∈ W, SymplecticTransfer.rt t f ∈ W
def StableSubspacesHaveWeightVector (W : Submodule ℂ (GL (Fin N) ℂ → ℂ)) : Prop :=
  FiniteDimensional ℂ W ∧ (∀ f ∈ W, Continuous f) ∧ KSl W ∧ ∀ C ≤ W, C ≠ ⊥ → KSl C →
    ∃ y ∈ C, y ≠ 0 ∧ ∀ t : GL (Fin N) ℂ, IsUnitaryTorusElement t → SymplecticTransfer.rt t y = (∏ a, (t.val a a) ^ (k a)) • y
def IsImageOfWeightVectorSpace (Q : Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ)) : Prop :=
  ∃ (W : Submodule ℂ (GL (Fin N) ℂ → ℂ)) (T : (GL (Fin N) ℂ → ℂ) →ₗ[ℂ] (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ)),
    StableSubspacesHaveWeightVector k W ∧ (∀ f ∈ W, ∀ t ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N), T (SymplecticTransfer.rt t f) = SymplecticTransfer.rt (AutomorphicRepresentationsGL.jC w0 t) (T f)) ∧ Q = W.map T

theorem rightTranslate_add₄ (h : AutomorphicRepresentationsGL.GA K (Fin N)) (F G : AutomorphicRepresentationsGL.GA K (Fin N) → ℂ) : SymplecticTransfer.rt h (F + G) = SymplecticTransfer.rt h F + SymplecticTransfer.rt h G := rfl
theorem rightTranslate_smul₄ (h : AutomorphicRepresentationsGL.GA K (Fin N)) (c : ℂ) (F : AutomorphicRepresentationsGL.GA K (Fin N) → ℂ) : SymplecticTransfer.rt h (c • F) = c • SymplecticTransfer.rt h F := rfl
theorem rightTranslate_sub₃ (h : AutomorphicRepresentationsGL.GA K (Fin N)) (F G : AutomorphicRepresentationsGL.GA K (Fin N) → ℂ) : SymplecticTransfer.rt h (F - G) = SymplecticTransfer.rt h F - SymplecticTransfer.rt h G := rfl

theorem KS_sup_of_KS {M R : Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ)} (hM : IsUnitaryGroupStable w0 M) (hR : IsUnitaryGroupStable w0 R) : IsUnitaryGroupStable w0 (M ⊔ R) := by
  intro t ht F hF
  obtain ⟨m, hm, r, hr, rfl⟩ := Submodule.mem_sup.mp hF
  rw [rightTranslate_add₄]; exact Submodule.add_mem_sup (hM t ht m hm) (hR t ht r hr)

theorem KS_inf_of_KS {M R : Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ)} (hM : IsUnitaryGroupStable w0 M) (hR : IsUnitaryGroupStable w0 R) : IsUnitaryGroupStable w0 (M ⊓ R) :=
  fun t ht F hF => ⟨hM t ht F hF.1, hR t ht F hF.2⟩

theorem KS_bot_submodule : IsUnitaryGroupStable w0 (⊥ : Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ)) := by
  intro t _ F hF; rw [Submodule.mem_bot] at hF ⊢; rw [hF]; rfl

theorem KS_of_goodQ {Q : Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ)} (hQ : IsImageOfWeightVectorSpace w0 k Q) : IsUnitaryGroupStable w0 Q := by
  obtain ⟨W, T, ⟨-, -, hKW, -⟩, hT, rfl⟩ := hQ
  rintro t ht F ⟨w, hw, rfl⟩
  exact ⟨_, hKW t ht w hw, hT w hw t ht⟩

theorem step (hKS : ArtinGalois.HarmonicFormComparison.UnitaryGroupMaschke) {Q R M : Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ)} (hQ : IsImageOfWeightVectorSpace w0 k Q)
    (hR : IsUnitaryGroupStable w0 R) (hM : IsUnitaryGroupStable w0 M) (hMR : M ⊓ R = ⊥) (hM0 : M ≠ ⊥) (hle : M ≤ Q ⊔ R) :
    ∃ F ∈ M, F ≠ 0 ∧ WtG w0 k F := by
  obtain ⟨W, T, ⟨hfd, hcont, hKW, hgood⟩, hT, rfl⟩ := hQ
  have hMRs := KS_sup_of_KS w0 hM hR
  set Y := (M ⊔ R).comap T ⊓ W with hYdef
  set Z := R.comap T ⊓ W with hZdef
  have hYW : Y ≤ W := inf_le_right
  have hZY : Z ≤ Y := inf_le_inf_right _ (Submodule.comap_mono le_sup_right)
  have hYfd : FiniteDimensional ℂ Y := Submodule.finiteDimensional_of_le hYW
  have hKY : ∀ t ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N), ∀ F ∈ Y, (fun g => F (g * t)) ∈ Y := by
    intro t ht F hF
    refine ⟨?_, hKW t ht F hF.2⟩
    show T (SymplecticTransfer.rt t F) ∈ M ⊔ R
    rw [hT F hF.2 t ht]; exact hMRs t ht _ hF.1
  have hKZ : ∀ t ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N), ∀ F ∈ Z, (fun g => F (g * t)) ∈ Z := by
    intro t ht F hF
    refine ⟨?_, hKW t ht F hF.2⟩
    show T (SymplecticTransfer.rt t F) ∈ R
    rw [hT F hF.2 t ht]; exact hR t ht _ hF.1
  obtain ⟨C, hCY, hKC, hZC, hZCY⟩ := hKS N Y Z hYfd (fun F hF => hcont F (hYW hF)) hKY hZY hKZ
  have hC0 : C ≠ ⊥ := by
    intro hC
    obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM0
    obtain ⟨q, hq, r, hr, hqr⟩ := Submodule.mem_sup.mp (hle hm)
    obtain ⟨w, hw, rfl⟩ := hq
    have hwY : w ∈ Y := by
      refine ⟨?_, hw⟩
      show T w ∈ M ⊔ R
      have : T w = m - r := by rw [← hqr]; abel
      rw [this]; exact Submodule.sub_mem _ (Submodule.mem_sup_left hm) (Submodule.mem_sup_right hr)
    rw [hC, sup_bot_eq] at hZCY
    rw [← hZCY] at hwY
    have hmR : m ∈ R := by rw [← hqr]; exact R.add_mem hwY.1 hr
    have : m ∈ M ⊓ R := ⟨hm, hmR⟩
    rw [hMR, Submodule.mem_bot] at this; exact hm0 this
  obtain ⟨y, hyC, hy0, hyw⟩ := hgood C (hCY.trans hYW) hC0 hKC
  have hyY := hCY hyC
  obtain ⟨m, hm, r, hr, hmr⟩ := Submodule.mem_sup.mp hyY.1
  refine ⟨m, hm, ?_, ?_⟩
  · intro h0
    rw [h0, zero_add] at hmr
    have : y ∈ Z := ⟨show T y ∈ R by rw [← hmr]; exact hr, hyY.2⟩
    have : y ∈ Z ⊓ C := ⟨this, hyC⟩
    rw [hZC, Submodule.mem_bot] at this; exact hy0 this
  · intro t ht
    have e1 := hT y (hYW hyY) t ht.1
    rw [hyw t ht, map_smul, ← hmr, rightTranslate_add₄, smul_add] at e1
    have hmem : SymplecticTransfer.rt (AutomorphicRepresentationsGL.jC w0 t) m - (∏ a, (t.val a a) ^ (k a)) • m ∈ M ⊓ R := by
      refine ⟨M.sub_mem (hM t ht.1 m hm) (M.smul_mem _ hm), ?_⟩
      have : SymplecticTransfer.rt (AutomorphicRepresentationsGL.jC w0 t) m - (∏ a, (t.val a a) ^ (k a)) • m =
          (∏ a, (t.val a a) ^ (k a)) • r - SymplecticTransfer.rt (AutomorphicRepresentationsGL.jC w0 t) r := by
        rw [sub_eq_sub_iff_add_eq_add, ← e1, add_comm]
      rw [this]; exact R.sub_mem (R.smul_mem _ hr) (hR t ht.1 r hr)
    rw [hMR, Submodule.mem_bot, sub_eq_zero] at hmem
    exact hmem

theorem ind (hKS : ArtinGalois.HarmonicFormComparison.UnitaryGroupMaschke) {ι : Type} [DecidableEq ι] (Qs : ι → Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ))
    (s : Finset ι) (hQs : ∀ i ∈ s, IsImageOfWeightVectorSpace w0 k (Qs i)) :
    ∀ M : Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ), IsUnitaryGroupStable w0 M → M ≠ ⊥ → M ≤ s.sup Qs → ∃ F ∈ M, F ≠ 0 ∧ WtG w0 k F := by
  induction s using Finset.induction_on with
  | empty => intro M _ hM0 hle; exact absurd (le_bot_iff.mp hle) hM0
  | insert i s hi ih =>
    intro M hM hM0 hle
    have hR : IsUnitaryGroupStable w0 (s.sup Qs) :=
      Finset.sup_induction (KS_bot_submodule w0) (fun _ h1 _ h2 => KS_sup_of_KS w0 h1 h2)
        (fun j hj => KS_of_goodQ w0 k (hQs j (Finset.mem_insert_of_mem hj)))
    rw [Finset.sup_insert] at hle
    by_cases hMR : M ⊓ s.sup Qs = ⊥
    · exact step w0 k hKS (hQs i (Finset.mem_insert_self i s)) hR hM hMR hM0 hle
    · obtain ⟨F, hF, hF0, hFw⟩ := ih (fun j hj => hQs j (Finset.mem_insert_of_mem hj)) (M ⊓ s.sup Qs)
        (KS_inf_of_KS w0 hM hR) hMR inf_le_right
      exact ⟨F, hF.1, hF0, hFw⟩

theorem exists_weight_vector_of_isUnitaryGroupStable (hKS : ArtinGalois.HarmonicFormComparison.UnitaryGroupMaschke) (S : Set (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ))
    (hS : ∀ φ ∈ S, ∃ Q, IsImageOfWeightVectorSpace w0 k Q ∧ φ ∈ Q) (M : Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ))
    [FiniteDimensional ℂ M] (hMS : ∀ F ∈ M, F ∈ Submodule.span ℂ S) (hM : IsUnitaryGroupStable w0 M) (hM0 : M ≠ ⊥) :
    ∃ F ∈ M, F ≠ 0 ∧ WtG w0 k F := by
  classical
  obtain ⟨G, hG⟩ : M.FG := Module.Finite.iff_fg.mp inferInstance
  have hfin : ∀ g ∈ G, ∃ U : Finset (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ), ↑U ⊆ S ∧ g ∈ Submodule.span ℂ (U : Set _) :=
    fun g hg => Submodule.mem_span_finite_of_mem_span (hMS g (hG ▸ Submodule.subset_span hg))
  choose! U hUS hgU using hfin
  choose! Qs hQs hφQ using hS
  set V := G.biUnion U
  have hVS : ∀ φ ∈ V, φ ∈ S := by
    intro φ hφ; obtain ⟨g, hg, hφ⟩ := Finset.mem_biUnion.mp hφ; exact hUS g hg hφ
  refine ind w0 k hKS Qs V (fun φ hφ => hQs φ (hVS φ hφ)) M hM hM0 ?_
  rw [← hG, Submodule.span_le]
  intro g hg
  have h1 : Submodule.span ℂ (U g : Set _) ≤ V.sup Qs := by
    rw [Submodule.span_le]
    intro φ hφ
    have hφV : φ ∈ V := Finset.mem_biUnion.mpr ⟨g, hg, hφ⟩
    exact Finset.le_sup (f := Qs) hφV (hφQ φ (hVS φ hφV))
  exact h1 (hgU g hg)

end ArtinGaloisProofs.OnePlaceTorusProjection
