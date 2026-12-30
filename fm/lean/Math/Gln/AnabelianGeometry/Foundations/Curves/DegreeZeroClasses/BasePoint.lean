import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.BasePoint
import Gln.AnabelianGeometry.Foundations.Curves.DegreeZeroClasses.FamilyStatement
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoints.Admissibility
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.PowerMultiplication
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.MovingLemma
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.NonPrincipalDegreeZero

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

theorem hasInjectiveFrobeniusMember_add_of_isDivOf {p n : ℕ} {k F : Type} [Field k] [Field F] [Algebra k F]
    (hW : IsOddCharFunctionField p k F) {B D E : HDiv k F} {h : F} (hh : h ≠ 0) (hE : IsDivOf k F h E)
    (i : ℕ) (hM : HasInjectiveFrobeniusMember p n B i D) : HasInjectiveFrobeniusMember p n B i (D + E) := by
  obtain ⟨A, hA, hpr, hne⟩ := hM
  have hEp : E ∈ Prin k F := ⟨h, hh, hE⟩
  refine ⟨A, hA, ?_, ?_⟩
  · have := (Prin k F).add_mem hpr ((Prin k F).zsmul_mem hEp (n : ℤ))
    convert this using 1
    rw [smul_add]
    abel
  · have hEi : IsDivOf k F (h ^ i) ((i : ℤ) • E) := by
      intro V t ht
      rw [Finsupp.smul_apply, smul_eq_mul, map_pow, hE V t ht, ← zpow_natCast, ← zpow_mul,
        mul_comm]
    intro hc
    apply hne
    rw [← exactFormPthPowerInvariance_holds p k F hW _ ((i : ℤ) • E) (h ^ i) (pow_ne_zero _ hh) hEi]
    convert hc using 1
    simp only [smul_add, smul_smul, Nat.cast_mul]
    abel

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem deg_movingPointsDivisor_one_eq_card [IsAlgClosed k] (hF : IsFunField k F) {K₁ : Type} [Field K₁]
    [Algebra k K₁] {N : ℕ} (zP : Fin N → HPlace k K₁ → HPlace k F) (P : HPlace k K₁) :
    (MovingPointsDivisor zP (fun _ => 1) P).deg = N := by
  have hd : ∀ X : HDiv k F, X.deg = degHom k F X := fun _ => rfl
  have hs : ∀ V : HPlace k F, degHom k F (Finsupp.single V (1 : ℤ)) = 1 := by
    intro V
    rw [← hd]
    unfold HDiv.deg
    rw [Finsupp.sum_single_index (by simp), PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hF V]
    simp
  rw [hd]
  unfold MovingPointsDivisor
  simp [map_sum, hs]

theorem admissibleBasePointExists_holds : AdmissibleBasePointExists := by
  classical
  intro p l n k F _ _ _ _ _ hp hp2 hl hlp hn hpn hFb hFF B hB hg K₁ _ _ hK N z zP hzP hinj W₁
    hW D hD0 hDi
  obtain ⟨g, hgen, -⟩ := hg
  have hWB : IsOddCharFunctionField p k F := ⟨inferInstance, inferInstance, hp, hp2, hFF⟩
  have : Infinite (HPlace k K₁) := fontaineMazurCompatibleSystem₂_places hK
  have : Infinite (HPlace k F) := fontaineMazurCompatibleSystem₂_places hFF
  have hbad : ({P : HPlace k K₁ | ¬ Function.Injective (fun j => zP j P)} ∪
      ⋃ j : Fin N, ⋃ Q ∈ (B.support : Set (HPlace k F)), {P | zP j P = Q}).Finite :=
    hinj.union (Set.finite_iUnion fun j => Set.Finite.biUnion B.support.finite_toSet
      fun Q _ => finite_fiber_place_comap hFF hK (z j) (zP j) (hzP j) Q)
  obtain ⟨P₀, hP₀⟩ := hbad.infinite_compl.nonempty
  have hP₀inj : Function.Injective (fun j => zP j P₀) := by
    by_contra hc
    exact hP₀ (Or.inl hc)
  have hP₀B : ∀ j, B (zP j P₀) = 0 := by
    intro j
    by_contra hc
    apply hP₀
    right
    exact Set.mem_iUnion.2 ⟨j, Set.mem_biUnion (x := zP j P₀)
      (by rw [Finset.mem_coe, Finsupp.mem_support_iff]; exact hc) rfl⟩
  set S : Finset (HPlace k F) := Finset.univ.image (fun j => zP j P₀) with hSdef
  have hmem : ∀ j, zP j P₀ ∈ S := fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hJ : ∀ j, MovingPointsDivisor zP (fun _ => 1) P₀ (zP j P₀) = 1 := by
    intro j
    unfold MovingPointsDivisor
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      have hne : zP b P₀ ≠ zP j P₀ := fun e => hb (hP₀inj e)
      simp [hne]
    · simp
  have htt : ∃ t : F, dd (k := k) t ≠ 0 ∧ ∀ j, IsUnif (zP j P₀) t := by
    by_cases hN : N = 0
    · obtain ⟨Q⟩ := (inferInstance : Nonempty (HPlace k F))
      obtain ⟨u, hu⟩ := PadicSections.K.exists_isUnif_of_isFunField₄ hFF Q
      exact ⟨u, dd_ne_of_isUnif hFF hu, fun j => by have := j.2; omega⟩
    · obtain ⟨t, Et, -, hEt, hEtS⟩ :=
        PadicSections.K.moving_lemma_curve k F hFF (-(MovingPointsDivisor zP (fun _ => 1) P₀)) S
      have htU : ∀ j, IsUnif (zP j P₀) t := by
        intro j
        have h1 : Et (zP j P₀) = 1 := by
          have := hEtS _ (hmem j)
          rw [Finsupp.add_apply, Finsupp.neg_apply, hJ j] at this
          omega
        obtain ⟨u, hu⟩ := PadicSections.K.exists_isUnif_of_isFunField₄ hFF (zP j P₀)
        have hv := hEt _ u hu
        rw [h1, zpow_one] at hv
        exact ⟨by rw [hv]; exact hu.1, fun a ha => by rw [hv]; exact hu.2 a ha⟩
      exact ⟨t, dd_ne_of_isUnif hFF (htU ⟨0, by omega⟩), htU⟩
  obtain ⟨t, htd, htU⟩ := htt
  obtain ⟨h', E', hh', hE', hE'S⟩ :=
    PadicSections.K.moving_lemma_curve k F hFF (D - MovingPointsDivisor zP (fun _ => 1) P₀) S
  have hE'deg : E'.deg = 0 := PadicSections.Y.deg_eq_zero_of_isDivOf₅ hgen hh' hE'
  have hd : ∀ X : HDiv k F, X.deg = degHom k F X := fun _ => rfl
  have hJd := deg_movingPointsDivisor_one_eq_card hFF zP
  refine ⟨t, D - MovingPointsDivisor zP (fun _ => 1) P₀ + E', P₀, htd,
    ⟨hP₀inj, hP₀B, fun j => ⟨0, by simpa using htU j⟩⟩, fun j => hE'S _ (hmem j), ?_, ?_, ?_⟩
  · intro P
    have a1 := hJd P
    have a0 := hJd P₀
    rw [hd] at a1 a0 hE'deg hD0 ⊢
    simp only [map_add, map_sub]
    rw [a1, a0, hE'deg, hD0]
    ring
  · have a0 := hJd P₀
    rw [hd] at a0 hE'deg hD0 hW ⊢
    simp only [map_add, map_sub]
    rw [a0, hE'deg, hD0, hW]
    ring
  · intro i h1 h2 h3
    have he : D - MovingPointsDivisor zP (fun _ => 1) P₀ + E' + MovingPointsDivisor zP (fun _ => 1) P₀ = D + E' := by abel
    rw [he]
    exact hasInjectiveFrobeniusMember_add_of_isDivOf hWB hh' hE' i (hDi i h1 h2 h3)

end G
end PadicSections
end
