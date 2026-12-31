import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoints.KernelSections

namespace PadicSections
namespace G

open PadicSections.B PadicSections.K.PlaceFunctionValue Matrix

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem OOpMvI_core [IsAlgClosed k] (hF : IsFunField k F) {K₁ : Type} [Field K₁] [Algebra k K₁]
    (hK : IsFunField k K₁) (hd1 : ∀ V : HPlace k F, V.deg = 1) {t : F} {n : ℕ}
    {J : Fin n → (F →ₗ[k] F)} (hJ : OOpMvC_Spec t n J)
    (hpar : {Q : HPlace k F | ¬ ∃ c : k, IsUnif Q (t - algebraMap k F c)}.Finite)
    {N : ℕ} {z : Fin N → F →ₐ[k] K₁} {zP : Fin N → HPlace k K₁ → HPlace k F}
    (hz : ∀ j P, (zP j P).1 = P.1.comap (z j).toRingHom) {E : HDiv k F} {P₀ : HPlace k K₁}
    (hadm : IsAdmissibleMovingPlace zP E t P₀) {g : ℤ} (hg : IsGenus k F g)
    (hRR : ∀ D : HDiv k F, 2 * g - 1 ≤ D.deg → (Module.finrank k (LSp D) : ℤ) ≤ D.deg + 1 - g)
    (hdeg : 2 * g - 1 ≤ (E - (n : ℤ) • MovingPointsDivisor zP (fun _ => 1) P₀).deg)
    {a₀ : F} {X₀ : HDiv k F} (ha₀ : a₀ ≠ 0) (hX₀ : IsDivOf k F a₀ X₀)
    (hle : 0 ≤ X₀ + E - (n : ℤ) • MovingPointsDivisor zP (fun _ => 1) P₀) :
    ∃ (r : ℕ) (a : Fin r → F) (si : Fin r → K₁), (∀ q, si q ∈ P₀.1) ∧
      LinearSystemMember a (fun q => PlaceValue P₀ (si q)) = a₀ ∧
      {P : HPlace k K₁ | ¬ ((∀ q, si q ∈ P.1) ∧ LinearSystemMember a (fun q => PlaceValue P (si q)) ≠ 0 ∧
        ∃ X : HDiv k F, IsDivOf k F (LinearSystemMember a (fun q => PlaceValue P (si q))) X ∧
          0 ≤ X + E - (n : ℤ) • MovingPointsDivisor zP (fun _ => 1) P)}.Finite := by
  classical
  have : FiniteDimensional k (LSp E) := (hg.1 E).1
  set r := Module.finrank k (LSp E) with hr
  let bas := Module.finBasis k (LSp E)
  let a : Fin r → F := fun q => (bas q : F)
  have hlin : LinearIndependent k a :=
    bas.linearIndependent.map' (LSp E).subtype (Submodule.ker_subtype _)
  have haE : ∀ q, a q ∈ LSp E := fun q => (bas q).2
  have ha0L : InL (E - (n : ℤ) • MovingPointsDivisor zP (fun _ => 1) P₀) a₀ :=
    PadicSections.V.InL_of_le hX₀ (by rwa [add_sub_assoc] at hle)
  have hjnn : ∀ W, 0 ≤ (MovingPointsDivisor zP (fun _ => 1) P₀) W := fun W => by
    rw [movingPointsDivisor_one_apply]
    exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  have ha0E : InL E a₀ := inL_mono₂ (fun W => by
    have := hjnn W
    simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith) ha0L
  have hmemRiemannRoch : a₀ ∈ LSp E := mem_riemannRochSpace_iff_inL₃.2 ha0E
  set cc : Fin r → k := fun q => bas.repr ⟨a₀, hmemRiemannRoch⟩ q with hcc
  have hsum : ∑ q, cc q • a q = a₀ := by
    have h1 : ((∑ q, bas.repr ⟨a₀, hmemRiemannRoch⟩ q • bas q : LSp E) : F) = a₀ := by rw [bas.sum_repr]
    rw [Submodule.coe_sum] at h1
    simp only [Submodule.coe_smul] at h1
    exact h1
  choose cP hcP using hadm.2.2
  have hamem0 : ∀ j q, a q ∈ (zP j P₀).1 := fun j q =>
    OOpMvD_mem (mem_riemannRochSpace_iff_inL₃.1 (haE q)) (hcP j) (hadm.2.1 j)
  have hJmem0 : ∀ (x : Fin N × Fin n) q, J x.2 (a q) ∈ (zP x.1 P₀).1 := fun x q =>
    (hJ _ _ (hcP x.1) _ (hamem0 x.1 q)).1 x.2
  have hzmem0 : ∀ (x : Fin N × Fin n) q, z x.1 (J x.2 (a q)) ∈ P₀.1 := fun x q =>
    (OOpMvB_mem (hz x.1 P₀) _).1 (hJmem0 x q)
  let M : Matrix (Fin N × Fin n) (Fin r) ↥P₀.1 :=
    Matrix.of fun x q => ⟨z x.1 (J x.2 (a q)), hzmem0 x q⟩
  let φ := OOpMvG_ev hK P₀
  have hMφ : M.map φ = Matrix.of fun (x : Fin N × Fin n) q => PlaceValue (zP x.1 P₀) (J x.2 (a q)) := by
    ext x q
    show PlaceValue P₀ (z x.1 (J x.2 (a q))) = _
    exact OOpMvB_ev hF (hz x.1 P₀) (hJmem0 x q)
  have hsurj := OOpMvF_surj hF hadm hJ hg hd1 hRR hdeg a hlin haE hr.symm
  have hc : (M.map φ) *ᵥ cc = 0 := by
    rw [hMφ]; ext x
    have h1 := OOpMvD_jet hJ hadm ha0L x.1 x.2
    rw [← hsum, OOpMvE_ev_comb hF hJ (hcP x.1) a (hamem0 x.1) cc x.2] at h1
    simpa [Matrix.mulVec, dotProduct] using h1
  obtain ⟨σ, hMσ, hσ⟩ := OOpMvA_cramer φ (OOpMvG_const P₀) (fun c => placeValue_algebraMap P₀ c)
    (OOpMvG_unit hK P₀) M (by rw [hMφ]; exact hsurj) cc hc
  set si : Fin r → K₁ := fun q => (σ q : K₁) with hsi
  have hσ0 : ∀ q, PlaceValue P₀ (si q) = cc q := hσ
  have hker : ∀ x : Fin N × Fin n, ∑ q, z x.1 (J x.2 (a q)) * si q = 0 := by
    intro x
    have h1 := congrArg (fun y : ↥P₀.1 => (y : K₁)) (congrFun hMσ x)
    simpa [M, si, Matrix.mulVec, dotProduct] using h1
  refine ⟨r, a, si, fun q => (σ q).2, ?_, ?_⟩
  · rw [JLin_eq_sum_smul]; simp only [hσ0]; exact hsum
  · obtain ⟨q0, hq0⟩ : ∃ q, cc q ≠ 0 := by
      by_contra h
      push_neg at h
      apply ha₀; rw [← hsum]; simp [h]
    have hsi0 : si q0 ≠ 0 := by
      intro h
      have h1 := hσ0 q0
      rw [h, placeValue_eq (c := 0) (by simp)] at h1
      exact hq0 h1.symm
    refine (((Set.finite_iUnion fun q => OOpMvB_fin_pole hK (si q)).union
      (OOpMvE_adm hF hK hz hadm hpar)).union (OOpMvB_fin_unit hK hsi0)).subset fun P hP => ?_
    simp only [Set.mem_setOf_eq] at hP
    by_contra hout
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists,
      not_not] at hout
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hout
    apply hP
    have hne : ∃ q, PlaceValue P (si q) ≠ 0 :=
      ⟨q0, fun h => h4 ((placeValue_eq_zero_iff₂ hK h3).1 h)⟩
    exact ⟨h1, OOpMvH_good hF hK hz hJ a hlin haE si hker P h2 h1 hne⟩

end G
end PadicSections
