import Gln.ArtinConjecture.GaloisFields.Analysis.WhitneyForms.Kernel
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.WhitneyFormSplit
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.StraightSimplexDeRham ArtinGalois.WhitneyFormsOnLists ArtinSoluble ArtinSoluble.L.Op

variable {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N}
  {Wh : (GL (Fin N) K → X.H → ℝ) → ∀ n : ℕ, (Fin (n + 1) → GL (Fin N) K) → X.H → X.H [⋀^Fin n]→L[ℝ] ℝ}
  {φ : GL (Fin N) K → X.H → FiniteAdelicGeneralLinear₂ K N → ℝ}

variable (hO : IsWhitneyFormSystem Wh φ) (hP : EquivariantPartitionOfUnity₂ X φ)
include hO hP

omit hO hP in
theorem Kop_fin {M : Type} [AddCommMonoid M] [Module ℂ M] {S : Finset (GL (Fin N) K)} {C : Set X.H} {a : FiniteAdelicGeneralLinear₂ K N}
    (hS : ∀ m w, ∀ z ∈ C, Wh (fa φ a) m w z ≠ 0 → ∀ i, w i ∈ S) {n : ℕ} (v : Fin (n + 1) → GL (Fin N) K)
    (hC : convexHull ℝ (Set.range fun i => ptγ X (v i)) ⊆ C) (F : List (GL (Fin N) K) → M) :
    ∑ᶠ t, kern Wh φ (List.ofFn v) t a • F t = ∑ w : Fin (n + 1) → S,
      ((ArtinGalois.StokesWedgeAlexanderWhitney.gI (Wh (fa φ a) n fun i => (w i : GL (Fin N) K)) fun i => ptγ X (v i) : ℝ) : ℂ) •
        F (List.ofFn fun i => (w i : GL (Fin N) K)) := by
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.image fun t : Fin (n + 1) → S =>
    List.ofFn fun i => (t i : GL (Fin N) K))]
  · rw [Finset.sum_image fun t _ t' _ h => funext fun i => Subtype.ext (congrFun (List.ofFn_injective h) i)]
    simp only [kern_ofFn]
  · intro t ht
    have hk : kern Wh φ (List.ofFn v) t a ≠ 0 := left_ne_zero_of_smul ht
    have hl := kern_len hk
    rw [List.length_ofFn] at hl
    obtain ⟨w, rfl⟩ := ArtinSoluble.Z.K.exists_ofFn hl
    rw [kern_ofFn, Ne, Complex.ofReal_eq_zero] at hk
    have hw := mem_of_simplexIntegral_whitney_ne_zero hS hC hk
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    exact ⟨fun i => ⟨w i, hw i⟩, rfl⟩

omit hP in
theorem simplexIntegral_whitney_degree_zero (a : FiniteAdelicGeneralLinear₂ K N) (w : Fin 1 → GL (Fin N) K) (y : Fin 1 → X.H) (hy : y 0 ∈ X.cone) :
    ArtinGalois.StokesWedgeAlexanderWhitney.gI (Wh (fa φ a) 0 w) y = φ (w 0) (y 0) a := by
  unfold ArtinGalois.StokesWedgeAlexanderWhitney.gI
  have h0 : ∀ τ : Fin 0 → ℝ, ArtinGalois.StokesWedgeAlexanderWhitney.associatedPoint y τ = y 0 := fun τ => by simp [ArtinGalois.StokesWedgeAlexanderWhitney.associatedPoint]
  rw [setIntegral_congr_fun (ArtinGaloisProofs.DeRhamCocycleStokes.simp_meas 0) fun τ _ => by rw [h0, hO.deg0 a w (y 0) hy]]
  rw [setIntegral_const]
  have hu : Setup.simp 0 = Set.univ := by ext τ; simp [Setup.simp]
  simp [hu, Measure.real, fa, MeasureTheory.volume_pi]

theorem kern_aug (x : GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N) : ∑ᶠ t, kern Wh φ [x] t a = 1 := by
  have hsupp : Function.support (fun t => kern Wh φ [x] t a) ⊆ Set.range fun g : GL (Fin N) K => [g] := by
    intro t ht
    have hl := kern_len ht
    simp only [List.length_singleton] at hl
    obtain ⟨g, rfl⟩ := List.length_eq_one_iff.1 hl
    exact ⟨g, rfl⟩
  have hr : ∑ᶠ t ∈ Set.range (fun g : GL (Fin N) K => [g]), kern Wh φ [x] t a = ∑ᶠ t, kern Wh φ [x] t a := by
    conv_rhs => rw [← finsum_mem_univ]
    exact finsum_mem_inter_support_eq (fun t => kern Wh φ [x] t a) _ _ (by rw [Set.univ_inter]; exact Set.inter_eq_right.2 hsupp)
  rw [← hr, finsum_mem_range (f := fun t => kern Wh φ [x] t a) fun g g' h => List.singleton_injective h]
  have e : ∀ g : GL (Fin N) K, kern Wh φ [x] [g] a = ((φ g (ptγ X x) a : ℝ) : ℂ) := fun g => by
    have := kern_ofFn (Wh := Wh) (φ := φ) (fun _ : Fin 1 => x) (fun _ : Fin 1 => g) a
    simp only [List.ofFn_succ, List.ofFn_zero] at this
    rw [this, simplexIntegral_whitney_degree_zero hO a (fun _ => g) (fun _ => ptγ X x) (ArtinGaloisProofs.HeckeTermCochains.ptγ_mem X x)]
  simp only [e]
  obtain ⟨V, hV, hf⟩ := hP.locfin _ (ArtinGaloisProofs.HeckeTermCochains.ptγ_mem X x) a
  have hc : ∑ᶠ j, ((φ j (ptγ X x) a : ℝ) : ℂ) = ((∑ᶠ j, φ j (ptγ X x) a : ℝ) : ℂ) :=
    ((Complex.ofRealHom.toAddMonoidHom).map_finsum (f := fun j => φ j (ptγ X x) a)
      (hf.subset fun g hg => ⟨_, mem_of_mem_nhds hV, hg⟩)).symm
  rw [hc, hP.sum _ (ArtinGaloisProofs.HeckeTermCochains.ptγ_mem X x) a, Complex.ofReal_one]


omit hP in
theorem dgI (a : FiniteAdelicGeneralLinear₂ K N) {m : ℕ} {y : Fin (m + 2) → X.H} (hy : ∀ i, y i ∈ X.cone) {S : Finset (GL (Fin N) K)}
    (hS : ∀ m w, ∀ z ∈ convexHull ℝ (Set.range y), Wh (fa φ a) m w z ≠ 0 → ∀ i, w i ∈ S)
    (w : Fin (m + 1) → GL (Fin N) K) :
    ArtinGalois.StokesWedgeAlexanderWhitney.gI (extDeriv (Wh (fa φ a) m w)) y = ∑ g : S, ∑ k : Fin (m + 2),
      (-1 : ℝ) ^ k.val * ArtinGalois.StokesWedgeAlexanderWhitney.gI (Wh (fa φ a) (m + 1) (Fin.insertNth k (g : GL (Fin N) K) w)) y := by
  unfold ArtinGalois.StokesWedgeAlexanderWhitney.gI
  simp only [simplexPoint_eq_pt]
  have hi : ∀ τ ∈ Setup.simp (m + 1), extDeriv (Wh (fa φ a) m w) (X.pt y τ) (fun i => y i.succ - y 0) =
      ∑ g : S, ∑ k : Fin (m + 2), (-1 : ℝ) ^ k.val *
        Wh (fa φ a) (m + 1) (Fin.insertNth k (g : GL (Fin N) K) w) (X.pt y τ) (fun i => y i.succ - y 0) := by
    intro τ hτ
    rw [hO.d a m w _ (ArtinGaloisProofs.DeRhamCocycleStokes.pt_mem X hy hτ)]
    exact fs_one S _ fun g hg => by
      obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
      have h := hS _ (Fin.insertNth k g w) (X.pt y τ) (by rw [← simplexPoint_eq_pt]; exact ArtinGaloisProofs.StokesNonClosed.simplexPoint_mem_convexHull hτ)
        (fun h0 => hk (by simp [h0])) k
      simpa using h
  rw [setIntegral_congr_fun (ArtinGaloisProofs.DeRhamCocycleStokes.simp_meas (m + 1)) hi]
  rw [integral_finsetSum _ fun g _ => integrable_finsetSum _ fun k _ => (integ_W hO a _ hy _).const_mul _]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [integral_finsetSum _ fun k _ => (integ_W hO a _ hy _).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]

theorem kern_chain (δ : Type) [Fintype δ] [DecidableEq δ] (θ : AdelicCochain K N ℂ δ) (h0 : θ [] = 0) :
    Kop (kern Wh φ) (ArtinSoluble.Z.K.cob θ) = ArtinSoluble.Z.K.cob (Kop (kern Wh φ) θ) := by
  funext s a j
  conv_rhs => rw [ArtinSoluble.Z.K.cob_apply, ArtinSoluble.Z.K.cob_apply]
  show ∑ᶠ t, kern Wh φ s t a * ArtinSoluble.Z.K.cob θ t a j = ArtinSoluble.Z.K.cob (fun t => Kop (kern Wh φ) θ t a j) s
  have hnil : ∀ t, kern Wh φ [] t a = 0 := fun t => kern_zero a fun h => h.2 rfl
  rcases Nat.lt_or_ge s.length 2 with hl | hl
  · rcases Nat.lt_or_ge s.length 1 with hl1 | hl1
    · obtain rfl : s = [] := List.length_eq_zero_iff.1 (by omega)
      rw [show ArtinSoluble.Z.K.cob (fun t => Kop (kern Wh φ) θ t a j) [] = 0 from rfl]
      exact (finsum_congr fun t => by rw [hnil, zero_mul]).trans finsum_zero
    · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 (show s.length = 1 by omega)
      rw [ArtinSoluble.Z.K.cob_cons, show ArtinSoluble.Z.K.cob (fun t => Kop (kern Wh φ) θ (x :: t) a j) [] = 0 from rfl, sub_zero]
      unfold Kop
      rw [show ∑ᶠ t, kern Wh φ [] t a * θ t a j = 0 from
        (finsum_congr fun t => by rw [hnil, zero_mul]).trans finsum_zero]
      refine (finsum_congr fun t => ?_).trans finsum_zero
      by_cases hk : kern Wh φ [x] t a = 0
      · rw [hk, zero_mul]
      · have hlt := kern_len hk
        simp only [List.length_singleton] at hlt
        obtain ⟨g, rfl⟩ := List.length_eq_one_iff.1 hlt
        rw [ArtinSoluble.Z.K.cob_cons, show ArtinSoluble.Z.K.cob (fun t => θ (g :: t)) [] = 0 from rfl, sub_zero, h0]
        simp
  obtain ⟨m, hm⟩ : ∃ m, s.length = m + 2 := ⟨s.length - 2, by omega⟩
  obtain ⟨v, rfl⟩ := ArtinSoluble.Z.K.exists_ofFn hm
  have hy : ∀ i, ptγ X (v i) ∈ X.cone := fun i => ArtinGaloisProofs.HeckeTermCochains.ptγ_mem X _
  obtain ⟨S, hS⟩ := exists_finset_whitney_ne_zero_on_convexHull hO hP a hy
  have hL := Kop_fin hS v subset_rfl fun t => ArtinSoluble.Z.K.cob θ t a j
  simp only [smul_eq_mul] at hL
  rw [hL]
  rw [ArtinSoluble.Z.K.cob_ofFn]
  have hR : ∀ k : Fin (m + 2), Kop (kern Wh φ) θ (List.ofFn fun i => v (k.succAbove i)) a j =
      ∑ w : Fin (m + 1) → S, ((ArtinGalois.StokesWedgeAlexanderWhitney.gI (Wh (fa φ a) m fun i => (w i : GL (Fin N) K))
        fun i => ptγ X (v (k.succAbove i)) : ℝ) : ℂ) * θ (List.ofFn fun i => (w i : GL (Fin N) K)) a j := fun k => by
    have := Kop_fin hS (fun i => v (k.succAbove i))
      (convexHull_mono (Set.range_subset_iff.2 fun i => ⟨k.succAbove i, rfl⟩)) fun t => θ t a j
    simp only [smul_eq_mul] at this
    exact this
  simp only [hR]
  have hst : ∀ w : Fin (m + 1) → S, (∑ k : Fin (m + 2), (-1 : ℝ) ^ k.val *
      ArtinGalois.StokesWedgeAlexanderWhitney.gI (Wh (fa φ a) m fun i => (w i : GL (Fin N) K)) (fun i => ptγ X (v (k.succAbove i)))) =
      ∑ g : S, ∑ k : Fin (m + 2), (-1 : ℝ) ^ k.val * ArtinGalois.StokesWedgeAlexanderWhitney.gI (Wh (fa φ a) (m + 1)
        fun i => ((Fin.insertNth (α := fun _ => S) k g w i : S) : GL (Fin N) K)) (fun i => ptγ X (v i)) := by
    intro w
    have h1 := ArtinGalois.StokesWedgeAlexanderWhitney.stokesStraightSimplex_holds X.H ℝ X.cone m (Wh (fa φ a) m fun i => (w i : GL (Fin N) K))
      (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) ((hO.smooth a m _).of_le (by simp)) (fun i => ptγ X (v i)) (hull_cone hy)
    calc _ = ∑ k : Fin (m + 2), (-1 : ℝ) ^ k.val • ArtinGalois.StokesWedgeAlexanderWhitney.gI (Wh (fa φ a) m fun i => (w i : GL (Fin N) K))
          ((fun i => ptγ X (v i)) ∘ k.succAbove) := by simp only [smul_eq_mul]; rfl
      _ = _ := h1
      _ = _ := dgI hO a hy hS _
      _ = _ := by simp only [coe_insertNth]
  simp only [ArtinSoluble.Z.K.cob_ofFn, Finset.sum_apply, Pi.smul_apply, ArtinGaloisProofs.StokesNonClosed.sign_smul]
  simp only [← Complex.real_smul]
  have eR : ∀ (r : Fin (m + 2) → (Fin (m + 1) → S) → ℝ) (c : (Fin (m + 1) → S) → ℂ),
      ∑ k : Fin (m + 2), (-1 : ℝ) ^ k.val • ∑ w, r k w • c w = ∑ w, (∑ k : Fin (m + 2), (-1 : ℝ) ^ k.val * r k w) • c w := by
    intro r c
    simp only [Finset.smul_sum, Finset.sum_smul, smul_smul]
    exact Finset.sum_comm
  rw [eR]
  simp only [hst]
  exact (alg (fun w' : Fin (m + 2) → S => ArtinGalois.StokesWedgeAlexanderWhitney.gI (Wh (fa φ a) (m + 1) fun i => (w' i : GL (Fin N) K))
    (fun i => ptγ X (v i))) fun w : Fin (m + 1) → S => θ (List.ofFn fun i => (w i : GL (Fin N) K)) a j).symm

end ArtinGaloisProofs.WhitneyFormSplit
