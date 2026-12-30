import Gln.ArtinConjecture.AllFields.EveryField.Operators.MatrixCocycleDefs
import Gln.ArtinConjecture.AllFieldsProofs.Operators.PreKernelLift.Support
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Filter NumberField Function IsLocalRing
namespace ArtinAllFieldsProofs.BoxDecompositionLift
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Op
open Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad Periods Idx Good)
set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} {F : ∀ v, Model 𝔈 (𝒦 v)} {a b : ℕ}

theorem wild_eq_range (X : ArtinSoluble.L.Op.Frame Q K 𝒦) : wild p K = Set.range X.pl := by
  rw [X.range_place]; ext w; simp [wild, ArtinSoluble.L.Op.tame]

theorem mem_wild_mul {j : ℕ} {w : Pl K} (h : w ∈ wild (p * j) K) : w ∈ wild p K ∨ w ∈ wild j K := by
  have : ((p : 𝓞 K) * (j : 𝓞 K)) ∈ w.asIdeal := by
    have h' : ((p * j : ℕ) : 𝓞 K) ∈ w.asIdeal := h
    push_cast at h'; exact h'
  exact w.isPrime.mem_or_mem this

theorem wild_disjoint {j : ℕ} (hj : j.Prime) (ne : ¬ p ∣ j) : Disjoint (wild p K) (wild j K) := by
  rw [Set.disjoint_left]
  intro w hp hj'
  have hc : Nat.Coprime p j := (Nat.coprime_primes (Fact.out) hj).2 (fun h => ne (h ▸ dvd_rfl))
  obtain ⟨u, v, huv⟩ := (hc.isCoprime).map (Int.castRingHom (𝓞 K))
  have : (1 : 𝓞 K) ∈ w.asIdeal := by
    rw [← huv]
    exact add_mem (Ideal.mul_mem_left _ _ (by rw [eq_intCast, Int.cast_natCast]; exact hp)) (Ideal.mul_mem_left _ _ (by rw [eq_intCast, Int.cast_natCast]; exact hj'))
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)

theorem blockTriangular_of_parts (X : ArtinSoluble.L.Op.Frame Q K 𝒦) {j : ℕ} {y : Mat K (a + b) (a + b)}
    (hT : BlockTriangular (idem (wild (p * j) K)ᶜ • y) (side a b)) (hJ : BlockTriangular (idem (wild j K) • y) (side a b))
    (hP : ∀ v, BlockTriangular (y.map (X.π v)) (side a b)) : BlockTriangular y (side a b) := by
  intro i i' h
  refine ArtinSoluble.Z.K.Ad.ev_ext fun w => ?_
  rw [map_zero]
  by_cases hw : w ∈ wild (p * j) K
  · rcases mem_wild_mul hw with hw | hw
    · rw [wild_eq_range X] at hw
      obtain ⟨v, rfl⟩ := hw
      have := hP v h
      rw [Matrix.map_apply, X.π_eq] at this
      exact (map_eq_zero_iff _ (X.iso v).injective).1 this
    · have := congrArg (ArtinSoluble.Z.K.Ad.ev w) (hJ h)
      simpa [Matrix.smul_apply, ArtinSoluble.Z.K.Ad.ev_idem, hw] using this
  · have := congrArg (ArtinSoluble.Z.K.Ad.ev w) (hT h)
    simpa [Matrix.smul_apply, ArtinSoluble.Z.K.Ad.ev_idem, hw] using this

def singleTerm₂ (w : Pl K) (x : IsDedekindDomain.HeightOneSpectrum.adicCompletion K w) : Af K :=
  RestrictedProduct.mk (Pi.single w x) (by
    filter_upwards [(Set.finite_singleton w).compl_mem_cofinite] with w' hw'
    rw [Pi.single_eq_of_ne hw']; exact zero_mem _)

theorem eval_single_place (w w' : Pl K) (x : IsDedekindDomain.HeightOneSpectrum.adicCompletion K w) :
    ArtinSoluble.Z.K.Ad.ev w' (singleTerm₂ w x) = Pi.single (M := fun w => IsDedekindDomain.HeightOneSpectrum.adicCompletion K w) w x w' := rfl

theorem exists_realize (X : ArtinSoluble.L.Op.Frame Q K 𝒦) {N : ℕ} (y0 : Mat K N N) (g : ∀ v, SquareMatrix₁₃ N (𝒦 v)) :
    ∃ y : Mat K N N, idem (wild p K)ᶜ • y = idem (wild p K)ᶜ • y0 ∧ ∀ v, y.map (X.π v) = g v := by
  let δ : P → Mat K N N := fun v => Matrix.of fun i k => singleTerm₂ (X.pl v) ((X.iso v).symm (g v i k - X.π v (y0 i k)))
  refine ⟨y0 + ∑ v, δ v, ?_, fun v => ?_⟩
  · rw [smul_add, Finset.smul_sum, add_eq_left]
    refine Finset.sum_eq_zero fun v _ => ?_
    refine Matrix.ext fun i k => ?_
    refine ArtinSoluble.Z.K.Ad.ev_ext fun w => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, ArtinSoluble.Z.K.Ad.ev_idem, Matrix.zero_apply, map_zero, δ, Matrix.of_apply,
      eval_single_place]
    by_cases hw : w = X.pl v
    · subst hw
      have : X.pl v ∈ wild p K := by rw [wild_eq_range X]; exact ⟨v, rfl⟩
      simp [this]
    · rw [Pi.single_eq_of_ne hw, mul_zero]
  · refine Matrix.ext fun i k => ?_
    rw [Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply, map_add, map_sum, Finset.sum_eq_single v]
    · rw [X.π_eq _ (δ v i k)]
      change _ + X.iso v (Pi.single (M := fun w => IsDedekindDomain.HeightOneSpectrum.adicCompletion K w) (X.pl v) _ (X.pl v)) = _
      rw [Pi.single_eq_same, RingEquiv.apply_symm_apply]; ring
    · intro v' _ hv'
      rw [X.π_eq _ (δ v' i k)]
      change X.iso v (Pi.single (M := fun w => IsDedekindDomain.HeightOneSpectrum.adicCompletion K w) (X.pl v') _ (X.pl v)) = 0
      rw [Pi.single_eq_of_ne (fun h => hv' (X.pl.injective h).symm), map_zero]
    · simp

theorem idem_smul_eq {T T' : Set (Pl K)} (h : T ⊆ T') {N : ℕ} (y y' : Mat K N N) (e : idem T' • y = idem T' • y') :
    idem T • y = idem T • y' := by
  have : idem T = idem T * idem T' := by rw [idem_mul, Set.inter_eq_left.2 h]
  rw [this, ← smul_smul, e, smul_smul]

theorem box_dichotomy (𝔰 : Stage Q K F) {Y Yb : Set (Mat K (a + b) (a + b))} {Ub : ∀ v, Set (GL (Fin (a + b)) (𝒦 v))}
    (hsub : 𝔰.box Yb Ub ⊆ Y) (notri : ∀ l w, tri l w ∉ Y) :
    (∀ y ∈ 𝔰.box Yb Ub, ¬ (BlockTriangular (idem (wild (p * 𝔰.j) K)ᶜ • y) (side a b) ∧
      BlockTriangular (idem (wild 𝔰.j K) • y) (side a b))) ∨ ∃ v, ∀ g ∈ Ub v, ¬ BlockTriangular g.val (side a b) := by
  by_contra hcon
  simp only [not_or, not_forall, not_not, not_exists, exists_prop] at hcon
  obtain ⟨⟨y0, hy0, hT, hJ⟩, hall⟩ := hcon
  choose g hg hgbt using hall
  obtain ⟨y, hyW, hyv⟩ := exists_realize 𝔰.X y0 (fun v => (g v).val)
  have hy0' := hy0
  simp only [Stage.box, Set.mem_ofPred_eq] at hy0'
  have hyB : y ∈ 𝔰.box Yb Ub := by
    simp only [Stage.box, Set.mem_ofPred_eq]
    refine ⟨?_, fun v => ⟨g v, hg v, hyv v⟩⟩
    rw [smul_sub, hyW, ← smul_sub]; exact hy0'.1
  have hWT : (wild (p * 𝔰.j) K)ᶜ ⊆ (wild p K)ᶜ := Set.compl_subset_compl.2 (wild_sub_mul_right p 𝔰.j)
  have hWJ : wild 𝔰.j K ⊆ (wild p K)ᶜ := fun w hw hp => Set.disjoint_left.1 (wild_disjoint 𝔰.prime 𝔰.coprime) hp hw
  have hbt : BlockTriangular y (side a b) := blockTriangular_of_parts 𝔰.X
    (by rw [idem_smul_eq hWT y y0 hyW]; exact hT) (by rw [idem_smul_eq hWJ y y0 hyW]; exact hJ)
    (fun v => by rw [hyv v]; exact hgbt v)
  obtain ⟨l, w, rfl⟩ := exists_tri_of_blockTriangular hbt
  exact notri l w (hsub hyB)

end ArtinAllFieldsProofs.BoxDecompositionLift
