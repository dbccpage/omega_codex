import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.NewtonPolynomials
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.JetStatements

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions.WeightFrameBasis AbsoluteGrothendieck.SenOperatorOnFunctions.PolynomialFunctionDifferences
noncomputable section

theorem eval_eq_zero_of_mem_span_addSubmonoid {K : Type} [Field K] [CharZero K] {R : ℕ} (A : AddSubmonoid (Fin R → K))
    (Φ : MvPolynomial (Fin R) K) (h : ∀ a ∈ A, MvPolynomial.eval a Φ = 0) (z : Fin R → K)
    (hz0 : z ∈ Submodule.span K (A : Set (Fin R → K))) : MvPolynomial.eval z Φ = 0 := by
  have : Infinite K := Infinite.of_injective (fun n : ℕ => (n : K)) Nat.cast_injective
  have key : ∀ s ∈ Submodule.span K (A : Set (Fin R → K)), ∀ c : K, ∀ z : Fin R → K,
      (∀ a ∈ A, MvPolynomial.eval (z + a) Φ = 0) → ∀ a ∈ A, MvPolynomial.eval (z + c • s + a) Φ = 0 := by
    intro s hs
    induction hs using Submodule.span_induction with
    | mem s hs =>
      intro c z hz a ha
      have hP : MvPolynomial.eval₂ Polynomial.C
          (fun i => Polynomial.C ((z + a) i) + Polynomial.C (s i) * Polynomial.X) Φ = 0 := by
        apply Polynomial.eq_zero_of_infinite_isRoot
        apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : K)) Nat.cast_injective
        intro n
        simp only [Polynomial.IsRoot, frame_line]
        show (MvPolynomial.eval fun i => (z + a) i + (n : K) * s i) Φ = 0
        have := hz (a + n • s) (A.add_mem ha (AddSubmonoid.nsmul_mem A hs n))
        convert this using 3
        funext i; simp [nsmul_eq_mul]; ring
      have := congrArg (Polynomial.eval c) hP
      rw [frame_line] at this
      simp only [Polynomial.eval_zero] at this
      convert this using 3; funext i; simp; ring
    | zero => intro c z hz a ha; simpa using hz a ha
    | add s t _ _ hs ht =>
      intro c z hz a ha
      have h2 := ht c (z + c • s) (hs c z hz) a ha
      convert h2 using 2; simp only [smul_add]; abel
    | smul d s _ hs =>
      intro c z hz a ha
      have := hs (c * d) z hz a ha
      convert this using 2; simp [smul_smul]
  have := key z hz0 1 0 (fun a ha => by simpa using h a ha) 0 A.zero_mem
  simpa using this

variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] {V N : Subgroup F}

theorem mem_polynomialFunctions_of_invariant (hN : N ≤ V) {R h : ℕ} {z : Fin R → V → ℂ_[p]} (hz : ∀ i, isContinuousHomToCp p V (z i))
    {x : Fin h → V → ℂ_[p]} (hsp : ∀ φ, isContinuousHomToCp p V φ → (∀ r : V, (r : F) ∈ N → φ r = 0) →
      φ ∈ Submodule.span ℂ_[p] (Set.range x)) {j : ℕ} {g : V → ℂ_[p]} (hg : g ∈ polynomialFunctions₂ z j)
    (hr : ∀ v r : V, (r : F) ∈ N → g (v * r) = g v) : g ∈ polynomialFunctions₂ x j := by
  obtain ⟨Φ, h1, h2⟩ := hg
  let A : AddSubmonoid (Fin R → ℂ_[p]) :=
    { carrier := {a | ∃ r : V, (r : F) ∈ N ∧ a = fun i => z i r}
      zero_mem' := ⟨1, N.one_mem, funext fun i => (frame_hom_one p (hz i)).symm⟩
      add_mem' := by
        rintro _ _ ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩
        exact ⟨r * s, N.mul_mem hr hs, funext fun i => ((hz i).2 r s).symm⟩ }
  obtain ⟨π, hπ⟩ := (Submodule.span ℂ_[p] (A : Set (Fin R → ℂ_[p]))).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  let q : (Fin R → ℂ_[p]) →ₗ[ℂ_[p]] (Fin R → ℂ_[p]) := LinearMap.id - (Submodule.subtype _).comp π
  have hq : ∀ i, (fun v : V => q (fun k => z k v) i) ∈ Submodule.span ℂ_[p] (Set.range x) := fun i => by
    refine hsp _ ⟨(continuous_apply i).comp (q.continuous_of_finiteDimensional.comp
      (continuous_pi fun k => (hz k).1)), fun u v => ?_⟩ fun r hr => ?_
    · beta_reduce
      rw [show (fun k => z k (u * v)) = (fun k => z k u) + fun k => z k v from funext fun k => (hz k).2 u v,
        map_add, Pi.add_apply]
    · have := LinearMap.congr_fun hπ ⟨fun k => z k r, Submodule.subset_span ⟨r, hr, rfl⟩⟩
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] at this
      simp [q, this]
  refine polynomialFunctions_le_of_mem_span (x := fun i v => q (fun k => z k v) i) hq j ⟨Φ, h1, fun v => ?_⟩
  have h3 := eval_eq_zero_of_mem_span_addSubmonoid A (SenLeibnizRule.mvPolynomialTranslate (fun k => z k v) Φ - MvPolynomial.C (g v)) (by
    rintro _ ⟨r, hr', rfl⟩
    rw [map_sub, SenLeibnizRule.eval_mvPolynomialTranslate, MvPolynomial.eval_C, ← hr v r hr', h2, sub_eq_zero]
    simp only [(hz _).2, add_comm]) (-π fun k => z k v) (neg_mem (π _).2)
  rw [map_sub, SenLeibnizRule.eval_mvPolynomialTranslate, MvPolynomial.eval_C, sub_eq_zero] at h3
  rw [← h3]
  congr 2
  funext k
  simp [q]; ring

theorem E_jet {h : ℕ} {x : Fin h → V → ℂ_[p]} (hN : N ≤ V) (hx : ∀ i, isContinuousHomToCp p V (x i))
    (hx0 : ∀ i (r : V), (r : F) ∈ N → x i r = 0) {j : ℕ} {f : F → ℂ_[p]} (hf : f ∈ polynomialDifferenceFunctions x j) :
    L0.IsQuotientJetFunctional p N V j f := by
  refine ⟨⟨hf.1, hf.2.1, fun u hu v hv w hw y => ?_, fun l hl hlen y => ?_⟩, fun r hr w hw y => ?_⟩
  · exact Q_cm (fun i => (hx i).2) (hf.2.2 y) (a := ⟨w, hw⟩ * (⟨u, hu⟩ * ⟨v, hv⟩))
      (b := ⟨w, hw⟩ * (⟨v, hv⟩ * ⟨u, hu⟩)) fun i => by simp only [(hx i).2, add_comm]
  · obtain ⟨l', rfl⟩ := poly_lift V l hl
    rw [poly_dif_congr V l' _ (dy p V f y) (fun w => rfl)]
    exact Q_dif (fun i => (hx i).2) j _ (hf.2.2 y) l' (by simpa using hlen)
  · exact Q_cm (fun i => (hx i).2) (hf.2.2 y) (a := ⟨w, hw⟩ * ⟨r, hN hr⟩) (b := ⟨w, hw⟩) fun i => by
      rw [(hx i).2, hx0 i ⟨r, hN hr⟩ hr, add_zero]

theorem jet_E [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (hVo : IsOpen (V : Set F)) (hP : ProP p V) {R : ℕ} {b : Fin R → (⊤ : Subgroup V)}
    {μ : V → List (Fin R) → ℤ_[p]} (hb : IsFreeProPBasis p ⊤ R b) (hμ : IsMagnusSeries₂ p b μ) (hN : N ≤ V) {h : ℕ}
    {x : Fin h → V → ℂ_[p]} (hsp : ∀ φ, isContinuousHomToCp p V φ → (∀ r : V, (r : F) ∈ N → φ r = 0) →
      φ ∈ Submodule.span ℂ_[p] (Set.range x)) {j : ℕ} {f : F → ℂ_[p]} (hf : L0.IsQuotientJetFunctional p N V j f) :
    f ∈ polynomialDifferenceFunctions x j := by
  obtain ⟨⟨hc, h1, hab, hd⟩, hr⟩ := hf
  refine ⟨hc, h1, fun y => ?_⟩
  cases j with
  | zero =>
    have h0 : ∀ z, f z = 0 := fun z => by
      have := hd [] (by simp) rfl z; simpa [dif, h1] using this
    rw [show dy p V f y = 0 from funext fun v => by simp [dy, h0]]; exact zero_mem _
  | succ j =>
    obtain ⟨z, hz, hQ⟩ := polynomial_of_commutative_of_dif_eq_zero hVo hP hb hμ
    refine mem_polynomialFunctions_of_invariant hN hz hsp (hQ j _ ?_ ?_ ?_) fun v r hr' => hr r hr' v v.2 y
    · exact (hc.comp ((continuous_subtype_val).mul continuous_const)).sub (hc.comp continuous_subtype_val)
    · intro u v w; exact hab _ u.2 _ v.2 _ w.2 y
    · intro l hl
      rw [← poly_dif_congr V l (fun z => f (z * y) - f z) (dy p V f y) (fun w => rfl)]
      exact hd _ (fun v hv => by obtain ⟨w, -, rfl⟩ := List.mem_map.1 hv; exact w.2) (by simpa using hl) y

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
