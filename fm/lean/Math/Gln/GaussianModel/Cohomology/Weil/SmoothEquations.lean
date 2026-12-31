import Gln.GaussianModel.Cohomology.Weil.Statement
import Gln.GaussianModel.Cohomology.Weil.Frobenius
import Gln.GaussianModel.Cohomology.Variety.Smooth
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Charts.Codimension

noncomputable section

namespace GaussianCohomology.Weil

open RamanujanBound Variety MvPolynomial RingTheory.Sequence

theorem length_le_height {A : Type} [CommRing A] [IsNoetherianRing A] {p : Ideal A} [p.IsPrime] {l : List A} (m : ∀ a ∈ l, a ∈ p)
    (h : IsWeaklyRegular (Localization.AtPrime p) l) : l.length ≤ p.height := by
  let L := Localization.AtPrime p
  have m : ∀ a ∈ l.map (algebraMap A L), a ∈ IsLocalRing.maximalIdeal L :=
    List.forall_mem_map.2 fun a h => (IsLocalization.AtPrime.to_map_mem_maximal_iff L p a).2 (m a h)
  have e := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular _
    (.of_isWeaklyRegular_of_mem_maximalIdeal _ m ((isWeaklyRegular_map_algebraMap_iff L ..).2 h))
  have : Nontrivial (L ⧸ Ideal.ofList (l.map (algebraMap A L))) :=
    Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' (Ideal.span_le.2 m))
  rw [List.length_map, IsLocalization.AtPrime.ringKrullDim_eq_height p L] at e
  exact WithBot.coe_le_coe.1 ((le_add_of_nonneg_left ringKrullDim_nonneg_of_nontrivial).trans e.le)

section

variable {k : Type} [Field k] {X : Variety k} [X.Projective] [X.Integral] [sm : X.IsSmooth] {I : Ideal X.A} [X.Homog I] {c d : ℕ}

theorem smooth_of_independent (dim : X.dim = d + c) (h : ∀ x ∈ X.zeros I, ∃ t : Fin c → X.Form, (∀ i, (t i).val ∈ I) ∧
    (∀ a ∈ I, ∃ b ∉ x.ideal, b * a ∈ Ideal.span (.range fun i => (t i).val)) ∧ Smoothness.Independent k x.ideal fun i => (t i).val) :
    (X.cut I).IsSmooth ∧ (X.cut I).PureDim d := by
  have mem (y) : (X.cutMap I).pt y ∈ X.zeros I := X.range_pt_cut I ▸ ⟨y, rfl⟩
  refine ⟨⟨fun y _ => ?_⟩, fun y min => ?_⟩ <;> obtain ⟨t, m, s, i⟩ := h _ (mem y)
  · exact isSmoothAt_cut rfl (sm.out _ (by simp)) m s i
  obtain ⟨z, -, l, hz, lower⟩ := Point.krull t (X.generic_le ((X.cutMap I).pt y)) fun i => mem y (m i)
  obtain ⟨z, rfl⟩ : z ∈ Set.range (X.cutMap I).pt := X.range_pt_cut I ▸ fun a ha =>
    let ⟨b, n, e⟩ := s a ha; (z.isPrime.mem_or_mem (Ideal.span_le.2 (Set.range_subset_iff.2 hz) e)).resolve_left (n <| l ·)
  obtain rfl := min.eq_of_le ((X.pt_cut_le I).1 l)
  obtain ⟨x, hx, e⟩ := ((X.cutMap I).pt z).exists_height_eq
  have upper := length_le_height (List.forall_mem_map.2 fun i _ => hz i) (i.isWeaklyRegular (sm.out _ (by simp)) (List.nodup_finRange c))
  rw [e, Nat.cast_le, List.length_map, List.length_finRange] at upper
  have := x.dim_le
  have := Point.dim_anti hx
  simp at lower upper this
  omega

end

variable {F ι : Type} [Field F] [Fintype ι] (𝕜 : Type) [Field 𝕜] [Algebra F 𝕜] (S : Set (MvPolynomial ι F)) {c d : ℕ}

def ideal : Ideal (space 𝕜 ι).A := .span (map (algebraMap F 𝕜) '' S)

variable {S}

omit [Fintype ι] in
theorem mem_deg_space {k : Type} [Field k] [Finite ι] {f : MvPolynomial ι k} {n : ℕ} (h : f.IsHomogeneous n) : f ∈ (space k ι).deg (n : ℤ) :=
  fun d hd => by simpa [Finsupp.weight_apply] using congr(($(h hd) : ℤ))

theorem irr_le_iff {k : Type} [Field k] {J : Ideal (MvPolynomial ι k)} : (space k ι).irr ≤ J ↔ ∀ i, X i ∈ J :=
  show ∏ _ : Unit, Ideal.span (X '' .univ) ≤ J ↔ _ by simp [Ideal.span_le, Set.range_subset_iff]

namespace SmoothEquations

variable (h : SmoothEquations S c)
include h

theorem homog : (space 𝕜 ι).Homog (ideal 𝕜 S) := homog_span _ <| Set.forall_mem_image.2 fun f m =>
  let ⟨_, e⟩ := h.homogeneous f m; ⟨_, mem_deg_space (e.map _)⟩

omit [Fintype ι] in
theorem exists_equations [Algebra.IsAlgebraic F 𝕜] (x : ι → 𝕜) (n : x ≠ 0) (z : ∀ f ∈ S, aeval x f = 0) :
    ∃ f : Fin c → MvPolynomial ι F, (∀ i, f i ∈ S) ∧ LinearIndependent 𝕜 (fun i j => aeval x (pderiv j (f i))) ∧
      ∀ g ∈ S, ∃ u, aeval x u ≠ 0 ∧ u * g ∈ Ideal.span (.range f) := by
  obtain ⟨e⟩ : Nonempty (𝕜 →ₐ[F] AlgebraicClosure F) := ⟨IsAlgClosed.lift⟩
  obtain ⟨f, m, ind, loc⟩ := h.jacobian (fun i => e (x i)) (by simpa [funext_iff] using n) (by simpa [← comp_aeval_apply])
  refine ⟨f, m, Fintype.linearIndependent_iff.2 fun a z => ?_, by simpa [← comp_aeval_apply] using loc⟩
  simpa using Fintype.linearIndependent_iff.1 ind (e ∘ a) (funext fun j => by simpa [← comp_aeval_apply] using congr(e ($z j)))

theorem smooth [IsAlgClosed 𝕜] [Algebra.IsAlgebraic F 𝕜] [(space 𝕜 ι).Homog (ideal 𝕜 S)] (card : Fintype.card ι = d + c + 1) :
    ((space 𝕜 ι).cut (ideal 𝕜 S)).IsSmooth ∧ ((space 𝕜 ι).cut (ideal 𝕜 S)).PureDim d := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  refine smooth_of_independent (c := c) (by rw [dim_space, card]; rfl) fun x hx => ?_
  obtain ⟨v, l, -⟩ := Point.exists_coords_ne x.ideal.one_notMem
  obtain ⟨z, e⟩ : ∃ z : ι → 𝕜, ∀ p : MvPolynomial ι 𝕜, v.eval p = aeval z p := ⟨_, DFunLike.congr_fun (aeval_unique (R := 𝕜) v.eval)⟩
  have zero (p : MvPolynomial ι 𝕜) (m : p ∈ x.ideal) : aeval z p = 0 := e p ▸ core_le (l m)
  obtain ⟨f, m, ind, loc⟩ := h.exists_equations 𝕜 z (fun z0 => v.relevant (irr_le_iff.2 fun i => (e _).trans (by simp [z0])))
    fun f m => (aeval_map_algebraMap 𝕜 z f).symm.trans (zero _ (hx (Ideal.subset_span ⟨f, m, rfl⟩)))
  choose n hn using fun i => h.homogeneous _ (m i)
  refine ⟨fun i => ⟨_, _, mem_deg_space ((hn i).map (algebraMap F 𝕜))⟩, fun i => Ideal.subset_span ⟨_, m i, rfl⟩, fun a ha => ?_, ?_⟩
  · refine (IsLocalization.algebraMap_mem_map_algebraMap_iff x.ideal.primeCompl x.Ring _ a).1 (Ideal.mem_comap.1 ?_)
    refine (Ideal.span_le.2 ?_) ha
    rintro _ ⟨g, mg, rfl⟩
    obtain ⟨u, nu, hu⟩ := loc g mg
    replace hu := Ideal.mem_map_of_mem (map (algebraMap F 𝕜)) hu
    rw [Ideal.map_span, ← Set.range_comp, map_mul] at hu
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff x.ideal.primeCompl x.Ring ..).2
      ⟨_, fun m => nu ((aeval_map_algebraMap 𝕜 z u).symm.trans (zero _ m)), hu⟩
  obtain ⟨M, hM⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse (A := .of fun i j => aeval z (pderiv j (f i))).1 <|
    LinearMap.range_eq_top (f := Matrix.mulVecLin _).1 <| Submodule.eq_top_of_finrank_eq <|
      (LinearIndependent.rank_matrix (M := .of fun i j => aeval z (pderiv j (f i))) ind).trans (by simp)
  let D (i : Fin c) : Derivation 𝕜 (MvPolynomial ι 𝕜) (MvPolynomial ι 𝕜) := ∑ j, M j i • pderiv j
  have : aeval z (Matrix.of fun i j => D i (map (algebraMap F 𝕜) (f j))).det = 1 := by
    rw [AlgHom.map_det, ← Matrix.det_transpose, ← Matrix.det_one (n := Fin c), ← hM]
    congr 1; ext i j
    have : ∀ p, D j p = ∑ l, M l j • pderiv l p := fun p =>
      map_sum (AddMonoidHom.mk' (fun D : Derivation 𝕜 (MvPolynomial ι 𝕜) (MvPolynomial ι 𝕜) => D p) fun _ _ => rfl) _ _
    simp only [Matrix.transpose_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, this, map_sum, map_smul, pderiv_map,
      aeval_map_algebraMap, Matrix.mul_apply, smul_eq_mul, mul_comm]
  exact .of_det D fun m => one_ne_zero (this.symm.trans (zero _ m))

end SmoothEquations

end GaussianCohomology.Weil
