import Gln.ArtinConjecture.AllFields.GaloisPoints.DiamondRationalFunction
import Gln.ArtinConjecture.AllFields.GaloisPoints.SelmerMatrix
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.InitialPoints.BaseRing
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.InitialPoints₂
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Fld.Lev
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {A R k m : Type} [CommRing A] [CommRing R] [Field k] [Fintype m] [DecidableEq m]
  {T : F.Lev} {n : ℕ} {b : Frame F}

theorem quot_map (P : GPt F (n + 1) A) (f : A →+* R) (g) : (P.map f).quot g = (P.quot g).map f := by
  have := Tm.map_quot P f g
  rwa [map_sub, map_one, sub_left_inj] at this

theorem lifts_of_det {f : A →+* k} {d d₀} (hd : d ∈ Der f ∅) (h₀ : d₀ ∈ Der f ∅) {B : Matrix m m A} (z : d B.det = 0) (nz : d₀ B.det ≠ 0)
    {x} (hx : B.map f *ᵥ x = 0) : ∃ x', B.map d *ᵥ x = B.map f *ᵥ x' := by
  have key {d} (hd : d ∈ Der f ∅) {M N : Matrix m m A} (e : M * N = B.det • 1) (v) : M.map f *ᵥ N.map d *ᵥ v + M.map d *ᵥ N.map f *ᵥ v = d B.det • v := by
    obtain ⟨d, rfl⟩ : ∃ D : A →+ k, ⇑D = d := ⟨.mk' d hd.1, rfl⟩
    have : M.map f * N.map d + M.map d * N.map f = (M * N).map d := by
      ext; simp [Matrix.mul_apply, hd.2.1, Finset.sum_add_distrib, mul_comm (d _)]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, this, e, Matrix.smul_one_eq_diagonal]
    simp
  have a := key hd B.adjugate_mul x
  rw [hx, z, zero_smul, Matrix.mulVec_zero, add_zero] at a
  have c := key h₀ B.mul_adjugate (B.map d *ᵥ x)
  rw [a, Matrix.mulVec_zero, add_zero] at c
  exact ⟨(d₀ B.det)⁻¹ • B.adjugate.map d₀ *ᵥ B.map d *ᵥ x, by rw [Matrix.mulVec_smul, c, inv_smul_smul₀ nz]⟩

variable [IsCNL A] [PComplete p A] [Algebra A R] [Algebra A k] {ρ : MatRep F.G (Fin (n + 1)) A} {B : Matrix m m A}

variable (b T) in
structure Cone (ρ : MatRep F.G (Fin (n + 1)) A) (Q : GPt F (n + 1) R) : Prop where
  deep : T.IsDeep
  rep : ρ.IsRep A T.set
  pt : ∃ P : GPt F (n + 1) A, IsLocPt b T P ∧ P.map (algebraMap A R) = Q
  t : Q.t (.last n) = 0
  quot : ∀ g, ρ.base R g = Q.quot g
  unit : ∀ w ∈ T.primes, Deep w → IsUnit (Q.quot (frob w) - 1)

variable {Q : GPt F (n + 1) R}

theorem Cone.isFlagged_of_cone (h : Cone T b ρ Q) : IsFlagged T A Q := by
  obtain ⟨P, H, rfl⟩ := h.pt
  exact H.toIsFlagged.map (.id A) le_rfl _ fun _ => rfl

theorem Cone.arrows (h : Cone T b ρ Q) : IsArrow A T (ρ.base R) Q.col Q.colSplit false ∧
    IsArrow A T (ρ.base R).dual Q.row Q.rowSplit true ∧ IsCorner A T Q.col Q.row Q.corner := by
  obtain ⟨M, e, -, c, r, k, s⟩ := h.isFlagged_of_cone.exists_arrows h.t
  obtain rfl : M = ρ.base R := MonoidHom.ext fun g => by rw [e, h.quot]
  refine ⟨⟨c, fun v m u g hg => (h.deep _ (T.mem_primes.1 m)).elim (s v · u g hg) fun d => ?_⟩, r, k⟩
  obtain ⟨P, H, rfl⟩ := h.pt
  rw [h.quot]
  exact H.col_split _ h.t d (h.unit v m d) hg

theorem Cone.triple_eq [PerfectField (ResidueField A)] [CharP k p] {Q : GPt F (n + 1) k} (h : Cone T b ρ Q) (f1 : F.F1) (l1 : T.L1) {u}
    (pr : Presents (ρ.H1 A T.set (T.set \ E.P)) B u) {σ : Type} [Fintype σ] (r : σ → k) (a : σ → T.H) (ha : ∀ i, a i ∈ T.U) {d d₀}
    (hd : d ∈ Der (algebraMap A k) ∅) (h₀ : d₀ ∈ Der (algebraMap A k) ∅) (z : d B.det = 0) (nz : d₀ B.det ≠ 0)
    (hξ : ∀ g, (ρ g).map d = (∑ i, r i * (T.kummerClass (a i) g).val) • ρ.base k g) : ∑ i, r i * Q.lastTriple T (a i) = 0 := by
  obtain ⟨u, s, H⟩ := exists_arrowsBy h.rep pr
  obtain ⟨hb, hc, he⟩ := h.arrows
  obtain ⟨x, ⟨x0, x1, x2⟩, -⟩ := (H k).2 _ _ hb
  have ar := (H k).1 _ x0
  obtain ⟨e, ce⟩ := ar.exists_corner (h.rep.base k) hc f1 l1
  rw [← (lifts_iff_triple h.rep f1 l1 H r a ha hd hξ x0).1 (lifts_of_det hd h₀ z nz ((Mx.map_mulVec _ _).trans x0) |>.imp
    fun _ e => e.trans (Mx.map_mulVec _ _)) _ _ e hc ce]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rw [← triple_congr (h.rep.base k) ar hc ce x.2 0 (s₁ := Q.colSplit) (s₁' := Q.rowSplit) (e' := Q.corner)
    (fun v m => by simpa using x2 v m) (by simpa only [← x1, Matrix.mulVec_zero, sub_zero, add_zero] using he) (ha i)]
  simp only [← x1, Matrix.mulVec_zero, sub_zero, add_zero]; rfl

variable [IsLocalRing R]

theorem exists_cob {side u s c s'} (H : ArrowsBy T ρ side B u s) (h : IsArrow A T (ρ.base R) c s' side) (ne : algebraMap A R B.det ≠ 0) :
    ∃ v : _ → R, ∀ g i, c g i - (∑ j, ρ.base R g i j * v j - v i) ∈ maximalIdeal R := by
  obtain ⟨x, ⟨x0, x1, -⟩, -⟩ := (H R).2 _ _ h
  have : algebraMap A R B.det • x.1 = 0 := by
    rw [← Matrix.one_mulVec x.1, ← Matrix.smul_mulVec, RingHom.map_det, ← Matrix.adjugate_mul, ← Matrix.mulVec_mulVec, RingHom.mapMatrix_apply,
      Mx.map_mulVec, x0, Matrix.mulVec_zero]
  refine ⟨x.2, fun g i => ?_⟩
  change (c g - (ρ.base R g *ᵥ x.2 - x.2)) i ∈ _
  rw [x1, add_sub_cancel_right]
  exact sum_mem fun j _ => Submodule.smul_of_tower_mem _ _ fun u : IsUnit _ => ne (u.mul_left_eq_zero.1 (congrFun this j))

variable (span : Submodule.span R (Set.range fun g => (Q.x g).y) = ⊤)
include span

theorem form_mem (ℓ : Mat (n + 1) R →ₗ[R] R) (y) (h : ∀ g, ℓ (Q.x g).y ∈ maximalIdeal R) : ℓ y ∈ maximalIdeal R :=
  (Submodule.span_le (p := Submodule.comap ℓ (maximalIdeal R))).2 (Set.range_subset_iff.2 h) (span.ge (Submodule.mem_top (x := y)))

theorem Cone.det_col (h : Cone T b ρ Q) {u s} (H : ArrowsBy T ρ false B u s) : algebraMap A R B.det = 0 := by
  by_contra ne
  obtain ⟨v, hv⟩ := exists_cob H h.arrows.1 ne
  obtain ⟨χ, hχ⟩ := h.isFlagged_of_cone.exists_last h.t
  let e (i k : Fin (n + 2)) : Mat (n + 1) R →ₗ[R] R := Matrix.entryLinearMap R R i k
  have i : Fin (n + 1) := 0
  have := form_mem span (e i.castSucc (.last _) - (∑ j, (wt (Fin.init Q.t) i j * v j) • e i.castSucc j.castSucc - v i • e (.last _) (.last _)))
    (Matrix.single i.castSucc (.last _) 1) fun g => by
      have one : Q.χ (.last _) g⁻¹ * (Q.x g).y (.last _) (.last _) = 1 := by rw [← GPt.χ, ← (hχ _).1, ← (hχ _).1]; simp
      rw [← Ideal.unit_mul_mem_iff_mem _ (.of_mul_eq_one _ one)]
      convert hv g i using 1
      simp only [h.quot, e, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.entryLinearMap_apply, mul_sub, Finset.mul_sum,
        GPt.quot, Matrix.smul_apply, toMat_apply, smul_eq_mul, Matrix.submatrix_apply]
      exact congrArg₂ _ (mul_comm _ _) (congrArg₂ _ (Finset.sum_congr rfl fun _ _ => by ring) (by linear_combination v i * one))
  simp [e, fun j : Fin (n + 1) => (Fin.castSucc_lt_last j).ne'] at this

theorem Cone.det_row (h : Cone T b ρ Q) {u s} (H : ArrowsBy T ρ.dual true B u s) : algebraMap A R B.det = 0 := by
  by_contra ne
  obtain ⟨v, hv⟩ := exists_cob H h.arrows.2.1 ne
  obtain ⟨χ, hχ⟩ := h.isFlagged_of_cone.exists_last h.t
  let e (i k : Fin (n + 2)) : Mat (n + 1) R →ₗ[R] R := Matrix.entryLinearMap R R i k
  let i := Fin.last n
  have := form_mem span (e (.last _) i.castSucc - (∑ j, (wt (Fin.init Q.t) j i * v j) • e j.castSucc i.castSucc - v i • e (.last _) (.last _)))
    (Matrix.single (.last _) i.castSucc 1) fun g => by
      have one : Q.χ (.last _) g⁻¹ * (Q.x g).y (.last _) (.last _) = 1 := by rw [← GPt.χ, ← (hχ _).1, ← (hχ _).1]; simp
      rw [← Ideal.unit_mul_mem_iff_mem _ (.of_mul_eq_one _ one)]
      convert hv g⁻¹ i using 1
      rw [show ρ.dual.base R = (ρ.base R).dual from rfl]
      simp only [MatRep.dual_apply, inv_inv, Matrix.transpose_apply, h.quot, e, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        Matrix.entryLinearMap_apply, mul_sub, Finset.mul_sum, GPt.quot, Matrix.smul_apply, toMat_apply, smul_eq_mul, Matrix.submatrix_apply]
      exact congrArg₂ _ (by simp [GPt.row, GPt.lastRow, i]) (congrArg₂ _ (Finset.sum_congr rfl fun _ _ => by ring) (by linear_combination v i * one))
  simp [e, fun j : Fin (n + 1) => (Fin.castSucc_lt_last j).ne'] at this

end ArtinAllFields.EisensteinContinuation₃.InitialPoints₂
