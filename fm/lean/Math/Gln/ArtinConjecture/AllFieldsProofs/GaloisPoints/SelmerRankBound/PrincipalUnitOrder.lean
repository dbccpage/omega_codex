import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.SelmerRankBound.ColumnSplitting
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.YCone
open scoped Pointwise
open ArtinAllFields ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA IsLocalRing Module Matrix Polynomial
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev}

section
variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R] {P : GPt F n R}

theorem delta_mul (h : IsFlagged S A P) {v : F.Prime} (hv : Wild v) {g g' : F.G} (hg : g ∈ Dec v) (hg' : g' ∈ Dec v)
    (i : Fin (n + 1)) : P.δ v i (g * g') = P.δ v i g * P.δ v i g' := by
  have e : P.loc v (g * g') = groupLaw₂ P.t (P.loc v g) (P.loc v g') := by
    rw [GPt.loc, h.mul]; exact IsUni.uconj_gmul_distrib _ (h.uni v) _ _
  rw [GPt.δ, e]
  exact (triangularAlgebraMul_mem_triangular _ (h.tri v hv g hg) (h.tri v hv g' hg')).2 i

theorem delta_one (h : IsFlagged S A P) (v : F.Prime) (i : Fin (n + 1)) : P.δ v i 1 = 1 := by
  rw [GPt.δ, GPt.loc, h.one, IsUni.uconj_one _ (h.uni v)]; simp

end

theorem delta_residue {R : Type} [CommRing R] [IsLocalRing R] {P : GPt F n R} (h : IsLocPt b S P) (v : F.Prime) (i : Fin (n + 1))
    (g : F.G) : residue R (P.δ v i g) = 1 ∧ residue R (P.χ i g) = 1 := by
  have hc (c : Coord F n) : residue R (P.coord c) = (b.o n (ResidueField R)).coord c := by
    rw [← Univ.map_o (b := b) (residue R), ← sub_eq_zero, ← _root_.map_sub, residue_eq_zero_iff, mem_maximalIdeal]
    exact h.mem c
  have e : P.map (residue R) = b.o n (ResidueField R) := Univ.ext_coord fun c => by rw [GPt.coord_map, hc]
  have hu : IsUni (!up v) ((P.k v).map (residue R)) :=
    ⟨fun a c o => by simp [(h.uni v).1 a c o], fun a => by simp [(h.uni v).2 a]⟩
  have hk : (b.o n (ResidueField R)).k v = (P.k v).map (residue R) := by rw [← e]; rfl
  constructor
  · rw [← GPt.δ_map, e, GPt.δ, GPt.loc, hk, show (b.o n (ResidueField R)).x g = 1 from rfl, IsUni.uconj_one _ hu]
    simp
  · rw [← GPt.χ_map, e]; simp [GPt.χ, Frame.o]

theorem eq_one_of_finOrder {R k : Type} [CommRing R] [IsLocalRing R] [Field k] (f : R →+* k) {u : R}
    (hu : residue R u = 1) (hp : f p = 0) (hpR : residue R (p : R) = 0) (h : IsOfFinOrder (f u)) : f u = 1 := by
  have : CharP k p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa using hp)
  obtain ⟨N, hN, e⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  obtain ⟨m, N', hdvd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' p (Fact.out : p.Prime).ne_one
  have e' : f u ^ N' = 1 := by
    rw [← sub_eq_zero]
    apply eq_zero_of_pow_eq_zero (n := p ^ m)
    rw [sub_pow_char_pow, one_pow, ← pow_mul, mul_comm N', e, sub_self]
  have hres : (residue R (N' : R)) ≠ 0 := by
    intro h0
    have hN' : IsCoprime (p : ℤ) (N' : ℤ) := Nat.isCoprime_iff_coprime.2 (((Fact.out : p.Prime).coprime_iff_not_dvd).2 hdvd)
    obtain ⟨a, c, hac⟩ := hN'
    rw [map_natCast] at h0 hpR
    have := congrArg (fun z : ℤ => (z : ResidueField R)) hac
    simp [h0, hpR] at this
  have hs : IsUnit (∑ i ∈ Finset.range N', u ^ i) := by
    rw [← residue_ne_zero_iff_isUnit]
    simpa [hu] using hres
  have := (congrArg f (geom_sum_mul u N')).symm
  rw [map_mul, _root_.map_sub, _root_.map_sub, map_one, map_pow, e', sub_self] at this
  exact sub_eq_zero.1 (((hs.map f).mul_right_eq_zero).1 this.symm)

variable {z : Point (Y (n + 1) b S)}

theorem plain {M : MatRep F.G (Fin (n + 1)) z.k} (hM : ⇑M = z.pt.quot) (hp : (p : Y (n + 1) b S) ∈ z.ker)
    (ht : ∀ j, z.pt.t j = 0 ↔ j = .last n) (hs : z.pt.Spans) {v : F.Prime} (hv : Wild v) (hi : z.pt.Indep v) : Plain M := by
  classical
  have h0 : z.pt.t (.last n) = 0 := (ht _).2 rfl
  have hP := z.isPt
  have hinv := chi_inv h0 hP.one hP.mul
  constructor
  · let L : Mat (n + 1) z.k →ₗ[z.k] Mat n z.k :=
      { toFun := fun y => toMat (Fin.init z.pt.t) (sub y)
        map_add' := fun x y => by ext; simp [toMat_apply, mul_add]
        map_smul' := fun c y => by ext; simp [toMat_apply]; ring }
    have hL : Function.Surjective L := by
      intro a
      refine ⟨Matrix.of fun i k => Fin.lastCases 0 (fun i' => Fin.lastCases 0 (fun k' =>
        (wt (Fin.init z.pt.t) i' k')⁻¹ * a i' k') k) i, ?_⟩
      ext i k
      have hw : wt (Fin.init z.pt.t) i k ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => by
        split_ifs
        · exact fun e => (Fin.castSucc_lt_last j).ne ((ht j.castSucc).1 e)
        · exact one_ne_zero
      simp [L, toMat_apply, hw]
    rw [eq_top_iff, ← LinearMap.range_eq_top.2 hL, LinearMap.range_eq_map, ← hs, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    have e : L (z.pt.x g).y = z.pt.χ (.last _) g • M g := by
      rw [hM, GPt.quot, smul_smul, mul_comm, hinv, one_smul]; rfl
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, hg, rfl⟩)
  · have hU := isLocPt_universalPoint (n + 1) b S
    let H : Subgroup F.G := Dec v ⊓ F.ε.ker
    let a (i : Fin (n + 1)) (g : F.G) : z.k := z.pt.δ v i.castSucc g * z.pt.χ (.last _) g⁻¹
    let ψ (s : Finset (Fin (n + 1))) : H →* z.k :=
      { toFun := fun g => ∏ i ∈ s, a i g
        map_one' := Finset.prod_eq_one fun i _ => by simp [a, delta_one hP.1, GPt.χ, hP.one]
        map_mul' := fun g g' => by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          simp only [a, Subgroup.coe_mul, _root_.mul_inv_rev, chi_mul h0 hP.mul, delta_mul hP.1 hv g.2.1 g'.2.1]
          ring }
    have fin (s) (g : H) (h : IsOfFinOrder (ψ s g)) : ψ s g = 1 := by
      have e : ψ s g = z.f (∏ i ∈ s, (upt (n + 1) b S).δ v i.castSucc g * (upt (n + 1) b S).χ (.last _) (g : F.G)⁻¹) := by
        simp [ψ, a, Point.pt, map_prod]
      rw [e] at h ⊢
      refine eq_one_of_finOrder (p := p) z.f ?_ (by simpa using hp) ?_ h
      · rw [map_prod]; exact Finset.prod_eq_one fun i _ => by simp [(delta_residue hU v _ _).1, (delta_residue hU v _ _).2]
      · rw [residue_eq_zero_iff, mem_maximalIdeal]; exact hU.p_mem
    suffices ∃ g : H, ∀ s : Finset (Fin (n + 1)), s.Nonempty → ψ s g ≠ 1 by
      obtain ⟨g, hg⟩ := this
      refine ⟨g, fun i => a i g, g.2.2, ?_, fun s hs' h => hg s hs' (fin s g h)⟩
      set t' := Fin.init z.pt.t
      obtain ⟨hf, hd⟩ := isFlagged_trunc (b := b) h0 hP.1
      obtain ⟨-, u1, u2⟩ := IsUni.uinv t' (hf.uni v)
      have UK : toMat t' (uinv t' (sub (z.pt.k v))) * toMat t' (sub (z.pt.k v)) = 1 := by
        rw [← toMat_orderMul]; exact (congrArg (toMat t') (congrArg El.y u1)).trans (toMat_one _)
      have KU : toMat t' (sub (z.pt.k v)) * toMat t' (uinv t' (sub (z.pt.k v))) = 1 := by
        rw [← toMat_orderMul]; exact (congrArg (toMat t') (congrArg El.y u2)).trans (toMat_one _)
      set c := z.pt.χ (.last _) (g : F.G)⁻¹
      set W := ((z.pt.trunc b).loc v g).y
      have hW : toMat t' (c • W) = toMat t' (uinv t' (sub (z.pt.k v))) * M g * toMat t' (sub (z.pt.k v)) := by
        rw [hM, GPt.quot, Matrix.mul_smul, Matrix.smul_mul, ← toMat_orderMul, ← toMat_orderMul]
        exact (toMatLin t').map_smul c _
      have : (M g).charpoly = (toMat t' (c • W)).charpoly := by
        rw [hW, Matrix.charpoly_mul_comm, ← mul_assoc, KU, one_mul]
      rw [this, charpoly_tri t' (Submodule.smul_mem _ c (hf.tri v hv g g.2.1))]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul, mul_comm]
      exact congrArg (fun r => X - Polynomial.C (r * c)) (hd v i g)
    by_contra! hc
    let K (s : Finset (Fin (n + 1))) : Subgroup H := (ψ s).ker
    have hcov : ⋃ s ∈ Finset.univ.filter Finset.Nonempty, (1 : H) • (K s : Set H) = Set.univ := by
      refine Set.eq_univ_of_forall fun g => ?_
      obtain ⟨s, hs', e⟩ := hc g
      simp only [Set.mem_iUnion, one_smul]
      exact ⟨s, by simp [hs'], e⟩
    obtain ⟨s, hs', hfin⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover hcov
    obtain ⟨i₀, hi₀⟩ := (Finset.mem_filter.1 hs').2
    have one (g : H) : ψ s g = 1 := fin s g <| isOfFinOrder_iff_pow_eq_one.2
      ⟨(K s).index, Nat.pos_of_ne_zero hfin.index_ne_zero, by rw [← map_pow]; exact (K s).pow_index_mem g⟩
    let e : Fin (n + 1 + 1) → ℤ := Fin.snoc (fun i => if i ∈ s then 1 else 0) (-(s.card : ℤ))
    have he := hi e fun g hg hε => by
      have := one ⟨g, hg, hε⟩
      rw [Fin.prod_univ_castSucc]
      simp only [e, Fin.snoc_castSucc, Fin.snoc_last]
      have hl : z.pt.δ v (.last _) g = z.pt.χ (.last _) g := (loc_trunc (b := b) h0 hP.one hP.mul hP.uni v g).2
      have hci : z.pt.χ (.last _) g⁻¹ = (z.pt.χ (.last _) g)⁻¹ := eq_inv_of_mul_eq_one_left (hinv g)
      simp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk, a, hci, Finset.prod_mul_distrib, Finset.prod_const, inv_pow] at this
      simpa [apply_ite (fun m : ℤ => z.pt.δ v _ g ^ m), Finset.prod_ite_mem, hl, _root_.zpow_neg] using this
    simpa [e, hi₀] using congrFun he i₀.castSucc

end ArtinAllFieldsProofs.YCone
