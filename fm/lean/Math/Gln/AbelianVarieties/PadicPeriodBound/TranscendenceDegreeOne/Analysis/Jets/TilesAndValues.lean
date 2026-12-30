import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.JetsOnBranches
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Jets.Tiling

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
open MumfordTateTateForms.LU MvPolynomial UltrafilterModuleSystem
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax]
  [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {ι κ ν μ : ExponentialSizeIndexSets c.b}
namespace Cx
variable {z : Φ.T} {w : ℕ → Ax → PS n K} {o : BoxSides c.b (Fin n)} {e : BoxSides c.b c.V} {Ψ : c.cov.CoverModuleFamily (c.Gx.mul o.ix)}
theorem jetMatrix_map₂ {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (e : Fin n → ℕ) (F : PS n S) : (jm e F).map f = jm e (F.map f) := by
  ext y x; simp [jm, ← MvPowerSeries.coeff_map]
theorem via_map {ι κ : Type} (e : Fin n → ℕ) (t : Matrix κ ι (PS n K)) : (via (jH e) t).map (algebraMap K ℂ) = via (jH e) (t.map toC) :=
  Matrix.ext fun y x => congrFun₂ (jetMatrix_map₂ _ e _) _ _
theorem via_one {S S' ν ι : Type} [CommRing S] [CommRing S'] [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] (χ : S' →+* Matrix ν ν S) :
    via χ (1 : Matrix ι ι S') = 1 := map_one (blockMatrixHom χ ι)
theorem via_unit {S S' ν ι : Type} [CommRing S] [CommRing S'] [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] (χ : S' →+* Matrix ν ν S) {t : Matrix ι ι S'}
    (h : IsUnit t) : IsUnit (via χ t) := h.map (blockMatrixHom χ ι)
theorem prod_V {M : Type} [CommMonoid M] (f : VariableIndexType n Ax → M) : ∏ v, f v = (∏ i, f (.inl i)) * ∏ u, f (.inr u) := Fintype.prod_sum_type (α₁ := Fin n) (α₂ := Ax) f
theorem ev_mon {S : Type} [CommRing S] [Algebra K S] (φ : MvPolynomial (VariableIndexType n Ax) K →ₐ[K] S) (d : VariableIndexType n Ax →₀ ℕ) (Y : Fin n → S) (a : Fin n → ℕ)
    (y : ∀ i, φ (.X (.inl i)) = Y i) (h : ∀ i, d (.inl i) = a i) (h' : ∀ u, d (.inr u) = 0) : φ (monomial d 1) = ∏ i, Y i ^ a i := by
  have e : ∀ v, φ (.X v ^ d v) = φ (.X v) ^ d v := fun _ => map_pow _ _ _
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_prod, Finset.prod_congr rfl fun v _ => e v, prod_V,
    Finset.prod_congr rfl fun i _ => congrArg₂ (fun (s : S) (m : ℕ) => s ^ m) (y i) (h i)]
  exact (congrArg _ (Finset.prod_eq_one fun u _ => (congrArg (fun m : ℕ => φ (.X (.inr u)) ^ m) (h' u)).trans (pow_zero _))).trans (mul_one _)
theorem JD.sh (D : JD c z w) (o : BoxSides c.b (Fin n)) (j) (f : (c.X j).S) : Sh z o f = via (jH (o.e j)) (diagonal (D.T j · (c.em j f)) * c.SheetFrameMatrix z j) := by
  ext y x; rw [Sh, via, diagonal_mul, SheetFrameMatrix, ← D.T_em, ← D.T_em, em_eq, em_eq, em_eq, map_mul, map_mul]; rfl
theorem sh_one (o : BoxSides c.b (Fin n)) (j) : Sh z o (1 : (c.X j).S) = via (jH (o.e j)) (c.SheetFrameMatrix z j) := by ext y x; rw [Sh, one_mul]; rfl
theorem JD.one (D : JD c z w) (o : BoxSides c.b (Fin n)) (j f) : Sh z o 1 * ((D.mo o).ψ j f).map (algebraMap K ℂ) = via (jH (o.e j)) (diagonal (D.T j · f)) * Sh z o 1 := by
  rw [sh_one, ← via_mul, ← D.sheet, via_mul, ← via_map]; rfl
theorem JD.jet (D : JD c z w) (o) : IsJet z o w (D.mo o) ∧ ∀ Ψ, IsJet z o w Ψ → ∀ᶠ j in c.UU, Ψ.ψ j = (D.mo o).ψ j := by
  have a : IsJet z o w (D.mo o) := .of_forall fun j => ⟨fun f => by rw [D.one, D.sh o j f, sh_one, via_mul], fun u => by
    change via (jH (o.e j)) (D.Λ j _) = _
    rw [D.Λ_y, via_smul, (D.ev_eq j).1]; rfl⟩
  refine ⟨a, fun Ψ h => (a.and h).mono fun j ⟨a, h⟩ => c.hom_ext (fun f => ?_) (fun r => (Ψ.lin j r).trans ((D.mo o).lin j r).symm) fun u => (h.2 u).trans (a.2 u).symm⟩
  have u : IsUnit (Sh z o (1 : (c.X j).S)) := by rw [sh_one]; exact via_unit _ (D.unit j)
  exact c.em_eq j f ▸ Matrix.map_injective (algebraMap K ℂ).injective (u.mul_left_cancel ((h.1 f).trans (a.1 f).symm))
theorem shM_eq (t : ∀ j, c.Gx.ι j → Matrix (κ.ι j) (ι.ι j) (PS n ℂ)) (j y x) : shM o t j y x = via (jH (o.e j)) (diagonal (t j · y.1 x.1)) y.2 x.2 := by
  by_cases h : y.2.1 = x.2.1 <;> simp [shM, via, diagonal_apply, h, jH, jm]
section
variable {R ι κ ν ν' μ : Type} [CommRing R] [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ι] [DecidableEq κ]
theorem one_kronecker_mul_apply (s : Matrix ν' ν R) (t : Matrix (κ × ν) (ι × μ) R) (y x) : (((1 : Matrix κ κ R) ⊗ₖ s) * t) y x = (s * of fun q q' => t (y.1, q) (x.1, q')) y.2 x.2 := by
  simp [Matrix.mul_apply, sum_prod_type, one_apply]
theorem mul_one_kronecker_apply (s : Matrix ν ν' R) (t : Matrix (κ × μ) (ι × ν) R) (y x) : (t * ((1 : Matrix ι ι R) ⊗ₖ s)) y x = ((of fun q q' => t (y.1, q) (x.1, q')) * s) y.2 x.2 := by
  simp [Matrix.mul_apply, sum_prod_type, one_apply]
theorem one_kronecker_mul_comm_of_blocks [Fintype μ] {μ' : Type} {s : Matrix ν' ν R} {s' : Matrix μ μ' R} {t : Matrix (κ × ν) (ι × μ') R} {t' : Matrix (κ × ν') (ι × μ) R}
    (u : κ → ι → Matrix ν μ' R) (u' : κ → ι → Matrix ν' μ R) (e : ∀ y x, t y x = u y.1 x.1 y.2 x.2) (e' : ∀ y x, t' y x = u' y.1 x.1 y.2 x.2)
    (h : ∀ a i, s * u a i = u' a i * s') : ((1 : Matrix κ κ R) ⊗ₖ s) * t = t' * ((1 : Matrix ι ι R) ⊗ₖ s') := by
  ext y x; rw [one_kronecker_mul_apply, mul_one_kronecker_apply]; simp only [e, e']; exact congrFun₂ (h _ _) _ _
theorem mul_one_kronecker_apply_of_blocks {s : Matrix ν ν' R} {t : Matrix (κ × μ) (ι × ν) R} (u : κ → ι → Matrix μ ν R) (e : ∀ y x, t y x = u y.1 x.1 y.2 x.2) (y x) :
    (t * ((1 : Matrix ι ι R) ⊗ₖ s)) y x = (u y.1 x.1 * s) y.2 x.2 := by
  rw [mul_one_kronecker_apply]; simp only [e]; rfl
end
theorem JD.sheet_intertwines_sheetMatrix (D : JD c z w) (o) (t : Mat c.cov.S κ ι) (j) :
    S₁ κ z o j * (onM (D.mo o) t j).map (algebraMap K ℂ) = shM o (fun j σ => (t j).map (D.T j σ)) j * S₁ ι z o j :=
  one_kronecker_mul_comm_of_blocks (fun a i => ((D.mo o).ψ j (t j a i)).map (algebraMap K ℂ)) (fun a i => via (jH (o.e j)) (diagonal (D.T j · (t j a i)))) (fun _ _ => rfl)
    (shM_eq _ j) fun a i => D.one o j (t j a i)
theorem shM_mul (o : BoxSides c.b (Fin n)) (t' : ∀ j, c.Gx.ι j → Matrix (μ.ι j) (κ.ι j) (PS n ℂ)) (t : ∀ j, c.Gx.ι j → Matrix (κ.ι j) (ι.ι j) (PS n ℂ)) (j) :
    shM (κ := μ) (ι := ι) o (fun j σ => t' j σ * t j σ) j = shM (ι := κ) o t' j * shM o t j := by
  ext y x
  rw [Matrix.mul_apply, sum_prod_type]
  simp only [shM_eq, ← Matrix.mul_apply, ← via_mul, diagonal_mul_diagonal]
  by_cases h : y.2.1 = x.2.1 <;> simp [via, diagonal_apply, h, Matrix.mul_apply, Matrix.sum_apply]
theorem readingMatrix_eq_sheet (v : Win c.F) (z) (o : BoxSides c.b (Fin n)) (j) : rd v z o j = shM (ι := FrameProductIndex v) (κ := FrameProductIndex v) o (fl v z) j * S₁ (FrameProductIndex v) z o j := by
  ext y x
  refine .trans ?_ (mul_one_kronecker_apply_of_blocks (fun a i => via (jH (o.e j)) (diagonal (fl v z j · a i))) (shM_eq (ι := FrameProductIndex v) (κ := FrameProductIndex v) (fl v z) j) y x).symm
  rw [sh_one, ← via_mul, via, diagonal_mul, rd, fl, kroneckerMap_apply, pm, pm, mx, mx]
  split_ifs
  · rw [one_mul, one_mul, mul_comm (sr _ _ _)]; rfl
  · simp
variable (D : JetsOnAllBranches c z w) (o)
def JetsOnAllBranches.full : c.cov.CoverModuleFamily (c.β.mul o.ix) where
  ψ j := (blockMatrixHom (jH (o.e j)) _).comp (D.M j)
  lin j r := by
    change via (jH (o.e j)) (D.M j _) = _
    rw [D.M_y, via_smul, show D.ev j (.C r) = .C r from (D.ev j).commutes r, jetHom_C, kronecker_smul, one_kronecker_one]
variable {o}
theorem d_pos (c : Cx A Φ K l k δ Ax) : (0 : ℝ) < c.d₀ := Nat.cast_pos.2 (c.eβ 0 (Classical.arbitrary _)).2.pos
theorem card_β (ι ν : ExponentialSizeIndexSets c.b) (j) : card ((c.β.mul ν).ι j) = c.d₀ * card ((c.Gx.mul ν).ι j) ∧
    (card ((ι.mul (c.β.mul ν)).ι j) : ℝ) ≤ c.d₀ * card ((ι.mul (c.Gx.mul ν)).ι j) := by
  simp only [card_prod, card_congr (c.eβ j), card_congr (c.eG j), Fintype.card_fin]; push_cast; exact ⟨by ring, le_of_eq (by ring)⟩
theorem JetsOnAllBranches.hom (h : IsJet z o w Ψ) : ∀ᶠ j in c.UU, (D.full o).Hom Ψ j (via (jH (o.e j)) (D.s j)) ∧ Ψ.Hom (D.full o) j (via (jH (o.e j)) (D.s' j)) ∧
    via (jH (o.e j)) (D.s j) * via (jH (o.e j)) (D.s' j) = 1 := ((D.jet o).2 Ψ h).mono fun j a =>
  ⟨fun f => a ▸ ((via_mul ..).symm.trans (congrArg _ ((D.ss j).2 f).1)).trans (via_mul ..), fun f => a ▸ ((via_mul ..).symm.trans (congrArg _ ((D.ss j).2 f).2)).trans (via_mul ..),
    by rw [← via_mul, (D.ss j).1]; exact via_one _⟩
def tiles (e : BoxSides c.b c.V) (o : BoxSides c.b (Fin n)) : BoxSides c.b (Fin n) where
  e j i := max 1 (o.e j i / e.e j (.inl i))
  pos _ _ := lt_max_of_lt_left one_pos
  small := o.small.imp fun _ h => h.mono fun j => (Real.log_le_log (by simp only [card_pi, Fintype.card_fin]; exact_mod_cast Finset.prod_pos fun _ _ => lt_max_of_lt_left one_pos)
    (by simp only [card_pi, Fintype.card_fin]; exact_mod_cast Finset.prod_le_prod' fun i _ => max_le (o.pos j i) (Nat.div_le_self _ _))).trans
def JetsOnAllBranches.tm (e : BoxSides c.b c.V) (o : BoxSides c.b (Fin n)) : Mat (fun _ => K) o.ix (e.ix.mul (tiles e o).ix) := fun j y x => MvPowerSeries.coeff (JetModuleSystems.mon y)
  ((∏ i, (.C (D.y₀ i) + .X i : PS n K) ^ (x.1 (.inl i) : ℕ)) * ∏ i, .X i ^ (e.e j (.inl i) * x.2 i))
def JetsOnAllBranches.tw (e : BoxSides c.b c.V) (o : BoxSides c.b (Fin n)) : Mat (fun _ => K) (c.β.mul o.ix) (tiles e o).ix := fun j y t =>
  MvPowerSeries.coeff (JetModuleSystems.mon y.2) (D.u j y.1 * ∏ i, .X i ^ (e.e j (.inl i) * t i))
theorem JetsOnAllBranches.cyc_eq (F : Fil e o) (ι : ExponentialSizeIndexSets c.b) : ∀ᶠ j in c.UU, ∀ y x, (D.full o).cyc ι e (D.tw e o) j y x =
    if (y.1, y.2.1) = x.1.1 then D.tm e o j y.2.2 (x.1.2, x.2) else 0 := F.2.1.mono fun j a y x => by
  have m : D.ev j (monomial (JetModuleSystems.mon x.1.2) 1) = ∏ i, (.C (D.y₀ i) + .X i : PS n K) ^ (x.1.2 (.inl i) : ℕ) :=
    ev_mon (D.ev j) _ _ _ (D.y_eq j) (fun _ => rfl) fun u => Nat.lt_one_iff.1 ((x.1.2 (.inr u)).2.trans_eq (a u))
  have q : ∀ t : Matrix (c.β.ι j) (c.β.ι j) (PS n K), (via (jH (o.e j)) t * D.tw e o j) y.2 x.2 =
      MvPowerSeries.coeff (JetModuleSystems.mon y.2.2) ((t *ᵥ D.u j) y.2.1 * ∏ i, .X i ^ (e.e j (.inl i) * x.2 i)) := fun t => by
    rw [Matrix.mul_apply, sum_prod_type, mulVec, dotProduct, Finset.sum_mul, map_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_assoc, cut_ser]; rfl
  rw [Cov.CoverModuleFamily.cyc]
  refine (if_congr Iff.rfl (q (D.M j _)) rfl).trans ?_
  rw [(D.M j).map_mul, D.M_y, Matrix.mul_smul, Matrix.mul_one, smul_mulVec, D.M_u, m]
  simp only [Prod.ext_iff (y := x.1.1), ite_and]
  by_cases h : y.2.1 = x.1.1.2 <;> simp [h, JetsOnAllBranches.tm]
theorem Fil.le (F : Fil e o) : ∀ᶠ j in c.UU, ∀ i, (tiles e o).e j i = o.e j i / e.e j (.inl i) := eventually_all.2 fun i =>
  ((F.2.2 i).eventually_const_lt one_pos).mono fun j a => max_eq_right (Nat.pos_of_ne_zero fun h => by simp [h] at a)
theorem JetsOnAllBranches.admissible_tileMatrix (F : Fil e o) : c.S.AsymptoticMatrixCondition (D.tm e o) := by
  have k : ∀ᶠ j in c.UU, (card ((e.ix.mul (tiles e o).ix).ι j) : ℝ) = ∏ i, ((e.e j (.inl i) * (o.e j i / e.e j (.inl i)) : ℕ) : ℝ) :=
    (F.le.and F.2.1).mono fun j a => by
      rw [← Nat.cast_prod, Finset.prod_mul_distrib, card_prod, card_pi, card_pi, prod_V]
      simp only [Fintype.card_fin, a.1, a.2, Finset.prod_const_one, mul_one]
  have s : o.ix.Sim (e.ix.mul (tiles e o).ix) := by
    have := (tendsto_finset_prod Finset.univ fun i _ => F.2.2 i).const_sub 1
    simp only [Finset.prod_const_one, sub_self] at this
    refine this.congr' (k.mono fun j a => ?_)
    simp only [a, sub_div, div_self (o.ix.pos j).ne', Finset.prod_div_distrib]; simp
  refine UltrafilterModuleSystem.AsymptoticMatrixCondition.iff.2 ⟨s.symm, ExponentialSizeIndexSets.Lil.zero.of_le ((F.le.and F.2.1).mono fun j a => ⟨sub_nonneg.2 (c.S.rk_le _).1, sub_nonpos.2 (Nat.cast_le.2 ?_)⟩)⟩
  have i := mulVec_injective_iff.1 (tiling_coeff_matrix_mulVec_injective D.y₀ (fun i => e.e j (.inl i)) ((tiles e o).e j) (o.e j) fun i => by rw [a.1 i]; exact Nat.mul_div_le _ _)
  have := (i.comp (fun x : (e.ix.mul (tiles e o).ix).ι j => (fun i => x.1 (.inl i), x.2)) fun x x' h => Prod.ext (funext fun v => Sum.rec (motive := fun v => x.1 v = x'.1 v) (congrFun (Prod.ext_iff.1 h).1)
    (fun u => Fin.ext ((Nat.lt_one_iff.1 ((x.1 _).2.trans_eq (a.2 u))).trans (Nat.lt_one_iff.1 ((x'.1 _).2.trans_eq (a.2 u))).symm)) v) (Prod.ext_iff.1 h).2)
  exact ((finrank_span_eq_card this).symm.trans (rank_eq_finrank_span_cols _).symm).le
theorem JetsOnAllBranches.qi (F : Fil e o) (ι : ExponentialSizeIndexSets c.b) : c.S.AsymptoticMatrixCondition ((D.full o).cyc ι e (D.tw e o)) :=
  (((UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (ι := (ι.mul c.β).mul o.ix) (κ := ι.mul (c.β.mul o.ix)) fun _ => Equiv.prodAssoc ..).mul ((moduleSystemLawsStatement_holds _ _ _ c.S).quasiIso_kronecker _ _ (UltrafilterModuleSystem.AsymptoticMatrixCondition.one (ι := ι.mul c.β)) (D.admissible_tileMatrix F))).mul
    (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (ι := ((ι.mul c.β).mul e.ix).mul (tiles e o).ix) (κ := (ι.mul c.β).mul (e.ix.mul (tiles e o).ix)) fun _ => Equiv.prodAssoc ..)).nr
    (UltrafilterModuleSystem.AreNearMatrices.of_eq ((D.cyc_eq F ι).mono fun j a => Matrix.ext fun y x => by rw [a, MumfordTateTateForms.N.mul_functionMatrix, MumfordTateTateForms.N.indexMatrix_equiv_mul_eq_submatrix]; simp [one_apply]))
theorem JetsOnAllBranches.val (F : Fil e o) {y} (f : Fam (ι := ι) e y) : c.bk.Val (D.full o) y (c.S.op ((D.full o).cyc ι e (D.tw e o)) (c.S.cp 1 y)) :=
  (c.bk.fam _ _ y _ F.1 (D.qi F ι) f.2.1 rfl).2 f
theorem val' (hz : z ∈ c.Z) (h : IsJet z o w Ψ) (F : Fil e o) (y y' : c.S.X ((ι.mul c.β).mul e.ix)) (f : Fam e y) (f' : Fam e y') :
    ∃ x x', c.bk.Val Ψ y x ∧ c.bk.Val Ψ y' x' ∧ dist x x' = dist y y' := by
  obtain ⟨D⟩ := nonempty_jetsOnAllBranches hz w
  have p := fun y (f : Fam (ι := ι) e y) => c.bk.part _ Ψ c.d₀ y _ (D.val F f) ((D.hom h).mono fun j a => ⟨(card_β ι _ j).1.le, _, _, a⟩)
  obtain ⟨x, a⟩ := (p y f).1
  obtain ⟨x', a'⟩ := (p y' f').1
  exact ⟨x, x', a, a', (p y f).2 _ _ _ _ (D.val F f') a a' ((((moduleSystemLawsStatement_holds _ _ _ c.S).op_iso _ (D.qi F ι)).1.dist_eq _ _).trans (((moduleSystemLawsStatement_holds _ _ _ c.S).cp_iso 1).dist_eq _ _))⟩
end Cx

end TranscendenceDegreeOne.E
