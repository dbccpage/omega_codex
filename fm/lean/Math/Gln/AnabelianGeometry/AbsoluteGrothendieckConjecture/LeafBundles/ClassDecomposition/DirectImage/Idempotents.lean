import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DirectImage.DecomposableSeries

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem leafBundle_idempotent_mul_idempotent (N : leafBundle S L Y) {x y : ℝ} (hx : x ∈ admissibleNormRadii Cp p) (hy : y ∈ admissibleNormRadii Cp p) :
    N.B.e x * N.B.e y = N.B.e y := by
  rcases le_total y x with h | h
  · exact (N.B.idempotent_compat x hx y hy h).1
  · exact (N.B.idempotent_compat y hy x hx h).2

variable (Y) in
def directImageBaseLevel (j : ℕ) : ℕ :=
  Classical.choose (exists_level_le_rk_sub (Y := Y) j (radii_pos' (Y.rho_mem L.n0)).2)

theorem directImageBaseLevel_spec (j : ℕ) : L.n0 + j ≤ directImageBaseLevel Y j ∧ Y.rho L.n0 ≤ Y.rk (directImageBaseLevel Y j - j) :=
  Classical.choose_spec (exists_level_le_rk_sub (Y := Y) j (radii_pos' (Y.rho_mem L.n0)).2)

variable (Y) in
def directImageThresholdRadius (j : ℕ) (r : ℝ) : ℝ := max (max r (Y.rho (directImageBaseLevel Y j))) (Y.rho L.n0)

theorem directImageThresholdRadius_lt (j : ℕ) {r : ℝ} (hr : r < 1) : directImageThresholdRadius Y j r < 1 :=
  max_lt (max_lt hr (radii_pos' (Y.rho_mem _)).2) (radii_pos' (Y.rho_mem _)).2

variable (Y) in
def directImageLevel (j : ℕ) (r : ℝ) : ℕ :=
  if h : r < 1 then Classical.choose (exists_level_le_rk_sub (Y := Y) j (directImageThresholdRadius_lt (Y := Y) j h))
  else directImageBaseLevel Y j

theorem directImageLevel_spec (j : ℕ) {r : ℝ} (hr : r < 1) :
    L.n0 + j ≤ directImageLevel Y j r ∧ r ≤ Y.rk (directImageLevel Y j r - j) ∧
      Y.rho (directImageBaseLevel Y j) ≤ Y.rk (directImageLevel Y j r - j) ∧ Y.rho L.n0 ≤ Y.rk (directImageLevel Y j r - j) := by
  have h := Classical.choose_spec (exists_level_le_rk_sub (Y := Y) j (directImageThresholdRadius_lt (Y := Y) j hr))
  unfold directImageLevel
  rw [dif_pos hr]
  refine ⟨h.1, le_trans ?_ h.2, le_trans ?_ h.2, le_trans ?_ h.2⟩ <;> unfold directImageThresholdRadius
  · exact le_trans (le_max_left _ _) (le_max_left _ _)
  · exact le_trans (le_max_right _ _) (le_max_left _ _)
  · exact le_max_right _ _

theorem e_dec (N : leafBundle S L Y) (hW : W4Norm S) (j n : ℕ) (hjn : L.n0 + j ≤ n)
    (hr : Y.rho L.n0 ≤ Y.rk (n - j)) (i k : Fin N.B.n) : N.B.e (Y.rho n) i k ∈ decomposableSubring Y j :=
  tate_mem hW j n hjn hr (N.B.e_mem _ (Y.rho_mem n) i k)

variable (Y) in
def directImageIdempotent (N : leafBundle S L Y) (j : ℕ) (r : ℝ) :
    Matrix (Fin N.B.n × (Fin S.h → Fin (p ^ j))) (Fin N.B.n × (Fin S.h → Fin (p ^ j))) (MvPowerSeries (Fin S.g) Cp) :=
  regularRepMatrix Y j (N.B.e (Y.rho (directImageLevel Y j r)))

theorem regMat_e_mem (N : leafBundle S L Y) (hW : W4Norm S) (j n : ℕ) (hjn : L.n0 + j ≤ n)
    (hr : Y.rho L.n0 ≤ Y.rk (n - j)) (x y : Fin N.B.n × (Fin S.h → Fin (p ^ j))) :
    regularRepMatrix Y j (N.B.e (Y.rho n)) x y ∈ tateAlgebraEqualRadius Cp S.g (Y.rk (n - j)) := by
  obtain ⟨C, hC⟩ := isogenyComponents_exists hW j n hjn hr
  exact (hC _ (Subring.mul_mem _ (N.B.e_mem _ (Y.rho_mem n) x.1 y.1)
    (ua_mem_tateAlgebraEqualRadius (Y.rho_mem _) (natCast_vector_mem_lat_zero (S := S) _)))).1 x.2

theorem directImageIdempotent_mem (N : leafBundle S L Y) (hW : W4Norm S) (j : ℕ) {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p)
    (x y : Fin N.B.n × (Fin S.h → Fin (p ^ j))) : directImageIdempotent Y N j r x y ∈ tateAlgebraEqualRadius Cp S.g r := by
  obtain ⟨h1, h2, -, h4⟩ := directImageLevel_spec (Y := Y) j (radii_pos' hr).2
  exact mem_tateAlgebraEqualRadius_of_radius_le (radii_pos' hr).1 h2 (regMat_e_mem N hW j _ h1 h4 x y)

theorem regMat_e_mul (N : leafBundle S L Y) (hW : W4Norm S) (j a b : ℕ) (ha : L.n0 + j ≤ a)
    (ha' : Y.rho L.n0 ≤ Y.rk (a - j)) (hb : L.n0 + j ≤ b) (hb' : Y.rho L.n0 ≤ Y.rk (b - j)) :
    regularRepMatrix Y j (N.B.e (Y.rho a)) * regularRepMatrix Y j (N.B.e (Y.rho b)) = regularRepMatrix Y j (N.B.e (Y.rho b)) := by
  rw [regMat_mul hW j _ _ (e_dec N hW j a ha ha') (e_dec N hW j b hb hb'),
    leafBundle_idempotent_mul_idempotent N (Y.rho_mem a) (Y.rho_mem b)]

theorem directImageIdempotent_mul (N : leafBundle S L Y) (hW : W4Norm S) (j : ℕ) {r r' : ℝ}
    (hr : r ∈ admissibleNormRadii Cp p) (hr' : r' ∈ admissibleNormRadii Cp p) :
    directImageIdempotent Y N j r * directImageIdempotent Y N j r' = directImageIdempotent Y N j r' := by
  obtain ⟨h1, -, -, h4⟩ := directImageLevel_spec (Y := Y) j (radii_pos' hr).2
  obtain ⟨h1', -, -, h4'⟩ := directImageLevel_spec (Y := Y) j (radii_pos' hr').2
  exact regMat_e_mul N hW j _ _ h1 h4 h1' h4'

theorem directImageIdempotent_trace (N : leafBundle S L Y) (hW : W4Norm S) (j : ℕ) {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) :
    (directImageIdempotent Y N j r).trace = ((N.B.m * p ^ (j * S.h) : ℕ) : MvPowerSeries (Fin S.g) Cp) := by
  obtain ⟨h1, -, -, h4⟩ := directImageLevel_spec (Y := Y) j (radii_pos' hr).2
  unfold directImageIdempotent
  rw [regularRepMatrix_e_trace N hW j _ h1 h4]
  congr 1
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm (N.B.m), mul_comm j]

theorem directImageIdempotent_fix_iff (N : leafBundle S L Y) (hW : W4Norm S) (j : ℕ) {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p)
    (hr0 : Y.rho L.n0 ≤ r) (w : Fin N.B.n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp)
    (hw : ∀ x, w x ∈ tateAlgebraEqualRadius Cp S.g r) :
    (directImageIdempotent Y N j r).mulVec w = w ↔
      (N.B.e (Y.rho L.n0)).mulVec (sectionFromDirectImage Y j w) = sectionFromDirectImage Y j w := by
  obtain ⟨h1, -, -, h4⟩ := directImageLevel_spec (Y := Y) j (radii_pos' hr).2
  set n := directImageLevel Y j r
  have hdec := e_dec N hW j n h1 h4
  have hphi := phi_regMat hW j _ hdec w
  have hw0 : ∀ x, w x ∈ tateAlgebraEqualRadius Cp S.g (Y.rho L.n0) := fun x =>
    mem_tateAlgebraEqualRadius_of_radius_le (radii_pos' (Y.rho_mem _)).1 hr0 (hw x)
  constructor
  · intro hfix
    have h2 : (N.B.e (Y.rho n)).mulVec (sectionFromDirectImage Y j w) = sectionFromDirectImage Y j w := by
      rw [← hphi]; exact congrArg _ hfix
    rw [← h2, Matrix.mulVec_mulVec, leafBundle_idempotent_mul_idempotent N (Y.rho_mem _) (Y.rho_mem _)]
  · intro hfix
    have h2 : (N.B.e (Y.rho n)).mulVec (sectionFromDirectImage Y j w) = sectionFromDirectImage Y j w := by
      rw [← hfix, Matrix.mulVec_mulVec, leafBundle_idempotent_mul_idempotent N (Y.rho_mem _) (Y.rho_mem _)]
    refine directImageSection_injective hW j (fun x => ?_) hw0 (by
      show sectionFromDirectImage Y j ((regularRepMatrix Y j (N.B.e (Y.rho n))).mulVec w) = _
      rw [hphi, h2])
    refine Subring.sum_mem _ fun z _ => Subring.mul_mem _ ?_ (hw0 z)
    exact (isogenyComponents_spec hW j (Subring.mul_mem _ (hdec x.1 z.1) (ua_mem_decomposableSubring (Y := Y) j z.2))).1 x.2

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
