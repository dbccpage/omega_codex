import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.LettersMovesCarriers

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
abbrev PS (n : ℕ) (S : Type) := MvPowerSeries (Fin n) S
section
variable {n : ℕ} {S S' ι κ μ ν : Type} [CommRing S] [CommRing S'] (e : Fin n → ℕ)
theorem cut_ser (F H : PS n S) (y : ExponentBox₅ e) : MvPowerSeries.coeff (mon y) (F * H) =
    ∑ x : ExponentBox₅ e, MvPowerSeries.coeff (mon y) (F * .monomial (mon x) 1) * MvPowerSeries.coeff (mon x) H := by
  simp only [MvPowerSeries.coeff_mul_monomial, mul_one, ite_mul, zero_mul]
  rw [MvPowerSeries.coeff_mul, ← Finset.sum_filter]
  refine (Finset.sum_bij (fun x _ => (mon y - mon x, mon x)) (fun x h => ?_) (fun x _ x' _ h => funext fun v => Fin.ext (DFunLike.congr_fun (congrArg Prod.snd h) v))
    (fun p h => ?_) fun _ _ => rfl).symm
  · simpa using tsub_add_cancel_of_le (Finset.mem_filter.1 h).2
  · have h : p.1 + p.2 = mon y := by simpa using h
    have l : p.2 ≤ mon y := h ▸ le_add_self
    obtain ⟨x, a⟩ : ∃ x : ExponentBox₅ e, mon x = p.2 := ⟨fun v => ⟨p.2 v, (l v).trans_lt (y v).2⟩, Finsupp.ext fun _ => rfl⟩
    exact ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, a ▸ l⟩, by rw [a, ← h, add_tsub_cancel_right]⟩
def jH : PS n S →+* Matrix (ExponentBox₅ e) (ExponentBox₅ e) S where
  toFun := jm e
  map_one' := by
    ext y x; rw [jm, one_mul, MvPowerSeries.coeff_monomial, one_apply]
    exact if_congr ⟨fun h => funext fun v => Fin.ext (DFunLike.congr_fun h v), congrArg _⟩ rfl rfl
  map_mul' F G := by ext y x; rw [jm, mul_assoc, cut_ser e]; rfl
  map_zero' := by ext; simp [jm]
  map_add' F G := by ext; simp [jm, add_mul]
variable [Fintype ν] [DecidableEq ν] (χ : S' →+* Matrix ν ν S)
def via (t : Matrix κ ι S') : Matrix (κ × ν) (ι × ν) S := fun y x => χ (t y.1 x.1) y.2 x.2
theorem via_mul [Fintype κ] (t' : Matrix μ κ S') (t : Matrix κ ι S') : via χ (t' * t) = via χ t' * via χ t := by
  ext y x; simp [via, Matrix.mul_apply, sum_prod_type, Matrix.sum_apply]
theorem via_smul [DecidableEq ι] (p : S') : via χ (p • (1 : Matrix ι ι S')) = (1 : Matrix ι ι S) ⊗ₖ χ p := by
  ext y x; by_cases h : y.1 = x.1 <;> simp [via, one_apply, h]
def blockMatrixHom (ι : Type) [Fintype ι] [DecidableEq ι] : Matrix ι ι S' →+* Matrix (ι × ν) (ι × ν) S where
  toFun := via χ
  map_one' := by simpa using via_smul (ι := ι) χ 1
  map_mul' := via_mul χ
  map_zero' := by ext; simp [via]
  map_add' _ _ := by ext; simp [via]
theorem jetHom_C (r : S) : jH e (.C r) = r • 1 := by
  rw [← (jH e).map_one]; ext y x; simp [jH, jm]
end
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax]
  [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {ι κ ν μ : ExponentialSizeIndexSets c.b}
namespace Cx
def SheetFrameMatrix (c : Cx A Φ K l k δ Ax) (z : Φ.T) (j : ℕ) : Matrix (c.Gx.ι j) (c.Gx.ι j) (PS n ℂ) := fun σ a => sr z σ ((c.fr j).b (c.eG j a))
abbrev toC : PS n K →+* PS n ℂ := MvPowerSeries.map (algebraMap K ℂ)
structure JD (c : Cx A Φ K l k δ Ax) (z : Φ.T) (w : ℕ → Ax → PS n K) where
  Λ : ∀ j, c.cov.S j →+* Matrix (c.Gx.ι j) (c.Gx.ι j) (PS n K)
  T : ∀ j, c.Gx.ι j → c.cov.S j →+* PS n ℂ
  ev : ℕ → MvPolynomial c.V K →ₐ[K] PS n K
  ev_eq : ∀ j, (∀ u, ev j (.X (.inr u)) = w j u) ∧ ∀ i, toC (ev j (.X (.inl i))) = .C (Φ.y z i) + .X i
  Λ_y : ∀ j p, Λ j (c.cov.y j p) = ev j p • 1
  T_y : ∀ j σ p, T j σ (c.cov.y j p) = toC (ev j p)
  T_em : ∀ j σ (f : (c.X j).S), T j σ (c.em j f) = sr z σ f
  sheet : ∀ j f, c.SheetFrameMatrix z j * (Λ j f).map toC = diagonal (T j · f) * c.SheetFrameMatrix z j
  unit : ∀ j, IsUnit (c.SheetFrameMatrix z j)
variable {z : Φ.T} {w : ℕ → Ax → PS n K}
def JD.mo (D : JD c z w) (o : BoxSides c.b (Fin n)) : c.cov.CoverModuleFamily (c.Gx.mul o.ix) where
  ψ j := (blockMatrixHom (jH (o.e j)) _).comp (D.Λ j)
  lin j r := by
    change via (jH (o.e j)) (D.Λ j _) = _
    rw [D.Λ_y, via_smul, show D.ev j (.C r) = .C r from (D.ev j).commutes r, jetHom_C, kronecker_smul, one_kronecker_one]
def onM (Ψ : c.cov.CoverModuleFamily ν) (t : Mat c.cov.S κ ι) : Mat (fun _ => K) (κ.mul ν) (ι.mul ν) := fun j => via (Ψ.ψ j) (t j)
def shM (o : BoxSides c.b (Fin n)) (t : ∀ j, c.Gx.ι j → Matrix (κ.ι j) (ι.ι j) (PS n ℂ)) : ComplexMatrixFamily (κ.mul (c.Gx.mul o.ix)) (ι.mul (c.Gx.mul o.ix)) :=
  fun j y x => if y.2.1 = x.2.1 then jm _ (t j y.2.1 y.1 x.1) y.2.2 x.2.2 else 0
def fl (v : Win c.F) (z : Φ.T) (j : ℕ) (σ : c.Gx.ι j) : Matrix ((FrameProductIndex v).ι j) ((FrameProductIndex v).ι j) (PS n ℂ) :=
  c.pm _ (θ j σ) ⊗ₖ tq v j (tens (Ωs z) (.C (2 * Real.pi * Complex.I)⁻¹))
abbrev S₁ (ι : ExponentialSizeIndexSets c.b) (z : Φ.T) (o : BoxSides c.b (Fin n)) : ComplexMatrixFamily (ι.mul (c.Gx.mul o.ix)) (ι.mul (c.Gx.mul o.ix)) := fun j => (1 : Matrix (ι.ι j) (ι.ι j) ℂ) ⊗ₖ Sh z o 1
def Fil (e : BoxSides c.b c.V) (o : BoxSides c.b (Fin n)) : Prop := c.cov.Good e ∧ (∀ᶠ j in c.UU, ∀ u, e.e j (.inr u) = 1) ∧
  ∀ i, Tendsto (fun j => ((e.e j (.inl i) * (o.e j i / e.e j (.inl i)) : ℕ) : ℝ) / o.e j i) c.UU (𝓝 1)
def Ord (o : BoxSides c.b (Fin n)) (m : ℕ → ℕ) : Prop := ∀ᶠ j in c.UU, 1 ≤ m j ∧ m j ≤ c.Q j ^ c.lam ∧ ∀ i, o.e j i ≤ m j
def IsInvertibleWithSmallEntries (et : ℕ → ℝ) (t : ComplexMatrixFamily ι ι) : Prop := Tame et t ∧ Tame (ι := ι) (κ := ι) et (fun j => (t j)⁻¹) ∧ ∀ᶠ j in c.UU, IsUnit (t j)
variable (c)
structure Jets : Prop where
  ex : ∀ z ∈ c.Z, ∀ w, Nonempty (JD c z w)
  jet : ∀ {z w} (D : JD c z w) o, IsJet z o w (D.mo o) ∧ ∀ Ψ, IsJet z o w Ψ → ∀ᶠ j in c.UU, Ψ.ψ j = (D.mo o).ψ j
  sheet : ∀ {z w} (D : JD c z w) o {ι κ : ExponentialSizeIndexSets c.b} (t : Mat c.cov.S κ ι) j,
    S₁ κ z o j * (onM (D.mo o) t j).map (algebraMap K ℂ) = shM o (fun j σ => (t j).map (D.T j σ)) j * S₁ ι z o j
  shM_mul : ∀ o {ι κ μ : ExponentialSizeIndexSets c.b} (t' : ∀ j, c.Gx.ι j → Matrix (μ.ι j) (κ.ι j) (PS n ℂ)) (t : ∀ j, c.Gx.ι j → Matrix (κ.ι j) (ι.ι j) (PS n ℂ)) j, shM (κ := μ) (ι := ι) o (fun j σ => t' j σ * t j σ) j = shM (ι := κ) o t' j * shM o t j
  rd_eq : ∀ (v : Win c.F) z (o : BoxSides c.b (Fin n)) j, rd v z o j = shM (ι := FrameProductIndex v) (κ := FrameProductIndex v) o (fl v z) j * S₁ (FrameProductIndex v) z o j
  val : ∀ z ∈ c.Z, ∀ w (e : BoxSides c.b c.V) o Ψ, IsJet z o w Ψ → Fil e o → ∀ {ι : ExponentialSizeIndexSets c.b} (y y' : c.S.X ((ι.mul c.β).mul e.ix)), Fam e y → Fam e y' →
    ∃ x x', c.bk.Val Ψ y x ∧ c.bk.Val Ψ y' x' ∧ dist x x' = dist y y'
  low : ∀ z ∈ c.Z, ∀ w (e : BoxSides c.b c.V) o m Ψ H, IsJet z o w Ψ → Fil e o → Ord o m → Le' (c := c) 3 (m ·) H → Bud c.b H → ∀ {ι : ExponentialSizeIndexSets c.b} (y : c.S.X ((ι.mul c.β).mul e.ix)) x,
    c.bk.Val Ψ y x → y ∈ c.g.K.K H _ → x ∈ c.g.K.K H _
  rep : ∀ z ∈ c.Z, ∀ w (e : BoxSides c.b c.V) o Ψ, IsJet z o w Ψ → Fil e o → ∀ {ι κ : ExponentialSizeIndexSets c.b} (t : Mat c.cov.S κ ι) θ, Rep e t θ → c.S.AsymptoticMatrixCondition (onM Ψ t) ∧ ∀ y x, c.bk.Val Ψ y x →
    c.bk.Val (e := e) Ψ (c.S.op (ι := (ι.mul c.β).mul e.ix) (κ := (κ.mul c.β).mul e.ix) (fun j => truncatedMulMatrix _ _ (θ j)) y) (c.S.op (onM Ψ t) x) ∧
      c.bk.Val Ψ (mv e t y) (c.S.op (onM Ψ t) x)
  cst : ∀ e {ι κ ν : ExponentialSizeIndexSets c.b} (Ψ : c.cov.CoverModuleFamily ν) (t : Mat (fun _ => K) κ ι) y, c.cov.Good e → c.S.AsymptoticMatrixCondition t → (Fam e (o₂ c.S e t y) ↔ Fam e y) ∧
    ∀ x, c.bk.Val Ψ y x → c.bk.Val Ψ (o₂ c.S e t y) (o₁ c.S ν t x)
  tame : ∀ v, c.WindowInRange v → ∀ z ∈ c.Z, ∀ o m et, Ord o m → Le' (c := c) 3 (m ·) et → Le' (c := c) 1 (c.wt (Rc.pw v 1) ·) et → Bud c.b et →
    (∀ ι, IsInvertibleWithSmallEntries et (S₁ ι z o)) ∧ IsInvertibleWithSmallEntries et (shM (ι := FrameProductIndex v) (κ := FrameProductIndex v) o (fl v z)) ∧ IsInvertibleWithSmallEntries et (rd v z o)
  both : ∀ v, c.WindowInRange v → ∀ h : c.IntegralMapPair, IntegralMapPairCondition h → c.S.AsymptoticMatrixCondition (Cx.both v K h) ∧ (∀ et r (_ : ScalePairCondition (c := c) et r) (ν : ExponentialSizeIndexSets c.b), Le' (c := c) 3 (c.wt (Rc.pw v 1) ·) et → Le' (c := c) 1 (c.b.H₀ · ^ 2) et →
    Tame (ι := (FrameProductIndex v).mul ν) (κ := (FrameProductIndex v).mul ν) et fun j => both v ℂ h j ⊗ₖ (1 : Matrix (ν.ι j) (ν.ι j) ℂ)) ∧ (Cen h → ∀ z (o : BoxSides c.b (Fin n)), ∀ᶠ j in c.UU,
      Commute (rd v z o j) (both v ℂ h j ⊗ₖ (1 : Matrix ((c.Gx.mul o.ix).ι j) _ ℂ)))
  at' : ∀ v, c.WindowInRange v → ∀ e s M, Thin v e s → Le' (c := c) 0 (M ·) (c.Q · ^ c.lam) → ∀ α : At (c := c) s M, Fil e α.o ∧ Ord α.o α.m ∧ IsInvertibleWithSmallEntries α.et (rd v α.z α.o) ∧
    (∀ (y : c.S.X (c.SideAuxiliaryType (P v) e)) x, c.bk.Val α.Ψ y x → α.see y = α.E.act (rd v α.z α.o) (α.E.red x)) ∧
    ∀ (t : Mat c.cov.S (FrameProductIndex v) (FrameProductIndex v)) (t' : ComplexMatrixFamily ((FrameProductIndex v).mul (c.Gx.mul α.o.ix)) ((FrameProductIndex v).mul (c.Gx.mul α.o.ix))), (∃ θ, Rep e t θ) → Tame α.et t' →
      (∀ᶠ j in c.UU, ∃ r : K, r ≠ 0 ∧ t' j * rd v α.z α.o j = (r : ℂ) • rd v α.z α.o j * (onM α.Ψ t j).map (algebraMap K ℂ)) →
      ∀ y, Fam e y → Fam e (mv e t y) ∧ α.see (mv e t y) = α.E.act t' (α.see y)
end Cx
def JetProperty : Prop := All fun c => c.Jets

end TranscendenceDegreeOne.E
