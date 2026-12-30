import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.CrystallineLiftsIrreducible
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TiltNorm
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille
section
variable {p : ℕ} [Fact p.Prime] {f : ℕ} [NeZero f] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {N n : ℕ}
structure Per (d : Γ p → ZMod f) (ε : ZMod f → AinfWithCoefficients p A) : Prop where
  add : ∀ a b, d (a * b) = d a + d b
  idem : CompleteOrthogonalIdempotents ε
  phi : ∀ a, (mφ p A).R (ε a) = ε (a + 1)
  gal : ∀ g a, (mσ A g).R (ε a) = ε (a + d g)
def GrW {B : Type} [CommRing B] (d : Γ p → ZMod f) (gr : Fin N → ZMod f) (W : Γ p → GL (Fin N) B) : Prop :=
  ∀ g i j, gr i ≠ gr j + d g → (W g).val i j = 0
def GrX {B : Type} [CommRing B] (γ : Fin N → ZMod f) (X : GL (Fin N) B) : Prop := ∀ i j, γ i ≠ γ j + 1 → X.val i j = 0
def GrY (ε : ZMod f → AinfWithCoefficients p A) (gr γ : Fin N → ZMod f) (Y : Matrix (Fin N) (Fin N) (AinfWithCoefficients p A)) : Prop :=
  ∀ i j, ε (gr i + γ j) * Y i j = Y i j
structure IsGradedFontaineLaffaille (h : ℕ) (d : Γ p → ZMod f) (ε : ZMod f → AinfWithCoefficients p A) (gr γ : Fin N → ZMod f) (X : GL (Fin N) A)
    (μ : Fin N → ℕ) (W : Γ p → GL (Fin N) A) (Y : Matrix (Fin N) (Fin N) (AinfWithCoefficients p A)) : Prop where
  per : Per d ε
  fl : IsFontaineLaffaille h X μ W Y
  x : GrX γ X
  w : GrW d gr W
  y : GrY ε gr γ Y
def Blk {B : Type} [CommRing B] (d : Γ p → ZMod f) (b : Fin n → Fin N) (W : Γ p → GL (Fin N) B)
    (σ : Γ p → GL (Fin n) B) : Prop := ∀ g, d g = 0 → (σ g).val = (W g).val.submatrix b b
def Enu (gr : Fin N → ZMod f) (b : Fin n → Fin N) : Prop := Function.Injective b ∧ ∀ i, gr i = 0 ↔ i ∈ Set.range b
abbrev rd (E : PadicCoeffField p) : OE E →ₐ[ℤ_[p]] OE E ⧸ maximalIdeal (OE E) := Ideal.Quotient.mkₐ ℤ_[p] (maximalIdeal (OE E))
def One {E : PadicCoeffField p} (M : GL (Fin N) (OE E)) : Prop := ∀ i j, (M.val - 1) i j ∈ maximalIdeal (OE E)
end
variable (p : ℕ) [Fact p.Prime]
def UnramifiedPeriods : Prop := (∀ H : Subgroup (Γ p), IsOpen (H : Set (Γ p)) → (∀ g, Deg g 0 0 → g ∈ H) →
    ∃ (f : ℕ) (_ : NeZero f) (d : Γ p → ZMod f) (E : PadicCoeffField p) (ε : ZMod f → AinfWithCoefficients p (OE E)), FiniteDimensional ℚ_[p] E ∧
      Per d ε ∧ Function.Surjective d ∧ ∀ g, g ∈ H ↔ d g = 0) ∧
  ∀ (f : ℕ) [NeZero f] (A A' : Type) [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A'] (x : A →ₐ[ℤ_[p]] A')
    (d : Γ p → ZMod f) (ε : ZMod f → AinfWithCoefficients p A), Per d ε → Per d fun a => (mx x).R (ε a)
def FontaineLaffailleFullyFaithful₂ : Prop := ∀ (n n' h : ℕ) (E : PadicCoeffField p) (X : GL (Fin n) (OE E)) (X' : GL (Fin n') (OE E)) μ μ' ρ ρ' Y Y'
  (c : Matrix (Fin n) (Fin n') (OE E)), FiniteDimensional ℚ_[p] E → 4 * h + 7 ≤ p → IsFontaineLaffaille (p := p) h X μ ρ Y →
  IsFontaineLaffaille (p := p) h X' μ' ρ' Y' → (∀ g, (ρ g).val * c = c * (ρ' g).val) →
  ∃ (U : Matrix (Fin n) (Fin n') (OE E)) (W : Matrix (Fin n) (Fin n') (AinfWithCoefficients p (OE E))), Fil μ μ' U ∧
    U * X'.val = X.val * weightScaledMatrix p μ μ' U ∧ 
    c.map (aR p (OE E)) * Y' = Y * (U.map (aR p (OE E)) + iR p (OE E) (mu p) ^ (p - 1) • W)
def GradedDataPushAndLift : Prop := ∀ (f N h : ℕ) [NeZero f] (A A' : Type) [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A']
  (x : A →ₐ[ℤ_[p]] A') (d : Γ p → ZMod f) (ε : ZMod f → AinfWithCoefficients p A) (gr γ : Fin N → ZMod f) (X : GL (Fin N) A) μ,
  IsFiniteLocalPadicAlgebra p A → h + 2 ≤ p →
  (∀ W Y, IsGradedFontaineLaffaille h d ε gr γ X μ W Y → IsGradedFontaineLaffaille h d (fun a => (mx x).R (ε a)) gr γ (GeneralLinearGroup.map x.toRingHom X) μ
    (BreuilKisin.psh x.toRingHom W) (Y.map (mx x).R)) ∧
  (Function.Surjective x → Nontrivial A' → Per d ε → GrX γ X → ∀ W' Y',
    IsGradedFontaineLaffaille h d (fun a => (mx x).R (ε a)) gr γ (GeneralLinearGroup.map x.toRingHom X) μ W' Y' →
    ∃ W Y, IsGradedFontaineLaffaille h d ε gr γ X μ W Y ∧ BreuilKisin.psh x.toRingHom W = W' ∧ Y.map (mx x).R = Y')
def GradedRepHasGradedData : Prop := ∀ (f N h : ℕ) [NeZero f] (E : PadicCoeffField p) (d : Γ p → ZMod f) (ε : ZMod f → AinfWithCoefficients p (OE E)) (gr : Fin N → ZMod f)
  (X : GL (Fin N) (OE E)) μ W Y, FiniteDimensional ℚ_[p] E → 4 * h + 7 ≤ p → Per d ε → IsFontaineLaffaille h X μ W Y → GrW d gr W →
  ∃ γ X' μ' Y', IsGradedFontaineLaffaille h d ε gr γ X' μ' W Y'
def GradedBasisReduction : Prop := ∀ (f N h : ℕ) [NeZero f] (E : PadicCoeffField p) (d : Γ p → ZMod f) (ε : ZMod f → AinfWithCoefficients p (OE E))
  (gr γ γ' : Fin N → ZMod f) (X₀ X : GL (Fin N) (OE E)) μ μ' W₀ Y₀ W Y, FiniteDimensional ℚ_[p] E → 4 * h + 7 ≤ p →
  IsGradedFontaineLaffaille h d ε gr γ X₀ μ W₀ Y₀ → IsGradedFontaineLaffaille h d ε gr γ' X μ' W Y → BreuilKisin.psh (rd E).toRingHom W = BreuilKisin.psh (rd E).toRingHom W₀ →
  ∃ X' : GL (Fin N) (OE E), GrX γ X' ∧ (∀ i j, X'.val i j - X₀.val i j ∈ maximalIdeal (OE E)) ∧
    ∀ ρs Ys, IsFontaineLaffaille (p := p) h X' μ ρs Ys → BreuilKisin.psh (rd E).toRingHom ρs = BreuilKisin.psh (rd E).toRingHom W₀ →
      Ys.map (mx (rd E)).R = Y₀.map (mx (rd E)).R → ∃ c : GL (Fin N) (OE E), One c ∧ ∀ g, ρs g * c = c * W g
def GradedInductionStatement : Prop := ∀ (f n : ℕ) [NeZero f] (d : Γ p → ZMod f) (H : Subgroup (Γ p)), (∀ a b, d (a * b) = d a + d b) →
  Function.Surjective d → (∀ g, g ∈ H ↔ d g = 0) → IsOpen (H : Set (Γ p)) →
  ∃ (N : ℕ) (gr : Fin N → ZMod f) (b : Fin n → Fin N), Enu gr b ∧
    (∀ (E : PadicCoeffField p) (σ : Γ p → GL (Fin n) (OE E)) (h : ℕ) (ε : ZMod f → AinfWithCoefficients p (OE E)), FiniteDimensional ℚ_[p] E → Per d ε →
      IsRepL H (toL σ) → BreuilKisin.IsCrystallineWithBasis H σ h → ∃ W : Γ p → GL (Fin N) (OE E), GrW d gr W ∧ Blk d b W σ ∧
        IsRepL ⊤ (toL W) ∧ BreuilKisin.IsCrystallineWithBasis ⊤ W h ∧ ∀ (σ' : Γ p → GL (Fin n) (OE E)), IsRepL H (toL σ') → BreuilKisin.IsCrystallineWithBasis H σ' h →
          (∀ g ∈ H, BreuilKisin.psh (rd E).toRingHom σ' g = BreuilKisin.psh (rd E).toRingHom σ g) →
          ∃ W' : Γ p → GL (Fin N) (OE E), GrW d gr W' ∧ Blk d b W' σ' ∧ IsRepL ⊤ (toL W') ∧ BreuilKisin.IsCrystallineWithBasis ⊤ W' h ∧
            BreuilKisin.psh (rd E).toRingHom W' = BreuilKisin.psh (rd E).toRingHom W) ∧
    ∀ (E : PadicCoeffField p) (W : Γ p → GL (Fin N) (OE E)) (σ : Γ p → GL (Fin n) (OE E)) (h : ℕ) X μ Y, FiniteDimensional ℚ_[p] E →
      h + 2 ≤ p → IsFontaineLaffaille h X μ W Y → GrW d gr W → Blk d b W σ → IsRepL H (toL σ) ∧ BreuilKisin.IsCrystallineWithBasis H σ h
attribute [local instance] BreuilKisin.PointClosedness.padicIntAlgebra₂
def GradedPowerSeriesFamily : Prop := ∀ (f N h : ℕ) [NeZero f] (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (d : Γ p → ZMod f)
  (ε : ZMod f → AinfWithCoefficients p (OE E)) (gr γ : Fin N → ZMod f) (X₀ : GL (Fin N) (OE E)) μ W₀ Y₀, h + 2 ≤ p →
  IsGradedFontaineLaffaille h d ε gr γ X₀ μ W₀ Y₀ → ∃ 𝒲 : Γ p → GL (Fin N) (FontaineLaffailleLifts.MatrixPowerSeriesRing E N).R, BreuilKisin.Hom ⊤ 𝒲 ∧ GrW d gr 𝒲 ∧
    (∀ M : ℕ, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, ∀ i j,
      ((𝒲 g).val - 1) i j ∈ maximalIdeal (FontaineLaffailleLifts.MatrixPowerSeriesRing E N).R ^ M) ∧
    (∀ g i j, (𝒲 g).val i j - BreuilKisin.PointClosedness.oR (FontaineLaffailleLifts.MatrixPowerSeriesRing E N) ((W₀ g).val i j) ∈ maximalIdeal (FontaineLaffailleLifts.MatrixPowerSeriesRing E N).R) ∧
    ∀ (E' : PadicCoeffField p) (le : E ≤ E') (w : (FontaineLaffailleLifts.MatrixPowerSeriesRing E N).R →ₐ[ℤ_[p]] OE E'), FiniteDimensional ℚ_[p] E' →
      (∀ a, w (BreuilKisin.PointClosedness.oR (FontaineLaffailleLifts.MatrixPowerSeriesRing E N) a) = inc le a) → (∀ s ∈ maximalIdeal (FontaineLaffailleLifts.MatrixPowerSeriesRing E N).R, w s ∈ maximalIdeal (OE E')) →
      ∃ (X : GL (Fin N) (OE E')) (ρs : Γ p → GL (Fin N) (OE E')) (Ys : _) (e : GL (Fin N) (OE E')),
        (∀ i j, X.val i j = inc le (X₀.val i j) + if γ i = γ j + 1 then w (MvPowerSeries.X (i, j)) else 0) ∧
        IsFontaineLaffaille (p := p) h X μ ρs Ys ∧ BreuilKisin.psh (rd E').toRingHom ρs = BreuilKisin.psh (rd E').toRingHom (BreuilKisin.psh (inc le).toRingHom W₀) ∧
        Ys.map (mx (rd E')).R = (Y₀.map (mx (inc le)).R).map (mx (rd E')).R ∧ One e ∧
        ∀ g, BreuilKisin.psh w.toRingHom 𝒲 g = e * ρs g * e⁻¹
omit [Fact p.Prime] in
def FontaineLaffailleIrreducibleUnramified : Prop := ∀ (n h l : ℕ) [Fact l.Prime] (E : LocalLiftingRing.Cf l) (k : Fld) (P : Ideal Zb) (ρb : Rep n (kl l)) (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E)
  (ρ : Rep n R.R) (Z : Set (PolarisedDeformation.Pt R)), 4 * h + 7 ≤ l → LocalLiftingRing.At l k P → Ine P ≤ Gal k → FiniteDimensional ℚ_[l] E →
  LocalLiftingRing.IsUniv E (loc k P) ρb R ρ →
  Z = {y : PolarisedDeformation.Pt R | ∃ σ, LocalLiftingRing.IsPt (loc k P) ρ (y : R.R →+* Ql l) σ ∧ Box n h k P σ} → Z.Nonempty → PolarisedDeformation.IsGeometricallyIrreducibleSet R Z
def FontaineLaffailleUnramImplication : Prop := (∀ (p : ℕ) [Fact p.Prime], UnramifiedPeriods p ∧ GradedDataPushAndLift p ∧ GradedRepHasGradedData p ∧ GradedBasisReduction p ∧ GradedInductionStatement p ∧ GradedPowerSeriesFamily p) → FontaineLaffailleIrreducibleUnramified
end TotallyRealModularity.FontaineLaffaille
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations PadicHodge.Z BreuilKisin.GaloisInvariantsOfPeriods
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.e
variable {p : ℕ} [Fact p.Prime] {f : ℕ} [NeZero f] {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A']
  [Algebra ℤ_[p] A'] {N h : ℕ}
theorem per_map (x : A →ₐ[ℤ_[p]] A') {d : Γ p → ZMod f} {ε : ZMod f → AinfWithCoefficients p A} (H : Per d ε) :
    Per d fun a => (mx x).R (ε a) :=
  ⟨H.add, H.idem.map (mx x).R, fun a => by rw [← H.phi a, mx_R_comm_frobenius], fun g a => by rw [← H.gal g a, mx_R_comm_galois]⟩
theorem e_mul {d : Γ p → ZMod f} {ε : ZMod f → AinfWithCoefficients p A} (H : Per d ε) (a b : ZMod f) :
    ε a * ε b = if a = b then ε a else 0 := by
  split_ifs with e
  · rw [← e]; exact H.idem.idem a
  · exact H.idem.ortho e
theorem grW [Module.Finite ℤ_[p] A] (hh : h + 2 ≤ p) {d : Γ p → ZMod f} {ε : ZMod f → AinfWithCoefficients p A} (H : Per d ε)
    {gr γ : Fin N → ZMod f} {X : GL (Fin N) A} {μ : Fin N → ℕ} {ρ : Γ p → GL (Fin N) A}
    {Y : Matrix (Fin N) (Fin N) (AinfWithCoefficients p A)} (F : IsFontaineLaffaille h X μ ρ Y) (G : GrY ε gr γ Y) : GrW d gr ρ := by
  intro g i₀ j₀ hne
  obtain ⟨m, hm⟩ : ∃ m, m = gr i₀ - gr j₀ - d g := ⟨_, rfl⟩
  have m0 : m ≠ 0 := fun e => hne (by rw [e] at hm; linear_combination -hm)
  let M : Matrix (Fin N) (Fin N) A := Matrix.of fun i k => if gr i = gr k + d g + m then (ρ g).val i k else 0
  obtain ⟨W, hW⟩ := F.gal g
  obtain ⟨V, hV⟩ := HasScaledRightInverse.gm (p := p) (A := A) (h := h) F.inv g
  have key : M.map (aR p A) * Y.map (gR A g) = μR p A ^ (h + 1) •
      (μR p A ^ (p - 2 - h) • Matrix.of fun i j => ε (gr i + γ j - m) * (Y * W) i j) := by
    ext i j
    have e := congrFun (congrFun hW i) j
    have e' := congrArg (ε (gr i + γ j - m) * ·) e
    simp only [Matrix.mul_one, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      mul_add] at e'
    have s0 : ε (gr i + γ j - m) * Y i j = 0 := by
      rw [← G i j, ← mul_assoc, e_mul H, if_neg (fun e => m0 (by linear_combination -e)), zero_mul]
    rw [s0, zero_add] at e'
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← mul_assoc, ← pow_add,
      show h + 1 + (p - 2 - h) = p - 1 by omega]
    rw [show μR p A ^ (p - 1) * ε (gr i + γ j - m) * (Y * W) i j =
      ε (gr i + γ j - m) * (μR p A ^ (p - 1) * (Y * W) i j) by ring, ← e', Matrix.mul_apply, Matrix.mul_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hy : (gR A g) (Y k j) = ε (gr k + γ j + d g) * (gR A g) (Y k j) := by
      conv_lhs => rw [← G k j, map_mul, H.gal]
    simp only [Matrix.map_apply, M, Matrix.of_apply]
    by_cases c : gr i = gr k + d g + m
    · rw [if_pos c, show gr i + γ j - m = gr k + γ j + d g by rw [c]; ring]
      conv_rhs => rw [hy]
      rw [mul_left_comm, ← mul_assoc (ε _) (ε _), (H.idem.idem _ : _ * _ = _), ← hy]
    · rw [if_neg c, map_zero, zero_mul]
      rw [hy, mul_left_comm, ← mul_assoc (ε _) (ε _), e_mul H, if_neg (fun e => c (by linear_combination e)),
        zero_mul, mul_zero]
  have := FontaineLaffailleLifts.zero_of_dvd' (a := aR p A) (m := μR p A) (by simpa using mu_pow_mem_nonZeroDivisors (p := p) (A := A) 1)
    (fun x ⟨y, hy⟩ => eq_zero_of_aR_eq_mu_mul x y hy) hV key
  have e2 := congrFun (congrFun this i₀) j₀
  simpa [M, hm] using e2
theorem graded_idempotent_mul {d : Γ p → ZMod f} {ε : ZMod f → AinfWithCoefficients p A} (H : Per d ε) {gr γ : Fin N → ZMod f}
    (Y : Matrix (Fin N) (Fin N) (AinfWithCoefficients p A)) : GrY ε gr γ (Matrix.of fun i j => ε (gr i + γ j) * Y i j) := fun i j => by
  simp only [Matrix.of_apply, ← mul_assoc, H.idem.idem _ |>.eq]
theorem phi_gr {d : Γ p → ZMod f} {ε : ZMod f → AinfWithCoefficients p A} (H : Per d ε) {gr γ : Fin N → ZMod f} {X : GL (Fin N) A}
    {μ : Fin N → ℕ} (hX : GrX γ X) {Y : Matrix (Fin N) (Fin N) (AinfWithCoefficients p A)} (e : Y.map (fR p A) = Y * WachFrobeniusMatrix X μ) :
    (Matrix.of fun i j => ε (gr i + γ j) * Y i j).map (fR p A) =
      (Matrix.of fun i j => ε (gr i + γ j) * Y i j) * WachFrobeniusMatrix X μ := by
  ext i j
  have e1 := congrFun (congrFun e i) j
  simp only [Matrix.map_apply, Matrix.of_apply, map_mul, Matrix.mul_apply] at e1 ⊢
  erw [H.phi, e1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases c : γ k = γ j + 1
  · rw [c, mul_assoc, add_assoc]
  · have : WachFrobeniusMatrix (p := p) X μ k j = 0 := by
      simp [WachFrobeniusMatrix, Matrix.mul_diagonal, hX k j c]
    rw [this, mul_zero, mul_zero, mul_zero]
theorem gr1 (hF : T.FontaineLaffailleExistence p) : ∀ (N h : ℕ) (A A' : Type) [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A']
  (x : A →ₐ[ℤ_[p]] A') (d : Γ p → ZMod f) (ε : ZMod f → AinfWithCoefficients p A) (gr γ : Fin N → ZMod f) (X : GL (Fin N) A) (μ : _),
  IsFiniteLocalPadicAlgebra p A → h + 2 ≤ p →
  (∀ W Y, IsGradedFontaineLaffaille h d ε gr γ X μ W Y → IsGradedFontaineLaffaille h d (fun a => (mx x).R (ε a)) gr γ (GeneralLinearGroup.map x.toRingHom X) μ
    (BreuilKisin.psh x.toRingHom W) (Y.map (mx x).R)) ∧
  (Function.Surjective x → Nontrivial A' → Per d ε → GrX γ X → ∀ W' Y',
    IsGradedFontaineLaffaille h d (fun a => (mx x).R (ε a)) gr γ (GeneralLinearGroup.map x.toRingHom X) μ W' Y' →
    ∃ W Y, IsGradedFontaineLaffaille h d ε gr γ X μ W Y ∧ BreuilKisin.psh x.toRingHom W = W' ∧ Y.map (mx x).R = Y') := by
  intro N h A A' _ _ _ _ x d ε gr γ X μ hA hh
  refine ⟨fun W Y G => ⟨per_map x G.per, IsFontaineLaffaille.map x G.fl, fun i j c => ?_, fun g i j c => ?_, fun i j => ?_⟩, ?_⟩
  · simp [G.x i j c]
  · simp [BreuilKisin.psh, G.w g i j c]
  · simp only [Matrix.map_apply]
    rw [← map_mul, G.y i j]
  intro hx _ hP hX W' Y' G
  have := hA.1
  have := hA.2
  have := fin_of (p := p) x hx
  obtain ⟨-, -, h3⟩ := hF N h A X μ hA hh G.fl.le
  obtain ⟨ρ, Y0, H, e1, e2⟩ := (h3 A' x).2 hx ‹_› W' Y' G.fl
  obtain ⟨c, hc⟩ := quot (n := N) H.inv H.phi (phi_gr (gr := gr) hP hX H.phi)
  have hY : (Matrix.of fun i j => ε (gr i + γ j) * Y0 i j).map (mx x).R = Y' := by
    ext i j
    have := G.y i j
    rw [← e2] at this ⊢
    simpa using this
  have c1 : c.map x = 1 := by
    refine a_cancel G.fl.inv ?_
    have := congrArg (·.map (mx x).R) hc
    have t : (c.map (aR p A)).map (mx x).R = (c.map x).map (aR p A') := Matrix.ext fun _ _ => Mor.morphism_map_coeff (mx x) _
    simp only [Matrix.map_mul, hY, e2, t] at this
    rw [matrix_one_map_ringHom, Matrix.one_mul]
    exact this
  have cu : IsUnit c := by
    have := IsLocalHom.of_surjective x.toRingHom hx
    rw [Matrix.isUnit_iff_isUnit_det, ← isUnit_map_iff x.toRingHom, RingHom.map_det]
    have : x.toRingHom.mapMatrix c = 1 := c1
    rw [this, Matrix.det_one]; exact isUnit_one
  obtain ⟨u, rfl⟩ := cu
  have F := IsFontaineLaffaille.conj H u
  rw [hc] at F
  have u1 : GeneralLinearGroup.map x.toRingHom u = 1 := Units.ext c1
  exact ⟨_, _, ⟨hP, F, hX, grW hh hP F (graded_idempotent_mul hP Y0), graded_idempotent_mul hP Y0⟩, funext fun g => by
    rw [← e1]; simp only [BreuilKisin.psh, map_mul, map_inv]; rw [u1]; simp, hY⟩
end TotallyRealModularity.FontaineLaffaille.e
end
end
section
open Polynomial Finset
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.e
section
variable {R : Type} [CommRing R] {n : ℕ}
def Eigenprojector (n : ℕ) (c t w : R) : R := c * ∑ k ∈ range n, (w ^ (n - 1) * t) ^ k
theorem s_geom {s : R} (hs : s ^ n = 1) : s * ∑ k ∈ range n, s ^ k = ∑ k ∈ range n, s ^ k := by
  have := geom_sum_mul s n
  rw [hs, sub_self] at this
  linear_combination this
theorem w_inv {w : R} (hn : 0 < n) (hw : w ^ n = 1) : w * w ^ (n - 1) = 1 := by
  rw [← pow_succ', Nat.sub_add_cancel hn, hw]
theorem pow_act {s v y : R} (h : s * y = v * y) (k : ℕ) : s ^ k * y = v ^ k * y := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc s ^ (k + 1) * y = s ^ k * (s * y) := by ring
      _ = v * (s ^ k * y) := by rw [h]; ring
      _ = v ^ (k + 1) * y := by rw [ih]; ring
variable {c t w w' y v : R}
theorem mul_eigenprojector (hn : 0 < n) (ht : t ^ n = 1) (hw : w ^ n = 1) : t * Eigenprojector n c t w = w * Eigenprojector n c t w := by
  have hs : (w ^ (n - 1) * t) ^ n = 1 := by
    rw [mul_pow, ht, mul_one, ← pow_mul, mul_comm, pow_mul, hw, one_pow]
  have := s_geom hs
  have e : w * (w ^ (n - 1) * t) = t := by rw [← mul_assoc, w_inv hn hw, one_mul]
  simp only [Eigenprojector]
  generalize ∑ k ∈ range n, (w ^ (n - 1) * t) ^ k = S at this ⊢
  linear_combination (w * c) * this - (c * S) * e
theorem eigenprojector_mul (h : t * y = v * y) : Eigenprojector n c t w * y = c * (∑ k ∈ range n, (w ^ (n - 1) * v) ^ k) * y := by
  have h' : (w ^ (n - 1) * t) * y = (w ^ (n - 1) * v) * y := by rw [mul_assoc, h, mul_assoc]
  simp only [Eigenprojector, mul_assoc, sum_mul]
  congr 1
  exact sum_congr rfl fun k _ => pow_act h' k
theorem eigenprojector_idempotent (hn : 0 < n) (hc : c * n = 1) (ht : t ^ n = 1) (hw : w ^ n = 1) :
    Eigenprojector n c t w * Eigenprojector n c t w = Eigenprojector n c t w := by
  rw [eigenprojector_mul (mul_eigenprojector hn ht hw), mul_comm _ w, w_inv hn hw]
  simp [hc]
theorem Pj_mul_Pj_eq_zero (hn : 0 < n) (ht : t ^ n = 1) (hw' : w' ^ n = 1) (h0 : ∑ k ∈ range n, (w ^ (n - 1) * w') ^ k = 0) :
    Eigenprojector n c t w * Eigenprojector n c t w' = 0 := by
  rw [eigenprojector_mul (mul_eigenprojector hn ht hw'), h0]; simp
theorem sum_Pj_eq_one {ω : R} (hn : 0 < n) (hc : c * n = 1)
    (h0 : ∀ k, 0 < k → k < n → ∑ i ∈ range n, (ω ^ ((n - 1) * k)) ^ i = 0) :
    ∑ i ∈ range n, Eigenprojector n c t (ω ^ i) = 1 := by
  simp only [Eigenprojector, ← mul_sum]
  rw [sum_comm]
  simp only [mul_pow, ← sum_mul]
  have : ∀ k ∈ range n, (∑ i ∈ range n, ((ω ^ i) ^ (n - 1)) ^ k) * t ^ k = if k = 0 then (n : R) else 0 := by
    intro k hk
    split_ifs with e
    · simp [e]
    · have := h0 k (Nat.pos_of_ne_zero e) (mem_range.1 hk)
      rw [show ∑ i ∈ range n, ((ω ^ i) ^ (n - 1)) ^ k = ∑ i ∈ range n, (ω ^ ((n - 1) * k)) ^ i from
        sum_congr rfl fun i _ => by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring, this, zero_mul]
  rw [sum_congr rfl this, sum_ite_eq' (range n) 0, if_pos (mem_range.2 hn), hc]
theorem gs {s : R} {P m : ℕ} (hn : 0 < n) (hc : c * n = 1) (hs : s ^ n = 1) (hP : (P * m) % n = 1 % n) :
    ∑ k ∈ range n, (s ^ P) ^ k = ∑ k ∈ range n, s ^ k := by
  obtain ⟨a, ha⟩ : ∃ a, a = ∑ k ∈ range n, s ^ k := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ∑ k ∈ range n, (s ^ P) ^ k := ⟨_, rfl⟩
  have u1 : (s ^ P) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hs, one_pow]
  have sa : s * a = 1 * a := by rw [one_mul, ha]; exact s_geom hs
  have ub : s ^ P * b = 1 * b := by rw [one_mul, hb]; exact s_geom u1
  have sb : s * b = 1 * b := by
    have := pow_act ub m
    rwa [← pow_mul, pow_eq_pow_mod _ hs, hP, ← pow_eq_pow_mod _ hs, pow_one, one_pow] at this
  have e1 : a * b = n * b := by
    rw [ha, sum_mul, sum_congr rfl fun k _ => pow_act sb k]; simp
  have e2 : b * a = n * a := by
    have ua : s ^ P * a = 1 * a := by simpa using pow_act sa P
    rw [hb, sum_mul, sum_congr rfl fun k _ => pow_act ua k]; simp
  have : (n : R) * a = n * b := by rw [← e1, ← e2, mul_comm]
  rw [← ha, ← hb]
  calc b = c * n * b := by rw [hc, one_mul]
    _ = c * (n * a) := by rw [this]; ring
    _ = a := by rw [← mul_assoc, hc, one_mul]
theorem map_eigenprojector (T : R →+* R) {P m : ℕ} (hn : 0 < n) (hc : c * n = 1) (ht : t ^ n = 1) (hw' : w' ^ n = 1)
    (hP : (P * m) % n = 1 % n) (hT : T t = t ^ P) (hT' : T (w' ^ P) = w' ^ P) :
    T (Eigenprojector n c t (w' ^ P)) = Eigenprojector n c t w' := by
  have tc : T c = c := by
    have : T c * n = 1 := by simpa using congrArg T hc
    calc T c = T c * (c * n) := by rw [hc, mul_one]
      _ = c * (T c * n) := by ring
      _ = c := by rw [this, mul_one]
  have hs : (w' ^ (n - 1) * t) ^ n = 1 := by
    rw [mul_pow, ht, mul_one, ← pow_mul, mul_comm, pow_mul, hw', one_pow]
  simp only [Eigenprojector, map_mul, map_sum, map_pow, tc]
  simp only [← map_pow, hT', hT]
  simp only [← pow_mul]
  rw [← gs hn hc hs hP]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  simp only [mul_pow, ← pow_mul]
  congr 2
  ring_nf
theorem eval_act {S : Type} [CommRing S] (ι : S →+* R) (F : S[X]) (h : t * y = v * y) :
    F.eval₂ ι t * y = F.eval₂ ι v * y := by
  simp only [eval₂_eq_sum_range, sum_mul, mul_assoc, pow_act h]
end
theorem unit_or {S A : Type} [CommRing S] [CommRing A] [IsDomain A] (ι : S →+* A) {F G : S[X]} {n : ℕ} {c x : A}
    (hn : 0 < n) (h : F * G = X ^ n - 1) (hc : c * n = 1) (hx : x ^ n = 1) :
    F.eval₂ ι x = 0 ∨ IsUnit (F.eval₂ ι x) := by
  by_cases e : F.eval₂ ι x = 0
  · exact .inl e
  refine .inr ?_
  have h1 := congrArg (eval₂ ι x) h
  simp only [eval₂_mul, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one, hx, sub_self, mul_eq_zero, e, false_or] at h1
  have h2 := congrArg (eval₂ ι x) (congrArg derivative h)
  simp only [derivative_mul, derivative_sub, derivative_X_pow, derivative_one, eval₂_add, eval₂_mul, h1, mul_zero,
    zero_add, eval₂_mul, eval₂_pow, eval₂_X, sub_zero, eval₂_C] at h2
  refine IsUnit.of_mul_eq_one (eval₂ ι x (derivative G) * c * x) ?_
  simp only [map_natCast] at h2
  have : x ^ (n - 1) * x = 1 := by rw [← pow_succ, Nat.sub_add_cancel hn, hx]
  calc _ = (eval₂ ι x F * eval₂ ι x (derivative G)) * c * x := by ring
    _ = (n * x ^ (n - 1)) * c * x := by rw [h2]
    _ = (c * n) * (x ^ (n - 1) * x) := by ring
    _ = 1 := by rw [hc, this, one_mul]
theorem pow_pow_eq_of_natCast_eq {M : Type} [Monoid M] {p f : ℕ} {u : M} (hu : u ^ p ^ f = u) {x y : ℕ}
    (e : (x : ZMod f) = y) : u ^ p ^ x = u ^ p ^ y := by
  have key : ∀ x k, u ^ p ^ (x + f * k) = u ^ p ^ x := fun x k => by
    induction k with
    | zero => simp
    | succ k ih => rw [show x + f * (k + 1) = (x + f * k) + f by ring, pow_add, mul_comm, pow_mul, hu, ih]
  rcases le_total x y with h | h
  · obtain ⟨k, hk⟩ := (CharP.cast_eq_zero_iff (ZMod f) f (y - x)).1 (by
      rw [Nat.cast_sub h, sub_eq_zero]; exact e.symm)
    rw [show y = x + f * k by omega, key]
  · obtain ⟨k, hk⟩ := (CharP.cast_eq_zero_iff (ZMod f) f (x - y)).1 (by
      rw [Nat.cast_sub h, sub_eq_zero]; exact e)
    rw [show x = y + f * k by omega, key]
end TotallyRealModularity.FontaineLaffaille.e
end
end
section
open Polynomial Finset PadicHodge PadicHodge.Z TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.e
variable {p : ℕ} [Fact p.Prime]
theorem unit_n {f n : ℕ} (hf : 0 < f) (hq : n + 1 = p ^ f) : ∃ c : ℤ_[p], c * n = 1 := by
  by_contra hc
  have h1 : (n : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := fun h => hc (by
    obtain ⟨u, hu⟩ := h
    exact ⟨u⁻¹.val, by rw [← hu]; simp⟩)
  have h2 : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := (IsLocalRing.mem_maximalIdeal _).2 PadicInt.prime_p.not_isUnit
  have h3 : (1 : ℤ_[p]) = (p : ℤ_[p]) ^ f - n := by
    have := congrArg (Nat.cast (R := ℤ_[p])) hq
    push_cast at this
    linear_combination this
  refine (Ideal.ne_top_iff_one _).1 (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).ne_top ?_
  rw [h3]
  exact sub_mem (Ideal.pow_mem_of_mem _ h2 _ hf) h1
theorem gz {A : Type} [CommRing A] [IsDomain A] {n : ℕ} {x : A} (h : x ^ n = 1) (h1 : x ≠ 1) :
    ∑ k ∈ range n, x ^ k = 0 := by
  have := geom_sum_mul x n
  rw [h, sub_self] at this
  exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h1)
variable {f : ℕ} [NeZero f] {A : Type} [CommRing A] [Algebra ℤ_[p] A]
theorem ev0 {z : Fl p} {F : ℤ_[p][X]} (hF : aeval (tm z) F = 0) :
    F.eval₂ ((aR p A).comp (algebraMap ℤ_[p] A)) (iR p A (tm z)) = 0 := by
  have h : ∑ i ∈ range (F.natDegree + 1), algebraMap ℤ_[p] (Ainf p) (F.coeff i) * tm z ^ i = 0 := by
    rw [← eval₂_eq_sum_range]; exact hF
  have := congrArg (iR p A) h
  rw [map_sum, map_zero] at this
  rw [eval₂_eq_sum_range, ← this]
  exact sum_congr rfl fun i _ => by rw [map_mul, map_pow, RingHom.comp_apply, aR_alg]
def GradingIdempotent (p : ℕ) [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] (f n : ℕ) [NeZero f] (c ω : A) (t : AinfWithCoefficients p A)
    (a : ZMod f) : AinfWithCoefficients p A := Eigenprojector n (aR p A c) t (aR p A (ω ^ p ^ (-a).val))
def vv (f n p : ℕ) [NeZero f] (a : ZMod f) : ℕ := p ^ (-a).val % n
theorem frobeniusExponent_injective {n : ℕ} (hq : n + 1 = p ^ f) : Function.Injective (vv f n p) := fun a b e => by
  have hp := (Fact.out : p.Prime)
  have hf : 0 < f := Nat.pos_of_ne_zero (NeZero.ne f)
  by_cases f1 : f = 1
  · subst f1; exact Subsingleton.elim _ _
  have lt : ∀ x, x < f → p ^ x < n := fun x hx => by
    have h2 : 2 ≤ p ^ (f - 1) := (hp.two_le.trans (Nat.le_self_pow (by omega) p))
    have h3 : p ^ (f - 1) * 2 ≤ p ^ f := by
      calc p ^ (f - 1) * 2 ≤ p ^ (f - 1) * p := Nat.mul_le_mul_left _ hp.two_le
        _ = p ^ f := by rw [← pow_succ]; congr 1; omega
    have h4 : p ^ x ≤ p ^ (f - 1) := Nat.pow_le_pow_right hp.pos (by omega)
    omega
  simp only [vv] at e
  rw [Nat.mod_eq_of_lt (lt _ (ZMod.val_lt _)), Nat.mod_eq_of_lt (lt _ (ZMod.val_lt _))] at e
  exact neg_injective (ZMod.val_injective f (Nat.pow_right_injective hp.two_le e))
omit [Fact p.Prime] [NeZero f] [Algebra ℤ_[p] A] in
theorem pow_prime_pow_eq_self_of_pow_eq_one {n : ℕ} (hq : n + 1 = p ^ f) {ω : A} (hω : ω ^ n = 1) : ω ^ p ^ f = ω := by
  rw [← hq, pow_succ, hω, one_mul]
theorem map_Ee_eq_Ee_add {n : ℕ} (hq : n + 1 = p ^ f) (n0 : 0 < n) {c ω : A} {t : AinfWithCoefficients p A} (hcA : c * n = 1) (ht : t ^ n = 1)
    (hω : ω ^ n = 1) (T : AinfWithCoefficients p A →+* AinfWithCoefficients p A) (e : ℕ) (h1 : ∀ x, T (aR p A x) = aR p A x) (h2 : T t = t ^ p ^ e)
    (a : ZMod f) : T (GradingIdempotent p f n c ω t a) = GradingIdempotent p f n c ω t (a + e) := by
  have hf : 0 < f := Nat.pos_of_ne_zero (NeZero.ne f)
  have hcR : aR p A c * n = 1 := by simpa using congrArg (aR p A) hcA
  have : aR p A (ω ^ p ^ (-a).val) = aR p A (ω ^ p ^ (-(a + e)).val) ^ p ^ e := by
    rw [← map_pow]; congr 1; rw [← pow_mul, ← pow_add]
    exact pow_pow_eq_of_natCast_eq (pow_prime_pow_eq_self_of_pow_eq_one hq hω) (by simp)
  simp only [GradingIdempotent]
  rw [this]
  refine map_eigenprojector T (m := p ^ ((f - 1) * e)) n0 hcR ht ?_ ?_ h2 ?_
  · rw [← map_pow, ← pow_mul, mul_comm, pow_mul, hω, one_pow, map_one]
  · have : (n + 1) ^ e ≡ 1 [MOD n] := by simpa using (show n + 1 ≡ 1 [MOD n] by simp [Nat.ModEq]).pow e
    rw [hq, ← pow_mul] at this
    rw [← pow_add, show e + (f - 1) * e = f * e by
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      simp; ring]
    exact this
  · rw [← map_pow, h1]
variable [IsDomain A]
theorem Ee_mul_Ee_eq_zero_of_ne {n : ℕ} (hq : n + 1 = p ^ f) (n0 : 0 < n) {c ω : A} {t : AinfWithCoefficients p A} (ht : t ^ n = 1)
    (hω : IsPrimitiveRoot ω n) {a b : ZMod f} (hab : a ≠ b) : GradingIdempotent p f n c ω t a * GradingIdempotent p f n c ω t b = 0 := by
  have wn : ∀ a : ZMod f, (ω ^ p ^ (-a).val) ^ n = 1 := fun a => by
    rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  refine Pj_mul_Pj_eq_zero n0 ht (by rw [← map_pow, wn, map_one]) ?_
  have : (ω ^ p ^ (-a).val) ^ (n - 1) * ω ^ p ^ (-b).val ≠ 1 := fun e => hab (frobeniusExponent_injective hq (by
    have e2 := congrArg (ω ^ p ^ (-a).val * ·) e
    simp only [← mul_assoc, w_inv n0 (wn a), one_mul, mul_one] at e2
    rw [pow_eq_pow_mod _ hω.pow_eq_one, pow_eq_pow_mod (p ^ (-a).val) hω.pow_eq_one] at e2
    exact (hω.pow_inj (Nat.mod_lt _ n0) (Nat.mod_lt _ n0) e2).symm))
  have e0 := gz (n := n) (by rw [mul_pow, ← pow_mul, mul_comm (n - 1), pow_mul, wn, wn]; simp) this
  simpa using congrArg (aR p A) e0
theorem Pj_eq_zero_of_aeval_ne_zero {n i : ℕ} (n0 : 0 < n) {c ω : A} {z : Fl p} {F G : ℤ_[p][X]} (hcA : c * n = 1) (hz : z ^ n = 1)
    (hω : ω ^ n = 1) (hFG : F * G = X ^ n - 1) (hF : aeval (tm z) F = 0) (nr : aeval (ω ^ i) F ≠ 0) :
    Eigenprojector n (aR p A c) (iR p A (tm z)) (aR p A ω ^ i) = 0 := by
  have ht : iR p A (tm z) ^ n = 1 := by rw [← map_pow, ← tiltTeichmuller_pow, hz]; simp
  have xn : (ω ^ i) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω, one_pow]
  have un := (unit_or (algebraMap ℤ_[p] A) n0 hFG hcA xn).resolve_left nr
  have act := mul_eigenprojector (c := aR p A c) n0 ht (w := aR p A ω ^ i) (by rw [← map_pow, ← map_pow, xn, map_one])
  have e := eval_act ((aR p A).comp (algebraMap ℤ_[p] A)) F act
  rw [ev0 hF, zero_mul, show F.eval₂ ((aR p A).comp (algebraMap ℤ_[p] A)) (aR p A ω ^ i) =
    aR p A (F.eval₂ (algebraMap ℤ_[p] A) (ω ^ i)) by rw [← map_pow, ← hom_eval₂]] at e
  exact (un.map (aR p A)).mul_right_eq_zero.1 e.symm
theorem sum_gradingIdempotent {n : ℕ} (hq : n + 1 = p ^ f) (n0 : 0 < n) {c ω : A} {z : Fl p} {F G : ℤ_[p][X]} (hcA : c * n = 1)
    (hz : z ^ n = 1) (hω : IsPrimitiveRoot ω n) (hFG : F * G = X ^ n - 1) (hF : aeval (tm z) F = 0)
    (hr : ∀ i, aeval (ω ^ i) F = 0 → ∃ e, ω ^ i = ω ^ p ^ e) : ∑ a, GradingIdempotent p f n c ω (iR p A (tm z)) a = 1 := by
  have hcR : aR p A c * n = 1 := by simpa using congrArg (aR p A) hcA
  have h0 : ∀ k, 0 < k → k < n → ∑ i ∈ range n, (aR p A ω ^ ((n - 1) * k)) ^ i = 0 := fun k k0 kn => by
    have x1 : ω ^ ((n - 1) * k) ≠ 1 := fun e => by
      have : ω ^ k = 1 := by
        have h := congrArg (· ^ k) hω.pow_eq_one
        simp only [one_pow, ← pow_mul] at h
        rwa [show n * k = (n - 1) * k + k by
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          simp; ring, pow_add, e, one_mul] at h
      exact absurd (hω.dvd_of_pow_eq_one k this) (Nat.not_dvd_of_pos_of_lt k0 kn)
    have e0 := gz (n := n) (by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]) x1
    simpa using congrArg (aR p A) e0
  have tot := sum_Pj_eq_one (t := iR p A (tm z)) (ω := aR p A ω) n0 hcR h0
  have this : ∀ a : ZMod f, GradingIdempotent p f n c ω (iR p A (tm z)) a = Eigenprojector n (aR p A c) (iR p A (tm z)) (aR p A ω ^ vv f n p a) :=
    fun a => by rw [GradingIdempotent, vv, ← map_pow, ← pow_eq_pow_mod _ hω.pow_eq_one]
  simp only [this]
  rw [← tot, ← sum_image (s := univ) (g := vv f n p)
    (f := fun i => Eigenprojector n (aR p A c) (iR p A (tm z)) (aR p A ω ^ i)) (frobeniusExponent_injective hq).injOn]
  refine sum_subset (fun i hi => ?_) fun i hi hni => ?_
  · obtain ⟨a, -, rfl⟩ := mem_image.1 hi; exact mem_range.2 (Nat.mod_lt _ n0)
  refine Pj_eq_zero_of_aeval_ne_zero n0 hcA hz hω.pow_eq_one hFG hF fun e0 => hni ?_
  obtain ⟨e, he⟩ := hr i e0
  refine mem_image.2 ⟨-(e : ZMod f), mem_univ _, ?_⟩
  have : ω ^ vv f n p (-(e : ZMod f)) = ω ^ i := by
    rw [vv, ← pow_eq_pow_mod _ hω.pow_eq_one, he]; exact pow_pow_eq_of_natCast_eq (pow_prime_pow_eq_self_of_pow_eq_one hq hω.pow_eq_one) (by simp)
  exact hω.pow_inj (Nat.mod_lt _ n0) (mem_range.1 hi) this
theorem per_of {n : ℕ} (hq : n + 1 = p ^ f) (n0 : 0 < n) {d : Γ p → ZMod f} (hadd : ∀ a b, d (a * b) = d a + d b) {ω : A}
    {z : Fl p} {F G : ℤ_[p][X]} (hω : IsPrimitiveRoot ω n) (hz : z ^ n = 1) (hσ : ∀ g, σF g z = z ^ p ^ (d g).val)
    (hFG : F * G = X ^ n - 1) (hF : aeval (tm z) F = 0) (hr : ∀ i, aeval (ω ^ i) F = 0 → ∃ e, ω ^ i = ω ^ p ^ e) :
    ∃ ε : ZMod f → AinfWithCoefficients p A, Per d ε := by
  have hf : 0 < f := Nat.pos_of_ne_zero (NeZero.ne f)
  obtain ⟨c₀, hc₀⟩ := unit_n (p := p) hf hq
  obtain ⟨c, hc⟩ : ∃ c : A, c = algebraMap ℤ_[p] A c₀ := ⟨_, rfl⟩
  have hcA : c * n = 1 := by simpa [hc] using congrArg (algebraMap ℤ_[p] A) hc₀
  have hcR : aR p A c * n = 1 := by simpa using congrArg (aR p A) hcA
  have ht : iR p A (tm z) ^ n = 1 := by rw [← map_pow, ← tiltTeichmuller_pow, hz]; simp
  have hw' : ∀ a : ZMod f, aR p A (ω ^ p ^ (-a).val) ^ n = 1 := fun a => by
    rw [← map_pow, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow, map_one]
  refine ⟨GradingIdempotent p f n c ω (iR p A (tm z)), hadd, ⟨⟨fun a => ?_, fun a b hab => ?_⟩, ?_⟩, fun a => ?_, fun g a => ?_⟩
  · exact eigenprojector_idempotent n0 hcR ht (hw' a)
  · exact Ee_mul_Ee_eq_zero_of_ne hq n0 ht hω hab
  · exact sum_gradingIdempotent hq n0 hcA hz hω hFG hF hr
  · have := map_Ee_eq_Ee_add hq n0 hcA ht hω.pow_eq_one (mφ p A).R 1 (fun x => fR_a x) (by
      rw [pow_one, ← map_pow, ← tiltTeichmuller_pow, ← frobenius_teichmuller_ainf₂]; exact fR_i _) a
    simpa using this
  · have := map_Ee_eq_Ee_add hq n0 hcA ht hω.pow_eq_one (mσ A g).R (d g).val (fun x => galois_coeffInclusion g x) (by
      rw [← map_pow, ← tiltTeichmuller_pow, ← hσ, ← galois_teichmuller_ainf]; exact galois_ainfInclusion g _) a
    simpa using this
end TotallyRealModularity.FontaineLaffaille.e
end
end
section
open Polynomial Finset PadicHodge PadicHodge.Z TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations
open scoped Classical
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.e
variable {p : ℕ} [Fact p.Prime]
theorem fix_nat {R : Type} [CommRing R] [IsDomain R] [CharP R p] {c : R} (h : c ^ p = c) : ∃ a : ℕ, c = a := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨S, hS⟩ : ∃ S : Finset R, S = (range p).image (Nat.cast : ℕ → R) := ⟨_, rfl⟩
  have nd : (X ^ p - X : R[X]).natDegree = p := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using hp.one_lt)]; simp
  have ne : (X ^ p - X : R[X]) ≠ 0 := fun e => by
    rw [e, natDegree_zero] at nd
    exact hp.ne_zero nd.symm
  have card : S.card = p := by
    rw [hS, Finset.card_image_of_injOn, Finset.card_range]
    exact fun a ha b hb e => by
      have := (CharP.natCast_eq_natCast R p).1 e
      exact Nat.ModEq.eq_of_lt_of_lt this (by simpa using ha) (by simpa using hb)
  have root : ∀ x ∈ S, x ^ p = x := fun x hx => by
    rw [hS] at hx
    obtain ⟨a, -, rfl⟩ := mem_image.1 hx
    calc (a : R) ^ p = ZMod.castHom (dvd_refl p) R ((a : ZMod p) ^ p) := by simp only [map_pow, map_natCast]
      _ = a := by rw [ZMod.pow_card, map_natCast]
  have mem : c ∈ S := by
    by_contra hc
    have h1 : insert c S ⊆ (X ^ p - X : R[X]).roots.toFinset := fun x hx => by
      rw [Multiset.mem_toFinset, mem_roots ne, IsRoot.def]
      have : x ^ p = x := by
        rcases mem_insert.1 hx with rfl | hx
        · exact h
        · exact root x hx
      simp [this]
    have h2 := (Finset.card_le_card h1).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
    rw [card_insert_of_notMem hc, card, nd] at h2
    omega
  rw [hS] at mem
  obtain ⟨a, -, rfl⟩ := mem_image.1 mem
  exact ⟨a, rfl⟩
theorem fix_F {c : Fl p} (h : c ^ p = c) (g : Γ p) : σF g c = c := by
  obtain ⟨a, rfl⟩ := fix_nat h
  exact map_natCast _ _
theorem frob_pow {n : ℕ} (n0 : 0 < n) {z : Fl p} (hz : z ^ p ^ n = z) (g : Γ p) : ∃ e, σF g z = z ^ p ^ e := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fl p), T = (range n).image fun e => z ^ p ^ e := ⟨_, rfl⟩
  have inj : Function.Injective (frobenius (Fl p) p) := frobenius_inj _ _
  have sub : T.image (frobenius (Fl p) p) ⊆ T := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    rw [hT] at hy ⊢
    obtain ⟨e, he, rfl⟩ := mem_image.1 hy
    rw [frobenius_def, ← pow_mul, ← pow_succ]
    rcases (Nat.succ_le_of_lt (mem_range.1 he)).eq_or_lt with e1 | e1
    · exact mem_image.2 ⟨0, mem_range.2 n0, by simp only [Nat.succ_eq_add_one] at e1; rw [e1, hz]; simp⟩
    · exact mem_image.2 ⟨e + 1, mem_range.2 e1, rfl⟩
  have eqT : T.image (frobenius (Fl p) p) = T :=
    Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_image_of_injective _ inj])
  obtain ⟨P, hP⟩ : ∃ P : (Fl p)[X], P = ∏ r ∈ T, (X - C r) := ⟨_, rfl⟩
  have pf : P.map (frobenius (Fl p) p) = P := by
    rw [hP, Polynomial.map_prod]
    conv_rhs => rw [← eqT, Finset.prod_image inj.injOn]
    simp
  have pg : P.map (σF g) = P := by
    ext i
    rw [coeff_map]
    refine fix_F ?_ g
    have := congrArg (fun Q => Q.coeff i) pf
    simpa [coeff_map, frobenius_def] using this
  have z0 : P.eval z = 0 := by
    rw [hP, eval_prod]
    refine prod_eq_zero (i := z) (by rw [hT]; exact mem_image.2 ⟨0, mem_range.2 n0, by simp⟩) (by rw [eval_sub, eval_X, eval_C, sub_self])
  have z1 : P.eval (σF g z) = 0 := by
    conv_lhs => rw [← pg]
    rw [eval_map, eval₂_at_apply, z0, map_zero]
  rw [hP, eval_prod, prod_eq_zero_iff] at z1
  obtain ⟨r, hr, e⟩ := z1
  rw [hT] at hr
  obtain ⟨i, -, rfl⟩ := mem_image.1 hr
  exact ⟨i, by simpa [sub_eq_zero] using e⟩
def cZ : Qp p →ₐ[ℤ_[p]] ℂ_[p] :=
  ⟨(PadicHodge.G.cA : Qp p →ₐ[ℚ_[p]] ℂ_[p]).toRingHom, fun a => (PadicHodge.G.cA : Qp p →ₐ[ℚ_[p]] ℂ_[p]).commutes a⟩
theorem core {N : ℕ} (N0 : 0 < N) {z : Fl p} (hz : IsPrimitiveRoot z N) (hb : IsFrobeniusPeriodic z) :
    ∃ (ω : Qp p) (F G : ℤ_[p][X]), IsPrimitiveRoot ω N ∧ F * G = X ^ N - 1 ∧ aeval (tm z) F = 0 ∧
      (∀ g e, σF g z = z ^ e ↔ g ω = ω ^ e) ∧ (∀ y : Qp p, aeval y F = 0 → ∃ g : Γ p, g ω = y) ∧
      ∀ a, aeval (tm (z ^ a)) F = 0 → aeval (ω ^ a) F = 0 := by
  obtain ⟨ω, hω⟩ := exists_padicAlgClosure_coe_eq_of_isIntegral (a := (z.untilt : ℂ_[p])) (IsIntegral.of_pow N0 (by
    rw [← SubmonoidClass.coe_pow, ← map_pow, hz.pow_eq_one, map_one]; exact isIntegral_one))
  have ωp : ∀ i, ((ω ^ i : Qp p) : ℂ_[p]) = (z ^ i).untilt := fun i => by
    rw [PadicComplex.coe_eq, map_pow, ← PadicComplex.coe_eq, hω, map_pow]; rfl
  have fb : ∀ i, IsFrobeniusPeriodic (z ^ i) := fun i => by
    obtain ⟨n, h1, h2⟩ := hb; exact ⟨n, h1, by rw [← pow_mul, mul_comm, pow_mul, h2]⟩
  have inj : ∀ i j, ω ^ i = ω ^ j ↔ z ^ i = z ^ j := fun i j =>
    ⟨fun h => IsFrobeniusPeriodic.eq (fb i) (fb j) ((tiltNorm_sub_lt_one_iff_untilt _ _).2 (by rw [← ωp, ← ωp, h]; simp)),
      fun h => coe_inj (by rw [ωp, ωp, h])⟩
  have pω : IsPrimitiveRoot ω N := ⟨by simpa [hz.pow_eq_one] using (inj N 0).2,
    fun l hl => hz.dvd_of_pow_eq_one l (by simpa [hl] using (inj l 0).1)⟩
  have hI : IsIntegral ℤ_[p] ω := IsIntegral.of_pow N0 (by rw [pω.pow_eq_one]; exact isIntegral_one)
  obtain ⟨G, hG⟩ := minpoly.isIntegrallyClosed_dvd hI (p := X ^ N - 1) (by simp [pω.pow_eq_one])
  have : IsDomain (Ainf p) := inferInstanceAs (IsDomain (WittVector p (Fl p)))
  have : IsGalois ℚ_[p] (Qp p) := IsAlgClosure.isGalois _ _
  let th : Ainf p →ₐ[ℤ_[p]] ℂ_[p] := ⟨(𝓞_ℂ_[p]).subtype.comp (θ p), θ_alg⟩
  have tr : ∀ (P : ℤ_[p][X]) a, th (aeval (tm (z ^ a)) P) = ((aeval (ω ^ a) P : Qp p) : ℂ_[p]) := fun P a => by
    rw [← aeval_algHom_apply]
    have : th (tm (z ^ a)) = ((ω ^ a : Qp p) : ℂ_[p]) := by rw [ωp]; exact congrArg (fun x : PadicComplexIntegers₃ p => (x : ℂ_[p])) (theta_teichmuller_eq_untilt₂ (z ^ a))
    have e : ((ω ^ a : Qp p) : ℂ_[p]) = cZ (ω ^ a) := rfl
    rw [this, e, aeval_algHom_apply]; rfl
  have G0 : aeval (tm z) G ≠ 0 := fun e => by
    have h1 := tr G 1
    simp only [pow_one] at h1
    rw [e, map_zero] at h1
    have e1 : aeval ω G = 0 := coe_inj (by simpa using h1.symm)
    have h2 := congrArg (aeval ω) (congrArg derivative hG)
    simp only [derivative_mul, map_add, map_mul, minpoly.aeval, e1, mul_zero, zero_mul, add_zero] at h2
    simp only [derivative_sub, derivative_X_pow, derivative_one, sub_zero, map_mul, map_natCast, map_pow, aeval_X] at h2
    simp at h2
    rcases h2 with h | h
    · omega
    · exact pω.ne_zero N0.ne' h.1
  have F1 : aeval (tm z) (minpoly ℤ_[p] ω) = 0 := by
    have h1 := congrArg (aeval (tm z)) hG
    rw [map_mul, map_sub, map_pow, aeval_X, ← tiltTeichmuller_pow, hz.pow_eq_one, map_one, show tm (1 : Fl p) = 1 from map_one _, sub_self] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right G0
  have gc : ∀ g : Γ p, ((g ω : Qp p) : ℂ_[p]) = ((σF g z).untilt : ℂ_[p]) := fun g => by
    rw [untilt_σF, ← σC_coe, hω]; rfl
  refine ⟨ω, minpoly ℤ_[p] ω, G, pω, hG.symm, F1, fun g e => ⟨fun h => coe_inj (by rw [gc, h, ωp]), fun h =>
    IsFrobeniusPeriodic.eq (hb.σ g) (fb e) ((tiltNorm_sub_lt_one_iff_untilt _ _).2 (by rw [← gc, ← ωp, h]; simp))⟩, fun y hy => ?_, fun a e => ?_⟩
  · have e1 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[p] hI
    have hJ : IsIntegral ℚ_[p] ω := hI.tower_top
    have c : IsConjRoot ℚ_[p] ω y := isConjRoot_of_aeval_eq_zero hJ (by rw [e1, aeval_map_algebraMap]; exact hy)
    obtain ⟨s, hs⟩ := isConjRoot_iff_exists_algEquiv.1 c.symm
    exact ⟨s, hs⟩
  · have h1 := tr (minpoly ℤ_[p] ω) a
    rw [e, map_zero] at h1
    exact coe_inj (by simpa using h1.symm)
end TotallyRealModularity.FontaineLaffaille.e
end
end
section
open Matrix PadicHodge TameTaylorWilesSystems
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.f
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
section
variable {R M N : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Module.Finite R M] [Module.Finite R N]
theorem tor {C B : Submodule R N} (h : C ≤ B) :
    Module.finrank R B ≤ Module.finrank R C ↔ ∀ c ∈ B, ∃ a : R, a ≠ 0 ∧ a • c ∈ C := by
  have e := (C.comap B.subtype).finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe h).finrank_eq] at e
  have m := Submodule.finrank_mono h
  rw [show Module.finrank R B ≤ Module.finrank R C ↔ Module.finrank R (B ⧸ C.comap B.subtype) = 0 by omega,
    Module.finrank_eq_zero_iff]
  refine ⟨fun H c hc => ?_, fun H x => ?_⟩
  · obtain ⟨a, h1, h2⟩ := H (Submodule.Quotient.mk ⟨c, hc⟩)
    exact ⟨a, h1, (Submodule.Quotient.mk_eq_zero (C.comap B.subtype) (x := a • (⟨c, hc⟩ : B))).1 h2⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨a, h1, h2⟩ := H x x.2
    exact ⟨a, h1, (Submodule.Quotient.mk_eq_zero (C.comap B.subtype) (x := a • x)).2 h2⟩
theorem rk_le {A : Submodule R M} {S : Submodule R (M × N)} (h1 : ∀ x ∈ S, x.1 ∈ A)
    (h2 : ∀ u ∈ A, ∃ a : R, a ≠ 0 ∧ ∃ c, (a • u, c) ∈ S) (h3 : ∀ x ∈ S, x.2 = 0 → x.1 = 0) :
    Module.finrank R A ≤ Module.finrank R (S.map (LinearMap.snd R M N)) := by
  refine ((tor (C := S.map (LinearMap.fst R M N)) (by rintro _ ⟨x, h, rfl⟩; exact h1 x h)).2 fun u hu => ?_).trans
    ((Submodule.finrank_map_le _ _).trans ?_)
  · obtain ⟨a, h, c, hc⟩ := h2 u hu
    exact ⟨a, h, _, hc, rfl⟩
  · refine LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.snd R M N).submoduleMap S)
      ((injective_iff_map_eq_zero _).2 fun x hx => ?_)
    have : x.1.2 = 0 := congrArg Subtype.val hx
    exact Subtype.ext (Prod.ext (h3 _ x.2 this) this)
theorem rk {A : Submodule R M} {B : Submodule R N} {S : Submodule R (M × N)} {T : Submodule R (N × M)}
    (h2 : ∀ u ∈ A, ∃ c ∈ B, (u, c) ∈ S) (h3 : ∀ x ∈ S, x.2 = 0 → x.1 = 0)
    (k2 : ∀ c ∈ B, ∃ a : R, a ≠ 0 ∧ ∃ u ∈ A, (a • c, u) ∈ T) (k3 : ∀ x ∈ T, x.2 = 0 → x.1 = 0) :
    ∀ c ∈ B, ∃ a : R, a ≠ 0 ∧ ∃ u ∈ A, (u, a • c) ∈ S := by
  have e1 := rk_le (S := S ⊓ A.prod B) (fun x h => h.2.1)
    (fun u hu => let ⟨c, h, e⟩ := h2 u hu; ⟨1, one_ne_zero, c, by rw [one_smul]; exact ⟨e, hu, h⟩⟩) fun x h => h3 x h.1
  have e2 := rk_le (S := T ⊓ B.prod A) (fun x h => h.2.1)
    (fun c hc => let ⟨a, h, u, hu, e⟩ := k2 c hc; ⟨a, h, u, e, B.smul_mem a hc, hu⟩) fun x h => k3 x h.1
  have e3 : (T ⊓ B.prod A).map (LinearMap.snd R N M) ≤ A := by rintro _ ⟨x, h, rfl⟩; exact h.2.2
  intro c hc
  obtain ⟨a, h, x, hx, e⟩ := (tor (by rintro _ ⟨x, h, rfl⟩; exact h.2.2)).1
    (e2.trans ((Submodule.finrank_mono e3).trans e1)) c hc
  exact ⟨a, h, x.1, hx.2.1, by rw [← e]; exact hx.1⟩
end
variable {p : ℕ} [Fact p.Prime] {n n' h : ℕ}
theorem matrix_map_smul {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (a : A) (U : Matrix (Fin n) (Fin n') A) :
    (a • U).map f = f a • U.map f := Matrix.ext fun _ _ => map_mul f _ _
section
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
def FilteredMorphisms (p : ℕ) (X : GL (Fin n) A) (X' : GL (Fin n') A) (μ : Fin n → ℕ) (μ' : Fin n' → ℕ) :
    Submodule A (Matrix (Fin n) (Fin n') A) where
  carrier := {U | Fil μ μ' U ∧ U * X'.val = X.val * weightScaledMatrix p μ μ' U}
  zero_mem' := ⟨fun _ _ _ => rfl, by
    rw [show weightScaledMatrix p μ μ' (0 : Matrix _ _ A) = 0 from Matrix.ext fun _ _ => mul_zero _]; simp⟩
  add_mem' := fun {U V} a b => ⟨fun i j h => by rw [Matrix.add_apply, a.1 i j h, b.1 i j h, add_zero], by
    rw [show weightScaledMatrix p μ μ' (U + V) = weightScaledMatrix p μ μ' U + weightScaledMatrix p μ μ' V from Matrix.ext fun _ _ => mul_add _ _ _,
      Matrix.add_mul, Matrix.mul_add, a.2, b.2]⟩
  smul_mem' := fun a U b => ⟨fun i j h => by rw [Matrix.smul_apply, b.1 i j h, smul_zero], by
    rw [show weightScaledMatrix p μ μ' (a • U) = a • weightScaledMatrix p μ μ' U from Matrix.ext fun _ _ => mul_left_comm _ _ _,
      Matrix.smul_mul, Matrix.mul_smul, b.2]⟩
def Intertwiners₄ (ρ : Γ p → GL (Fin n) A) (ρ' : Γ p → GL (Fin n') A) : Submodule A (Matrix (Fin n) (Fin n') A) where
  carrier := {c | ∀ g, (ρ g).val * c = c * (ρ' g).val}
  zero_mem' := by simp
  add_mem' := fun a b g => by rw [Matrix.add_mul, Matrix.mul_add, a g, b g]
  smul_mem' := fun a U b g => by rw [Matrix.smul_mul, Matrix.mul_smul, b g]
def IntegralCorrespondence₂ (Y : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)) (Y' : Matrix (Fin n') (Fin n') (AinfWithCoefficients p A)) :
    Submodule A (Matrix (Fin n) (Fin n') A × Matrix (Fin n) (Fin n') A) where
  carrier := {x | ∃ W, x.2.map (aR p A) * Y' = Y * (x.1.map (aR p A) + iR p A (mu p) ^ (p - 1) • W)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨V, a⟩ ⟨W, b⟩ => ⟨V + W, by
    rw [Prod.fst_add, Prod.snd_add, Matrix.map_add _ (map_add _), Matrix.map_add _ (map_add _), Matrix.add_mul, a, b,
      ← Matrix.mul_add, smul_add, add_add_add_comm]⟩
  smul_mem' := fun a U ⟨W, b⟩ => ⟨aR p A a • W, by
    rw [Prod.smul_fst, Prod.smul_snd, matrix_map_smul, matrix_map_smul, Matrix.smul_mul, b, ← Matrix.mul_smul, smul_add, smul_comm]⟩
def ST (P : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (P' : Matrix (Fin n') (Fin n') (BmaxPlusWithCoefficients p A)) :
    Submodule A (Matrix (Fin n) (Fin n') A × Matrix (Fin n) (Fin n') A) where
  carrier := {x | x.1.map (BreuilKisin.aB (p := p) A) * P' = P * x.2.map (BreuilKisin.aB (p := p) A)}
  zero_mem' := by simp
  add_mem' := fun {x y} a b => by
    change _ = _ at a b ⊢
    rw [Prod.fst_add, Prod.snd_add, Matrix.map_add _ (map_add _), Matrix.map_add _ (map_add _), Matrix.add_mul, a, b,
      ← Matrix.mul_add]
  smul_mem' := fun a U b => by
    change _ = _ at b ⊢
    rw [Prod.smul_fst, Prod.smul_snd, matrix_map_smul, matrix_map_smul, Matrix.smul_mul, b, ← Matrix.mul_smul]
variable [Module.Finite ℤ_[p] A]
theorem mz {U : Matrix (Fin n) (Fin n') A} {k : ℕ} (hk : 0 < k) {W}
    (e : U.map (aR p A) = iR p A (mu p) ^ k • W) : U = 0 := Matrix.ext fun i j =>
  AinfFrobeniusEquations.eq_zero_of_aR_eq_mu_mul (p := p) _ (iR p A (mu p) ^ (k - 1) * W i j) (by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk]; exact congrFun (congrFun e i) j)
theorem uz {Y V : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)} (hV : Y * V = iR p A (mu p) ^ h • 1)
    {U : Matrix (Fin n) (Fin n') A} {W} (e : 0 = Y * (U.map (aR p A) + iR p A (mu p) ^ (p - 1) • W)) : U = 0 := by
  have := BreuilKisin.ART.matrix_left_cancel_of_mul_eq_smul_one (AinfFrobeniusEquations.mu_pow_mem_nonZeroDivisors h) hV ((Matrix.mul_zero Y).trans e)
  exact mz (p := p) (k := p - 1) (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt) (W := -W)
    (by rw [smul_neg, eq_neg_iff_add_eq_zero, this])
theorem cz (hh : h + 2 ≤ p) {Y V : Matrix (Fin n') (Fin n') (AinfWithCoefficients p A)} (hV : Y * V = iR p A (mu p) ^ h • 1)
    {c : Matrix (Fin n) (Fin n') A} {W} (e : c.map (aR p A) * Y = iR p A (mu p) ^ (p - 1) • W) : c = 0 := by
  have := congrArg (· * V) e
  simp only [Matrix.mul_assoc, hV, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at this
  rw [show p - 1 = h + (p - 1 - h) by omega, pow_add, mul_smul] at this
  exact mz (p := p) (k := p - 1 - h) (by omega) (W := W * V) (Matrix.ext fun i j =>
    (mul_cancel_left_mem_nonZeroDivisors (AinfFrobeniusEquations.mu_pow_mem_nonZeroDivisors h)).1 (congrFun (congrFun this i) j))
theorem sat [IsDomain A] [IsLocalRing A] (hh : h + 2 ≤ p) {X : GL (Fin n) A} {X' : GL (Fin n') A} {μ μ' ρ ρ' Y Y'}
    (H : IsFontaineLaffaille (p := p) h X μ ρ Y) (H' : IsFontaineLaffaille (p := p) h X' μ' ρ' Y') {a : A} (ha : a ≠ 0) {U c}
    (hU : U ∈ FilteredMorphisms p X X' μ μ') (e : (U, a • c) ∈ IntegralCorrespondence₂ Y Y') : ∃ U ∈ FilteredMorphisms p X X' μ μ', (U, c) ∈ IntegralCorrespondence₂ Y Y' := by
  obtain ⟨W, e⟩ := e
  let f := Ideal.Quotient.mkₐ ℤ_[p] (Ideal.span {a})
  have := AinfFrobeniusEquations.fin_of f (Ideal.Quotient.mkₐ_surjective _ _)
  have a1 : ∀ c : Matrix (Fin n) (Fin n') A, (c.map (aR p A)).map (mx f).R = (c.map f.toRingHom).map (aR p _) :=
    fun c => Matrix.ext fun _ _ => Mor.morphism_map_coeff _ _
  have fa : f.toRingHom a = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self a)
  obtain ⟨V, hV⟩ := (AinfFrobeniusEquations.IsFontaineLaffaille.map f H).inv
  have e2 := congrArg (·.map (mx f).R) e
  simp only [Matrix.map_mul] at e2
  rw [Matrix.map_add _ (map_add _), a1, a1, matrix_map_smul, fa, zero_smul, Matrix.map_zero _ (map_zero _), Matrix.zero_mul,
    matrix_map_smul, map_pow, show (mx f).R (iR p A (mu p)) = iR p _ (mu p) from Mor.morphism_map_ainf _ _] at e2
  have e3 := uz hV e2
  choose u hu using fun i j => Ideal.mem_span_singleton.1
    (Ideal.Quotient.eq_zero_iff_mem.1 (congrFun (congrFun e3 i) j))
  obtain rfl : U = a • Matrix.of u := Matrix.ext hu
  have can : ∀ {x y : Matrix (Fin n) (Fin n') A}, a • x = a • y → x = y := fun e =>
    Matrix.ext fun i j => mul_left_cancel₀ ha (congrFun (congrFun e i) j)
  have h1 : Matrix.of u ∈ FilteredMorphisms p X X' μ μ' := ⟨fun i j l => (mul_eq_zero.1 (hU.1 i j l)).resolve_left ha, can (by
    rw [← Matrix.smul_mul, hU.2, ← Matrix.mul_smul]
    exact congrArg _ (Matrix.ext fun _ _ => mul_left_comm _ _ _))⟩
  obtain ⟨c1, W1, e1, -⟩ := fLmor p n n' h A X X' μ μ' ρ ρ' Y Y' _ ⟨inferInstance, inferInstance⟩ hh H H' h1.1 h1.2
  obtain ⟨W2, e4⟩ := (IntegralCorrespondence₂ Y Y').sub_mem ⟨W, e⟩ ((IntegralCorrespondence₂ Y Y').smul_mem a (x := (Matrix.of u, c1)) ⟨W1, e1⟩)
  obtain ⟨V', hV'⟩ := H'.inv
  simp only [Prod.smul_mk, Prod.mk_sub_mk, sub_self] at e4
  rw [Matrix.map_zero _ (map_zero _), zero_add, Matrix.mul_smul] at e4
  obtain rfl := can (sub_eq_zero.1 (cz hh hV' e4))
  exact ⟨_, h1, W1, e1⟩
end
theorem psi (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] {X : GL (Fin n) (OE E)} {X' : GL (Fin n') (OE E)}
    {μ : Fin n → ℕ} {μ' : Fin n' → ℕ} {ρ : Γ p → GL (Fin n) (OE E)} {ρ' : Γ p → GL (Fin n') (OE E)}
    {P Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))} {P' : Matrix (Fin n') (Fin n') (BmaxPlusWithCoefficients p (OE E))}
    {M : GL (Fin n) (BdRPlusWithCoefficients p (OE E))} {M' : GL (Fin n') (BdRPlusWithCoefficients p (OE E))}
    (i1 : BreuilKisin.Inv ⊤ ρ P) (i2 : BreuilKisin.Inv ⊤ ρ' P') (q : P * Q = tB p (OE E) ^ h • 1)
    (f1 : P.map (BreuilKisin.fB (OE E)) = P * (X.val * diagonal fun j => (p : OE E) ^ μ j).map (BreuilKisin.aB (p := p) (OE E)))
    (f2 : P'.map (BreuilKisin.fB (OE E)) = P' * (X'.val * diagonal fun j => (p : OE E) ^ μ' j).map (BreuilKisin.aB (p := p) (OE E)))
    (m1 : P.map (iota p (OE E)) = M.val * diagonal fun j => xiD p (OE E) ^ μ j)
    (m2 : P'.map (iota p (OE E)) = M'.val * diagonal fun j => xiD p (OE E) ^ μ' j)
    (c) (hc : c ∈ Intertwiners₄ ρ ρ') : ∃ a : OE E, a ≠ 0 ∧ ∃ u ∈ FilteredMorphisms p X X' μ μ', (a • c, u) ∈ ST P P' := by
  have hA := (PadicHodge.nat.fin E inferInstance).1
  have fO : Module.Finite ℤ_[p] (OE E) := inferInstance
  have := FB.isDiscreteValuationRing_integers₄ E
  have p0 : (p : OE E) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨r, hr, e⟩ := BreuilKisin.ART.exists_eq_mul_of_invariant hA (BreuilKisin.iv' (p := p) (OE E) ⊥ ⟨fO, W.free_coeffFieldIntegers E⟩ inferInstance)
    (fun g _ => i1 g trivial) q (X := c.map (BreuilKisin.aB (p := p) (OE E)) * P') fun g _ => by
      rw [Matrix.map_mul, show (c.map (BreuilKisin.aB (p := p) (OE E))).map (BreuilKisin.gB _ g) = c.map (BreuilKisin.aB (p := p) (OE E)) from
        Matrix.ext fun _ _ => W.σ_a g _, ← Matrix.mul_assoc, ← Matrix.map_mul, hc g, Matrix.map_mul, Matrix.mul_assoc,
        i2 g trivial]
  choose k a' hk using fun i j => FB.K0_bot (hr i j)
  set s := ∑ i, ∑ j, k i j
  have ce : ∀ i j, k i j ≤ s := fun i j => (Finset.single_le_sum (f := fun j => k i j) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, k i j) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i))
  obtain ⟨U, hU⟩ : ∃ U : Matrix (Fin n) (Fin n') (OE E),
      ((p : OE E) ^ s • c).map (BreuilKisin.aB (p := p) (OE E)) * P' = P * U.map (BreuilKisin.aB (p := p) (OE E)) := by
    refine ⟨Matrix.of fun i j => (p : OE E) ^ (s - k i j) * a' i j, ?_⟩
    rw [matrix_map_smul, Matrix.smul_mul, e, ← Matrix.mul_smul]
    congr 1
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, map_mul, map_pow, map_natCast, smul_eq_mul]
    rw [← hk, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (ce i j)]
  refine ⟨_, pow_ne_zero s p0, U, ?_, hU⟩
  generalize (p : OE E) ^ s • c = c' at hU
  have fil : Fil μ μ' U := fun i j l => by
    by_contra hne
    have e1 := congrArg (fun Z => (M⁻¹.val * Z.map (io hA)) i j) hU
    simp only [Matrix.map_mul] at e1
    rw [← coe_bmaxToDeRham_eq_iota hA] at m1 m2
    rw [m1, m2, Matrix.mul_assoc M.val, ← Matrix.mul_assoc _ M.val, Units.inv_mul, Matrix.one_mul, diagonal_mul,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_diagonal, map_apply, map_apply, RingHom.comp_apply, io_rB_eq_rD,
      show μ' j = μ i + (μ' j - μ i - 1 + 1) by omega, pow_add, mul_left_comm, pow_succ] at e1
    have e2 := (mul_cancel_left_mem_nonZeroDivisors (pow_mem (PadicHodge.drs _ hA).nzd _)).1 e1
    exact FB.xi_nu hA (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right (e2 ▸ FB.isUnit_image_of_ne_zero hA (FB.p1O E) hne)))
  refine ⟨fil, ?_⟩
  have e1 := congrArg (·.map (BreuilKisin.fB (OE E))) hU
  have fa : ∀ Z : Matrix (Fin n) (Fin n') (OE E), (Z.map (BreuilKisin.aB (p := p) _)).map (BreuilKisin.fB _) = Z.map (BreuilKisin.aB _) :=
    fun Z => Matrix.ext fun _ _ => BreuilKisin.ART.f_aB _
  simp only [Matrix.map_mul, fa] at e1
  rw [f1, f2, ← Matrix.mul_assoc, hU, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul] at e1
  have e2 := Matrix.map_injective (BreuilKisin.CoefficientPeriodRings.aB_inj (p := p) hA) (BreuilKisin.ART.matrix_left_cancel_of_mul_eq_smul_one (pow_mem (PadicHodge.max _ hA).t_nzd h) q e1)
  have e3 : (diagonal fun j => (p : OE E) ^ μ j) * U = weightScaledMatrix p μ μ' U * diagonal fun j => (p : OE E) ^ μ' j := by
    ext1 i j
    rw [diagonal_mul, mul_diagonal, weightScaledMatrix, of_apply]
    rcases lt_or_ge (μ i) (μ' j) with l | l
    · simp [fil i j l]
    · rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel l]
  rw [Matrix.mul_assoc, e3, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at e2
  ext1 i j
  have e4 := congrFun (congrFun e2 i) j
  rw [mul_diagonal, mul_diagonal] at e4
  exact mul_right_cancel₀ (pow_ne_zero _ p0) e4
end TotallyRealModularity.FontaineLaffaille.f
namespace TotallyRealModularity.FontaineLaffaille
open f
theorem fontaineLaffaille_fullyFaithful (p : ℕ) [Fact p.Prime] : FontaineLaffailleFullyFaithful₂ p := by
  intro n n' h E X X' μ μ' ρ ρ' Y Y' c hE hh H H' hc
  have h2 : h + 2 ≤ p := by omega
  have hA := (PadicHodge.nat.fin E hE).1
  have := FB.isDiscreteValuationRing_integers₄ E
  obtain ⟨P, Q, M, i1, q, f1, m1⟩ := fLper p n h E X μ ρ Y hE h2 H
  obtain ⟨P', Q', M', i2, q', f2, m2⟩ := fLper p n' h E X' μ' ρ' Y' hE h2 H'
  obtain ⟨V, hV⟩ := H.inv
  obtain ⟨a, ha, U, hU, e⟩ := rk (A := FilteredMorphisms p X X' μ μ') (B := Intertwiners₄ ρ ρ') (S := IntegralCorrespondence₂ Y Y') (T := ST P P')
    (fun U hU => let ⟨c, W, e1, e2⟩ := (fLmor p n n' h _ X X' μ μ' ρ ρ' Y Y' U ⟨inferInstance, inferInstance⟩ h2 H H'
      hU.1 hU.2); ⟨c, e2, W, e1⟩)
    (fun x ⟨W, e⟩ z => uz hV (by rw [← e, z, Matrix.map_zero _ (map_zero _), Matrix.zero_mul]))
    (psi E i1 i2 q f1 f2 m1 m2) (fun x e z => by
      change _ = _ at e
      have e2 := congrArg (· * Q') e
      simp only [z, Matrix.map_zero _ (map_zero (BreuilKisin.aB (p := p) (OE E))), Matrix.mul_zero, Matrix.zero_mul,
        Matrix.mul_assoc, q', Matrix.mul_smul, Matrix.mul_one] at e2
      exact Matrix.ext fun i j => BreuilKisin.CoefficientPeriodRings.aB_inj (p := p) hA ((BreuilKisin.GaloisInvariantsOfPeriods.t_cancel hA (d := h)
        ((congrFun (congrFun e2 i) j).trans (mul_zero _).symm)).trans (map_zero _).symm)) c hc
  obtain ⟨U, hU, W, e⟩ := sat h2 H H' ha hU e
  exact ⟨U, W, hU.1, hU.2, e⟩
end TotallyRealModularity.FontaineLaffaille
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille
section
variable {p : ℕ} [Fact p.Prime] {f : ℕ} [NeZero f] {N n : ℕ}
def IsInducedMatrixRep {B : Type} [CommRing B] (d : Γ p → ZMod f) (s : ZMod f → Γ p) (e : Fin N ≃ ZMod f × Fin n)
    (σ : Γ p → GL (Fin n) B) (W : Γ p → GL (Fin N) B) : Prop := ∀ g i j, (W g).val i j =
  if (e i).1 = (e j).1 + d g then (σ ((s (e i).1)⁻¹ * g * s (e j).1)).val (e i).2 (e j).2 else 0
end
variable (p : ℕ) [Fact p.Prime]
def GradedInduction : Prop := ∀ (f n : ℕ) [NeZero f] (d : Γ p → ZMod f) (H : Subgroup (Γ p)), (∀ a b, d (a * b) = d a + d b) →
  Function.Surjective d → (∀ g, g ∈ H ↔ d g = 0) → IsOpen (H : Set (Γ p)) →
  ∃ (N : ℕ) (e : Fin N ≃ ZMod f × Fin n) (s : ZMod f → Γ p), (∀ a, d (s a) = a) ∧ s 0 = 1 ∧
    Enu (fun i => (e i).1) (fun i => e.symm (0, i)) ∧
    (∀ (E : PadicCoeffField p) (σ : Γ p → GL (Fin n) (OE E)) (h : ℕ) (ε : ZMod f → AinfWithCoefficients p (OE E)), FiniteDimensional ℚ_[p] E → Per d ε →
      IsRepL H (toL σ) → BreuilKisin.IsCrystallineWithBasis H σ h → ∃ W : Γ p → GL (Fin N) (OE E), IsInducedMatrixRep d s e σ W ∧ GrW d (fun i => (e i).1) W ∧
        Blk d (fun i => e.symm (0, i)) W σ ∧ IsRepL ⊤ (toL W) ∧ BreuilKisin.IsCrystallineWithBasis ⊤ W h) ∧
    ∀ (E : PadicCoeffField p) (W : Γ p → GL (Fin N) (OE E)) (σ : Γ p → GL (Fin n) (OE E)) (h : ℕ) X μ Y, FiniteDimensional ℚ_[p] E →
      h + 2 ≤ p → IsFontaineLaffaille h X μ W Y → GrW d (fun i => (e i).1) W → Blk d (fun i => e.symm (0, i)) W σ →
      IsRepL H (toL σ) ∧ BreuilKisin.IsCrystallineWithBasis H σ h
omit [Fact p.Prime] in
def FontaineLaffailleUnramOfInduction : Prop := (∀ (p : ℕ) [Fact p.Prime], UnramifiedPeriods p ∧ GradedDataPushAndLift p ∧ GradedRepHasGradedData p ∧ GradedBasisReduction p ∧ GradedInduction p ∧ GradedPowerSeriesFamily p) → FontaineLaffailleIrreducibleUnramified
end TotallyRealModularity.FontaineLaffaille
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems TameTaylorWilesSystems.FontaineLaffailleLifts
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.m
attribute [local instance] BreuilKisin.PointClosedness.padicIntAlgebra₂
theorem ex_seq {α : ℕ → Type} (r : ∀ N, α (N + 1) → α N → Prop) (a : α 0) (h : ∀ N a, ∃ a', r N a' a) :
    ∃ s : ∀ N, α N, s 0 = a ∧ ∀ N, r N (s (N + 1)) (s N) := by
  choose F hF using h
  exact ⟨fun N => Nat.rec a F N, rfl, fun N => hF N _⟩

theorem unit_of {R : Type} [CommRing R] [IsLocalRing R] {n : ℕ} (U : GL (Fin n) R) (M : Matrix (Fin n) (Fin n) R)
    (h : ∀ i j, M i j - U.val i j ∈ maximalIdeal R) : IsUnit M := by
  rw [isUnit_iff_isUnit_det, ← residue_ne_zero_iff_isUnit, RingHom.map_det]
  have : (residue R).mapMatrix M = (residue R).mapMatrix U.val := Matrix.ext fun i j => Ideal.Quotient.eq.2 (h i j)
  rw [this, ← RingHom.map_det, residue_ne_zero_iff_isUnit]
  exact (isUnit_iff_isUnit_det _).1 U.isUnit

variable {l : ℕ} [Fact l.Prime] {E : PadicHodge.PadicCoeffField l} [FiniteDimensional ℚ_[l] E] {n : ℕ}
abbrev mq (N : ℕ) : (MatrixPowerSeriesRing E n).R →ₐ[ℤ_[l]] Q (MatrixPowerSeriesRing E n) N := Ideal.Quotient.mkₐ ℤ_[l] _

theorem q_ext {x y : (MatrixPowerSeriesRing E n).R} (h : ∀ N, mq N x = mq N y) : x = y := by
  have := (MatrixPowerSeriesRing E n).complete
  refine LocalLiftingRing.haus_eq (I := maximalIdeal _) fun N => ?_
  exact Ideal.pow_le_pow_right (Nat.le_succ N) (Ideal.Quotient.eq.1 (h N))

theorem lim (a : ∀ N, Q (MatrixPowerSeriesRing E n) N) (h : ∀ N, pi N (a (N + 1)) = a N) : ∃ x, ∀ N, mq N x = a N := by
  have := (MatrixPowerSeriesRing E n).complete
  choose r hr using fun N => Ideal.Quotient.mk_surjective (a N)
  have h1 : ∀ N, r N - r (N + 1) ∈ maximalIdeal _ ^ (N + 1) := fun N => Ideal.Quotient.eq.1 (by
    rw [hr, ← h N, ← hr]; rfl)
  obtain ⟨L, hL⟩ := LocalLiftingRing.prec_ex (I := maximalIdeal _) r
    (LocalLiftingRing.cauchy_of fun N => Ideal.pow_le_pow_right (Nat.le_succ N) (h1 N))
  refine ⟨L, fun N => ?_⟩
  rw [← hr]
  exact (Ideal.Quotient.eq.2 (by simpa using add_mem (h1 N) (hL (N + 1)))).symm

theorem gl_ext {k : ℕ} {x y : GL (Fin k) (MatrixPowerSeriesRing E n).R} (h : ∀ N, GeneralLinearGroup.map (mq N).toRingHom x =
    GeneralLinearGroup.map (mq N).toRingHom y) : x = y :=
  Units.ext (Matrix.ext fun i j => q_ext fun N => congrArg (fun M : GL (Fin k) (Q (MatrixPowerSeriesRing E n) N) => M.val i j) (h N))

theorem exists_GL_of_compatible {k : ℕ} (a : ∀ N, GL (Fin k) (Q (MatrixPowerSeriesRing E n) N))
    (h : ∀ N, GeneralLinearGroup.map (pi N).toRingHom (a (N + 1)) = a N) :
    ∃ x : GL (Fin k) (MatrixPowerSeriesRing E n).R, ∀ N, GeneralLinearGroup.map (mq N).toRingHom x = a N := by
  choose x hx using fun i j => lim (fun N => (a N).val i j) fun N =>
    congrArg (fun M : GL (Fin k) (Q (MatrixPowerSeriesRing E n) N) => M.val i j) (h N)
  choose y hy using fun i j => lim (fun N => (a N)⁻¹.val i j) fun N => by
    rw [← h N, ← map_inv]; rfl
  have ex : ∀ N, (Matrix.of x).map (mq N) = (a N).val := fun N => Matrix.ext fun i j => hx i j N
  have ey : ∀ N, (Matrix.of y).map (mq N) = (a N)⁻¹.val := fun N => Matrix.ext fun i j => hy i j N
  have e : Matrix.of x * Matrix.of y = 1 := Matrix.ext fun i j => q_ext fun N => by
    have : (Matrix.of x * Matrix.of y).map (mq N) = (1 : Matrix (Fin k) (Fin k) (MatrixPowerSeriesRing E n).R).map (mq N) := by
      rw [Matrix.map_mul, ex, ey, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
    exact congrFun (congrFun this i) j
  exact ⟨⟨_, _, e, mul_eq_one_comm.1 e⟩, fun N => Units.ext (ex N)⟩

variable {E'' : PadicHodge.PadicCoeffField l} [FiniteDimensional ℚ_[l] E''] {μ : Fin n → ℕ} {h : ℕ}

theorem spec_app (hh : h + 2 ≤ l) (Xs : GL (Fin n) (MatrixPowerSeriesRing E n).R) (rx : Γ l → GL (Fin n) (MatrixPowerSeriesRing E n).R)
    (Y : ∀ N, Matrix (Fin n) (Fin n) (AinfWithCoefficients l (Q (MatrixPowerSeriesRing E n) N)))
    (F : ∀ N, IsFontaineLaffaille h (GeneralLinearGroup.map (mq N).toRingHom Xs) μ (BreuilKisin.psh (mq N).toRingHom rx) (Y N))
    (Y0 : Matrix (Fin n) (Fin n) (AinfWithCoefficients l (PadicHodge.OE E))) (hY : ∀ N, (Y N).map (mx (p0 (E := E) (n := n) N)).R = Y0.map (mx (g0 (E := E) (n := n))).R)
    (le : E ≤ E'') (wx : (MatrixPowerSeriesRing E n).R →ₐ[ℤ_[l]] PadicHodge.OE E'') (hw : ∀ a, wx (BreuilKisin.PointClosedness.oR (MatrixPowerSeriesRing E n) a) = inc le a)
    (hm : ∀ s ∈ maximalIdeal (MatrixPowerSeriesRing E n).R, wx s ∈ maximalIdeal (PadicHodge.OE E''))
    {ρs : Γ l → GL (Fin n) (PadicHodge.OE E'')} {Ys : Matrix (Fin n) (Fin n) (AinfWithCoefficients l (PadicHodge.OE E''))}
    (Fs : IsFontaineLaffaille (p := l) h (GeneralLinearGroup.map wx.toRingHom Xs) μ ρs Ys)
    (ys : Ys.map (mx (rd E'')).R = (Y0.map (mx (inc le)).R).map (mx (rd E'')).R) :
    ∃ e : GL (Fin n) (PadicHodge.OE E''), One e ∧ ∀ γ, BreuilKisin.psh wx.toRingHom rx γ = e * ρs γ * e⁻¹ := by
  obtain ⟨r, r1, hr⟩ := norm_le_unif (E := E'')
  have r0 : 0 ≤ r := (norm_nonneg _).trans (hr 0 (by simp))
  let K : ℕ → Ideal (PadicHodge.OE E'') := fun N =>
    { carrier := {o | ‖(o : Qp l)‖ ≤ r ^ N}
      add_mem' := fun {a b} ha hb => by
        change ‖((a + b : PadicHodge.OE E'') : Qp l)‖ ≤ r ^ N
        rw [Subalgebra.coe_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
      zero_mem' := by change ‖((0 : PadicHodge.OE E'') : Qp l)‖ ≤ r ^ N; simp [pow_nonneg r0]
      smul_mem' := fun c o ho => by
        change ‖((c * o : PadicHodge.OE E'') : Qp l)‖ ≤ r ^ N
        rw [Subalgebra.coe_mul, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) c.2.2).trans ho }
  have hK : ∀ N, maximalIdeal (MatrixPowerSeriesRing E n).R ^ N ≤ (K N).comap wx := fun N => by
    induction N with
    | zero => intro s _; change ‖((wx s : PadicHodge.OE E'') : Qp l)‖ ≤ r ^ 0; rw [pow_zero]; exact (wx s).2.2
    | succ N ih =>
      rw [pow_succ]
      refine Ideal.mul_le.2 fun a ha b hb => ?_
      change ‖((wx (a * b) : PadicHodge.OE E'') : Qp l)‖ ≤ r ^ (N + 1)
      rw [map_mul, Subalgebra.coe_mul, norm_mul, pow_succ]
      exact mul_le_mul (ih ha) (hr _ (mem_maximalIdeal_iff_norm_lt_one₂.1 (hm b hb))) (norm_nonneg _) (pow_nonneg r0 N)
  let J : ℕ → Ideal (PadicHodge.OE E'') := fun N => Ideal.map wx (maximalIdeal (MatrixPowerSeriesRing E n).R ^ (N + 1))
  have hJ : ∀ N, ∀ a ∈ J N, ‖(a : Qp l)‖ ≤ r ^ N := fun N a ha =>
    ((Ideal.map_le_iff_le_comap.2 (hK (N + 1))) ha).trans (pow_le_pow_of_le_one r0 r1.le (by omega))
  have Jm : ∀ N, J N ≤ maximalIdeal (PadicHodge.OE E'') := fun N =>
    Ideal.map_le_iff_le_comap.2 fun s hs => hm s (Ideal.pow_le_self (by omega) hs)
  refine (spec hh Fs (BreuilKisin.psh wx.toRingHom rx) J r0 r1 hJ Jm fun N => ?_).imp
    fun e ⟨h1, h2⟩ => ⟨fun i j => mem_maximalIdeal_iff_norm_lt_one₂.2 (h1 i j), h2⟩
  let wN : Q (MatrixPowerSeriesRing E n) N →ₐ[ℤ_[l]] PadicHodge.OE E'' ⧸ J N := Ideal.quotientMapₐ (J N) wx Ideal.le_comap_map
  have F' := AinfFrobeniusEquations.IsFontaineLaffaille.map wN (F N)
  have eX : GeneralLinearGroup.map wN.toRingHom (GeneralLinearGroup.map (mq N).toRingHom Xs) =
      GeneralLinearGroup.map (Ideal.Quotient.mkₐ ℤ_[l] (J N)).toRingHom
        (GeneralLinearGroup.map wx.toRingHom Xs) := Units.ext (Matrix.ext fun _ _ => rfl)
  have eρ : BreuilKisin.psh wN.toRingHom (BreuilKisin.psh (mq N).toRingHom rx) =
      BreuilKisin.psh (Ideal.Quotient.mkₐ ℤ_[l] (J N)).toRingHom (BreuilKisin.psh wx.toRingHom rx) :=
    funext fun γ => Units.ext (Matrix.ext fun _ _ => rfl)
  rw [eX, eρ] at F'
  refine ⟨(Y N).map (mx wN).R, F', ?_⟩
  let w0 : Q (MatrixPowerSeriesRing E n) 0 →ₐ[ℤ_[l]] PadicHodge.OE E'' ⧸ maximalIdeal (PadicHodge.OE E'') :=
    Ideal.quotientMapₐ _ wx fun s hs => hm s (by simpa using hs)
  have ea : (Ideal.Quotient.factorₐ ℤ_[l] (Jm N)).comp wN = w0.comp (p0 N) :=
    Ideal.Quotient.algHom_ext _ (AlgHom.ext fun _ => rfl)
  have eb : w0.comp g0 = (rd E'').comp (inc le) :=
    AlgHom.ext fun a => by
      change Ideal.Quotient.mk _ (wx (BreuilKisin.PointClosedness.oR (MatrixPowerSeriesRing E n) a)) = _
      rw [hw]; rfl
  rw [matrix_map_map_algHom_comp] at ys
  rw [matrix_map_map_algHom_comp, ea, ← matrix_map_map_algHom_comp, hY, matrix_map_map_algHom_comp, eb]
  exact ys.symm

variable {f : ℕ} [NeZero f] {d : Γ l → ZMod f} {ε : ZMod f → AinfWithCoefficients l (OE E)} {gr γ : Fin n → ZMod f}
  {X0 : GL (Fin n) (OE E)} {W0 : Γ l → GL (Fin n) (OE E)} {Y0 : Matrix (Fin n) (Fin n) (AinfWithCoefficients l (OE E))}

theorem levels (g1 : GradedDataPushAndLift l) (hh : h + 2 ≤ l) (F0 : IsGradedFontaineLaffaille h d ε gr γ X0 μ W0 Y0) (Xs : GL (Fin n) (MatrixPowerSeriesRing E n).R)
    (gx : GrX γ Xs) (x0 : GeneralLinearGroup.map (mq 0).toRingHom Xs = GeneralLinearGroup.map (g0 (E := E) (n := n)).toRingHom X0) :
    ∃ (ρ : ∀ N, Γ l → GL (Fin n) (Q (MatrixPowerSeriesRing E n) N)) (Y : ∀ N, Matrix (Fin n) (Fin n) (AinfWithCoefficients l (Q (MatrixPowerSeriesRing E n) N))),
      (∀ N, IsFontaineLaffaille h (GeneralLinearGroup.map (mq N).toRingHom Xs) μ (ρ N) (Y N) ∧ GrW d gr (ρ N)) ∧
      ρ 0 = BreuilKisin.psh (g0 (E := E) (n := n)).toRingHom W0 ∧ (∀ N, BreuilKisin.psh (pi N).toRingHom (ρ (N + 1)) = ρ N) ∧
      ∀ N, (Y N).map (mx (p0 (E := E) (n := n) N)).R = Y0.map (mx (g0 (E := E) (n := n))).R := by
  let g : ∀ N, OE E →ₐ[ℤ_[l]] Q (MatrixPowerSeriesRing E n) N := fun N => (mq N).comp (BreuilKisin.PointClosedness.oR _)
  have G := fun N => (g1 f n h _ _ (g N) d ε gr γ X0 μ ⟨PadicHodge.W.fin_OE E, locO E⟩ hh).1 _ _ F0
  have e0 : g 0 = g0 := rfl
  obtain ⟨s, s0, hs⟩ := ex_seq (α := fun N => {q : (Γ l → GL (Fin n) (Q (MatrixPowerSeriesRing E n) N)) ×
      Matrix (Fin n) (Fin n) (AinfWithCoefficients l (Q (MatrixPowerSeriesRing E n) N)) //
      IsGradedFontaineLaffaille h d (fun a => (mx (g N)).R (ε a)) gr γ (GeneralLinearGroup.map (mq N).toRingHom Xs) μ q.1 q.2})
    (fun N q' q => BreuilKisin.psh (pi N).toRingHom q'.1.1 = q.1.1 ∧ q'.1.2.map (mx (pi N)).R = q.1.2)
    ⟨(BreuilKisin.psh (g0 (E := E) (n := n)).toRingHom W0, Y0.map (mx (g0 (E := E) (n := n))).R), by rw [x0, ← e0]; exact G 0⟩ fun N q => by
      obtain ⟨W, Y, H, e⟩ := (g1 f n h _ _ (pi N) d _ gr γ (GeneralLinearGroup.map (mq (N + 1)).toRingHom Xs) μ
        (finQ _ (N + 1)) hh).2 (Ideal.Quotient.factor_surjective
          (Ideal.pow_le_pow_right (by omega : N + 1 ≤ N + 1 + 1))) (ntQ _ N) (G (N + 1)).per
        (fun i j e => (congrArg (mq (N + 1)) (gx i j e)).trans (map_zero _)) q.1.1 q.1.2
        (by simp only [mx_R_mx_R_eq_comp]; exact q.2)
      exact ⟨⟨(W, Y), H⟩, e⟩
  refine ⟨fun N => (s N).1.1, fun N => (s N).1.2, fun N => ⟨(s N).2.fl, (s N).2.w⟩, by simp only [s0],
    fun N => (hs N).1, fun N => ?_⟩
  induction N with
  | zero => simp only [s0, p0_zero]; exact Matrix.ext fun i j => mx_id_R_apply _
  | succ N ih => beta_reduce at ih ⊢; rw [← ih, ← (hs N).2, ← p0_succ, matrix_map_map_algHom_comp]

theorem fam (p : ℕ) [Fact p.Prime] (g1 : GradedDataPushAndLift p) : GradedPowerSeriesFamily p := by
  intro f n h _ E _ d ε gr γ X0 μ W0 Y0 hh F0
  let x : Matrix (Fin n) (Fin n) (MatrixPowerSeriesRing E n).R := Matrix.of fun i j => BreuilKisin.PointClosedness.oR (MatrixPowerSeriesRing E n) (X0.val i j) +
    if γ i = γ j + 1 then xv i j else 0
  have hx : ∀ i j, x i j - BreuilKisin.PointClosedness.oR (MatrixPowerSeriesRing E n) (X0.val i j) ∈ maximalIdeal (MatrixPowerSeriesRing E n).R := fun i j => by
    simp only [x, Matrix.of_apply, add_sub_cancel_left]
    split_ifs
    exacts [xv_mem_maximalIdeal i j, zero_mem _]
  have u := unit_of (GeneralLinearGroup.map (BreuilKisin.PointClosedness.oR (MatrixPowerSeriesRing E n)).toRingHom X0) x hx
  obtain ⟨ρ, Y, F, r0, rs, ys⟩ := levels g1 hh F0 u.unit
    (fun i j e => by
      change x i j = 0
      simp [x, e, F0.x i j e])
    (Units.ext (Matrix.ext fun i j => Ideal.Quotient.eq.2 (by rw [zero_add, pow_one]; exact hx i j)))
  choose 𝒲 hW using fun g => exists_GL_of_compatible (fun N => ρ N g) fun N => congrFun (rs N) g
  have hc := fun N => (fLex p n h _ _ μ (finQ _ N) hh F0.fl.le).2.1 _ _ (F N).1
  have ent : ∀ N g i j, mq N ((𝒲 g).val i j) = (ρ N g).val i j := fun N g i j =>
    congrArg (fun M : GL (Fin n) (Q (MatrixPowerSeriesRing E n) N) => M.val i j) (hW g N)
  refine ⟨𝒲, fun a _ b _ => gl_ext fun N => ?_, fun g i j e => q_ext fun N => ?_, fun M => ?_, fun g i j => ?_,
    fun E' le w fd hw hm => ?_⟩
  · rw [map_mul, hW, hW, hW, (hc N).1 a trivial b trivial]
  · rw [ent, (F N).2 g i j e, map_zero]
  · obtain ⟨U, hU, e⟩ := (hc M).2.1 (M + 1)
    have p0 : ((p : Q (MatrixPowerSeriesRing E n) M)) ^ (M + 1) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk (maximalIdeal (MatrixPowerSeriesRing E n).R ^ (M + 1))), ← map_pow,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow (by simpa using (MatrixPowerSeriesRing E n).lam (p : LocalLiftingRing.OE E) (by simpa using LocalLiftingRing.norm_l (l := p))) _
    refine ⟨U, hU, fun g hg i j => Ideal.pow_le_pow_right (Nat.le_succ M) (Ideal.Quotient.eq.1 ?_)⟩
    obtain ⟨c, hc⟩ := e g hg trivial i j
    rw [p0, zero_mul, Matrix.sub_apply, sub_eq_zero, ← ent] at hc
    refine hc.trans ?_
    simp only [Matrix.one_apply]; split_ifs <;> simp
  · have := ent 0 g i j
    rw [r0] at this
    simpa using Ideal.Quotient.eq.1 this
  · have Fr := AinfFrobeniusEquations.IsFontaineLaffaille.map (rd E') (AinfFrobeniusEquations.IsFontaineLaffaille.map (inc le) F0.fl)
    have eX : GeneralLinearGroup.map (rd E').toRingHom (GeneralLinearGroup.map (inc le).toRingHom X0) =
        GeneralLinearGroup.map (rd E').toRingHom (GeneralLinearGroup.map w.toRingHom u.unit) :=
      Units.ext (Matrix.ext fun i j => (Ideal.Quotient.eq.2 (by
        have := hm _ (hx i j)
        rwa [map_sub, hw] at this)).symm)
    rw [eX] at Fr
    obtain ⟨ρs, Ys, Fs, e1, e2⟩ := ((fLex p n h (OE E') _ μ ⟨PadicHodge.W.fin_OE E', locO E'⟩ hh F0.fl.le).2.2 _
      (rd E')).2 Ideal.Quotient.mk_surjective
      (Ideal.Quotient.nontrivial_iff.2 (maximalIdeal.isMaximal _).ne_top) _ _ Fr
    obtain ⟨e, e3, e4⟩ := spec_app hh u.unit 𝒲 Y (fun N => by
      rw [show BreuilKisin.psh (mq N).toRingHom 𝒲 = ρ N from funext fun g => hW g N]; exact (F N).1) Y0 ys le w hw hm Fs e2
    refine ⟨_, ρs, Ys, e, fun i j => ?_, Fs, e1, e2, e3, e4⟩
    change w (x i j) = _
    simp only [x, Matrix.of_apply, map_add, hw]
    split_ifs
    exacts [rfl, by rw [map_zero]]
end TotallyRealModularity.FontaineLaffaille.m
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems TameTaylorWilesSystems.FontaineLaffailleLifts
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.m
attribute [local instance] BreuilKisin.PointClosedness.padicIntAlgebra₂
section
variable {p : ℕ} [Fact p.Prime] {f : ℕ} [NeZero f] {N n : ℕ} {B : Type} [CommRing B] {gr : Fin N → ZMod f}
  {b : Fin n → Fin N} {d : Γ p → ZMod f}
omit [NeZero f] in
theorem sub_mul (e : Enu gr b) (M M' : Matrix (Fin N) (Fin N) B)
    (h : (∀ i j, gr i ≠ gr j → M i j = 0) ∨ ∀ i j, gr i ≠ gr j → M' i j = 0) :
    (M * M').submatrix b b = M.submatrix b b * M'.submatrix b b := by
  ext i j
  simp only [submatrix_apply, mul_apply]
  refine (Fintype.sum_of_injective b e.1 _ _ (fun k hk => ?_) fun _ => rfl).symm
  have h0 : ∀ a, gr k ≠ gr (b a) := fun a ha => hk ((e.2 k).1 (ha.trans ((e.2 _).2 ⟨a, rfl⟩)))
  rcases h with h | h
  · rw [h _ _ (h0 i).symm, zero_mul]
  · rw [h _ _ (h0 j), mul_zero]
omit [NeZero f] in
theorem d_inv (hd : ∀ a b, d (a * b) = d a + d b) (g : Γ p) : d g⁻¹ = -d g := by
  have h1 : d 1 = 0 := by simpa using hd 1 1
  rw [eq_neg_iff_add_eq_zero, ← hd, inv_mul_cancel, h1]
omit [NeZero f] in
theorem deg0 {W : Γ p → GL (Fin N) B} (w : GrW d gr W) {g : Γ p} (hg : d g = 0) (i j) (h : gr i ≠ gr j) :
    (W g).val i j = 0 := w g i j (by rwa [hg, add_zero])
omit [NeZero f] in
theorem ex_blk (e : Enu gr b) {W : Γ p → GL (Fin N) B} (hW : BreuilKisin.Hom ⊤ W)
    (w : GrW d gr W) : ∃ τ, Blk d b W τ := by
  have h1 : W 1 = 1 := by simpa using hW 1 trivial 1 trivial
  have : ∀ g, ∃ t : GL (Fin n) B, d g = 0 → t.val = (W g).val.submatrix b b := fun g => by
    by_cases hg : d g = 0
    · have : (W g).val.submatrix b b * (W g⁻¹).val.submatrix b b = 1 := by
        rw [← sub_mul e _ _ (.inl (deg0 w hg)), ← Units.val_mul, ← hW _ trivial _ trivial, mul_inv_cancel, h1]
        exact submatrix_one _ e.1
      exact ⟨⟨_, _, this, mul_eq_one_comm.1 this⟩, fun _ => rfl⟩
    · exact ⟨1, fun h => (hg h).elim⟩
  choose τ hτ using this
  exact ⟨τ, hτ⟩
end
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
def IsIntegralLocalPoint {E E' : PadicCoeffField l} (le : E ≤ E') (T : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (w : T.R →ₐ[ℤ_[l]] OE E') : Prop :=
  (∀ a, w (BreuilKisin.PointClosedness.oR T a) = inc le a) ∧ ∀ s ∈ maximalIdeal T.R, w s ∈ maximalIdeal (OE E')

theorem alg_of {E E' : PadicCoeffField l} (le : E ≤ E') (T : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (w : T.R →+* OE E')
    (hw : ∀ o : LocalLiftingRing.OE E, ((w (algebraMap _ _ o) : OE E') : Ql l) = o) :
    ∃ w' : T.R →ₐ[ℤ_[l]] OE E', (∀ s, w' s = w s) ∧ IsIntegralLocalPoint le T w' :=
  ⟨{ w with commutes' := fun a => Subtype.ext (hw (BreuilKisin.PointClosedness.eO E (algebraMap ℤ_[l] (OE E) a))) }, fun _ => rfl,
    fun a => Subtype.ext (hw (BreuilKisin.PointClosedness.eO E a)), fun s hs => mem_maximalIdeal_iff_norm_lt_one₂.2
      (LocalLiftingRing.pt_lt ({ (OE E').val.toRingHom.comp w with commutes' := hw } : PolarisedDeformation.Pt T) hs)⟩

structure IsVersalAdmissibleFamily (H : Subgroup (Γ l)) (h : ℕ) {E : PadicCoeffField l} [FiniteDimensional ℚ_[l] E] (ρ0 : Γ l → GL (Fin n) (OE E)) {N : ℕ}
    (τ : Γ l → GL (Fin n) (MatrixPowerSeriesRing E N).R) : Prop where
  hom : BreuilKisin.Hom H τ
  cts : ∀ M : ℕ, ∃ U : Subgroup (Γ l), IsOpen (U : Set (Γ l)) ∧ ∀ g ∈ U, g ∈ H → ∀ i j,
    ((τ g).val - 1) i j ∈ maximalIdeal (MatrixPowerSeriesRing E N).R ^ M
  red : ∀ g ∈ H, ∀ i j, (τ g).val i j - BreuilKisin.PointClosedness.oR (MatrixPowerSeriesRing E N) ((ρ0 g).val i j) ∈ maximalIdeal (MatrixPowerSeriesRing E N).R
  img : ∀ (E' : PadicCoeffField l) (le : E ≤ E') w, FiniteDimensional ℚ_[l] E' → IsIntegralLocalPoint le (MatrixPowerSeriesRing E N) w →
    IsRepL H (toL (BreuilKisin.psh w.toRingHom τ)) ∧ BreuilKisin.IsCrystallineWithBasis H (BreuilKisin.psh w.toRingHom τ) h
  sub : ∀ (E' : PadicCoeffField l) (le : E ≤ E') (ρ : Γ l → GL (Fin n) (OE E')), FiniteDimensional ℚ_[l] E' → IsRepL H (toL ρ) →
    BreuilKisin.IsCrystallineWithBasis H ρ h → (∀ g ∈ H, ∀ i j, (ρ g).val i j - inc le ((ρ0 g).val i j) ∈ maximalIdeal (OE E')) →
    ∃ w, IsIntegralLocalPoint le (MatrixPowerSeriesRing E N) w ∧ ∃ B : GL (Fin n) (OE E'), One B ∧ ∀ g ∈ H, ρ g = B * BreuilKisin.psh w.toRingHom τ g * B⁻¹

theorem exists_isVersalAdmissibleFamily (he : UnramifiedPeriods l) (g1 : GradedDataPushAndLift l) (g2 : GradedRepHasGradedData l) (g3 : GradedBasisReduction l) (hi : GradedInduction l) (hf : GradedPowerSeriesFamily l) (H : Subgroup (Γ l))
    (o : IsOpen (H : Set (Γ l))) (ine : ∀ g, Deg g 0 0 → g ∈ H) : ∃ E1 : PadicCoeffField l, FiniteDimensional ℚ_[l] E1 ∧
    ∀ (E : PadicCoeffField l) [FiniteDimensional ℚ_[l] E] (h : ℕ) (ρ0 : Γ l → GL (Fin n) (OE E)), E1 ≤ E → 4 * h + 7 ≤ l →
      IsRepL H (toL ρ0) → BreuilKisin.IsCrystallineWithBasis H ρ0 h → ∃ (N : ℕ) (τ : Γ l → GL (Fin n) (MatrixPowerSeriesRing E N).R), IsVersalAdmissibleFamily H h ρ0 τ := by
  obtain ⟨f, _, d, E1, ε1, fd1, p1, sd, hH⟩ := he.1 H o ine
  refine ⟨E1, fd1, fun E fd h ρ0 le1 hl r0 a0 => ?_⟩
  have hh : h + 2 ≤ l := by omega
  obtain ⟨ε, pe⟩ : ∃ ε : ZMod f → AinfWithCoefficients l (OE E), Per d ε := ⟨_, he.2 f _ _ (inc le1) d ε1 p1⟩
  obtain ⟨N, e, s, ds, -, en, I1, I2⟩ := hi f n d H pe.add sd hH o
  obtain ⟨W0, i0, w0, b0, rW0, aW0⟩ := I1 E ρ0 h ε fd pe r0 a0
  obtain ⟨X1, μ1, Y1, F1⟩ := fLess' l N h E W0 fd hl rW0 aW0
  obtain ⟨γ, X0, μ, Y0, F0⟩ := g2 f N h E d ε _ X1 μ1 W0 Y1 fd hl pe F1 w0
  obtain ⟨𝒲, wh, wg, wc, wr, wp⟩ := hf f N h E d ε _ γ X0 μ W0 Y0 hh F0
  obtain ⟨τ, bτ⟩ := ex_blk en wh wg
  have gw : ∀ {E' : PadicCoeffField l} (w : (MatrixPowerSeriesRing E N).R →ₐ[ℤ_[l]] OE E'), GrW d (fun i => (e i).1) (BreuilKisin.psh w.toRingHom 𝒲) ∧
      Blk d (fun i => e.symm (0, i)) (BreuilKisin.psh w.toRingHom 𝒲) (BreuilKisin.psh w.toRingHom τ) := fun w =>
    ⟨fun g i j hij => (congrArg w (wg g i j hij)).trans (map_zero w),
      fun g hg => Matrix.ext fun i j => congrArg w (congrFun (congrFun (bτ g hg) i) j)⟩
  refine ⟨N, τ, fun a ha b hb => Units.ext ?_, fun M => ?_, fun g hg i j => ?_, fun E' le w fd' hw => ?_,
    fun E' le ρ fd' r a cg => ?_⟩
  · rw [Units.val_mul, bτ _ ((hH _).1 (mul_mem ha hb)), bτ _ ((hH _).1 ha), bτ _ ((hH _).1 hb),
      wh a trivial b trivial, Units.val_mul, sub_mul en _ _ (.inl (deg0 wg ((hH _).1 ha)))]
  · obtain ⟨U, hU, c⟩ := wc M
    refine ⟨U, hU, fun g hg hg' i j => ?_⟩
    rw [bτ g ((hH _).1 hg'), ← submatrix_one _ en.1]
    exact c g hg _ _
  · rw [bτ g ((hH _).1 hg), b0 g ((hH _).1 hg)]
    exact wr g _ _
  · obtain ⟨X, ρs, Ys, c, -, Fs, -, -, -, hc⟩ := wp E' le w fd' hw.1 hw.2
    have F := AinfFrobeniusEquations.IsFontaineLaffaille.conj Fs c
    rw [← funext hc] at F
    exact I2 E' _ _ h X μ _ fd' hh F (gw w).1 (gw w).2
  · have F0' := (g1 f N h _ _ (inc le) d ε _ γ X0 μ ⟨PadicHodge.W.fin_OE E, locO E⟩ hh).1 _ _ F0
    obtain ⟨W, iW, gW, bW, rW, aW⟩ := I1 E' ρ h _ fd' F0'.per r a
    obtain ⟨X2, μ2, Y2, F2⟩ := fLess' l N h E' W fd' hl rW aW
    obtain ⟨γ', X3, μ3, Y3, F3⟩ := g2 f N h E' d _ _ X2 μ2 W Y2 fd' hl F0'.per F2 gW
    obtain ⟨X', gX, cX, key⟩ := g3 f N h E' d _ _ γ γ' _ X3 μ μ3 _ _ W Y3 fd' hl F0' F3
      (funext fun g => Units.ext (Matrix.ext fun i j => Ideal.Quotient.eq.2 (by
        change (W g).val i j - inc le ((W0 g).val i j) ∈ _
        rw [iW, i0]
        split_ifs with hij
        · refine cg _ ((hH _).2 ?_) _ _
          rw [pe.add, pe.add, d_inv pe.add, ds, ds, hij]; ring
        · simp)))
    obtain ⟨w1, hX, hO⟩ := (psPt l E fd (Fin N × Fin N)).2 E'
      (fun ij => X'.val ij.1 ij.2 - inc le (X0.val ij.1 ij.2)) le fd' fun ij => mem_maximalIdeal_iff_norm_lt_one₂.1 (cX ij.1 ij.2)
    obtain ⟨w, ew, hw⟩ := alg_of le (MatrixPowerSeriesRing E N) w1 hO
    obtain ⟨X, ρs, Ys, c, eX, Fs, rs, ys, c1, hc⟩ := wp E' le w fd' hw.1 hw.2
    obtain rfl : X = X' := Units.ext (Matrix.ext fun i j => by
      rw [eX]
      split_ifs with hij
      · exact (congrArg (_ + ·) ((ew _).trans (hX (i, j)))).trans (add_sub_cancel _ _)
      · rw [gX i j hij, F0.x i j hij]; simp)
    obtain ⟨c', c2, hc'⟩ := key ρs Ys Fs rs ys
    obtain ⟨C, hC⟩ : ∃ C, C = c'⁻¹ * c⁻¹ := ⟨_, rfl⟩
    have B1 : One C := by
      rw [One, one_mod] at c1 c2 ⊢
      rw [hC, map_mul, map_inv, map_inv, c1, c2, inv_one, one_mul]
    have B2 : ∀ i j, (C.val.submatrix (fun i => e.symm (0, i)) (fun i => e.symm (0, i)) - 1) i j ∈
        maximalIdeal (OE E') := fun i j => by
      rw [← submatrix_one _ en.1]; exact B1 _ _
    refine ⟨w, hw, (unit_of 1 _ B2).unit, B2, fun g hg => eq_mul_inv_of_mul_eq (Units.ext ?_)⟩
    have : W g * C = C * BreuilKisin.psh w.toRingHom 𝒲 g := by
      rw [hC, hc, show ρs g = c' * W g * c'⁻¹ from eq_mul_inv_of_mul_eq (hc' g)]; group
    have h0 := (hH g).1 hg
    rw [Units.val_mul, Units.val_mul, bW g h0, (gw w).2 g h0, IsUnit.unit_spec, ← sub_mul en _ _ (.inl (deg0 gW h0)),
      ← sub_mul en _ _ (.inr (deg0 (gw w).1 h0)), ← Units.val_mul, this, Units.val_mul]

variable {k : Fld} {P : Ideal Zb} {j : Qb →+* Ql l} {h : ℕ} {σ : Rep n (Ol l)}
theorem toAd (hj : Ind j P) (hb : Box n h k P σ) (E0 : PadicCoeffField l) (fd0 : FiniteDimensional ℚ_[l] E0) :
    ∃ (E : PadicCoeffField l) (ρ : Γ l → GL (Fin n) (OE E)), E0 ≤ E ∧ FiniteDimensional ℚ_[l] E ∧
      (∀ g ∈ localGaloisComap j k P, toL ρ g = localPullbackRep j σ g) ∧ IsRepL (localGaloisComap j k P) (toL ρ) ∧ BreuilKisin.IsCrystallineWithBasis (localGaloisComap j k P) ρ h := by
  obtain ⟨hc, M, hM, hbd⟩ := hb
  have c := hc.2 j hj
  obtain ⟨E, ρ, le, fd, e⟩ := (trans l).fld n _ (localPullbackRep j σ) c.1 (Fr.integral_pullback₄ σ _) E0 fd0
  have r := local_properties_restrict_iso (local_admissibility_laws l) c.1.1 le_rfl (ρ := localPullbackRep j σ) (ρ' := toL ρ) (X := 1) (by simpa using e)
  have c' := r.1 c
  refine ⟨E, ρ, le, fd, e, c'.1, (BreuilKisin.int' l E n h _ ρ fd c'.1).2 ⟨c', fun γ i hi => ?_⟩⟩
  have w := ((r.2.2.2.1 ((local_admissibility_laws l).hodgeTateOfDeRham _ _ _ (hM.2 j hj).1)).2 _ _).1 (hM.ht hj γ)
  exact hbd _ (LarsenPink.Ind.gal hj γ) i (Multiset.count_ne_zero.1 (by rw [w i]; exact hi))

theorem ofAd (a : LocalLiftingRing.At l k P) (hj : Ind j P) {E : PadicCoeffField l} (fd : FiniteDimensional ℚ_[l] E)
    {ρ : Γ l → GL (Fin n) (OE E)} (r0 : IsRepL (localGaloisComap j k P) (toL ρ)) (ad : BreuilKisin.IsCrystallineWithBasis (localGaloisComap j k P) ρ h)
    (X : GL (Fin n) (Qp l)) (e : ∀ g ∈ localGaloisComap j k P, localPullbackRep j σ g = X * toL ρ g * X⁻¹) : Box n h k P σ := by
  have := a.1
  obtain ⟨c, w⟩ := (BreuilKisin.int' l E n h _ ρ fd r0).1 ad
  have r := local_properties_restrict_iso (local_admissibility_laws l) c.1.1 le_rfl e
  have cr := cris_one (local_admissibility_laws l) hj a.1 (r.1 c)
  obtain ⟨M, hM⟩ := exists_deRham_weights (local_admissibility_laws l) a fun j' h' => (local_admissibility_laws l).cris_dR _ _ _ (cr.2 j' h')
  refine ⟨cr, M, hM, fun j' h' x hx => ?_⟩
  obtain ⟨γ, eγ⟩ := LarsenPink.exists_gal hj.max hj h'
  obtain rfl : (γ : Qp l →+* Qp l).comp j = j' := RingHom.ext eγ
  have w' := ((r.2.2.2.1 ((local_admissibility_laws l).hodgeTateOfDeRham _ _ _ ((local_admissibility_laws l).cris_dR _ _ _ c))).2 _ _).2 (hM.ht hj γ)
  exact w γ x (by rw [← w' x]; exact Multiset.count_ne_zero.2 hx)
end TotallyRealModularity.FontaineLaffaille.m
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems TameTaylorWilesSystems.FontaineLaffailleLifts
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.m
attribute [local instance] BreuilKisin.PointClosedness.padicIntAlgebra₂
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
theorem one_iff {B : Type} [CommRing B] (I : Ideal B) (M : GL (Fin n) B) :
    (∀ i j, (M.val - 1) i j ∈ I) ↔ GeneralLinearGroup.map (Ideal.Quotient.mk I) M = 1 := by
  rw [← map_one (GeneralLinearGroup.map (Ideal.Quotient.mk I)), Units.ext_iff, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => Ideal.Quotient.eq.symm

abbrev S2 (E : PadicCoeffField l) [FiniteDimensional ℚ_[l] E] (N n : ℕ) : LocalLiftingRing.CompleteNoetherianLocalAlgebra E :=
  LocalLiftingRing.A.mvPowerSeriesCompleteLocal (inferInstance : FiniteDimensional ℚ_[l] E) ((Fin N × Fin N) ⊕ (Fin n × Fin n))
variable {E : PadicCoeffField l} [FiniteDimensional ℚ_[l] E] {N : ℕ}

theorem exists_point_map_eq : ∃ (ix : (MatrixPowerSeriesRing E N).R →ₐ[LocalLiftingRing.OE E] (S2 E N n).R) (c : GL (Fin n) (S2 E N n).R),
    (∀ i j, (c.val - 1) i j ∈ maximalIdeal (S2 E N n).R) ∧
    ∀ (E' : PadicCoeffField l) (le : E ≤ E') (w : (MatrixPowerSeriesRing E N).R →ₐ[ℤ_[l]] OE E') (B : GL (Fin n) (OE E')), FiniteDimensional ℚ_[l] E' →
      IsIntegralLocalPoint le (MatrixPowerSeriesRing E N) w → One B → ∃ z : PolarisedDeformation.Pt (S2 E N n), (∀ s, z (ix s) = (w s : OE E')) ∧
        GeneralLinearGroup.map z.toRingHom c = GeneralLinearGroup.map (OE E').val.toRingHom B := by
  obtain ⟨ix, hix⟩ := TameTaylorWilesSystems.TameRingComponents.exists_mvPowerSeries_algHom_X_eq (Fin N × Fin N) (S2 E N n) (fun i => MvPowerSeries.X (Sum.inl i))
    fun i => TameTaylorWilesSystems.TameRingComponents.X_max _ _
  obtain ⟨y, hy⟩ : ∃ y : Matrix (Fin n) (Fin n) (S2 E N n).R, ∀ i j, y i j = MvPowerSeries.X (Sum.inr (i, j)) :=
    ⟨_, fun _ _ => rfl⟩
  have ym : ∀ i j, (1 + y - 1) i j ∈ maximalIdeal (S2 E N n).R := fun i j => by
    rw [add_sub_cancel_left, hy]; exact TameTaylorWilesSystems.TameRingComponents.X_max _ _
  refine ⟨ix, (unit_of 1 _ ym).unit, ym, fun E' le w B fd hw hB => ?_⟩
  obtain ⟨w2, hX, hO⟩ := (psPt l E inferInstance ((Fin N × Fin N) ⊕ (Fin n × Fin n))).2 E'
    (Sum.elim (fun i => w (MvPowerSeries.X i)) fun ij => (B.val - 1) ij.1 ij.2) le fd (by
      rintro (i | i)
      · exact mem_maximalIdeal_iff_norm_lt_one₂.1 (hw.2 _ (TameTaylorWilesSystems.TameRingComponents.X_max _ i))
      · exact mem_maximalIdeal_iff_norm_lt_one₂.1 (hB i.1 i.2))
  let z : PolarisedDeformation.Pt (S2 E N n) := { (OE E').val.toRingHom.comp w2 with commutes' := hO }
  let z' : PolarisedDeformation.Pt (MatrixPowerSeriesRing E N) := { (OE E').val.toRingHom.comp w.toRingHom with
    commutes' := fun o => congrArg Subtype.val (hw.1 ((BreuilKisin.PointClosedness.eO E).symm o)) }
  have e : z.comp ix = z' := TameTaylorWilesSystems.TameRingComponents.mvPowerSeries_point_ext inferInstance fun i => by
    change ((w2 (ix (MvPowerSeries.X i)) : OE E') : Ql l) = _
    rw [hix, hX]; rfl
  refine ⟨z, fun s => DFunLike.congr_fun e s, Units.ext (Matrix.ext fun i j => congrArg Subtype.val ?_)⟩
  change w2 ((1 + y) i j) = B.val i j
  have : w2 (y i j) = (B.val - 1) i j := (congrArg w2 (hy i j)).trans (hX _)
  rw [Matrix.add_apply, map_add, this, Matrix.sub_apply]
  simp only [Matrix.one_apply]; split_ifs <;> simp

variable {k : Fld} {P : Ideal Zb} {j : Qb →+* Ql l} {h : ℕ}
theorem rg (hj : Ind j P) {g : G} (hg : g ∈ loc k P) : res j (Function.invFun (res j) g) = g :=
  Function.invFun_eq (by
    have : g ∈ (res j).range := by rw [(trans l).range P j hj]; exact hg.1
    exact this)

theorem cong {ρb : Rep n (kl l)} {σ1 σ2 : Rep n (Ol l)} (h1 : σ1 ∈ LocalLiftingRing.Lifts (loc k P) ρb)
    (h2 : σ2 ∈ LocalLiftingRing.Lifts (loc k P) ρb) {g} (m : g ∈ loc k P) (a b : Fin n) :
    ‖(((σ1 g).val a b : Ol l) : Ql l) - ((σ2 g).val a b : Ol l)‖ < 1 :=
  norm_red (congrArg (fun M : GL (Fin n) (kl l) => M.val a b) ((h1.2 _ m).trans (h2.2 _ m).symm))

theorem ex_f {E0 : LocalLiftingRing.Cf l} (hle : E0 ≤ E) (a : LocalLiftingRing.At l k P) (hj : Ind j P) {ρb : Rep n (kl l)} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E0}
    {ρ : Rep n R.R} (fd0 : FiniteDimensional ℚ_[l] E0) (u : LocalLiftingRing.IsUniv E0 (loc k P) ρb R ρ)
    {σ0 : Rep n (Ol l)} (l0 : σ0 ∈ LocalLiftingRing.Lifts (loc k P) ρb) {ρ0 : Γ l → GL (Fin n) (OE E)}
    (e0 : ∀ γ ∈ localGaloisComap j k P, toL ρ0 γ = localPullbackRep j σ0 γ) {τ : Γ l → GL (Fin n) (MatrixPowerSeriesRing E N).R} (F : IsVersalAdmissibleFamily (localGaloisComap j k P) h ρ0 τ)
    (T : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ix : (MatrixPowerSeriesRing E N).R →ₐ[LocalLiftingRing.OE E] T.R) (c : GL (Fin n) T.R)
    (hc : ∀ i j, (c.val - 1) i j ∈ maximalIdeal T.R) : ∃ f : R.R →+* T.R, (∀ o : LocalLiftingRing.OE E0, f (algebraMap _ R.R o) =
      algebraMap (LocalLiftingRing.OE E) T.R (Subring.inclusion (integers_mono₃ hle) o)) ∧ ∀ γ ∈ localGaloisComap j k P,
      GeneralLinearGroup.map f (ρ (res j γ)) = c * GeneralLinearGroup.map ix.toRingHom (τ γ) * c⁻¹ := by
  letI : Algebra (LocalLiftingRing.OE E0) T.R := ((algebraMap (LocalLiftingRing.OE E) T.R).comp (Subring.inclusion (integers_mono₃ hle))).toAlgebra
  have m : ∀ g ∈ loc k P, Function.invFun (res j) g ∈ localGaloisComap j k P := fun g hg => by
    change res j _ ∈ loc k P
    rwa [rg hj hg]
  obtain ⟨f, -, hf⟩ := (LocalLiftingRing.extendedUniversalProperty_holds l n E0 _ ρb R ρ fd0 (LocalLiftingRing.goodLoc l k P Fact.out a.1 a.2.1).1 u).2 T.R
    (maximalIdeal T.R) (fun g => c * GeneralLinearGroup.map ix.toRingHom (τ (Function.invFun (res j) g)) * c⁻¹)
    T.complete (fun o ho => T.lam _ (by simpa using ho)) ⟨fun a ha b hb => by
      simp only [invFun_mul hj ha hb, F.hom _ (m a ha) _ (m b hb), map_mul]; group, fun M => by
      obtain ⟨U, hU, e⟩ := F.cts (M + 1)
      obtain ⟨k', -, fk', hk'⟩ := ((trans l).op P j k hj a.1).2.2 U hU
      refine ⟨Gal k', (IntermediateField.fixingSubgroup_isOpen k').mem_nhds (one_mem _), fun g hg hH => ?_⟩
      have hU : Function.invFun (res j) g ∈ U := hk' (show res j _ ∈ loc k' P by
        rw [rg hj hH]; exact ⟨hH.1, hg⟩)
      have h1 := (one_iff (maximalIdeal T.R ^ M) (GeneralLinearGroup.map ix.toRingHom (τ (Function.invFun (res j) g)))).1
        fun i i' => by
          have : ix _ ∈ _ := Ideal.pow_le_pow_right (Nat.le_succ M) (le_comap ix M (e _ hU (m g hH) i i'))
          rw [Matrix.sub_apply, map_sub] at this
          have e1 : ix ((1 : Matrix (Fin n) (Fin n) _) i i') = (1 : Matrix (Fin n) (Fin n) _) i i' := by
            simp only [Matrix.one_apply]; split_ifs <;> simp
          rw [e1] at this
          exact this
      rw [one_iff, map_mul, map_mul, h1, map_inv, mul_one, mul_inv_cancel], fun g hg a b => by
      obtain ⟨o, -, ho⟩ := u.1.red g hg a b
      refine ⟨o, Ideal.Quotient.eq.1 ?_, ho⟩
      have e1 : GeneralLinearGroup.map (Ideal.Quotient.mk (maximalIdeal T.R))
          (c * GeneralLinearGroup.map ix.toRingHom (τ (Function.invFun (res j) g)) * c⁻¹) = GeneralLinearGroup.map
          (Ideal.Quotient.mk _) (GeneralLinearGroup.map ix.toRingHom (τ (Function.invFun (res j) g))) := by
        rw [map_mul, map_mul, map_inv, (one_iff _ c).1 hc, one_mul, inv_one, mul_one]
      refine (congrArg (fun M : GL (Fin n) (T.R ⧸ maximalIdeal T.R) => M.val a b) e1).trans (Ideal.Quotient.eq.2 ?_)
      have h2 := LocalLiftingRing.A.map_max ix (F.red _ (m g hg) a b)
      rw [map_sub] at h2
      have h3 := T.lam (BreuilKisin.PointClosedness.eO E ((ρ0 (Function.invFun (res j) g)).val a b) - Subring.inclusion (integers_mono₃ hle) o) (by
        have h1 : (((ρ0 _).val a b : OE E) : Ql l) = (((σ0 (res j _)).val a b : Ol l) : Ql l) :=
          congrArg (fun M : GL (Fin n) (Ql l) => M.val a b) (e0 _ (m g hg))
        rw [rg hj hg] at h1
        change ‖((ρ0 _).val a b : Qp l) - (o : Ql l)‖ < 1
        rw [h1, ← norm_neg, neg_sub]
        exact norm_red (x := Subring.inclusion (show LocalLiftingRing.OE E0 ≤ (Ol l).toSubring from inf_le_right) o)
          (ho.trans (congrArg (fun M : GL (Fin n) (kl l) => M.val a b) (l0.2 g hg)).symm))
      rw [map_sub] at h3
      rw [← ix.commutes] at h3
      have h4 := (sub_add_sub_cancel _ _ _).subst (motive := (· ∈ maximalIdeal T.R)) (add_mem h2 h3)
      exact h4⟩
  refine ⟨f, fun o => f.commutes o, fun γ hγ => ?_⟩
  have := hf _ hγ
  rw [invFun_res] at this
  exact this
end TotallyRealModularity.FontaineLaffaille.m
namespace TotallyRealModularity.FontaineLaffaille
attribute [local instance] BreuilKisin.PointClosedness.padicIntAlgebra₂
theorem fam (p : ℕ) [Fact p.Prime] (g1 : GradedDataPushAndLift p) : GradedPowerSeriesFamily p := m.fam p g1

theorem fontaineLaffailleUnramOfInduction_holds : FontaineLaffailleUnramOfInduction := by
  intro hyp n h l _ E0 k P ρb R ρ Z hl a hi fd0 u hZ hne
  obtain ⟨he, g1, g2, g3, i2, fa⟩ := hyp l
  obtain ⟨j, hj⟩ := ex_j a
  obtain ⟨y0, hy0⟩ := hne
  rw [hZ] at hy0
  obtain ⟨σ0, hy0, b0⟩ := hy0
  have l0 := ((LocalLiftingRing.ptInt l E0 R y0 fd0).2.2 n _ ρb ρ u.1).2 σ0 hy0
  obtain ⟨E1, fd1, H⟩ := m.exists_isVersalAdmissibleFamily (n := n) he g1 g2 g3 i2 fa (localGaloisComap j k P) ((trans l).op P j k hj a.1).1 fun g hg =>
    ⟨by
      have : res j g ∈ (res j).range := ⟨g, rfl⟩
      rwa [(trans l).range P j hj] at this, hi (((trans l).ine P j g hj).2 hg)⟩
  obtain ⟨E, ρ0, le, fd, e0, r0, a0⟩ := m.toAd hj b0 (E0 ⊔ E1 : PadicCoeffField l) (IntermediateField.finiteDimensional_sup _ _)
  have hle : E0 ≤ E := le_sup_left.trans le
  obtain ⟨N, τ, F⟩ := H E h ρ0 (le_sup_right.trans le) hl r0 a0
  obtain ⟨ix, c, hc, pts⟩ := m.exists_point_map_eq (E := E) (N := N) (n := n)
  obtain ⟨f, hfO, hf⟩ := m.ex_f hle a hj fd0 u l0 e0 F _ ix c hc
  let pt : PolarisedDeformation.Pt (m.S2 E N n) → PolarisedDeformation.Pt R := fun z => { z.toRingHom.comp f with
    commutes' := fun o => (congrArg z (hfO o)).trans (z.commutes _) }
  have key : ∀ (z : PolarisedDeformation.Pt (m.S2 E N n)) (E' : PadicCoeffField l) (w : (MatrixPowerSeriesRing E N).R →ₐ[ℤ_[l]] OE E'), (∀ s, z (ix s) = (w s : OE E')) →
      ∀ γ ∈ localGaloisComap j k P, LocalLiftingRing.push (pt z : R.R →+* Ql l) ρ (res j γ) = GeneralLinearGroup.map z.toRingHom c *
        toL (BreuilKisin.psh w.toRingHom τ) γ * (GeneralLinearGroup.map z.toRingHom c)⁻¹ := fun z E' w e γ hγ => by
    have e1 := congrArg (GeneralLinearGroup.map z.toRingHom) (hf γ hγ)
    have e2 : GeneralLinearGroup.map z.toRingHom (GeneralLinearGroup.map ix.toRingHom (τ γ)) =
      toL (BreuilKisin.psh w.toRingHom τ) γ := Units.ext (Matrix.ext fun _ _ => e _)
    rw [map_mul, map_mul, map_inv, e2] at e1
    exact Eq.trans (Units.ext (Matrix.ext fun _ _ => rfl)) e1
  refine gIrrPull l E0 E hle R (m.S2 E N n) f Z hfO (PolarisedDeformation.ca2.ps_irr inferInstance _) (fun z => ?_) fun y hy => ?_
  · obtain ⟨E', w1, le', fd', hw⟩ := (psPt l E inferInstance _).1 z
    obtain ⟨w, ew, pw⟩ := m.alg_of le' (MatrixPowerSeriesRing E N) (w1.comp ix.toRingHom) fun o =>
      (hw _).trans ((z.comp ix).commutes o)
    obtain ⟨σ, hσ⟩ := ((LocalLiftingRing.ptInt l E0 R (pt z) fd0).2.2 n _ ρb ρ u.1).1
    obtain ⟨r, ad⟩ := F.img E' le' w fd' pw
    exact ⟨pt z, by
      rw [hZ]
      exact ⟨σ, hσ, m.ofAd a hj fd' r ad _ fun γ hγ => (hσ _ hγ).symm.trans
        (key z E' w (fun s => by rw [ew]; exact (hw _).symm) γ hγ)⟩, fun r => rfl⟩
  · rw [hZ] at hy
    obtain ⟨σ, hσ, hb⟩ := hy
    have l1 := ((LocalLiftingRing.ptInt l E0 R y fd0).2.2 n _ ρb ρ u.1).2 σ hσ
    obtain ⟨E', ρ', le', fd', e1, r1, a1⟩ := m.toAd hj hb E fd
    obtain ⟨w, pw, B, hB, eB⟩ := F.sub E' le' ρ' fd' r1 a1 fun g hg a b => mem_maximalIdeal_iff_norm_lt_one₂.2 (by
      have h0 : (((ρ0 g).val a b : OE E) : Ql l) = _ := congrArg (fun M : GL (Fin n) (Ql l) => M.val a b) (e0 g hg)
      have h1 : (((ρ' g).val a b : OE E') : Ql l) = _ := congrArg (fun M : GL (Fin n) (Ql l) => M.val a b) (e1 g hg)
      change ‖(((ρ' g).val a b : OE E') : Ql l) - (((ρ0 g).val a b : OE E) : Ql l)‖ < 1
      rw [h0, h1]
      exact m.cong l1 l0 hg a b)
    obtain ⟨z, z1, z2⟩ := pts E' le' w B fd' pw hB
    refine ⟨z, DFunLike.congr_fun (pointDeterminedByRep_holds l n E0 (loc k P) ρb R ρ fd0 (LocalLiftingRing.goodLoc l k P Fact.out a.1 a.2.1).1 u y (pt z)
      fun g hg => ?_)⟩
    obtain ⟨γ, rfl⟩ : ∃ γ, res j γ = g := ⟨_, m.rg hj hg⟩
    rw [key z E' w z1 γ hg, z2, hσ _ hg]
    refine (e1 γ hg).symm.trans ?_
    rw [toL, toL, eB γ hg, map_mul, map_mul, map_inv]
end TotallyRealModularity.FontaineLaffaille
end
end
