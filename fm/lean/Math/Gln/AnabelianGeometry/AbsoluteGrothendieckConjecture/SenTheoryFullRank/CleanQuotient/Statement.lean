import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Statements.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.Statements.VanishingClauses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.Defs

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.U

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology

noncomputable section

open Classical

section Quot

variable (p : ℕ) [Fact p.Prime]

def appendAdditiveForms {V : Type} [AddCommGroup V] {d f : ℕ} (c : Fin (d + 1) → (V →+ ℂ_[p]))
    (nu : Fin f → (V →+ ℂ_[p])) : Fin (d + f + 1) → (V →+ ℂ_[p]) :=
  fun j => Fin.append c nu (Fin.cast (by omega) j)

structure hodgeTateQuotient (d f e e'' : ℕ) where
  actA : padicInertiaSubgroup p →* (padicRationalSpace p (d + f + 1 + (e + e'')) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + f + 1 + (e + e'')))
  c : Fin (d + 1) → (padicRationalSpace p (d + f + 1 + (e + e'')) →+ ℂ_[p])
  nu : Fin f → (padicRationalSpace p (d + f + 1 + (e + e'')) →+ ℂ_[p])
  upb : Fin e → (padicRationalSpace p (d + f + 1 + (e + e'')) →+ ℂ_[p])
  upp : Fin e'' → (padicRationalSpace p (d + f + 1 + (e + e'')) →+ ℂ_[p])
  htA : isHodgeTateDatum p (d + f) (e + e'') actA (appendAdditiveForms p c nu) (Fin.append upb upp)
  actB : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))
  cb : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])
  upB : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])
  htB : isHodgeTateDatum p d e actB cb upB
  q : padicRationalSpace p (d + f + 1 + (e + e'')) →ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)
  q_lat : ∀ a : padicRationalSpace p (d + f + 1 + (e + e'')), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖q a i‖ ≤ 1
  q_onto : ∀ b : padicRationalSpace p (d + 1 + e), (∀ i, ‖b i‖ ≤ 1) →
    ∃ a, (∀ i, ‖a i‖ ≤ 1) ∧ q a = b
  q_equiv : ∀ σ a, q (actA σ a) = actB σ (q a)
  c_eq : ∀ j a, c j a = cb j (q a)
  upb_eq_comp : ∀ l a, upb l a = upB l (q a)

end Quot

section Sub

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d' e' : ℕ} {act' : padicInertiaSubgroup p →* (padicRationalSpace p (d' + 1 + e') ≃ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e'))}
    {c' : Fin (d' + 1) → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])} {up' : Fin e' → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S} {h : ℕ}

def taylorSeriesAtPoint (z : Fin h → ℂ_[p]) (f : padicComplexPowerSeries p h) : padicComplexPowerSeries p h :=
  fun I => AbsoluteGrothendieck.MultivariableSenOperator.J.taylorCoeffAt z f I

def torsionSubstVar (O : baseLyingOverHodgeTateDatum d' e' act' c' up' S) (Y : leafFunctionData S L)
    (q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')) (ze : Fin h → ℂ_[p]) : Fin h → S.PS :=
  fun i => C (O.io (ze i)) * (Y.ua (q (Pi.single i 1) ∘ Fin.cast O.hh) - 1)

def torsionPullbackCp (O : baseLyingOverHodgeTateDatum d' e' act' c' up' S) (Y : leafFunctionData S L)
    (q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')) (ze : Fin h → ℂ_[p]) (f : padicComplexPowerSeries p h) : S.PS :=
  MvPowerSeries.subst (torsionSubstVar O Y q ze)
    (MvPowerSeries.map O.io (taylorSeriesAtPoint (fun i => ze i - 1) f))

def torsionPullbackZp (O : baseLyingOverHodgeTateDatum d' e' act' c' up' S) (Y : leafFunctionData S L)
    (q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')) (ze : Fin h → ℂ_[p]) (f : padicIntMvPowerSeries p h) : S.PS :=
  torsionPullbackCp O Y q ze (MvPowerSeries.map (rankOneBaseCp p).ι f)

def trivialModPow (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)) (n : ℕ) (σ : padicInertiaSubgroup p) : Prop :=
  isOneModPow p n (inertiaCyclotomicCharVal p σ) ∧ ∀ i j : Fin h, (p : ℤ_[p]) ^ n ∣ latticeActionMatrixEntry p act σ i j - if i = j then 1 else 0

def cosetSenData (O : baseLyingOverHodgeTateDatum d' e' act' c' up' S) (Y : leafFunctionData S L)
    (q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e'))
    (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)) (ze : Fin h → ℂ_[p]) (n : ℕ)
    (H1 : Subgroup (padicInertiaSubgroup p)) {R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) (D : senModuleData S L Y) : Prop :=
  ∃ hR : D.R = R,
    (D.H : Set G) = {σ | O.res σ ∈ H1 ∧ trivialModPow act n (O.res σ)} ∧
    (∀ σ ∈ D.H, ∀ i j,
      D.U σ (Fin.cast hR.symm i) (Fin.cast hR.symm j) = torsionPullbackZp O Y q ze (U (O.res σ) i j)) ∧
    ∀ i j, D.T (Fin.cast hR.symm i) (Fin.cast hR.symm j) = torsionPullbackCp O Y q ze (T0 i j)

end Sub

section Second

variable {p : ℕ} [Fact p.Prime] {d f e e'' : ℕ}

structure secondBasePoint (Q : hodgeTateQuotient p d f e e'') (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G)
    (O : baseLyingOverHodgeTateDatum d e Q.actB Q.cb Q.upB S) (N : ℕ) where
  F' : completeAlgClosedFieldWithAction p
  S' : W4Base p F'.Cp F'.G
  O' : baseLyingOverHodgeTateDatum (d + f) (e + e'') Q.actA (appendAdditiveForms p Q.c (fun i => p ^ N • Q.nu i))
    (Fin.append Q.upb Q.upp) S'
  ta'_norm : ∀ i : Fin f, ‖S'.ta (Fin.cast (congrArg (· + 1) O'.hd).symm
    (Fin.cast (by omega) (Fin.natAdd (d + 1) i)))‖ = 1
  norm' : W4Norm S'
  sDom' : S'.sDom
  ta_monomial : S'.taAreMonomialVariables
  sw : scholzeWeinsteinLeafExists S'
  j : F.Cp →+* F'.Cp
  j_norm : ∀ x, ‖j x‖ = ‖x‖
  j_inclusion : ∀ x, j (O.io x) = O'.io x
  j_tau : ∀ k : Fin (d + 1), j (S.ta (Fin.cast (congrArg (· + 1) O.hd).symm k)) =
    S'.ta (Fin.cast (congrArg (· + 1) O'.hd).symm (Fin.castLE (by omega) k))
  pi : F'.G →* F.G
  pi_cont : Continuous pi
  pi_equiv : ∀ (σ : F'.G) (x : F.Cp), σ • j x = j (pi σ • x)

end Second

def torsionCosetUniformity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (d f e e'' : ℕ) (Q : hodgeTateQuotient p d f e e'')
    (R : ℕ) (H0 H1 : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + f + 1 + (e + e''))))
    (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + f + 1 + (e + e'')))) (n1 : ℕ) (c' : ℝ),
    hasGaloisHodgeTateJetsCocycle p (d + f + 1 + (e + e'')) R Q.actA H0 U →
    isSenOperatorPowerSeries p (d + f) (e + e'') Q.actA (appendAdditiveForms p Q.c Q.nu) (Fin.append Q.upb Q.upp) H0 H1 U T0 n1 c' →
    ∀ (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G) (O : baseLyingOverHodgeTateDatum d e Q.actB Q.cb Q.upB S),
      W4Norm S → S.sDom → S.taAreMonomialVariables →
      (∃ N0 : ℕ, ∀ N, N0 ≤ N → Nonempty (secondBasePoint Q F S O N)) →
      ∀ (L : LeafData S) (Y : leafFunctionData S L) (C0 : ℝ), LeafDerivationBound S L Y C0 →
        (∀ (n : ℕ) (ze : Fin (d + f + 1 + (e + e'')) → ℂ_[p]), (∀ i, ze i ^ (p ^ n) = 1) →
          ∃ D : senModuleData S L Y, cosetSenData O Y Q.q Q.actA ze n H1 U T0 D ∧
            ∃ (C C' : Matrix (Fin D.R) (Fin D.R) S.PS) (N : leafBundle S L Y),
              leafBundleRealizesSenData D C C' N) ∧
        ∀ (n : ℕ) (ze : Fin (d + f + 1 + (e + e'')) → ℂ_[p]), (∀ i, ze i ^ (p ^ n) = 1) →
        ∀ (D : senModuleData S L Y) (C C' : Matrix (Fin D.R) (Fin D.R) S.PS)
          (N : leafBundle S L Y),
          cosetSenData O Y Q.q Q.actA ze n H1 U T0 D → leafBundleRealizesSenData D C C' N →
        ∀ (D1 : senModuleData S L Y) (C1 C1' : Matrix (Fin D1.R) (Fin D1.R) S.PS)
          (N1 : leafBundle S L Y),
          cosetSenData O Y Q.q Q.actA (fun _ => 1) 0 H1 U T0 D1 → leafBundleRealizesSenData D1 C1 C1' N1 →
        ∀ (XX : Finset F.Cp) (E : F.Cp → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) S.PS) (mx : F.Cp → ℕ),
          leafClassDecomposition N XX E mx →
        ∀ (XX1 : Finset F.Cp) (E1 : F.Cp → ℝ → Matrix (Fin N1.B.n) (Fin N1.B.n) S.PS) (mx1 : F.Cp → ℕ),
          leafClassDecomposition N1 XX1 E1 mx1 →
        ∀ y : F.Cp, ∑ x ∈ XX.filter (fun x => x - y ∈ leafClassLattice S), mx x =
          ∑ x ∈ XX1.filter (fun x => x - y ∈ leafClassLattice S), mx1 x

def torsionCosetAdditivity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (d f e e'' : ℕ) (Q : hodgeTateQuotient p d f e e'')
    (R : ℕ) (H0 H1 : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + f + 1 + (e + e''))))
    (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + f + 1 + (e + e'')))) (n1 : ℕ) (c' : ℝ),
    hasGaloisHodgeTateJetsCocycle p (d + f + 1 + (e + e'')) R Q.actA H0 U →
    isSenOperatorPowerSeries p (d + f) (e + e'') Q.actA (appendAdditiveForms p Q.c Q.nu) (Fin.append Q.upb Q.upp) H0 H1 U T0 n1 c' →
    ∀ (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G) (O : baseLyingOverHodgeTateDatum d e Q.actB Q.cb Q.upB S),
      W4Norm S → S.sDom → S.taAreMonomialVariables →
      (∃ N0 : ℕ, ∀ N, N0 ≤ N → Nonempty (secondBasePoint Q F S O N)) →
      ∀ (L : LeafData S) (Y : leafFunctionData S L) (C0 : ℝ), LeafDerivationBound S L Y C0 →
      ∃ cc : ℕ, ∀ j0 : ℕ, ∃ N0 : ℕ, ∀ N, N0 ≤ N → ∀ Z : secondBasePoint Q F S O N,
      ∀ (L' : LeafData Z.S') (Y' : leafFunctionData Z.S' L') (C0' : ℝ), LeafDerivationBound Z.S' L' Y' C0' →
      ∀ (D1 : senModuleData S L Y) (C1 C1' : Matrix (Fin D1.R) (Fin D1.R) S.PS)
        (N1 : leafBundle S L Y),
        cosetSenData O Y Q.q Q.actA (fun _ => 1) 0 H1 U T0 D1 → leafBundleRealizesSenData D1 C1 C1' N1 →
      ∀ (D' : senModuleData Z.S' L' Y') (C2 C2' : Matrix (Fin D'.R) (Fin D'.R) Z.S'.PS)
        (N' : leafBundle Z.S' L' Y'),
        cosetSenData Z.O' Y' LinearMap.id Q.actA (fun _ => 1) 0 H1 U T0 D' →
        leafBundleRealizesSenData D' C2 C2' N' →
      ∀ (XX : Finset F.Cp) (E : F.Cp → ℝ → Matrix (Fin N1.B.n) (Fin N1.B.n) S.PS) (mx : F.Cp → ℕ),
        leafClassDecomposition N1 XX E mx →
      ∀ (XX' : Finset Z.F'.Cp) (E' : Z.F'.Cp → ℝ → Matrix (Fin N'.B.n) (Fin N'.B.n) Z.S'.PS)
        (mx' : Z.F'.Cp → ℕ), leafClassDecomposition N' XX' E' mx' →
        (∀ x' ∈ XX', ∃ x ∈ XX, ∃ b ∈ leafClassLattice S, ‖x' - Z.j (x + b)‖ ≤ (p : ℝ) ^ (-(j0 : ℤ))) ∧
        (∀ y : F.Cp,
          ∑ x' ∈ XX'.filter (fun x' => ∃ b ∈ leafClassLattice S, ‖x' - Z.j (y + b)‖ ≤ (p : ℝ) ^ (-(j0 : ℤ))),
              mx' x' =
            ∑ x ∈ XX.filter (fun x => ∃ b ∈ leafClassLattice S, ‖x - (y + b)‖ ≤ (p : ℝ) ^ (-(j0 : ℤ))), mx x) ∧
        ∀ x ∈ XX, (∀ x2 ∈ XX, (∃ b ∈ leafClassLattice S, ‖x2 - (x + b)‖ ≤ (p : ℝ) ^ (-(j0 : ℤ))) → x2 = x) →
        ∀ x' ∈ XX', ∀ b ∈ S.lat 0, ‖x' - Z.j (x + S.be b)‖ ≤ (p : ℝ) ^ (-(j0 : ℤ)) →
        ∀ (P : N1.H → padicRationalSpace p S.h) (P' : N'.H → padicRationalSpace p Z.S'.h),
          (∀ σ : N1.H, chiTwistedAction S σ x - x ∈ leafClassLattice S →
            P σ ∈ S.lat 0 ∧ S.be (P σ) = chiTwistedAction S σ x - x) →
          (∀ σ : N'.H, chiTwistedAction Z.S' σ x' - x' ∈ leafClassLattice Z.S' →
            P' σ ∈ Z.S'.lat 0 ∧ Z.S'.be (P' σ) = chiTwistedAction Z.S' σ x' - x') →
          ∀ (σ : N'.H) (hσ : Z.pi σ ∈ N1.H),
            chiTwistedAction Z.S' σ x' - x' ∈ leafClassLattice Z.S' → chiTwistedAction S (Z.pi σ) x - x ∈ leafClassLattice S →
            ∀ i, ‖(Q.q (P' σ ∘ Fin.cast Z.O'.hh.symm) -
                (P ⟨Z.pi σ, hσ⟩ + (S.act (Z.pi σ) b - b)) ∘ Fin.cast O.hh.symm) i‖ ≤
              (p : ℝ) ^ ((cc : ℤ) - j0)

def torsionUniformityAndAdditivity : Prop := torsionCosetUniformity ∧ torsionCosetAdditivity

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.U
