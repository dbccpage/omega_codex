import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Axioms
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Defs
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Statement
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.TorsionFree

noncomputable section

namespace PadicSections
namespace G

variable {l : ℕ}

abbrev sdPi (D : SdDatum l) (x : D.E) : DatumQuotientGroup D := (x : DatumQuotientGroup D)

def generatorClosedSubgroup (D : SdDatum l) (i : Option (Fin D.r)) : Subgroup D.E :=
  (Subgroup.zpowers (sdGen D i)).topologicalClosure

def sdPush (D : SdDatum l) (ph : DatumQuotientGroup D ≃ₜ* DatumQuotientGroup D) (q : ℕ)
    (rho : DatumQuotientGroup D → ℕ → (D.E ≃ₜ* D.E)) : Prop :=
  q % l = 1 ∧
  (∀ (g g' : DatumQuotientGroup D) (s s' : ℕ), ∃ j ∈ sdJ D, ∀ x : D.E,
      rho g s (rho g' s' x) = j * rho (g * (⇑ph)^[s] g') (s + s') x * j⁻¹) ∧
  (∀ (g : DatumQuotientGroup D) (s : ℕ) (x : D.E), sdPi D (rho g s x) = g * (⇑ph)^[s] (sdPi D x) * g⁻¹) ∧
  (∀ (g : DatumQuotientGroup D) (s : ℕ), ∃ j ∈ sdJ D, rho g s D.de = j * D.de ^ (q ^ s) * j⁻¹) ∧
  (∀ (g : DatumQuotientGroup D) (s : ℕ) (i : Fin D.r), ∃ (i' : Fin D.r) (w : D.E),
      (generatorClosedSubgroup D (some i)).map (rho g s).toMulEquiv.toMonoidHom =
        (generatorClosedSubgroup D (some i')).map (MulAut.conj w).toMonoidHom) ∧
  ∀ U : Subgroup D.E, U.Normal → IsOpen (U : Set D.E) →
    ∃ V : Set (DatumQuotientGroup D), IsOpen V ∧ (1 : DatumQuotientGroup D) ∈ V ∧ ∀ g ∈ V, ∃ j ∈ sdJ D, ∀ x : D.E,
      rho g 0 x * (j * x * j⁻¹)⁻¹ ∈ U


def freeRankFormulaByCharacters (D : SdDatum l) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ CgD l (⊤ : Subgroup D.E) d ∧
    ∀ H : Subgroup D.E, IsOpen (H : Set D.E) → CgD l H (H.index * (d - 1) + 1)

def characterLiftRankFormula (D : SdDatum l) : Prop :=
  CgLift l (DatumQuotientGroup D) ∧
    (∃ m : ℕ, 0 < m ∧ ∀ H : Subgroup (DatumQuotientGroup D), IsOpen (H : Set (DatumQuotientGroup D)) →
      CgD l H ((if D.r = 0 then 2 else 1) + H.index * m)) ∧
    (∀ i : Fin D.r, quotientPlaceGenerators D i ≠ 1) ∧
    ∀ (i j : Fin D.r) (w : DatumQuotientGroup D),
      (∃ z ∈ (Subgroup.zpowers (quotientPlaceGenerators D i)).topologicalClosure,
        w * z * w⁻¹ ≠ 1 ∧ w * z * w⁻¹ ∈ (Subgroup.zpowers (quotientPlaceGenerators D j)).topologicalClosure) →
      i = j ∧ w ∈ (Subgroup.zpowers (quotientPlaceGenerators D i)).topologicalClosure

def sdEigC (D : SdDatum l) (ph : DatumQuotientGroup D ≃ₜ* DatumQuotientGroup D) : Prop :=
  ∀ (ga : DatumQuotientGroup D) (s : ℕ), 1 ≤ s → CgEigF l ((ph.toMulEquiv ^ s).trans (MulAut.conj ga))

structure SdFull (l : ℕ) where
  D : SdDatum l
  ph : DatumQuotientGroup D ≃ₜ* DatumQuotientGroup D
  q : ℕ
  rho : DatumQuotientGroup D → ℕ → (D.E ≃ₜ* D.E)
  fr : freeRankFormulaByCharacters D
  res : sdRes D
  nm : sdNm D
  rk : characterLiftRankFormula D
  pl : sdProLAut D ph
  eig : sdEigC D ph
  push : sdPush D ph q rho

def sdKeepsCusps (D : SdDatum l) (D' : SdDatum l) (al : DatumQuotientGroup D ≃ₜ* DatumQuotientGroup D')
    (e : Fin D.r ≃ Fin D'.r) : Prop :=
  ∃ w : Fin D.r → DatumQuotientGroup D', ∀ i : Fin D.r,
    ((generatorClosedSubgroup D (some i)).map (QuotientGroup.mk' (sdJ D))).map al.toMulEquiv.toMonoidHom =
      (((generatorClosedSubgroup D' (some (e i))).map (QuotientGroup.mk' (sdJ D'))).map
        (MulAut.conj (w i)).toMonoidHom)

def cuspPreservingIsoLift (l : ℕ) : Prop :=
  l.Prime → ∀ (F F' : SdFull l), F.q = F'.q → ∀ (al : DatumQuotientGroup F.D ≃ₜ* DatumQuotientGroup F'.D)
    (e : Fin F.D.r ≃ Fin F'.D.r), sdKeepsCusps F.D F'.D al e → (∀ x, al (F.ph x) = F'.ph (al x)) →
    ∃ alp : F.D.E ≃ₜ* F'.D.E,
      (∀ x : F.D.E, sdPi F'.D (alp x) = al (sdPi F.D x)) ∧
      (∃ w : F'.D.E, (generatorClosedSubgroup F.D none).map alp.toMulEquiv.toMonoidHom =
        (generatorClosedSubgroup F'.D none).map (MulAut.conj w).toMonoidHom) ∧
      (∀ i : Fin F.D.r, ∃ w : F'.D.E, (generatorClosedSubgroup F.D (some i)).map alp.toMulEquiv.toMonoidHom =
        (generatorClosedSubgroup F'.D (some (e i))).map (MulAut.conj w).toMonoidHom) ∧
      ∃ j ∈ sdJ F'.D, ∀ x : F.D.E, alp (F.rho 1 1 x) = j * F'.rho 1 1 (alp x) * j⁻¹

def closedCommutatorFiltration (D : SdDatum l) : ℕ → Subgroup D.E
  | 0 => ⊤
  | 1 => sdJ D
  | (j + 2) => (⁅closedCommutatorFiltration D (j + 1), sdJ D⁆).topologicalClosure

def sdPush0 (D : SdDatum l) (rho0 : DatumQuotientGroup D → (D.E ≃ₜ* D.E)) : Prop :=
  sdPush D (ContinuousMulEquiv.refl (DatumQuotientGroup D)) 1 (fun g _ => rho0 g)

def cuspFreeIsoLift (l : ℕ) : Prop :=
  l.Prime → ∀ (D D' : SdDatum l), D.r = 0 → D'.r = 0 →
    freeRankFormulaByCharacters D → sdRes D → sdNm D → characterLiftRankFormula D → freeRankFormulaByCharacters D' → sdRes D' → sdNm D' → characterLiftRankFormula D' →
    ∀ (rho0 : DatumQuotientGroup D → (D.E ≃ₜ* D.E)) (rho0' : DatumQuotientGroup D' → (D'.E ≃ₜ* D'.E)),
      sdPush0 D rho0 → sdPush0 D' rho0' → ∀ al : DatumQuotientGroup D ≃ₜ* DatumQuotientGroup D',
      ∃ G : D.E ≃ₜ* D'.E, (∀ x : D.E, sdPi D' (G x) = al (sdPi D x)) ∧
        (∃ z ∈ generatorClosedSubgroup D' none, G D.de * z⁻¹ ∈ closedCommutatorFiltration D' 2 ∧
          D'.de ∈ (Subgroup.zpowers z).topologicalClosure) ∧
        ∀ g : DatumQuotientGroup D, ∃ j ∈ sdJ D', ∀ x : D.E,
          G (rho0 g x) * (j * rho0' (al g) (G x) * j⁻¹)⁻¹ ∈ closedCommutatorFiltration D' 2

end G
end PadicSections

end
