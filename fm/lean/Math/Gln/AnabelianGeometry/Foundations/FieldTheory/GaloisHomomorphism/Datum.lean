import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisHomomorphism.OfDatum

noncomputable section

namespace PadicSections
namespace G
namespace HomH

open HE

structure GaloisHomDatum (K L : Type) [Field K] [Field L] where
  PL : Set (ValuationSubring (Cl K))
  Omm : ℕ → Subfield (Cl L)
  Km : ℕ → IntermediateField K (Cl K)
  R : ℕ → Subring (Cl L)
  ev : ℕ → ValuationSubring (Cl K) → Cl L → Cl K

variable {K L : Type} [Field K] [Field L]

def mkD (si : GK K →* GK L) (d : GaloisHomDatum K L) : Datum K where
  Om := Cl L
  fld := inferInstance
  act := MulSemiringAction.compHom (Cl L) si
  PL := d.PL
  Omm := d.Omm
  Km := d.Km
  R := d.R
  ev := d.ev

def Link (si : GK K →* GK L) (d : GaloisHomDatum K L) : Prop :=
  ∀ m, (∃ L' : IntermediateField L (Cl L), FiniteDimensional L L' ∧ L'.toSubfield = d.Omm m) ∧
    ∀ g : GK K, g ∈ (d.Km m).fixingSubgroup ↔ ∀ y ∈ d.Omm m, si g y = y

def GaloisHomLevelsExist : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L : Type) [Field L] [CharP L p], (∃ s : Finset L, Subfield.closure (s : Set L) = ⊤) →
  ∀ si : GK K →* GK L, Continuous si →
  ∀ j : Cl L → Cl K, ConstIso p j → (∀ g, ∀ c ∈ kSet (K := L) p, j (si g c) = g (j c)) →
    ∃ d : GaloisHomDatum K L, OmAx l (mkD si d) ∧ Link si d

def GaloisHomPlaceEvaluation : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L : Type) [Field L] [CharP L p], (∃ s : Finset L, Subfield.closure (s : Set L) = ⊤) →
  ∀ si : GK K →* GK L, Continuous si →
  ∀ j : Cl L → Cl K, ConstIso p j → (∀ g, ∀ c ∈ kSet (K := L) p, j (si g c) = g (j c)) →
    ∀ d : GaloisHomDatum K L, OmAx l (mkD si d) → Link si d →
      ∃ d' : GaloisHomDatum K L, d'.Omm = d.Omm ∧ d'.Km = d.Km ∧ Den p (mkD si d') ∧ EvAx p (mkD si d')

def GaloisHomDatumFirstCondition : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ D : Datum K, IsAlgClosed D.Om → Den p D → OmAx l D → EvAx p D → FirstRootCondition p l D

def GaloisHomDatumSecondCondition : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ D : Datum K, IsAlgClosed D.Om → Den p D → OmAx l D → EvAx p D → Rii p l D

def GaloisHomKummerKernel : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ D : Datum K, IsAlgClosed D.Om → Den p D → OmAx l D → EvAx p D → ∀ m (x : D.Om), x ∈ D.Omm m → x ≠ 0 → ∀ g ∈ barPart (K := K) p (D.Km m).fixingSubgroup,
    (∀ (a : ℕ) (y : D.Om), y ^ (l ^ a) = x → g • y = y) → InKummerKernel p l D m x g

def HomSt : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (F : Type) [Field F] [CharP F p] (R : Subring F),
    (∃ s : Finset F, Subring.closure (s : Set F) = R) → ∀ ga : R ≃+* R, (∃ n, 1 ≤ n ∧ ga ^ n = 1) →
    ∃ M : Ideal R, M.IsMaximal ∧ M.map (ga : R →+* R) = M

structure DLeaves : Prop where
  d0 : GaloisHomLevelsExist
  placeEvaluation : GaloisHomPlaceEvaluation
  firstCondition : GaloisHomDatumFirstCondition
  secondCondition : GaloisHomDatumSecondCondition
  kummerKernel₂ : GaloisHomKummerKernel

theorem galoisHomDatum_of_hypotheses (h : DLeaves) : GaloisHomDatumExists := by
  intro p l hp hl hpl ka K _ _ _ _ _ hK L _ _ hLfg si hsi j hj hjs
  obtain ⟨d, hO, hLk⟩ := h.d0 p l hp hl hpl ka K hK L hLfg si hsi j hj hjs
  obtain ⟨⟨PL, Omm, Km, R, ev⟩, h1, h2, hDen, hEv⟩ := h.placeEvaluation p l hp hl hpl ka K hK L hLfg si hsi j hj hjs d hO hLk
  dsimp only at h1 h2
  subst h1 h2
  have hO' : OmAx l (mkD si ⟨PL, d.Omm, d.Km, R, ev⟩) := hO
  have hLk' : Link si ⟨PL, d.Omm, d.Km, R, ev⟩ := hLk
  have hIA : IsAlgClosed (mkD si ⟨PL, d.Omm, d.Km, R, ev⟩).Om := inferInstanceAs (IsAlgClosed (Cl L))
  refine ⟨mkD si ⟨PL, d.Omm, d.Km, R, ev⟩,
    ⟨hDen, hO', hEv, h.firstCondition p l hp hl hpl ka K hK _ hIA hDen hO' hEv,
      h.secondCondition p l hp hl hpl ka K hK _ hIA hDen hO' hEv⟩, ?_, ?_⟩
  · rintro ⟨RR, hRR, pi, hloc, hpi⟩
    exact ⟨RR, hRR, pi, hloc, hpi⟩
  · rintro ⟨m, xs, hxs, -, hmain⟩
    obtain ⟨⟨L', hfin, hL'eq⟩, hfix⟩ := hLk' m
    have hmem : ∀ y, y ∈ L' ↔ y ∈ d.Omm m := fun y => by
      change y ∈ L'.toSubfield ↔ _
      rw [hL'eq]
    refine ⟨L', xs, hfin, fun x hx => ⟨(hmem x).2 (hxs x hx).1, (hxs x hx).2⟩, ?_⟩
    intro g hpro hL'fix hcon hroots
    have hgK : g ∈ (d.Km m).fixingSubgroup := (hfix g).2 fun y hy => hL'fix y ((hmem y).2 hy)
    have hgc : ∀ x ∈ kSet (K := K) p, g x = x := by
      intro x hx
      obtain ⟨c, hc, rfl⟩ := hj.1.surjOn hx
      rw [← hjs g c hc, hcon c hc]
    have hbar : g ∈ barPart (K := K) p (d.Km m).fixingSubgroup := ⟨hgK, hgc⟩
    have hall := hmain g hbar hpro fun x hx =>
      h.kummerKernel₂ p l hp hl hpl ka K hK _ hIA hDen hO' hEv m x (hxs x hx).1 (hxs x hx).2 g hbar
        fun a y hy => hroots x hx a y hy
    ext y
    exact hall y

end HomH
end G
end PadicSections
