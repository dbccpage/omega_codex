import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Poles.Lemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.FromTransfers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.InfinitePlaces.InducedTraces

open NumberField Filter RamanujanSelberg Matrix Complex
open ModelCorollaries.Statement (Rep HasSharpMean Corresponds InHalfPlane fixed mat)
open Automorphic (IsChar)
open SteinbergRankThree.Full.Input (Mean)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Link.LFunctionPoles₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local

section
variable {K : Type} [Field K] [NumberField K]
theorem Rules.mono {A A' C C' : Sys K → Prop} {P P' : Sys K → Multiset ℝ → Prop} (r : Rules A C P) (s : St_sums K) (a : ∀ γ, A' γ ↔ A γ) (c : ∀ γ, C' γ → C γ)
    (p : ∀ γ T, P γ T → P' γ T) (q : ∀ γ T, P' γ T → Partial γ T) : Rules A' C' P' where
  cusp x h := (a x).2 (r.cusp x (c x h))
  ex γ h := have ⟨T, t, _⟩ := r.ex γ ((a γ).1 h)
    ⟨T, p _ _ t, fun _ t' => s.unique _ _ _ (q _ _ t').primes (q _ _ (p _ _ t)).primes⟩
  group J _ n α h := r.group J n α fun i => ⟨c _ (h i).1, (h i).2⟩
  lifts J _ n α t G h l := (r.lifts J n α t G (fun i => (a _).1 (h i)) l).imp fun _ k => ⟨k.1, fun m ρ U e => (k.2 m ρ U e).imp fun _ k => ⟨p _ _ k.1, k.2⟩⟩
  pairs x y h h' := (r.pairs x y (c _ h) (c _ h')).imp fun _ k => ⟨p _ _ k.1, k.2⟩
  squares x ψ h h' := (r.squares x ψ (c _ h) ((a _).1 h')).imp fun _ k => k.imp fun _ k => ⟨p _ _ k.1, p _ _ k.2.1, k.2.2⟩
  adjoint x h := p _ _ (r.adjoint x (c _ h))
end

def Leaves : Prop := ∀ (K : Type) [Field K] [NumberField K] (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L) (Z : GaussianFoundations.Flow) (N : GaussianFoundations.Integers.Cover Θ Z)
  (Λ : LanglandsGroupTheory.Labels N K), PoleHypotheses Λ → LanglandsGroupTheory.Equipped L → LanglandsGroupTheory.IsAbsolute N → St_lifts K Θ ∧ St_pairs Λ ∧ St_squares Λ ∧ St_adjoint Λ

theorem rules (k : PoleHypothesesForAll₂) (l : Leaves) (K : Type) [Field K] [NumberField K] {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L) (h : LanglandsGroupTheory.Equipped L) :
    ∃ (Z : GaussianFoundations.Flow) (N : GaussianFoundations.Integers.Cover Θ Z) (Λ : LanglandsGroupTheory.Labels N K), LanglandsGroupTheory.IsAbsolute N ∧ St_sums K ∧ Rules (LanglandsGroupTheory.Represents Θ) (HasIrreducibleParameter Λ) (IsRepresentedWithPartialPoles Θ) := by
  obtain ⟨Z, N, a⟩ := FiniteCoverTheory.Main.setting.closure Θ
  obtain ⟨ι, i⟩ := FiniteCoverTheory.Main.setting.infinite N h
  obtain ⟨Λ⟩ := (FiniteCoverTheory.Main.setting.labels h a i K).1
  have k := k K L Θ Z N Λ a
  obtain ⟨l1, l2, l3, l4⟩ := l K L Θ Z N Λ k h a
  have core := ST.core_of Λ ι (ST.st_law Λ) (ST.st_norm Λ) (ST.st_inf Λ ι h a i) fun _ _ n => ⟨ST.mixedFourthMoments_holds n K, ST.st_larsen n (ST.st_proj n), ST.st_haar n K⟩
  refine ⟨Z, N, Λ, a, k.sums, fun _ ⟨_, _, _, c⟩ => c.represents, fun γ r => ?_, fun J _ n α c => core J n α fun i => ?_, l1, l2, l3, l4⟩
  · obtain ⟨d, ρ, c⟩ := k.rep γ r
    obtain ⟨T, t, -⟩ := k.part d ρ γ c
    exact ⟨T, ⟨r, t⟩, fun _ t' => k.sums.unique _ _ _ t'.2.primes t.primes⟩
  · obtain ⟨⟨d, ρ, irr, e⟩, n⟩ := c i
    have : Infinite (Pl K) := (GeneralLinearForms.Main.Top.numberFieldPlaces_residueCard_holds K).2.1
    obtain ⟨v, x, y⟩ := (e.card.and n).exists
    obtain rfl := x.symm.trans y
    exact ⟨ρ, irr, e⟩

theorem end_of (k : PoleHypothesesForAll₂) (l : Leaves) (w : ∀ (K : Type) [Field K] [NumberField K], St_whole K) (g : St_gal) : End := by
  refine ⟨fun K _ _ L _ _ Θ h => ?_, fun t => ⟨g k w t, fun K _ _ => ?_⟩⟩
  · obtain ⟨Z, N, Λ, a, s, r⟩ := rules k l K Θ h
    exact r.mono s (fun _ => Iff.rfl) (fun _ ⟨f, e⟩ => e ▸ ⟨2, (ST.st_two Λ h a).2 f⟩) (fun _ _ => And.right) fun _ _ => id
  · obtain ⟨L, _, _, ⟨Θ⟩, h⟩ := FiniteCoverTheory.Main.setting.world
    obtain ⟨Z, N, Λ, a, s, r⟩ := rules k l K Θ h
    obtain ⟨R, A, p⟩ := MainTheorems₃.parametric t (MainTheorems₃.potential t)
    obtain ⟨fw, wa, -⟩ := p.covers K
    refine r.mono s (fun γ => (wa L Θ h γ).symm) (fun c ⟨f, S, hf⟩ => ?_) (fun γ T e => w K t γ T ((wa L Θ h γ).1 e.1) e.2) fun _ _ => And.left
    obtain ⟨E, hE⟩ := (s_eig K).1 f S c hf
    obtain ⟨ρ, e, irr⟩ := ModelCorollaries.Statement.Forward.exists_rep Λ fw h a ⟨f.n, f.pos, toReleaseK E⟩
    exact ⟨_, ρ, irr, e.congr (S.eventually_cofinite_notMem.mono fun v hv => hE v hv)⟩

end GeneralLinearForms.Link.LFunctionPoles₂
