import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.UnderRamanujan.ParameterAndWeight
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Assembly.Frames.BaseChangeFrame
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Glue
import Gln.GaussianModel.FiniteCovers.MainTheoremPart02
import Gln.GaussianModel.FiniteCovers.MainTheoremPart04

open NumberField Filter RamanujanSelberg Matrix

noncomputable section
namespace GeneralLinearForms.UnderRamanujan
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link

def RationalParameterCorrespondence : Prop := ∀ (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L), LanglandsGroupTheory.Equipped L →
  (∀ γ : Sys ℚ, LanglandsGroupTheory.Represents Θ γ → IsWeaklyAutomorphic γ) ∧ ∀ S (c : Sys ℚ), IsUnimodularCuspidalOff S c → LanglandsGroupTheory.Represents Θ c

theorem RationalParameterCorrespondence.of_core (C : Descent.Core) : RationalParameterCorrespondence := fun L _ _ Θ hE => ⟨(C.2 L Θ hE).1, fun S c h => ((C.2 L Θ hE).2.2 S c h).1⟩

section
variable {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z}
  {ι : QuaternionForms.WeilReal →ₜ* Z.carrier}

theorem infinite (h : LanglandsGroupTheory.Equipped L) (abs : LanglandsGroupTheory.IsAbsolute N) : ∃ ι, FiniteCoverTheory.IsInfinite N ι := by
  obtain ⟨_, _, _, _, S, -, m, -⟩ := FiniteCoverTheory.Join.exists_stage h abs
  exact ⟨_, (FiniteCoverTheory.FiniteCoverConverse.HasInfinite.out S).choose_spec.map m⟩

theorem labels (h : LanglandsGroupTheory.Equipped L) (abs : LanglandsGroupTheory.IsAbsolute N) (F : Type) [Field F] [NumberField F] : Nonempty (LanglandsGroupTheory.Labels N F) := by
  obtain ⟨_, _, _, _, S, -, m, named⟩ := FiniteCoverTheory.Join.exists_stage h abs
  have := S.ground.large
  obtain ⟨k, _, ⟨e⟩⟩ := FiniteCoverTheory.Join.exists_subfield F
  exact ⟨(named F k e).choose.comap (FiniteCoverTheory.Join.symm_id m) Function.surjective_id⟩

def frame4 (C : RationalParameterCorrespondence)
    (hE : LanglandsGroupTheory.Equipped L) (hA : LanglandsGroupTheory.IsAbsolute N) (Λ : ∀ (E : Type) [Field E] [NumberField E], LanglandsGroupTheory.Labels N E)
    {Fr : Nat.Primes → Z.carrier} (hFr : ∀ p, LanglandsGroupTheory.IsFrobenius N p (Fr p)) (hc : FiniteCoverTheory.Completes ι Fr) : Frame4 where
  Z := Z.carrier
  IsFrobenius := LanglandsGroupTheory.IsFrobenius N
  prime := (Λ ℚ).eventually_prime.mono fun _ h θ hθ =>
    let ⟨v, hv, _, hu⟩ := h θ hθ; ⟨v, Maass.Legs.mem_primesAbove.1 hv, hu⟩
  ι := ι
  Fr := Fr
  frob := hFr
  completes := fun π => let ⟨μ, h, ⟨c⟩⟩ := hc.out π; ⟨μ, hasShifts h, ⟨completion c⟩⟩
  RepK := fun _ _ _ => LanglandsGroupTheory.Represents Θ
  repQ := fun γ => ⟨(C L Θ hE).1 γ, fun h => by
    obtain ⟨S, r, c, hc, e⟩ := h.fam
    have : LanglandsGroupTheory.Represents Θ (∑ i, c i) := Finset.sum_induction c _ (fun _ _ a b => a.add b) ⟨Z, N, Λ ℚ, 0, 1, .of_forall fun v u _ => by simp⟩
      fun i _ => (C L Θ hE).2 S _ (hc i)
    exact this.congr ((ev_notMem S).mono fun v hv => by rw [e v hv, Finset.sum_apply])⟩
  level := fun E _ _ => level hA (Λ E)
  congrK := fun _ _ _ _ _ a e => a.congr e
  tensorK := fun _ _ _ _ _ a b => a.tensor b
  dualK := fun _ _ _ _ a => a.dual
  induce := fun _ _ _ _ _ a h => a.induce (h.mono fun _ h w hw =>
    let ⟨h0, h1⟩ := h w (Maass.Legs.mem_primesAbove.1 hw); ⟨h0, h1 _ fun _ => Maass.Legs.mem_primesAbove⟩)
  restrict := fun E _ _ _ _ a h => a.restrict (Λ E) (h.mono fun _ h w hw v hv =>
    h w (Maass.Legs.mem_primesAbove.1 hw) v (Maass.Legs.mem_primesAbove.1 hv))
  character := fun _ _ _ χ => hE.character Θ ⟨χ, rfl⟩
  tg := inferInstance
  dense := fun _ _ _ _ _ γ _ => LanglandsGroupTheory.mem_of_frobenius N γ
  sub := fun E _ _ => (Λ E).group
  indexK := fun E _ _ => (Λ E).index
  Frob := fun E _ _ => (Λ E).IsFrob
  exK := fun E _ _ => (Λ E).eventually_exists
  repIff := fun E _ _ _ => ⟨fun h => (h.absolute hA).2 (Λ E), fun h => ⟨Z, N, Λ E, h⟩⟩
  conj_mem := fun E _ _ => FiniteCoverTheory.Join.conj_mem (Λ E).isOpen (ι.comp FiniteCoverTheory.toWeil)
  induced := fun E _ _ d ρ α h => by
    obtain ⟨e, he, h1, h2⟩ := FiniteCoverTheory.Forms.exists_induced (LanglandsGroupTheory.Forms.isSpectrum_iff.2 ⟨d, ρ, rfl⟩) h
    obtain ⟨m, σ, rfl⟩ := LanglandsGroupTheory.Forms.isSpectrum_iff.1 he
    refine ⟨m, σ, h1, h2.mono fun p h θ hθ T hT x => ?_⟩
    rw [show T = Maass.Legs.primesAbove E p from Finset.ext fun v => (hT v).trans Maass.Legs.mem_primesAbove.symm]
    exact h θ hθ x
end

theorem weil_compatible [RamH] (C : RationalParameterCorrespondence) {K : Type} [Field K] [NumberField K] (wi : WeakInduction ℚ K) (wb : WeakBaseChange ℚ K) (f : Form K) (x : ℝ) {α : Sys K}
    (s : ∀ᶠ v in cofinite, Sat v f.φ (α v)) (h : ∀ τ : K →+* ℂ, ∃ l, HasInfinitesimalCharacter τ f.φ l ∧ ∀ z ∈ l, ∃ a : ℤ, z + x = a) :
    ∃ a, FiniteCoverTheory.Statement.IsWeil α a ∧ FiniteCoverTheory.Statement.IsCompatible α f.n a := by
  obtain ⟨L, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.exists_equipped
  obtain ⟨Z, N, hA⟩ := LanglandsGroupTheory.CountablyMany.exists_absolute Θ
  obtain ⟨ι, hι⟩ := infinite hE hA
  have Λ (E : Type) [Field E] [NumberField E] : LanglandsGroupTheory.Labels N E := (labels hE hA E).some
  obtain ⟨a, ρ, w, e⟩ := cover (frame4 C hE hA Λ hι.choose_spec.1 hι.choose_spec.2) wi wb f x s h
  exact ⟨a, FiniteCoverTheory.Main.weil hE hA hι K (Λ K) _ a ρ α w e, FiniteCoverTheory.Main.compatible hE hA hι K (Λ K) _ a ρ α w e⟩

end GeneralLinearForms.UnderRamanujan
