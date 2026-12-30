import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Basic
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.FromGeometry

open NumberField Filter RamanujanSelberg Matrix

noncomputable section
namespace GeneralLinearForms.Descent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local

def Core : Prop := FormsAsCovers.Statement.BaseChange GaussianRationalField ∧ ∀ (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L), LanglandsGroupTheory.Equipped L →
  (∀ γ : Sys ℚ, LanglandsGroupTheory.Represents Θ γ → IsWeaklyAutomorphic γ) ∧ (∀ n (f : FormsOfAllRanks.Statement.Eigenform n GaussianRationalField), LanglandsGroupTheory.Represents Θ (FormsAsCovers.Statement.params f)) ∧
  ∀ S (c : Sys ℚ), IsUnimodularCuspidalOff S c → LanglandsGroupTheory.Represents Θ c ∧ Simple (LanglandsGroupTheory.Represents Θ) c

theorem core (l1 : St_lim) (l2 : St_null) (l3 : St_cone) (l4 : InverseRootsImplication) (l5 : St_near) (l6 : St_patch) (l7 : St_rise) (l8 : St_part) (l9 : St_rankin)
    (l10 : St_geo) (l12 : St_pre) (ex : RationalInductionAndBaseChange) (geo : Geo) (pot : Potential) : Core := by
  refine ⟨Best.baseChange_of_C6 (ex GaussianRationalField).2, fun L _ _ Θ hE => ?_⟩
  have P := l12 L Θ hE
  have aQ := s_lr ℚ (unr ℚ)
  have ir := l4 s_lr inverseRootsTwistInduction_holds ex
  have cone := l3 l1 l2
  have wQ : ∀ γ : Sys ℚ, LanglandsGroupTheory.Represents Θ γ → IsWeaklyAutomorphic γ := fun γ h => l6 s_tr (s_cmp s_refl aQ) aQ ir (l5 aQ cone ir) _ P γ h (pot L Θ hE γ h)
  have : IsGalois ℚ GaussianRationalField := @IsCyclotomicExtension.isGalois {4} ℚ GaussianRationalField _ _ _ FormsAsCovers.Close.cyclotomic
  have wK : ∀ α : Sys GaussianRationalField, LanglandsGroupTheory.Represents Θ α → IsWeaklyAutomorphic α := l7 cone ir _ P wQ GaussianRationalField
  have g : ∀ n (f : FormsOfAllRanks.Statement.Eigenform n GaussianRationalField), LanglandsGroupTheory.Represents Θ (FormsAsCovers.Statement.params f) := fun n f => by
    refine l10 l9 L Θ hE GaussianRationalField (fun α h => ?_) n f fun hn => geo n hn f
    obtain ⟨S, r, c, hc, e⟩ := (wK α h).fam
    refine ⟨S, r, c, fun i => ⟨hc i, ((l8 _ P).1 GaussianRationalField wK S _ (hc i)).2 α (∑ j ∈ Finset.univ.erase i, c j) h
      ((was GaussianRationalField).sum _ _ _ fun j _ => (hc j).wa) (S.eventually_cofinite_notMem.mono fun v hv => ?_)⟩, e⟩
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), e v hv, Finset.sum_apply]
  refine ⟨wQ, g, fun S c hc => ⟨(l8 _ P).2 ir wQ GaussianRationalField (fun T d ⟨⟨f, hf⟩, _⟩ => ?_) S c hc, ((l8 _ P).1 ℚ wQ S c hc).1⟩⟩
  obtain ⟨E, h⟩ := (s_eig GaussianRationalField).1 f T d hf
  exact (g _ (toReleaseK E)).congr (T.eventually_cofinite_notMem.mono h)

theorem Core.cover (C : Core) : ∀ n ≥ 1, ∀ f : FormsOfAllRanks.Statement.Eigenform n ℚ, FormsAsCovers.Statement.IsCover f := fun n hn f =>
  FormsAsCovers.Close.isCover_of fun L _ _ Θ hE =>
    let ⟨g, hg⟩ := (s_eig ℚ).2 n hn (ofReleaseK f)
    (C.2 L Θ hE).2.2 f.S _ ⟨⟨g, hg⟩, fun v hv => unr ℚ g v _ (hg v hv)⟩

theorem inv_norm (v : Pl ℚ) : Function.invFun (fun v : Pl ℚ => Ideal.absNorm v.asIdeal) (Ideal.absNorm v.asIdeal) = v :=
  Function.leftInverse_invFun (f := fun v : Pl ℚ => Ideal.absNorm v.asIdeal)
    (fun a b e => Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext ((R.IndP.placeNorm_rat_eq_prime a).symm.trans (e.trans (R.IndP.placeNorm_rat_eq_prime b))))) v

section
variable {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z}
  {ι : QuaternionForms.WeilReal →ₜ* Z.carrier}

def frame4 (C : Core)
    (hE : LanglandsGroupTheory.Equipped L) (hA : LanglandsGroupTheory.IsAbsolute N) (Λ : ∀ (E : Type) [Field E] [NumberField E], LanglandsGroupTheory.Labels N E)
    {Fr : Nat.Primes → Z.carrier} (hFr : ∀ p, LanglandsGroupTheory.IsFrobenius N p (Fr p)) (hc : FiniteCoverTheory.Completes ι Fr) : Frame4 where
  Z := Z.carrier
  pos := Z.pos
  IsFrobenius := LanglandsGroupTheory.IsFrobenius N
  group := (Λ ℚ).group
  index := (Λ ℚ).index
  IsFrob := (Λ ℚ).IsFrob
  prime := (Λ ℚ).eventually_prime.mono fun _ h θ hθ =>
    let ⟨v, hv, _, hu⟩ := h θ hθ; ⟨v, Maass.Legs.mem_primesAbove.1 hv, hu⟩
  cover := fun n hn f => (C.cover n hn (toRelease f) L Θ Z N hE hA).2 (Λ ℚ)
  Rep := LanglandsGroupTheory.Represents Θ
  rep := fun _ h => ⟨Z, N, Λ ℚ, h⟩
  rep_tensor := fun _ _ a b => a.tensor b
  Cusp := {c : Sys ℚ // ∃ S, IsUnimodularCuspidalOff S c}
  α := fun c m => c.1 (Function.invFun (fun v : Pl ℚ => Ideal.absNorm v.asIdeal) m)
  forms := fun γ h => by
    obtain ⟨S, m, hm, e⟩ := (C.2 L Θ hE).1 γ h
    refine ⟨m.attach.map fun c => ⟨c.1, S, hm c.1 c.2⟩, S.eventually_cofinite_notMem.mono fun v hv => ?_⟩
    rw [e v hv, Multiset.bind_map, inv_norm v]
    exact (Multiset.attach_bind_coe m fun c => c v).symm
  realised := fun ⟨c, S, ⟨f, hf⟩, _⟩ =>
    let ⟨E, h⟩ := eigenformOfFormStatement_holds f S c hf
    ⟨f.n, f.pos, E, S.eventually_cofinite_notMem.mono fun v hv => (congrArg c (inv_norm v)).trans (h v hv).symm⟩
  ι := ι
  Fr := Fr
  frob := hFr
  pos_ι := hc.pos
  completes := fun π => let ⟨μ, h, ⟨c⟩⟩ := hc.out π; ⟨μ, hasShifts h, ⟨completion c⟩⟩
  RepK := fun _ _ _ => LanglandsGroupTheory.Represents Θ
  rep_rat := fun _ => Iff.rfl
  level := fun E _ _ => level hA (Λ E)
  congrK := fun _ _ _ _ _ a e => a.congr e
  addK := fun _ _ _ _ _ a b => a.add b
  tensorK := fun _ _ _ _ _ a b => a.tensor b
  dualK := fun _ _ _ _ a => a.dual
  induce := fun _ _ _ _ _ a h => a.induce (h.mono fun _ h w hw =>
    let ⟨h0, h1⟩ := h w (Maass.Legs.mem_primesAbove.1 hw); ⟨h0, h1 _ fun _ => Maass.Legs.mem_primesAbove⟩)
  restrict := fun E _ _ _ _ a h => a.restrict (Λ E) (h.mono fun _ h w hw v hv =>
    h w (Maass.Legs.mem_primesAbove.1 hw) v (Maass.Legs.mem_primesAbove.1 hv))
  character := fun _ _ _ χ => hE.character Θ ⟨χ, rfl⟩
  gauss := fun n _ f => (C.2 L Θ hE).2.1 n (toReleaseK f)
  base := baseChange C.1
  repK := fun E _ _ _ d ρ h => ⟨Z, N, Λ E, d, ρ, h⟩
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
  finite := fun E _ _ d ρ => FiniteCoverTheory.Main.no_legs hE hA ⟨Fr, hFr, hc⟩ _ d ρ (Λ E).isOpen
  artin := fun E _ _ d ρ α h f => I.isArtin (FiniteCoverTheory.Main.artin hE hA ⟨Fr, hFr, hc⟩ E (Λ E) d ρ α h f)
end

theorem Core.frame (C : Core) (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L) (hE : LanglandsGroupTheory.Equipped L) :
    ∃ X : Frame3, ∀ (K : Type) [Field K] [NumberField K], X.RepK K = LanglandsGroupTheory.Represents Θ := by
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L Θ).2
  obtain ⟨ι, hι⟩ := FiniteCoverTheory.Main.setting.infinite N hE
  exact ⟨(frame4 C hE hA (fun E _ _ => (FiniteCoverTheory.Main.setting.labels hE hA hι E).1.some) hι.choose_spec.1 hι.choose_spec.2).toFrame3, fun _ _ _ => rfl⟩

theorem Core.coverK (C : Core) {K : Type} [Field K] [NumberField K] (i : WeakInduction ℚ K) (b : WeakBaseChange ℚ K) :
    ∀ n ≥ 1, ∀ f : FormsOfAllRanks.Statement.Eigenform n K, FormsAsCovers.Statement.IsCover f := fun n hn f =>
  FormsAsCovers.Close.isCover_of fun L _ _ Θ hE => by
    obtain ⟨X, e⟩ := C.frame L Θ hE
    have h := ((endAll X K).1 i b).2 n hn (ofReleaseK f)
    rwa [e] at h

theorem endP_of (H : RationalInductionAndBaseChange → Geo → Potential → Core) : ParametersOfPotentialAutomorphy := fun ex geo pot => by
  have C := H ex geo pot
  refine ⟨?_, fun L _ _ Θ hE => (C.frame L Θ hE).imp fun X e K _ _ α => by rw [e], fun K _ _ => C.coverK (ex K).1 (wbc (ex K).2)⟩
  obtain ⟨L, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.Main.equipped_exists
  exact ⟨(C.frame L Θ hE).choose⟩

theorem endT_of_core (H : RationalInductionAndBaseChange → Geo → Potential → Core) (hG : A.Geo) : ConclusionsOfTransfersAndPotential := by
  intro t pot
  have w := (AdelicTransferComparison.toBoth t).2
  obtain ⟨lap, bare⟩ := seamedBare t
  have cy := FormsAsCovers.Close.cyclotomic
  have I2 : AutomorphicGLn.Statement.IsImaginaryQuadratic GaussianRationalField := FormsAsCovers.Close.isImaginaryQuadratic
  have : IsTotallyComplex GaussianRationalField := IsCyclotomicExtension.Rat.isTotallyComplex (n := 4) GaussianRationalField (by norm_num)
  have C := H (fun K _ _ => ⟨(w ℚ K).1, ((bare ℚ).2.2.2.2 K).2⟩)
    (fun n hn f => hG GaussianRationalField n f hn (allowedExponents_of_halfIntegral_exponents GaussianRationalField I2.degree (G.tI (bare GaussianRationalField).1) n (by omega) f)) pot
  refine ⟨lap, Artin.zeroCharacter C.cover, Artin.leastEigenvalue C.cover, fun K _ _ => ?_⟩
  obtain ⟨i, b⟩ := w ℚ K
  obtain ⟨L, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.Main.equipped_exists
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L Θ).2
  obtain ⟨ι, hι⟩ := FiniteCoverTheory.Main.setting.infinite N hE
  have Λ (E : Type) [Field E] [NumberField E] : LanglandsGroupTheory.Labels N E := (FiniteCoverTheory.Main.setting.labels hE hA hι E).1.some
  let F := frame4 C hE hA Λ hι.choose_spec.1 hι.choose_spec.2
  have e := endInf F K
  have x := exactLifts exactUnramifiedLifts_holds ⟨F.toFrame3, fun E _ _ => s_sub (slicesOverRationalsImplication_holds Local.s_one) L Z Θ N hE hA E (Λ E)⟩ K i b (bare K).1
  have y := whole (bare ℚ).1 K (G.ur (bare K).1) i
  obtain ⟨o, l, c⟩ := (endAll F.toFrame3 K).2 w
  refine ⟨⟨C.coverK i b, fun L _ _ Θ hE α => ?_, o, G.grandOver F.toFrame o.1 o.2.2.1 l, c⟩,
    ⟨fun L _ _ Θ Z N ι hE hA hι Λ => ?_, (e.1 i b).2.1, (e.1 i b).2.2.2 (I.galois hE hA hι (Λ K)), e.2 w⟩, x, y.1, y.2.1, y.2.2.1 (bare K).1.2.2.1, y.2.2.2 x⟩
  · obtain ⟨X, e⟩ := C.frame L Θ hE
    have h := ((endAll X K).1 i b).1 α
    rwa [e] at h
  · obtain ⟨M, rfl⟩ := I.exists_family hE hA hι Λ
    have e := (endInf (frame4 C hE hA M hι.choose_spec.1 hι.choose_spec.2) K).1 i b
    exact ⟨e.1, e.2.2.1⟩

end GeneralLinearForms.Descent
