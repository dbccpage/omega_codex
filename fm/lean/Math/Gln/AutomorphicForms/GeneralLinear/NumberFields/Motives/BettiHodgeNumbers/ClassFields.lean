import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.BettiHodgeNumbers.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.ClassFields

noncomputable section
namespace GeneralLinearForms.Link.BettiHodgeNumbers.GroundWithClassFields

section
open GaussianFoundations Filter Topology GaussianFoundations.Points.Hardness Arakelov Arakelov.Spectrum Maass Maass.HardSubspace₂ Maass.HardSubspace₂.Scales Maass.HardSubspace₂.Charges GaussianFoundations.Motives GaussianFoundations.Motives.Split

theorem exists_arith : ∃ (L : Lin) (_ : World L) (A : Grand.Arith L) (τ : Scale) (W : AllFields τ L) (Γ : RayClassTheory.Ground W), A.τ.base = A.τ.N ∧ A.Θ = Γ.Θ ∧
    ∀ (L' : Lin) [World L'] (φ : Ext L L') (K : Type) [Field K] [NumberField K] (i : K →+* Motives.Qbar), RayClassTheory.primeDiv (A.W.map φ) i = RayClassTheory.primeDiv (W.map φ) i := by
  obtain ⟨c, p, j₀, L, _, W, swaps, readings, h, bits, C, kurt⟩ := Spectrum.exists_allFields
  obtain ⟨e, L₀, _, Λ, ⟨G⟩⟩ := SteinbergRankThree.Origin.exists_ground W swaps (Fields.NumberFieldEmbedding.hasCharges bits kurt)
  have dvd (n : ℕ+) : ∀ᶠ i : ℕ in hyperfilter ℕ, (n : ℕ) ∣ i.factorial := Nat.hyperfilter_le_atTop ((eventually_ge_atTop (n : ℕ)).mono fun _ => Nat.dvd_factorial n.2)
  have fits : ∀ᶠ i in (Scale.factorial.stretch (hyperfilter ℕ) e).𝒰, Merge.Fits (τ := Scale.factorial.stretch (hyperfilter ℕ) e) i :=
    Scale.eventually_stretch.2 (.of_forall fun m => (dvd (e m)).mono fun i d => (mul_dvd_mul_right d i.factorial).trans (sq _).symm.dvd)
  let ψ := _root_.RankTwoForms.Merge.ext L₀
  obtain ⟨L₁, _, φ, -, large⟩ := Integers.largeExtensions.exists_large _ (G.map ψ).Θ.primes (Merge.hasSwaps (Λ.hasSwaps_neutral fun _ => swaps))
  have := ChargedBitReadingsExist.emb φ.toEmb φ.map_perm φ.neutral_iff.2 (ChargedBitReadingsExist.emb ψ.toEmb ψ.map_perm ψ.neutral_iff.2 (ChargedBitReadingsExist.limit Λ.toEquivariantLimit fun _ => readings))
  replace h := ((hasChains_limit Λ fun r l => .of_forall fun _ => h r l).ext ψ).ext φ
  refine ⟨L₁, _, ⟨_, (Merge.allFields fits (.stretch Λ fun _ => W)).map φ, ((G.map ψ).map φ).Θ, ((G.map ψ).map φ).primes_eq.trans ?_, Spectrum.separating h p,
    fun n => (Scale.eventually_stretch (τ := .factorial) (e := e)).2 (.of_forall fun _ => (dvd n).mono fun _ d => d.mul_left _)⟩, _, _, (G.map ψ).map φ, rfl, rfl, ?_⟩
  · rfl
  · intros; rfl
end

open Filter GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Galois GaussianFoundations.Laurent GaussianVarieties RankTwoForms.Planes

theorem ground : ∃ (_ : Ground) (Z : GaussianFoundations.Flow) (N : Cover Setting.Θ Z) (e : Z →ₜ* Setting.G), Ground.τ.base = Ground.τ.N ∧
    LanglandsGroupTheory.Equipped Setting.L ∧ LanglandsGroupTheory.IsAbsolute N ∧ (Function.Bijective fun u => ((.ofAdd (Z.pos u), (e u)⁻¹) : Setting.Z)) ∧
      (∀ v u, u ∈ N.act.periods v ↔ Setting.Fixes (.ofAdd (Z.pos u), (e u)⁻¹) v) ∧
      ∀ (K : Type) [Field K] [NumberField K] (i : K →+* Qbar), LanglandsGroupTheory.HasClassFields Setting.Θ (RayClassTheory.primeDiv Ground.matrices i) := by
  obtain ⟨L₀, _, A₀, τ, W, Γ, pl, hΘ, hd⟩ := exists_arith
  have := A₀.large
  obtain ⟨L, _, _, R, sw, -⟩ := RankTwoForms.exists_realisation (Grand.thetaCode L₀).cover (U := ∅) Set.countable_empty
  let A : Grand.Arith L := .map R.ext
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L A.Θ).2
  obtain ⟨s, s1, s2⟩ := V.scalars A.W
  let c : Moduli.SpecZ L (Grand.thetaCode L₀) := ⟨{ R with
    curve := R.base
    alg := Box.base_alg R
    code := ⟨(Grand.thetaCode L₀).A 0, fieldOf_self _ 0, fun z => by rw [Above.act_theta, zero_add]; rfl⟩
    off := fun t => by simpa using R.base.off (Flow.line.real t) }, fun _ => rfl, sw⟩
  have : CompactSpace Z.ker := inferInstance
  have cf (K : Type) [Field K] [NumberField K] (i : K →+* Qbar) : LanglandsGroupTheory.HasClassFields A.Θ (RayClassTheory.primeDiv A.W i) := by
    have h := LanglandsGroupTheory.hasClassFields_ground (Γ.map R.ext) i
    rw [← hd] at h
    have e : (Γ.map R.ext).Θ = A.Θ := congrArg (fun Θ : Integers.Theta L₀ => Θ.map R.ext.weak) hΘ.symm
    rw [e] at h
    exact h
  refine ⟨{
    L := L
    Θ := A.Θ
    scalars := s
    smul_scalars := s1
    Kbar := N.field
    isClosure := hA
    G := Z.ker
    galExt := N.galExt
    flow := fun t => N.act (Z.real t)
    flow_theta := fun a t => by rw [N.act_theta, Z.pos_real]
    flow_spec := fun h => ⟨by rw [Z.real_zero, N.act.one_apply h], (N.act.continuous h).comp Z.continuous_real, fun a => ⟨N.act.mem _ h, N.act.const _,
      fun t => by rw [Z.real_add, N.act.mul_apply _ _ h], fun g => (N.act.mul_apply _ _ h).symm.trans ((congrArg (N.act · _) (Z.real_comm _ _).symm).trans (N.act.mul_apply _ _ h))⟩⟩
    τ := A.τ
    dvd := A.dvd
    matrices := A.W
    primes_eq := A.primes_eq
    scalars_eq := s2
    hard := inferInstance
    exists_curve := ⟨c.smooth, fun _ => rfl⟩ }, Z, N, ⟨Z.phase.codRestrict _ Z.pos_phase, Z.continuous_phase.subtype_mk _⟩, pl, ⟨⟨_, ⟨A.W⟩⟩, A.readings, A.separating⟩, hA, ⟨fun u w h => ?_, fun z => ?_⟩,
      fun v u => forall₄_congr fun ι _ X hX => Eq.congr_left (congrArg _ (Eq.symm ?_)), cf⟩
  · rw [← Z.real_mul_phase u, ← Z.real_mul_phase w, show Z.pos u = Z.pos w from congrArg Prod.fst h,
      show Z.phase u = Z.phase w from congrArg Subtype.val (inv_injective (congrArg Prod.snd h))]
  · obtain ⟨t, g⟩ := z
    have p : Z.pos (Z.real t.toAdd * g⁻¹.1) = t.toAdd := by rw [Z.pos_mul, Z.pos_real, show Z.pos g⁻¹.1 = 0 from g⁻¹.2, add_zero]
    refine ⟨Z.real t.toAdd * g⁻¹.1, Prod.ext p (inv_eq_iff_eq_inv.2 (Subtype.ext ?_))⟩
    change Z.phase _ = g⁻¹.1
    rw [Z.phase_apply, p, ← mul_assoc, ← Z.real_add, neg_add_cancel]
    exact (congrArg (· * _) Z.real_zero).trans (one_mul _)
  change N.act (Z.real (Z.pos u)) (N.act (Z.phase u)⁻¹⁻¹ X) = _
  rw [inv_inv, ← N.act.mul_apply _ _ hX, ← Z.real_comm, Z.real_mul_phase]

open Setting Ground Pascal in
theorem gal_surjective [Ground] : Function.Surjective (gal : Z → Qbar ≃+* Qbar) := by
  obtain ⟨f, -, onto, hf⟩ := numberFields.exists_onto galExt ((SitedFieldEmbedding.id L).toPartialFieldEmb _) (fun _ _ _ _ => Iff.rfl) (by
    intro ι _ X h
    obtain ⟨Y, hY, rfl⟩ := h
    exact field_le hY)
  intro σ
  obtain ⟨g, hg⟩ := onto (AlgEquiv.ofRingEquiv (f := σ) fun x => by simp)
  refine ⟨(1, g), ?_⟩
  have : galOf (1, g) = f g := translate_injective (t := 0) fun X x => by
    have h := hf g⁻¹ x
    have a := (flow_spec (galExt.mem g⁻¹ (field_le x))).1.symm.trans (act_eq (1, g) x)
    refine .trans ?_ a
    refine .trans ?_ h.symm
    change _ = translate matrices 0 (f g⁻¹)⁻¹ X
    rw [map_inv, inv_inv]
  rw [gal_eq, this, hg]
  rfl

end GeneralLinearForms.Link.BettiHodgeNumbers.GroundWithClassFields
