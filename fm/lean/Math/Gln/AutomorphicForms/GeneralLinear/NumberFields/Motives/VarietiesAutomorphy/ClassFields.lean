import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverRationals.AbsoluteCover

open Filter GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Galois GaussianFoundations.Laurent GaussianVarieties RankTwoForms.Planes

noncomputable section
namespace GeneralLinearForms.Link.VarietiesAutomorphy

theorem s_ground : St_ground := by
  obtain ⟨⟨τ, L₀, W, Γ, sep, dvd⟩⟩ : Nonempty SteinbergRankThree.Origin := inferInstance
  let A₀ : Grand.Arith L₀ := ⟨τ, W, Γ.Θ, Γ.primes_eq, sep, dvd⟩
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
    exists_curve := ⟨c.smooth, fun _ => rfl⟩ }, Z, N, ⟨Z.phase.codRestrict _ Z.pos_phase, Z.continuous_phase.subtype_mk _⟩, ⟨⟨_, ⟨A.W⟩⟩, A.readings, A.separating⟩, 
      fun v u h ι _ X hX => (congrArg _ ?_).trans (h ι X hX), fun K _ _ i => LanglandsGroupTheory.hasClassFields_ground (Γ.map R.ext) i⟩
  change N.act (Z.real (Z.pos u)) (N.act (Z.phase u)⁻¹⁻¹ X) = _
  rw [inv_inv, ← N.act.mul_apply _ _ hX, ← Z.real_comm, Z.real_mul_phase]

end GeneralLinearForms.Link.VarietiesAutomorphy
