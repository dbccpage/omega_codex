import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverRationals.Steps
import Gln.GaussianModel.Varieties.Pascal.Existence

open Filter GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Galois GaussianFoundations.Laurent GaussianVarieties RankTwoForms.Planes

noncomputable section
namespace GeneralLinearForms.Link.V

theorem scalars {τ : Maass.Scale} {L : Lin} [World L] (W : Maass.AllFields τ L) : ∃ s : Qbar →+* Op (constants L).lin, (∀ (g : Equiv.Perm Site) x, g • s x = s x) ∧
    ∀ {Q} (𝔉 : Frame W Q) (x : Qbar), (𝔉.act fun _ => x • 1).graph = (constants L).incl (s x).graph := by
  let y (x : Qbar) : Op L := ⟨AddMonoidHom.mk' (fun u => Pascal.num W (fun _ => x) (fun _ => u) ()) fun _ _ => congrFun (map_add _ ..) (), _, fun _ _ => (Pascal.num W fun _ => x).rel_graph⟩
  have gy (x) : (y x).graph = (Pascal.num W fun _ => x).graph := Lin.Sub.rel_ext fun v w => Op.rel_graph.trans (Iff.trans (by simp [funext_iff, Unique.forall_iff]; rfl) Lin.Map.rel_graph.symm)
  have nt (x : Qbar) : Neutral (Pascal.num W fun _ => x).graph := Lin.Map.mor_zero_iff.1 ((Pascal.anyFrame W _).mor_act (Pascal.entries_smul (Maass.AllFields.SizeOn.const x)))
  have ex (x : Qbar) : ∃ z : Op (constants L).lin, (constants L).incl z.graph = (y x).graph := by
    obtain ⟨Y, hY⟩ := (constants L).exists_incl (nt x)
    obtain ⟨z, rfl⟩ := (Op.exists_graph (Γ := Y)).2 ⟨(constants L).incl.eq_iff.1 (by rw [Hom.map_map, hY, ← gy, Op.graph_fst, Lax.map_top]),
      (constants L).incl.eq_iff.1 (by rw [Hom.map_comap, hY, ← gy, Op.graph_inr, Lax.map_bot])⟩
    exact ⟨z, hY.trans (gy x).symm⟩
  choose z hz using ex
  let f := Op.mapHom (constants L).incl.toHom
  have gf (a) : (f a).graph = (constants L).incl a.graph := Op.graph_map ..
  have fz (x) : f (z x) = y x := Op.graph_inj.1 ((gf _).trans (hz x))
  have inj : Function.Injective f := fun a b h => Op.graph_inj.1 ((constants L).incl.eq_iff.1 (by rw [← gf, h, gf]))
  refine ⟨.mk' ⟨⟨z, inj ?_⟩, fun a b => inj ?_⟩ fun a b => inj ?_, fun g x => Op.graph_inj.1 ((constants L).incl.eq_iff.1 ?_), fun F x => ?_⟩
  · rw [fz, map_one]
    exact Subtype.ext (AddMonoidHom.ext fun u => congrArg (fun m : L.Map Unit Unit => m (fun _ => u) ()) Pascal.num_one)
  · simp only [map_mul, fz]
    exact Subtype.ext (AddMonoidHom.ext fun u => congrArg (fun m : L.Map Unit Unit => m (fun _ => u) ()) (Pascal.num_mul (.const a) (.const b)))
  · change f (z (a + b)) = f (z a + z b)
    simp only [map_add, fz]
    exact Subtype.ext (AddMonoidHom.ext fun u => congrArg (fun m : L.Map Unit Unit => m (fun _ => u) ()) (Pascal.num_add (.const a) (.const b)))
  · change (constants L).incl (g • z x).graph = (constants L).incl (z x).graph
    rw [Op.graph_smul, SitedFieldEmbedding.map_perm, hz, gy]
    exact On.fixed ((Pascal.anyFrame W _).on_scalar (.const x)) (by simp)
  · change _ = (constants L).incl (z x).graph
    rw [hz, gy, Pascal.act_smul F (.const x) (by simp), F.act_one, mul_one]

theorem ground {L₀ : Lin} [World L₀] (A₀ : Grand.Arith L₀) : ∃ (_ : Ground) (Z : GaussianFoundations.Flow) (N : Cover Setting.Θ Z) (e : Z →ₜ* Setting.G), Ground.τ = A₀.τ ∧
    LanglandsGroupTheory.Equipped Setting.L ∧ LanglandsGroupTheory.IsAbsolute N ∧ (Function.Bijective fun u => ((.ofAdd (Z.pos u), (e u)⁻¹) : Setting.Z)) ∧
      ∀ v u, u ∈ N.act.periods v ↔ Setting.Fixes (.ofAdd (Z.pos u), (e u)⁻¹) v := by
  have := A₀.large
  obtain ⟨L, _, _, R, sw, -⟩ := RankTwoForms.exists_realisation (Grand.thetaCode L₀).cover (U := ∅) Set.countable_empty
  let A : Grand.Arith L := .map R.ext
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L A.Θ).2
  obtain ⟨s, s1, s2⟩ := scalars A.W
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
    exists_curve := ⟨c.smooth, fun _ => rfl⟩ }, Z, N, ⟨Z.phase.codRestrict _ Z.pos_phase, Z.continuous_phase.subtype_mk _⟩, rfl, ⟨⟨_, ⟨A.W⟩⟩, A.readings, A.separating⟩, hA, ⟨fun u w h => ?_, fun z => ?_⟩,
      fun v u => forall₄_congr fun ι _ X hX => Eq.congr_left (congrArg _ (Eq.symm ?_))⟩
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

theorem s_ground : St_ground :=
  let ⟨_, _, ⟨A⟩⟩ := Grand.exists_arith; let ⟨g, Z, N, e, _, a, b, _, c⟩ := ground A; ⟨g, Z, N, e, a, b, fun v u => (c v u).1⟩

end GeneralLinearForms.Link.V
