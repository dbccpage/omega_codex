import Gln.GaussianModel.ArthurParameters.AmbientVariety.FormalScheme.SectionValues
import Gln.GaussianModel.ArthurParameters.AmbientVariety.FormalScheme.Embedding
import Gln.GaussianModel.ArthurParameters.AmbientVariety.FormalScheme.Disconnected

noncomputable section
namespace ArthurParameters.Ambient.Setup.Base

open RamanujanBound Legs
open TopologicalSpace
variable {𝔖 : Setup} (𝔅 : 𝔖.Base)

abbrev space : FormalPrespace 𝔖.k 𝔖.F.p where
  toRings := 𝔅.rings
  d := 𝔖.d
  r := 𝔖.r
  c := 𝔖.c
  d_eq := rfl
  two_le := 𝔖.two_le
  IsChart := 𝔅.IsChart
  weight j := 𝔖.weight j
  weight_pos j := 𝔖.weight_pos j
  t := t
  t_mem j c := (c.isEquation j).1
  t_res l j c c' := c.t_res c' l j
  exists_unit c := let ⟨y, u⟩ := c.jac; ⟨_, jac_mem y, u⟩
  noetherian c := c.sheet.some.noetherian
  complete c := c.sheet.some.complete c.radical_eq
  exists_basis c := c.jac.imp fun _ => c.sheet.some.isPBasis
  finiteType c := c.sheet.some.finiteType c.radical_eq.ge
  exists_point {U} φ c z := by
    obtain ⟨T, a, s, -, k, x, o, e⟩ := c.sheet.some.exists_display φ (fun f m => (c.radical_eq.ge m).imp fun _ m => (map_pow ..).symm.trans (z _ m)) (.id _ _)
    have := val₀_of_pt (o.map s) (over_pick (o s)) (pt_pick ..).symm
    rw [val₀_map o, e, ← AlgHom.comp_assoc, k] at this
    exact ⟨_, o s, AlgHom.congr_fun this⟩
  exists_basic c := c.exists_basic
  exists_function h c := c.sheet.some.exists_function h
  fraction l f g n c m b m' := c.fraction l (f := ⟨f, m⟩) b n ⟨g, m'⟩
  kernel l f a _ c m b m' := c.kernel l (f := ⟨f, m⟩) (a := ⟨a, m'⟩) b
  ample := ample
  finite := finite
  proper := proper
  jac := jac
  jac_mem := jac_mem
  leibniz := jac_leibniz
  res_jac := res_jac
  exists_jac c := c.jac

open Filter in
theorem eventually_embeds [Formal.IsLocallyFinite 𝔖.k 𝔖.F.p] :
    ∀ᶠ l : ℕ in atTop, ∀ n > 0, l.factorial ∣ n → ∀ᶠ c in atTop, ∃ f : Fin c → Form 𝔅.Γ n, Form.Embeds f := by
  choose U mem c e pos s d b h using 𝔅.space.exists_fractions
  obtain ⟨t, cover⟩ := isCompact_univ.elim_finite_subcover (fun z => (U z : Set 𝔅.Z)) (fun z => (U z).2) fun z _ => Set.mem_iUnion.2 ⟨z, mem z⟩
  filter_upwards [eventually_all.2 fun z : t => IsChart.eventually_separates (c z) (pos z) (d z) (b z) (h z)] with l h n p dvd
  choose A fin sep using fun z => h z n p dvd
  obtain ⟨j, f, e⟩ := (Set.finite_iUnion fin).fin_embedding
  filter_upwards [eventually_ge_atTop j] with i le
  refine ⟨_, embeds (f := fun i : Fin i => if h : i < j then f ⟨i, h⟩ else 0) fun z => ?_⟩
  obtain ⟨w, a, b⟩ := Set.mem_iUnion₂.1 (cover (Set.mem_univ z))
  refine ⟨_, b, c w, _, fun g m => ?_, sep ⟨w, a⟩⟩
  obtain ⟨i, rfl⟩ := e.ge (Set.mem_iUnion_of_mem _ m)
  exact ⟨i.castLE le, by simp⟩

end ArthurParameters.Ambient.Setup.Base
