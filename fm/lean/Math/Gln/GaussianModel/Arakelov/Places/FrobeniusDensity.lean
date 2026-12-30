import Gln.GaussianModel.Arakelov.Places.Defs
import Gln.GaussianModel.Varieties.Tate.LieLFunction

noncomputable section
namespace Arakelov.Places
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Filter Topology GaussianVarieties Setting
variable [Setting] {A : Type} [NormedRing A] [NormedAlgebra ℝ A]

def anti (z : Z) : Z := (z.1, z.2⁻¹)

@[simp] theorem anti_anti (z : Z) : anti (anti z) = z := by simp [anti]
@[simp] theorem anti_one : anti 1 = 1 := by simp [anti]
@[simp] theorem anti_mul (z w : Z) : anti (z * w) = anti w * anti z := Prod.ext (mul_comm ..) (mul_inv_rev ..)
@[simp] theorem modulus_anti (z : Z) : modulus (anti z) = modulus z := rfl
@[fun_prop] theorem continuous_anti : Continuous anti := continuous_fst.prodMk continuous_snd.inv

structure IsLevel {Z' : Flow} (N : Cover Θ Z') (q : Z →ₜ* Z') : Prop where
  surjective : Function.Surjective q
  pos (z) : Z'.pos (q z) = z.1.toAdd
  real (t) : q (.ofAdd t, 1) = Z'.real t
  le : N.field ≤ Kbar
  act {ι : Type} [Finite ι] {X : L.Sub ι} (z) : N.field X → N.act (q z) X = act (anti z) X
  lift {v u} : u ∈ N.act.periods v → ∃ z, q z = u ∧ Fixes (anti z) v

theorem exists_level {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [TopologicalSpace.MetrizableSpace H] (q : G →* H)
    (c : Continuous q) (s : Function.Surjective q) : ∃ N : Integers.Cover Θ (.prod H), IsLevel N (.prodMap (.id _) ⟨q, c⟩) := by
  obtain ⟨N, E, mem, eq⟩ := (facts galExt Θ.constants_le).quotient q c s
  have le : N ≤ Kbar := fun _ _ _ m => (mem.1 m).1
  have h {ι : Type} [Finite ι] {X : L.Sub ι} (m : N X) := flow_spec (le m)
  have stable {ι : Type} [Finite ι] {X : L.Sub ι} (t) (m : N X) : N (flow t X) :=
    mem.2 ⟨((h m).2.2 t).1, fun g k => by rw [← ((h m).2.2 t).2.2.2, (mem.1 m).2 g k]⟩
  have comm {ι : Type} [Finite ι] {X : L.Sub ι} (m : N X) (t) : ∀ g, E g (flow t X) = flow t (E g X) :=
    s.forall.2 fun g => by rw [eq _ m, eq _ (stable t m), ((h m).2.2 t).2.2.2]
  let ρ (u : Flow.prod H) := (flow (Flow.pos _ u)).comp (E (Flow.snd H u)) fun _ _ _ m => le (E.mem _ m)
  have base {ι : Type} [Finite ι] u {X : L.Sub ι} (m : Θ.field X) : ρ u X = flow (Flow.pos _ u) X := by simp [ρ, (E.fixed_iff.1 m).2]
  have inr {ι : Type} [Finite ι] g {X : L.Sub ι} (m : N X) : ρ (Flow.inr H g) X = E g X := (h (E.mem g m)).1
  refine ⟨⟨⟨N, ⟨ρ, Θ.constants_le.trans E.le, fun _ _ m => stable _ (E.mem _ m), fun m => (inr 1 m).trans (E.one_apply m), fun u u' X m => ?_,
    fun {_ _ X} m => ?_, fun u X n => (base u (Θ.constants_le n)).trans (((flow_spec (Setting.constants_le n)).2.2 _).2.1 n)⟩, E.le, by simp [base, flow_theta]⟩,
    fun g p k => ?_, fun m k => E.fixed_iff.2 ⟨m, fun g => inr g m ▸ k _ rfl⟩⟩, Function.surjective_id.prodMap s, fun _ => rfl, fun _ => Prod.ext rfl q.map_one, le,
    fun z m => congrArg (flow z.1.toAdd ·) ((eq z.2 m).trans (by simp [anti])), fun {v u} k => ?_⟩
  · simp [ρ, E.mul_apply _ _ m, ((h (E.mem _ (E.mem _ m))).2.2 _).2.2.1, comm (E.mem _ m)]
  · refine continuous_iff_continuousAt.2 fun z => (((h (E.mem (Flow.snd H z) m)).2.1.comp (Flow.continuous_pos _)).tendsto z).congr_dist ?_
    simpa [ρ, le (E.mem _ m)] using (tendsto_const_nhds (x := E (Flow.snd H z) X)).dist (((E.continuous m).comp (map_continuous (Flow.snd H))).tendsto z)
  · have e : Flow.inr H (Flow.snd H g) = g := Flow.prod_ext p.symm rfl
    rw [← e, E.faithful (Flow.snd H g) fun ι _ X m => by rw [← inr _ m, e]; exact k ι X m, _root_.map_one]
  obtain ⟨g, e⟩ := s (Flow.snd H u)
  have : CompactSpace q.ker := isCompact_iff_compactSpace.1 (isClosed_singleton.preimage c).isCompact
  obtain ⟨a, f⟩ := (subExt galExt q.ker).conjugate_point (act (.ofAdd (Flow.pos _ u), g⁻¹)) ((SitedFieldEmbedding.id L).toPartialFieldEmb _) (point v) (point v) fun ι _ X m =>
    have m := mem.2 ((fixedBy_apply ..).1 m)
    (k ι X m).symm.trans (congrArg (val v ·) (show ρ u X = _ by simp [ρ, act, ← e, eq _ m]))
  exact ⟨(.ofAdd (Flow.pos _ u), a * g), Prod.ext rfl (show q (a * g) = Flow.snd H u by simp [e, q.mem_ker.1 a.2]),
    fun ι _ X m => .trans (congrArg (val v ·) (by simp [act, anti, galExt.mul_apply _ _ m])) (f m).symm⟩

theorem exists_lie (ρ : Z →ₜ* A) : ∃ (Z' : Flow) (N : Cover Θ Z') (q : Z →ₜ* Z') (ρ' : Z' →ₜ* A), Z'.Lie ∧ IsLevel N q ∧ (∀ z, ρ' (q z) = ρ z) ∧
    ∀ z, modulus z = 1 → ρ z = 1 → q z = 1 := by
  let π := ρ.1.comp (.inr _ G)
  have s := QuotientGroup.mk'_surjective π.ker
  have inj : Function.Injective (QuotientGroup.lift π.ker π le_rfl) := (injective_iff_map_eq_one _).2 (s.forall.2 fun g => (QuotientGroup.eq_one_iff (N := π.ker) g).2)
  have c : Continuous (QuotientGroup.lift π.ker π le_rfl) := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (ρ.2.comp (.prodMk_right 1))
  have := (c.isClosedEmbedding inj).metrizableSpace
  obtain ⟨N, l⟩ := exists_level _ QuotientGroup.continuous_mk s
  have e (z : Z) : ρ (z.1, 1) * ρ (1, z.2) = ρ z := by rw [← _root_.map_mul, Prod.fst_mul_snd]
  exact ⟨_, N, _, ⟨⟨⟨fun u => ρ (u.1, 1) * QuotientGroup.lift π.ker π le_rfl u.2, (e 1).trans (_root_.map_one ρ)⟩,
    l.surjective.forall₂.2 fun z w => (e (z * w)).trans ((_root_.map_mul ρ ..).trans (congrArg₂ _ (e z) (e w)).symm)⟩,
      (ρ.2.comp (continuous_fst.prodMk continuous_const)).mul (c.comp continuous_snd)⟩,
    lie_iff.2 (Integers.noSmallSubgroups_of_injective ((Flow.snd _).comp ⟨Subgroup.subtype _, continuous_subtype_val⟩)
      (fun a b e => Subtype.ext (Flow.prod_ext (Eq.trans a.2 (Eq.symm b.2)) e)) (Galois.noSmallSubgroups_of_injective _ c inj)), l, e, fun z m k =>
    have one : z.1 = 1 := (Real.exp_eq_one_iff _).1 m
    Prod.ext one ((QuotientGroup.eq_one_iff z.2).2 ((congrArg ρ (Prod.ext one.symm rfl : (1, z.2) = z)).trans k))⟩

theorem chebotarev (ρ : Z →ₜ* A) (back : MapClusterPt 1 atTop fun n : ℕ => ρ (.ofAdd n, 1)) {C : Set A} (closed : IsClosed C)
    (h : ∀ᶠ x in likely Θ.primes, ∀ z g, modulus z = x.1 → Fixes (anti z) x.2 → ρ (g * z * g⁻¹) ∈ C) (z) : ρ z ∈ C := by_contra fun out => by
  obtain ⟨Z', N, q, ρ', lie, l, e, -⟩ := exists_lie ρ
  obtain ⟨U, u, V, v, sub⟩ := mem_nhds_prod_iff.1 (((map_continuous ρ').fst'.mul continuous_snd).tendsto' (q z, 1) (ρ z) (by simp [e]) (closed.compl_mem_nhds out))
  obtain ⟨r, pos, ball⟩ := Metric.mem_nhds_iff.1 u
  obtain ⟨n, near, u, w, mem, conj, d⟩ := ((back.frequently v).and_eventually (tendsto_natCast_atTop_atTop.eventually
    (N.dense_periods lie (Q := fun u => ∀ g, ρ' (g * u * g⁻¹) ∈ C) ((h.filter_mono most_le_likely).mono fun x h u m k => l.surjective.forall.2 fun g => by
      obtain ⟨z, rfl, fix⟩ := l.lift m
      rw [← _root_.map_inv, ← _root_.map_mul, ← _root_.map_mul, e]
      exact h z g (by rw [modulus_apply, ← l.pos, k, Real.exp_log (mod_cast x.1.2.pos)]) fix) (q z) pos))).exists
  obtain ⟨g, rfl⟩ := isConj_iff.1 conj
  refine sub (a := (g⁻¹ * (u * Z'.real (-n)) * g, _)) ⟨ball (d.trans_eq' (by rw [← dist_mul_left g⁻¹, ← dist_mul_right _ _ g]; congr 1; group)), near⟩ ?_
  simpa only [← e, l.real, Pi.mul_apply, ← _root_.map_mul, show g⁻¹ * (u * Z'.real (-n)) * g * Z'.real n = g⁻¹ * u * g⁻¹⁻¹ by
    rw [mul_assoc _ g, ← Z'.real_comm n g]; simp [mul_assoc, Z'.real_neg]] using mem g⁻¹

end Arakelov.Places
