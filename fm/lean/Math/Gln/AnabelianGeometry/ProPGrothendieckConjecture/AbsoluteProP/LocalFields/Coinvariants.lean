import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFieldSteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup Filter Topology
section
variable {E A : Type} [Group E] [TopologicalSpace E] [CommGroup A] [MulDistribMulAction E A] {I : Subgroup E} {φ : E} {v w : E → A}
omit [TopologicalSpace E] in
theorem c4_mul (g h : E) (w : E → A) : tw (g * h) w = tw g (tw h w) := funext fun x => by simp [tw, mul_smul, mul_assoc]
omit [TopologicalSpace E] in
theorem c4_one (w : E → A) : tw 1 w = w := funext fun x => by simp [tw]
theorem c4_zd (a : IsCocycleOn I v) (b : IsCocycleOn I w) : IsCocycleOn I (v / w) :=
  ⟨a.1.div b.1, fun x m y n => by simp only [Pi.div_apply, a.2 x m y n, b.2 x m y n, smul_div', div_mul_div_comm]⟩
theorem c4_z1 : IsCocycleOn I (1 : E → A) := ⟨.const 1, by simp⟩
theorem c4_div : Bd I φ v → Bd I φ w → Bd I φ (v / w) := fun ⟨s, a, b, c⟩ ⟨t, d, e, f⟩ =>
  ⟨s / t, a / d, c4_zd b e, fun x m => by
    simp only [Pi.div_apply, c x m, f x m, tw, div_eq_mul_inv, mul_inv, inv_inv, smul_mul', smul_inv']; ac_rfl⟩
theorem c4_b1 : Bd I φ (1 : E → A) := ⟨1, 1, c4_z1, by simp [tw]⟩
theorem c4_eq (h : ∀ x ∈ I, v x = w x) : Bd I φ w → Bd I φ v := fun ⟨s, a, b, c⟩ => ⟨s, a, b, fun x m => (h x m).trans (c x m)⟩
variable [IsTopologicalGroup E] [n : I.Normal]
theorem c4_lc (a : IsCocycleOn I w) : IsLocallyConstant fun z : E × I => w (z.1⁻¹ * z.2 * z.1) :=
  a.1.comp_continuous (f := fun z : E × I => (⟨_, n.conj_mem' _ z.2.2 z.1⟩ : I)) (Continuous.subtype_mk (by fun_prop) _)
theorem c4_tw (g : E) (a : IsCocycleOn I w) : IsCocycleOn I (tw g w) :=
  ⟨((c4_lc a).comp_continuous (.prodMk_right g)).comp (g • ·), fun x m y o => by
    have := a.2 _ (n.conj_mem' x m g) _ (n.conj_mem' y o g)
    simp only [mul_assoc, mul_inv_cancel_left] at this
    simp only [tw, mul_assoc, this, smul_mul', ← mul_smul, mul_inv_cancel_left]⟩
variable (A I φ) in
def c4_K : Subgroup E where
  carrier := {g | ∀ w : E → A, IsCocycleOn I w → Bd I φ (tw g w / w)}
  one_mem' w _ := by rw [c4_one, div_self']; exact c4_b1
  mul_mem' {g h} a b w z := by
    have := c4_div (a _ (c4_tw h z)) (c4_div c4_b1 (b w z))
    rwa [one_div_div, div_div_div_cancel_right, ← c4_mul] at this
  inv_mem' {g} a w z := by
    have := c4_div c4_b1 (a _ (c4_tw g⁻¹ z))
    rwa [← c4_mul, mul_inv_cancel, c4_one, one_div_div] at this
theorem c4_gen [CompactSpace I] (u : ∀ᶠ g in 𝓝 (1 : E), ∀ a : A, g • a = a) (d : ∀ K : Subgroup E, I ≤ K → φ ∈ K → Dense (K : Set E)) (g : E) (z : IsCocycleOn I w) : Bd I φ (tw g w / w) := by
  have s : ∀ᶠ g in 𝓝 (1 : E), ∀ x ∈ (Set.univ : Set I), w (g⁻¹ * x * g) = w x := isCompact_univ.eventually_forall_of_forall_eventually fun x _ => by
    filter_upwards [(c4_lc z).eventually_eq (1, x), (z.1.comp_continuous continuous_snd).eventually_eq ((1 : E), x)] with y a b
    rw [a]; simpa using b.symm
  have t : Tendsto (fun k => k⁻¹ * g) (𝓝 g) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (inv_mul_cancel g)
  have D := d (c4_K A I φ) (fun x m w z => ⟨1, w x, c4_z1, fun y o => by
    have := z.2 x m _ (n.conj_mem' y o x)
    rw [← mul_assoc, mul_inv_cancel_left, z.2 y o x m] at this
    simp only [tw, Pi.div_apply, Pi.one_apply, smul_one, div_one, one_mul]
    rw [div_eq_div_iff_mul_eq_mul, mul_comm, ← this, mul_comm]⟩) fun w z => ⟨w, 1, z, by simp⟩
  obtain ⟨k, ⟨a, b⟩, m⟩ := mem_closure_iff_nhds.1 (D g) _ (t.eventually (u.and s))
  refine c4_eq (fun x o => ?_) (m w z)
  rw [← mul_inv_cancel_left k g, c4_mul]
  exact congrArg (fun y => k • y / w x) ((a _).trans (b ⟨_, n.conj_mem' x o k⟩ trivial))
end
theorem c4_of : L1 → C4 := fun l1 p _ G o A _ _ _ _ U _ _ u h φ f => by
  obtain ⟨a, b⟩ := (l1 p).2.2.2.2 (PadicInertiaSubgroup₂ p) (by simp)
  have : CompactSpace G := isCompact_iff_compactSpace.1 (G.isClosed_of_isOpen o).isCompact
  have : CompactSpace ((PadicInertiaSubgroup₂ p).subgroupOf G) := isCompact_iff_compactSpace.1 (b.preimage continuous_subtype_val).isCompact
  refine ⟨fun w g => c4_gen (mem_of_superset (u.mem_nhds U.one_mem) fun g m => (h g m).2) (fun K i m g => ?_) g, fun _ _ => c4_div⟩
  have : G ⊓ PadicInertiaSubgroup₂ p ⊔ zpowers φ.1 ≤ K.map G.subtype := sup_le (fun x c => ⟨⟨x, c.1⟩, i c.2, rfl⟩) (zpowers_le_of_mem ⟨φ, m, rfl⟩)
  exact closure_subtype.2 (closure_mono this (f.2.2.le g.2))
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
