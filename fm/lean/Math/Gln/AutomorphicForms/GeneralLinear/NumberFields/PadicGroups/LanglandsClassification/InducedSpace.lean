import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.AdmissibleRepresentations.TwistsAndTensorProducts

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.Pairs (Place)

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' : ℕ} {h : m + m' = n} {τ : Irr v m} {τ' : Irr v m'} {e : Level v}

namespace ParabolicInducedRepresentation
variable (h τ τ') in
def IsParabolicEquivariant (f : GLv v n → τ.V ⊗[ℂ] τ'.V) : Prop := ∀ y a b g, Blocks h y a b → f (y * g) = levi τ τ' a b (f g)
variable {f : GLv v n → τ.V ⊗[ℂ] τ'.V}
theorem IsParabolicEquivariant.zero (H : IsParabolicEquivariant h τ τ' f) {y g} (hy : y ∈ parab m) (hg : f g = 0) : f (y * g) = 0 := by
  obtain ⟨a, b, c⟩ := exists_blocks h hy
  rw [H _ _ _ _ c, hg, map_zero]
theorem IsParabolicEquivariant.value (H : IsParabolicEquivariant h τ τ' f) (hf : ∀ κ ∈ e.grp n, ∀ g, f (g * κ) = f g) {o} (ho : o ∈ KO v n) : f o ∈ leviFixed τ τ' e :=
  (mem_leviFixed τ τ').2 fun a ha b hb => by
    have := (Level.conj_iff (inv_mem ho)).1 ((bd_mem_grp (h := h)).2 ⟨ha, hb⟩)
    rw [← H _ _ _ _ (blocks_bd h a b), ← hf _ this o]
    congr 1; group
variable (h τ τ' e) in
theorem exists_points : ∃ S : Finset (GLv v n), (∀ s ∈ S, s ∈ KO v n) ∧ ∀ f, IsParabolicEquivariant h τ τ' f → (∀ κ ∈ e.grp n, ∀ g, f (g * κ) = f g) → (∀ s ∈ S, f s = 0) → f = 0 := by
  obtain ⟨S, a, b⟩ := e.cover (Pairs.isCompact_integralGL₇ (n := n))
  refine ⟨S, fun s hs => a hs, fun f H hf c => funext fun g => ?_⟩
  obtain ⟨p, hp, κ, hκ, rfl⟩ := iwasawa_parab m g
  obtain ⟨s, hs, d, -⟩ := b κ hκ
  refine H.zero hp ?_
  rw [← c s hs, ← hf _ d s, mul_inv_cancel_left]

variable (h τ τ')
def space : Submodule ℂ (GLv v n → τ.V ⊗[ℂ] τ'.V) where
  carrier := {f | IsParabolicEquivariant h τ τ' f ∧ ∃ e : Level v, ∀ κ ∈ e.grp n, ∀ g, f (g * κ) = f g}
  add_mem' := by
    rintro f f' ⟨a, e, b⟩ ⟨a', e', b'⟩
    obtain ⟨d, c, c'⟩ := e.exists_le e'
    exact ⟨fun y _ _ g H => by rw [Pi.add_apply, Pi.add_apply, a _ _ _ _ H, a' _ _ _ _ H, map_add],
      d, fun κ H g => by rw [Pi.add_apply, Pi.add_apply, b _ (Level.mono c H), b' _ (Level.mono c' H)]⟩
  zero_mem' := ⟨fun _ _ _ _ _ => (map_zero _).symm, (Level.nonempty v).elim fun e => ⟨e, fun _ _ _ => rfl⟩⟩
  smul_mem' := by
    rintro c f ⟨a, e, b⟩
    exact ⟨fun y _ _ g H => by rw [Pi.smul_apply, Pi.smul_apply, a _ _ _ _ H, map_smul], e, fun κ H g => by rw [Pi.smul_apply, Pi.smul_apply, b _ H]⟩
def rep : Representation ℂ (GLv v n) (space h τ τ') where
  toFun y := (LinearMap.funLeft ℂ _ (· * y)).restrict fun f ⟨a, e, b⟩ => ⟨fun p _ _ g H => (congrArg f (mul_assoc ..)).trans (a _ _ _ _ H),
    (e.exists_conj y).imp fun d c κ H g => (congrArg f (by group)).trans (b _ (c.2 κ H) (g * y))⟩
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun g => congrArg f.1 (mul_one g))
  map_mul' y y' := LinearMap.ext fun f => Subtype.ext (funext fun g => congrArg f.1 (mul_assoc g y y').symm)
theorem admissible : IsAdmissible (rep h τ τ') := by
  refine isAdmissible_iff.2 ⟨smooth_iff_level.2 fun f => f.2.2.imp fun e a κ H => Subtype.ext (funext (a κ H)), fun e => ?_⟩
  obtain ⟨S, a, b⟩ := exists_points h τ τ' e
  have k (f : fixedBy (rep h τ τ') (e.grp n)) : ∀ κ ∈ e.grp n, ∀ g, f.1.1 (g * κ) = f.1.1 g := fun κ H => congrFun (congrArg Subtype.val (f.2 κ H))
  refine FiniteDimensional.of_injective (LinearMap.pi fun s : S => (LinearMap.proj s.1 ∘ₗ (space h τ τ').subtype ∘ₗ (fixedBy (rep h τ τ') (e.grp n)).subtype).codRestrict
    (leviFixed τ τ' e) fun f => f.1.2.1.value (k f) (a _ s.2)) ((injective_iff_map_eq_zero _).2 fun f H => ?_)
  exact Subtype.ext (Subtype.ext (b _ f.1.2.1 (k f) fun s hs => congrArg Subtype.val (congrFun H ⟨s, hs⟩)))
theorem exists_induced : ∃ (I : Adm v n) (ℓ : _), I.IsInduced h τ τ' ℓ := by
  refine ⟨⟨space h τ τ', rep h τ τ', admissible h τ τ'⟩, LinearMap.proj 1 ∘ₗ (space h τ τ').subtype, ?_⟩
  have k : (fun x g => (LinearMap.proj 1 ∘ₗ (space h τ τ').subtype : _ →ₗ[ℂ] τ.V ⊗[ℂ] τ'.V) (rep h τ τ' g x)) = Subtype.val := funext fun x => funext fun g => congrArg x.1 (one_mul g)
  refine Eq.mpr (congrArg (Set.BijOn · _ _) k) ⟨fun x _ => x.2, Subtype.val_injective.injOn, fun f H => ⟨⟨f, H⟩, trivial, rfl⟩⟩

variable {h τ τ'}
theorem IsParabolicEquivariant.right (H : IsParabolicEquivariant h τ τ' f) {φ : (Blk n m' → kv v) → ℂ} {y} (h0 : ∀ g, cornerRank m m' g < m' → f g = 0) (h1 : ∀ z, f (swapUnit v h * uni z) = φ z • y)
    (hy : y ∈ leviFixed τ τ' e) (hφ : ∀ z z', φ z ≠ 0 → ‖z'‖ ≤ ‖e.1‖ → φ (z' + z) = φ z) {D : Subgroup (GLv v n)}
    (hD : ∀ κ ∈ D, ∀ z, φ z ≠ 0 → uni z * κ * (uni z)⁻¹ ∈ e.grp n) : ∀ κ ∈ D, ∀ g, f (g * κ) = f g := by
  have k : ∀ κ ∈ D, ∀ g, f g ≠ 0 → f (g * κ) = f g := fun κ hκ g hg => by
    obtain ⟨p, hp, z, rfl⟩ := (openCell h).1 ((cornerRank_le h).eq_of_not_lt fun c => hg (h0 g c))
    have hz : φ z ≠ 0 := fun c => hg (H.zero hp (by rw [h1, c, zero_smul]))
    obtain ⟨_, ⟨hu, z', rfl⟩, c⟩ := grp_split' m' (hD κ hκ z hz)
    obtain ⟨a, b, d⟩ := exists_blocks h hp
    obtain ⟨a', b', d'⟩ := exists_blocks h ((swapUnit_parab h).2 c)
    have := d'.grp ((Level.conj_iff (swapUnit_mem_maximalCompact h)).1 (Level.mul_mem (hD κ hκ z hz) (Level.inv_mem hu)))
    rw [mul_assoc, H _ _ _ _ d, H _ _ _ _ d, h1, ← hφ z z' hz (uni_mem_grp.1 hu), ← (mem_leviFixed τ τ').1 hy _ this.1 _ this.2, ← map_smul, ← h1, ← H _ _ _ _ d', uni_add]
    congr 2; group
  intro κ hκ g
  by_cases c : f g = 0
  · by_contra c'
    exact c' (by simpa using (k _ (inv_mem hκ) (g * κ) (c ▸ c')).symm)
  · exact k κ hκ g c
variable (h) in
theorem exists_fun (φ : (Blk n m' → kv v) → ℂ) (y : τ.V ⊗[ℂ] τ'.V) : ∃ f, IsParabolicEquivariant h τ τ' f ∧ (∀ g, cornerRank m m' g < m' → f g = 0) ∧ ∀ z, f (swapUnit v h * uni z) = φ z • y := by
  let c (p : parab (v := v) (n := n) m × (Blk n m' → kv v)) : GLv v n := p.1.1 * (swapUnit v h * uni p.2)
  have i : Function.Injective c := fun p p' H => have := openCell_unique h p.1.2 p'.1.2 H; Prod.ext (Subtype.ext this.1) this.2
  let f := Function.extend c (fun p => leviRep τ τ' (parabProj h p.1) (φ p.2 • y)) 0
  have z g (H : cornerRank m m' g < m') : f g = 0 := Function.extend_apply' _ _ _ fun ⟨p, d⟩ => H.ne ((openCell h).2 ⟨_, p.1.2, _, d.symm⟩)
  have k (p : parab (v := v) (n := n) m) (t) : f (p.1 * (swapUnit v h * uni t)) = leviRep τ τ' (parabProj h p) (φ t • y) := i.extend_apply _ _ (p, t)
  clear_value f
  refine ⟨f, fun p a b g H => ?_, z, fun z => by simpa using k 1 z⟩
  rcases (cornerRank_le (k := m') (g := g) h).lt_or_eq with d | d
  · rw [z g d, z _ (by rwa [cornerRank_left H.parab]), map_zero]
  · obtain ⟨p', hp', t, rfl⟩ := (openCell h).1 d
    have hp := H.parab
    have d := H.unique (blocks_parabProj h ⟨p, hp⟩)
    have := k (⟨p, hp⟩ * ⟨p', hp'⟩) t
    rw [map_mul, rep_mul, ← k] at this
    rwa [← mul_assoc, d.1, d.2, ← leviRep_apply]
end ParabolicInducedRepresentation

end GeneralLinearForms.LocalBijection
