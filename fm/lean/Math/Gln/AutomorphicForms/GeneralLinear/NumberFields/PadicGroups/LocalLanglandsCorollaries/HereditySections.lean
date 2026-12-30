import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.GenericSteps

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection.InducedSectionsHeredity
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Pairs (Place)
open ParabolicInducedRepresentation

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' k i j : ℕ}
section
variable (τ : Adm v m) (τ' : Adm v m') (a a' : GLv v m) (b b' : GLv v m')
theorem levi_eq : Adm.levi τ τ' a b = sqrtDelta a b • TensorProduct.map (τ.ρ a) (τ'.ρ b) := rfl
theorem levi_tmul (x y) : Adm.levi τ τ' a b (x ⊗ₜ y) = sqrtDelta a b • (τ.ρ a x ⊗ₜ τ'.ρ b y) := rfl
theorem levi_mul : Adm.levi τ τ' (a * a') (b * b') = Adm.levi τ τ' a b * Adm.levi τ τ' a' b' := by simp only [levi_eq, sqrtDelta_mul, map_mul, TensorProduct.map_mul, smul_mul_smul_comm]
theorem levi_one : Adm.levi τ τ' 1 1 = 1 := by simp [Adm.levi, TensorProduct.map_one]
def leviRep : Representation ℂ (GLv v m × GLv v m') (τ.V ⊗[ℂ] τ'.V) := ⟨⟨fun p => Adm.levi τ τ' p.1 p.2, levi_one τ τ'⟩, fun _ _ => levi_mul ..⟩
theorem leviRep_apply : leviRep τ τ' (a, b) = Adm.levi τ τ' a b := rfl
theorem exists_level_levi (e : Level v) (y : τ.V ⊗[ℂ] τ'.V) : ∃ d : Level v, ‖d.1‖ ≤ ‖e.1‖ ∧ ∀ a ∈ d.grp m, ∀ b ∈ d.grp m', Adm.levi τ τ' a b y = y := by
  induction y generalizing e with
  | tmul x x' =>
    obtain ⟨d, i, j⟩ := τ.exists_level_le e (Set.finite_singleton x)
    obtain ⟨d', i', j'⟩ := τ'.exists_level_le d (Set.finite_singleton x')
    exact ⟨d', i'.trans i, fun a ha b hb => by rw [levi_tmul, sqrtDelta_unit (Level.norm_det ha) (Level.norm_det hb), one_smul, j x rfl a (Level.mono i' ha), j' x' rfl b hb]⟩
  | add x x' p p' =>
    obtain ⟨d, i, j⟩ := p e
    obtain ⟨d', i', j'⟩ := p' d
    exact ⟨d', i'.trans i, fun a ha b hb => by rw [map_add, j a (Level.mono i' ha) b (Level.mono i' hb), j' a ha b hb]⟩
theorem smooth_leviRep : Smooth (leviRep τ τ') := smooth_iff.2 fun y => (Level.nonempty v).elim fun e => have ⟨d, _, h⟩ := exists_level_levi τ τ' e y
  mem_of_superset (prod_mem_nhds (d.mem_nhds m) (d.mem_nhds m')) fun g c => h g.1 c.1 g.2 c.2
theorem mean_leviRep {A : Subgroup (GLv v m)} {B : Subgroup (GLv v m')} (hA : IsCompact (A : Set (GLv v m))) (hB : IsCompact (B : Set (GLv v m'))) (a : A ≤ KO v m) (b : B ≤ KO v m') :
    mean (leviRep τ τ') (A.prod B) = TensorProduct.map (τ.mean A) (τ'.mean B) := TensorProduct.ext' fun x x' => by
  have hC : IsCompact (A.prod B : Set (GLv v m × GLv v m')) := hA.prod hB
  have s := smooth_leviRep τ τ'
  have k {g g'} (i : g ∈ A) (j : g' ∈ B) (y y') : leviRep τ τ' (g, g') (y ⊗ₜ y') = τ.ρ g y ⊗ₜ τ'.ρ g' y' := by
    rw [leviRep_apply, levi_tmul, sqrtDelta_unit (Pairs.mem_integralGL_iff_norm_det_eq_one.1 (a i)).2 (Pairs.mem_integralGL_iff_norm_det_eq_one.1 (b j)).2, one_smul]
  rw [TensorProduct.map_tmul, ← mean_of_fixed s hC (x := τ.mean A x ⊗ₜ τ'.mean B x') fun g c => by rw [k c.1 c.2, mean_fixed τ.smooth hA x _ c.1, mean_fixed τ'.smooth hB x' _ c.2]]
  refine (apply_mean_const τ'.smooth hB (mean (leviRep τ τ') (A.prod B) ∘ₗ TensorProduct.mk ℂ _ _ (τ.mean A x)) fun g' j => ?_).symm
  refine apply_mean_const τ.smooth hA (mean (leviRep τ τ') (A.prod B) ∘ₗ (TensorProduct.mk ℂ _ _).flip (τ'.ρ g' x')) fun g i => ?_
  exact (congrArg _ (k i j x x').symm).trans (mean_move s hC ⟨i, j⟩ _)
def leviFixed (e : Level v) : Submodule ℂ (τ.V ⊗[ℂ] τ'.V) := fixedBy (leviRep τ τ') ((e.sub m).prod (e.sub m') : Subgroup _)
theorem mem_leviFixed {e : Level v} {y} : y ∈ leviFixed τ τ' e ↔ ∀ a ∈ e.grp m, ∀ b ∈ e.grp m', Adm.levi τ τ' a b y = y := ⟨fun h a c b d => h (a, b) ⟨c, d⟩, fun h g c => h _ c.1 _ c.2⟩
theorem leviFixed_eq (e : Level v) : leviFixed τ τ' e = LinearMap.range (TensorProduct.mapIncl (τ.fixed e) (τ'.fixed e)) := by
  rw [leviFixed, ← range_mean (smooth_leviRep τ τ') ((e.compact m).prod (e.compact m')), mean_leviRep τ τ' (e.compact m) (e.compact m') e.level_le_maximalCompact e.level_le_maximalCompact,
    TensorProduct.range_mapIncl, TensorProduct.range_map, τ.range_avg, τ'.range_avg]
instance finite_leviFixed (e : Level v) : FiniteDimensional ℂ (leviFixed τ τ' e) := by rw [leviFixed_eq]; infer_instance
end
variable {h : m + m' = n} {τ : Adm v m} {τ' : Adm v m'} {e : Level v}
variable (h τ τ') in
def IsAdmissibleParabolicEquivariant (f : GLv v n → τ.V ⊗[ℂ] τ'.V) : Prop := ∀ y a b g, Blocks h y a b → f (y * g) = Adm.levi τ τ' a b (f g)
variable {f : GLv v n → τ.V ⊗[ℂ] τ'.V}
theorem IsAdmissibleParabolicEquivariant.zero (H : IsAdmissibleParabolicEquivariant h τ τ' f) {y g} (hy : y ∈ parab m) (hg : f g = 0) : f (y * g) = 0 := by
  obtain ⟨a, b, c⟩ := exists_blocks h hy
  rw [H _ _ _ _ c, hg, map_zero]
theorem IsAdmissibleParabolicEquivariant.value (H : IsAdmissibleParabolicEquivariant h τ τ' f) (hf : ∀ κ ∈ e.grp n, ∀ g, f (g * κ) = f g) {o} (ho : o ∈ KO v n) : f o ∈ leviFixed τ τ' e :=
  (mem_leviFixed τ τ').2 fun a ha b hb => by
    have := (Level.conj_iff (inv_mem ho)).1 ((bd_mem_grp (h := h)).2 ⟨ha, hb⟩)
    rw [← H _ _ _ _ (blocks_bd h a b), ← hf _ this o]
    congr 1; group
variable (h τ τ' e) in
theorem exists_points : ∃ S : Finset (GLv v n), (∀ s ∈ S, s ∈ KO v n) ∧ ∀ f, IsAdmissibleParabolicEquivariant h τ τ' f → (∀ κ ∈ e.grp n, ∀ g, f (g * κ) = f g) → (∀ s ∈ S, f s = 0) → f = 0 := by
  obtain ⟨S, a, b⟩ := e.cover (Pairs.isCompact_integralGL₇ (n := n))
  refine ⟨S, fun s hs => a hs, fun f H hf c => funext fun g => ?_⟩
  obtain ⟨p, hp, κ, hκ, rfl⟩ := iwasawa_parab m g
  obtain ⟨s, hs, d, -⟩ := b κ hκ
  refine H.zero hp ?_
  rw [← c s hs, ← hf _ d s, mul_inv_cancel_left]
theorem IsAdmissibleParabolicEquivariant.right (H : IsAdmissibleParabolicEquivariant h τ τ' f) {φ : (Blk n m' → kv v) → ℂ} {y} (h0 : ∀ g, cornerRank m m' g < m' → f g = 0) (h1 : ∀ z, f (swapUnit v h * uni z) = φ z • y)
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
theorem exists_fun (φ : (Blk n m' → kv v) → ℂ) (y : τ.V ⊗[ℂ] τ'.V) : ∃ f, IsAdmissibleParabolicEquivariant h τ τ' f ∧ (∀ g, cornerRank m m' g < m' → f g = 0) ∧ ∀ z, f (swapUnit v h * uni z) = φ z • y := by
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
theorem IsAdmissibleParabolicEquivariant.right_ball {y} (c : IsAdmissibleParabolicEquivariant h τ τ' f) (c0 : ∀ g, cornerRank m m' g < m' → f g = 0)
    (c1 : ∀ z : Blk n m' → kv v, f (swapUnit v h * uni z) = (if ‖z‖ ≤ ‖e.1‖ then 1 else 0 : ℂ) • y) (hy : y ∈ leviFixed τ τ' e) : ∀ κ ∈ e.grp n, ∀ g, f (g * κ) = f g :=
  have k {z : Blk n m' → kv v} (s : (if ‖z‖ ≤ ‖e.1‖ then 1 else 0 : ℂ) ≠ 0) : ‖z‖ ≤ ‖e.1‖ := by simpa using s
  c.right c0 c1 hy (fun z z' s t => by rw [ite_eq_left (k s), ite_eq_left ((IsUltrametricDist.norm_add_le_max ..).trans (max_le t (k s)))]) (D := e.sub n)
    fun κ s z t => (Level.conj_iff (Level.mem_maximalCompact₃ (uni_mem_grp.2 (k t)))).1 s

def Ind (I : Adm v n) (h : m + m' = n) (τ : Adm v m) (τ' : Adm v m') (ℓ : I.V →ₗ[ℂ] τ.V ⊗[ℂ] τ'.V) : Prop := I.Induced h τ τ' ℓ
variable {I : Adm v n} {x x' : I.V} {φ φ' : (Blk n m' → kv v) → ℂ} {ℓ : I.V →ₗ[ℂ] τ.V ⊗[ℂ] τ'.V} {y : τ.V ⊗[ℂ] τ'.V} {L : Place v}
namespace Ind
variable (H : Ind I h τ τ' ℓ)
include H
theorem isAdmissibleParabolicEquivariant_functional_comp (x : I.V) : IsAdmissibleParabolicEquivariant h τ τ' fun g => ℓ (I.ρ g x) := (H.mapsTo (Set.mem_univ x)).1
theorem jacquet : ∀ g a b x, Blocks h g a b → ℓ (I.ρ g x) = Adm.levi τ τ' a b (ℓ x) := fun g a b x c => by simpa using H.isAdmissibleParabolicEquivariant_functional_comp x g a b 1 c
theorem ext (c : ∀ g, ℓ (I.ρ g x) = ℓ (I.ρ g x')) : x = x' := H.injOn trivial trivial (funext c)
theorem exists_ne (c : x ≠ 0) : ∃ g, ℓ (I.ρ g x) ≠ 0 := not_forall.1 fun d => c (H.ext fun g => by simp [d g])
theorem exists_vector {f} (a : IsAdmissibleParabolicEquivariant h τ τ' f) (b : ∀ κ ∈ e.grp n, ∀ g, f (g * κ) = f g) : ∃ x, ∀ g, ℓ (I.ρ g x) = f g :=
  (H.surjOn ⟨a, e, b⟩).imp fun _ c => congrFun c.2
theorem fixed_iff {C} : Fixed I.ρ C x ↔ ∀ κ ∈ C, ∀ g, ℓ (I.ρ (g * κ) x) = ℓ (I.ρ g x) :=
  forall₂_congr fun κ _ => ⟨fun c g => by rw [rep_mul, c], fun c => H.ext fun g => by rw [← rep_mul, c]⟩
theorem value_mem (c : Fixed I.ρ (e.grp n) x) {o} (ho : o ∈ KO v n) : ℓ (I.ρ o x) ∈ leviFixed τ τ' e := (H.isAdmissibleParabolicEquivariant_functional_comp x).value (H.fixed_iff.1 c) ho
theorem section_unique (S : IsSection I h ℓ φ y x) (S' : IsSection I h ℓ φ y x') : x = x' := H.ext fun g => by
  rcases (cornerRank_le (k := m') (g := g) h).lt_or_eq with d | d
  · rw [S.1 g d, S'.1 g d]
  · obtain ⟨p, hp, t, rfl⟩ := (openCell h).1 d
    obtain ⟨a, b, c⟩ := exists_blocks h hp
    rw [rep_mul, rep_mul p, H.jacquet _ _ _ _ c, H.jacquet _ _ _ _ c, S.value, S'.value]
theorem exists_section (a : IsLocallyConstant φ) (b : HasCompactSupport φ) (y) : ∃ x, IsSection I h ℓ φ y x := by
  obtain ⟨f, c, c0, c1⟩ := exists_fun h φ y
  have i : ∀ᶠ z' in 𝓝 (0 : Blk n m' → kv v), ∀ z ∈ tsupport φ, φ (z' + z) = φ z := b.isCompact.eventually_forall_of_forall_eventually fun z _ =>
    (((a.comp_continuous continuous_add).eventually_eq (0, z)).and ((a.comp_continuous continuous_snd).eventually_eq (0, z))).mono fun p d => by simp_all
  obtain ⟨ε, p, i⟩ := Metric.eventually_nhds_iff.1 i
  obtain ⟨e', p⟩ := Level.exists_lt (v := v) p
  obtain ⟨e, p', hy⟩ := exists_level_levi τ τ' e' y
  have j : ∀ᶠ κ in 𝓝 (1 : GLv v n), ∀ z ∈ tsupport φ, uni z * κ * (uni z)⁻¹ ∈ e.grp n := b.isCompact.eventually_forall_of_forall_eventually fun z _ =>
    (((continuous_uni.comp continuous_snd).mul continuous_fst).mul (continuous_uni.comp continuous_snd).inv).continuousAt.preimage_mem_nhds ((e.isOpen n).mem_nhds (by simpa using e.one_mem))
  obtain ⟨d, j⟩ := Level.exists_grp_subset j
  obtain ⟨x, hx⟩ := H.exists_vector (e := d) c (c.right c0 c1 ((mem_leviFixed τ τ').2 hy)
    (fun z z' s t => i (by rw [dist_zero_right]; exact (t.trans p').trans_lt p) z (subset_tsupport _ s)) (D := d.sub n) fun κ s z t => j s z (subset_tsupport _ t))
  exact ⟨x, isSection_iff.2 ⟨fun g s => (hx g).trans (c0 g s), fun z => (hx _).trans (c1 z)⟩⟩
theorem fixed_ball (S : IsSection I h ℓ (fun z => if ‖z‖ ≤ ‖e.1‖ then 1 else 0) y x) (hy : y ∈ leviFixed τ τ' e) : Fixed I.ρ (e.grp n) x :=
  H.fixed_iff.2 ((H.isAdmissibleParabolicEquivariant_functional_comp x).right_ball S.1 S.value hy)
theorem exists_ball (hy : y ∈ leviFixed τ τ' e) : ∃ x, IsSection I h ℓ (fun z => if ‖z‖ ≤ ‖e.1‖ then 1 else 0) y x :=
  have ⟨_, c, c0, c1⟩ := exists_fun h (fun z => if ‖z‖ ≤ ‖e.1‖ then 1 else 0) y
  (H.exists_vector c (c.right_ball c0 c1 hy)).imp fun _ hx => isSection_iff.2 ⟨fun g s => (hx g).trans (c0 g s), fun z => (hx _).trans (c1 z)⟩
theorem surjective : Function.Surjective ℓ := fun y => (Level.nonempty v).elim fun e =>
  have ⟨_, _, a⟩ := exists_level_levi τ τ' e y; have ⟨_, S⟩ := H.exists_ball ((mem_leviFixed τ τ').2 a); ⟨_, (S.value 0).trans (by simp)⟩
theorem generate (S : Subrepresentation I.ρ) (hS : ∀ (e : Level v), ∀ y ∈ leviFixed τ τ' e, ∀ x, IsSection I h ℓ (fun z => if ‖z‖ ≤ ‖e.1‖ then 1 else 0) y x → x ∈ S.toSubmodule) : S = ⊤ := by
  refine sub_eq_top.2 fun x => ?_
  obtain ⟨e, hx⟩ := I.exists_level x
  obtain ⟨R, a, b⟩ := exists_points h τ τ' e
  have k (T : Finset (GLv v n)) : (∀ s ∈ T, s ∈ KO v n) → ∀ x, Fixed I.ρ (e.grp n) x → (∀ s ∈ R, s ∉ T → ℓ (I.ρ s x) = 0) → x ∈ S.toSubmodule := by
    induction T using Finset.induction_on with
    | empty => exact fun _ x c d => H.ext (x' := 0) (fun g => by simpa using congrFun (b _ (H.isAdmissibleParabolicEquivariant_functional_comp x) (H.fixed_iff.1 c) fun s i => d s i (by simp)) g) ▸ zero_mem _
    | insert s T _ ih =>
      intro t x c d
      have hs := t s (by simp)
      have hy := H.value_mem c hs
      obtain ⟨x', Sx⟩ := H.exists_ball hy
      have o := mul_mem (inv_mem hs) (swapUnit_mem_maximalCompact h)
      have c' : Fixed I.ρ (e.grp n) (x - I.ρ (s⁻¹ * swapUnit v h) x') := (I.fixed e).sub_mem c (Adm.move_mem_fixed o (H.fixed_ball Sx hy))
      have z : ℓ (I.ρ s (x - I.ρ (s⁻¹ * swapUnit v h) x')) = 0 := by
        rw [map_sub, map_sub, ← rep_mul, mul_inv_cancel_left, sub_eq_zero]; simpa [uni_zero] using (Sx.value 0).symm
      refine (S.toSubmodule.sub_mem_iff_left (S.apply_mem_toSubmodule (s⁻¹ * swapUnit v h) (hS e _ hy _ Sx))).1 (ih (fun r i => t r (by simp [i])) _ c' fun r i j => ?_)
      by_cases u : ℓ (I.ρ (r * (s⁻¹ * swapUnit v h)) x') = 0
      · obtain rfl | w := eq_or_ne r s
        · exact z
        · rw [map_sub, map_sub, ← rep_mul, u, d r i (by simp [w, j]), sub_zero]
      · obtain ⟨p, hp, t, w⟩ := (openCell h).1 ((cornerRank_le h).eq_of_not_lt fun c => u (Sx.1 _ c))
        have ht : ‖t‖ ≤ ‖e.1‖ := by_contra fun c => u (w ▸ (H.isAdmissibleParabolicEquivariant_functional_comp x').zero hp ((Sx.value t).trans (by rw [ite_eq_right c, zero_smul])))
        rw [eq_mul_inv_of_mul_eq w, mul_assoc]
        refine (H.isAdmissibleParabolicEquivariant_functional_comp _).zero hp ?_
        rw [← z, ← H.fixed_iff.1 c' _ ((Level.conj_iff o).1 (uni_mem_grp.2 ht)) s]
        congr 3; group
  exact k R a x hx fun s i j => (j i).elim
end Ind

section
variable (H : Ind I h τ τ' ℓ) (hi : i ≤ m) (hj : m + j ≤ n)
include H
theorem value_res {z z' : Blk n (i + j) → kv v} (c : res (Fourth m i j) z = res (Fourth m i j) z') : ∃ a b, (‖z - z'‖ ≤ ‖e.1‖ → a ∈ e.grp m ∧ b ∈ e.grp m') ∧
    ∀ x, ℓ (I.ρ (shuffleElement v hi hj * uni z) x) = Adm.levi τ τ' a b (ℓ (I.ρ (shuffleElement v hi hj * uni z') x)) := by
  obtain ⟨a, -, b, -, d⟩ := exists_blocks_shuffle_conj_uni h hi hj (z - z') fun p s t => sub_eq_zero.2 (congrFun c ⟨p, s, t⟩)
  refine ⟨a, b, fun s => d.grp ((Level.conj_iff (shuffle_mem_KO hi hj)).1 (uni_mem_grp.2 s)), fun x => ?_⟩
  rw [← H.jacquet _ _ _ _ d, ← rep_mul, sub_eq_add_neg, uni_add, uni_neg]
  congr 3; group
theorem section_partialScalar_eq_normalisedLeviAction (z : Blk n (i + j) → kv v) (t : (kv v)ˣ) :
    ℓ (I.ρ (shuffleElement v hi hj * uni z) (I.ρ (blockScalarDiagonal (i + j) t) x)) = Adm.levi τ τ' (blockScalarDiagonal i t) (blockScalarDiagonal j t) (ℓ (I.ρ (shuffleElement v hi hj * uni (t⁻¹.val • z)) x)) := by
  rw [← H.jacquet _ _ _ _ (blocks_bd h _ _), ← shuffle_conj_dia h hi hj, ← partialScalar_conj_unipotentBlock, partialScalar_inv, ← rep_mul, ← rep_mul]
  congr 3; group
theorem T_outside (hk : i + j = k) (hx : Fixed I.ρ (e.grp n) x) {z : Blk n k → kv v} (hz : ‖e.1‖ < ‖res (Fourth m i j) z‖)
    (c : ∀ z' : Blk n k → kv v, ‖res (Fourth m i j) z'‖ = ‖res (Fourth m i j) z‖ / ‖L.ϖ.val‖ → ℓ (I.ρ (shuffleElement v hi hj * uni z') x) = 0) :
    ℓ (I.ρ (shuffleElement v hi hj * uni z) (I.T L k e x)) = 0 := by
  subst hk
  rw [T_upper hx, map_smul, map_smul]
  refine smul_eq_zero_of_right _ (apply_mean_upper (ℓ ∘ₗ I.ρ _) fun z' d => ?_)
  have d := ((norm_res (Fourth m i j) z').trans d).trans_lt hz
  rw [LinearMap.comp_apply, ← rep_mul, mul_assoc, ← uni_add, section_partialScalar_eq_normalisedLeviAction H, c _ _, map_zero]
  rw [norm_res_smul, ← max_eq_left d.le, ← IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm d.ne']; rfl
theorem T_centre (hk : i + j = k) (hx : Fixed I.ρ (e.grp n) x) (c : ∀ z : Blk n k → kv v, ‖e.1‖ < ‖res (Fourth m i j) z‖ → ℓ (I.ρ (shuffleElement v hi hj * uni z) x) = 0) :
    ℓ (I.ρ (shuffleElement v hi hj) (I.T L k e x)) = TensorProduct.map (τ.HeckeLinearMap₂ e L i) (τ'.HeckeLinearMap₂ e L j) (ℓ (I.ρ (shuffleElement v hi hj) x)) := by
  subst hk
  have s := smooth_leviRep τ τ'
  have hC : IsCompact ((e.sub m).prod (e.sub m') : Set (GLv v m × GLv v m')) := (e.compact m).prod (e.compact m')
  have p : 0 < ‖L.ϖ.val‖ := norm_pos_iff.2 L.ϖ.ne_zero
  have := apply_mean_ball (L := L) (e := e) (x := I.ρ (blockScalarDiagonal (i + j) L.ϖ) x) (Fourth (k := i + j) m i j) (mean (leviRep τ τ') ((e.sub m).prod (e.sub m')) ∘ₗ ℓ ∘ₗ I.ρ (shuffleElement v hi hj))
    (y := mean (leviRep τ τ') ((e.sub m).prod (e.sub m')) (Adm.levi τ τ' (blockScalarDiagonal i L.ϖ) (blockScalarDiagonal j L.ϖ) (ℓ (I.ρ (shuffleElement v hi hj) x)))) fun z hz => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← rep_mul]
      split_ifs with d
      · obtain ⟨a, b, t, u⟩ := value_res (e := e) H hi hj (res_extendBlockByZero _ (res (Fourth m i j) z)).symm
        have t := t (sub_eq_add_neg z _ ▸ (IsUltrametricDist.norm_add_le_max ..).trans (max_le hz ((norm_neg _).trans_le ((norm_extendBlockByZero_le ..).trans ((norm_res ..).trans hz)))))
        rw [u, ← leviRep_apply, mean_move s hC (κ := (a, b)) t, section_partialScalar_eq_normalisedLeviAction H, rep_mul, hx _ (uni_mem_grp.2 _)]
        rw [norm_smul, Units.val_inv_eq_inv_val, norm_inv, inv_mul_le_iff₀ p]
        exact (norm_extendBlockByZero_le ..).trans d
      · rw [section_partialScalar_eq_normalisedLeviAction H, c _ _, map_zero, map_zero]
        rwa [norm_res_smul, lt_div_iff₀' p, ← not_le]
  refine smul_right_injective _ (pow_ne_zero (j * (m - i)) (ofReal_ne_zero.2 (q_pos (v := v)).ne')) ?_
  rw [card_fourth hi hj, LinearMap.comp_apply, LinearMap.comp_apply] at this
  dsimp only
  rw [← mean_of_fixed s hC (H.value_mem (I.T_fixed e L _ x) (shuffle_mem_KO hi hj)), T_upper hx, map_smul, map_smul, map_smul, smul_comm, this,
    mean_leviRep τ τ' (e.compact m) (e.compact m') e.level_le_maximalCompact e.level_le_maximalCompact, levi_eq, LinearMap.smul_apply, map_smul, smul_smul, scalar h hi (by omega), mul_smul, mul_smul,
    Adm.HeckeLinearMap₂, Adm.HeckeLinearMap₂, TensorProduct.map_smul_left, TensorProduct.map_smul_right, TensorProduct.map_mul]
  rfl
end
theorem heckeLinearMap_top_eq_smul_avg {c : ℂ} (z : ∀ x, τ.ρ (blockScalarDiagonal m L.ϖ) x = c • x) : τ.HeckeLinearMap₂ e L m = c • τ.avg e := LinearMap.ext fun x => by
  rw [Adm.heckeLinearMap_apply₂, Adm.T_eq, half_of_le le_rfl, one_smul, z, map_smul, LinearMap.smul_apply]
theorem Ind.T_ball {w : ℂ} (hw : ∀ x, τ'.ρ (blockScalarDiagonal m' L.ϖ) x = w • x) (H : Ind I h τ τ' ℓ) (S : IsSection I h ℓ (fun z => if ‖z‖ ≤ ‖e.1‖ then 1 else 0) y x) (hy : y ∈ leviFixed τ τ' e) :
    I.T L m' e x = w • x := by
  have hx := H.fixed_ball S hy
  have c (z : Blk n m' → kv v) (d : ‖e.1‖ < ‖res (Fourth m 0 m') z‖) : ℓ (I.ρ (shuffleElement v m.zero_le h.le * uni z) x) = 0 :=
    (S.value z).trans (by rw [ite_eq_right (norm_res_top h z ▸ d.not_ge), zero_smul])
  refine H.section_unique (isSection_iff.2 ⟨fun g d => ?_, fun z => ?_⟩) (S.smul_right _)
  · rw [T_upper hx, map_smul, map_smul]
    refine smul_eq_zero_of_right _ (apply_mean_upper (ℓ ∘ₗ I.ρ g) fun z _ => ?_)
    rw [← rep_mul]
    exact S.off (mul_mem (parab_of_upper _ (uni_mem_upper z)) (mem_diagBlocks.1 (dia_mem_diagBlocks_all _ _ _)).1) g d
  · split_ifs with d
    · have t : ℓ (I.ρ (shuffleElement v m.zero_le h.le) x) = y := by simpa [uni_zero, swapUnit] using S.value 0
      rw [rep_mul, I.T_fixed e L m' x _ (uni_mem_grp.2 d), one_smul, swapUnit, T_centre H _ _ (zero_add _) hx c, t, Tl_zero_eq_avg, heckeLinearMap_top_eq_smul_avg hw, TensorProduct.map_smul_right,
        ← mean_leviRep τ τ' (e.compact m) (e.compact m') e.level_le_maximalCompact e.level_le_maximalCompact, LinearMap.smul_apply, mean_of_fixed (smooth_leviRep τ τ') ((e.compact m).prod (e.compact m')) hy]
    · rw [not_le, ← norm_res_top h] at d
      rw [zero_smul]
      exact T_outside H _ _ (zero_add _) hx d fun z' t => c z' (t ▸ d.trans_le (le_div_self (norm_nonneg _) (norm_pos_iff.2 L.ϖ.ne_zero) (norm_unif_lt L.unif).le))

end GeneralLinearForms.LocalBijection.InducedSectionsHeredity
