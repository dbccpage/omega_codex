import Gln.AnabelianGeometry.CoveringTowers.Traces.Interpolant

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open Traces Iwasawa

namespace Traces

variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] {U U₀ : Subgroup E}

theorem exists_mul_inv_pow_mem_iff [(U.subgroupOf U₀).Normal] (hp : U.relIndex U₀ = p) {ξ : U₀}
    (hξ : ξ.1 ∉ U) (x : U₀) : ∃ i < p, ∀ j < p, x.1 * (ξ.1 ^ j)⁻¹ ∈ U ↔ j = i := by
  have h₁ := mt (QuotientGroup.eq_one_iff (N := U.subgroupOf U₀) ξ).1 hξ
  have ho := orderOf_eq_prime (p := p) (hp ▸ pow_card_eq_one') h₁
  obtain ⟨i, hi : _ ^ i = _⟩ := mem_powers_of_prime_card (g' := (x : U₀ ⧸ U.subgroupOf U₀)) hp h₁
  refine ⟨i % p, Nat.mod_lt _ (NeZero.pos p), fun j hj => ?_⟩
  refine (QuotientGroup.eq_one_iff (N := U.subgroupOf U₀) (x * (ξ ^ j)⁻¹)).symm.trans ?_
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one, QuotientGroup.mk_pow, ← hi, pow_inj_mod,
    ho, Nat.mod_eq_of_lt hj, eq_comm]

variable [TopologicalSpace E] [IsTopologicalGroup E]

open Classical in
variable (p U) in
def dirac (x : E) : Iwasawa p (Layer U) := if h : x ∈ U then of p (Layer.mk U ⟨x, h⟩) else 0

theorem dirac_of_mem {x : E} (h : x ∈ U) : dirac p U x = of p (Layer.mk U ⟨x, h⟩) := by simp [dirac, h]

theorem dirac_of_notMem {x : E} (h : x ∉ U) : dirac p U x = 0 := by simp [dirac, h]

theorem dirac_mul {u : E} (hu : u ∈ U) (x : E) :
    dirac p U (u * x) = of p (Layer.mk U ⟨u, hu⟩) * dirac p U x := by
  by_cases h : x ∈ U
  · rw [dirac_of_mem h, dirac_of_mem (mul_mem hu h), ← map_mul, ← map_mul]
    rfl
  · rw [dirac_of_notMem h, dirac_of_notMem (mt (mul_mem_cancel_left hu).1 h), mul_zero]

theorem dirac_conj (e : Subgroup.normalizer (U : Set E)) (x : E) :
    dirac p U (e * x * (e : E)⁻¹) = map p (Layer.act U e) (dirac p U x) := by
  by_cases h : x ∈ U
  · rw [dirac_of_mem h, dirac_of_mem ((e.2 x).1 h), map_of]
    rfl
  · rw [dirac_of_notMem h, dirac_of_notMem (mt (e.2 x).2 h), map_zero]

theorem sum_map_dirac [(U.subgroupOf U₀).Normal] (hle : U ≤ U₀) (hp : U.relIndex U₀ = p) {ξ : U₀}
    (hξ : ξ.1 ∉ U) (x : U₀) :
    ∑ j ∈ .range p, map p (Layer.inclusion hle) (dirac p U (x.1 * (ξ.1 ^ j)⁻¹)) *
      of p (Layer.mk U₀ ξ) ^ j = of p (Layer.mk U₀ x) := by
  obtain ⟨i, hi, h⟩ := exists_mul_inv_pow_mem_iff hp hξ x
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi) fun j hj hji => by
      rw [dirac_of_notMem (mt (h j (Finset.mem_range.1 hj)).1 hji), map_zero, zero_mul],
    dirac_of_mem ((h i hi).2 rfl), map_of, Layer.inclusion_mk, ← map_pow, ← map_pow, ← map_mul, ← map_mul]
  exact congrArg (fun x => of p (Layer.mk U₀ x)) (inv_mul_cancel_right x (ξ ^ i))

theorem map_act_pow (ξ : Subgroup.normalizer (U : Set E)) (i : ℕ) :
    map p (Layer.act U ξ) ^ i = map p (Layer.act U (ξ ^ i)) := by
  induction i with
  | zero => rw [pow_zero, pow_zero, Layer.act_one, Iwasawa.map_id]; rfl
  | succ i h => rw [pow_succ, pow_succ, Layer.act_mul, Iwasawa.map_comp, h]; rfl

variable (p U) in
def deckTrace (ξ : Subgroup.normalizer (U : Set E)) : Iwasawa p (Layer U) →ₗ[ℤ_[p]] Iwasawa p (Layer U) :=
  ∑ i ∈ .range p, (map p (Layer.act U (ξ ^ i))).toLinearMap

theorem deckTrace_apply (ξ : Subgroup.normalizer (U : Set E)) (a : Iwasawa p (Layer U)) :
    deckTrace p U ξ a = ∑ i ∈ .range p, map p (Layer.act U (ξ ^ i)) a := LinearMap.sum_apply ..

theorem deckTrace_map_act {ξ y : Subgroup.normalizer (U : Set E)} (hξ : ξ.1 ^ p ∈ U) {i : ℕ}
    (hy : y.1 * (ξ.1 ^ i)⁻¹ ∈ U) (a : Iwasawa p (Layer U)) :
    deckTrace p U ξ (map p (Layer.act U y) a) = deckTrace p U ξ a := by
  have key (a : Iwasawa p (Layer U)) : deckTrace p U ξ (map p (Layer.act U ξ) a) = deckTrace p U ξ a := by
    simp only [deckTrace_apply, Iwasawa.map_map, ← Layer.act_mul, ← pow_succ]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub fun i => map p (Layer.act U (ξ ^ i)) a, Layer.act_of_mem (e := ξ ^ p) hξ,
      pow_zero, Layer.act_one, sub_self]
  rw [← inv_mul_cancel_right y (ξ ^ i), Layer.act_mul, Layer.act_of_mem (e := y * (ξ ^ i)⁻¹) hy,
    ← Iwasawa.map_map, Iwasawa.map_id, AlgHom.id_apply, ← map_act_pow, AlgHom.coe_pow]
  exact congrFun (Function.iterate_invariant (g := deckTrace p U ξ) (funext key) i) a

def interpolating (V : Family p E) (U N : Subgroup E) (n : E) : Set (Iwasawa p (Layer U)) :=
  {a | ∀ (χ : Layer U →* PadicAlgCl p) (hχ : IsOpen (χ.ker : Set (Layer U))), χ ≠ 1 →
    N ≤ (χ.comp (Layer.mk U).toMonoidHom).ker.map U.subtype →
      eval p χ hχ a = V.member (χ.comp (Layer.mk U).toMonoidHom) n}

theorem interpolating_mono {V : Family p E} {N N' : Subgroup E} {n : E} (h : N ≤ N') :
    interpolating V U N n ⊆ interpolating V U N' n := fun _ ha χ hχ hχ₁ hN => ha χ hχ hχ₁ (h.trans hN)

theorem isClosed_interpolating [CompactSpace U] (V : Family p E) (N : Subgroup E) (n : E) :
    IsClosed (interpolating V U N n) := by
  simp only [interpolating, Set.ofPred_forall]
  exact isClosed_iInter fun χ => isClosed_iInter fun hχ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_eq (continuous_eval_character hχ) continuous_const

end Traces

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G} {V : Family p X.group} {n : X.group} {U U₀ : Cover X}

namespace IsIntegralFamily

variable (hV : IsIntegralFamily ρ X V)
include hV

theorem exists_mem_interpolating (hle : U.subgroup ≤ U₀.subgroup)
    (hp : U.subgroup.relIndex U₀.subgroup = p) (ξ : U₀.subgroup) (hξ : ξ.1 ∈ U.normalizer)
    (hξU : ξ.1 ∉ U.subgroup) (hn₀ : n ∈ layerCentralizer U₀.subgroup)
    (hn : ∀ x ∈ U₀.subgroup, n * x * n⁻¹ * x⁻¹ ∈ derived U.subgroup 1) {N : Subgroup X.group}
    (hN₁ : N.Normal) (hN : IsOpenIn N X.kernel) : ∃ b : ℕ → Iwasawa p (Layer U.subgroup),
      ∑ j ∈ .range p, map p (Layer.inclusion hle) (b j) * of p (Layer.mk _ ξ) ^ j ∈
        interpolating V U₀.subgroup N n ∧
      deckTrace p U.subgroup ⟨ξ, hξ⟩ (b 0) ∈ interpolating V U.subgroup N n := by
  have hnorm := Cover.le_normalizer_of_relIndex_eq hle hp
  have := (Subgroup.normal_subgroupOf_iff_le_normalizer hle).2 hnorm
  have := finiteIndex_subgroupOf hN U.le_kernel
  have := finiteIndex_subgroupOf hN U₀.le_kernel
  have ht := hV.isClassFunction_negLefschetz hN
  obtain ⟨ι, _, x, a, h⟩ := ht.exists_measure U₀.le_kernel (hV.exists_negLefschetz_eq hN) hn₀.1
  refine ⟨fun j => ∑ i, a i • dirac p _ ((x i).1 * (ξ.1 ^ j)⁻¹), ?_, ?_⟩ <;> intro χ hχ hχ₁ hNχ <;>
    obtain ⟨hNU, hNχ⟩ := le_map_ker_iff.1 hNχ
  · simp only [map_sum (map p _), map_smul, Finset.sum_mul, smul_mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, sum_map_dirac hle hp hξU]
    simp only [map_sum, map_smul, eval_of]
    refine (h _ (periodic_of_le_ker hNχ)
      (apply_twistedConj (layerCentralizer_le_characterStabilizer χ hn₀))).trans ?_
    rw [← eigenspaceTrace_eq_average, hV.eigenspaceTrace_negLefschetz U₀.le_kernel hN hNU hNχ,
      ite_eq_right (mt Layer.comp_mk_eq_one_iff.1 hχ₁), sub_zero]
  let ψ (j : ℕ) := (χ.comp (Layer.act U.subgroup (⟨ξ, hξ⟩ ^ j)).toMonoidHom).comp (Layer.mk _).toMonoidHom
  have hNψ (j : ℕ) : N.subgroupOf U.subgroup ≤ (ψ j).ker := fun u hu =>
    have hu' := hN₁.conj_mem u.1 hu (ξ.1 ^ j)
    hNχ (x := ⟨_, hNU hu'⟩) hu'
  have hψ (j : ℕ) :
      eigenspaceTrace (negLefschetz ρ V N) N (ψ j) n = V.member (χ.comp (Layer.mk _).toMonoidHom) n := by
    have hd := inv_mem (hn _ (pow_mem ξ.2 j))
    let d : U.subgroup := ⟨_, derived_le U.isClosed 1 hd⟩
    rw [← ht.eigenspaceTrace_conj (hNψ j) hNχ (ξ.1 ^ j) (pow_mem hξ j) fun _ => rfl,
      show ξ.1 ^ j * n * (ξ.1 ^ j)⁻¹ = d * n by simp [d, mul_assoc], ht.eigenspaceTrace_mul_left hNχ,
      hV.eigenspaceTrace_negLefschetz U.le_kernel hN hNU hNχ,
      ite_eq_right (mt Layer.comp_mk_eq_one_iff.1 hχ₁)]
    simp [(Layer.mk_eq_one_iff (x := d)).2 hd]
  let f (u : U₀.subgroup) := eval p χ hχ (deckTrace p U.subgroup ⟨ξ, hξ⟩ (dirac p _ u.1))
  have hf : Periodic (N.subgroupOf U₀.subgroup) f := fun u hu y => by
    simp only [f, Subgroup.coe_mul, dirac_mul (u := u.1) (hNU hu), deckTrace_apply, map_sum, map_mul,
      map_of, eval_of]
    exact Finset.sum_congr rfl fun j _ =>
      (congrArg (· * _) (hNψ j (x := ⟨u, hNU hu⟩) hu)).trans (one_mul _)
  have hfψ (u : U.subgroup) : f (Subgroup.inclusion hle u)⁻¹ = ∑ j ∈ .range p, ψ j u⁻¹ := by
    change eval p χ hχ (deckTrace p U.subgroup _ (dirac p _ u⁻¹.1)) = _
    simp only [dirac_of_mem u⁻¹.2, deckTrace_apply, map_sum, map_of, eval_of]
    rfl
  have key := average_comp_inclusion (K := PadicAlgCl p) hNU hle (hf.inv.mul (ht.periodic_mul _ n))
    fun u hu => by simp [f, dirac_of_notMem (mt inv_mem_iff.1 hu)]
  simp only [hfψ, Finset.sum_mul, average_sum, Subgroup.coe_inclusion, ← eigenspaceTrace_eq_average, hψ,
    Finset.sum_const, Finset.card_range, hp, nsmul_eq_mul, smul_eq_mul] at key
  simp only [map_sum, map_smul, pow_zero, inv_one, mul_one]
  refine (h f hf fun y u => congrArg (eval p χ hχ) ?_).trans (mul_left_cancel₀ (NeZero.ne _) key).symm
  obtain ⟨i, hi, hy⟩ := exists_mul_inv_pow_mem_iff hp hξU y
  have hpow : ξ.1 ^ p ∈ U.subgroup := by
    simpa only [show (U.subgroup.subgroupOf U₀.subgroup).index = p from hp, Subgroup.mem_subgroupOf,
      Subgroup.coe_pow] using (U.subgroup.subgroupOf U₀.subgroup).pow_index_mem ξ
  change deckTrace p U.subgroup _ (dirac p _ (n * y * n⁻¹ * u * y.1⁻¹)) = _
  rw [show n * y * n⁻¹ * u * y.1⁻¹ = n * y * n⁻¹ * y.1⁻¹ * (y * u * y.1⁻¹) by group,
    dirac_mul (derived_le U.isClosed 1 (hn y y.2)), Layer.mk_eq_one_iff.2 (hn y y.2), map_one, one_mul,
    dirac_conj ⟨y.1, hnorm y.2⟩]
  exact deckTrace_map_act hpow ((hy i hi).2 rfl) _

theorem eventually_congruence (h : Standing ρ X) (U U₀ : Cover X) (hle : U.subgroup ≤ U₀.subgroup)
    (hp : U.subgroup.relIndex U₀.subgroup = p) (ξ : U₀.subgroup) (hξ : ξ.1 ∈ U.normalizer)
    (hξU : ξ.1 ∉ U.subgroup) : ∀ᶠ n in large p X.group, ∃ a : ℕ → Iwasawa p (Layer U.subgroup),
      V.interpolant U₀.subgroup n = ∑ i ∈ .range p,
        Iwasawa.map p (Layer.inclusion hle) (a i) * Iwasawa.of p (Layer.mk _ ξ) ^ i ∧
      V.interpolant U.subgroup n =
        ∑ i ∈ .range p, (Iwasawa.map p (Layer.act U.subgroup ⟨ξ, hξ⟩) ^ i) (a 0) := by
  filter_upwards [layerCentralizer_mem_large h U, layerCentralizer_mem_large h U₀,
    Large.eventually_commutator_mem_derived (p := p) U.core.isOpenIn] with n hn hn₀ hc
  let ι := {N : Subgroup X.group // N.Normal ∧ IsOpenIn N X.kernel}
  have : Nonempty ι := ⟨X.kernel, inferInstance, .refl _⟩
  let Z (N : ι) : Set (ℕ → Iwasawa p (Layer U.subgroup)) :=
    {b | ∑ j ∈ .range p, map p (Layer.inclusion hle) (b j) * of p (Layer.mk _ ξ) ^ j ∈
      interpolating V U₀.subgroup N n ∧
      deckTrace p U.subgroup ⟨ξ, hξ⟩ (b 0) ∈ interpolating V U.subgroup N n}
  have hZ (N : ι) : IsClosed (Z N) := by
    simp only [Z, deckTrace_apply]
    apply IsClosed.and
    · refine (isClosed_interpolating (U := U₀.subgroup) V N n).preimage (continuous_finsetSum _ fun j _ => ?_)
      exact ((continuous_map (Layer.inclusion hle)).comp (continuous_apply j)).mul continuous_const
    · refine (isClosed_interpolating (U := U.subgroup) V N n).preimage (continuous_finsetSum _ fun j _ => ?_)
      exact (continuous_map _).comp (continuous_apply 0)
  have hmono {N N' : ι} (h : N.1 ≤ N'.1) : Z N ⊆ Z N' := fun _ hb =>
    ⟨interpolating_mono h hb.1, interpolating_mono h hb.2⟩
  obtain ⟨b, hb⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Z
    (fun ⟨N, _, hN⟩ ⟨N', _, hN'⟩ =>
      ⟨⟨N ⊓ N', inferInstance, hN.inf hN'⟩, hmono inf_le_left, hmono inf_le_right⟩)
    (fun N => hV.exists_mem_interpolating hle hp ξ hξ hξU hn₀
      (fun x hx => derived_mono U.core_le 1 (hc x (U₀.le_kernel hx))) N.2.1 N.2.2)
    (fun N => (hZ N).isCompact) hZ
  have key {U : Cover X} {a : Iwasawa p (Layer U.subgroup)}
      (ha : ∀ N : ι, a ∈ interpolating V U.subgroup N n) : V.Interpolates U.subgroup n a := by
    intro χ hχ hχ₁ _
    obtain ⟨N, hN₁, hN, -, hNχ⟩ := exists_normal_le_ker U.isOpenIn (Layer.isOpen_ker_comp_mk_iff.2 hχ)
    exact ha ⟨N, hN₁, hN⟩ χ hχ hχ₁ (le_map_ker_iff.2 hNχ)
  simp only [map_act_pow, ← deckTrace_apply]
  exact ⟨b, (key fun N => (Set.mem_iInter.1 hb N).1).interpolant_eq h hn₀,
    (key fun N => (Set.mem_iInter.1 hb N).2).interpolant_eq h hn⟩

end IsIntegralFamily

theorem CyclicCover.notMem_of_down_eq {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {U U₀ : Subgroup E} {hle : U ≤ U₀} {r : ℕ} {σ : Layer U →ₜ* Layer U}
    (c : CyclicCover p r (Layer.inclusion hle) σ) {ξ : U₀} (hc : c.down (.inl 0) = Layer.mk _ ξ) :
    ξ.1 ∉ U := fun hξ => by
  have key := c.isBasis_up.toAdd_map_eq_sum ((c.isBasis_down.coord (.inl 0)).comp (Layer.inclusion hle))
    (Layer.mk U ⟨ξ, hξ⟩)
  refine PadicInt.prime_p.not_dvd_one (Dvd.intro_left
    (c.isBasis_up.coord (.inl 0) (Layer.mk U ⟨ξ, hξ⟩)).toAdd ?_)
  simpa [← hc, c.map_zero, c.map_one, c.map_inr, Fintype.sum_prod_type, IsBasis.coord_basis] using key.symm

end MainClauses.AnabelianReciprocity.Tower
