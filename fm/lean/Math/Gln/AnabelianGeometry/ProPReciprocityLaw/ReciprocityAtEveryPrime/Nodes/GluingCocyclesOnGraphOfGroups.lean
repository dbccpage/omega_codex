import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Profinite
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.PuncturedCurvesAndGraphsOfGroups

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
open Filter Topology MulAction
open Forms.Rigidity (IsProPGroup isProPGroup_of_tendsto isLocallyConstant_mk eq_of_forall_mk_eq exists_hom_of_compatible)

variable {p : ℕ} {H X A : Type}

@[ext] structure Wreath (H X A : Type) where
  left : X → A
  right : H

namespace Wreath
section group
variable [Group H] [MulAction H X] [AddCommGroup A]

@[simps] instance instMul : Mul (Wreath H X A) := ⟨fun a b => ⟨fun ξ => a.left (b.right • ξ) + b.left ξ, a.right * b.right⟩⟩
@[simps] instance instOne : One (Wreath H X A) := ⟨⟨fun _ => 0, 1⟩⟩
@[simps] instance instInv : Inv (Wreath H X A) := ⟨fun a => ⟨fun ξ => -a.left (a.right⁻¹ • ξ), a.right⁻¹⟩⟩

instance instGroup : Group (Wreath H X A) := .ofLeftAxioms (fun _ _ _ => by ext <;> simp [mul_smul, add_assoc, mul_assoc])
  (fun _ => by ext <;> simp) fun _ => by ext <;> simp

def rightHom : Wreath H X A →* H := .mk' right fun _ _ => rfl

@[simp] theorem pow_right (a : Wreath H X A) (n : ℕ) : (a ^ n).right = a.right ^ n := map_pow rightHom a n

theorem pow_left {a : Wreath H X A} {ξ : X} (h : a.right • ξ = ξ) (n : ℕ) : (a ^ n).left ξ = n • a.left ξ := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, h, ih, succ_nsmul]

end group

variable [TopologicalSpace H] [TopologicalSpace A]

instance instTopologicalSpace : TopologicalSpace (Wreath H X A) := .induced (fun a => (a.left, a.right)) inferInstance

def homeomorph : Wreath H X A ≃ₜ (X → A) × H :=
  Equiv.toHomeomorphOfIsInducing ⟨fun a => (a.left, a.right), fun a => ⟨a.1, a.2⟩, fun _ => rfl, fun _ => rfl⟩ ⟨rfl⟩

instance instCompactSpace [CompactSpace H] [CompactSpace A] : CompactSpace (Wreath H X A) := homeomorph.symm.compactSpace

instance instTotallyDisconnectedSpace [TotallyDisconnectedSpace H] [TotallyDisconnectedSpace A] : TotallyDisconnectedSpace (Wreath H X A) :=
  homeomorph.symm.totallyDisconnectedSpace

theorem continuous_left : Continuous (left : Wreath H X A → X → A) := homeomorph.continuous.fst

theorem continuous_right : Continuous (right : Wreath H X A → H) := homeomorph.continuous.snd

theorem continuous_of {Y : Type} [TopologicalSpace Y] {f : Y → Wreath H X A} (hl : ∀ ξ, Continuous fun y => (f y).left ξ)
    (hr : Continuous fun y => (f y).right) : Continuous f := continuous_induced_rng.2 ((continuous_pi hl).prodMk hr)

variable [Group H] [MulAction H X] [AddCommGroup A] [IsTopologicalGroup H] [TopologicalSpace X] [DiscreteTopology X]
  [ContinuousSMul H X]

instance instIsTopologicalGroupOfIsTopologicalAddGroup [IsTopologicalAddGroup A] : IsTopologicalGroup (Wreath H X A) :=
  have hl : Continuous fun a : Wreath H X A × X => a.1.left a.2 :=
    continuous_prod_of_discrete_right.2 (continuous_pi_iff.1 continuous_left)
  have hr := continuous_right (H := H) (X := X) (A := A)
  { continuous_mul := continuous_of (fun ξ => (hl.comp₂ continuous_fst (hr.snd'.smul (continuous_const (y := ξ)))).add
      (continuous_pi_iff.1 continuous_left ξ).snd') (hr.fst'.mul hr.snd')
    continuous_inv := continuous_of (fun ξ => (hl.comp₂ continuous_id (hr.inv.smul (continuous_const (y := ξ)))).neg) hr.inv }

theorem isProPGroup [CompactSpace H] [TotallyDisconnectedSpace H] (hH : IsProPGroup p H)
    (hA : ∀ a : A, Tendsto (p ^ · • a) atTop (𝓝 0)) : IsProPGroup p (Wreath H X A) := by
  refine isProPGroup_of_tendsto fun a => ?_
  have small : Tendsto (fun n => (a ^ p ^ n).right) atTop (𝓝 1) := tendsto_nhds.2 fun U hU one => by
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU one
    obtain ⟨n, hn⟩ := hH N a.right
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [Set.mem_preimage, pow_right, ← pow_mul_pow_sub p hm, pow_mul]
    exact hN (N.toSubgroup.pow_mem ((QuotientGroup.eq_one_iff _).1 hn) _)
  refine homeomorph.isInducing.tendsto_nhds_iff.2 <|
    Tendsto.prodMk_nhds (mx := fun n => (a ^ p ^ n).left) (tendsto_pi_nhds.2 fun ξ => ?_) small
  obtain ⟨r, hr⟩ := (small.eventually_mem ((stabilizer_isOpen H ξ).mem_nhds (one_mem _))).exists
  refine (tendsto_add_atTop_iff_nat r).1 ((hA ((a ^ p ^ r).left ξ)).congr fun n => ?_)
  rw [pow_add, pow_mul', pow_left hr]

end Wreath

variable [Group H] [MulAction H X] [AddCommGroup A]

theorem Cocycles.exists_potential (g : H) (d : ℤ → X → A) (add : ∀ m n ξ, d (m + n) ξ = d m (g ^ n • ξ) + d n ξ)
    (zero : ∀ n ξ, g ^ n • ξ = ξ → d n ξ = 0) : ∃ s : X → A, ∀ ξ, d 1 ξ = s (g • ξ) - s ξ := by
  let r (ξ : X) := (Quotient.mk (orbitRel (Subgroup.zpowers g) X) ξ).out
  have (ξ : X) : ∃ n : ℤ, g ^ n • ξ = r ξ := by
    obtain ⟨⟨_, n, rfl⟩, h⟩ := Quotient.mk_out (s := orbitRel (Subgroup.zpowers g) X) ξ
    exact ⟨n, h⟩
  choose n hn using this
  refine ⟨fun ξ => -d (n ξ) ξ, fun ξ => ?_⟩
  have hr : r (g • ξ) = r ξ := congrArg Quotient.out (Quotient.sound ⟨⟨g, Subgroup.mem_zpowers g⟩, rfl⟩)
  have := add (n (g • ξ) + 1 - n ξ) (n ξ) ξ
  rw [zero _ (g ^ n ξ • ξ) (by rw [← mul_smul, ← zpow_add, sub_add_cancel, zpow_add_one, mul_smul, hn, hn, hr]),
    sub_add_cancel, add, zpow_one, zero_add] at this
  simp [← this]

variable [TopologicalSpace H] [TopologicalSpace A]

structure IsCocycle (c : H → X → A) : Prop where
  continuous : Continuous c
  map_mul : ∀ x y ξ, c (x * y) ξ = c x (y • ξ) + c y ξ

namespace IsCocycle
variable {c c' : H → X → A} {x : H} {ξ : X}

theorem zero : IsCocycle (0 : H → X → A) := ⟨continuous_const, by simp⟩

theorem add [ContinuousAdd A] (h : IsCocycle c) (h' : IsCocycle c') : IsCocycle (c + c') :=
  ⟨h.1.add h'.1, by simp [h.2, h'.2, add_add_add_comm]⟩

theorem sum [ContinuousAdd A] {I : Type} {s : Finset I} {c : I → H → X → A} (h : ∀ i ∈ s, IsCocycle (c i)) :
    IsCocycle (∑ i ∈ s, c i) := Finset.sum_induction _ _ (fun _ _ => add) zero h

variable (h : IsCocycle c)
include h

@[simps!] def toWreath : H →* Wreath H X A := .mk' (fun x => ⟨c x, x⟩) fun x y => Wreath.ext (funext (h.2 x y)) rfl

theorem apply_one (ξ : X) : c 1 ξ = 0 := by simpa using h.2 1 1 ξ

theorem apply_inv (x : H) (ξ : X) : c x⁻¹ ξ = -c x (x⁻¹ • ξ) := congrArg (·.left ξ) (map_inv h.toWreath x)

theorem apply_pow (hx : x • ξ = ξ) (n : ℕ) : c (x ^ n) ξ = n • c x ξ :=
  (congrArg (·.left ξ) (map_pow h.toWreath x n)).trans (Wreath.pow_left (a := h.toWreath x) hx n)

theorem apply_zpow (hx : x • ξ = ξ) (n : ℤ) : c (x ^ n) ξ = n • c x ξ := by
  have hx' := inv_smul_eq_iff.2 hx.symm
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simp [h.apply_pow hx]
  · rw [zpow_neg, zpow_natCast, ← inv_pow, h.apply_pow hx', h.apply_inv, hx']
    simp

theorem apply_conj (hx : x • ξ = ξ) (γ : H) : c (γ * x * γ⁻¹) (γ • ξ) = c x ξ := by simp [h.2, h.apply_inv, hx]

end IsCocycle

variable [IsTopologicalGroup H] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul H X]

theorem exists_isCocycle (ξ₀ : X) {K : Subgroup H} (hK : ∀ x, x ∈ K ↔ x • ξ₀ = ξ₀) {φ : K → A} (cont : Continuous φ)
    (add : ∀ x y, φ (x * y) = φ x + φ y) :
    ∃ c : H → X → A, IsCocycle c ∧ (∀ x : K, c x ξ₀ = φ x) ∧ ∀ x, ∀ ξ ∉ orbit H ξ₀, c x ξ = 0 := by
  classical
  have (ξ : X) (h : ξ ∈ orbit H ξ₀) : ∃ s : H, s • ξ₀ = ξ ∧ (ξ = ξ₀ → s = 1) := by
    obtain rfl | ne := eq_or_ne ξ ξ₀
    exacts [⟨1, by simp⟩, h.imp fun _ h => ⟨h, ne.elim⟩]
  choose! s hs one using this
  have iff (x : H) (ξ : X) : x • ξ ∈ orbit H ξ₀ ↔ ξ ∈ orbit H ξ₀ := by simp [← orbit_eq_iff]
  have mem (x : H) {ξ} (h : ξ ∈ orbit H ξ₀) : (s (x • ξ))⁻¹ * x * s ξ ∈ K := by
    rw [hK, mul_smul, mul_smul, inv_smul_eq_iff, hs _ h, hs _ ((iff x ξ).2 h)]
  refine ⟨fun x ξ => if h : ξ ∈ orbit H ξ₀ then φ ⟨_, mem x h⟩ else 0, ⟨continuous_pi fun ξ => ?_, fun x y ξ => ?_⟩,
    fun x => by simp [(hK x).1 x.2, one ξ₀], fun x ξ h => by simp [h]⟩
  · have : Continuous s := continuous_of_discreteTopology
    by_cases h : ξ ∈ orbit H ξ₀ <;> simp only [h, ↓reduceDIte] <;> fun_prop
  · by_cases h : ξ ∈ orbit H ξ₀ <;> simp [iff, h, ← add, mul_assoc, mul_smul]

namespace GraphOfGroups
variable [Fact p.Prime] (G : GraphOfGroups p H)

theorem gen_true_eq_inv_conj_gen_false (e : G.Edge) : G.gen (e, true) = (G.letter e * G.gen (e, false) * (G.letter e)⁻¹)⁻¹ :=
  eq_inv_of_mul_eq_one_right (G.relation e)

theorem eq_of_connected {Y : Type} [TopologicalSpace Y] [TotallySeparatedSpace Y] (f : G.Vertex → H → Y)
    (cont : ∀ v, Continuous (f v)) (vertices : ∀ v γ, ∀ x ∈ G.group v, f v (γ * x) = f v γ)
    (edges : ∀ e γ, f (G.vertex (e, false)) (γ * G.letter e) = f (G.vertex (e, true)) γ) (v w : G.Vertex) (γ δ : H) :
    f v γ = f w δ := by
  by_contra ne
  obtain ⟨U, hU, h, h'⟩ := exists_isClopen_of_totally_separated ne
  let χ := LocallyConstant.charFn (ZMod p) hU
  have := G.connected (fun v γ => χ (f v γ)) (fun v => χ.isLocallyConstant.comp_continuous (cont v))
    (fun v γ x hx => congrArg χ (vertices v γ x hx)) (fun e γ => congrArg χ (edges e γ)) v w γ δ
  exact h' ((LocallyConstant.charFn_eq_one _ _ hU).1 (this.symm.trans ((LocallyConstant.charFn_eq_one _ _ hU).2 h)))

theorem exists_hom {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
    [TotallyDisconnectedSpace Q] (hQ : IsProPGroup p Q) (φ : ∀ v, G.group v →* Q) (s : G.Edge → Q)
    (cont : ∀ v, Continuous (φ v)) (rel : ∀ e, s e * φ _ ⟨_, G.gen_mem (e, false)⟩ * (s e)⁻¹ * φ _ ⟨_, G.gen_mem (e, true)⟩ = 1) :
    ∃ (f : H →ₜ* Q) (g : G.Vertex → Q), g G.root = 1 ∧ (∀ v (x : G.group v), f x = g v * φ v x * (g v)⁻¹) ∧
      ∀ e, f (G.letter e) = g (G.vertex (e, true)) * s e * (g (G.vertex (e, false)))⁻¹ := by
  choose a ha unique using fun N : OpenNormalSubgroup Q => G.presents (Q ⧸ N.toSubgroup) (hQ N)
    (fun v => (QuotientGroup.mk' _).comp (φ v)) (fun e => s e) (fun v => (isLocallyConstant_mk N).comp_continuous (cont v))
    fun e => congrArg QuotientGroup.mk (rel e)
  choose const root vertices edges using ha
  have compatible {N N'} (le : N ≤ N') (y : Q) :
      (∀ x, y = (a N).1 x → y = (a N').1 x) ∧ ∀ v, y = (a N).2 v → y = (a N').2 v := by
    let q := QuotientGroup.map N.toSubgroup N'.toSubgroup (.id Q) le
    have hq (y : Q) : q y = y := rfl
    rw [← unique N' (q.comp (a N).1, q ∘ (a N).2) ⟨(const N).comp q, by simp [root], fun v x => by simp [vertices, hq],
      by simp [edges, hq]⟩]
    exact ⟨fun _ => congrArg q, fun _ => congrArg q⟩
  obtain ⟨f, hf⟩ := exists_hom_of_compatible _ const fun le x y => (compatible le y).1 x
  have : Nonempty (OpenNormalSubgroup Q) := ⟨⊤, inferInstanceAs (⊤ : Subgroup Q).Normal⟩
  have (v : G.Vertex) : ∃ y : Q, ∀ N, y = (a N).2 v :=
    have closed (N) := (isLocallyConstant_mk N).isClosed_fiber ((a N).2 v)
    Set.nonempty_iInter.1 <| IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun N => {y : Q | y = (a N).2 v})
      (fun N N' => ⟨N ⊓ N', fun y => (compatible inf_le_left y).2 v, fun y => (compatible inf_le_right y).2 v⟩)
      (fun _ => QuotientGroup.mk_surjective _) (fun N => (closed N).isCompact) closed
  choose g hg using this
  refine ⟨f, g, ?_, fun v x => ?_, fun e => ?_⟩ <;> exact eq_of_forall_mk_eq (by simp [hf, hg, root, vertices, edges])

variable [CompactSpace H] [TotallyDisconnectedSpace H] [IsTopologicalAddGroup A] [CompactSpace A] [TotallyDisconnectedSpace A]

theorem exists_isCocycle_of_coboundary (hA : ∀ a : A, Tendsto (p ^ · • a) atTop (𝓝 0)) {c : ∀ v, G.group v → X → A}
    (hc : ∀ v, IsCocycle (c v)) (matching : ∀ e, ∃ s : X → A, ∀ ξ, c _ ⟨_, G.gen_mem (e, false)⟩ ξ +
      c _ ⟨_, G.gen_mem (e, true)⟩ (G.letter e • G.gen (e, false) • ξ) = s (G.gen (e, false) • ξ) - s ξ) :
    ∃ C : H → X → A, IsCocycle C ∧ ∀ v (x : G.group v) (ξ : X), x • ξ = ξ → C x ξ = c v x ξ := by
  choose s hs using matching
  obtain ⟨f, g, root, vertices, edges⟩ := G.exists_hom (Wreath.isProPGroup (X := X) G.isPGroup hA)
    (fun v => .mk' (fun x => ⟨c v x, x⟩) fun x y => Wreath.ext (funext ((hc v).2 x y)) rfl) (fun e => ⟨-s e, G.letter e⟩)
    (fun v => Wreath.continuous_of (continuous_pi_iff.1 (hc v).1) continuous_subtype_val) fun e => by
      rw [mul_eq_one_comm, ← mul_assoc, mul_inv_eq_one]
      ext ξ
      · simp [eq_sub_of_add_eq (hs e ξ), mul_smul]
        abel
      · simp [G.gen_true_eq_inv_conj_gen_false, mul_assoc]
  have right (v γ) := G.eq_of_connected (fun v γ => (f γ).right * (g v).right * γ⁻¹)
    (fun v => ((Wreath.continuous_right.comp (map_continuous f)).mul continuous_const).mul continuous_inv)
    (fun v γ x hx => by simp [vertices v ⟨x, hx⟩, mul_assoc]) (fun e γ => by simp [edges, mul_assoc]) v G.root γ 1
  have hg (v) : (g v).right = 1 := by simpa [root] using right v 1
  have hf (γ) : (f γ).right = γ := by simpa [root, mul_inv_eq_one] using right G.root γ
  exact ⟨fun x => (f x).left, ⟨Wreath.continuous_left.comp (map_continuous f), by simp [hf]⟩,
    fun v x ξ (h : x.1 • ξ = ξ) => by simp [vertices, hg, h]⟩

theorem exists_isCocycle (hA : ∀ a : A, Tendsto (p ^ · • a) atTop (𝓝 0)) {c : ∀ v, G.group v → X → A}
    (hc : ∀ v, IsCocycle (c v)) (matching : ∀ e (n : ℤ) (ξ : X), G.gen (e, false) ^ n • ξ = ξ →
      c _ (⟨_, G.gen_mem (e, false)⟩ ^ n) ξ + c _ (⟨_, G.gen_mem (e, true)⟩ ^ n) (G.letter e • ξ) = 0) :
    ∃ C : H → X → A, IsCocycle C ∧ ∀ v (x : G.group v) (ξ : X), x • ξ = ξ → C x ξ = c v x ξ := by
  refine G.exists_isCocycle_of_coboundary hA hc fun e => (Cocycles.exists_potential (G.gen (e, false))
    (fun n ξ => c _ (⟨_, G.gen_mem (e, false)⟩ ^ n) ξ + c _ (⟨_, G.gen_mem (e, true)⟩ ^ n) (G.letter e • G.gen (e, false) ^ n • ξ))
    (fun m n ξ => ?_) fun n ξ h => by simpa only [h] using matching e n ξ h).imp fun s hs => by simpa only [zpow_one] using hs
  have (η : X) : G.gen (e, true) ^ m • G.letter e • G.gen (e, false) ^ m • η = G.letter e • η := by
    rw [G.gen_true_eq_inv_conj_gen_false, inv_zpow, conj_zpow]
    simp [mul_smul]
  rw [zpow_add, (hc _).2, zpow_add (G.gen _), add_comm m, zpow_add, (hc _).2]
  simp only [Subgroup.smul_def, Subgroup.coe_zpow, mul_smul, this]
  abel

end GraphOfGroups
end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
