import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.FractionsCauchyFormula
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Residues.Torus
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Statement
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
open Rec Filter Topology Function
set_option linter.unusedSectionVars false
variable {p f : ℕ} [Fact p.Prime] {K₀ κ : Type} [NormedField K₀] [NormedAlgebra ℚ_[p] K₀] [FiniteDimensional ℚ_[p] K₀]
  [Field κ] [Fintype κ] [CharP κ p] {B : P.Boundary p ℂ_[p]} {d : Type} [Fintype d] [DecidableEq d]
open Disc
variable {X V : Type} [TopologicalSpace V] {D : Disc p Unit X}

theorem hol_eval {R g} (h : g ∈ D.holIn R) (i : d) : (fun x => g (x i)) ∈ (D.power d).holIn R :=
  IsMor.comp_mem (φ := fun x : d → X => x i) (fun _ a => T_mem (D := D.power d) i a) h

theorem rad_eval (x : d → X) (i) : D.rad (x i) ≤ (D.power d).rad x := (CauchyFormula.rad_eq _).trans_le (ReciprocityFractions.le_rad (D := D.power d) x i)

theorem zeros_power {F} {v : V → X} (h : D.IsZeros (fun _ => F) v) : (D.power d).IsZeros (fun i x => F (x i)) fun (c : d → V) i => v (c i) where
  mem := hol_eval (h.mem ())
  zero _ _ := h.zero () _
  inj := h.inj.comp_left
  cont i b := (h.cont () b).comp (continuous_apply i)
  proper ρ k := (isCompact_univ_pi fun _ => h.proper ρ k).of_isClosed_subset
    (isClosed_le (continuous_pi fun i => (h.cont () 1).comp (continuous_apply i)).norm continuous_const)
    fun c o i _ => (rad_eval (fun i => v (c i)) i).trans o
  near ρ k U a b := Classical.skolem.1 (show ∀ i, ∃ c, ∀ b, Tendsto (fun x : d → X => D.T (x i) () b) U (𝓝 (D.T (v c) () b)) from
    fun i => (h.near ρ k (U.map fun x : d → X => x i) (a.mono fun x => (rad_eval x i).trans) fun _ => b i).imp fun _ h => h ())

variable (D) in
structure Cut (F : X → ℂ_[p]) (v : V → X) (S : Set V) (r : ℝ) where
  n : ℕ
  (Q c a : X → ℂ_[p])
  hQ : Q ∈ D.int
  hc : c ∈ D.hol
  ha : a ∈ D.hol
  near : ∀ x, ‖CauchyFormula.tt D x ^ (n + 1) - Q x‖ ≤ ‖(p : ℂ_[p])‖ * r ^ (n + 1)
  eq : ∀ x, (1 - c x * Q x) * Q x = a x * F x
  val : ∀ z, 1 - c (v z) * Q (v z) = S.indicator 1 z

theorem exists_idem {D : Disc p d X} {F} {v : V → X} (h : D.IsZeros F v) {S : Set V} (o : IsClopen S) (cp : IsCompact S) :
    ∃ e ∈ D.hol, D.IsStep F e ∧ e * e - e ∈ D.ideal F ∧ ∀ a, e (v a) = S.indicator 1 a := by
  obtain ⟨e, st, ev⟩ := h.exists_step (Ψ := S.indicator 1) (LocallyConstant.charFn ℂ_[p] o).2 (.intro' cp o.1 fun _ h => Set.indicator_of_notMem h _)
  have ev a : e (v a) = S.indicator 1 a := congrFun ev a
  exact ⟨e, st.mem, st, h.step_unique (h.step_mul st st) st (funext fun a => by by_cases k : a ∈ S <;> simp [ev, k]), ev⟩

theorem nonempty_cut {F} {v : V → X} (h : D.IsZeros (fun _ => F) v) {S : Set V} (o : IsClopen S) (cp : IsCompact S) {z : ℂ_[p]}
    (z0 : z ≠ 0) (z1 : ‖z‖ ≤ 1) (ins : ∀ a ∈ S, ‖CauchyFormula.tt D (v a)‖ < ‖z‖) (out : ∀ a, ‖CauchyFormula.tt D (v a)‖ < ‖z‖ → a ∈ S) :
    Nonempty (Cut D F v S ‖z‖) := by
  obtain ⟨e, he, st, id, ev⟩ := exists_idem h o cp
  obtain ⟨P, hP, eP⟩ := st.fin
  obtain ⟨n, u, hu, m⟩ := ReciprocityFractions.pow_mem_pos h hP (mul_mem he (ReciprocityFractions.smul_mem_hol z⁻¹ CauchyFormula.tt_mem)) fun a _ => by
    by_cases k : a ∈ S
    · simpa [ev, k, inv_mul_lt_one₀, z0] using ins a k
    · simp [ev, k]
  obtain ⟨w, ew⟩ : ∃ w : X → ℂ_[p], w = (fun _ : X => (p : ℂ_[p]) * z ^ (n + 1)) * u := ⟨_, rfl⟩
  have zn : ‖z‖ ^ (n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) z1
  have hw : w ∈ D.int := by rw [ew]; exact mul_mem (const_mem ((padicComplexIntegers₄ p).mul_mem (natCast_mem _ p) (pow_mem (mem_integers_iff_norm_le_one₅.2 z1) _))) hu
  have le x : ‖w x‖ ≤ ‖(p : ℂ_[p])‖ * ‖z‖ ^ (n + 1) := by
    simp only [ew, Pi.mul_apply, norm_mul, norm_pow]; exact mul_le_of_le_one_right (by positivity) (Symb.le_one hu x)
  obtain ⟨_, -, -, N⟩ := CauchyFormula.near_geom (n := n + 1) n.succ_pos hw (fun x => (le x).trans (mul_le_of_le_one_right (norm_nonneg _) zn)) one_pos
  have sys : D.IsSys fun _ => CauchyFormula.tt D ^ (n + 1) - w := ⟨fun _ => sub_mem (pow_mem CauchyFormula.tt_mem _) hw, _, (pow_one _).trans_lt (ReciprocityFractions.p_lt (p := p)), _, _, N⟩
  obtain ⟨a, ha, ea⟩ := CauchyFormula.mem_ideal (D := D) (f := fun _ => F) (g := e * (CauchyFormula.tt D ^ (n + 1) - w)) (ReciprocityFractions.ofEq
    (sub_mem (ReciprocityFractions.lmul (ReciprocityFractions.cmem (z ^ (n + 1))) (ReciprocityFractions.kills₂ m he eP))
      (ReciprocityFractions.lmul (pow_mem CauchyFormula.tt_mem (n + 1)) (CauchyFormula.idem_pow he id (n + 1)))) (by
    ext x; simp [ew, mul_pow]; field_simp; ring))
  replace le x : ‖CauchyFormula.tt D x ^ (n + 1) - (CauchyFormula.tt D ^ (n + 1) - w) x‖ ≤ ‖(p : ℂ_[p])‖ * ‖z‖ ^ (n + 1) := by simpa using le x
  generalize CauchyFormula.tt D ^ (n + 1) - w = Q at sys ea le
  obtain ⟨t, ht, m⟩ := ReciprocityFractions.inv_small h sys (sub_mem (one_mem _) he) fun a k => by
    suffices a ∈ S by simp [ev, this]
    have := (le (v a)).trans_lt (mul_lt_of_lt_one_left (by positivity) ReciprocityFractions.p_lt)
    rw [k (), sub_zero, norm_pow] at this
    exact out a (lt_of_pow_lt_pow_left₀ _ (norm_nonneg _) this)
  obtain ⟨y₁, m1, y₂, m2, E⟩ := Submodule.mem_sup.1 m
  obtain ⟨y, hy, rfl⟩ := CauchyFormula.mem_ideal m1
  obtain ⟨c, hc, rfl⟩ := CauchyFormula.mem_ideal m2
  have E x : y x * F x + c x * Q x = 1 - t x * (1 - (1 - e x)) := congrFun E x
  have ea x : e x * Q x = a x * F x := congrFun ea x
  refine ⟨n, Q, c, t * a + y * Q, sys.1 (), hc, add_mem (mul_mem ht ha) (mul_mem hy (mem_hol (sys.1 ()))), le, fun x => ?_, fun b => ?_⟩
  · simp only [Pi.add_apply, Pi.mul_apply]; linear_combination t x * ea x - Q x * E x
  · have E := E (v b); have ea := ea (v b)
    by_cases k : b ∈ S <;> simp [ev, k, h.zero () b] at E ea 
    · simp [k, ea]
    · simp [k, E]

def pol (n : d → ℕ) (k : ℕ) : Rec.Pole p d := ⟨fun i => ((n i + 1) * (k + 1) : ℕ), fun _ => Nat.cast_pos.2 (by positivity)⟩

section
variable {F : d → X → ℂ_[p]} {v : V → X} {S : Set V} {r : ℝ} (c : ∀ i, Cut D (F i) v S r) (r0 : 0 ≤ r) (r1 : r ≤ 1)
include r0 r1

theorem cut_near (k : ℕ) : ∃ A : d → X → ℂ_[p], (∀ i x, A i x * (c i).Q x =
    (CauchyFormula.tt D x ^ ((c i).n + 1)) ^ (k + 1) - (CauchyFormula.tt D x ^ ((c i).n + 1) - (c i).Q x) ^ (k + 1)) ∧
    (D.power d).Near (fun i x => (c i).Q (x i)) (‖(p : ℂ_[p])‖ ^ (k + 1)) (pol (fun i => (c i).n) k) (.diagonal fun i x => A i (x i)) := by
  choose A hA e N using fun i => CauchyFormula.near_geom (c i).n.succ_pos (sub_mem (pow_mem CauchyFormula.tt_mem ((c i).n + 1)) (c i).hQ)
    (fun x => ((c i).near x).trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ r0 r1))) k.succ_pos
  refine ⟨A, fun i x => by simpa [eq_sub_iff_add_eq, pow_mul] using congrFun (e i) x, by positivity, fun i j => ?_, fun i x => ?_⟩
  · rw [Matrix.diagonal_apply]; split_ifs; exacts [hol_eval (hA i) i, zero_mem _]
  · rw [Matrix.mulVec_diagonal]
    simpa [Matrix.mulVec, pows, power, pol, CauchyFormula.pole] using (N i).2.2 () (x i)

theorem cut_sys : (D.power d).IsSys fun i x => (c i).Q (x i) :=
  (cut_near c r0 r1 0).elim fun _ N => ⟨fun i => hol_eval (c i).hQ i, _, (pow_one _).trans_lt ReciprocityFractions.p_lt, _, _, N.2⟩

theorem cut_frac (hF : ∀ i, F i ∈ D.hol) : (D.power d).IsFrac (fun i x => F i (x i)) (fun (z : d → V) i => v (z i))
    (fun z => ∏ i, S.indicator 1 (z i)) 1 1 ((D.power d).mul (∏ i, fun x => (c i).a (x i)) ((D.power d).inv fun i x => (c i).Q (x i))) := by
  have sys := cut_sys c r0 r1
  set Q := fun i (x : d → X) => (c i).Q (x i)
  let a i (x : d → X) := (c i).a (x i)
  let e (s : Finset d) := ∏ i ∈ s, (1 - (fun x => (c i).c (x i)) * Q i)
  have he s : e s ∈ (D.power d).hol := prod_mem fun i _ => sub_mem (one_mem _) (mul_mem (hol_eval (c i).hc i) (Div.sys_hol sys i))
  have ha i : a i ∈ (D.power d).hol := hol_eval (c i).ha i
  let O : Submonoid ((d → X) → ℂ_[p]) := ⟨⟨{u | u - 1 ∈ (D.power d).ideal Q}, fun {u w} h k => show u * w - 1 ∈ (D.power d).ideal Q from
    ReciprocityFractions.ofEq (add_mem (ReciprocityFractions.lmul (ReciprocityFractions.toHol h.out (Div.sys_hol sys)) k.out) (add_mem h.out k.out)) (by ring)⟩, by simp⟩
  have one s : e s ∈ O := prod_mem fun i _ => show _ - 1 ∈ (D.power d).ideal Q from
    ReciprocityFractions.ofEq (neg_mem (ReciprocityFractions.lmul (hol_eval (c i).hc i) (ReciprocityFractions.gen i))) (by ring)
  have E i : e .univ * Q i = e {i}ᶜ * a i * fun x => F i (x i) := by
    simp only [e]; rw [Fintype.prod_eq_prod_compl_mul i, mul_assoc, mul_assoc]
    exact congrArg _ (funext fun x => (c i).eq (x i))
  have kill i : e .univ * Q i ∈ (D.power d).ideal fun i x => F i (x i) :=
    ReciprocityFractions.ofEq (ReciprocityFractions.lmul (mul_mem (he _) (ha i)) (ReciprocityFractions.gen i)) (E i)
  refine ⟨e .univ, 1, one_mem _, ⟨he _, ⟨.cons 0 {1} (by simp), ReciprocityFractions.ofEq (ReciprocityFractions.kills (u := e .univ - 1) (one _) kill) ?_⟩, Q, sys, kill⟩,
    funext fun z => by simp [e, Q, Cut.val], by simp, fun i => hol_eval (hF i) i, by simpa using he _, Q, e .univ,
    .diagonal fun i => e {i}ᶜ * a i, sys, fun i j => ?_, one _, fun i => by rw [Matrix.mulVec_diagonal, E], by simpa using kill, ?_⟩
  · ext x; rw [Finset.prod_cons]; simp
  · rw [Matrix.diagonal_apply]; split_ifs; exacts [mul_mem (he _) (ha i), zero_mem _]
  · have : e .univ * (∏ i, e {i}ᶜ) - 1 ∈ (D.power d).ideal Q := O.mul_mem (one _) (O.prod_mem fun _ _ => one _)
    have h : ∏ i, a i ∈ (D.power d).hol := prod_mem fun i _ => ha i
    exact (Div.inv_congr sys h (ReciprocityFractions.ofEq (ReciprocityFractions.lmul h this) (by rw [Matrix.det_diagonal, Finset.prod_mul_distrib]; ring))).symm
end

variable (p K₀ d) in
def PowerSchwartzFunctions : Submodule ℂ_[p] ((d → K₀) → ℂ_[p]) where
  carrier := {Ψ | IsLocallyConstant Ψ ∧ HasCompactSupport Ψ}
  zero_mem' := ⟨.const _, .zero⟩
  add_mem' h k := ⟨h.1.add k.1, h.2.add k.2⟩
  smul_mem' c _ h := ⟨h.1.comp (c * ·), HasCompactSupport.smul_left (f := fun _ => c) h.2⟩

theorem indicator_closedBall_mem_schwartz (x : d → K₀) {r : ℝ} (h : 0 < r) : (Metric.closedBall x r).indicator 1 ∈ PowerSchwartzFunctions p K₀ d :=
  have := LF.ultra p K₀; have := LF.proper p K₀
  ⟨(LocallyConstant.charFn ℂ_[p] (IsUltrametricDist.isClopen_closedBall x h.ne')).2,
    .intro (isCompact_closedBall x r) fun _ h => Set.indicator_of_notMem h _⟩

def PowerCoverFraction (C : Rec.Cover p K₀ Unit) (τ₀ : Emb p K₀) (ξ : C.X) (k : d → ℕ) (Ψ : (d → K₀) → ℂ_[p]) (g : (d → C.X) → ℂ_[p]) : M p d :=
  (C.D.power d).frac (fun a => (fun x => C.q τ₀ (x a)) ^ (k a + 1)) (fun (c : d → K₀) a => c a • ξ) Ψ g 1

variable {C : Rec.Cover p K₀ Unit} {τ₀ : Emb p K₀} {ξ : C.X} (hξ : C.IsBase (fun _ => τ₀) ξ) (k : d → ℕ) {Ψ : (d → K₀) → ℂ_[p]}
  {g : (d → C.X) → ℂ_[p]}

theorem mor_smul (c : K₀) : (C.D.power d).IsMor (C.D.power d) ⊤ (c • ·) := fun i a => hol_eval (mem_hol (C.smul_mor c () a)) i

theorem adic_smul {c : K₀} (h : c ≠ 0) : (C.D.power d).IsAdic (C.D.power d) (c • ·) := (mor_smul c).isAdic (mor_smul c⁻¹) (inv_smul_smul₀ h)

theorem mor_add (z : d → C.X) : (C.D.power d).IsMor (C.D.power d) ⊤ (· + z) := fun i a =>
  hol_eval ((C.add_mor.mono le_top).comp (isMor_id.prod (ψ := fun _ => z i) fun _ _ => ReciprocityFractions.cmem _) () a) i

include hξ

theorem fractionHypotheses_power (h : Ψ ∈ PowerSchwartzFunctions p K₀ d) (hg : g ∈ (C.D.power d).hol) :
    (C.D.power d).FractionHypotheses (fun a => (fun x => C.q τ₀ (x a)) ^ (k a + 1)) (fun (c : d → K₀) a => c a • ξ) Ψ g 1 :=
  ⟨(zeros_power hξ.zeros).pow fun _ => Nat.succ_ne_zero _, h.1, h.2, hg, one_mem _, fun _ _ => one_ne_zero⟩

theorem fr_sum (hg : g ∈ (C.D.power d).hol) {ι : Type} [Fintype ι] (a : ι → ℂ_[p]) (Ψ : ι → (d → K₀) → ℂ_[p]) (h : ∀ i, Ψ i ∈ PowerSchwartzFunctions p K₀ d) :
    PowerCoverFraction C τ₀ ξ k (∑ i, a i • Ψ i) g = ∑ i, a i • PowerCoverFraction C τ₀ ξ k (Ψ i) g := by
  let φ : PowerSchwartzFunctions p K₀ d →ₗ[ℂ_[p]] M p d := ⟨⟨fun Ψ => PowerCoverFraction C τ₀ ξ k Ψ g, fun a b => (fractionHypotheses_power hξ k a.2 hg).frac_add (fractionHypotheses_power hξ k b.2 hg)⟩,
    fun c a => (fractionHypotheses_power hξ k a.2 hg).frac_smul c⟩
  have : φ (∑ i, a i • ⟨_, h i⟩) = ∑ i, a i • φ ⟨_, h i⟩ := by simp only [map_sum, map_smul]
  exact (congrArg (PowerCoverFraction C τ₀ ξ k · g) (by simp)).trans this

theorem fr_smul (h : Ψ ∈ PowerSchwartzFunctions p K₀ d) (hg : g ∈ (C.D.power d).hol) {c : K₀} (c0 : c ≠ 0) :
    PowerCoverFraction C τ₀ ξ k (Ψ ∘ (c • ·)) (g ∘ (c • ·)) = (∏ a, τ₀ c ^ (k a + 1)) • (C.D.power d).pull (C.D.power d) (c • ·) (PowerCoverFraction C τ₀ ξ k Ψ g) := by
  have hg' := (mor_smul c).comp_mem hg
  have ok := fractionHypotheses_power hξ k (Ψ := Ψ ∘ (c • ·)) ⟨h.1.comp_continuous (continuous_const_smul c), h.2.comp_smul c0⟩ hg'
  have z := hξ.zeros
  have z' : C.D.IsZeros (fun _ x => C.q τ₀ (c • x)) fun a : K₀ => a • ξ := ⟨fun _ => ((C.smul_mor c).mono le_top).comp_mem (z.mem ()),
    fun _ a => by rw [smul_smul]; exact z.zero () _, z.inj, z.cont, z.proper, fun ρ l U a b => z.near ρ l U a fun _ => by
      simpa [C.q_smul, c0] using (b ()).const_mul (τ₀ c)⁻¹⟩
  have ok' {u} (hu : u ∈ (C.D.power d).hol) : (C.D.power d).FractionHypotheses (fun a => ((fun x : d → C.X => C.q τ₀ (x a)) ^ (k a + 1)) ∘ (c • ·))
      (fun (c : d → K₀) a => c a • ξ) (Ψ ∘ (c • ·)) u 1 :=
    ⟨(zeros_power z').pow (k := fun a => k a + 1) fun _ => Nat.succ_ne_zero _, ok.2, ok.3, hu, ok.5, ok.6⟩
  rw [PowerCoverFraction, PowerCoverFraction, (fractionHypotheses_power hξ k h hg).pull_frac (adic_smul c0) (by ext; simp [mul_smul]) (ok' hg'), ← Disc.mul_const (D := C.D.power d),
    Pi.one_comp, (ok' hg').mul_frac (ReciprocityFractions.cmem _)]
  have e : (fun a => ((fun x : d → C.X => C.q τ₀ (x a)) ^ (k a + 1)) ∘ (c • ·)) =
      (Matrix.diagonal fun a (_ : d → C.X) => τ₀ c ^ (k a + 1)).mulVec fun a => (fun x => C.q τ₀ (x a)) ^ (k a + 1) := by
    ext; simp [Matrix.mulVec_diagonal, C.q_smul, mul_pow]
  rw [e] at ok' ⊢
  refine (FractionHypotheses.frac_congr (fun i j => ?_) ok (ok' (mul_mem (ReciprocityFractions.cmem _) hg')) (ReciprocityFractions.ofEq (zero_mem _) (by ext; simp))).symm
  rw [Matrix.diagonal_apply]; split_ifs; exacts [ReciprocityFractions.cmem _, zero_mem _]

end ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
