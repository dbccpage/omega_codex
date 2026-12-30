import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.LevelFiltrationData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.StableFamilyPieces

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Supply
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Diagonal
open Diagonal.LatticeTranslates (spanned_mono spanned_keeps)
open Second (native cover TendsToZero IsBaseLattice HasRoom)
open Double (fades_trans limitRow)
open Boxes (isConvex_add₂ isConvex_smul isConvex_nsmul isConvex_congr)
open Wild.Base (surface Fn ConstantUltraPower)
open Wide (acting IsLadder)
open Subquotient₃ (Block)
open scoped NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

theorem sup_keeps {R M : Type} [Ring R] [AddCommGroup M] [Module R M] {f : Module.End R M} {U V W : Submodule R M} (a : U ≤ U.comap f) (b : V ≤ V.comap f) (c : W ≤ W.comap f) :
    U ⊔ V ⊓ W ≤ (U ⊔ V ⊓ W).comap f := sup_le (fun _ m => Submodule.mem_sup_left (a m)) fun _ m => Submodule.mem_sup_right ⟨b m.1, c m.2⟩

theorem ladder_mono {R M B : Type} [Ring R] [AddCommGroup M] [Module R M] [Ring B] {y : B →+* Module.End R M} {S n F N N'} (h : IsLadder y S n F N) (le : ∀ k ≤ n, N k ≤ N' k) : IsLadder y S n F N' :=
  ⟨h.mono, fun _ _ l m => (h.step l m).trans (sup_le_sup_left (le _ l) _)⟩

variable {P Q E : Type} [Graph.Meets 1 P] [Divisors Q] [AddCommGroup E] [Module ℚ E] {Ω : Submodule ℚ E} {r : ℕ} [NeZero r] {X : Summit.Model Q r} {X₀ : Summit.Model P 2}
  {T : Steady.Strip Ω} {τ : Torus E X₀} {F : Steady.Foot T τ} {Y : X₀.Over} {π : Boxes.Link (surface Y ⊤) X} {μ : Torus E X} {𝓑 : Diagonal.Base X} {H Z tips : Q → ℝ} {c₁ c₃ : ℕ} {δ : ℝ} {j : ℕ → ℕ}
  (p : LevelParameters₂ F π μ 𝓑 H Z tips c₁ c₃ δ j) (two : 2 ≤ r)

theorem lim_le_hull {N : Native X} (L : N.Limit) {V D} (pos : 0 ≤ D) : L.lim V ≤ L.hull V D := fun _ m => by simpa using LatticeTranslates.mem_spanned (w := L.w) (X.self.wide.one pos) m

theorem cover_le_cover_of_le {wide β F₀ t} {κ : Diagonal.Kernel 𝓑 wide β F₀} (f : Subquotient₃.ScaledKernel κ t) {A : MatrixSequenceModule X} {D D' U} (l : D ≤ D') : cover f A D U ≤ cover f A D' U :=
  (f.scene A).T.prod_mono (Set.image2_subset_right (sections_mono₂ l)) le_rfl

abbrev LevelParameters₂.stairs (u : ℕ) : End.Stairs T τ Y r := ⟨F, j, aspect j, fun n => F.size Y r * aspect j n + ((n + 1) * (3 * p.C + 5)) ^ 2 * u, (· + 1), fun n => ⟨p.deep n, by simp, le_self_add, two⟩⟩

theorem LevelParameters₂.size_le {S n m : ℕ} {u : ℝ} (a : r ≤ S) (b : 16 * Cone.steps n ^ 6 ≤ S) (pos : 0 ≤ u) (small : S ^ 2 * u ≤ m) :
    (Cone.steps n ^ 6 * (window r p.C S (n + 1) (Cone.steps n ^ 6) + 1)) ^ 2 * u ≤ (p.stairs two m).M n := by
  have := Supply.size_le (C := p.C) (G := n + 1) a ⟨n.succ_pos, pow_pos (NeZero.pos _) _⟩ b pos small
  push_cast at this ⊢; exact le_add_of_nonneg_of_le (by positivity) this

theorem LevelParameters₂.areSlow (u 𝓔) (slow : ∃ e, ∀ n, j n ≤ e * (n + 1)) : Cone.AreSlow ((p.stairs two u).stage 𝓔) := slow.elim fun e le =>
  ⟨3, (eventually_gt_atTop (4 * (F.size Y r * (2 * e + 1) + (3 * p.C + 5) ^ 2 * u))).mono fun n big => calc
    F.size Y r * (2 * j n + (n + 1)) + ((n + 1) * (3 * p.C + 5)) ^ 2 * u ≤ F.size Y r * (2 * (e * (2 * n) ^ 2) + (2 * n) ^ 2) + (2 * n * (3 * p.C + 5)) ^ 2 * u := by
      have : n + 1 ≤ 2 * n := by omega
      grw [le n]; gcongr <;> exact this.trans (Nat.le_self_pow two_ne_zero _)
    _ ≤ n ^ 3 := le_of_eq_of_le (by ring) (Nat.mul_le_mul_left (n ^ 2) big.le)⟩

namespace FirstCornerCoverData
variable {p} {I : Type} {𝓵 : Filter I} {N : I → Native X} (u : FirstCornerCoverData p 𝓵 N) {wide β F₀} {κ : Diagonal.Kernel 𝓑 wide β F₀} {t : ℝ} (f : Subquotient₃.ScaledKernel κ t) (M : ∀ i, (N i).Limit) (α : ℝ)
  (Φ : ∀ i, ℕ → (N i).Sub) (Ψ : ∀ i, ℕ → (native f (M i).host).Sub)

local notation "𝐫" => FirstCornerCoverData.rung f u M α

structure Ladders : Prop where
  exchange_hypotheses : KernelExchangeHypotheses f
  agrees (i : I) : ∀ φ ∈ Ω, Double.Agrees (M i) f (Double.monomial μ φ)
  pos : 0 < α
  first (i : I) : Monotone (Φ i) ∧ ∀ k, Φ i k ≤ u.Γ i ↑(u.x i + u.o i)
  flat : TendsToZero 𝓵 fun i => 𝔤 ((M i).hull (Φ i (p.length (u.n i))) (u.θ • (u.h i).1)) ((M i).hull (Φ i 0) (u.θ • (u.h i).1))
  le (i : I) (k : ℕ) : Ψ i k ≤ 𝐫 i (Φ i k)
  ladder (i : I) : ∀ V ∈ [(𝐫 i <| Φ i ·), Ψ i], IsLadder (acting _) (u.scalars i) (p.length (u.n i)) V fun _ => 𝐫 i (u.rel i (u.x₁ i))

variable (L : ∀ i, (native f (M i).host).Limit) (ε : ℝ)

abbrev dead (i) : (L i).host.Sub := letI hull V := (L i).hull V ((u.W i).1 + ε • (u.h i).1)
  (L i).hull (𝐫 i (Φ i 0)) (u.W i) ⊓ (hull (Ψ i (p.length (u.n i))) ⊔ hull (𝐫 i (Φ i (p.length (u.n i)))) ⊓ hull (𝐫 i (u.rel i (u.last i))))

namespace Ladders
variable {u f M α Φ Ψ ε} (k : u.Ladders f M α Φ Ψ) [∀ i, Boxes.Faithful (M i)]
include k

theorem roots (a : I → ℕ) : Wide.Roots (l := 𝓵) (V := fun i => Φ i (a i)) M f H fun i => u.S i • Z :=
  u.roots (c := c₁) M k.exchange_hypotheses (tendsto_atTop_mono (fun i => (Nat.le_self_pow two_ne_zero _).trans (u.scale i).2.2.1) u.level) <| .of_forall fun i =>
    ⟨_, ((le_add_of_nonneg_right (smul_nonneg u.narrow.1.le (u.nonneg i))).trans (u.foot i).2.2).trans (Nat.cast_smul_eq_nsmul ..).ge, (k.first i).2 _⟩

theorem bed (a : I → ℕ) : IsBaseLattice (A := (M · |>.host)) H 𝓵 f fun i => (M i).hull (Φ i (a i)) (u.θ • (u.h i).1) := by simpa only [u.polar] using (k.roots a).first u.narrow.1

omit [∀ i, Boxes.Faithful (M i)] in
theorem room : HasRoom (t • α • H) H := (Second.hasRoom k.pos).smul k.exchange_hypotheses.pos

omit k in
theorem low_le : ∃ C : ℝ, ∀ i, (u.W i).1 ∈ 𝓑.cone ∧ (u.W i).1 ≤ C • (H + u.S i • Z) := by
  obtain ⟨⟨c, le⟩, n, top⟩ := And.intro u.low.2 (p.ground.exists_le (D := ((F.crosses Y).cross 1).A) ((F.crosses Y).cross 1).mem)
  exact ⟨c * n, fun i => ⟨u.low.1 i, by grw [le i, top, ← p.ground.slow.2.nonneg]; exact le_of_eq (by module)⟩⟩

variable (u) in
omit k in
abbrev far (i) : Deg (u.h i) := u.x₁ i + (u.G i + δ • (convex Q).polar _) + u.o i

variable [∀ i, Boxes.Faithful (L i)] {V : ∀ i, (N i).Sub} (inside : ∀ i, V i ≤ u.Γ i (far u i).1 ⊔ u.Γ i ((far u i).1 + (p.T₀ (u.n i) • (u.h i).1 + (u.G i).1)))

include inside in
theorem long_relations_bounded : letI U i := (M i).hull (V i) (u.θ • (u.h i).1)
    Wide.HasGenericLengths 𝓵 (fun i => f.scene (M i).host) U ∧ ∀ E : 𝓑.cone, Pairing.Inside (𝓢 := fun i => f.scene (M i).host) 𝓵 (fun i => κ.S.spread (N := (f.scene (M i).host).N) E (U i)) U := by
  have deep n : Second.IsDeepInProduct (A := (M · |>.host)) (u.fibre n) f fun i => (M i).hull (V i) (u.θ • (u.h i).1) := by
    obtain ⟨c, le⟩ := u.bounded n
    suffices key : ∀ᶠ i in u.fibre n, ∃ a ≤ (c + δ + p.T₀ n) • (u.h i).1, V i ≤ u.Γ i a by
      simpa only [u.polar] using ((u.roots (V := V) (c := c + δ + p.T₀ n) M k.exchange_hypotheses (show Tendsto u.S (u.fibre n) atTop from tendsto_inf_left tendsto_comap) key).first u.narrow.1).deep
    refine eventually_inf_principal.2 (.of_forall fun i e => ⟨_, le_of_eq_of_le ?_ ((add_le_add (le i e) (le_refl ((δ + p.T₀ n) • (u.h i).1))).trans_eq (by module)),
      (inside i).trans (sup_le ((u.free _).mono (le_add_of_nonneg_right (add_nonneg (nsmul_nonneg (u.nonneg _) _)
        (u.long_nonneg i)))) le_rfl)⟩)
    simp only [Submodule.coe_add, Submodule.coe_smul, show u.n i = n from e]; change _ + (_ + δ • (u.h i).1) + _ + _ = _; module
  exact ⟨fun _ cv ε pos => u.eventually fun n => Wide.HasGenericLengths.of κ.free (deep n) cv pos, fun E _ m => u.eventually fun n => (deep n).base E m⟩

variable (torsion : ∀ i, letI b := u.θ • (u.h i).1
  𝔤 ((M i).hull (u.Γ i (far u i).1) b ⊓ (M i).hull (V i) b) ((M i).lim (u.rel i (u.last i))) = 0)

include torsion in
theorem torsion_le (pos : 0 ≤ ε) (i) : letI b := u.θ • (u.h i).1; letI U := limitRow (A := (M · |>.host)) (t • α • H) (fun i => (M i).hull (Φ i 0) (u.θ • (u.h i).1 + (u.W i).1)) L i
    𝔤 ((L i).lim (cover f (M i).host (t • α • H) ((M i).hull (Φ i 0) (b + (u.W i).1) ⊓ (M i).hull (V i) b))) (u.dead f M α Φ Ψ L ε i) ≤ 𝔤 U ((L i).hull (𝐫 i (Φ i 0)) (u.W i)) := by
  have cv : IsConvex (u.h i).1 := (u.h i).2; have b0 := smul_nonneg u.narrow.1.le (u.nonneg i); have W0 := p.ground.nonneg (u.low.1 i); have e0 := smul_nonneg pos (u.nonneg i)
  have far : (u.x i + u.o i).1 + (u.W i).1 ≤ (u.x₁ i + (u.G i + δ • (convex Q).polar _) + u.o i).1 := (add_right_comm (u.x i).1 ..).trans_le (add_le_add ((u.old i).2.trans
    (le_add_of_nonneg_right (add_nonneg (u.long_nonneg i) (smul_nonneg p.narrow.1.le (u.nonneg i))))) le_rfl)
  have first := hull_large (M i) (u.free i) (b := u.θ • (u.h i).1 + (u.W i).1) (b' := u.θ • (u.h i).1) ⟨(u.foot i).1, isConvex_add₂ (isConvex_smul cv _ u.narrow.1.le) (𝓑.convex (u.low.1 i)),
    add_right_comm (u.x₁ i) .. ▸ isConvex_add₂ (u.old i).1 (isConvex_add₂ (u.long i).1 (isConvex_smul cv δ p.narrow.1.le)), isConvex_smul cv _ u.narrow.1.le⟩
    (large_mono p.ground.slow.2 ((u.foot i).2.1.trans ((le_add_of_nonneg_right W0).trans far))) (by grw [← far]; exact le_of_eq (by module))
  have null : 𝔤 ((M i).hull (Φ i 0) (u.θ • (u.h i).1 + (u.W i).1) ⊓ (M i).hull (V i) (u.θ • (u.h i).1)) ((M i).hull (u.rel i (u.last i)) (u.θ • (u.h i).1)) = 0 := nonpos_iff_eq_zero.1 <|
    (Gauge.triangle ..).trans (add_nonpos ((Gauge.inf_inf ..).trans (add_nonpos (null_mono first ((M i).hull_mono ((k.first i).2 0)) le_rfl).le (Gauge.self ..).le))
      (null_mono (torsion i) le_rfl (lim_le_hull (M i) b0)).le)
  refine (Gauge.anti_right _ (le_inf inf_le_left (le_sup_of_le_right (inf_le_inf_right _ (((L i).hull_mono (Wide.cover_le f ((M i).hull_mono ((k.first i).1 (Nat.zero_le _))))).trans
    (spanned_mono (le_add_of_nonneg_right e0))))))).trans ((Gauge.inf_le_add ..).trans (add_le_of_le_of_nonpos (Gauge.mono_left _ ((L i).mono (Wide.cover_le f inf_le_left))) ?_))
  exact (Gauge.anti_right _ (lim_le_hull (L i) (add_nonneg W0 e0))).trans (((L i).tends.gauge ..).trans (cover_null f null).le)

variable [∀ i, Second.LosProperty (L i)] [Algebra ℚ (Fn Y)] {P₁ ι A : Type} [Divisors P₁] [Nonempty P₁] [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] {d n : ℕ} {X₁ : Summit.Model P₁ d}
  {H₁ : (convex P₁).Convex} {g : Deg H₁} {list : Option A → Subquotient₃.Terms X₁ X} {t' : ℝ} {ℓ : Lined ι X₁ X} {Λ : Degrees (ConstantUltraPower Y) (Fn Y)} {β'} {κ' : Diagonal.Kernel 𝓑 wide β' F₀}
  {δ₀ : ℓ.link.Lowering κ'.S Λ} (s : Subquotient₃.Script list δ₀ n (t' • g) H) {f' : Subquotient₃.ScaledKernel κ' t'}

include two in
set_option maxHeartbeats 600000 in
theorem exists_filtration_pair (bundles : HasBundles π H Z f p.a p.b) (slow : ∃ e, ∀ n, j n ≤ e * (n + 1)) (based : Subquotient₃.IsWide δ₀ f') (t0 : 0 < t') (a0 : 0 ≤ s.a) (pos : 0 < ε) :
    ∃ (m : ℕ) (𝓔 : _) (x : Long.Supply (p.stairs two m) s f' π 𝓔 𝓵 L), Cone.AreSlow ((p.stairs two m).stage 𝓔) ∧ x.n = u.n ∧ ∀ i, letI y := x.stock i
      (∀ b, x.Y i b = (L i).hull (𝐫 i (Φ i 0)) ((b.level * s.a / t') • H)) ∧ x.O i = (L i).hull (Ψ i 0) 0 ∧ x.M i = (L i).hull (𝐫 i (Φ i 0)) (u.W i) ∧ x.Z' i = u.dead f M α Φ Ψ L ε i ∧
      y.g = stride r p.C (u.S i) ∧ y.depth ∈ Set.Icc (u.S i) ((3 * p.C + 5) * u.S i) ∧
      ∀ a ≤ y.c ^ 2 * (y.m + y.m), 𝐫 i (u.rel i (u.x₁ i)) ≤ y.rel a ∧ ∀ b, y.gen b a ≤ 𝐫 i (u.Γ i ↑(u.x i + u.o i)) := by
  obtain ⟨⟨cv, large⟩, t₁, δ0, α0⟩ := And.intro p.ground.slow (And.intro k.exchange_hypotheses.pos (And.intro p.narrow.1 k.pos))
  have Z0 := p.ground.nonneg p.ground.mem.1; have W0 i := p.ground.nonneg (u.low.1 i)
  obtain ⟨D₁, high, cD, bundles⟩ := bundles (isConvex_add₂ (isConvex_smul (isConvex_smul cv α) t) (isConvex_smul cv (2 + 2 * t)))
  let lv (b : Block A) : ℝ≥0 := ⟨b.level * s.a / t', by positivity⟩
  have below b : lv b ≤ lv .top := show b.level * s.a / t' ≤ _ * s.a / t' by gcongr; cases b <;> simp [Block.level]
  obtain ⟨𝓔, U, b, rank, ⟨above, cU, cb, lb⟩, bundles⟩ := bundles lv
  choose B small rows using fun i j => bundles _ (u.scale i).2.2.2 j (M i) (L i) (isFree_twist (u.free i) (ν := ((c₁ + 2) * (u.S i * p.C₀)) • π.pull p.ν)
    ⟨isConvex_nsmul (π.convex p.ground.flat.1.1) _, by rw [← smul_neg, ← map_neg]; exact isConvex_nsmul (π.convex p.ground.flat.1.2) _⟩)
  choose γ short torsion stock using fun i => p.stocks _ _ (u.late i) f k.exchange_hypotheses (u.input i k.exchange_hypotheses α0 ⟨high, cD⟩) (M i) (k.agrees i) _ (u.long i).1 (u.long i).2
  let gen i (b : Block A) := bif b.isTop then (𝐫 i <| Φ i ·) else Ψ i
  have sub i b a : gen i b a ≤ 𝐫 i (Φ i a) := by cases b <;> first | exact le_rfl | exact k.le i a
  have up {i U V} (l : U ≤ V) : 𝐫 i U ≤ 𝐫 i V := Wide.cover_le f ((M i).hull_mono l)
  have old i : 𝐫 i (u.rel i (u.x₁ i)) ≤ cover f (M i).host D₁ ((M i).hull (u.rel i (u.x₁ i)) (u.θ • (u.h i).1)) :=
    cover_le_cover_of_le f ((le_add_of_nonneg_right (smul_nonneg (by positivity) large.nonneg)).trans high)
  choose x holds using fun i => stock i (L i) (B i) (gen i) below above cU cb lb (rows i) fun b =>
    ⟨ladder_mono (k.ladder i (gen i b) (by cases b <;> simp [gen, Block.isTop])) fun _ _ => old i, (sub ..).trans (up ((k.first i).2 _))⟩
  have length i : (x i).c ^ 2 * ((x i).m + (x i).m) = p.length (u.n i) := by rw [(holds i).numbers.1, (holds i).numbers.2.1]
  have last i b : (x i).gen b ((x i).c ^ 2 * ((x i).m + (x i).m)) ≤ gen i b (p.length (u.n i)) := length i ▸ (holds i).le b _
  let y i : Long.Stock π 𝓔 H Z lv (L i) _ _ _ := { x i with
    top := (x i).top ⊓ 𝐫 i (Φ i (p.length (u.n i)))
    ladder b := ((x i).ladder b).imp_right (le_inf · ((last i b).trans (sub ..)))
    inside b D m := ((L i).hull_mono inf_le_left).trans ((x i).inside b D m) }
  have numbers i := reaches π (y i) (u.scale i).1 (holds i).numbers.2
  have count (i : I) : 0 < (u.n i) + 1 ∧ 0 < Cone.steps (u.n i) ^ 6 := ⟨Nat.succ_pos _, pow_pos (NeZero.pos _) _⟩
  let E₀ := r • π.pull (-τ.ord T.ξ)⁺ + π.pull majorant
  have base : E₀ ∈ 𝓑.cone := add_mem (nsmul_mem (p.ground.base (Fibres.Finer.convex_pos (neg_mem (τ.unit _))) (posPart_nonneg _)) r) (p.ground.base Divisors.majorant_mem (majorant_pos · |>.le))
  have degree i : (x i).a ≤ E₀ + (δ / (u.n i + 1)) • H := (holds i).degree.2.trans (add_assoc ..).ge
  have fade : Tendsto (fun i : I => δ / (u.n i + 1)) 𝓵 (𝓝 0) := by simpa using ((tendsto_natCast_atTop_atTop (R := ℝ)).comp u.level).const_div_atTop δ
  obtain ⟨snug, spread⟩ := k.long_relations_bounded (V := fun i => extendedRelations (u.Γ i) (u.rel i) (γ i) (u.o i) (u.x₁ i + (u.G i + δ • (convex Q).polar _)))
    fun i => sup_le_sup ((u.lattice i).2 _) ((u.free i).mono (add_le_add le_rfl (short i)))
  obtain ⟨c, c0, block⟩ := ((eventually_ge_atTop 0).and (eventually_block (f := f) t₁ ⟨cv, isConvex_add₂ (isConvex_add₂ cD (isConvex_smul (isConvex_add₂ cb (isConvex_smul cU (lv .top))) t)) cv,
    isConvex_add₂ (isConvex_add₂ (isConvex_add₂ (𝓑.convex base) cv) (isConvex_smul cv (lv .top))) cv⟩ large k.room)).exists
  have one (i : I) : (δ / (u.n i + 1)) • H ≤ H := smul_le_of_le_one_left large.nonneg ((div_le_self δ0.le (by simp)).trans p.narrow.2)
  have far j i := null_mono ((holds i).last large j (E := E₀ + H + (lv .top : ℝ) • H + H) 
    (add_le_add (add_le_add ((add_assoc ..).ge.trans (add_le_add le_rfl (one i))) (smul_le_smul_of_nonneg_right (NNReal.coe_le_coe.2 (below j)) large.nonneg)) le_rfl)) le_rfl
      (((L i).hull_mono (cover_le_cover_of_le f (add_le_add le_rfl (one i)))).trans (block (L i) _))
  obtain ⟨C, low⟩ := low_le (u := u)
  have wider := (k.roots 0).bed u.narrow.1 low; simp only [← u.polar] at wider
  obtain ⟨into, back⟩ := (k.roots 0).trade L (b := fun i => u.θ • (u.h i).1) (D := t • α • H) wider (fun _ => rfl)
    (fun i => by rw [u.polar, smul_add]; exact (Second.hasRoom u.narrow.1).add (isConvex_smul (isConvex_nsmul (𝓑.convex p.ground.mem.1) _) _ u.narrow.1.le)) u.low.1 α0 le_rfl (by simp)
  simp only [zero_smul, zero_add] at into back
  have dead := tendsto_nhds_bot_mono' back (k.torsion_le L (fun i => null_mono (torsion i) le_rfl le_rfl) pos.le)
  obtain ⟨m, size⟩ := u.size
  have main i V : (L i).hull V (((Block.main : Block A).level * s.a / t') • H) = (L i).hull V 0 := by simp [Block.level]
  have outer i {V} (l : V ≤ Ψ i (p.length (u.n i))) {D} (e : D ≤ ε • (u.h i).1) : (L i).hull V D ⊓ (L i).hull (𝐫 i (Φ i 0)) 0 ≤ u.dead f M α Φ Ψ L ε i :=
    le_inf (inf_le_right.trans (spanned_mono (W0 i))) (le_sup_of_le_left (inf_le_left.trans (((L i).hull_mono l).trans (spanned_mono (e.trans (le_add_of_nonneg_left (W0 i)))))))
  have full i V D : (L i).host.Full ((L i).hull V D) := fun c => spanned_keeps (by rw [sub_self]; exact wild_const c)
  have null i b {D D'} (l : D ≤ D') : 𝔤 ((L i).hull (gen i b 0) D) ((L i).hull ((x i).gen b 0) D') = 0 := null_mono (hull_null (L i) ((holds i).null b (Nat.zero_le _))) le_rfl (spanned_mono l)
  refine ⟨⌈(∑ j, rank j : ℝ) * m⌉₊, 𝓔, {
    Z, lv, n := u.n, w := fun i => window r p.C (u.S i) (u.n i + 1) (Cone.steps (u.n i) ^ 6), stock := y, big := p.big
    Y := fun i b => (L i).hull (𝐫 i (Φ i 0)) ((b.level * s.a / t') • H), O := fun i => (L i).hull (Ψ i 0) 0, M := fun i => (L i).hull (𝐫 i (Φ i 0)) (u.W i), Z' := u.dead f M α Φ Ψ L ε
    Y' := fun i => (L i).hull (𝐫 i (Φ i 0)) ((lv .top : ℝ) • H) ⊓ (L i).hull ((x i).rel ((x i).c ^ 2 * ((x i).m + (x i).m))) ((x i).a + (x i).c • Z + (lv .top : ℝ) • H)
    numbers := fun i => ⟨(numbers i).2, Set.mem_of_eq_of_mem (congrArg ((u.n i + 1) * ·) (numbers i).1) (side (u.scale i).1 (count i) (u.scale i).2.1)⟩
    size := fun i => p.size_le two (u.scale i).1 (u.scale i).2.1 (Finset.sum_nonneg fun j _ => ((x i).B j).pos.le) (by
      change _ * ∑ j, ((x i).B j).u ≤ _
      grw [← Nat.le_ceil, Finset.mul_sum, Finset.sum_mul, (holds i).rows]; gcongr ∑ _, ?_; grw [small, ← u.polar, size])
    late := ⟨(Far.Supply.late (r := r) (C := p.C) (G := (· + 1)) (s := (Cone.steps · ^ 6)) (.of_forall fun n => ⟨n.succ_pos, pow_pos (NeZero.pos _) _⟩) tendsto_id).comp u.grows, u.level.congr fun i => (holds i).numbers.1.symm⟩
    levels := ⟨t0, fun b ne => ⟨⟨by positivity, show _ ≤ _ * s.a / t' - _ * s.a / t' by rw [← sub_div, ← sub_mul]; gcongr; apply le_mul_of_one_le_left a0; cases b <;> first | contradiction | norm_num [Block.level]⟩,
      fun i => (holds i).mono (sub i b)⟩⟩
    le := fun i => ⟨rfl, full i _ _, le_inf (((L i).hull_mono (k.le i 0)).trans (main ..).ge) ((le_inf le_rfl ((L i).hull_mono (k.le i 0))).trans
      (outer i ((k.ladder i (Ψ i) (by simp)).mono (Nat.zero_le _)) (smul_nonneg pos.le (u.nonneg i)))), fun b => by
        cases b; case sub => rw [Function.update_self]; exact null i .sub (add_nonneg (holds i).degree.1 (smul_nonneg (lv _).2 large.nonneg))
        all_goals rw [Function.update_of_ne (by simp)]
        exacts [null i .main (le_add_of_nonneg_left (holds i).degree.1), null i (.rel _) (le_add_of_nonneg_left (holds i).degree.1), null i .top (le_add_of_nonneg_left (holds i).degree.1)]⟩
    settled := ⟨fun b => Double.settled_block L (k.bed 0) k.room (lv b).2, by simpa only [Wide.Roots.hull, ← u.polar, zero_smul, zero_add] using! (k.roots 0).secondHull_twist_settled L α0 u.narrow.1 le_rfl low⟩
    near := fun b e => tendsto_nhds_bot_mono' (Double.fades_block L (k.bed 0) k.room (k.bed (p.length <| u.n ·)) k.flat (lv b).2 (add_mem base (nsmul_mem p.ground.mem.1 e)) fade) fun i =>
      Gauge.mono_left _ (((L i).hull_mono inf_le_right).trans (spanned_mono ((add_le_add_left (add_le_add_left (degree i) _) _).trans_eq (by rw [NNReal.val_eq_coe]; module))))
    wild := fun i b ne _ m => spanned_keeps (Model.Over.wideSec_mono (by
      rw [← sub_smul, ← sub_div, ← sub_mul]; refine smul_le_smul_of_nonneg_right ?_ large.nonneg; gcongr; apply le_mul_of_one_le_left a0; cases b <;> first | contradiction | norm_num [Block.level]) m)
    lifts := fun j => ?_, under := ?_
    dead := fades_trans (fades_outer L wider k.room snug ⟨c, c0, .of_forall (far .main)⟩ into) dead
    outer := u.low.2.elim fun c le => (u.level.eventually_ge_atTop c).mono fun i big => ⟨fun a => inf_le_inf (full i _ _ a) (sup_keeps (full i _ _ a) (full i _ _ a) (full i _ _ a))
      , inf_le_left, null i .main ((le i).trans (le_add_of_nonneg_of_le
        (add_nonneg (holds i).degree.1 (smul_nonneg (lv _).2 large.nonneg)) ((map_nsmul π.pull ..).ge.trans (π.mono ((nsmul_le_nsmul_right (add_le_add le_rfl
          (nsmul_le_nsmul_left (posPart_nonneg _) (show 1 ≤ aspect j (u.n i) by unfold aspect; omega))) _).trans ((x i).le (Nat.mul_le_mul big ((depth_mem (u.scale i).1).1.trans (numbers i).1.ge))))))))⟩ },
    p.areSlow two _ _ slow, rfl, fun i => ⟨fun _ => rfl, rfl, rfl, rfl, (holds i).numbers.2.2.1, Set.mem_of_eq_of_mem (numbers i).1 (depth_mem (u.scale i).1),
      fun a _ => ⟨(old i).trans ((Gauge.le_closure ..).trans ((holds i).rel a).2.1), fun b => ((holds i).le b a).trans ((sub ..).trans (up ((k.first i).2 _)))⟩⟩⟩
  · simpa only [Double.block, Pi.zero_apply, zero_add] using! fades_lifts L (k.bed 0) k.room snug ⟨c, c0, .of_forall (far .top)⟩ (Double.inf_of_full_of_inside_cone (k.bed 0)
      (fun i c => spanned_keeps (by rw [sub_self]; exact wild_const c)) spread) isNarrow_zero s based t0 a0
      (tendsto_nhds_bot_mono' dead fun i => Gauge.mono_left _ ((L i).mono (Wide.cover_le f (inf_le_inf_right _ (spanned_mono (le_add_of_nonneg_right (W0 i))))))) j
  obtain ⟨a, le⟩ := p.big _ base
  filter_upwards [fade.eventually_le_const pos, ((tendsto_natCast_atTop_atTop.comp u.level).const_mul_atTop pos).eventually_ge_atTop (a + 1)] with i narrow (big : _ ≤ ε * (u.n i + 1 : ℕ))
  refine ⟨le_rfl, (inf_le_inf_left _ (main ..).le).trans (outer i (last i .sub) ?_)⟩
  have key : (a + (u.n i + 1) : ℝ) ≤ ε * u.S i := by
    grw [← (u.scale i).2.2.1, Nat.cast_pow, sq, ← mul_assoc, ← big]; push_cast; nlinarith only [mul_nonneg a.cast_nonneg ((u.n i).cast_nonneg (α := ℝ))]
  change (x i).a + (x i).c • Z + ((0 : ℕ) * s.a / t') • H ≤ _
  grw [degree i, le, (holds i).numbers.1, u.polar]
  exact le_of_eq_of_le (by module) ((add_le_add (smul_le_smul_of_nonneg_right narrow large.nonneg) (smul_le_smul_of_nonneg_right key Z0)).trans_eq (by module))

end Ladders
end FirstCornerCoverData
end FormsAsCovers.Summit.Far.Supply
