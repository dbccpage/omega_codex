import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.FiltrationPairExistence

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

variable {P Q E : Type} [Graph.Meets 1 P] [Divisors Q] [AddCommGroup E] [Module ℚ E] {Ω : Submodule ℚ E} {r : ℕ} [NeZero r] {X : Summit.Model Q r} {X₀ : Summit.Model P 2}
  {T : Steady.Strip Ω} {τ : Torus E X₀} {F : Steady.Foot T τ} {Y : X₀.Over} {π : Boxes.Link (surface Y ⊤) X} {μ : Torus E X} {𝓑 : Diagonal.Base X} {H Z tips : Q → ℝ} {c₁ c₃ : ℕ} {δ : ℝ} {j : ℕ → ℕ}
  (p : LevelParameters₂ F π μ 𝓑 H Z tips c₁ c₃ δ j) (two : 2 ≤ r)

variable {p} {I : Type} {𝓵 : Filter I} {N : I → Native X} {u : FirstCornerCoverData p 𝓵 N} {wide β F₀} {κ : Diagonal.Kernel 𝓑 wide β F₀} {t α ε : ℝ} {f : Subquotient₃.ScaledKernel κ t} {M : ∀ i, (N i).Limit} {Φ Ψ}
  (k : u.Ladders f M α Φ Ψ) (L : ∀ i, (native f (M i).host).Limit) [∀ i, Boxes.Faithful (M i)] [∀ i, Boxes.Faithful (L i)] {wall width : I → ℕ} {depth : ℕ} {bound : ℕ → ℕ}
variable [∀ i, Second.LosProperty (L i)] [Algebra ℚ (Fn Y)] {P₁ ι A : Type} [Divisors P₁] [Nonempty P₁] [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] {d n : ℕ} {X₁ : Summit.Model P₁ d}
  {H₁ : (convex P₁).Convex} {g : Deg H₁} {list : Option A → Subquotient₃.Terms X₁ X} {t' : ℝ} {ℓ : Lined ι X₁ X} {Λ : Degrees (ConstantUltraPower Y) (Fn Y)} {β'} {κ' : Diagonal.Kernel 𝓑 wide β' F₀}
  {δ₀ : ℓ.link.Lowering κ'.S Λ} {f' : Subquotient₃.ScaledKernel κ' t'}

variable (u) in
def FirstCornerCoverData.MapsBaseIntoRelations (i : I) (φ : E) : Prop := -τ.ord φ ≤ u.S i • (F.R (j (u.n i)))⁺ ∧ (u.Γ i ↑(u.x i + u.o i)).map (acting _ (Double.monomial μ φ)) ≤ u.rel i (u.x₁ i)

include k two in
variable (n g list) in
set_option maxHeartbeats 400000 in
theorem FirstCornerCoverData.Ladders.exists_goods (bundles : HasBundles π H Z f p.a p.b) (slow : ∃ e, ∀ n, j n ≤ e * (n + 1)) (based : Subquotient₃.IsWide δ₀ f') (t0 : 0 < t') (pos : 0 < ε)
    (scale : ∃ c : ℕ, ∀ i, wall i ≤ u.S i ∧ u.S i ≤ c * wall i ∧ width i ≤ c * u.S i) (high : ∀ᶠ n in atTop, depth ≤ bound n) (same : ∀ᶠ n in atTop, j n = bound n) (deg : ℝ) :
    ∃ size : ℝ≥0, ∀ s : Subquotient₃.Script list δ₀ n (t' • g) H, s.a = deg → 0 ≤ s.a → ∃ (st : End.Stairs T τ Y r) (𝓔 : _) (y : Long.Supply st s f' π 𝓔 𝓵 L) (rest : y.Rest),
      letI root i := u.rung f M α i (Φ i 0)
      (st.foot = F ∧ ∀ᶠ n in atTop, st.j n = bound n) ∧ (Cone.AreSlow (st.stage 𝓔) ∧ Tendsto st.Λ atTop atTop ∧ Tendsto st.G atTop atTop) ∧ (∀ᶠ i in 𝓵, ∑ k, 𝔤 (y.Y i k) ⊥ ≤ size) ∧
      Tendsto (fun i => (y.n i, wall i)) 𝓵 (atTop.curry atTop) ∧ (∃ part > (0 : ℝ), ∃ power : ℕ, ∀ᶠ i in 𝓵, letI a : ℕ := Cone.steps (y.n i) ^ 6 * (y.w i + 1)
        ((a : ℝ) ∈ Set.Icc (part * wall i) (y.n i ^ power * wall i) ∧ (y.stock i).depth ≤ a) ∧ depth ≤ bound (y.n i) ∧ width i ≤ a) ∧
      (∀ i (φ : Ω), ∀ a ∈ (surface Y ⊤).sec (-τ.ord φ), -π.pull (τ.ord φ) ≤ (u.W i).1 → y.Y i .main ≤ (y.M i).comap ((L i).w (π.j a))) ∧
      (∀ i (φ : Ω), ∀ a ∈ (surface Y ⊤).sec (-τ.ord φ), u.MapsBaseIntoRelations i φ → a ∈ (surface Y ⊤).sec ((y.stock i).g • (st.foot.R (st.j (y.n i)))⁺) ∧ ∀ j, letI z := rest.tower i
        z.hull j (z.gen j z.m) 0 ≤ (z.hull j (z.rel z.m) 0).comap ((L i).w (π.j a))) ∧ (∀ᶠ i in 𝓵, ∀ b, y.Y i (.rel b) = (L i).hull (root i) (0 + (s.a / t') • H)) ∧
      ∃ V : ∀ i, (L i).host.Sub, (∀ Z ∈ [(rest.blocks · .main), (rest.blocks · .sub), V], Pairing.IsDeep (𝓢 := (f'.scene <| L · |>.host)) 𝓵 Z) ∧
        ∀ᶠ i in 𝓵, rest.blocks i .main = (L i).hull (root i) 0 ∧ (L i).host.Full (rest.blocks i .sub) ∧ (L i).lim (Ψ i 0) ≤ rest.blocks i .sub ∧ y.Z' i ≤ V i ∧ y.Z' i ≤ u.dead f M α Φ Ψ L ε i := by
  choose m size using fun b : Block A => (Double.settled_block L (k.bed 0) k.room (abs_nonneg (b.level * deg / t'))).bounded
  refine ⟨∑ b, m b, fun σ eq a0 => ?_⟩; subst eq
  obtain ⟨n, 𝓔, y, slow, level, spec⟩ := k.exists_filtration_pair two L σ bundles slow based t0 a0 pos
  obtain ⟨⟨rest⟩, c, scale⟩ := And.intro (inferInstance : Nonempty y.Rest) scale
  choose blocks first outer dead stride deep ladder using spec
  have main i : y.Y i .main = (L i).hull (u.rung f M α i (Φ i 0)) 0 := (blocks ..).trans (congrArg _ (by simp [Block.level]))
  have sec {φ : Ω} {a} (m : a ∈ (surface Y ⊤).sec (-τ.ord φ)) := Model.Over.wideSec_mono (map_neg π.pull _).le (π.sec (Divisors.unit_mem (neg_mem (τ.unit φ))) m)
  have := k.exchange_hypotheses.deep; obtain ⟨_, spans⟩ := k.exchange_hypotheses.spans
  refine ⟨_, 𝓔, y, rest, ⟨rfl, same⟩, ⟨slow, tendsto_atTop_mono (fun n => le_add_left n.le_succ) tendsto_id, tendsto_add_atTop_nat 1⟩, (eventually_all.2 size).mono fun i h => ?_, fun q mem => ?_,
    ⟨1, one_pos, 3, ?_⟩, fun i φ a mem le => ?_, fun i φ a mem ⟨short, kills⟩ => ?_, .of_forall fun i b => (blocks ..).trans (congrArg _ (by simp [Block.level])), y.M, ?_, y.outer.mono fun i h =>
      ⟨main i, rest.settled_sub.full i, le_sup_of_le_right ((lim_le_hull _ le_rfl).trans (first i).ge), h.2.1, (dead i).le⟩⟩
  · push_cast; exact Finset.sum_le_sum fun b _ => (QuaternionForms.Gauge.mono_left _ ((blocks i b).trans_le (spanned_mono (smul_le_smul_of_nonneg_right (le_abs_self _) p.ground.slow.2.nonneg)))).trans (h b)
  · rw [level]
    refine (u.grows.eventually (p := fun x => ∀ b, x.2 ≤ c * b → (x.1, b) ∈ q) (eventually_curry_iff.2 ((eventually_curry_iff.1 mem).mono fun n h => ?_))).mono fun i h => h _ (scale i).2.1
    obtain ⟨b, h⟩ := eventually_atTop.1 h
    exact (eventually_gt_atTop (c * b)).mono fun _ l _ m => h _ (Nat.lt_of_mul_lt_mul_left (l.trans_le m)).le
  · filter_upwards [u.level.eventually_ge_atTop (5 * c + (3 * p.C + 5) * c + 5), (tendsto_fst.comp (u.grows.mono_right curry_le_prod)).eventually high]
      with i big (far : depth ≤ bound (u.n i))
    have side := (y.numbers i).2; obtain ⟨⟨one, two⟩, three, four, five⟩ := And.intro (deep i) (scale i)
    generalize (y.stock i).depth = k, Cone.steps (y.n i) ^ 6 * (y.w i + 1) = a at side one two ⊢
    simp only [level, Set.mem_Icc, one_mul] at side ⊢; norm_cast
    have lower : 5 * (c * k + k) ≤ 5 * a := le_trans (by grw [← big]; nlinarith only [Nat.zero_le ((3 * p.C + 5) * c * k)]) side.2
    have upper : (u.n i + 1) * k ≤ (u.n i) ^ 3 * wall i := by grw [two, four, ← mul_assoc _ c, show (3 * p.C + 5) * c ≤ (u.n i) by omega, show (u.n i) + 1 ≤ (u.n i) * (u.n i) by nlinarith only [show 2 ≤ (u.n i) by omega]]; exact le_of_eq (by ring)
    have := Nat.mul_le_mul_left c one; omega
  · rw [main, outer]; exact spanned_keeps (Model.Over.wideSec_mono (le.trans (sub_zero _).ge) (sec mem))
  · have le := ladder i (rest.k i + (y.stock i).m) (le_trans (by omega) (rest.le i).1)
    refine ⟨(surface _ ⊤).mono (short.trans ?_) mem, fun j v m => ?_⟩
    · rw [stride]; simp only [level]; exact nsmul_le_nsmul_left (posPart_nonneg _) (by unfold Supply.stride; omega)
    exact (L i).hull_mono ((Wide.cover_le f ((M i).hull_mono kills)).trans le.1) ((Double.second_monomial (L i) (k.agrees i φ φ.2)).ge
      (spanned_keeps (by rw [sub_sub_cancel_left, ← p.ground.same]; exact sec mem) ((L i).hull_mono (le.2 j) m)))
  simp only [List.forall_mem_cons]
  exact ⟨(y.settled.1 .main).block_isDeepInProduct spans _, rest.settled_sub.block_isDeepInProduct spans _, y.settled.2.block_isDeepInProduct spans _, fun _ m => (List.not_mem_nil m).elim⟩

end FormsAsCovers.Summit.Far.Supply
