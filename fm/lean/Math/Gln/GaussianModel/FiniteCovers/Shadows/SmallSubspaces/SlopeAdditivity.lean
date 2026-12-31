import Gln.GaussianModel.FiniteCovers.Shadows.SmallSubspaces.SubspaceValues
import Gln.GaussianModel.FiniteCovers.Shadows.SmallSubspaces.MeanPairing
import Gln.GaussianModel.FiniteCovers.Shadows.SmallSubspaces.HiddenFlag

noncomputable section
namespace FiniteCoverTheory.Shadows
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Sheaf GaussianFoundations.Places GaussianFoundations.Motives Lin.Sub MeasureTheory Finset Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {Ω : SubField L} {S : Set Site} {a b : ℕ} {t ε c e s r : ℝ}

section
variable {I : Type} {K : I → Lin} {F : Lin} {Q : Families K} {C : ℕ → ∀ i, (K i).Sub Unit}

theorem cumulativeSteps_mem (h : ∀ j, Q (C j)) (n j) : Q fun i => cumulativeSteps n (C · i) j := by
  by_cases e : j = 0 <;> simp only [cumulativeSteps, e]; exacts [Q.top, Q.finsetSup fun _ _ => h _]

variable [∀ i, Ranked (K i)] [Ranked F] {𝒰 : Ultrafilter I} (Λ : UltraOn 𝒰 Q F)

theorem lim_cumulativeSteps (h : ∀ j, Q (C j)) (n j) : Λ.lim (fun i => cumulativeSteps n (C · i) j) = cumulativeSteps n (fun j => Λ.lim (C j)) j := by
  by_cases e : j = 0 <;> simp [cumulativeSteps, e, h]

theorem tendsto_score_limit {X} (h : ∀ j, Q (C j)) (x : Q X) (n) : Tendsto (fun i => score n (C · i) (X i)) 𝒰 (𝓝 (score n (fun j => Λ.lim (C j)) (Λ.lim X))) :=
  tendsto_finsetSum _ fun j _ => Λ.lim_inf (h j) x ▸ Λ.tendsto_rk (Q.inf (h j) x)

end

open Nullstellensatz in
theorem Flat.emb {K F : Lin} [Tensor K] [Complete K] [Tensor F] [Complete F] {Y : K.Sub Unit} (h : Flat S Y s) (f : SitedFieldEmbedding K F) : Flat S (f Y) s := fun X x => by
  have i := Shadow.lawSupportedIn_ind Y
  have k := (isShadow_shadow (i.map (.ofEmb f.toEmb)) S).max (rk Y) x
  have := h _ (shadow_on i S (rk Y))
  rw [shadow_img i f] at k; simp only [Flag.map_ind, Flag.meanOn_ind, Flag.map_apply, Flag.Map.ofEmb_apply, ← Hom.map_inf, f.rk_eq] at k ⊢; linarith

omit [Sheaves L] [Places L] in
theorem exists_incl {K F : Lin} [Tensor K] [Tensor F] {𝒰} {Q Q' : Families fun _ : ℕ => L} [Q.HasSites] (Λ : UltraOn 𝒰 Q K) [Λ.Termwise] (Λ' : UltraOn 𝒰 Q' F)
    [Λ'.Termwise] (l : ∀ {ι : Type} [Finite ι] {X : ℕ → L.Sub ι}, Q X → Q' X) :
    ∃ f : SitedFieldEmbedding K F, ∀ {ι : Type} [Finite ι] {X : ℕ → L.Sub ι}, Q X → f (Λ.lim X) = Λ'.lim X := by
  obtain ⟨f, e⟩ := Λ.exists_emb Λ' (fun _ => .id L) l
  refine ⟨⟨f, fun g X => ?_⟩, e⟩
  obtain ⟨X, x, rfl⟩ := Λ.surjective X
  rw [← Λ.lim_perm g x, e (Q.perm_mem g x), e x]; exact Λ'.lim_perm g (l x)

omit [Sheaves L] [Places L] in
theorem Flat.eventually {K : Lin} [Tensor K] [Complete K] {𝒰} {Λ : UltraOn 𝒰 (smalls 𝒰 Ω) K} [Λ.Termwise] {Y} (h : Flat S (Λ.lim Y) s)
    (y : smalls 𝒰 Ω Y) (l : s < r) : ∀ᶠ i in 𝒰, Flat S (Y i) r := by
  obtain ⟨F, _, _, Λ', _⟩ : ∃ (F : Lin) (_ : Tensor F) (_ : Complete F) (Λ' : UltraOn 𝒰 (.supported fun _ => L) F), Λ'.Termwise :=
    ⟨Maass.FieldUltrapower 𝒰 L, _, inferInstance, Maass.FieldUltraproduct.ultra .., inferInstance⟩
  obtain ⟨f, e⟩ := exists_incl Λ Λ' (by simp)
  by_contra n
  obtain ⟨X, x⟩ := ((Ultrafilter.eventually_not.2 n).mono fun i n => by simpa [Flat] using n :
    ∀ᶠ i in 𝒰, ∃ X, On S X ∧ rk (Y i) * rk X + r < rk (Y i ⊓ X)).choice
  have k := h.emb f _ (Λ'.on_lim (X := X) (by simp) (x.mono fun _ => And.left))
  rw [e y, ← Λ'.lim_inf (by simp) (by simp)] at k
  have t (X : ℕ → L.Sub Unit) := Λ'.tendsto_rk (X := X) (by simp)
  linarith [le_of_tendsto_of_tendsto (((t Y).mul (t X)).add_const r) (t fun i => Y i ⊓ X i) (x.mono fun _ h => h.2.le)]

namespace Probe
variable (P : Probe L Z) {v : L.Place} {F : ℕ → L.Sheaf Unit}

def chain (n : ℕ) (F : ℕ → L.Sheaf Unit) (j : ℕ) : L.Sheaf Unit := cumulativeSteps n (fun l => F l ⊓ (ideal P.J).pow Unit) j ⊓ (ideal P.J).pow Unit

theorem chain_mem {Q : Class (Core.lin L)} (h : ∀ j, Q (F j)) (i : Q (ideal P.J)) (n j) : Q (P.chain n F j) := by
  unfold chain cumulativeSteps; split <;> in_class

theorem isChain (h : ∀ j, Lies S (F j)) (n) : P.IsChain S (P.chain n F) :=
  ⟨fun _ _ l => inf_le_inf_right _ ((steps_cumulativeSteps ..).anti l), by simp [chain, cumulativeSteps], P.chain_mem h (by simp) n⟩

variable {P}

theorem Good.layer_chain (h : P.Good v) (p : 0 < t) (n j) : P.layer t v (P.chain n F j) = cumulativeSteps n (fun l => P.layer t v (F l)) j := by
  rw [chain, h.layer_inf_ideal p, cumulativeSteps, cumulativeSteps]; split; · simp
  induction Icc j n using cons_induction with
  | empty => simp
  | cons _ _ _ ih => rw [sup_cons, sup_cons, h.layer_sup p inf_le_right, h.layer_inf_ideal p, ih]

theorem Good.meet_le (h : P.Good v) (p : 0 < s) (l : s < t) {X} (x : Bdl X) :
    P.meet t b F X v ≤ P.meet s b F X v + ∑ j ∈ Icc 1 b, (P.layerCorank 1 s (F j ⊓ ideal P.J) v - P.layerCorank 1 t (F j ⊓ ideal P.J) v) := by
  have q := p.trans l; have d := sub_pos.2 l
  have k (G : L.Sheaf Unit) : P.layerCorank 1 t G v ≤ P.layerCorank 1 s G v := by
    have e : t * P.layerCorank 1 t G v = s * P.layerCorank 1 s G v + (t - s) * P.layerCorank (1 + s) (t - s) G v := by
      rw [layerCorank, layerCorank, layerCorank, show 1 + s + (t - s) = 1 + t by ring]; field_simp; ring
    nlinarith [(P.corank_le_tail (by positivity) d h.pos G).trans (h.above_le_corank p G)]
  rw [h.meet_eq p x, h.meet_eq q x, ← sum_add_distrib]; exact sum_le_sum fun j _ => by linarith [k (F j ⊓ ideal P.J ⊔ sheaf X)]

variable (P) {U : Set Z} {N M : ℕ → L.Sheaf Unit} {Y : L.Sub Unit}

theorem meets_le_add {τ : ℕ → ℝ} (p : 0 < s) (l : s < t) (y : Bdl Y)
    (h : ∀ j ∈ Icc 1 b, t < τ j ∧ ∫ v, P.layerCorank 1 s (F j ⊓ ideal P.J) v - P.above (τ j) (F j ⊓ ideal P.J) v ∂P.μ ≤ ε) :
    P.meets U t b F Y ≤ P.meets U s b F Y + b * ε := by
  have q := p.trans l
  have int j := (P.integrable_corank₂ zero_le_one p (F j ⊓ ideal P.J) P.μ).sub' (P.integrable_corank₂ zero_le_one q (F j ⊓ ideal P.J) _)
  have sum := (integrable_finsetSum (Icc 1 b) fun j _ => int j).restrict (s := P.ζ ⁻¹' U)
  have meet := (P.integrable_meet p b F Y).restrict (s := P.ζ ⁻¹' U)
  have k := integral_mono_ae (P.integrable_meet q b F Y).restrict (meet.fun_add sum) (ae_restrict_of_ae (P.ae_good.mono fun _ g => g.meet_le p l y))
  rw [integral_add meet sum, integral_finsetSum _ fun j _ => (int j).restrict] at k
  refine k.trans (add_le_add le_rfl ((sum_le_card_nsmul _ _ ε fun j m => ?_).trans (by simp)))
  have big := (P.integrable_corank₂ zero_le_one p (F j ⊓ ideal P.J) P.μ).sub' (P.integrable_above (τ j) (F j ⊓ ideal P.J))
  have le {s} (p : 0 < s) (q : s ≤ t) := P.ae_good.mono fun v g => (P.above_anti (q.trans (h j m).1.le) (F j ⊓ ideal P.J) v).trans (g.above_le_corank p _)
  exact ((integral_mono_ae (int j).restrict big.restrict (ae_restrict_of_ae ((le q le_rfl).mono fun _ l => sub_le_sub_left l _))).trans
    (setIntegral_le_integral big ((le p l.le).mono fun _ => sub_nonneg.2))).trans (h j m).2

def slack (a b : ℕ) (N M : ℕ → L.Sheaf Unit) (Y : L.Sub Unit) (c t : ℝ) (v : L.Place) : ℝ :=
  (1 - rk Y) * ∑ j ∈ Icc 1 a, P.layerCorank 1 t (N j) v + ∑ j ∈ Icc 1 b, P.layerCorank 1 t (M j) v -
    ∑ j ∈ Icc 1 (a + b), P.layerCorank (1 + (a + b) * t) t (sumStep a b N M j ⊔ sheaf Y) v - (b - c) * rk Y

theorem slack_le (p : 0 < t) : P.slack a b N M Y c t v ≤ a + b + |b - c| := by
  have k n (G : ℕ → L.Sheaf Unit) : ∑ j ∈ Icc 1 n, P.layerCorank 1 t (G j) v ≤ n :=
    (sum_le_sum fun j _ => (P.corank_mem_Icc zero_le_one p (G j) v).2).trans (by simp)
  unfold slack; nlinarith [k a N, k b M, rk_le_one Y, rk_nonneg Y, neg_abs_le (b - c), abs_nonneg (b - c), a.cast_nonneg (α := ℝ),
    sum_nonneg (s := Icc 1 (a + b)) fun j _ => (P.corank_mem_Icc (s := 1 + (a + b) * t) (by positivity) p (sumStep a b N M j ⊔ sheaf Y) v).1]

theorem integral_slack (p : 0 < t) : Integrable (P.slack a b N M Y c t) P.μ ∧ ∀ U, ∫ v in P.ζ ⁻¹' U, P.slack a b N M Y c t v ∂P.μ =
    (1 - rk Y) * ∑ j ∈ Icc 1 a, P.total U 1 t (N j) + ∑ j ∈ Icc 1 b, P.total U 1 t (M j) -
      ∑ j ∈ Icc 1 (a + b), P.total U (1 + (a + b) * t) t (sumStep a b N M j ⊔ sheaf Y) - P.μ.real (P.ζ ⁻¹' U) * ((b - c) * rk Y) := by
  have q : 0 ≤ 1 + (a + b) * t := by positivity
  have int {s} (l : 0 ≤ s) (n) (G : ℕ → L.Sheaf Unit) := integrable_finsetSum (Icc 1 n) fun j _ => P.integrable_corank₂ l p (G j) P.μ
  have i := (int zero_le_one a N).const_mul (1 - rk Y); have j := int zero_le_one b M; have k := int q (a + b) fun j => sumStep a b N M j ⊔ sheaf Y
  refine ⟨((i.fun_add j).sub' k).sub' (integrable_const ((b - c) * rk Y)), fun U => ?_⟩
  have e {s} (l : 0 ≤ s) (n) (G : ℕ → L.Sheaf Unit) := integral_finsetSum (Icc 1 n) fun j _ => P.integrable_corank₂ l p (G j) (P.μ.restrict (P.ζ ⁻¹' U))
  unfold slack total
  rw [integral_sub ((i.fun_add j).sub' k).restrict (integrable_const _), integral_sub (i.fun_add j).restrict k.restrict, integral_add i.restrict j.restrict,
    integral_const_mul, e q, e zero_le_one, e zero_le_one, setIntegral_const, smul_eq_mul]

theorem le_slack {R η : ℝ} (u : MeasurableSet U) (n : P.IsChain S N) (m : P.IsChain Sᶜ M) (p : 0 < t) (y : Bdl Y) (flat : Flat S Y s)
    (price : ∀ X, Bdl X → P.meets U t b M X ≤ c * P.μ.real (P.ζ ⁻¹' U) * rk X + e + R * ht X)
    (h : ∀ j ∈ Icc 1 b, P.total U 1 t (M j) - P.total U (1 + (a + b) * t) t (M j) ≤ η) :
    0 ≤ ∫ v in P.ζ ⁻¹' U, P.slack a b N M Y c t v ∂P.μ + e + b * η + a * s * P.μ.real (P.ζ ⁻¹' U) + max 1 (R * t) * ht Y / t := by
  have k := P.products (c := (b - c) * P.μ.real (P.ζ ⁻¹' U)) (e := e + b * η) a b u n m p (le_max_left 1 (R * t)) y flat fun X x => by
    have k := price X x; have h := sum_le_sum h
    have l j : M j ⊓ ideal P.J = M j := inf_eq_left.2 (m.zero ▸ m.anti j.zero_le)
    have i (G : L.Sheaf Unit) := P.integrable_corank₂ zero_le_one p G (P.μ.restrict (P.ζ ⁻¹' U))
    have j G := (integrable_const (rk X)).sub' (i G)
    rw [meets, integral_congr_ae (ae_restrict_of_ae (P.ae_good.mono fun _ g => g.meet_eq (n := b) (F := M) p x))] at k; simp only [l] at k
    rw [integral_finsetSum _ fun l _ => (j (M l)).fun_add (i (M l ⊔ sheaf X))] at k
    simp only [integral_add (j _) (i _), integral_sub (integrable_const _) (i _)] at k
    have : R * ht X ≤ max 1 (R * t) * ht X / t := by have := ht_nonneg x; grw [← le_max_right, le_div_iff₀ p, mul_right_comm]
    simp [total, sum_add_distrib] at k h ⊢; linarith
  rw [(P.integral_slack p).2]; linarith

end Probe

namespace Probes
variable {D : Probes L Z} {U : ℕ → Set Z} {N M : ℕ → ℕ → L.Sheaf Unit} {F : ℕ → L.Sheaf Unit} {Y : ℕ → L.Sub Unit}

theorem Pt.tendsto_far (x : D.Pt) (h : D.Made Ω F) (p : 0 ≤ c) :
    Tendsto (fun ξ : Index L => (D.P ξ.i).layerCorank (1 + c * ξ.t) ξ.t (F ξ.i) ξ.v) x.filter (𝓝 (1 - rk (x.Λ.lim (D.value F)))) ∨ c ∈ Set.Ioo 0 1 := by
  have k := x.tendsto_corank₂ h; rw [Nat.card_unique, Nat.cast_one] at k
  obtain rfl | p := p.eq_or_lt; · exact .inl (by simpa using k)
  obtain l | l := lt_or_ge c 1; · exact .inr ⟨p, l⟩
  have j := k.sub ((D.tendsto_above F (c := c + 1) (by linarith)).mono_left x.le)
  simp only [sub_sub_cancel, sub_zero] at j
  refine .inl (j.squeeze' k ?_ ?_) <;> filter_upwards [x.le D.most_good] with ξ ⟨g, t⟩
  · exact le_trans (by rw [Probe.above, add_one_mul, add_assoc]) (Probe.tail_le_corank _ (by positivity) t g.pos _)
  · exact (Probe.corank_le_tail _ (by positivity) t g.pos _).trans ((Probe.above_anti _ (le_mul_of_one_le_left t.le l) ..).trans (g.above_le_corank t _))

theorem Pt.tendsto_deep (x : D.Pt) (h : D.Made Ω F) (a b : ℕ) :
    Tendsto (fun ξ : Index L => (D.P ξ.i).layerCorank (1 + (a + b) * ξ.t) ξ.t (F ξ.i) ξ.v) x.filter (𝓝 (1 - rk (x.Λ.lim (D.value F)))) :=
  (x.tendsto_far h (by positivity)).resolve_right (by rw [Set.mem_Ioo]; norm_cast; omega)

theorem Pt.tendsto_rk_red (x : D.Pt) (y : smalls D.𝒰 Ω Y) : Tendsto (fun ξ : Index L => rk (Y ξ.i)) x.filter (𝓝 (rk (x.Λ.lim (D.red Y)))) := by
  simpa [red] using x.Λ.tendsto_rk (locals_smalls y)

theorem Pt.slack_arbitrarily_small (x : D.Pt) (n : ∀ j, D.Made Ω (N j)) (m : ∀ j, D.Made Ω (M j)) (cn : ∀ i, (D.P i).IsChain S (N · i)) (y : smalls D.𝒰 Ω Y) (a b c) :
    ∃ r ≤ c * rk (x.Λ.lim (D.red Y)) - spread a b (fun j => x.Λ.lim (D.value (N j))) (fun j => x.Λ.lim (D.value (M j))) (x.Λ.lim (D.red Y)),
      Tendsto (fun ξ : Index L => (D.P ξ.i).slack a b (N · ξ.i) (M · ξ.i) (Y ξ.i) c ξ.t ξ.v) x.filter (𝓝 r) := by
  have q j : D.Made Ω fun i => sumStep a b (N · i) (M · i) j ⊔ sheaf (Y i) := fun i =>
    Class.sup _ (Class.finsetSup _ fun p _ => Class.inf _ (n p.1 i) (m p.2 i)) (Probe.sheaves_sheaf _ (y.1 i).1)
  have t := (((((x.tendsto_rk_red y).const_sub 1).mul (tendsto_finsetSum (Icc 1 a) fun j _ => x.tendsto_corank₂ (n j))).add
    (tendsto_finsetSum (Icc 1 b) fun j _ => x.tendsto_corank₂ (m j))).sub (tendsto_finsetSum (Icc 1 (a + b)) fun j _ => x.tendsto_deep (q j) a b)).sub
      ((x.tendsto_rk_red y).const_mul (b - c))
  unfold Probe.slack; refine ⟨_, ?_, t⟩
  have k j : rk (x.Λ.lim (D.value fun i => sumStep a b (N · i) (M · i) j ⊔ sheaf (Y i))) ≤
      rk (sumStep a b (fun j => x.Λ.lim (D.value (N j))) (fun j => x.Λ.lim (D.value (M j))) j ⊔ x.Λ.lim (D.red Y)) := by
    have ln j := locals_top (n j).locals; have lm j := locals_top (m j).locals
    have both (p : ℕ × ℕ) := Families.inf _ (ln p.1) (lm p.2)
    have l := Families.finsetSup _ (s := {p ∈ range (a + 1) ×ˢ range (b + 1) | j ≤ p.1 + p.2}) (X := fun ξ p => D.value (N p.1) ξ ⊓ D.value (M p.2) ξ) fun p _ => both p
    refine rk_mono ((x.Λ.lim_mono (locals_top (q j).locals) (Families.sup _ l (locals_smalls y)) (x.le (D.most_good.mono fun ξ ⟨g, t⟩ => ?_))).trans_eq ?_)
    · simp only [value, sumStep]
      induction {p ∈ range (a + 1) ×ˢ range (b + 1) | j ≤ p.1 + p.2} using cons_induction with
      | empty => simp [g.layer_sheaf t (y.1 _).2, red]
      | cons p _ _ ih =>
        rw [sup_cons, sup_cons, sup_assoc, sup_assoc, g.layer_sup t (inf_le_left.trans (by simpa [← (cn _).zero] using (cn ξ.i).anti p.1.zero_le))]
        exact sup_le_sup (Lax.inf_le ..) ih
    · rw [x.Λ.lim_sup l (locals_smalls y), x.Λ.lim_finsetSup fun p _ => both p]; simp only [x.Λ.lim_inf (ln _) (lm _), sumStep]
  have k := sum_le_sum (s := Icc 1 (a + b)) fun j _ => k j
  simp [spread, score, exc]; linarith

variable (o : ∀ i, (D.P i).Over Ω) (h : Closure Ω) (u : ∀ i, MeasurableSet (U i)) (m : ∀ j, D.Made Ω (M j))
  (bound : ∀ x ∈ D.cell U, ∀ X, smalls D.𝒰 Ω X → score b (fun j => x.Λ.lim (D.value (M j))) (x.Λ.lim (D.red X)) ≤ c * rk (x.Λ.lim (D.red X)) + e)
include u

theorem eventually_total (m : D.Made Ω F) (p : 0 < ε) (a b : ℕ) :
    ∀ᶠ t in 𝓝[>] 0, ∀ᶠ i in D.𝒰, (D.P i).total (U i) 1 t (F i) - (D.P i).total (U i) (1 + (a + b) * t) t (F i) ≤ ε := by
  have q {t : ℝ} (p : 0 < t) : 0 ≤ 1 + (a + b) * t := by positivity
  have k := integral_le_of_pt (D := D) u (B := Nat.card Unit - 0) (c := 0)
    (f := fun ξ => (D.P ξ.i).layerCorank 1 ξ.t (F ξ.i) ξ.v - (D.P ξ.i).layerCorank (1 + (a + b) * ξ.t) ξ.t (F ξ.i) ξ.v)
    (fun t p i => ((D.P i).integrable_corank₂ zero_le_one p (F i) (D.P i).μ).sub' ((D.P i).integrable_corank₂ (q p) p (F i) _))
    (fun ξ p => sub_le_sub ((D.P ξ.i).corank_mem_Icc zero_le_one p (F ξ.i) ξ.v).2 ((D.P ξ.i).corank_mem_Icc (q p) p (F ξ.i) ξ.v).1)
    (fun x _ => ⟨_, by simp, (x.tendsto_corank₂ m).sub (x.tendsto_deep m a b)⟩) p
  filter_upwards [k, eventually_mem_nhdsWithin] with t k p; filter_upwards [k] with i k
  rwa [integral_sub ((D.P i).integrable_corank₂ zero_le_one p (F i) _) ((D.P i).integrable_corank₂ (q p) p (F i) _), zero_mul, zero_add] at k

include m bound

theorem eventually_meets (y : smalls D.𝒰 Ω Y) (p : 0 < ε) :
    ∀ᶠ t in 𝓝[>] 0, ∀ᶠ i in D.𝒰, (D.P i).meets (U i) t b (M · i) (Y i) ≤ (c * rk (Y i) + e) * (D.P i).μ.real ((D.P i).ζ ⁻¹' U i) + ε := by
  have lim (x : D.Pt) := (tendsto_score_limit x.Λ (fun j => locals_top (m j).locals) (locals_smalls y) b).sub ((x.tendsto_rk_red y).const_mul c)
  have k := integral_le_of_pt (D := D) u (f := fun ξ => (D.P ξ.i).meet ξ.t b (M · ξ.i) (Y ξ.i) ξ.v - c * rk (Y ξ.i)) (B := b + |c|) (c := e)
    (fun t p i => ((D.P i).integrable_meet p b (M · i) (Y i)).sub' (integrable_const (c * rk (Y i)))) (fun ξ _ => by
      grw [Probe.meet, score_le_mul_rank, rk_le_one (redAt _ _ (Y ξ.i))]; nlinarith [rk_le_one (Y ξ.i), rk_nonneg (Y ξ.i), neg_abs_le c, abs_nonneg c])
    (fun x i => ⟨_, sub_le_iff_le_add'.2 (bound x i Y y), lim x⟩) p
  filter_upwards [k, eventually_mem_nhdsWithin] with t k p; filter_upwards [k] with i k
  rw [integral_sub ((D.P i).integrable_meet p b (M · i) (Y i)).restrict (integrable_const _), setIntegral_const, smul_eq_mul] at k; unfold Probe.meets; linarith

include o h

theorem price_exists_small_optimal_subspace (p : 0 < ε) : ∀ᶠ t in 𝓝[>] 0, ∃ R, ∀ᶠ i in D.𝒰, ∀ X, Bdl X →
    (D.P i).meets (U i) t b (M · i) X ≤ c * (D.P i).μ.real ((D.P i).ζ ⁻¹' U i) * rk X + (e * (D.P i).μ.real ((D.P i).ζ ⁻¹' U i) + (b + 1) * ε) + R * ht X := by
  choose s s0 st using fun j => D.steady (fun i => M j i ⊓ ideal (D.P i).J) p
  filter_upwards [eventually_mem_nhdsWithin, (eventually_all_finset (Icc 1 b)).2 fun j _ => Ioo_mem_nhdsGT (s0 j)] with t (t0 : 0 < t) ts
  suffices k : ∃ δ > 0, ∀ᶠ i in D.𝒰, ∀ X, Ω X → Bdl X → ht X ≤ δ →
      (D.P i).meets (U i) t b (M · i) X ≤ c * (D.P i).μ.real ((D.P i).ζ ⁻¹' U i) * rk X + (e * (D.P i).μ.real ((D.P i).ζ ⁻¹' U i) + (b + 1) * ε) by
    obtain ⟨δ, d, k⟩ := k; have C := D.C_nonneg
    refine ⟨max (b / t) (D.C * (b + |c|) / δ), k.mono fun i k X => (o i).meets_le h (u i) t0 (m · i) (le_max_left ..) fun X a x => ?_⟩
    obtain l | l := le_total (ht X) δ; · exact (k X a x l).trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (ht_nonneg x)))
    have k := k ⊥ (Class.bot _) (Class.bot _) (by simpa using d.le)
    have j := (D.P i).meets_le (U := U i) (n := b) (F := (M · i)) t0 X ⊥
    have l : (D.P i).μ.real ((D.P i).ζ ⁻¹' U i) * (b + |c|) ≤ max (b / t) (D.C * (b + |c|) / δ) * ht X := by
      grw [← l, ← le_max_right, div_mul_cancel₀ _ d.ne', D.real_le]
    have : (b - c) * rk X ≤ b + |c| := by nlinarith only [rk_le_one X, rk_nonneg X, neg_abs_le c, abs_nonneg c, b.cast_nonneg (α := ℝ)]
    rw [rk_bot] at k; rw [excess_bot₂] at j; linarith [mul_le_mul_of_nonneg_left this (measureReal_nonneg (μ := (D.P i).μ) (s := (D.P i).ζ ⁻¹' U i))]
  refine eventually_of_smalls D.le_atTop fun X x => ?_
  obtain ⟨t', k, l⟩ := ((eventually_meets u m bound x p).and (Ioo_mem_nhdsGT t0)).exists
  filter_upwards [k, (eventually_all_finset (Icc 1 b)).2 fun j _ => st j t' l.1] with i k st
  linarith [(D.P i).meets_le_add (U := U i) (F := (M · i)) (τ := s) l.1 l.2 (x.1 i).2 fun j m => ⟨(ts j m).2, st j m⟩]

theorem spread_values_le (n : ∀ j, D.Made Ω (N j)) (cn : ∀ i, (D.P i).IsChain S (N · i)) (cm : ∀ i, (D.P i).IsChain Sᶜ (M · i)) (y : smalls D.𝒰 Ω Y)
    (flat : ∀ᶠ i in D.𝒰, Flat S (Y i) s) (ne : (D.cell U).Nonempty) (big : ∀ x ∈ D.cell U, c * rk (x.Λ.lim (D.red Y)) + r ≤
      spread a b (fun j => x.Λ.lim (D.value (N j))) (fun j => x.Λ.lim (D.value (M j))) (x.Λ.lim (D.red Y))) : r ≤ e + a * s := by
  by_contra! lt
  obtain ⟨η, η0, mass⟩ := cell_nonempty.1 ne
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt (mul_pos η0 (sub_pos.2 lt)) (2 * b + 3)
  have h₂ := integral_le_of_pt (D := D) u (B := a + b + |b - c|) (c := -r) (f := fun ξ => (D.P ξ.i).slack a b (N · ξ.i) (M · ξ.i) (Y ξ.i) c ξ.t ξ.v)
    (fun t p i => by dsimp only; exact ((D.P i).integral_slack p).1) (fun ξ p => (D.P ξ.i).slack_le p)
    (fun x i => (x.slack_arbitrarily_small n m cn y a b c).imp fun _ k => ⟨by linarith [k.1, big x i], k.2⟩) p
  have h₁ := (eventually_all_finset (Icc 1 b)).2 fun j _ => eventually_total u (m j) p a b
  obtain ⟨t, ⟨R, price⟩, h₁, h₂, (t0 : 0 < t)⟩ := ((price_exists_small_optimal_subspace o h u m bound p).and (h₁.and (h₂.and eventually_mem_nhdsWithin))).exists
  refine (?_ : ∀ᶠ _ in (D.𝒰 : Filter ℕ), False).exists.elim fun _ => id
  filter_upwards [mass, flat, price, (eventually_all_finset _).2 h₁, h₂,
    ((y.2.const_mul (max 1 (R * t))).div_const t).eventually_le_const (u := ε) (by simpa using p)] with i mass flat price h₁ h₂ low
  linarith [mul_lt_mul_of_pos_right mass (sub_pos.2 lt), (D.P i).le_slack (a := a) (u i) (cn i) (cm i) t0 (y.1 i).2 flat price h₁]

end Probes
end FiniteCoverTheory.Shadows
