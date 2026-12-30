import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.FreeReductionsHeights
import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.TwistsTranslates
import Gln.GaussianModel.FiniteCovers.Algebraicity.NoiseCalculus.Defs
open scoped FiniteCoverTheory.Flags

noncomputable section
open Filter

namespace FiniteCoverTheory.DivisibilityMarkings
open Fibre Carrier Model Index
open FiniteCoverTheory.Flags (dil_nonpos)
variable {I : Index} {A A' : Carrier I} {B : FinAb I}

namespace PrimeSet
variable {G : Type} [Fintype G] {W : Ground G} (s : PrimeSet I) {Y : (W.generic I).State B}

theorem is_terms {y : ∀ i, W.Flag (B i)} {m : I.P → G → (W.generic I).State B} {c : ∀ i, ℕ × G → W.Flag (B i)} {x ξ}
    (hY : Y.RepresentsState y) (hξ : I.IsTameRepresentative x ξ) (h : ∀ p ∈ s, ∀ γ, (m p γ).RepresentsState fun i => c i (p.out i, γ)) :
    I.IsTameRepresentative (fun i => (∑ p ∈ s.set i, (∑ γ, Av.J (p, γ) (y i) ((Real.exp (x i) / (s.set i).card : ℝ) • c i (p, γ))) / Nat.card G) /
      (Real.exp (x i) * I.U i)) (s.family.mean fun p => (∑ γ, Y.term (p, γ) (ξ - s.logCard) (m p γ)) / Fintype.card G) := by
  have pos (i) : (0 : ℝ) < (s.set i).card := mod_cast (s.nonempty i).card_pos
  refine (s.is_mean (r := fun i p => (∑ γ, Av.J (p, γ) (y i) ((Real.exp (x i) / (s.set i).card : ℝ) • c i (p, γ)) /
    (Real.exp (x i) / (s.set i).card) / I.U i) / Fintype.card G) fun p mem => ?_).congr (.of_forall fun i => ?_)
  · have := (Index.is_sum .univ fun γ _ => Flag.RepresentsFlag.term hY (h p mem γ) (p, γ) (.of_forall fun i => div_pos (Real.exp_pos (x i)) (pos i))
      ((hξ.sub s.is_logCard).congr <| .of_forall fun i => by rw [Real.log_div (Real.exp_ne_zero _) (pos i).ne', Real.log_exp])).mul
      (I.is_const (Fintype.card G)⁻¹)
    rwa [map_inv₀, map_natCast, ← div_eq_mul_inv] at this
  · have := pos i
    simp only [← Finset.sum_div, Nat.card_eq_fintype_card]
    field_simp

variable [Group G] (W)

theorem exists_weights {c : I.K} (h : 0 < c) : ∃ Δ : Weights W I, (∀ i v, v.1 ∉ s.set i → Δ.val i v = 0) ∧ Δ.total = c ∧
    ∀ (ξ : I.K) {B : FinAb I} (Y m : (W.generic I).State B), Δ.loc ξ.out Y m =
      s.family.mean fun p => (∑ γ, Y.term (p, γ) (ξ - s.logCard) (c • m)) / Fintype.card G := by
  have e : I.IsTameRepresentative (fun i => Av.mass fun v : ℕ × G => if v.1 ∈ s.set i then |c.out i| / (s.set i).card else 0) c :=
    c.is_out.congr <| (K.out_pos h).mono fun i p => by
      have : (0 : ℝ) < (s.set i).card := mod_cast (s.nonempty i).card_pos
      rw [Av.mass_eq_sum (A := s.set i) fun _ h => ite_eq_right h]
      simp +contextual [abs_of_pos p, mul_div_cancel₀ _ this.ne']
  refine ⟨⟨fun i v => if v.1 ∈ s.set i then |c.out i| / (s.set i).card else 0, fun i v => by positivity,
    fun i => ⟨⟨s.set i, fun _ h => ite_eq_right h⟩, fun _ _ _ _ => rfl⟩, e.tame⟩, fun _ _ h => ite_eq_right h, e.eq,
    fun ξ B Y m => (Weights.is_loc _ Y.flag.is_out m.flag.is_out).unique
      (s.is_terms (c := fun i _ => ((c.out i : ℝ) • m.flag.out i : GaussianFoundations.Flag _)) Y.flag.is_out ξ.is_out fun _ _ _ => m.flag.is_out.smul c.is_out)
      ((K.out_pos h).mono fun i p => ?_)⟩
  rw [Av.loc, Av.mass_eq_sum (A := s.set i) fun v k => by simp [k, dil_nonpos]]
  congr 1
  refine Finset.sum_congr rfl fun q mem => ?_
  simp only [mem, ↓reduceIte, abs_of_pos p]
  rw [GaussianFoundations.Flag.smul_smul _ (by positivity) p.le, div_mul_eq_mul_div, mul_div_assoc]

end PrimeSet

variable {X : Primes}

@[reducible] def Reductions.extend (T : Reductions I X)
    (piece : ∀ {ι : Type} [Fintype ι] {A : Carrier I}, Marking X ι A → I.K → I.K → I.K → T.gen.Noise A)
    (h0 : ∀ {ι : Type} [Fintype ι] {A : Carrier I}, Marking X ι A → I.K → I.K → I.K)
    (lack : ∀ {ι : Type} [Fintype ι] {A : Carrier I}, Marking X ι A → I.P → Option X.G → I.K → I.K → I.K → Point A → I.K) :
    Reductions I X := ⟨{ T.toPretheory with piece := piece, h0 := h0, lack := lack }, { T.toReduces with }⟩

namespace Ground
variable (W : Ground X.G)

def marking₂ (p : I.P) (γ : Option X.G) (δ : I.K) : (W.loc I).Rank where
  dim Y := (∑ σ, ((W.boxes I).rank ⟨p, γ.getD σ, δ⟩).dim Y) / Fintype.card X.G
  mono h := by gcongr
  dim_map Y f := by simp only [← add_div, ← Finset.sum_add_distrib, Rank.dim_map]
  dim_β h := by simp [Rank.dim_β _ h]
  internal := by fun_prop

@[simp] theorem dim_mrk_some_eq_dim_rank_boxes (p : I.P) (γ δ) (Y : (W.loc I).Noise A) :
    (W.marking₂ p (some γ) δ).dim Y = ((W.boxes I).rank ⟨p, γ, δ⟩).dim Y := by simp [marking₂]

@[fun_prop] theorem internal_reductionRank {T : Type*} [Plots I T] {p : T → I.P} {δ : T → I.K} {Y : T → (W.loc I).Noise A} (γ)
    (hp : Internal p) (hδ : Internal δ) (h : Internal Y) : Internal fun x => (W.marking₂ (p x) γ (δ x)).dim (Y x) :=
  (Internal.finset_sum _ fun _ _ => (hp.spot _ hδ).rank_dim h).div (exact_const _)

def reductionLocalTerm (m : Mark A) (p : I.P) (γ : X.G) (δ : I.K) (Y : (W.gen I).Noise A) : I.K :=
  (W.marking₂ p (some γ) δ).dim <| Classical.epsilon fun Z : (W.loc I).Noise A =>
    ∀ x, x ∈ Z ↔ x ∈ Y.hat ∧ x - m.pole p x ∈ W.O (m.up / (m.up + m.down)) ∧ ∃ y, m.form p x = m.modulus p • y

@[reducible] def pretheory (I : Index) : Pretheory I X where
  gen := W.gen I
  rk := (W.generic I).rank
  loc := W.loc I
  marking₂ := W.marking₂
  hat := Noise.hat
  O := W.O
  fit := W.reductionLocalTerm
  Ht ξ Y H := Y.FreeCarrierHeightLE ξ H
  piece _ _ _ _ := ⊥
  h0 _ _ _ := 0
  lack _ _ _ _ _ _ _ := 0

variable {W} {m : Mark A} {p : I.P} {Y : (W.gen I).Noise A} {Z : (W.gen I).Noise A'} {ξ H H' : I.K}

theorem reductionLocalTerm_eq_dim (γ δ) {Z : (W.loc I).Noise A}
    (h : ∀ x, x ∈ Z ↔ x ∈ Y.hat ∧ x - m.pole p x ∈ W.O (m.up / (m.up + m.down)) ∧ ∃ y, m.form p x = m.modulus p • y) :
    W.reductionLocalTerm m p γ δ Y = (W.marking₂ p (some γ) δ).dim Z := by
  simp only [reductionLocalTerm, ← h]
  exact congrArg _ (Noise.ext (Classical.epsilon_spec (p := fun Z' : (W.loc I).Noise A => ∀ x, x ∈ Z' ↔ x ∈ Z) ⟨Z, fun _ => .rfl⟩))

theorem internal_reductionLocalTerm (m : Mark A) (γ) : Internal fun x : I.P × I.K × (W.gen I).Noise A => W.reductionLocalTerm m x.1 γ x.2.1 x.2.2 :=
  .of_seq fun s hs => by
    have := m.internal_pole
    have := m.internal_form
    have := m.internal_modulus
    obtain ⟨t, le⟩ := Internal.le_box (Y := fun j => (s j).2.2.hat.map (.id A - m.pole (s j).1) ⊔ (s j).2.2.hat.map (m.form (s j).1)) (by fun_prop)
    obtain ⟨D, hD⟩ := ((W.loc I).box (0 : A.Widths) t).exists_O (m.up / (m.up + m.down))
    refine Internal.congr (f := fun j => (W.marking₂ (s j).1 (some γ) (s j).2.1).dim
      (((s j).2.2.hat.pull (.id A - m.pole (s j).1) D).pull (m.form (s j).1) (m.modulus (s j).1 • (W.loc I).box 0 t)))
      (by fun_prop) fun j => (reductionLocalTerm_eq_dim _ _ fun x => ?_).symm
    rw [Noise.mem_pull, Noise.mem_pull, and_assoc]
    refine and_congr_right fun k => and_congr ?_ ?_
    · rw [hD, and_iff_right (le j (Noise.mem_sup_left (Noise.app_mem_map _ k)))]
      simp
    refine Noise.mem_smul.trans (exists_congr fun y => ⟨(·.2.symm), fun e => ⟨(W.loc I).mem_box.2 fun c => ?_, e.symm⟩⟩)
    have := (W.loc I).mem_box.1 (le j (Noise.mem_sup_right (Noise.app_mem_map _ k))) c
    rw [e, Hom.hom_eq, Hom.app_smul] at this
    exact β_mono (sub_le_self _ (Z.size_nonneg _)) (cancel (m.modulus_ne_zero _) this)

theorem defect_eq (s δ) (f : A.Hom A') : (W.pretheory I).defect s δ f Y Z =
    (s.family.mean fun p => (W.marking₂ p none δ).dim (Y.hat.pull f Z.hat)) - (W.generic I).rank.dim (Y.pull f Z) := by
  have e := s.family.mean_add (f := fun p => (W.marking₂ p none δ).dim (Y.hat.pull f Z.hat)) (g := fun p => (W.marking₂ p none δ).dim (Y.hat.map f ⊔ Z.hat))
  have d {A} (p) (Y : (W.gen I).Noise A) : (W.marking₂ p none δ).dim Y.hat = (W.generic I).rank.dim Y := by simp [marking₂]
  simp only [Rank.dim_pull, d, Family.mean_const] at e
  simp only [Pretheory.defect]
  linarith [(W.generic I).rank.dim_pull Y Z f]

theorem ker_anti (p γ) (f : A.Hom A') : Antitone fun δ => (W.marking₂ p γ δ).dim (Y.hat.pull f Z.hat) := fun δ δ' le => by
  obtain ⟨B, C, π, π', g, h⟩ := Noise.exists_square f Y Z
  simp only [marking₂, h.dim_pull, State.dim_hat_pull]
  gcongr
  exact State.term_anti le

theorem liouville {ι : Type} [Fintype ι] (s : ι → PrimeSet I) (c δ : ι → I.K) (f : A.Hom A') (hY : Y.FreeCarrierHeightLE ξ H) (hZ : Z.FreeCarrierHeightLE ξ H')
    (disjoint : ∀ b b' p, 0 < c b → 0 < c b' → p ∈ s b → p ∈ s b' → b = b')
    (deep : ∀ b, 0 < c b → ξ + (c b).log ≤ δ b + (s b).logCard) :
    ∃ H₁ H₂, (Y.pull f Z).FreeCarrierHeightLE ξ H₁ ∧ (Y.map f ⊔ Z).FreeCarrierHeightLE ξ H₂ ∧
      H₁ + H₂ + ∑ b, c b * (W.pretheory I).defect (s b) (δ b) f Y Z ≤ H + H' := by
  classical
  obtain ⟨B, C, π, π', g, h⟩ := Noise.exists_square f Y Z
  set V := (Y.state π).prod (Z.state π') with hV
  set n : (W.generic I).State (B.prod C) := .pull 1 (g.coprod (.id C)) ⊥ with hn
  have key (S : Finset ι) : ∃ Δ : Weights W I, (∀ i v, (∀ b ∈ S, 0 < c b → v.1 ∉ (s b).set i) → Δ.val i v = 0) ∧
      ∑ b ∈ S, c b * (W.pretheory I).defect (s b) (δ b) f Y Z ≤ Δ.loc ξ.out V n - Δ.total * (W.generic I).rank.dim (Y.pull f Z) := by
    induction S using Finset.induction with
    | empty =>
      refine ⟨⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ => .zero, by simpa using I.tame_const 0⟩, fun _ _ _ => rfl, ?_⟩
      rw [(Weights.is_loc _ V.flag.is_out n.flag.is_out).unique I.is_zero (by simp [dil_nonpos])]
      simp [Weights.total, I.is_zero.eq]
    | insert b S out ih =>
      obtain ⟨Δ, zero, le⟩ := ih
      simp only [Finset.sum_insert out, Finset.forall_mem_insert]
      rcases le_or_gt (c b) 0 with neg | pos
      · refine ⟨Δ, fun i v k => zero i v k.2, add_le_of_nonpos_of_le (mul_nonpos_of_nonpos_of_nonneg neg ?_) le⟩
        rw [defect_eq, sub_nonneg]
        refine (s b).family.le_mean fun p _ => le_of_eq_of_le (by simp [marking₂]) <| (W.marking₂ p none (δ b)).mono (Y := (Y.pull f Z).hat) <|
          Noise.le_pull_iff.2 ⟨Noise.hat_mono Noise.pull_le, Noise.map_hat_le (Noise.le_pull_iff.1 le_rfl).2⟩
      obtain ⟨Δ', zero', total, loc⟩ := (s b).exists_weights W pos
      refine ⟨Δ + Δ', fun i v k => show Δ.val i v + Δ'.val i v = 0 by rw [zero i v k.2, zero' i v (k.1 pos), add_zero], ?_⟩
      have add : (Δ + Δ').loc ξ.out V n = Δ.loc ξ.out V n + Δ'.loc ξ.out V n := by
        have apart : ∀ᶠ i in I.𝒰, ∀ q ∈ (s b).set i, ∀ b' ∈ S, 0 < c b' → q ∉ (s b').set i :=
          (s b).eventually_forall.2 fun p mem => (eventually_all_finset S).2 fun b' k => eventually_imp_distrib_left.2 fun pos' =>
            Ultrafilter.eventually_not.2 fun mem' => out (disjoint b b' p pos pos' mem mem' ▸ k)
        refine (Weights.is_loc _ V.flag.is_out n.flag.is_out).unique ((Δ.is_loc V.flag.is_out n.flag.is_out).add
          (Δ'.is_loc V.flag.is_out n.flag.is_out)) (apart.mono fun i k => ?_)
        have su (Δ : Weights W I) := ((Δ.isMarking i).map (fun t => ((Real.exp (ξ.out i) * t : ℝ) • n.flag.out i)) (by simp [dil_nonpos])).supp_J (L := W.L _) (V.flag.out i)
        rw [← add_div]
        refine congrArg (· / _) (.trans (congrArg Av.mass (funext fun v => ?_)) (Av.mass_add (su Δ) (su Δ')))
        simp only [show (Δ + Δ').val i v = Δ.val i v + Δ'.val i v from rfl]
        by_cases mem : v.1 ∈ (s b).set i
        · simp [zero i v (k _ mem), dil_nonpos]
        · simp [zero' i v mem, dil_nonpos]
      have : c b * ((s b).family.mean fun p => (W.marking₂ p none (δ b)).dim (Y.hat.pull f Z.hat)) ≤ Δ'.loc ξ.out V n := by
        rw [loc, ← (s b).family.mean_const_mul _]
        refine (s b).family.mean_mono fun p _ => (mul_le_mul_of_nonneg_left (ker_anti p none f
          (show ξ - (s b).logCard + (c b).log ≤ δ b by linarith [deep b pos])) pos.le).trans_eq ?_
        simp only [marking₂, h.dim_pull, State.dim_hat_pull, State.term_smul pos.le, ← Finset.mul_sum, mul_div_assoc, hV, hn, Option.getD_none]
      rw [add, Weights.total_add, total, defect_eq]
      linarith
  obtain ⟨Δ, -, le⟩ := key .univ
  obtain ⟨H₁, H₂, a, b, k⟩ := Δ.liouville (hY B π) g (hZ C π')
  rw [← h.state_pull] at a k
  rw [(h.source.mono Noise.pull_le).faithful.dim_state] at k
  exact ⟨H₁, H₂, (h.source.mono Noise.pull_le).ht_iff.2 a, h.target.ht_iff.2 (h.state_push ▸ b), by linarith⟩

theorem ht_pi {n} {Y : I.N → (W.gen I).Noise A} (hY : Internal Y) :
    (Noise.pi n Y).FreeCarrierHeightLE ξ H ↔ ∃ h : I.N → I.K, Internal h ∧ (∀ j < n, (Y j).FreeCarrierHeightLE ξ (h j)) ∧ n.sum h ≤ H := by
  obtain ⟨t, le⟩ := (W.gen I).le_box (.iSup n Y)
  replace le := (Noise.iSup_le_iff (Z := (W.gen I).box 0 t) hY).1 le
  obtain ⟨B, π, h⟩ := A.exists_separates t
  have f := Noise.faithful (le_refl ((W.gen I).box 0 t)) h
  have : (Noise.pi n Y).Embeds (B := B.pow n) fun i => (π i).compLeft _ := by
    refine Noise.Faithful.embeds (w := .pow 0 n) (t := t) (fun x m e => pow_ext fun j lt => ?_) fun x m => ?_
    · rw [box_pow, Noise.mem_pi] at m
      refine (f _ (m j lt) ((BoxModel.ev_app ..).trans (BoxModel.ev_eq_zero e (.of_forall fun i a k => ?_)))).trans (by simp)
      simp only [Hom.eval, AddMonoidHom.comp_apply]
      split_ifs
      exacts [congrFun k _, map_zero _]
    · rw [box_pow, Noise.mem_pi]
      exact fun j lt => le j lt ((Noise.mem_pi hY).1 m j lt)
  rw [this.ht_iff, Noise.state_pi hY, State.ht_pi (hY.state π)]
  exact exists_congr fun _ => and_congr_right' (and_congr_left' (forall₂_congr fun j lt => (f.embeds (le j lt)).ht_iff.symm))

theorem rank_O (k : Spot I X.G) {f : A.Hom A'} {a b} {Z Z' : (W.loc I).Noise A} (ha : 0 ≤ a) (lt : a < b) (hb : b ≤ 1)
    (hZ : ∀ x, x ∈ Z ↔ x ∈ Y.hat ∧ x ∈ W.O a) (hZ' : ∀ x, x ∈ Z' ↔ x ∈ Z ∧ f x ∈ W.O b) :
    ((W.boxes I).rank k).dim Z - ((W.boxes I).rank k).dim Z' =
      (b - a) * ((W.boxes I).rank ⟨k.p, k.γ, k.δ + (b - a).log⟩).dim (Y.hat.map f) := by
  obtain ⟨B, C, π, π', g, h⟩ := Noise.exists_square f Y ⊥
  have la : 1 - a ≤ 1 := by linarith
  have lb : 1 - b ≤ 1 := by linarith
  have ma := (State.isMark_one (W := W) (A := B)).smul la
  have mb := (State.isMark_one (W := W) (A := C)).smul lb
  have mk := (State.isMark_one (W := W) (A := B)).pull g State.isMark_bot
  replace hZ (x) := (hZ x).trans (and_congr_right h.source.mem_O)
  rw [min_eq_left la] at hZ
  have e := ((W.boxes I).rank ⟨k.p, k.γ, k.δ + (b - a).log⟩).dim_map Y.hat f
  rw [h.source.dim_eq_term mk (Z := Y.hat.pull f ⊥) fun x => Noise.mem_pull.trans <| and_congr_right fun m => by
    simpa [State.isMark_one.mark_pull g State.isMark_bot, ← State.isMark_one.hat_eq State.isSelfPairedNoise_one, ← h.ev_app,
      State.hat_mono (Y.isSelfPairedNoise_state π).le_one (Noise.ev_mem_hat m π)] using
      ⟨fun e => by rw [e, map_zero], h.target.faithful_hat _ (Noise.map_hat_le le_sup_left (Noise.app_mem_map f m))⟩, Noise.dim_hat] at e
  rw [h.source.dim_eq_term ma hZ, h.source.dim_eq_term (ma.pull g mb) (Z := Z') fun x => by
    rw [hZ', hZ, and_assoc, ma.mark_pull g mb, FinModel.Noise.mem_pull]
    refine and_congr_right fun m => ?_
    rw [h.target.mem_O (Noise.map_hat_le le_sup_left (Noise.app_mem_map f m)), min_eq_left lb, h.ev_app]]
  have : ((1 - a) • 1 : (W.generic I).State B).pull g ((1 - b) • 1) = (b - a) • State.pull 1 g ⊥ + (1 - b) • 1 := by
    rw [State.smul_pull, ← State.pull_shift (sub_nonneg.2 hb), ← State.add_smul (sub_nonneg.2 lt.le) (sub_nonneg.2 hb)]
    simp
  rw [this, State.term_shift (mk.1.smul _) (sub_nonneg.2 hb), State.term_smul (sub_nonneg.2 lt.le), State.term_smul (by linarith),
    State.term_one, h.source.faithful.dim_state]
  linear_combination (a - b) * e

variable (W I)

theorem reduces : (W.pretheory I).Reduces where
  rk_faithful := Fibre.le_of_gap
  reductionRank_faithful h := Noise.le_of_rank fun k => by simpa only [Rank.gap, dim_mrk_some_eq_dim_rank_boxes] using h k.p (some k.γ) k.δ
  internal_hat := Noise.internal_hat internal_id
  internal_reductionRank γ := W.internal_reductionRank γ (by fun_prop) (by fun_prop) (by fun_prop)
  hat_β := (W.hatHom I).free_β
  hat_map := Noise.map_hat_le
  reductionRank_hat _ _ _ _ := by simp [marking₂]
  reductionRank_none p δ Y := by
    simp only [dim_mrk_some_eq_dim_rank_boxes]
    exact mul_div_cancel₀ _ (by simp)
  reductionRank_mono p γ f Y δ δ' le := by
    have := ker_anti (Y := Y) (Z := ⊥) p γ f le
    have d (δ) := (W.marking₂ p γ δ).dim_pull Y.hat (Noise.hat ⊥) f
    have z : Noise.hat (⊥ : (W.gen I).Noise _) ≤ Y.hat.map f := Noise.le_of_rank fun k =>
      le_antisymm ((Rank.gap_le_dim ..).trans (by simp)) (Rank.gap_nonneg ..)
    have e {A} (δ) (Y : (W.gen I).Noise A) : (W.marking₂ p γ δ).dim Y.hat = (W.generic I).rank.dim Y := by simp [marking₂]
    simp only [sup_eq_left.2 z, e] at d this ⊢
    linarith [d δ, d δ']
  O_anti le _ m B π := (State.isMark_one.smul (min_le_right ..)).mark_mono (State.isMark_one.smul (min_le_right ..)) (by gcongr) (m B π)
  mem_O_zero x B π := by
    obtain ⟨t, m⟩ := BoxModel.exists_mem_box x
    obtain ⟨Y, le⟩ := Noise.exists_le_hat ((W.loc I).box _ t)
    simpa [← State.isMark_one.hat_eq State.isSelfPairedNoise_one] using State.hat_mono (Y.isSelfPairedNoise_state π).le_one (Noise.ev_mem_hat (le m) π)
  app_mem_O f _ _ m B π := by rw [BoxModel.ev_app]; exact m B _
  exists_O := Noise.exists_O
  reductionRank_between_orders p γ δ _ _ _ _ _ _ ha lt hb h k := by
    simp only [marking₂, ← sub_div, ← Finset.sum_sub_distrib, rank_O _ ha lt hb h k, ← Finset.mul_sum, mul_div_assoc]
  meanRankEq := reductionLocalTerm_eq_dim
  internalMeanRank := internal_reductionLocalTerm
  ht_nonneg {A} _ _ _ h := (h _ (A.red 1)).nonneg
  ht_mono h le le' B π := ((h B π).mono le').mono_scale (K.le_iff_out.1 le)
  ht_closed h B π := State.ht_closed fun H lt => h H lt B π
  ht_unit {_ _ ξ _ a} pos := forall₂_congr fun _ _ => State.ht_unit pos (by simpa using (ξ + a.log).is_out.sub ξ.is_out)
  ht_β ξ w := by simpa using (Noise.neutral_box (W := W) (0 : (int I).Widths) w).ht ξ
  ht_bot _ _ _ := by rw [Noise.state_bot]; exact State.ht_bot
  ht_pi := ht_pi
  ht_split f _ _ _ _ _ δ c s hY hZ h := by
    simpa using liouville (ι := Unit) (fun _ => s) (fun _ => c) (fun _ => δ) f hY hZ (by simp) fun _ => h

@[reducible] def reductions : Reductions I X := ⟨W.pretheory I, W.reduces I⟩

variable {W I} {π : A.To B} {P C : (W.generic I).State B} {V : (W.gen I).Noise A}

theorem localTerm_mark_eq_mul_fit (hV : V.Neutral) (h : V.Faithful π) (le : Y ≤ V) (nP : P.Neutral) (nC : C.Neutral) (iP : P.IsSelfPairedStateNoise)
    (iC : C.IsSelfPairedStateNoise) (sub : P ≤ C) (hP : ∀ x ∈ V, (W.generic I).ev π x ∈ P ↔ m.pole p x = x)
    (hC : ∀ x ∈ V, (W.generic I).ev π x ∈ C ↔ ∃ y, m.form p x = m.modulus p • y) (γ δ) :
    (Y.state π).term (p, γ) δ (m.up • P + m.down • C) = (m.up + m.down) * W.reductionLocalTerm m p γ (δ + (m.up + m.down).log) Y := by
  have mP : P.IsMark := ⟨nP, iP.le_one⟩
  have mC : C.IsMark := ⟨nC, iC.le_one⟩
  have u0 := m.up_nonneg
  have d0 := m.down_nonneg
  have c1 : 1 - m.up / (m.up + m.down) ≤ 1 := sub_le_self _ (by positivity)
  have mQ := mP.sup (State.isMark_one.smul c1)
  rw [reductionLocalTerm_eq_dim (Z := Y.hat.lift π ((P ⊔ (1 - m.up / (m.up + m.down)) • 1) ⊓ C).mark), dim_mrk_some_eq_dim_rank_boxes,
    Noise.Embeds.dim_eq_term ⟨V, le, hV, h⟩ (mQ.inf mC) fun _ => Noise.mem_lift, ← State.term_smul (by positivity),
    iP.smul_add_smul iC sub u0 d0, sup_inf_assoc_of_le _ sub, inf_comm, ← State.one_smul (Y := C), iC.smul_inf c1, State.smul_sup,
    State.one_smul, State.smul_smul (by positivity)]
  · congr 3
    rcases (add_nonneg u0 d0).eq_or_lt with z | pos
    · rw [← z]; linarith
    · field_simp; ring
  refine fun x => Noise.mem_lift.trans (and_congr_right fun mem => ?_)
  replace mem := Noise.hat_mono le mem
  rw [mQ.mark_inf mC, FinModel.Noise.mem_inf]
  refine and_congr ?_ ?_
  · obtain ⟨N, a, b⟩ := (V.map (.id A - m.pole p)).exists_embeds
    replace b := b N a dvd_rfl
    have k (y) (my : y ∈ V) : (W.generic I).ev π y ∈ P ↔
        (W.generic I).ev (fun i => (A.red N i).comp ((Hom.id A - m.pole p).out i)) y ∈ (⊥ : (W.generic I).State (A.mod N)) := by
      rw [hP y my, State.mem_bot, ← ev_app]
      exact ⟨fun e => by simp [e], fun e => (sub_eq_zero.1 (by simpa using b.faithful _ (Noise.app_mem_map _ my) e)).symm⟩
    rw [show x - m.pole p x = (Hom.id A - m.pole p) x by simp, b.mem_O (Noise.map_hat_le le_rfl (Noise.app_mem_map _ mem)),
      min_eq_left c1, BoxModel.ev_app, ← bot_sup_eq (α := (W.generic I).State (A.mod N)) (_ • 1)]
    exact ⟨hV.transfer_sup mP iP State.isMark_bot c1 (fun y my => (k y my).1) mem,
      hV.transfer_sup State.isMark_bot State.isSelfPairedNoise_bot mP c1 (fun y my => (k y my).2) mem⟩
  · simp only [← ev_red_eq_zero (m.modulus_ne_zero p), ev_app] at hC
    rw [← BoxModel.ev_red_eq_zero (m.modulus_ne_zero p), BoxModel.ev_app]
    rw [← FinModel.Noise.mem_bot, ← State.mark_bot]
    exact ⟨hV.transfer mC State.isMark_bot (fun y my k => State.mem_bot.2 ((hC y my).1 k)) mem,
      hV.transfer State.isMark_bot mC (fun y my k => (hC y my).2 (State.mem_bot.1 k)) mem⟩

end Ground
end FiniteCoverTheory.DivisibilityMarkings
