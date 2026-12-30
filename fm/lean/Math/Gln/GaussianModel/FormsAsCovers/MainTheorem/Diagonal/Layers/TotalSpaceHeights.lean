import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.RelationReduction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.Fraction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.FrameChange
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.Square.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.SharpLaw.ApproximateCombination

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Layers

open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.Diagonal FormsAsCovers.Blur.Diagonal.Square
open QuaternionForms hiding red ulim len
open Grand.Variety (late emb Consts Serves ev od map_ev map_oddEmbedding)
open Submodule (subset_span)
open scoped Grand.Volume

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {S : Square L n} {W : Measured S} {I : Type*} {l : Filter I} {ε H : ℝ}

local notation "𝔽" => Op (Sht (matrices L) n)
local notation "Δ" => UltraPower.diag late

theorem Low.of_dvd {P : Blur.Diagonal.Pair L n} {A θ y} {ι : Type} [Fintype ι] {f : ι → P.F} (m : ∀ j, f j ∈ Layers.plain P) (d : ∀ j, y ∣ f j) : Low P A θ ‖y‖ (.range f) := by
  classical
  obtain _ | ne := isEmpty_or_nonempty ι
  · exact (Low.of_norm (zero_mem _) (by simp)).mono le_rfl le_rfl (Set.range_subset_iff.2 isEmptyElim)
  obtain ⟨U, -, h, -⟩ := Hall.exists_units (R := 𝔽) (ι := ι) Set.countable_empty
  obtain ⟨E, h, k⟩ : ∃ E : ι → ι → P.F, Hall.IsUnits E ∧ ∀ i j, od (E i j) ∈ Layers.plain P := ⟨_, h.map (P.y.toRingHom.comp P.fixed), fun _ _ => copy_plain _ (y_plain _)⟩
  have one (i) : Low P A θ (‖y‖ / Fintype.card ι) {∑ j, ev (f j) * od (E i j)} := .of_norm (sum_mem fun j _ => mul_mem (copy_plain _ (m j)) (k i j)) <| by
    obtain ⟨c, e⟩ : ev y * od (E i i) ∣ ∑ j, ev (f j) * od (E i j) := Finset.dvd_sum fun j _ => (d j).elim fun c e => ⟨ev c * od (E i j), by simp [-map_mul, halves_mul, h.mul, e]⟩
    grw [e, rank_mul_le_left, (Variety.evenEmbedding_apart_oddEmbedding ..).rank_mul]; simp [rank_units h, div_eq_mul_inv]
  obtain ⟨γ, e⟩ := Variety.exists_move_on TestsBoundedBy.even (Set.countable_range f)
  refine (((Low.iUnion .univ one).span (T' := .range (ev <| f ·)) (Set.range_subset_iff.2 fun j => ?_)).moved (γ⁻¹ : 𝔖)).mono le_rfl (by simp [mul_div_cancel₀])
    (Set.range_subset_iff.2 fun j => ⟨_, ⟨j, rfl⟩, (move_perm ..).trans (inv_smul_eq_iff.2 (e _ ⟨j, rfl⟩))⟩)
  rw [show ev (f j) = ∑ i, (∑ j, ev (f j) * od (E i j)) * od (E j i) by
    simp only [Finset.sum_mul, mul_assoc, ← map_mul od, h.mul]; simp [apply_ite od, -map_sum, ← Finset.mul_sum, ← map_sum od, h.sum]]
  exact sum_mem fun i _ => Submodule.smul_mem _ (⟨.op _, k j i⟩ : (Layers.plain P).op) (subset_span (Set.mem_iUnion₂.2 ⟨i, by simp, rfl⟩))

variable (𝓖) in
structure Widths where
  sec : ℝ → Set (ℕ → 𝔽)
  const {H : ℝ} (c : ℕ → Op 𝓖.factor.k.lin) : 0 ≤ H → (emb _ (Op 𝓖.factor.F) <| c ·) ∈ sec H
  mul {H H' : ℝ} {a b : ℕ → 𝔽} : a ∈ sec H → b ∈ sec H' → (fun i => ev (a i) * od (b i)) ∈ sec (H + H')
  copy (γ : 𝔖) {H : ℝ} {a : ℕ → 𝔽} : a ∈ sec H → γ • a ∈ sec H
  flow {t : ℚ} {H : ℝ} {a : ℕ → 𝔽} : 0 < t → a ∈ sec H → (OpHom.ofFEmb (Sht.flow _ n (Real.log t)) <| a ·) ∈ sec (t * H)

namespace Widths

variable (U : Widths 𝓖) {R : Type} [Ring R]

def sums (x y : 𝔽 → R) (H : ℝ) : AddSubgroup (ℕ → R) := .closure (Set.image2 (fun a b i => x (a i) * y (b i)) (U.sec H) (U.sec H))

variable (S) in
def tot (H : ℝ) : AddSubgroup S.R := (U.sums (S.y.comp (fixedHom S.toPair)) (S.x.comp (fixedHom S.toPair)) H).map (UltraPower.mk late).toAddMonoidHom

variable (S) in
abbrev product (a b : ℕ → 𝔽) : S.R := .mk late fun i => S.y.comp (fixedHom S.toPair) (a i) * S.x.comp (fixedHom S.toPair) (b i)

theorem one (p : 0 ≤ H) : 1 ∈ U.sec H := by simpa using! U.const 1 p

theorem product_mem {a b} (x : a ∈ U.sec H) (y : b ∈ U.sec H) : product S a b ∈ U.tot S H := ⟨_, AddSubgroup.subset_closure ⟨a, x, b, y, rfl⟩, rfl⟩

theorem tot_le {B : AddSubgroup S.R} (h : ∀ a ∈ U.sec H, ∀ b ∈ U.sec H, product S a b ∈ B) : U.tot S H ≤ B :=
  AddSubgroup.map_le_iff_le_comap.2 ((AddSubgroup.closure_le _).2 (Set.image2_subset_iff.2 h))

theorem flow_mem {t : ℚ} {φ f} (p : 0 < t) (l : S.Lifts φ (Sht.flow _ n (Real.log t)) (Sht.flow _ n (Real.log t))) (m : f ∈ U.tot S H) : UltraPower.map late φ f ∈ U.tot S (t * H) :=
  U.tot_le (B := (U.tot S _).comap (UltraPower.map late φ).toRingHom.toAddMonoidHom) (fun a x b y => Set.mem_of_eq_of_mem (x := UltraPower.map late φ (product S a b)) (s := U.tot S _) ((UltraPower.map_mk ..).trans
    (congrArg _ (funext fun _ => (map_mul ..).trans (congrArg₂ _ (lifts_fixed l _).1 (lifts_fixed l _).2)))) (U.product_mem (U.flow p x) (U.flow p y))) m

variable (W) in
def degrees : Degrees W.room.root where
  of H := U.tot S H ⊓ W.room.sec H
  one p := ⟨by simpa [product, ← Pi.one_def] using U.product_mem (S := S) (U.one p) (U.one p), W.room.sec.one p⟩
  mul {s t f g} x y := by
    refine ⟨U.tot_le (B := (U.tot S _).comap ((AddMonoidHom.mulRight (od g)).comp ev.toAddMonoidHom)) (fun a i b j => ?_) x.1, W.room.sec.mul x.2 y.2⟩
    refine U.tot_le (B := (U.tot S _).comap ((AddMonoidHom.mulLeft (ev (product S a b))).comp od.toAddMonoidHom)) (fun c k d l => ?_) y.1
    refine Set.mem_of_eq_of_mem (x := ev (product S a b) * od (product S c d)) ?_ (U.product_mem (U.mul i k) (U.mul j l))
    rw [Variety.ev_mk, Variety.oddEmbedding_mk, ← map_mul]
    exact congrArg _ (funext fun _ => by simp only [Pi.mul_apply, map_mul, map_ev, map_oddEmbedding]; exact (Variety.commute_evenEmbedding_oddEmbedding _ _).mul_mul_mul_comm ..)
  copy γ _ _ m := ⟨U.tot_le (B := (U.tot S _).comap (DistribSMul.toAddMonoidHom _ γ)) (fun a x b y => Set.mem_of_eq_of_mem (x := γ • product S a b) (y := product S (γ • a) (γ • b)) (s := U.tot S _) ((UltraPower.smul_mk ..).trans
    (congrArg _ (funext fun _ => by simp only [Pi.smul_apply, smul_mul', map_smul]))) (U.product_mem (U.copy γ x) (U.copy γ y))) m.1, W.room.sec.copy γ m.2⟩
  flow {k t f} ne := by
    have := W.dim
    obtain ⟨ψ, e, -, l⟩ := W.flows.inv ne
    have back : UltraPower.map late ψ (UltraPower.map late (S.root k) f) = f := OpHom.injective _ (Flows.HasFlows.cancel e _)
    refine Iff.and ⟨fun m => ?_, fun m => ?_⟩ (W.room.sec.flow ne)
    · exact Set.mem_of_eq_of_mem back.symm (U.flow_mem (t := k) (by positivity) (by rwa [Rat.cast_natCast]) m)
    · simpa [ne] using U.flow_mem (t := (k : ℚ)⁻¹) (by positivity) (by simpa using S.lifts_root ne) m

end Widths

namespace Heights

variable {T : Heights W} {f g σ τ : S.R} {H' ε' : ℝ}

variable (T) in
def Clears (H ε : ℝ) (σ f : S.R) : Prop := ∃ q ∈ T.tot H, ‖ev f * od σ - q‖ ≤ ε

theorem Clears.left (m : τ ∈ T.tot H') : T.Clears H ε σ f → T.Clears (H + H') ε (ev σ * od τ) f
  | ⟨q, k, l⟩ => let ⟨γ, e⟩ := Variety.exists_assoc
    ⟨_, T.tot.copy γ (T.tot.mul k m), le_of_eq_of_le (congrArg _ (by simp [smul_mul', smul_sub, e, sub_mul, mul_assoc]))
      ((rank_smul γ _).trans_le ((rank_mul_le_left _ (od τ)).trans ((Variety.norm_hom ev _).trans_le l)))⟩

theorem Clears.right (m : τ ∈ T.tot H') (h : T.Clears H ε σ f) : T.Clears (H' + H) ε (ev τ * od σ) f := by
  obtain ⟨q, k, l⟩ := h.left m
  obtain ⟨γ, a, b⟩ := Seeds.exists_standard (Set.finite_singleton (od τ)) (Set.finite_singleton (ev σ)) (by simpa using (Variety.evenEmbedding_apart_oddEmbedding σ τ).symm)
  obtain ⟨⟨u, x : od τ = _⟩, v, y : ev σ = _⟩ := And.intro (exists_move_eq TestsBoundedBy.odd τ) (exists_move_eq TestsBoundedBy.even σ)
  obtain ⟨w, e⟩ := Seeds.exists_halves (F := S.R) u⁻¹ v⁻¹
  obtain ⟨z, e'⟩ := Seeds.exists_halves (F := S.R) 1 (w * γ)
  refine ⟨_, add_comm H H' ▸ T.tot.copy z k, ?_⟩
  rw [← rank_smul z, smul_sub, smul_mul', (e' _).1, (e' _).2, one_smul, mul_smul, smul_mul', a _ rfl, b _ rfl, smul_mul', (e _).1, (e _).2, x, y] at l
  simpa [(Variety.commute_evenEmbedding_oddEmbedding τ σ).eq] using l

variable (T) in
def IsTight (f : S.R) : Prop := ∀ ε > 0, ∃ H, ∃ σ ∈ T.tot H, W.room.IsDen σ ∧ T.Clears H ε σ f

theorem exists_common {ι : Type} {f : ι → S.R} (h : ∀ j, T.IsTight (f j)) (p : 0 < ε) (s : Finset ι) : ∃ H, ∃ σ ∈ T.tot H, W.room.IsDen σ ∧ ∀ j ∈ s, T.Clears H ε σ (f j) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, 1, T.tot.one le_rfl, .one, by simp⟩
  | insert j s _ ih =>
    obtain ⟨⟨_, σ, m, d, a⟩, _, τ, k, e, b⟩ := And.intro (h j ε p) ih
    exact ⟨_, _, T.tot.mul m k, (d.copy _).mul (e.copy _), (Finset.forall_mem_insert ..).2 ⟨a.left k, fun j i => (b j i).right m⟩⟩

theorem IsTight.add (h : T.IsTight f) (k : T.IsTight g) : T.IsTight (f + g) := fun ε p => by
  obtain ⟨H, σ, m, d, all⟩ := exists_common (f := ![f, g]) (Fin.forall_fin_two.2 ⟨h, k⟩) (half_pos p) .univ
  obtain ⟨⟨_, a, x⟩, _, b, y⟩ := And.intro (all 0 (by simp)) (all 1 (by simp))
  exact ⟨H, σ, m, d, _, add_mem a b, by simpa [add_mul, add_sub_add_comm] using norm_add_le_of_le x y⟩

theorem eventually_closure [CountableInterFilter l] {T : I → Heights W} {s : Set S.F} {a} (m : a ∈ closure s) (h : ∀ a ∈ s, ∀ᶠ i in l, (T i).IsTight (Δ a)) :
    ∀ᶠ i in l, (T i).IsTight (Δ a) := by
  obtain ⟨b, k, lim⟩ := mem_closure_iff_seq_limit.1 m
  refine (eventually_countable_forall.2 fun j => h _ (k j)).mono fun i h ε p => ?_
  obtain ⟨j, near⟩ := (Metric.tendsto_nhds.1 lim _ (half_pos p)).exists
  obtain ⟨H, σ, m, d, q, k, l⟩ := h j _ (half_pos p)
  refine ⟨H, σ, m, d, q, k, ?_⟩
  grw [norm_sub_le_norm_sub_add_norm_sub _ (ev (Δ (b j)) * od σ), l, ← sub_mul, rank_mul_le_left, ← map_sub, ← map_sub, Variety.norm_hom, OpHom.rank_map, ← dist_eq_norm', near, add_halves]

end Heights

variable {K : Type} [OpField K] [Consts K S.F]

open Widths in
theorem exists_heights [CountableInterFilter l] (facts : Skoda.Facts S 𝓖 K) (same : (S.y.comp (fixedHom S.toPair)).SameConstants) {Q} (q : IsPolytope Q) (z : 0 ≤ Q)
    (big : 0 < Volume.vol 𝓖.numbers Q) (dense : ∀ a ∈ plain S.toPair, a ∈ closure (AddSubmonoid.closure {S.y (S.fixed a) * S.x (S.fixed b) | (a) (b)} : Set S.F)) (U : I → Widths 𝓖)
    (sec : ∀ t > (0 : ℚ), ∀ c, (𝓖.isUnits.monos 𝓖.stable).Below (Volume.single c) (Toric.points ((t : ℝ) • Q)) →
      S.Θ t * UltraPower.mk late (S.fixed ∘ c) ∈ S.sec₁ t ∧ ∀ᶠ i in l, ∀ᶠ H in atTop, c ∈ (U i).sec H) :
    ∃ T : I → Heights W, Heights.Ratios l T ∧ ∀ i H, (T i).tot H ≤ (U i).tot S H := by
  have left (a) : product S a 1 = S.fst (.mk late (S.fixed ∘ a)) :=
    (congrArg (UltraPower.mk late) (funext fun _ => by simp; rfl)).trans (UltraPower.map_mk S.y (S.fixed ∘ a)).symm
  have both (a b) : product S a b = S.fst (.mk late (S.fixed ∘ a)) * S.snd (.mk late (S.fixed ∘ b)) :=
    (map_mul (UltraPower.mk late) (S.y <| S.fixed <| a ·) _).trans (congrArg₂ (· * ·) (UltraPower.map_mk S.y (S.fixed ∘ a)) (UltraPower.map_mk S.x (S.fixed ∘ b))).symm
  have complete (i) (f : S.R) : ∃ c ∈ (U i).degrees W 0, ‖c‖ ≤ 1 - ‖f‖ ∧ IsUnit (f + c) := by
    let _ : Consts (Op 𝓖.factor.k.lin) S.F := ⟨(S.y.comp (fixedHom S.toPair)).comp (emb _ (Op 𝓖.factor.F))⟩
    have : Serves (Op 𝓖.factor.k.lin) S.F := ⟨same.comp (φ := emb _ (Op 𝓖.factor.F)) Serves.out⟩
    obtain ⟨c, small, unit⟩ := (UltraPower.mk_surjective late).exists.1 (Variety.exists_isUnit_add (K := UltraPower (Op 𝓖.factor.k.lin) late) f)
    have e : product S (emb _ (Op 𝓖.factor.F) <| c ·) 1 = emb _ S.R (UltraPower.mk late c) := (left _).trans ((UltraPower.map_mk ..).trans (Variety.emb_mk c).symm)
    refine ⟨_, ⟨(U i).product_mem ((U i).const c le_rfl) ((U i).one le_rfl), ?_⟩, by rw [e, OpHom.rank_map]; exact ⟨small, unit⟩⟩
    choose a k using fun i => (facts.fixed_const (a := emb _ (Op 𝓖.factor.F) (c i)) ((Grand.Volume.const_iff 𝓖.factor.k).2 ⟨_, rfl⟩)).1
    exact W.subset_sec (D := 0) le_rfl ((mem_affine W.roots).2 (Set.mem_of_eq_of_mem
      (twist_zero.trans ((left _).trans ((UltraPower.map_mk ..).trans (congrArg _ (funext k).symm)))) (facts.const_mem a)))
  let T (i) : Heights W := ⟨(U i).degrees W, fun H => ⟨H, inf_le_right⟩, complete i, fun m =>
    let ⟨a, e⟩ := (U i).tot_le (B := ((UltraPower.mk late).comp ((plain S.toPair).subtype.compLeft ℕ)).range.toAddSubgroup)
      (fun a _ b _ => ⟨fun m => ⟨_, mul_mem (y_plain (a m)) (x_plain (b m))⟩, rfl⟩) m.1
    ⟨_, (a · |>.2), e⟩⟩
  have theta {t c} (m : S.Θ t * c ∈ S.sec₁ t) : ∀ᶠ H in atTop, S.fst c ∈ W.room.sec H ∧ S.snd c ∈ W.room.sec 0 := by
    have := And.intro (W.fst_mem m) (W.snd_mem m)
    rw [← mul_assoc, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, one_mul] at this
    exact (eventually_ge_atTop t).mono fun _ l => this.imp_left (W.room.sec.mono l ·)
  have simple (a b : 𝔽) : ∀ᶠ i in l, (T i).IsTight (Δ (S.y (S.fixed a) * S.x (S.fixed b))) := by
    choose t pos σ β bσ bβ unit near using fun k : ℕ => exists_fraction 𝓖.isUnits 𝓖.stable q z big (Nat.one_div_pos_of_nat (n := k))
    have all (a) := eventually_countable_forall.2 fun k => (sec _ (pos k a) _ (bσ k a)).2.and (sec _ (pos k a) _ (bβ k a)).2
    filter_upwards [all a, all b] with i x y ε p
    obtain ⟨k, small⟩ := exists_nat_one_div_lt (half_pos p)
    let Good (H) (c : ℕ → 𝔽) := c ∈ (U i).sec H ∧ S.fst (.mk late (S.fixed ∘ c)) ∈ W.room.sec H ∧ S.snd (.mk late (S.fixed ∘ c)) ∈ W.room.sec 0
    have copy {H c} (γ : 𝔖) (h : Good H c) : Good H (γ • c) := by
      have : UltraPower.mk late (S.fixed ∘ (γ • c)) = γ • .mk late (S.fixed ∘ c) := .trans (congrArg _ (funext fun _ => map_smul (fixedHom S.toPair) γ _)) (UltraPower.smul_mk ..).symm
      simp only [Good, this, map_smul]; exact ⟨(U i).copy γ h.1, W.room.sec.copy γ h.2.1, W.room.sec.copy γ h.2.2⟩
    have mem {H c d} (x : Good H c) (y : Good H d) : product S c d ∈ (T i).tot H := ⟨(U i).product_mem x.1 y.1, both c d ▸ add_zero H ▸ W.room.mul_sec x.2.1 y.2.2⟩
    have one {a} (J) (h : (∀ᶠ H in atTop, σ k a ∈ (U i).sec H) ∧ ∀ᶠ H in atTop, β k a ∈ (U i).sec H) : ∀ᶠ H in atTop, Good H (moveHom J <| σ k a ·) ∧
        ∃ c, Good H c ∧ ∀ᶠ m in late, ‖ev a * od (moveHom J (σ k a m)) - c m‖ ≤ ε / 2 := by
      obtain ⟨γ, e⟩ := Variety.exists_move_on J (Set.countable_range (σ k a))
      replace e (m) : moveHom J (σ k a m) = _ := e _ ⟨m, rfl⟩
      obtain ⟨g, half⟩ := Seeds.exists_halves (F := 𝔽) 1 γ
      filter_upwards [h.1.and (theta (sec _ (pos k a) _ (bσ k a)).1), h.2.and (theta (sec _ (pos k a) _ (bβ k a)).1)] with H x y
      refine ⟨funext e ▸ copy γ x, _, copy g y, (near k a).mono fun m l => ?_⟩
      simpa only [smul_sub, smul_mul', half, one_smul, e, Pi.smul_apply] using (rank_smul g _).trans_le (l.trans small.le)
    obtain ⟨H, ⟨x, c, mc, nc⟩, y, d, md, nd⟩ := ((one TestsBoundedBy.even (x k)).and (one TestsBoundedBy.odd (y k))).exists
    have inv (a J) := (((unit k a).map ((S.fixed.comp (moveHom J)).compLeft ℕ)).map (UltraPower.mk late)).exists_left_inv
    obtain ⟨⟨u, eu⟩, v, ev'⟩ := And.intro (inv a TestsBoundedBy.even) (inv b TestsBoundedBy.odd)
    refine ⟨H, _, mem x y, W.isDen (mem x y).2 (mul_mem (Pair.snd_mem v) (Pair.fst_mem u)) ?_, _, mem mc md, ?_⟩
    · rw [both, mul_assoc, ← mul_assoc (S.fst u)]; erw [map_mul_eq_one S.fst eu, one_mul, map_mul_eq_one S.snd ev']
    rw [← map_ev, Variety.oddEmbedding_mk, show Δ _ = UltraPower.mk late fun _ => _ from rfl, ← map_mul, ← map_sub]
    refine le_of_tendsto (UltraPower.tendsto_rank late _) ((nc.and nd).mono fun m l => ?_)
    change ‖ev (S.y.comp (fixedHom S.toPair) a * S.x.comp (fixedHom S.toPair) b) * od (S.y.comp (fixedHom S.toPair) (ev _) * S.x.comp (fixedHom S.toPair) (od _)) -
      S.y.comp (fixedHom S.toPair) _ * S.x.comp (fixedHom S.toPair) _‖ ≤ ε
    generalize S.y.comp (fixedHom S.toPair) = X, S.x.comp (fixedHom S.toPair) = Y
    refine le_of_eq_of_le (congrArg _ ?_) (add_halves ε ▸ norm_add_le_of_le ((rank_mul_le_left _ (Y (ev b * od (od (σ k b m))))).trans
      ((X.rank_map (ev a * od (ev _) - _)).trans_le l.1)) ((rank_mul_le_right (X (c m)) _).trans ((Y.rank_map (ev b * od (od _) - _)).trans_le l.2)))
    simp only [map_sub, map_mul, map_ev, map_oddEmbedding, sub_mul, mul_sub, sub_add_sub_cancel, (Variety.commute_evenEmbedding_oddEmbedding (Y b) _).mul_mul_mul_comm]
  have all {a} (m : a ∈ plain S.toPair) := Heights.eventually_closure (l := l) (T := T) (dense a m) fun _ => AddSubmonoid.closure_induction
    (by rintro _ ⟨a, b, rfl⟩; exact simple a b) (by simpa using simple 0 0) fun _ _ _ _ x y => (x.and y).mono fun _ h => by rw [map_add]; exact h.1.add h.2
  refine ⟨T, fun ι _ f m => (eventually_all.2 (all <| m ·)).mono fun i h ε p => ?_, fun _ _ => inf_le_left⟩
  obtain ⟨H, σ, k, den, h⟩ := Heights.exists_common h p .univ
  obtain ⟨γ, e⟩ := Variety.exists_move_on TestsBoundedBy.even (Set.countable_range (Δ <| f ·))
  refine ⟨H, γ⁻¹ • od σ, (T i).tot.copy _ ((T i).tot.moved _ k), (den.copy _).copy _, fun j => ?_⟩
  obtain ⟨q, k, l⟩ := h j (by simp)
  rw [← inv_smul_eq_iff.2 (e _ ⟨j, rfl⟩ : ev (Δ (f j)) = γ • Δ (f j))]
  exact ⟨(Variety.evenEmbedding_apart_oddEmbedding ..).smul _, _, (T i).tot.copy γ⁻¹ k, by rwa [← smul_mul', ← smul_sub, rank_smul]⟩

end FormsAsCovers.Summit.Diagonal.Layers
