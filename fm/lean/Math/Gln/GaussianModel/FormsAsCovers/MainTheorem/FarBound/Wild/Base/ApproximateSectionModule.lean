import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Denominators
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.SectionLimits

noncomputable section

namespace FormsAsCovers.Summit.Far.Wild.Base

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over
open Submodule (span)
open scoped ENNReal

local notation "I" => ℕ × ℕ × ℕ

def productUltrafilter : Ultrafilter (I × I) := tripleUltrafilter.bind fun q => tripleUltrafilter.map (q, ·)

theorem eventually_sixfoldUltrafilter {p : I × I → Prop} : (∀ᶠ j in productUltrafilter, p j) ↔ ∀ᶠ q in tripleUltrafilter, ∀ᶠ r in tripleUltrafilter, p (q, r) := .rfl

theorem tendsto_inner : Tendsto Prod.snd (productUltrafilter : Filter (I × I)) tripleUltrafilter := fun _ m => eventually_sixfoldUltrafilter.2 (.of_forall fun _ => m)

instance : Unbounded (productUltrafilter : Filter (I × I)) := ⟨_, (tendsto_stage.comp tendsto_inner).mono_right Nat.hyperfilter_le_atTop⟩

theorem eventually_norm_lt {F : Type} [OpField F] {a : ℕ × ℕ → F} {ε} (l : ‖mk₂ a‖ < ε) : ∀ᶠ r : I in tripleUltrafilter, ‖a (r.1, r.2.1)‖ < ε :=
  eventually_threefoldUltrafilter.2 (((tendsto_mk₂ a).eventually_lt_const l |> eventually_pair_iff_eventually_eventually.1).mono fun _ l => eventually_pair_iff_eventually_eventually.2 (l.mono fun _ l => .of_forall fun _ => l))

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} (Y : X.Over) {D U V : P → ℝ} {Q R : ∀ n, Val (X.E n) → ℝ}

theorem exists_terms : ∃ f : Y.flat.Fn →+* UltraPower Y.F productUltrafilter, ∀ a : I → ℕ × ℕ → Y.F, f (mk₃ fun q => mk₂ (a q)) = .mk productUltrafilter fun j => a j.1 (j.2.1, j.2.2.1) := by
  let π : (I → ℕ × ℕ → Y.F) →+* Y.flat.Fn := mk₃.comp (mk₂.compLeft I)
  let g : (I → ℕ × ℕ → Y.F) →+* I × I → Y.F := .mk' ⟨⟨fun a j => a j.1 (j.2.1, j.2.2.1), rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl
  refine ⟨π.liftOfSurjective (mk₃_surjective.comp mk₂_surjective.comp_left) ⟨(UltraPower.mk productUltrafilter).comp g, fun a e => ?_⟩, fun a => π.liftOfRightInverse_comp_apply _ _ _ a⟩
  refine ((UltraPower.mk_eq_mk productUltrafilter).2 (tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (norm_nonneg _), fun ε p => ?_⟩)).trans (map_zero _)
  exact eventually_sixfoldUltrafilter.2 (((mk₃_eq_iff.1 (e.trans mk₃.map_zero.symm)).eventually_lt_const p).mono fun q l => by
    simpa using! eventually_norm_lt (a := a q) (by simpa using l))

def terms : Y.flat.Fn →+* UltraPower Y.F productUltrafilter := (exists_terms Y).choose

theorem terms_mk (a : I → ℕ × ℕ → Y.F) : terms Y (mk₃ fun q => mk₂ (a q)) = .mk productUltrafilter fun j => a j.1 (j.2.1, j.2.2.1) := (exists_terms Y).choose_spec a

def κ (r : I) : ℕ := ((X.chart r.1).map Y.change).κ r.2.2

def pad (Q : ∀ n, Val (X.E n) → ℝ) (r : I) : Set Y.F := (Y.variety r.1).pad (Q r.1) r.2.2

theorem κ_pos (r) : 0 < κ Y r := ((X.chart r.1).map Y.change).κ_pos _

theorem finite_pad (Q r) : (pad Y Q r).Finite := (Y.variety _).finite_pad ..

abbrev Coeff : Type := (UltraPower Y.K productUltrafilter)ᵐᵒᵖ

abbrev SectionAmbientModule : Type := Ambient Y.K Y.F productUltrafilter (κ Y ·.2)

def act : Y.flat.Fn →+* Module.End (Coeff Y) (SectionAmbientModule Y) := (Module.toModuleEnd _ _).comp (ev.comp (terms Y))

abbrev vec : (I × I → Y.F) →+ SectionAmbientModule Y := Ambient.mk ..

theorem act_mk (a : I → ℕ × ℕ → Y.F) (z) : act Y (mk₃ fun q => mk₂ (a q)) (vec Y z) = vec Y fun j => ev (ev (a j.1 (j.2.1, j.2.2.1))) * z j :=
  (congrArg (· • vec Y z) ((congrArg ev (terms_mk Y a)).trans (ev_mk _))).trans (Ambient.mk_smul ..)

def pads (Q : ∀ n, Val (X.E n) → ℝ) : Submodule (Coeff Y) (SectionAmbientModule Y) := Ambient.of _ _ _ (od '' pad Y Q ·.2)

def row (D : P → ℝ) : Submodule (Coeff Y) (SectionAmbientModule Y) := ⨆ Q, ⨆ _ : X.Near D Q, pads Y Q

theorem isStable (h : X.Near U Q) : IsStable Y.K tripleUltrafilter (κ Y) (pad Y Q) (X.vol U) := fun Λ p => tendsto_nhds.2 fun _ o m =>
  eventually_threefoldUltrafilter.2 (((tendsto_const_nhds.min (h.tendsto.div_const Λ)).eventually (o.eventually_mem m)).mono fun n m =>
    tendsto_snd_pairFilter.eventually ((((X.chart n).map Y.change).even _ (h.2 n) Λ p).eventually (o.mem_nhds ((X.chart n).vol_map Y.change _ ▸ m))))

theorem Rk_pads (h : X.Near U Q) : Rk (pads Y Q) ⊥ = .ofReal (X.vol U) :=
  IsStable.Rk_of (fun Λ p => ((isStable Y h Λ p).comp tendsto_inner).congr fun j => by
    rw [Function.comp_apply, ← excess_image_oddEmbedding (finite_pad Y Q j.2) Set.finite_empty, Set.image_empty]) (κ_pos Y ·.2) fun _ => (finite_pad ..).image _

theorem pads_le (h : X.Near U Q) (k : X.Near V R) (l : U ≤ V) : pads Y Q ≤ pads Y R := by
  have mono {Q R} (l : Q ≤ R) : pads Y Q ≤ pads Y R := Ambient.lim_mono fun q => Submodule.span_mono (Set.image_mono (Set.image_mono ((Y.variety _).pad_mono (l _))))
  have s : Saturated (pads Y R) := Ambient.saturated_lim _
  exact (mono le_sup_left).trans (s.eq_of_le (mono le_sup_right) bot_le
    (by rw [Rk_pads Y (h.sup k), Rk_pads Y k, sup_of_le_right l]) (by simp [Rk_pads Y k])).ge

theorem row_eq (h : X.Near U Q) : row Y U = pads Y Q := le_antisymm (iSup₂_le fun _ k => pads_le Y k h le_rfl) (le_biSup (pads Y) (s := {Q | X.Near U Q}) h)

theorem Rk_row (c : IsConvex D) : Rk (row Y D) ⊥ = .ofReal (X.vol D) := let ⟨_, h⟩ := X.exists_near c; row_eq Y h ▸ Rk_pads Y h

theorem saturated_row (c : IsConvex D) : Saturated (row Y D) := let ⟨_, h⟩ := X.exists_near c; row_eq Y h ▸ Ambient.saturated_lim _

theorem row_mono (c : IsConvex V) (l : U ≤ V) : row Y U ≤ row Y V := let ⟨_, h⟩ := X.exists_near c; iSup₂_le fun _ k => row_eq Y h ▸ pads_le Y k h l

theorem eventually_absorbs {K F E : Type} [OpField K] [OpField F] [Consts K F] [HasPoints K F] [AddCommGroup E] [Module ℚ E] (A : Chart K F E d) {N V} (n : IsPolytope N)
    (v : IsPolytope V) {a : ℕ → F} {ε} (p : 0 < ε) (l : Rk ((A.variety.Γ N).map (A.variety.act (.mk late a))) (A.variety.Γ V) ≤ .ofReal ε) :
    ∀ᶠ q : ℕ × ℕ in iteratedPairUltrafilter, excess K (A.κ q.2) (tens {a q.1} (A.variety.pad N q.2)) (od '' A.variety.pad V q.2) ≤ ε + ε := by
  refine (Ambient.dimLe_of_Rk (K := K) (U := iteratedPairUltrafilter) (A := fun q => tens {a q.1} (A.variety.pad N q.2)) (c := A.variety.vol N) (fun q => A.κ_pos q.2)
    (fun _ => finite_tens (Set.finite_singleton _) (A.variety.finite_pad ..)) (fun q => (A.variety.finite_pad V q.2).image od) (fun Λ p ε q => ?_) p.le
    (le_trans ?_ l) 1 one_pos ε p).mono fun _ h => by simpa using h
  · filter_upwards [tendsto_snd_pairFilter.eventually ((A.even N n).dimLe Λ p ε q)] with q h
    refine le_trans (mul_le_mul_of_nonneg_left ?_ p.le) h
    rw [← excess_image_oddEmbedding (A.variety.finite_pad N q.2) Set.finite_empty]
    simpa [tens] using excess_lmul (K := K) (ev (a q.1)) (od '' A.variety.pad N q.2) ∅
  refine Rk.mono ?_ (A.Γ_eq v).le
  exact (A.variety.map_space a N).ge.trans (Submodule.map_mono (A.variety.space_le_Γ N))

theorem act_mem {s v} (c : IsConvex D) (u : IsConvex U) (m : s ∈ Y.wideSec D) (k : v ∈ row Y U) : act Y s v ∈ row Y (D + U) := by
  obtain ⟨⟨Q, q⟩, R, r⟩ := And.intro (X.exists_near u) (X.exists_near (Divisors.add_mem c u))
  obtain ⟨a, rfl, t⟩ := (mem_wideSec c).1 m
  obtain ⟨b, lim⟩ := Free.exists_tendsto (l := (tripleUltrafilter : Filter I)) (ℓ := 𝓝 0)
    (fun q (b : ℕ × ℕ → Y.F) => max (.ofReal ‖a q - mk₂ b‖) (Free.defect Y (fun n => .mk late fun i => b (n, i)) U (D + U))) fun W m => by
      obtain ⟨δ, p, sub⟩ := ENNReal.nhds_zero_basis.mem_iff.1 m
      obtain ⟨ε, -, p, lt⟩ := ENNReal.lt_iff_exists_real_btwn.1 p
      filter_upwards [(tendsto_nearby c).1 t U u ε (ENNReal.ofReal_pos.1 p)] with i ⟨s, x, y⟩
      obtain ⟨b, rfl⟩ := (UltraPower.mk_surjective late).comp_left s
      exact ⟨b.uncurry, sub ((max_le (ENNReal.ofReal_le_ofReal x) y).trans_lt lt)⟩
  have small {ε : ℝ} (p : 0 < ε) := lim.eventually_lt_const (ENNReal.ofReal_pos.2 p)
  have e : mk₃ a = mk₃ fun q => mk₂ (b q) := mk₃_eq_iff.2 <| tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (norm_nonneg _),
    fun _ p => (small p).mono fun _ l => (ENNReal.ofReal_lt_ofReal_iff p).1 (max_lt_iff.1 l).1⟩
  obtain ⟨z, mem, rfl⟩ := (row_eq Y q).le k
  rw [row_eq Y r, e, act_mk]
  refine Ambient.of_le_of (A := fun j : I × I => tens {b j.1 (j.2.1, j.2.2.1)} (pad Y Q j.2)) (fun ε p => eventually_sixfoldUltrafilter.2 ?_) (Ambient.mk_mem fun j => ?_)
  · filter_upwards [small (half_pos p)] with i l
    have t := Free.tendsto_defect (Y := Y) q r (fun n => .mk late fun k => b i (n, k)) 1
    simp only [Pi.one_apply, map_one, Module.End.one_eq_id, Submodule.map_id] at t
    refine eventually_threefoldUltrafilter.2 ((t.eventually_lt_const (max_lt_iff.1 l).2).mono fun n l => ?_)
    have := eventually_absorbs ((X.chart n).map Y.change) (a := fun k => b i (n, k)) (q.2 n) (r.2 n) (half_pos p) 
      (le_trans (Rk.anti_right (Submodule.map_le_iff_le_comap.2 fun v m => Submodule.mem_comap.2 (by convert m; exact one_smul ..))) l.le)
    rw [add_halves] at this; exact this
  refine (Submodule.map_span_le (lmul Y.K _) _ _).2 ?_ ⟨_, mem j, rfl⟩
  rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨_, mem_tens.2 ⟨_, rfl, x, m, rfl⟩, map_mul ..⟩

theorem of_union {K F J : Type} [OpField K] [OpField F] [Consts K F] [Countable J] (𝒰 : Ultrafilter J) (κ) (A B : J → Set F) :
    Ambient.of K 𝒰 κ A ⊔ Ambient.of K 𝒰 κ B = Ambient.of K 𝒰 κ fun j => A j ∪ B j := by simp only [Ambient.of, Set.image_union, Submodule.span_union, Ambient.lim_sup]

theorem eventually_splits {K F E : Type} [OpField K] [OpField F] [Consts K F] [HasPoints K F] [AddCommGroup E] [Module ℚ E] (A : Chart K F E d) {N U V} (n : IsPolytope N)
    (u : IsPolytope U) (v : IsPolytope V) (l : A.variety.Γ N ≤ A.variety.Γ U ⊔ A.variety.Γ V) {ε} (p : 0 < ε) :
    ∀ᶠ q : ℕ × ℕ in iteratedPairUltrafilter, excess K (A.κ q.2) (od '' A.variety.pad N q.2) (od '' A.variety.pad U q.2 ∪ od '' A.variety.pad V q.2) ≤ ε := by
  have fin (D) (q : ℕ × ℕ) := (A.variety.finite_pad D q.2).image od
  rw [A.Γ_eq n, A.Γ_eq u, A.Γ_eq v] at l
  refine (Ambient.dimLe_of_Rk (K := K) (U := iteratedPairUltrafilter) (c := A.variety.vol N) (fun q => A.κ_pos q.2) (fin N) (fun q => (fin U q).union (fin V q)) (fun Λ p ε q => ?_) le_rfl
    ((Rk.eq_zero (by rw [← of_union]; exact l)).trans_le bot_le) 1 one_pos ε p).mono fun _ h => by simpa using h
  filter_upwards [tendsto_snd_pairFilter.eventually ((A.even N n).dimLe Λ p ε q)] with q h
  rwa [← excess_image_oddEmbedding (A.variety.finite_pad N q.2) Set.finite_empty, Set.image_empty] at h

theorem row_skoda (c : IsConvex D) (u : IsConvex U) (v : IsConvex V) : row Y (D + (d + 1) • (U ⊔ V)) ≤ row Y (U + (D + d • (U ⊔ V))) ⊔ row Y (V + (D + d • (U ⊔ V))) := by
  obtain ⟨⟨N, c⟩, ⟨Q, u⟩, R, v⟩ := And.intro (X.exists_near c) (And.intro (X.exists_near u) (X.exists_near v))
  have k (n : ℕ) : X.Near (D + n • (U ⊔ V)) (N + n • (Q ⊔ R)) := c.add (n.rec (by simpa using .zero) fun n i => by simpa only [succ_nsmul] using i.add (u.sup v))
  rw [row_eq Y (k _), row_eq Y (u.add (k d)), row_eq Y (v.add (k d)), pads, pads, pads, of_union]
  exact Ambient.of_le_of fun ε p => eventually_sixfoldUltrafilter.2 <| .of_forall fun _ => eventually_threefoldUltrafilter.2 <| .of_forall fun n =>
    (eventually_splits ((X.chart n).map Y.change) ((k (d + 1)).2 n) ((u.add (k d)).2 n) ((v.add (k d)).2 n) (Tests.Sec.skoda _ (u.2 n) (v.2 n) (c.2 n)) p :)

attribute [irreducible] act row

end FormsAsCovers.Summit.Far.Wild.Base
