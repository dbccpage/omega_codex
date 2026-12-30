import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.ApproximateSectionModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.SampleRank

noncomputable section

namespace FormsAsCovers.Summit.Far.Wild.Base

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over
open Submodule (span)

local notation "I" => ℕ × ℕ × ℕ

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} (Y : X.Over) {D U V : P → ℝ} {Q : ∀ n, Val (X.E n) → ℝ}

abbrev Fn : Type := UltraPower Y.F tripleUltrafilter

abbrev ConstantUltraPower : Type := UltraPower Y.K tripleUltrafilter

theorem exists_low : ∃ f : Fn Y →+* Y.flat.Fn, ∀ a : I → Y.F, f (.mk tripleUltrafilter a) = mk₃ fun q => Y.embed (a q) :=
  ⟨(UltraPower.mk tripleUltrafilter).liftOfSurjective (UltraPower.mk_surjective _) ⟨mk₃.comp (Y.embed.toRingHom.compLeft I), fun a e =>
    (mk₃_eq_iff.2 (by simpa using (UltraPower.mk_eq_mk tripleUltrafilter).1 (e.trans (map_zero (UltraPower.mk tripleUltrafilter)).symm))).trans mk₃.map_zero⟩,
    RingHom.liftOfRightInverse_comp_apply _ _ _ _⟩

def low : Fn Y →+* Y.flat.Fn := (exists_low Y).choose

theorem low_mk (a : I → Y.F) : low Y (.mk tripleUltrafilter a) = mk₃ fun q => Y.embed (a q) := (exists_low Y).choose_spec a

attribute [irreducible] low

theorem low_mem {a : I → Y.F} (c : IsConvex D) (h : ∀ q, Y.embed (a q) ∈ Y.secs D) : low Y (.mk tripleUltrafilter a) ∈ Y.wideSec D := by
  choose s m e using h
  exact (mem_wideSec c).2 ⟨_, (low_mk Y a).symm, (nearby_sec (.of_forall m)).congr e⟩

theorem embed_emb (c : Y.K) : Y.embed (emb _ _ c) = emb Y.C Y.Fn (UltraPower.diag late (UltraPower.diag late c)) :=
  ((emb_mk fun _ => UltraPower.diag late c).trans (congrArg (UltraPower.mk late) (funext fun _ => emb_mk fun _ => c))).symm

theorem low_emb (a : ConstantUltraPower Y) : low Y (emb _ _ a) ∈ Y.wideSec 0 := by
  obtain ⟨a, rfl⟩ := UltraPower.mk_surjective tripleUltrafilter a
  rw [emb_mk]; exact low_mem Y (Divisors.unit_mem (zero_mem _)) fun q => embed_emb Y _ ▸ emb_const_mem_sections _

def sec (D : P → ℝ) : Submodule (ConstantUltraPower Y)ᵐᵒᵖ (Fn Y) :=
  ⟨((Y.wideSec D).comap (low Y).toAddMonoidHom).toAddSubmonoid, fun c s m => show low Y (s * emb _ _ c.unop) ∈ Y.wideSec D by
    simpa using mul_mem_wideSec (s := low Y s) m (low_emb Y c.unop)⟩

variable {Y} {s t : Fn Y}

theorem mem_sec : s ∈ sec Y D ↔ low Y s ∈ Y.wideSec D := .rfl

theorem mk_mem_sec {a : I → Y.F} (c : IsConvex D) : .mk tripleUltrafilter a ∈ sec Y D ↔ Tendsto (Y.embed <| a ·) tripleUltrafilter (Y.nearby D) := by
  rw [mem_sec, low_mk, mem_wideSec c]; exact ⟨fun ⟨_, e, t⟩ => nearby_congr t (mk₃_eq_iff.1 e), fun t => ⟨_, rfl, t⟩⟩

theorem sec_mono (l : D ≤ U) : sec Y D ≤ sec Y U := fun _ m => wideSec_mono l m

theorem one_mem_sec (l : 0 ≤ D) : 1 ∈ sec Y D := by rw [mem_sec, map_one]; exact Y.wide.one l

theorem sec_mul (a : s ∈ sec Y D) (b : t ∈ sec Y U) : s * t ∈ sec Y (D + U) := by rw [mem_sec, map_mul]; exact mul_mem_wideSec a b

theorem emb_mem_sec (a : ConstantUltraPower Y) : emb _ _ a ∈ sec Y 0 := low_emb Y a

theorem sec_copy (g : 𝔖) (m : s ∈ sec Y D) : g • s ∈ sec Y D := by
  obtain ⟨_, ⟨θ, rfl⟩, -, e⟩ := Serves.out (K := ConstantUltraPower Y) g ∅ (fun _ => s) Set.countable_empty nofun
  have := sec_mul (sec_mul (emb_mem_sec θ.1) m) (emb_mem_sec θ⁻¹.1)
  rwa [show emb _ _ θ.1 * s = g • s * emb _ _ θ.1 from e 0, mul_assoc, ← map_mul, θ.mul_inv, map_one, mul_one, zero_add, add_zero] at this

theorem mem_of_sections {n Q} (q : IsPolytope Q) {a : I → Y.F} (t : Tendsto (fun i => ({a i} : Set Y.F)) tripleUltrafilter ((Y.variety n).sections Q)) :
    .mk tripleUltrafilter a ∈ sec Y (Q ∘ X.val n) := (mk_mem_sec (X.isConvex q)).2 fun _ m => (t.eventually (eventually_nearby q m)).mono fun _ h => h _ (Submodule.subset_span ⟨_, rfl, rfl⟩)

theorem eventually_pad (h : X.Near D Q) {W} (m : W ∈ Y.nearby D) : ∀ᶠ r in tripleUltrafilter, ∀ a ∈ span Y.Kᵐᵒᵖ (ev '' (od '' pad Y Q r)), Y.embed a ∈ W := by
  obtain ⟨δ, p, k⟩ := exists_mem_nearby h.1 m
  refine eventually_threefoldUltrafilter.2 ((h.lim δ p).mono fun n l => ?_)
  have := eventually_nearby (h.2 n) (k _ (X.isConvex (h.2 n)) fun p => sub_le_iff_le_add'.1 (le_of_abs_le (l p)))
  filter_upwards [tendsto_snd_pairFilter.eventually (((Y.variety n).tendsto_pad (Q n)).eventually (Free.eventually_copy this))] with q k a i
  obtain ⟨g, e⟩ := exists_move_on TestsBoundedBy.odd (finite_pad Y Q (n, q)).countable
  obtain ⟨g', e'⟩ := exists_move_on TestsBoundedBy.even ((finite_pad Y Q (n, q)).image od).countable
  refine k (g' * g) _ (Submodule.span_induction ?_ (by simp) (fun _ _ _ _ a b => map_add Y.embed .. ▸ add_mem a b) (fun c x _ m => ?_) i)
  · rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨x, m, (mul_smul ..).trans ((congrArg _ (e x m).symm).trans (e' _ ⟨x, m, rfl⟩).symm)⟩, rfl⟩
  change Y.embed (x * emb _ _ c.unop) ∈ _
  rw [map_mul, embed_emb]; exact Submodule.smul_mem _ (MulOpposite.op _) m

theorem exists_fullSupportLabelSampler {α β : Type} [Fintype α] [Fintype β] {z : α → I × I → Y.F} (null : ∀ i, vec Y (z i) = 0) {w : β → I × I → Y.F} {D Q : β → _}
    (near : ∀ i, X.Near (D i) (Q i)) (mem : ∀ i j, w i j ∈ span Y.Kᵐᵒᵖ (ev '' (od '' pad Y (Q i) j.2))) {u} (ne : vec Y u ≠ 0) :
    ∃ f : (I × I → Y.F) →+ Fn Y, (∀ (a : I → Y.F) z, f (fun j => ev (a j.1) * z j) = ev (.mk tripleUltrafilter a) * f z) ∧ (∀ i, f (z i) = 0) ∧ (∀ i, f (w i) ∈ sec Y (D i)) ∧ f u ≠ 0 := by
  obtain ⟨δ, p, large⟩ : ∃ δ > 0, ∀ᶠ j : I × I in productUltrafilter, δ ≤ size Y.K (κ Y j.2) (u j) := by
    contrapose! ne
    exact Ambient.mk_eq_zero.2 (tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (size_nonneg _), fun _ p => ne _ p⟩)
  let G := {g : (I → Y.F) →+ Y.F // ∀ s z, g (ev s * z ·) = ev s * g z}
  have : Nonempty G := ⟨0, by simp⟩
  obtain ⟨g, lim⟩ := Free.exists_tendsto (l := (tripleUltrafilter : Filter I)) (ℓ := (𝓝 0 ×ˢ .pi fun i => Y.nearby (D i)) ×ˢ 𝓟 (.Ici (δ / 2)))
    (fun q (g : G) => ((fun i => g.1 (z i ⟨q, ·⟩), fun i => Y.embed (g.1 (w i ⟨q, ·⟩))), ‖g.1 (u ⟨q, ·⟩)‖)) fun W m => by
      obtain ⟨A, a, B, b, sub⟩ := mem_prod_iff.1 (mem_prod_principal.1 m)
      obtain ⟨_, _, W, b, pi⟩ := Filter.mem_pi.1 b
      obtain ⟨η, pos, ball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 a
      obtain ⟨ε, p, le, half⟩ : ∃ ε > 0, ε ≤ η ∧ ε ≤ δ / 2 / (Fintype.card α + 1) := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
      filter_upwards [eventually_sixfoldUltrafilter.1 (large.and (eventually_all.2 fun i => (Ambient.mk_eq_zero.1 (null i)).eventually_lt_const p))] with q h
      obtain ⟨r, ⟨large, small⟩, k⟩ := (h.and (eventually_all.2 fun i => eventually_pad (near i) (b i))).exists
      let _ : Algebra ℚ Y.F := ((emb Y.K Y.F).toRingHom.comp (algebraMap ℚ Y.K)).toAlgebra' fun c x => by
        have n : IsUnit (c.den : Y.F) := by simpa using (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 c.den_nz)).map ((emb Y.K Y.F).toRingHom.comp (algebraMap ℚ Y.K))
        have e := congr((emb Y.K Y.F).toRingHom.comp (algebraMap ℚ Y.K) $c.den_mul_eq_num)
        rw [map_mul, map_natCast, map_intCast] at e
        rw [← n.mul_right_inj, (Nat.cast_commute _ x).left_comm, ← mul_assoc, e, Int.cast_comm]
      obtain ⟨a, c, small, big⟩ := exists_sample (t := .univ) (κ_pos Y r) p (fun i _ => small i) (u (q, r))
      have comm (s t : Y.F) : Commute (od t) (ev s) := (evenEmbedding_apart_oddEmbedding s t).commute.symm
      refine ⟨⟨.mk' (fun z => ∑ j, od (emb Y.K Y.F (a j)) * z r * emb Y.K Y.F (c j)) (by simp [mul_add, add_mul, Finset.sum_add_distrib]),
        by simp [Finset.mul_sum, mul_assoc, (comm _ _).left_comm]⟩, ?_⟩
      refine sub (a := (_, _)) ⟨ball ?_, pi fun i _ => ?_⟩ _ ?_
      · exact mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg pos.le).2 fun i => (small i (Finset.mem_univ i)).trans le)
      · refine k i (∑ j, od (emb Y.K Y.F (a j)) * w i (q, r) * emb Y.K Y.F (c j)) <| sum_mem fun j _ => Submodule.smul_mem _ (MulOpposite.op (c j)) ((Submodule.map_span_le (lmul Y.K _) _ _).2 ?_ ⟨_, mem i (q, r), rfl⟩)
        rintro _ ⟨x, m, rfl⟩
        convert Submodule.smul_mem _ (MulOpposite.op (od (a j))) (Submodule.subset_span (Set.mem_image_of_mem ev m))
        exact (comm ..).trans (congrArg _ (map_oddEmbedding ..).symm)
      rw [Finset.card_univ] at big
      exact le_trans (by linarith [(le_div_iff₀' (by positivity)).1 half]) (sub_le_iff_le_add.2 (large.trans big))
  refine ⟨.mk' (fun z => .mk tripleUltrafilter fun q => (g q).1 (z ⟨q, ·⟩)) fun a b => by rw [← map_add]; exact congrArg _ (funext fun q => (g q).1.map_add (a ⟨q, ·⟩) (b ⟨q, ·⟩)), fun a z => ?_, fun i => ?_,
    fun i => (mk_mem_sec (near i).1).2 (tendsto_pi.1 lim.fst.snd i), fun e => ?_⟩
  · simp only [AddMonoidHom.mk'_apply, (g _).2]
    exact (map_mul (UltraPower.mk tripleUltrafilter) (ev <| a ·) _).trans (congrArg (· * _) (ev_mk _).symm)
  · exact ((UltraPower.mk_eq_mk tripleUltrafilter).2 (by simpa using (tendsto_pi_nhds.1 lim.fst.fst i).norm)).trans (map_zero _)
  exact (half_pos p).not_ge (ge_of_tendsto ((UltraPower.mk_eq_mk tripleUltrafilter).1 (e.trans (map_zero (UltraPower.mk tripleUltrafilter)).symm)) (by simpa using lim.snd))

variable (Y) in
structure AreModels (𝓜 : Filter (SectionAmbientModule Y → Fn Y)) : Prop where
  add (v w) : ∀ᶠ σ : SectionAmbientModule Y → Fn Y in 𝓜, σ (v + w) = σ v + σ w
  smul (a v) : ∀ᶠ σ : SectionAmbientModule Y → Fn Y in 𝓜, σ (act Y (low Y a) v) = a * σ v
  mem {D v} : IsConvex D → v ∈ row Y D → ∀ᶠ σ : SectionAmbientModule Y → Fn Y in 𝓜, σ v ∈ sec Y D

theorem act_low (a : I → Y.F) (z) : act Y (low Y (.mk tripleUltrafilter a)) (vec Y z) = vec Y fun j => ev (ev (a j.1)) * z j := by
  rw [low_mk]; exact act_mk Y (fun q _ => a q) z

theorem exists_models {u : SectionAmbientModule Y} (ne : u ≠ 0) : ∃ 𝓜, AreModels Y 𝓜 ∧ ∃ᶠ σ : SectionAmbientModule Y → Fn Y in 𝓜, σ u ≠ 0 := by
  classical
  choose rep e using show Function.Surjective (vec Y) from Ambient.mk_surjective _ _ _
  choose seq eq using UltraPower.mk_surjective (F := Y.F) tripleUltrafilter
  let β := {x : (P → ℝ) × SectionAmbientModule Y // IsConvex x.1 ∧ x.2 ∈ row Y x.1}
  choose Q near using fun x : β => X.exists_near x.2.1
  choose w mem same using fun x : β => (row_eq Y (near x)).le x.2.2
  let z : (SectionAmbientModule Y × SectionAmbientModule Y) ⊕ (Fn Y × SectionAmbientModule Y) ⊕ β → I × I → Y.F
    | .inl x => rep (x.1 + x.2) - (rep x.1 + rep x.2)
    | .inr (.inl x) => rep (act Y (low Y x.1) x.2) - fun j => ev (ev (seq x.1 j.1)) * rep x.2 j
    | .inr (.inr x) => rep x.1.2 - w x
  have null : ∀ i, vec Y (z i) = 0 := by
    rintro (x | x | x) <;> simp only [z, map_sub, map_add, e, ← act_low, eq, sub_self]
    exact sub_eq_zero.2 (same x).symm
  choose f lin zero ok big using fun (s : Finset ((SectionAmbientModule Y × SectionAmbientModule Y) ⊕ (Fn Y × SectionAmbientModule Y) ⊕ β)) (t : Finset β) => exists_fullSupportLabelSampler (z := fun i : s => z i.1) (null ·.1) (fun i : t => near i) (mem ·) (u := rep u) ((e u).symm ▸ ne)
  have (A : Finset (Fn Y)) : ∃ θ : ConstantUltraPower Y, IsUnit (emb _ (Fn Y) θ) ∧ ∀ a ∈ A, emb _ _ θ * ev a = a * emb _ _ θ := by
    obtain ⟨x, sub⟩ := Set.countable_iff_exists_subset_range.1 A.countable_toSet
    obtain ⟨g, eq⟩ := exists_move_on TestsBoundedBy.even (Set.countable_range x)
    obtain ⟨θ, unit, -, conj⟩ := Serves.out (K := ConstantUltraPower Y) g⁻¹ ∅ (g • x ·) Set.countable_empty nofun
    refine ⟨θ, unit.map _, fun a m => ?_⟩
    obtain ⟨n, rfl⟩ := sub m
    rw [show ev (x n) = _ from eq _ ⟨n, rfl⟩]; simpa using conj n
  choose θ unit conj using this
  have has {α} (x : α) : ∀ᶠ s : Finset α in atTop, x ∈ s := (eventually_ge_atTop {x}).mono fun _ => Finset.singleton_subset_iff.1
  refine ⟨((atTop ×ˢ atTop) ×ˢ atTop).map fun x v => emb _ _ (θ x.2 * θ x.2) * f x.1.1 x.1.2 (rep v), ⟨fun v w => ?_, fun a v => ?_, fun {D v} c m => ?_⟩, ?_⟩
  · refine eventually_map.2 ((((has (.inl (v, w))).prod_inl _).prod_inl _).mono fun x m => ?_)
    dsimp only
    rw [← mul_add, ← map_add, sub_eq_zero.1 ((map_sub ..).symm.trans (zero _ x.1.2 ⟨_, m⟩))]
  · refine eventually_map.2 ((((has (.inr (.inl (a, v)))).prod_inl _).prod_mk ((has a).and (has (ev a)))).mono fun x m => ?_)
    dsimp only
    rw [sub_eq_zero.1 ((map_sub ..).symm.trans (zero _ x.1.2 ⟨_, m.1⟩)), lin _ _ (ev <| seq a ·),
      show UltraPower.mk tripleUltrafilter (ev <| seq a ·) = ev a from (ev_mk _).symm.trans (congrArg ev (eq a)), map_mul, ← mul_assoc,
      SemiconjBy.mul_left (conj _ _ m.2.1) (conj _ _ m.2.2), mul_assoc]
  · let b : β := ⟨(D, v), c, m⟩
    refine eventually_map.2 ((((has (.inr (.inr b))).prod_mk (has b)).prod_inl _).mono fun x m => ?_)
    dsimp only
    rw [sub_eq_zero.1 ((map_sub ..).symm.trans (zero _ x.1.2 ⟨_, m.1⟩)), ← zero_add D]
    exact sec_mul (emb_mem_sec _) (ok _ _ ⟨b, m.2⟩)
  exact frequently_map.2 (.of_forall fun x => by rw [map_mul]; exact ((unit _).mul (unit _)).mul_right_eq_zero.not.2 (big _ _))

variable (Y) in
def models : Filter (SectionAmbientModule Y → Fn Y) := sSup {𝓜 | AreModels Y 𝓜}

theorem areModels : AreModels Y (models Y) :=
  ⟨fun v w => eventually_sSup.2 fun _ h => h.add v w, fun a v => eventually_sSup.2 fun _ h => h.smul a v, fun c m => eventually_sSup.2 fun _ h => h.mem c m⟩

theorem eq_zero_of_models {u : SectionAmbientModule Y} (h : ∀ᶠ σ : SectionAmbientModule Y → Fn Y in models Y, σ u = 0) : u = 0 :=
  by_contra fun ne => let ⟨_, m, k⟩ := exists_models ne; k ((eventually_sSup.1 h _ m).mono fun _ => not_not.2)

end FormsAsCovers.Summit.Far.Wild.Base
