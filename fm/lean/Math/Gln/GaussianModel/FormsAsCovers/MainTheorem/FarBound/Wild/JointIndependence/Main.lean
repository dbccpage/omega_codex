import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.JointIndependence.NullPartSurjection
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.JointIndependence.HallDomination

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open FormsAsCovers.Bound.Flat Orders GaussianFoundations.Laurent Filter Topology Set
open FreeRing (of)

variable {G A B K J I α : Type} [OpField K] {L : Layout G A B} {R R' : α → Rule A B} {π : Fin 3 ↪ B} {j : Gen K J ℕ (Fin 3 × I) → G} {o : I} {𝒰 : Ultrafilter α} {c C : NNReal}

variable (j o 𝒰) in
def LooksStandard (n : ℕ) (t : α → System G → ℝ) : Prop := ∀ ⦃V : α → Values⦄ (Y : ∀ i, Ops G (V i)), (∀ i, (Y i).type = t i) → letI 𝒳 := along 𝒰 (Y · |>.comap j)
  IsFree 𝒳 {z | z.1 ∈ ({1, 2} : Set _)} ∧ ∀ l < n, Dominates (rank 𝒳) o (others K J l {1, 2}) l (1, ·) (2, ·)

variable (L R j o 𝒰 c C) in
structure IsBox {V : α → Values} (X : Finset ℕ → ∀ i, Ops G (V i)) : Prop where
  valid (s i) : L.Valid (X s i)
  withLetters (s i) : (X s i).HaveSameLetters j o
  peeling (n) : Peeling L n 𝒰 R (X · · |>.type) c C
  len : ∃ r > 0, Tendsto (X ∅ · |>.space.len) 𝒰 (𝓝 r)

variable {V V' : α → Values} {X : Finset ℕ → ∀ i, Ops G (V i)} {Q : Finset ℕ → ∀ i, Ops G (V' i)}

theorem IsBox.tendsto (h : IsBox L R j o 𝒰 c C X) {r} (t : Tendsto (X ∅ · |>.space.len) 𝒰 (𝓝 r)) (n) :
    Tendsto (fun i => (R i).type L (.range n) (X (.range n) i) (.image 1)) 𝒰 (𝓝 (c ^ n * r)) := by
  simpa [Rule.step_type _ (h.valid _ _)] using Tendsto.add ((h.peeling n).word ((h.peeling n).start le_rfl) le_rfl (List.nodup_range (n := n)) (by simp)).len (t.const_mul (c ^ n : ℝ))

theorem share_alike {X : ∀ i, Ops G (V i)} {ℓ : ℝ} {Y : ∀ i, Ops G (V' i)} (len : Tendsto (X · |>.space.len) 𝒰 (𝓝 ℓ)) (pos : 0 < ℓ) {T U} (m : Made T U)
    (h : ∀ p : System G, p.IsTerm → Alike 𝒰 (Y · |>.type (p.subst (keep T))) (X · |>.type (p.subst (keep T)))) : share (along 𝒰 Y) U = share (along 𝒰 X) U := by
  obtain ⟨p, e⟩ := Ops.exists_system m
  have same {V} (X : Ops G V) : X.type (p.subst (keep T)) = X.space.dim (U X.tuple) := (X.type_mask p).symm.trans <| congrArg _ <| (e _).symm.trans <| le_antisymm
    (Ops.IsHom.term_le (X := X.mask T) (Y := X) (f := 1) (fun _ m _ => by simp [m]) m) (Ops.IsHom.term_le (X := X) (Y := X.mask T) (f := 1) (fun _ m _ => by simp [m]) m)
  have := (Tendsto.add (h p ⟨U, made_mono m (subset_univ _), e⟩) (tendsto_dim len pos (U <| X · |>.tuple))).div
    (Tendsto.add (h (.image 1) ⟨_, made_side (mem_polys _) true, fun _ X => X.solved_image.symm⟩) len) (by simpa using pos.ne')
  simp only [Pi.sub_apply, same, System.image_subst, map_one, Ops.type_one, sub_add_cancel, zero_add, mul_div_cancel_right₀ _ pos.ne'] at this
  exact tendsto_nhds_unique ((tendsto_share (along 𝒰 Y) U).comp tendsto_map) this

set_option maxHeartbeats 600000 in
theorem IsBox.dominates [Fintype B] [RamanujanBound.IsHard (lin K)] (x : IsBox L R j o 𝒰 c C X) (q : IsBox L R j o 𝒰 c C Q) (tag : L.HasCompatibleIndexing π j) (raises : ∀ i, (R i).Raises L (R' i) π)
    (peeling : ∀ n, Peeling L n 𝒰 R' (Q · · |>.type) c C) {U : α → Values} {M : ℕ → ∀ i, Ops G (U i)} (valid : ∀ n i, L.Valid (M n i))
    (near : ∀ n, (∀ᶠ i in 𝒰, Onto univ 0 (Q (.range n) i).type (M n i).type) ∧ Alike 𝒰 (M n · |>.space.len) (Q ∅ · |>.space.len))
    (cover : ∀ η > 0, ∃ D > (0 : ℝ), ∀ n, ∀ᶠ i in 𝒰, Onto univ (c ^ n * η) (D • (R i).type L (.range n) (X (.range n) i)) ((R i).type L (.range n) (M n i)))
    (looks : ∀ n, LooksStandard j o 𝒰 n fun i => (R i).type L (.range n) (X (.range n) i)) {𝒱 : Ultrafilter (Tuple (Gen K J ℕ (Fin 3 × I)))}
    (limit : ∀ a, ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, ∀ᶠ i in 𝒰, |(R' i).type L (.range n) (Q (.range n) i) (.image (FreeRing.map j a)) / (c ^ n * (Q ∅ i).space.len) - rank 𝒱 a| ≤ ε) (l) :
    Dominates (meanRank 𝒱) o (gens {a | Lies {l}ᶜ a} False ({l}ᶜ ×ˢ {z | z.1 ∈ ({0, 1} : Set _)})) l (1, ·) (0, ·) := by
  have pos := (x.peeling 0).pos
  obtain ⟨⟨r, r0, lx⟩, s, s0, lq⟩ := And.intro x.len q.len
  choose _ Y y ey using fun n i => (R i).exists_obeys (x.valid (.range n) i) (.range n)
  choose _ Z z ez using fun n i => (R i).exists_obeys (q.valid (.range n) i) (.range n)
  choose _ N _ en using fun n i => (R i).exists_word (valid n i) (.range n)
  let W (n i) := (Y n i).comap j
  have ty := x.tendsto lx; have tz := q.tendsto lq
  simp only [← ey, ← ez, Ops.type_one] at ty tz
  let 𝒲 := (hyperfilter ℕ).bind fun n => 𝒰.map (n, ·)
  have all {p : ℕ × α → Prop} (h : ∀ n, ∀ᶠ i in 𝒰, p (n, i)) : ∀ᶠ z in 𝒲, p z := mem_bind'.2 (univ_mem' h)
  have lim {V : ℕ → α → Values} (Y : ∀ n i, Ops (Gen K J ℕ (Fin 3 × I)) (V n i)) (U) :
    Tendsto (fun n => share (along 𝒰 (Y n)) U) (hyperfilter ℕ) (𝓝 (share (along 𝒲 fun z => Y z.1 z.2) U)) := tendsto_bind_share _ (along 𝒰 <| Y ·) U
  have rk (n a) : Tendsto (fun i => (R i).type L (.range n) (Q (.range n) i) (.image (FreeRing.map j a)) / (Z n i).space.len) 𝒰 (𝓝 (rank (along 𝒰 (Z n · |>.comap j)) a)) :=
    ((tendsto_share (along 𝒰 _) _).comp tendsto_map).congr fun i => by rw [← ez, Ops.type_image, ← Ops.act_comap]; rfl
  have late (m) := Nat.hyperfilter_le_atTop (eventually_gt_atTop m)
  have dom {m n} (lt : m < n) (i) := (R i).dominates (c₂ := 2) (c₀ := 0) (T := {0, 1})
    (fun _ _ v => let ⟨Y, _, y, _, _, h⟩ := raises i m v; ⟨Y, y, h⟩) tag (q.valid (.range n) i) (q.withLetters ..) lt
  have tn (n) : Tendsto (N n · |>.space.len) 𝒰 (𝓝 (c ^ n * s)) := by
    have o := (near n).1.mono fun i h => (one_smul ℝ (Q (.range n) i).type).symm ▸ h.mono (subset_univ (L.arrows (Finset.range n).toList))
    simpa [Rule.step_type _ (valid _ _), ← en] using Tendsto.add ((q.peeling n).word (t := (M n · |>.type)) ⟨one_pos, (valid n · |>.isType),
      fun _ p => o.mono fun _ h => h.weaken p.le, by simpa using (near n).2, _, le_rfl, le_rfl, 1, one_pos, o⟩ le_rfl (List.nodup_range (n := n)) (by simp)).len (lq.const_mul (c ^ n : ℝ))
  have covers : Covers 𝒲 (fun z => W z.1 z.2) (fun z => (N z.1 z.2).comap j) (along 𝒲 fun z => (Z z.1 z.2).comap j) := by
    refine ⟨fun _ => tag.isWord (y ..) (x.withLetters ..).word, all fun n => ((tz n).eventually_const_lt (by positivity : (0 : ℝ) < _)).mono fun i p =>
      ⟨tag.isWord (z ..) (q.withLetters ..).word, p⟩, fun F m => tendsto_nhds_unique ((lim (N · · |>.comap j) F).congr fun n => ?_) (lim (Z · · |>.comap j) F),
      ⟨s / r, by positivity, fun _ m => all fun n => (tn n).div (ty n) (by positivity) (by rwa [mul_div_mul_left _ _ (by positivity)])⟩,
      fun ε p => (cover (ε * s / 2) (by positivity)).imp fun D => .imp_right fun h => all fun n => ?_⟩
    · rw [share_along j (N n), share_along j (Z n)]
      refine share_alike (X := Z n) (Y := N n) (tz n) (by positivity) (m.named (mapsTo_univ j _)) fun p term => ?_
      have a (i) := (q.valid (.range n) i).isType; have b (i) := (valid n i).isType
      have := (Soon.step (l := .range n) (fun _ p => (near n).1.mono fun _ h => h.weaken p.le) a b (subset_univ _) (q.peeling 0).bound).alike (a · |>.step ..) (b · |>.step ..) (p := p)
      simp only [Rule.step_type _ (valid _ _), Rule.step_type _ (q.valid _ _), ← en, ← ez, Ops.type_one] at this
      exact this (by simpa using! (tz n).sub (tn n)) term
    filter_upwards [h n, (tn n).eventually_const_le (half_lt_self (by positivity))] with i h big
    rw [← ey, ← en] at h
    exact ((h.mono (subset_univ _)).smul_comap j).weaken (by grw [← big]; linarith)
  refine (covers.dominates (fun _ _ U _ m k b => ?_) (fun l u d a b => ?_) (fun l u d a b => ?_) fun l b => ?_).congr (by simp) fun a m => ?_
  · exact tendsto_nhds_unique (lim W _) (((lim W _).mul (lim W U)).congr fun n => ((looks n _ (ey n)).1 m k b).symm)
  · refine le_of_tendsto_of_tendsto ((lim W _).sub (lim W _)) ((lim W _).sub (lim W _)) (mem_of_superset (late l) fun n lt => ?_)
    exact (looks n _ (ey n)).2 l lt a b
  · have t := lim (Z · · |>.comap j)
    exact le_of_tendsto_of_tendsto ((t _).sub (t _)) ((t _).sub (t _)) <| mem_of_superset (late l) fun n lt =>
      le_of_tendsto_of_tendsto' ((rk n _).sub (rk n _)) ((rk n _).sub (rk n _)) fun i => by
        simp only [← sub_div]; exact div_le_div_of_nonneg_right ((dom lt i).2 a b) (Mod.len_nonneg _)
  · exact tendsto_nhds_unique (lim (Z · · |>.comap j) _) <| tendsto_const_nhds.congr' <| mem_of_superset (late l) fun n lt =>
      tendsto_nhds_unique (by simpa only [(dom lt _).1 b, zero_div] using tendsto_const_nhds) (rk n _)
  refine eq_of_forall_dist_le fun ε p => le_of_tendsto (tendsto_const_nhds.dist (lim (Z · · |>.comap j) _)) ((limit a ε p).mono fun n h => ?_)
  have same := (q.peeling n).same (peeling n) (fun i _ => (raises i).agrees) L.arrows_main (p := .image (FreeRing.map j a))
    ⟨_, made_side (mem_polys _) true, fun _ X => X.solved_image.symm⟩
  simp only [System.image_subst, Rule.step_type _ (q.valid _ _)] at same
  rw [keep_eq (S := L.main π) (map_mem (f := j) m fun g i k b => by rw [tag]; obtain _ | _ | ⟨_, c, _⟩ := g <;> simp [ite_eq_iff, FreeRing.of_injective.eq_iff] at i ⊢; grind)] at same
  have z : 0 < c ^ n * s := by positivity
  have t := (((rk n a).mul (tz n)).sub same).div (lq.const_mul (c ^ n : ℝ)) z.ne'
  rw [sub_zero, mul_div_cancel_right₀ _ z.ne'] at t
  refine le_of_tendsto (tendsto_const_nhds.dist t) ((h.and ((tz n).eventually_ne z.ne')).mono fun i h => ?_)
  simpa [dist_comm (rank 𝒱 a), div_mul_cancel₀ _ h.2] using! h.1

end FormsAsCovers.Summit.Far.Words
