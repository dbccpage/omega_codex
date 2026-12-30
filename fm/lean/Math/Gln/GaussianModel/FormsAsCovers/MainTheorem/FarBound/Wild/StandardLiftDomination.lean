import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.NullWordInduction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.SimpleWordCriterion

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Wild
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology Words Words.Lat Orders Boxes
open Lift.Worlds (Part Family rule ruleOf projections)
open scoped NNReal

variable {K Φ Pl G Arr B β : Type} [OpField K] [OpField Φ] [Consts K Φ] [Serves K Φ] {𝒩 : Set Φ} {c C : ℝ≥0}

section
variable {Λ₀ Λ : Degrees K Φ} {t : ℕ} (le : ∀ c, Λ₀.sec c ⊆ Λ.sec ((t + 1) * c)) {A : Subring Φ}

theorem hi_restrict (W : Lat Λ) : (W.restrict le).hi = W.hi := le_antisymm (iSup_le fun _ => W.row_le _) (iSup_mono fun n => W.mono (Nat.le_mul_of_pos_left n t.succ_pos))

theorem pair_restrict (W : Lat Λ) (a : Λ₀.IsTame A) (b : Λ.IsTame A) : (W.restrict le).pair a = W.pair b := by unfold Lat.pair; congr 1; exact congrArg _ (hi_restrict le W)

theorem len_restrict (W : Lat Λ) : (W.restrict le).base.space.len = W.base.space.len := congrArg ((length W.V).real · W.lo) (hi_restrict le W)

theorem tendsto_restrict {m} : Tendsto (Lat.restrict · le) (deepTameLattices 𝒩 Λ m) (deepTameLattices 𝒩 Λ₀ m) :=
  have ⟨d, size⟩ := (tendsto_deep (l := deepTameLattices 𝒩 Λ m) fun _ => id).1 tendsto_id
  (tendsto_deep fun _ => id).2 ⟨⟨d.bounded, fun _ => d.narrow _, fun _ => id, fun A h => (d.pure A fun e p => let ⟨c, k⟩ := h e p
    ⟨(t + 1) * c, fun _ _ _ _ _ G φ Z => (k G φ Z).trans (by grw [le])⟩).congr fun W => by rw [hi_restrict]; rfl⟩,
    size.mono fun W h => ⟨h.1, fun x i => (h.2 x i).imp fun _ => (hi_restrict le W).trans_le⟩⟩

def Slices (l : Filter β) (W : β → Lat Λ) ⦃κ : Type⦄ (u z : Φ) (w : κ → Φ) : Prop := (∀ x ∈ insert u (insert z (Set.range w)), Lies ∅ x ∧ ∃ c, x ∈ Λ.sec c) ∧ IsLayered l W u z w

abbrev IsFaintLength (l : Filter β) (W : β → Lat Λ) (x : Arr → Φ) (f₀ f : Family Arr C) : Prop := letI v := FreeRing.lift x
  Faint {p | v p = 0} f₀ (fun _ u z w => Slices l W (v u) (v z) (v <| w ·)) f

theorem IsFaintLength.move {l : Filter β} {W : β → Lat Λ} {x} {f₀ f : Family Arr C} (h : IsFaintLength l W x f₀ f) (J) : IsFaint l W (move J <| x ·) f₀ f := by
  have e p : FreeRing.lift (QuaternionForms.move J <| x ·) p = moveHom J (FreeRing.lift x p) := RingHom.congr_fun (g := (moveHom J).comp _) (FreeRing.hom_ext (by simp)) p
  have k {y : Φ} (h : Lies ∅ y ∧ ∃ c, y ∈ Λ.sec c) : moveHom J y = y ∧ y ∈ scalars Λ :=
    ⟨(move_eq J h.1 (g := 1) nofun).trans (one_smul ..), Subring.mem_center_iff.2 fun z => (h.1.apart (Nominal.lies z) (by simp)).commute.symm, h.2⟩
  refine Faint.mono h (fun p (z : _ = _) => (e p).trans (by rw [z, map_zero])) fun _ u z w ⟨a, b⟩ => ?_
  simp only [Set.forall_mem_insert, Set.forall_mem_range] at a
  simpa only [e, k a.1, k a.2.1, k (a.2.2 _), true_and, implies_true]

end

variable {Γ Ω S : Type} [AddCommGroup Γ] [DecidableEq Γ] [Module ℝ Γ] [Ring Ω] [SetLike S Ω] [AddSubgroupClass S Ω] {𝒜 : Γ → S} [GradedRing 𝒜] {d : ℕ} [NeZero d]
  {𝔸 : RamanujanBound.Axes 𝒜 d} {A : FormsAsCovers.Language.Rich 𝔸} [Fintype B] [DecidableEq B] (Λ : ℕ → Degrees K Φ) (ring : Subring Φ) (arrow : ℕ → ℕ → Lift.Sym A → Φ)

variable (𝒩) in
def AreRound (D : ℕ → Lift.Support A) : Prop := ∀ a, ∀ η > 0, ∀ᶠ n in atTop, ∀ j (L : Subring Φ) (t : (Λ j).IsTame L) (J), ring ≤ L.comap (moveHom J) →
  ∀ m, ∀ᶠ W in deepTameLattices 𝒩 (Λ j) m, W.base.space.len ≤ a → IsGood (D n) η (W.ops t (move J <| arrow n j ·))

theorem type_restrict {J I E : Type} {Q} (count : Set.Countable Q) (b) {π : Fin 3 ↪ B} {Λ Λ' : Degrees K Φ} {t 𝒞 n} (le : ∀ c, Λ.sec c ⊆ Λ'.sec ((t + 1) * c))
    (H : Letters (Lift.Sym A) I E Λ Q) (F : Letters (Lift.Sym A) I E Λ' Q) {f : B → Lengths A} (charts : ∀ k, (f k).comap (Lift.Worlds.used 𝒞) = f k) (ring : H.rings b = F.rings b)
    (same : ∀ g, (H.setup J b (some ∘ π)).restrictedSymbolValue (.range n) .univ (Sym.arrows (Lift.Worlds.used 𝒞) g) = (F.setup J b (some ∘ π)).restrictedSymbolValue (.range n) .univ (Sym.arrows (Lift.Worlds.used 𝒞) g))
    (W : Lat Λ') (a) : letI R := rule f (projections (B := B)); letI σ := H.setup J b (some ∘ π); letI y := System.image (FreeRing.map (.op <| .own ·) a)
    R.type (layout (some ∘ π)).levels (.range n) ((W.restrict le).ops (σ.rings (.range n)).tame (σ.restrictedSymbolValue (.range n) .univ)) y =
      R.type (layout (some ∘ π)).levels (.range n) (((Case.ofLat J F R W).cube count b (some ∘ π)).word (.range n)) y := by
  have own {V} {X : Words.Ops _ V} (v : (layout (K := K) (Φ := Φ) (J := J) (I := I) (E := E) (some ∘ π)).levels.Valid X) := congrFun (Lift.Worlds.word_ignores f
    (projections (B := B)) _ charts (Sym.arrows (Lift.Worlds.used 𝒞)) (fun _ _ => by rfl) (by rintro m ((_ | (_ | _ | _) | _ | _) | _ | _ | _) <;> rfl) (.range n) v)
      (.image (FreeRing.map (.op <| .own ·) a))
  have fix : FreeRing.map (Sym.arrows (K := K) (Φ := Φ) (E := E) (Lift.Worlds.used 𝒞)) (.map (.op <| .own ·) a) = .map (.op <| .own ·) a :=
    RingHom.congr_fun (f := .comp (FreeRing.map _) (FreeRing.map _)) (FreeRing.hom_ext (by simp [Sym.arrows])) a
  simp only [renamed_image, fix] at own
  have key {V} {X Y : Words.Ops _ V} x y (e : X.comap (Sym.arrows (Lift.Worlds.used 𝒞)) = Y.comap (Sym.arrows (Lift.Worlds.used 𝒞))) := (e ▸ own (X := X) x).symm.trans (own (X := Y) y)
  refine key (V := W.V) (fun _ _ n a => Pair.commute ((commute_of_tag_ne_zero _ _ _ _ n a).map _)) (Cube.valid_word _ _) ?_
  have pair : (W.restrict le).pair ((H.setup J b (some ∘ π)).rings (.range n)).tame = W.pair ((F.setup J b (some ∘ π)).rings (.range n)).tame := by
    unfold Lat.pair; congr 1
    exacts [congrArg₂ (fun r => W.span ((Finset.range n).sup r)) ring (hi_restrict le W), congrArg (fun r => W.span ((Finset.range n).sup r) W.lo) ring]
  exact congrArg₂ (fun (Z : Pair W.N W.V) ω => Z.ops ω) pair (funext fun g => (congrArg W.φ (same g)).trans ((Case.ofLat J F (rule f projections) W).spans_op count b π rfl _).symm)

variable {Λ ring arrow} {𝓢 : Surface K Φ Pl} {r : ℕ} {D₀ : 𝓢.Excess} {ρ : ℕ → Reference 𝓢 r D₀} {π : Fin 3 ↪ B} {arrow₀ : ℕ → ℕ → Lift.Sym A → Φ} {T : ℕ → Part A}
  [RamanujanBound.IsHard (lin K)] (P : ℕ → RuleTriple A π) (N : ℕ → B → Part A) {t : ℕ → ℕ} (tame : ∀ j, (Λ j).IsTame ring) (pos : 0 < c) {𝒞 : Set (Lift.Chart A)}
  (charts : ∀ n k, ((P n).far k).comap (Lift.Worlds.used 𝒞) = (P n).far k) (same : ∀ n j a, arrow n j (Lift.Worlds.used 𝒞 a) = arrow₀ n j (Lift.Worlds.used 𝒞 a))
  (mem : ∀ n j a, arrow n j a = arrow₀ n j a ∧ arrow n j a ∈ ring ∨ (∃ c, arrow n j a ∈ (Λ j).sec c) ∧ Lies ∅ (arrow n j a)) (zero : ∀ n, (T n).t = 0)
  (simple : ∀ R ∈ ({fun n _ => (T n).family, (P · |>.far), (P · |>.both), fun n k => ((P n).null k).family} : Set (ℕ → B → Lengths A)),
    AreSimple c C Λ 𝒩 ring arrow fun n => rule (R n) (projections (B := B)))
  (round : AreRound 𝒩 Λ ring arrow (T · |>.D)) (mean : ∀ n k V Z, 2 * (T n).family.c V Z ≤ ((P n).null k).family.c V Z + (N n k).family.c V Z)
include tame pos charts same mem zero simple round mean

set_option maxHeartbeats 600000 in
theorem dominates {J I E : Type} {Q} {Λ' : ℕ → Degrees K Φ} (le : ∀ j c, (Λ j).sec c ⊆ (Λ' j).sec ((t j + 1) * c)) {l : ℕ × ℕ → Filter β} {W : ∀ i : ℕ × ℕ, β → Lat (Λ' i.2)}
    (depth : ∀ i, ∃ m, Tendsto (W i) (l i) (deepTameLattices 𝒩 _ m))
    (faint : ∀ i k, ∀ R ∈ ({(P i.1).null k, N i.1 k} : Set _), IsFaintLength (l i) (fun a => (W i a).restrict (le i.2)) (arrow i.1 i.2) (T i.1).family R.family)
    (count b) (F : ℕ → ∀ j, Letters (Lift.Sym A) I E (Λ' j) Q) (o : I) (eq : ∀ n j, (F n j).ring = ring ∧ (F n j).arrow = arrow₀ n j ∧ (F n j).letter (.inl o) = 1)
    {𝒰 : Ultrafilter ((ℕ × ℕ) × β)} (level : Tendsto (·.1.1) (𝒰 : Filter ((ℕ × ℕ) × β)) atTop)
    (deep : ∀ ⦃p : ℕ × ℕ → β → Prop⦄, (∀ i, ∀ᶠ a in l i, p i a) → ∀ᶠ x : _ × β in 𝒰, p x.1 x.2) {μ M : ℝ} (μ0 : 0 < μ)
    (size : ∀ᶠ x : _ × β in 𝒰, (W x.1 x.2).base.space.len ∈ Set.Icc μ M) {𝒲}
    (limit : Case.IsLimit c count b (some ∘ π) (.map (fun x : (ℕ × ℕ) × β => Case.ofLat J (F x.1.1 x.1.2) (rule (P x.1.1).far projections) (W x.1 x.2)) 𝒰) 𝒲) : ∀ k : Site,
    Dominates (meanRank (𝒲.map (.comap (.op <| .own ·)))) o (gens {a | Lies {k}ᶜ a} False ({k}ᶜ ×ˢ {z | z.1 ∈ ({0, 1} : Set _)})) k (1, ·) (0, ·) := by
  let H (i : ℕ × ℕ) := (F i.1 i.2).chart ((eq i.1 i.2).1 ▸ tame i.2) (arrow := arrow i.1 i.2) (by rw [(eq ..).1, (eq ..).2.1]; exact mem _ _)
  have high {p} := level.eventually (p := p)
  have suits (R : ℕ → B → Lengths A) m : Suit J 𝒩 c C 𝒰 H b π (R ·.1) := ⟨((simple R m).bounded ·.1), fun k η p a => (high ((simple R m).simple k a η p)).mono fun x h =>
    h _ (eq ..).1 rfl (fun _ => id) ⟨tame _, fun s => (Setup.rings _ s).tame⟩⟩
  have setting : Setting J 𝒩 c C 𝒰 H b π o (T ·.1) := ⟨((simple _ (.inl rfl)).nil ·.2), fun i => (congrArg IsIdempotentElem congr($((eq i.1 i.2).2.2).1)).mpr .one, pos, (zero ·.1),
    suits _ (.inl rfl), fun s m i η p a => (high (round a η p)).mono fun x h => by
      let σ := (H x.1).setup J b (some ∘ π)
      have k := h x.1.2 (s.sup σ.ring) (σ.rings s).tame (σ.J m) fun y k => Finset.le_sup (f := σ.ring) i (σ.moved m y ((eq x.1.1 x.1.2).1.ge k))
      rw [show (move (σ.J m) <| arrow x.1.1 x.1.2 ·) = (σ.x <| .arr m ·) from (funext (σ.arr m)).symm] at k
      beta_reduce; with_reducible exact k⟩
  obtain ⟨ℓ, ⟨large, -⟩, (lim : Tendsto ..)⟩ := isCompact_Icc.ultrafilter_le_nhds' (𝒰.map fun x : (ℕ × ℕ) × β => (W x.1 x.2).base.space.len) size
  refine setting.dominates count (N' := (N ·.1)) (W := fun i a => (W i a).restrict (le i.2)) deep (fun i => (depth i).imp fun _ => (tendsto_restrict (le i.2)).comp) (μ0.trans_le large)
    (lim.congr fun x => (len_restrict (le x.1.2) (W x.1 x.2)).symm) (P ·.1) ?_ (mean ·.1) ?_ fun a ε p => (limit.rank (FreeRing.map (.op <| .own ·) a) ε p).mono fun n h => (eventually_map.1 h).mono fun x h => ?_
  · rintro _ (rfl | rfl | rfl)
    exacts [suits _ (.inr (.inl rfl)), suits _ (.inr (.inr (.inl rfl))), suits _ (.inr (.inr (.inr rfl)))]
  · intro i m k
    rw [show ((H i).value (J := J) b <| .arr m ·) = (move (((H i).setup J b (some ∘ π)).J m) <| arrow i.1 i.2 ·) from funext (((H i).setup J b (some ∘ π)).arr m)]
    rintro _ (rfl | rfl)
    exacts [(faint i k _ (.inl rfl)).move _, (faint i k _ (.inr rfl)).move _]
  have e := type_restrict (J := J) (π := π) (n := n) count b (le x.1.2) (H x.1) (F x.1.1 x.1.2) (charts x.1.1) rfl (by
    rintro ((⟨m, a⟩ | (_ | _ | _) | _ | _) | _ | _ | _)
    · exact @if_congr _ _ _ (_) (_) _ _ _ _ .rfl ((((H x.1).setup J b (some ∘ π)).arr m _).trans (.trans
        (congrArg (QuaternionForms.move _) ((same x.1.1 x.1.2 a).trans (congrFun (eq ..).2.1.symm _))) (((F x.1.1 x.1.2).setup J b (some ∘ π)).arr m _).symm)) rfl
    all_goals rfl) (W x.1 x.2) a
  beta_reduce
  rw [len_restrict (le x.1.2) (W x.1 x.2)]
  unfold spanned; rw [e]; exact h

theorem dominated (le : ∀ j c, (Λ j).sec c ⊆ (ρ j).cross.degrees.sec ((t j + 1) * c)) (kills : ∀ j, (ρ j).cross.Kills r D₀ 𝒩)
    (size : (∀ j, (ρ j).rows.u = 1) ∧ ∃ w, ∀ j, (ρ j).cross.width ≤ w)
    (faint : ∀ n j k, ∀ R ∈ ({(P n).null k, N n k} : Set _), IsFaintLength atTop (fun a => ((ρ j).lat a).restrict (le j)) (arrow n j) (T n).family R.family) :
    Dominated c ρ ring arrow₀ (fun n => rule (P n).far projections) π := fun _ _ _ _ count b F o eq 𝒰 late μ μ0 wide _ =>
  have deep ⦃p : ℕ × ℕ → ℕ → Prop⦄ (h : ∀ i, ∀ᶠ a in atTop, p i a) : ∀ᶠ x : (ℕ × ℕ) × ℕ in 𝒰, p x.1 x.2 := late (eventually_curry_iff.2 (.of_forall h))
  let ⟨one, w, narrow⟩ := size
  dominates P N tame pos charts same mem zero simple round mean le (W := fun i => (ρ i.2).lat) (fun i => ((ρ i.2).exists_tendsto (kills _)).imp fun _ h => (tendsto_inf.1 h).1)
    (fun i => faint i.1 i.2) count b F o eq (fun _ h => late (eventually_curry_iff.2 (eventually_curry_iff.2 (Eventually.mono h fun _ h => .of_forall fun _ => .of_forall fun _ => h))))
    deep (M := w + 1) μ0 <| (wide.and (deep fun i => (ρ i.2).eventually_len one_pos)).mono fun x k => by
      rw [one, mul_one, mul_one] at k; exact ⟨k.1.trans k.2.1, k.2.2.trans (by grw [narrow])⟩

end FormsAsCovers.Summit.Far.Wild
