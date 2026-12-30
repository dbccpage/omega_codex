import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GlobalComparison.Gauges

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Far.Lift.Wider
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport GenericFibreTheory.Rational Robustness.Ranks Filter Topology Worlds
open FormsAsCovers.Bound.Flat (Values)
open Words (Layout Lat Setup)
open GaussianFoundations GaussianFoundations.Laurent Grand.Variety
open scoped NNReal
open FormsAsCovers.Shear (sec)
open Language.Thick (coh)
open scoped Grand.GradedComplexes

variable {I K Λ Γ : Type} [Fintype K] {C C₀ c : ℝ≥0} {V : Values} {η : ℝ} (w : K → Λ → ℤ)

theorem gauge_congr (R : Words.Rule I Λ) {L L' : Layout Γ I Λ} (tag : L'.tag = L.tag) {M : FormsAsCovers.Bound.Flat.Mod ℤ V} {ω ω' y} (v : L.Valid ⟨M, ω⟩) (v' : L'.Valid ⟨M, ω'⟩) {l}
    (arr : ∀ m ∈ l, ∀ a, ω' (L'.arr m a) = ω (L.arr m a)) (same : ∀ g, (∀ m ∈ l, L.tag m g ≠ 0) → ω' g = ω g) : R.gauge L' l y ⟨M, ω'⟩ = R.gauge L l y ⟨M, ω⟩ := by
  induction l generalizing V with
  | nil => rw [funext (same · nofun)]; rfl
  | cons m l ih =>
    let s := R.stage L m ⟨M, ω⟩
    have e : ω' ∘ L'.arr m = ((⟨M, ω⟩ : Words.Ops Γ V).comap (L.arr m)).op := funext (arr m (.head _))
    have u := v'.word s (i := ()) e
    refine .trans ?_ (ih (v.word s (i := ()) rfl) u (fun j i a => by simp only [arr j (.tail _ i), L.tag_arrow, L'.tag_arrow, s]) fun g i => by
      by_cases z : L.tag m g = 0
      · simp only [tag, z, map_zero, mul_zero]
      simp only [same g (List.forall_mem_cons.2 ⟨z, i⟩), tag, s])
    have one := R.unique (s := R.stage L' m ⟨M, ω'⟩) (s' := s) R.isLift_stage R.isLift_stage (L'.arr m) (L'.tag m) (i := ()) (i' := ()) ω' ω' (r := 1) rfl e (v' m) (v' m) one_pos
      (one_smul ℝ (Words.Ops.type ⟨M, ω'⟩)).symm
    rw [one_smul] at one
    rw [Words.Rule.gauge, Words.Rule.gauge, R.type_append (l := [m]) v' u one.symm l]; rfl

variable {𝕂 Φ : Type} [OpField 𝕂] [OpField Φ] [Consts 𝕂 Φ] [Serves 𝕂 Φ] {D : Degrees 𝕂 Φ} {L : Layout Γ I Λ} {σ τ : Setup D L} {ι : I → I} {P : Lat D} {n : ℕ} (f : K → Family I C₀)

theorem gauge_reading_eq_gauge_rule {S T y l s} (pair : P.pair (τ.rings s).tame = P.pair (σ.rings s).tame) (arr : ∀ m a, τ.x (L.arr m a) = σ.x (L.arr m (ι a))) (sub : L.arrows l ⊆ S ∩ T)
    (same : ∀ g, L.Within s g → (∀ m ∈ l, L.tag m g ≠ 0) → τ.x g = σ.x g ∧ (g ∈ T ↔ g ∈ S)) :
    (reading w f ι).gauge L.levels l y (P.ops (σ.rings s).tame (σ.restrictedSymbolValue s S)) = (rule f w).gauge L.levels l y (P.ops (τ.rings s).tame (τ.restrictedSymbolValue s T)) := by
  have v := valid_levels_ops σ P s S; have v' := valid_levels_ops τ P s T
  rw [Words.Rule.gauge, type_reading_eq w f ι v]
  unfold Lat.ops at v v' ⊢
  rw [pair] at v' ⊢
  refine gauge_congr (rule f w) (L := L.levels) (L' := L.levels.reads ι) rfl v' (fun m g n a => v m g n (ι a)) (fun m i a => congrArg (fun x => (P.pair (σ.rings s).tame).act (P.φ x)) ?_)
    fun g n => congrArg (fun x => (P.pair (σ.rings s).tame).act (P.φ x)) ?_
  · have mem (a) : L.arr m a ∈ S ∧ L.arr m a ∈ T := sub ⟨m, i, a, rfl⟩
    change σ.restrictedSymbolValue s S (.op (L.arr m (ι a))) = τ.restrictedSymbolValue s T (.op (L.arr m a))
    have e : L.Within s (L.arr m (ι a)) ↔ L.Within s (L.arr m a) := by simp only [Layout.Within, L.tag_arrow]
    by_cases k : L.Within s (L.arr m a) <;> simp [Setup.restrictedSymbolValue, arr, mem, e, k]
  obtain g | _ | _ | _ := g <;> try rfl
  by_cases k : L.Within s g
  exacts [by by_cases i : g ∈ S <;> simp [Setup.restrictedSymbolValue, same g k n, i, k], by simp [Setup.restrictedSymbolValue, k]]

theorem commute_move {θ x : Φ} {j : Site ↪ Site} (l : Lies (Set.range j)ᶜ x) : Commute x (QuaternionForms.move j θ) :=
  (l.apart (QuaternionForms.lies_move _ (Nominal.lies θ)) (disjoint_compl_left.mono_right (Set.image_subset_range ..))).commute

section
variable {N : Type} [AddCommGroup N] [Module V.R N] {W U : Words.Pair N V}

theorem tied_of_pairs {ω ω' : Γ → Module.End V.R N} {u} (le : W ≤ U) (v : L.Valid (U.ops ω)) (v' : L.Valid (W.ops ω')) (big : ∀ g, ω g ∈ U.ring) (one : ∀ g, ω g ∈ W.ring)
    (two : ∀ g, ω' g ∈ W.ring) (mem : u ∈ W.ring) (inj : W.space.dim (Words.Pair.incl le).ker ≤ η) (onto : Words.codim (Words.Pair.incl le) ≤ η) (near : Words.codim (W.act u) ≤ η)
    (semi : ∀ g, u * ω g = ω' g * u) : L.Tied .univ η (U.ops ω).type (W.ops ω').type := by
  have p : (W.ops ω).IsHom (U.ops ω) .univ (Words.Pair.incl le) := fun g _ x => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (congrArg (Words.Pair.incl le) (Words.Pair.act_cls (one g) x)).trans (Words.Pair.act_cls (big g) ⟨x, le.1 x.2⟩).symm
  have q : (W.ops ω).IsHom (W.ops ω') .univ (W.act u) := fun g _ x => by
    have e := ((W.act_mul mem (one g)).symm.trans (congrArg W.act (semi g))).trans (W.act_mul (two g) mem)
    simpa only [Module.End.mul_apply] using LinearMap.congr_fun e x
  have ker : W.space.dim (W.act u).ker ≤ η := by rwa [Words.codim_eq, sub_self, zero_add] at near
  exact tied_of_span (X := U.ops ω) (Y := W.ops ω') (Z := W.ops ω) v v' p q ⟨inj, ker⟩ ⟨onto, near⟩ _

theorem exists_product {θ : Φ} {s : Finset ℕ} (φ : Φ →+* Module.End V.R N) (J : τ.J = σ.J) (mem : θ ∈ τ.frame) (arrow : ∀ a, SemiconjBy (1 - θ) (σ.arrow a) (τ.arrow a))
    (ring : ∀ {x}, x ∈ s.sup τ.ring → φ x ∈ W.ring) (small : ∀ m ∈ s, W.space.dim (W.act (φ (QuaternionForms.move (σ.J m) θ))).range ≤ η) (t : Finset ℕ) (sub : t ⊆ s) :
    ∃ u ∈ s.sup τ.ring, Words.codim (W.act (φ u)) ≤ t.card * η ∧ (∀ x, (∀ m ∈ t, Commute x (QuaternionForms.move (σ.J m) θ)) → Commute u x) ∧
      ∀ m ∈ t, ∀ a, SemiconjBy u (σ.x (L.arr m a)) (τ.x (L.arr m a)) := by
  have other {j m} (ne : j ≠ m) (a) : L.tag m (L.arr j a) = 1 := by simp [L.tag_arrow, ne]
  have id : W.act 1 = 1 := (dite_eq_left (one_mem _)).trans (LinearMap.ext (Quotient.ind fun _ => rfl))
  induction t using Finset.cons_induction with
  | empty => exact ⟨1, one_mem _, by rw [map_one, id, Words.codim_onto (f := 1) Function.surjective_id]; simp, by simp⟩
  | cons m t out ih =>
  obtain ⟨i, sub⟩ := Finset.cons_subset.1 sub
  obtain ⟨u, a, le, comm, semi⟩ := ih sub
  have b : QuaternionForms.move (σ.J m) θ ∈ s.sup τ.ring := s.le_sup (f := τ.ring) i (J ▸ τ.moved m _ mem)
  have b' := sub_mem (one_mem _) b
  have pass {x} (c : Commute x (QuaternionForms.move (σ.J m) θ)) := (Commute.one_left x).sub_left c.symm
  refine ⟨_, mul_mem b' a, ?_, fun x h => (pass (h m (by simp))).mul_left (comm x fun j i => h j (by simp [i])), (Finset.forall_mem_cons ..).2
    ⟨fun a => .mul_left ?_ (comm _ fun j i => commute_move (σ.off (other (ne_of_mem_of_not_mem i out).symm a))),
      fun j i a => SemiconjBy.mul_left (pass (commute_move (J ▸ τ.off (other (ne_of_mem_of_not_mem i out) a)))) (semi j i a)⟩⟩
  · have sum := W.act_add (ring b') (ring b)
    rw [← map_add, sub_add_cancel, map_one, id] at sum
    have l := (W.space.dim_mono (show (W.act (φ (1 - QuaternionForms.move (σ.J m) θ))).ker ≤ (W.act (φ (QuaternionForms.move (σ.J m) θ))).range from
      fun x (z : _ = _) => ⟨x, ((congr($sum x)).trans (add_eq_right.2 z)).symm⟩)).trans (small m i)
    grw [map_mul, W.act_mul (ring b') (ring a), Module.End.mul_eq_comp, (Words.codim_comp ..).2, le, Words.codim_eq, l, Finset.card_cons]
    push_cast; linarith only
  rw [σ.arr, τ.arr, J]; simpa only [map_sub, map_one, QuaternionForms.moveHom_apply] using! (arrow a).map (QuaternionForms.moveHom (σ.J m))

end

theorem tied_of_strips {θ : Φ} {S} {s : Finset ℕ} (J : τ.J = σ.J) (mem : θ ∈ τ.frame) (arrow : ∀ a, SemiconjBy (1 - θ) (σ.arrow a) (τ.arrow a))
    (rest : ∀ g ∈ S, (∃ m a, L.arr m a = g) ∨ τ.x g = σ.x g ∧ ∀ m, L.tag m g ≠ 1 → Commute (σ.x g) (QuaternionForms.move (σ.J m) θ))
    (acts : ∀ g ∈ S, L.Within s g → Words.Acts D (s.sup τ.ring) (σ.x g)) (pair : P.pair (τ.rings s).tame ≤ P.pair (σ.rings s).tame) (tight : P.Tight (s.sup σ.ring) (η / 5))
    (tight' : P.Tight (s.sup τ.ring) (η / 5)) (small : ∀ m ∈ s, letI W := P.pair (τ.rings s).tame; W.space.dim (W.act (P.φ (QuaternionForms.move (σ.J m) θ))).range ≤ η) :
    L.levels.Tied .univ ((s.card + 1) * η) (P.ops (σ.rings s).tame (σ.restrictedSymbolValue s S)).type (P.ops (τ.rings s).tame (τ.restrictedSymbolValue s S)).type := by
  have keeps (σ τ : Setup D L) (acts : ∀ g ∈ S, L.Within s g → Words.Acts D (s.sup τ.ring) (σ.x g)) (g) : P.φ (σ.restrictedSymbolValue s S g) ∈ (P.pair (τ.rings s).tame).ring := by
    refine P.mem_ring _ ?_
    cases g <;> dsimp only [Setup.restrictedSymbolValue] <;> (try split_ifs with h) <;> first | exact acts _ h.1 h.2 | exact .inl (zero_mem _)
  have v := valid_levels_ops σ P s S; have v' := valid_levels_ops τ P s S; have one := keeps σ τ acts; have two := keeps τ τ fun _ _ => τ.mem
  have ring {x} (m : x ∈ s.sup τ.ring) := P.mem_ring (τ.rings s).tame (.inl m)
  have z := tight.nonneg
  have more : η ≤ (s.card + 1) * η := le_mul_of_one_le_left (by linarith only [z]) (by simp)
  have onto : Words.codim (Words.Pair.incl pair) ≤ η / 5 := (Words.Pair.codim_incl pair).trans_le <| ENNReal.toReal_le_of_le_ofReal z <|
    (QuaternionForms.Gauge.anti_right _ (sup_le_sup_right (tight'.close (τ.rings s).tame).1.1 _)).trans (tight.coker P.between_hi)
  have inj : (P.pair (τ.rings s).tame).space.dim (Words.Pair.incl pair).ker ≤ η := by
    have a := abs_le.1 (tight.close (σ.rings s).tame).len; have b := abs_le.1 (tight'.close (τ.rings s).tame).len
    rw [Words.codim_eq] at onto; linarith only [onto, a.1, a.2, b.1, b.2]
  obtain ⟨u, a, le, comm, semi⟩ := exists_product P.φ J mem arrow ring small s le_rfl
  refine tied_of_pairs pair v v' (keeps σ σ fun _ _ => σ.mem) one two (ring a) (inj.trans more) (by linarith only [onto, more, z]) (by linarith only [le, z])
    fun g => SemiconjBy.map (show u * _ = _ * u from ?_) P.φ
  obtain g | _ | _ | _ := g <;> simp only [Setup.restrictedSymbolValue, mul_zero, zero_mul]
  split_ifs with h
  swap; simp
  obtain ⟨m, a, rfl⟩ | ⟨e, k⟩ := rest g h.1
  · exact semi m (by_contra fun n => zero_ne_one (α := ℤ) (by simpa [L.tag_arrow] using congrArg (FreeRing.lift (0 : Λ → ℤ)) (h.2 m n))) a
  rw [e]; exact comm (σ.x g) fun m _ => (em (L.tag m g = 1)).elim (commute_move <| σ.off ·) (k m)

end FormsAsCovers.Summit.Far.Lift.Wider
