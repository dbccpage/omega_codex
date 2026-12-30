import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.WordLifts

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Finset Robustness.Ranks
open GaussianFoundations.Laurent (OpField)
open Grand.Limit (Divisors)
open Grand.GradedComplexes (Kills)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Lift (Frac numbers huge)
open Lift.Wider (widen Under HoldsOnQuotients localRule)
open Lift.Worlds (ruleOf)
open _root_.FormsAsCovers.Summit.Far.Wide (IsGood ActsByAnnihilator Fills)
open scoped Grand.GradedComplexes NNReal FormsAsCovers.Summit.Far.Cone

variable {P P' ι K Φ κ B I E : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] {d d' n L : ℕ} [NeZero d'] {X : Summit.Model P d} {X' : Summit.Model P' d'}
  {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} {k : f.lines.Fits H H'} [OpField K] [OpField Φ] [Grand.Variety.Consts K Φ]
  [Grand.Variety.Serves K Φ] {D : Degrees K Φ} {Q : Set GaussianFoundations.Site} [Fintype κ] {a : ℕ → ℝ} {c ε C : ℝ}

local notation "𝐀" => X'.self.all.rich H'

theorem abs_rank_le {N : Type} {𝒱 : FormsAsCovers.Bound.Flat.Values} [AddCommGroup N] [Module 𝒱.R N] {W U : Words.Pair N 𝒱} {x} {e : ℝ} (le : W ≤ U) (p : x ∈ W.ring) (q : x ∈ U.ring)
    (onto : Words.codim (Words.Pair.incl le) ≤ e) (short : W.space.len ≤ U.space.len + 4 * e) : |rank (onPairs U U x) - rank (onPairs W W x)| ≤ 5 * e := by
  have comm : U.act x ∘ₗ Words.Pair.incl le = Words.Pair.incl le ∘ₗ W.act x := LinearMap.ext fun v => by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact (Words.Pair.act_cls q ⟨v, le.1 v.2⟩).trans (congrArg (Words.Pair.incl le) (Words.Pair.act_cls p v)).symm
  rw [rank_onPairs, rank_onPairs]
  generalize Words.Pair.incl le = f, U.act x = b, W.act x = a at *
  have one := comm ▸ Words.codim_comp f b; have two := (Words.codim_comp a f).2; have pos := Words.codim_nonneg f
  have ker := W.space.dim_mono (LinearMap.ker_le_ker_comp a f); have u := Words.codim_eq (f ∘ₗ a); have v := Words.codim_eq a
  unfold Words.codim at *
  exact abs_le.2 ⟨by linarith [one.1], by linarith [one.2]⟩

theorem isGood_of_tight {V 𝔽 Φ' : Type} [Fintype V] [OpField 𝔽] [OpField Φ'] [Grand.Variety.Consts K Φ'] [Grand.Variety.Serves K Φ'] {Λ : Degrees K Φ'} {sec : V → V → AddSubgroup 𝔽}
    {F : D.Frame sec} {A A' : Subring Φ'} {M : Words.Lat Λ} {e : ℝ≥0} {s 𝓒 𝓓 : Set Φ} (t : Λ.IsTame A) (tight : M.Tight A e) (fills : Fills A' M e) (ψ : Φ →+* Φ') (norm : ∀ x, ‖ψ x‖ = ‖x‖)
    (le : F.ring ≤ A.comap ψ) (sub : ∀ x ∈ s, ψ x ∈ A ⊓ A') (sends : ∀ x ∈ 𝓒, ψ x ∈ regulars Λ) (dead : ∀ x ∈ 𝓓, ψ x ∈ Submonoid.center Φ' ∧ M.hi ≤ M.lo.comap (M.φ (ψ x))) :
    IsGood 𝓒 F s 𝓓 M.base.space.len (3 * (3 * e)) (M.φ.comp ψ) (M.pair t) := by
  refine ⟨⟨(sends_pair t M <| le ·), M.span A (M.row 0), ne_top_of_le_ne_top (M.span_ne t le_rfl) (QuaternionForms.Gauge.mono_left _ (times_le.2 fun _ m _ => mem_word (φ := M.φ) (A := A) (le m))),
    (congrArg (fun Z => Words.length _ Z _) (M.span_hi _)).trans (M.span_sup ..)⟩, fun x m => ?_, fun x m => ?_, fun x m => kills_pair (x := ⟨_, (dead x m).1⟩) t (dead x m).2⟩
  swap; · have := M.mem_ring t (.inr ⟨(sends x m).2, fun a _ => (Submonoid.mem_center_iff.1 (sends x m).1 a).symm⟩); exact ⟨this.1, this.2⟩
  have t' : Λ.IsTame (A ⊓ A' : Subring Φ') := fun e p => (t e p).imp fun _ l _ _ _ _ _ G φ Z => (G.mono_left (times_mono (fun _ => And.left) le_rfl)).trans (l G φ Z)
  replace fills := fills.mono (inf_le_right (a := A)) le_rfl
  have less (Z) : M.span (A ⊓ A') Z ≤ M.span A Z := QuaternionForms.Gauge.closure_mono _ (times_le.2 fun _ m _ => mem_times m.1)
  have pair : M.pair t' ≤ M.pair t := ⟨less _, less _⟩
  have close := (fills.tight fun _ _ => rfl).close t'
  have near := abs_rank_le (e := e) pair (M.mem_ring t' (.inl (sub x m))) (M.mem_ring t (.inl (sub x m).1)) ((Words.Pair.codim_incl pair).trans_le <|
    ENNReal.toReal_le_of_le_ofReal e.2 <| (QuaternionForms.Gauge.anti_right _ (sup_le_sup_right close.1.1 _)).trans (tight.coker M.between_hi))
    (by have a := abs_le.1 (tight.close t).len; have b := abs_le.1 close.len; linarith only [a.1, a.2, b.1, b.2])
  rw [IsGeneric, ← norm]
  exact ((abs_sub_le ..).trans (add_le_add near (fills.generic (fun _ _ => rfl) le_rfl t' (sub x m)))).trans (by linarith only [e.coe_nonneg])

open GaussianFoundations.Laurent.Ser renaming C → constant

set_option maxHeartbeats 1600000 in
theorem Pairing.IsGlobal.simple {c S e : ℝ≥0} {π : Line.Pairing κ I E n L k D Q a c ε} {𝔠 : Subring Φ} {Θ 𝓓 v j η} (h : π.IsGlobal (𝔠 ∩ Submonoid.center Φ) 𝓓)
    (p : HasRounds ι d d' L n C) (pos : 0 ≤ C) (far : (numbers d').N < L ∧ L ≤ n) (cone : Cone.Contracted Θ 𝔠 v π.top) (w : κ → B → ℤ) (J b part)
    {M : Words.Lat (Cone.degrees (Cone.coarse D v) Θ)} (small : ε * M.base.space.len ≤ 3 * e)
    (each : ∀ o ∈ (range j).powerset.insertNone, Fills ((Wide.rings b π.low.ring o).map constant.toRingHom) M e ∧ M.Tight ((Wide.rings b π.top.ring o).map constant.toRingHom) e)
    (dead : ∀ x ∈ 𝓓, x ∈ Submonoid.center Φ ∧ M.hi ≤ M.lo.comap (M.φ (constant x))) (big : 3 * (Fintype.card κ * huge d') ≤ S) (le : pencilLiftConstant κ d' L a * (8 * C + 2) * (3 * e) ≤ η) :
    (cone.letters.setup J b part).Simple (ruleOf π.far w) η c S j M ∧
      IsGood (𝔠 ∩ Submonoid.center Φ) π.F' π.ρ'.list 𝓓 M.base.space.len (3 * (3 * e)) (M.φ.comp constant.toRingHom) (M.pair cone.letters.isRing.tame) := by
  have less : e ≤ η := le_trans (by grw [← one_le_pencilLiftConstant (K := κ) (r := d') (L := L) a, ← pos]; linarith only [e.coe_nonneg]) le
  have list (x) (m : x ∈ π.ρ'.list) : x ∈ π.top.ring ∧ x ∈ π.low.ring := ⟨π.top_eq.1.ge (π.ρ'.list_subset (k.ample (Y := X.self) π.long.2.ample) m),
    π.low_eq.1.ge (π.ρ.list_subset (k.ample (Y := X.self) π.long.1.ample) (π.list.le m))⟩
  have good {A A' : Subring _} (t tight) (fills : Fills A' M e) (i) (ψ : Φ →+* _) (eq : ∀ x, ψ x = constant (QuaternionForms.move i x)) (top : π.top.ring ≤ A.comap ψ) (low : π.low.ring ≤ A'.comap ψ) :=
    isGood_of_tight (F := π.F') (s := π.ρ'.list) (𝓒 := 𝔠 ∩ Submonoid.center Φ) (𝓓 := 𝓓) t tight fills ψ (fun x => by obtain ⟨γ, e⟩ := QuaternionForms.exists_move_eq i x; rw [eq, e]; simp)
      (π.top_eq.1.ge.trans top) (fun x m => (list x m).imp (@top _) (@low _))
      (fun x m => by rw [eq, Wide.move_central m.2]; exact ⟨Wide.central_map _ m.2, cone.toAreTwists.mem _ ⟨x, m.1, rfl⟩⟩)
      fun x m => by rw [eq, Wide.move_central (dead x m).1]; exact (dead x m).imp_left (Wide.central_map _)
  obtain ⟨fills, tight⟩ := each none (by simp)
  have first := good cone.letters.isRing.tame tight fills (.refl _) constant.toRingHom (fun x => congrArg constant (by simp)) (fun x m => ⟨x, m, rfl⟩) (fun x m => ⟨x, m, rfl⟩)
  have near := abs_sub_le_iff.1 ((h.far_word w p pos far M.base.space.len_nonneg small first).1.trans le)
  have all (s) (l : s ⊆ range j) : M.Tight (s.sup (cone.letters.rings b)) e := cone.rings_eq b s ▸ (each (some s) (by simpa using l)).2
  refine ⟨⟨fun s l => (all s l).weaken less, tight.weaken less, sub_le_iff_le_add'.1 near.1, sub_le_comm.1 near.2, fun s l m i => ?_⟩, first⟩
  have sites : (π.low.setup J b part).J m = (π.top.setup J b part).J m := congrArg (Function.Embedding.trans · _) π.shared.1.symm
  have word := h.far_word w p pos far M.base.space.len_nonneg small <| good ((cone.letters.setup J b part).rings s).tame (all s l) (each (some s) (by simpa using l)).1 _
    ((QuaternionForms.moveHom ((π.top.setup J b part).J m)).comp constant.toRingHom) (Cone.moveHom_C _)
    (fun x k => (cone.rings_eq b s).ge ⟨_, s.le_sup (f := π.top.rings b) i ((π.top.setup J b part).moved m x k), (Cone.moveHom_C ..).symm⟩)
    fun x k => ⟨_, s.le_sup (f := π.low.rings b) i (sites ▸ (π.low.setup J b part).moved m x k :), (Cone.moveHom_C ..).symm⟩
  simp only [(cone.letters.setup J b part).arr]
  exact word.2.1.weaken (by positivity) ((abs_nonneg _).trans word.1) (by rwa [Lift.Worlds.ruleOf_C]) le

end FormsAsCovers.Summit.Far.Line
