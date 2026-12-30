import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Dominance.Torus
namespace ArtinSoluble.G
open R Charts
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' L'' : LimitField p} {ι ι' σ B : Type} [CommRing B]
  {χ χ' χ'' η : C.UnitValuedFunctions} {w : ι → Place p} {w' : ι' → Place p} {c : ι → ι} {π : ι' → ι} {v : Place p} {W Z F : Set (Place p)}
variable [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
namespace Ctx
theorem Dominates.refl : C.Dominates L W χ χ := CharacterDominance.dominates_refl
theorem Dominates.trans (h : C.Dominates L W χ χ') (h' : C.Dominates L W χ' χ'') : C.Dominates L W χ χ'' := CharacterDominance.dominates_trans h h'
theorem Dominates.subset (h : C.Dominates L W χ χ') (s : Z ⊆ W) : C.Dominates L Z χ χ' := 
  ⟨fun v m => h.agree v (s m), h.moves, h.reg, fun σ L' η e J k => h.dom σ L' η e J fun x =>
    have ⟨a, b, c, d, t⟩ := k x; ⟨a, b, c, d, fun v m => ⟨s (t v m).1, (t v m).2⟩⟩⟩
theorem Dominates.through (h : C.Dominates L W χ χ') (hL : L ≤ D.K) (le : L' ≤ L) (hv : v ∈ W) : C.Through L' (χ * η) v ↔ C.Through L' (χ' * η) v := by
  constructor <;> exact CharacterDominance.through_congr (le.trans hL) fun g d l => by simp [h.agree v hv g d (le l)]
theorem Dominates.simple (h : C.Dominates L W χ χ') (le : L' ≤ L) (r : C.Reg L' χ') (t : ∀ i, w i ∈ W ∧ C.Through L' χ' (w i)) :
    C.Reg L' χ ∧ (∀ i, C.Through L' χ (w i)) ∧ Dom (C.A L' χ w).uncurry (C.A L' χ' w).uncurry := by
  have hL := r.reached.le_K
  refine ⟨by simpa using h.reg L' le 1 (isFin_one hL) (by simpa), fun i => CharacterDominance.through_congr hL (fun g d l => h.agree _ (t i).1 g d (le l)) (t i).2, ?_⟩
  have := h.dom (Bool × Finset ι) (fun _ => L') (fun _ => 1) (·.1) (fun x => w '' x.2)
  simp only [mul_one] at this
  exact this fun x => ⟨le, isFin_one hL, r, x.2.finite_toSet.image _, by rintro _ ⟨i, -, rfl⟩; exact t i⟩

theorem exists_dominates [Finite σ] [Nonempty σ] (hL : IsFld D L) (hw : Lines D L w c) {χ : σ → C.UnitValuedFunctions}
    (h : ∀ s, C.IsTwist L (χ s) ∧ C.Nondeg L (χ s) ∧ ∀ i, C.Through L (χ s) (w i))
    {M : Set (Place p)} (hM : Bdd M) (sp : ∀ v ∈ M, ¬ Inert D L v ∧ ∀ i, v ∉ (w i).prime L) (hF : Bdd F) :
    ∃ ψ, C.IsTwist L ψ ∧ C.Nondeg L ψ ∧ (∀ s, C.Dominates L (primesOf L (Set.range w)) ψ (χ s)) ∧
      ((∀ s, C.Anti L (χ s)) → C.Anti L ψ) ∧ ((∀ s, C.IsGood L (χ s)) → C.IsGood L ψ) ∧ (∀ v ∈ M, C.Moves L ψ v) ∧
      (∀ v, C.Unr L ψ v ∨ C.Moves L ψ v) ∧ ∀ v ∈ F, v ∉ D.pR → (∀ s, C.Unr L (χ s) v ∧ C.Unr L (χ s) (D.c • v)) → C.Unr L ψ v := by
  choose tw nd th using h
  obtain ⟨o⟩ := ‹Nonempty σ›
  have hK := hL.reached.le_K
  have hW := hw.cSet hL
  have th := fun s => CharacterDominance.through_primes hK (tw s).1 (th s)
  have hS := CharacterDominance.cSet_sym hL (S := {v | ∃ s, ¬ C.Unr L (χ s) v}) ⟨fun g hg v => Exists.imp fun s => CharacterDominance.Mul.stable (tw s).1.map_mul g hg v,
    by rw [Set.setOf_exists, Set.image_iUnion]; exact Set.finite_iUnion fun s => (tw s).1.bdd⟩
  generalize eS : {v | v ∈ {v | ∃ s, ¬ C.Unr L (χ s) v} ∨ D.c • v ∈ {v | ∃ s, ¬ C.Unr L (χ s) v}} = S at hS
  have nS : ∀ v, v ∉ S ↔ ∀ s, C.Unr L (χ s) v ∧ C.Unr L (χ s) (D.c • v) := fun v => by simp [← eS, forall_and]
  have ni : ∀ v, Inert D L v → v ∉ S := fun v i => (nS v).2 fun s => ⟨(tw s).unr v i, (tw s).unr _ (CharacterDominance.inert_c_smul hL i)⟩
  obtain ⟨Q, hQ, ax, mv, pt⟩ := CharacterDominance.master (∀ s, C.Anti L (χ s)) hL hW hS (tw o) tw nd (fun s v n g i l => by rw [((nS v).1 n s).1 g i l, ((nS v).1 n o).1 g i l])
    (fun s v m => CharacterDominance.agree_of_through hK (tw s).1 (tw o).1 (th s v m) (th o v m)) (fun a => ⟨a o, a⟩) (CharacterDominance.bdd_union hF (CharacterDominance.bdd_union hM hS.finite))
  obtain ⟨T, _, _, _, _, γ, hγ⟩ := CharacterDominance.exists_torus hL (∀ s, C.Anti L (χ s)) (CharacterDominance.cSet_union hS hQ).finite (primesOf L (Set.range w))
  obtain ⟨ψ, G⟩ := CharacterDominance.exists_gen hγ.hom (tw o).1
  have has := fun a (k : CharacterDominance.Kind D L _ Q _ a) => hγ.has a (k.mono Set.subset_union_right le_rfl)
  have unr : ∀ v ∉ Q, (∀ s, C.Unr L (χ s) v ∧ C.Unr L (χ s) (D.c • v)) → C.Unr L ψ v := fun v n u => G.unr (u o).1 (hγ.unr v fun m => m.elim ((nS v).2 u) n)
  refine ⟨ψ, G.isTwist (tw o) fun v i => hγ.unr v fun m => m.elim (ni v i) fun m => not_inert hK (.inr (ax v m).2.2.1) i, G.nondeg (nd o),
    fun s => G.dominates (pt hγ.has s) hγ.triv (tw s).1 hQ.finite (fun v m _ => (ax v m).2.2.2 s) fun v r => ?_, fun a => G.anti (a o) hL (hγ.anti a),
    fun gd v n ng => unr v (fun m => ng (ax v m).2.2.1) fun s => ⟨gd s v n ng, gd s _ (by simpa) (mt (D.good_smul D.c_mem_F).1 ng)⟩, fun v m => ?_, fun v => ?_,
    fun v m _ => unr v fun q => (ax v q).1 (.inl m)⟩
  all_goals have mS := fun (m : v ∈ S) => mv (∀ s, C.Anti L (χ s)) v (.inr (.inr m))
                (fun x => (nS v).2 (fun s => ⟨(th s v x).unr, (th s _ (hW.cStable v x)).unr⟩) m) fun i => ni v i m
  · exact (Not.imp_symm (hγ.unr v) r).symm.imp id fun m => (mS m).imp fun a k => ⟨k.1.1, has a k.1, k.2⟩
  · obtain ⟨a, k, n⟩ := mv (∀ s, C.Anti L (χ s)) v (.inr (.inl m)) (by rintro ⟨_, ⟨i, rfl⟩, x⟩; exact (sp v m).2 i x) (sp v m).1
    exact G.moves ((has a k).not_triv n)
  · refine (em (CharacterDominance.Triv L γ v.D)).imp (fun t => G.unr ((nS v).1 (fun m => ?_) o).1 fun g i => t g (v.I_le_D i)) G.moves
    obtain ⟨a, k, n⟩ := mS m
    exact (has a k).not_triv n t
end Ctx
end ArtinSoluble.G
