import Gln.ArtinConjecture.AllFields.Lifts.WordSequenceDefs
import Gln.ArtinConjecture.AllFields.GammaSpaces.CyclicTower.FixedLoci
import Gln.ArtinConjecture.AllFields.GammaSpaces.LadderLimits.Basic
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum.CompletedTowers
open CategoryTheory GammaSpaceModel GammaSpaceModel.Lim
variable {p n : ℕ} [Fact p.Prime] {α κ : Type} [Field κ]
attribute [local irreducible] GammaSpaceModel.H IsTateEquivalence

omit [Fact p.Prime] in
lemma linked_first {I J K G : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K] [SmallCategory G] (u : G ⥤ I) (v : I ⥤ J) (w : I ⥤ K) (X Y)
    (h : Linked p (fun c : ℕ => u ⋙ Prod.sectR c I) ((scalarDiagramRestriction κ ((𝟭 ℕ).prod v)).obj X) ((scalarDiagramRestriction κ ((𝟭 ℕ).prod w)).obj Y)) :
    Linked p (fun _ : Unit => u) ((scalarDiagramRestriction κ v).obj ((scalarDiagramRestriction κ (Prod.sectR (0 : ℕ) J)).obj X)) ((scalarDiagramRestriction κ w).obj ((scalarDiagramRestriction κ (Prod.sectR (0 : ℕ) K)).obj Y)) := by
  have := link_map (v := fun _ : Unit => u) (scalarDiagramRestriction κ (Prod.sectR (0 : ℕ) I)) (fun _ => isMod_restriction _) (fun _ _ _ _ _ t _ => by
    have := t 0
    rw [tateEqv_def] at this ⊢
    exact this) h
  exact this

def first (X : Ladders α p κ n) : Ladder α p κ n where
  X k := (scalarDiagramRestriction κ (Prod.sectR (0 : ℕ) _)).obj (X.X k)
  isMod k h := isMod_restriction _ (X.isMod k h)
  linked k h := linked_first _ _ _ _ _ (X.linked k h)

lemma isFunctions_of_closure {W R Γ : Type} [CommRing W] [CommRing R] [CommGroup Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {φ : W →+* R}
    {Λ : Set Γ} {M} (h : Tr.IsFunctions φ ((Subgroup.closure Λ).topologicalClosure : Set Γ) M) : Tr.IsFunctions φ Λ M := by
  obtain ⟨e, a, b, c⟩ := h
  refine ⟨e, a, b.trans (Set.ext fun f => and_congr_right fun lc =>
    ⟨fun h l m => h l (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure m)), fun h l m x => ?_⟩), c⟩
  refine closure_minimal (fun l m => ?_) ((lc.comp_continuous (continuous_mul_const x)).isClosed_fiber (f x)) m
  show f (l * x) = f x
  induction m using Subgroup.closure_induction generalizing x with
  | mem l m => exact h l m x
  | one => rw [one_mul]
  | mul _ _ _ _ a b => rw [mul_assoc, a, b]
  | inv _ _ a => rw [← a, mul_inv_cancel_left]

variable [CharP κ p] [PerfectRing κ p] [Finite α]

lemma teichRoot_pow (j : ℕ) (b : κˣ) : Tr.teichRoot p κ j (b ^ p ^ j) = Tr.teich p κ b := by
  induction j with
  | zero => simp [Tr.teichRoot]
  | succ j ih =>
    refine Eq.trans ?_ ih
    refine congrArg ((WittVector.frobeniusEquiv p κ).symm ^ j) ((WittVector.frobeniusEquiv p κ).symm_apply_eq.2 ?_)
    show WittVector.teichmuller p _ = WittVector.frobenius (WittVector.teichmuller p _)
    rw [WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller, pow_succ, pow_mul]; rfl

theorem exists_tower (odd : p ≠ 2) (X : Ladders α p κ n) (j : ℕ) : ∃ T : Tr.Tower p κ n (Lat.rot α (p ^ n) (.ofAdd 1)), ∀ k ≤ n,
    ∀ {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {ν} {K : ℕ → Set Γ} {I} (Λ : Set Γ), GaloisLifts.IsLayers X j k ν K I →
      K 0 = (Subgroup.closure Λ).topologicalClosure → T.IsLayer (Ideal.Quotient.mk (Ideal.span {(p : WittVector p κ) ^ j})) k ν Λ I := by
  obtain ⟨T, hT⟩ := (first X).exists_tower odd
  refine ⟨T, fun k l Γ _ _ _ ν K I Λ ⟨M, d, fn, _, low, hom⟩ hK => ?_⟩
  obtain ⟨N, hN⟩ := hT k l
  obtain ⟨low', hom'⟩ := hN j _ _ Ideal.Quotient.mk_surjective Ideal.mk_ker
  refine ⟨M.obj 0, d + N, isFunctions_of_closure (hK ▸ fn 0), fun i h => (lt_or_ge i N).elim (low' i) fun g => ?_, fun i => ?_⟩
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' g
    obtain ⟨e, -⟩ := hom' i
    exact e.toEquiv.subsingleton_congr.1 (low 0 i (by omega))
  · rw [← add_assoc]
    obtain ⟨e, he⟩ := hom' (i + d)
    obtain ⟨f, hf⟩ := hom i
    refine ⟨e.symm.trans (f 0), fun b t => e.surjective.forall.2 fun x => ?_⟩
    have := he t (b ^ p ^ (n - k)) x
    beta_reduce at this
    rw [teichRoot_pow] at this
    rw [← this, AddEquiv.trans_apply, AddEquiv.trans_apply, e.symm_apply_apply, e.symm_apply_apply]
    refine (hf le_rfl t b x).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ((M ⋙ Tor _ i).map_id 0) _) _

end ArtinAllFields.SphereSpectrum.CompletedTowers
