import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part07

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.S
open Module Function
theorem exists_factor_on_submodule_of_ker {k U A E : Type} [Field k] [AddCommGroup U] [Module k U] [AddCommGroup A] [Module k A] [AddCommGroup E] [Module k E] (φ : U →ₗ[k] A) (W : Submodule k U) (j : U →ₗ[k] E) (h : ∀ w ∈ W, φ w = 0 → j w = 0) :
    ∃ j' : A →ₗ[k] E, ∀ w ∈ W, j' (φ w) = j w := by
  obtain ⟨σ, hσ⟩ := (φ ∘ₗ W.subtype).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨j', e⟩ := LinearMap.exists_extend (j ∘ₗ W.subtype ∘ₗ σ)
  refine ⟨j', fun w m => (LinearMap.congr_fun e ⟨_, ⟨w, m⟩, rfl⟩).trans (sub_eq_zero.1 ((map_sub j _ _).symm.trans (h _ (sub_mem (σ _).2 m) ?_)))⟩
  rw [map_sub, sub_eq_zero]
  exact congrArg Subtype.val (LinearMap.congr_fun hσ ⟨_, ⟨w, m⟩, rfl⟩)
theorem twoPieceStatement_holds : TwoPieceStatement := by
  intro p _ E V A _ _ _ _ _ _ φ G d G' d' inj h n W j hW
  have key : ∀ i (W : Submodule ℚ_[p] (Fin n → V)), (∀ w ∈ W, d ∘ w ∈ W ∧ ∀ a ∈ G, a.2 ∘ w ∈ W ∧ j (a.2 ∘ w) = a.1 (j w)) → (∀ w ∈ W, φ i ∘ w = 0 → j w = 0) → ∀ w ∈ W, j w = 0 := fun i W hW z w m => by
    obtain ⟨j', e⟩ := exists_factor_on_submodule_of_ker ((φ i).compLeft (Fin n)) W j z
    refine (e w m).symm.trans ((h i).2.2.2 n (W.map ((φ i).compLeft (Fin n))) j' ?_ _ ⟨w, m, rfl⟩)
    rintro _ ⟨w, m, rfl⟩
    refine ⟨⟨_, (hW w m).1, funext fun l => LinearMap.congr_fun (h i).1 (w l)⟩, fun b o => ?_⟩
    obtain ⟨a, u, v, x⟩ := (h i).2.2.1 b o
    have y : (φ i).compLeft (Fin n) (a.2 ∘ w) = b.2 ∘ (φ i).compLeft (Fin n) w := funext fun l => LinearMap.congr_fun x (w l)
    exact ⟨⟨_, ((hW w m).2 a u).1, y⟩, by rw [← y, e _ ((hW w m).2 a u).1, e w m, ((hW w m).2 a u).2, v]⟩
  refine key 0 W hW fun w m z => key 1 (W ⊓ ((φ 0).compLeft (Fin n)).ker) (fun w ⟨m, z⟩ => ⟨⟨(hW w m).1, funext fun l => (LinearMap.congr_fun (h 0).1 (w l)).trans ((congrArg (d' 0) (congrFun z l)).trans (map_zero _))⟩,
    fun a u => ⟨⟨((hW w m).2 a u).1, funext fun l => (h 0).2.1 a u _ (congrFun z l)⟩, ((hW w m).2 a u).2⟩⟩) (fun w ⟨_, x⟩ y => ?_) w ⟨m, z⟩
  rw [show w = 0 from funext fun l => inj _ (Fin.forall_fin_two.2 ⟨congrFun x l, congrFun y l⟩), map_zero]
theorem noPairEquivariantMap_of_first_power {p : ℕ} [Fact p.Prime] {E V : Type} [AddCommGroup E] [Module ℚ_[p] E] [AddCommGroup V] [Module ℚ_[p] V] {G : Set (End ℚ_[p] E × End ℚ_[p] V)} {d : End ℚ_[p] V}
    (H : ∀ (W : Submodule ℚ_[p] V) (j : V →ₗ[ℚ_[p]] E), (∀ w ∈ W, d w ∈ W ∧ ∀ a ∈ G, a.2 w ∈ W ∧ j (a.2 w) = a.1 (j w)) → ∀ w ∈ W, j w = 0) : NoPairEquivariantMap G d := by
  classical
  intro n W j hW
  suffices ∀ S : Finset (Fin n), ∀ w ∈ W, (∀ l ∉ S, w l = 0) → j w = 0 from fun w m => this Finset.univ w m (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun w _ z => by rw [show w = 0 from funext fun l => z l (by simp), map_zero]
  | insert a S _ I =>
    intro w m z
    obtain ⟨j', e⟩ := exists_factor_on_submodule_of_ker (LinearMap.proj a) (W ⊓ .pi {l | l ∉ insert a S} ⊥) j fun w ⟨m, z⟩ x => I w m fun l o => (eq_or_ne l a).elim (· ▸ x) fun y => z l (by simp [o, y])
    refine (e w ⟨m, z⟩).symm.trans (H ((W ⊓ .pi {l | l ∉ insert a S} ⊥).map (LinearMap.proj a)) j' ?_ _ ⟨w, ⟨m, z⟩, rfl⟩)
    rintro _ ⟨w, ⟨m, z⟩, rfl⟩
    have s : ∀ x : End ℚ_[p] V, x ∘ w ∈ W → x ∘ w ∈ W ⊓ .pi {l | l ∉ insert a S} ⊥ := fun x o => ⟨o, fun l u => (congrArg x (z l u)).trans (map_zero x)⟩
    exact ⟨⟨_, s _ (hW w m).1, rfl⟩, fun b u => ⟨⟨_, s _ ((hW w m).2 b u).1, rfl⟩, (e _ (s _ ((hW w m).2 b u).1)).trans (((hW w m).2 b u).2.trans (congrArg b.1 (e w ⟨m, z⟩).symm))⟩⟩
end ProPGrothendieck.MotivicMarkedExtensions.S
