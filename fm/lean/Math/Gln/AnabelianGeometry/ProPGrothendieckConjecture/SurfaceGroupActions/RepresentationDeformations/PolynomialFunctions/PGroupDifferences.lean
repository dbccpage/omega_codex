import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.FrattiniTrivialAction

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
def killedByDifferences {K F M : Type} [CommRing K] [Group F] [AddCommGroup M] [Module K M] (ρ : Representation K F M) : ℕ → Submodule K M
  | 0 => ⊥
  | n + 1 => ⨅ x, (killedByDifferences ρ n).comap (ρ x - 1)
theorem exists_prod_rep_sub_one_eq_zero (p : ℕ) [Fact p.Prime] {F M : Type} [Group F] [Finite F] (hF : IsPGroup p F) [AddCommGroup M] [Module (ZMod p) M] [Finite M] (ρ : Representation (ZMod p) F M) :
    ∃ n, ∀ l : List F, l.length = n → (l.map (ρ · - 1)).prod = 0 := by
  have mem : ∀ n f, f ∈ killedByDifferences ρ (n + 1) ↔ ∀ x, ρ x f - f ∈ killedByDifferences ρ n := fun n f => by simp [killedByDifferences]
  have mo : Monotone (killedByDifferences ρ) := monotone_nat_of_le_succ fun n => by
    induction n with
    | zero => exact bot_le
    | succ n ih => exact fun f m => (mem _ _).2 fun x => ih ((mem _ _).1 m x)
  have inv : ∀ n x, killedByDifferences ρ n ≤ (killedByDifferences ρ n).comap (ρ x) := fun n x f m => by
    cases n with
    | zero => simp [killedByDifferences, show f = 0 from m]
    | succ n => simpa using add_mem (mo n.le_succ ((mem _ _).1 m x)) m
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.2 (inferInstance : IsNoetherian (ZMod p) M) ⟨_, mo⟩
  have top : killedByDifferences ρ n = ⊤ := by
    by_contra ne
    have := Submodule.Quotient.nontrivial_iff.2 ne
    let _ : MulAction F (M ⧸ killedByDifferences ρ n) := MulAction.compHom _ (ρ.quotient _ (inv n))
    have : Finite (M ⧸ killedByDifferences ρ n) := Quotient.finite _
    obtain ⟨b, b1, b2⟩ := hF.exists_fixed_point_of_prime_dvd_card_of_fixed_point (M ⧸ killedByDifferences ρ n) (a := 0) (by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
      exact dvd_pow_self _ Module.finrank_pos.ne') fun x => map_zero (ρ.quotient _ (inv n) x)
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    refine b2 ((Submodule.Quotient.mk_eq_zero _).2 ?_).symm
    rw [show killedByDifferences ρ n = killedByDifferences ρ (n + 1) from hn _ n.le_succ, mem]
    exact fun x => (Submodule.Quotient.eq _).1 (b1 x)
  have key : ∀ l : List F, ∀ f ∈ killedByDifferences ρ l.length, (l.map (ρ · - 1)).prod f = 0 := fun l => by
    induction l using List.reverseRecOn with
    | nil => exact fun f m => m
    | append_singleton l x ih =>
      intro f m
      rw [List.length_append, List.length_singleton, mem] at m
      simpa using ih _ (m x)
  exact ⟨n, fun l e => LinearMap.ext fun f => key l f (by rw [e, top]; trivial)⟩
def functionTranslationRep (K F : Type) [CommRing K] [Group F] : Representation K F (F → K) where
  toFun x := LinearMap.funLeft K K (x⁻¹ * ·)
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [mul_assoc]
theorem dl_eq_prod_functionTranslationRep_sub_one {K F : Type} [CommRing K] [Group F] (l : List F) (f : F → K) : IteratedDifference₂ l f = ((l.map (·⁻¹)).map (functionTranslationRep K F · - 1)).prod f := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, Module.End.mul_apply, ← ih]
    funext y
    simp [IteratedDifference₂, functionTranslationRep]
theorem exists_iteratedDifference_eq_zero_of_isPGroup (p : ℕ) [Fact p.Prime] (F : Type) [Group F] [Finite F] (hF : IsPGroup p F) : ∃ n, ∀ (f : F → ZMod p) (l : List F), l.length = n → IteratedDifference₂ l f = 0 := by
  obtain ⟨n, h⟩ := exists_prod_rep_sub_one_eq_zero p hF (functionTranslationRep (ZMod p) F)
  exact ⟨n, fun f l e => by rw [dl_eq_prod_functionTranslationRep_sub_one, h _ (by simpa)]; rfl⟩
end ProPGrothendieck.SurfaceGroupOuterActions.C
