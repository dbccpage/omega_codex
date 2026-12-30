import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.CharacterGoingDown
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidModules.Specialization
noncomputable section
namespace ArtinAllFields.EF.Rat.LinkedModules
open Gal RankInduction₂ RankInduction₂.Purity₃ Filter IsLocalRing
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}

theorem going_down {R L k : Type} [CommRing R] [Field k] (M : GeometricPointModule R L) [IsNoetherianRing (R ⧸ RingHom.ker M.g)] [Module.Finite R (Pol R L ⧸ M.ker)]
    {g : R →+* k} {θ : L → k} (r : RegAt (RingHom.ker M.g) (RingHom.ker g)) (h : M.ker ≤ kerOf g θ) {𝔮} (w : Purity₃.Btw (RingHom.ker M.g) 𝔮 (RingHom.ker g))
    (ch : ∀ n : ℕ, (n : R) ∈ 𝔮 → n = 0) : ∃ N : GeometricPointModule R L, N.Simple ∧ RingHom.ker N.g = 𝔮 ∧ M.ker ≤ N.ker ∧ N.ker ≤ kerOf g θ :=
  have := w.prime
  Lo.going_down M r h w.ge w.le (charZero_of_inj_zero fun m z => ch m ((TowerConstituents.ker_gen 𝔮).le ((map_natCast _ _).trans z)))

theorem noRigidModuleMeets_of_intervals {𝔶 : Ideal (𝒰 (OO W) D.K n)} (y : IsBase A 𝔶) {b : ℕ} (fits : b + 2 * D.b ≤ n) : ∀ᶠ S in high A, ∀ (𝔞 : LevelAlphabet 𝔱 S) (ℓ 𝔰 𝔷),
    (∀ c k, c + k ≤ n → Ready 𝔱 A (summand 𝔶 c k) S) →
    (∀ (c k b') (C : Cut k), c + k ≤ n → C.k' = 0 → c + C.c + b' = b → b' + 2 * D.b ≤ C.k →
      ∃ d, 𝔞.IsStep (summand 𝔶 c k) C d b' ∧ Falls 𝔞 ℓ (summand 𝔶 c k) b' C d ∧ Inherits 𝔞 ℓ (summand 𝔶 c k) b' C d) →
    Foot b 𝔶 S 𝔰 → (p : 𝒰 (OO W) D.K n) ∉ 𝔰 → Purity₃.Btw ((zer D b (outside D b)).all (OO W) n S) 𝔷 𝔰 →
    ¬ 𝔞.Bad (summand 𝔶 b (2 * D.b)) 0 (summand 𝔷 b _) → NoRigidModuleMeets 𝔞 ℓ 𝔶 b 𝔷 := by
  induction n using Nat.strong_induction_on generalizing b with | _ n ih =>
  by_cases eq : n = 2 * D.b
  · obtain rfl : b = 0 := by omega
    subst eq
    refine .of_forall fun S 𝔞 ℓ 𝔰 𝔷 r _ _ ch w good M on _ m => good ?_
    rw [summand_self, summand_self]
    exact Lo.bad (TowerConstituents.deep (r 0 0 (by omega))) on.2 m w.prime fun m => ch (w.le m)
  obtain ⟨C, b, e, rfl, f⟩ : ∃ (C : Cut n) (b' : ℕ), C.k' = 0 ∧ C.c + b' = b ∧ b' + 2 * D.b ≤ C.k := by
    obtain _ | b := b
    · exact ⟨⟨n - 1, 0, true, by omega⟩, 0, rfl, rfl, by dsimp only; omega⟩
    · exact ⟨⟨n - 1, 0, false, by omega⟩, b, rfl, add_comm .., by dsimp only; omega⟩
  have l := (cut_le C).1
  filter_upwards [ih C.k (by have := C.sum; omega) (y.summand l) f, Lo.step 𝔱 y e b] with S ih st 𝔞 ℓ 𝔰 𝔷 r H ft ch w good
  have ss {c k} (h : c + k ≤ C.k) : summand (summand 𝔶 C.c C.k) c k = summand 𝔶 (C.c + c) k :=
    summand_summand l h fun j _ => ft.le (ft.ge (Ideal.mem_sup_right (Cond.Eqn.mem (.zero j trivial))))
  have r₀ := r 0 n (by omega)
  obtain ⟨d, h⟩ := H 0 n b C (by omega) e (by omega) f
  rw [summand_self] at r₀ h
  refine st 𝔞 ℓ 𝔰 𝔷 d r₀ (r _ _ l) f h.1 h.2.1 h.2.2 ft ch w (ih 𝔞 ℓ _ _ (fun c k h => ?_) (fun c k b' C' h a b c => ?_) (ft.summand l)
    (by rwa [Ideal.mem_comap, map_natCast]) (Lo.btw_summand l f w) ?_)
  · rw [ss h]; exact r _ _ (by omega)
  · rw [ss h]; exact H _ _ _ _ (by omega) a (by omega) c
  · rwa [ss f, summand_summand l f fun j h => w.ge (Ideal.mem_sup_right (Cond.Eqn.mem (.zero j h)))]

end ArtinAllFields.EF.Rat.LinkedModules
