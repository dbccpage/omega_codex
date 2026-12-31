import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Dominance.GenericCoefficient
noncomputable section
namespace ArtinSoluble.G.CharacterDominance
open Iwasawa
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {C : Ctx D} {L L' : LimitField p} {v : Place p} {S W Q F : Set (Place p)} {g : 𝔾 p}
  {R : Subalgebra C.X.Λ C.O} {B T ι σ : Type} [CommRing B] [CommGroup T] [TopologicalSpace T] [IsFiniteZpModule p T] [IsMulTorsionFree T]
  {χ χ₀ ψ η : C.UnitValuedFunctions} {γ : 𝔾 p → T} {ρ θ : T →* C.Oˣ} {j : Iwasawa R T →+* C.O} {w : ι → Place p}

theorem dom_of_spec {x y : σ → B} (h : ∀ a : B, Spec (fun s => Ideal.Quotient.mk (.span {a}) (x s)) fun s => Ideal.Quotient.mk (.span {a}) (y s)) : Dom x y := fun f =>
  Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ((map_aeval_int₂ _ _ f).trans (h _ f ((map_aeval_int₂ _ _ f).symm.trans (Ideal.Quotient.mk_singleton_self _)))))

theorem spec_of_tends_coeff (G : C.GenericOver R fun t => θ t) (i : C.O →+* B) {x : σ → C.O} {y : σ → B} (k : σ → ℕ)
    (h : ∀ R₁ j, R ≤ R₁ → C.Gauss R₁ (fun t => θ t) j → ∃ F : Iwasawa R₁ T →+* PowerSeries B, (∀ a, F (algebraMap R₁ _ a) = .C (i a)) ∧
      ∀ s, (∀ z : C.Oˣ, z ^ (2 * p ^ k s) = 1 → (z : C.O) ∈ R₁) → (x s, y s) ∈ tends j F) : Spec (fun s => i (x s)) y := by
  classical
  intro f
  obtain ⟨n, e, -, f, rfl⟩ := f.exists_fin_rename
  have pos : ∀ k, 0 < 2 * p ^ k := fun k => NeZero.pos _
  obtain ⟨R₁, j, le, m, G⟩ := G (Finset.univ.biUnion fun a => Polynomial.nthRootsFinset (2 * p ^ k (e a)) 1) fun z hz => by
    obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.1 hz
    exact .of_pow (pos (k (e a))) (by rw [(Polynomial.mem_nthRootsFinset (pos _) _).1 ha]; exact isIntegral_one)
  obtain ⟨F, FA, h⟩ := h R₁ j le G
  rw [MvPolynomial.aeval_rename, MvPolynomial.aeval_rename]
  exact spec_of_tends i (fun r z => gauss_kill G (PowerSeries.C.comp i) F FA (by simp [z])) (fun a => h (e a) fun z hz =>
    m z (Finset.mem_biUnion.2 ⟨a, by simp, (Polynomial.mem_nthRootsFinset (pos _) _).2 (congrArg Units.val hz)⟩)) f

theorem through_congr (hL : L ≤ D.K) (e : ∀ g ∈ v.D, g ∈ L → ψ g = χ g) (t : C.Through L χ v) : C.Through L ψ v :=
  have f := (Ctx.mark_isDeep (C := C) hL t.line t.unram).isFrob
  ⟨t.line, t.unram, fun g i l => (e g (v.I_le_D i) l).trans (t.unr g i l), by rw [e _ f.mem_D f.mem, t.eq]⟩

theorem dominates_refl : C.Dominates L W χ χ := ⟨fun _ _ _ _ _ => rfl, fun _ => id, fun _ _ _ _ => id, fun _ _ _ _ _ _ _ => dvd_rfl⟩

theorem dominates_trans (h : C.Dominates L W ψ χ) (h' : C.Dominates L W χ χ₀) : C.Dominates L W ψ χ₀ where
  agree v hv g d l := (h.agree v hv g d l).trans (h'.agree v hv g d l)
  moves v := h.moves v ∘ h'.moves v
  reg L' le η f := h.reg L' le η f ∘ h'.reg L' le η f
  dom σ L' η e J k f := (h.dom σ L' η e J (fun s => have ⟨le, fi, r, fJ, t⟩ := k s
    ⟨le, fi, h'.reg _ le _ fi r, fJ, fun v hv => ⟨(t v hv).1, through_congr r.reached.le_K (fun g d l => by simp [h'.agree v (t v hv).1 g d (le l)]) (t v hv).2⟩⟩) f).trans
    (h'.dom σ L' η e J k f)

def Has (L : LimitField p) (γ : 𝔾 p → T) (a : 𝔾 p → ℤ_[p]) : Prop := ∃ l : T →* Multiplicative ℤ_[p], ∀ g ∈ L, l (γ g) = .ofAdd (a g)
def IsPointOfTwistFamily (L : LimitField p) (γ : 𝔾 p → T) (χ₀ χ : C.UnitValuedFunctions) : Prop := ∃ ρ : T →* C.Oˣ, HasSmallValues ρ ∧ ∀ g ∈ L, χ g = χ₀ g * ρ (γ g)
structure Gen (L : LimitField p) (γ : 𝔾 p → T) (χ₀ ψ : C.UnitValuedFunctions) : Prop where
  hom : Hom L γ
  out : ∃ R, ∃ θ : T →* C.Oˣ, C.GenericOver R (fun t => θ t) ∧ (∀ g ∈ L, (χ₀ g : C.O) ∈ R) ∧ ∀ g ∈ L, ψ g = χ₀ g * θ (γ g)

theorem on_self : IsPointOfTwistFamily L γ χ χ := ⟨1, hasSmallValues_one, by simp⟩
theorem Has.not_triv {a H} (h : Has L γ a) (n : ∃ g ∈ H ⊓ L.toSubgroup, a g ≠ 0) : ¬ Triv L γ H := fun t => by
  obtain ⟨l, e⟩ := h
  obtain ⟨g, m, n⟩ := n
  exact n (by simpa [t g m.1 m.2] using (e g m.2).symm)

theorem exists_gen (k : Hom L γ) (h : C.IsChar L χ) : ∃ ψ, Gen L γ χ ψ := by
  obtain ⟨R, s, m⟩ := char_mem h
  obtain ⟨θ, G⟩ := exists_genericOver T s
  exact ⟨_, k, R, θ, G, m, fun _ _ => rfl⟩

namespace Gen
variable (h : Gen L γ χ₀ ψ)
include h
theorem above (o : IsPointOfTwistFamily L γ χ₀ χ) : ∃ (R : Subalgebra C.X.Λ C.O) (j : Iwasawa R T →+* C.O) (ρ θ : _), Above L χ χ₀ ψ γ ρ θ j := by
  obtain ⟨k, R, θ, G, m, e⟩ := h
  obtain ⟨ρ, s, e'⟩ := o
  obtain ⟨R₁, j, le, -, G⟩ := G ∅ (by simp)
  exact ⟨R₁, j, ρ, θ, k, G, s, fun g l => le (m g l), e, e'⟩
theorem agree (o : IsPointOfTwistFamily L γ χ₀ χ) (hg : g ∈ L) (e : γ g = 1) : ψ g = χ g := have ⟨_, _, _, _, a⟩ := h.above o; a.agree hg e
theorem moves (n : ¬ Triv L γ v.D) : C.Moves L ψ v := have ⟨_, _, _, _, a⟩ := h.above on_self; a.moves (.inl n)
theorem nondeg : C.Nondeg L χ₀ → C.Nondeg L ψ := have ⟨_, _, _, _, a⟩ := h.above on_self; a.nondeg
theorem unr (u : C.Unr L χ₀ v) (t : Triv L γ v.I) : C.Unr L ψ v := fun g i l => (h.agree on_self l (t g i l)).trans (u g i l)
theorem isChar (c : C.IsChar L χ₀) : C.IsChar L ψ := by
  obtain ⟨k, R, θ, G, m, e⟩ := h
  obtain ⟨S, f, pt⟩ := c.mul ((generic_small G).isChar k).1
  exact ⟨S, f, { pt with eq := fun g l => (pt.eq g l).trans (congrArg Units.val (e g l).symm) }⟩
theorem isTwist (c : C.IsTwist L χ₀) (u : ∀ v, Inert D L v → Triv L γ v.I) : C.IsTwist L ψ := by
  obtain ⟨R, θ, G, m, e⟩ := h.out
  exact ⟨h.isChar c.1, (c.mul ((generic_small G).isTwist h.hom u)).torus.imp fun S s => ⟨s.1, fun g l o => (e g l).trans (s.2 g l o)⟩, fun v i => h.unr (c.unr v i) (u v i)⟩
theorem anti (a : C.Anti L χ₀) (hL : IsFld D L) (c : ∀ g ∈ L, γ (D.c * g * D.c⁻¹) = (γ g)⁻¹) : C.Anti L ψ := fun g l => by
  obtain ⟨R, θ, G, m, e⟩ := h.out
  rw [e g l, e _ (hL.conj_mem g l), a g l, c g l, map_inv, mul_inv]

theorem dominates₁ (o : IsPointOfTwistFamily L γ χ₀ χ) (tr : ∀ v ∈ W, Triv L γ v.D) (c : C.IsChar L χ) (mv : ∀ v ∉ D.pR, Triv L γ v.I ∨ C.Moves L χ v) : C.Dominates L W ψ χ := by
  obtain ⟨_, _, _, _, a⟩ := h.above o
  obtain ⟨k, R, θ, G, m, e⟩ := h
  obtain ⟨ρ, sρ, e'⟩ := o
  have ab : ∀ {R₁ j}, R ≤ R₁ → C.Gauss R₁ (fun t => θ t) j → Above L χ χ₀ ψ γ ρ θ j := fun le G => ⟨k, G, sρ, fun g l => le (m g l), e, e'⟩
  have mv' : ∀ L' ≤ L, ∀ η, C.IsFin L' η → ∀ v ∉ D.pR, Triv L' γ v.I ∨ C.Moves L' (χ * η) v := fun L' le η f v n =>
    (mv v n).imp (fun t g i l => t g i (le l)) (Ctx.IsChar'.moves_iff (.inl c) le f).2
  have reg : ∀ L' ≤ L, ∀ η, C.IsFin L' η → C.Reg L' (χ * η) → C.Reg L' (ψ * η) := fun L' le η f r => by
    obtain ⟨n, hn⟩ := f.2
    have pos : 0 < 2 * p ^ n := NeZero.pos _
    obtain ⟨R₁, j, l, m, G⟩ := G (Polynomial.nthRootsFinset (2 * p ^ n) 1) fun z hz => .of_pow pos (by rw [(Polynomial.mem_nthRootsFinset pos _).1 hz]; exact isIntegral_one)
    exact ((ab l G).ext le fun g l => m _ ((Polynomial.mem_nthRootsFinset pos _).2 (congrArg Units.val (hn g l)))).reg r (mv' L' le η f)
  refine ⟨fun v hv g d l => a.agree l (tr v hv g d l), fun v m => a.moves (.inr m), reg, fun σ L' η t J hs => ?_⟩
  choose le fi r fJ th using hs
  choose n hn using fun s => (fi s).2
  suffices ∀ (B : Type) [CommRing B] (i : C.O →+* B), Spec (fun s => i (C.coef (L' s) (ψ * η s) (t s) (J s))) fun s => i (C.coef (L' s) (χ * η s) (t s) (J s)) from
    dom_of_spec fun _ => this _ _
  refine fun B _ i => spec_of_tends_coeff G i n fun R₁ j l G => ?_
  obtain ⟨ev, hev⟩ := sρ.ev G.base
  refine ⟨PowerSeries.C.comp (i.comp ev), by simp [hev.alg], fun s hz => ?_⟩
  have ps := isPrimeSet_primesOf (L' s).toSubgroup ((fJ s).image _)
  obtain ⟨N, w, hw⟩ := ps.exists_reps
  have eq : ∀ χ, C.A (L' s) χ w (t s) .univ = C.coef (L' s) χ (t s) (J s) := fun χ => by
    unfold Ctx.A Ctx.coef; congr 2; ext v; constructor
    · rintro ⟨_, ⟨i, -, rfl⟩, g, hg, rfl⟩; exact ps.stable g hg _ (hw.mem i)
    · exact fun m => (hw.surj v m).elim fun i h => ⟨_, ⟨i, by simp, rfl⟩, h⟩
  have one : C.P (L' s) i (χ * η s) w (t s) ∅ = 1 := by rw [Ctx.P, (r s).A_empty, map_one]
  have := ((ab l G).ext (le s) fun g l => hz _ (hn s g l)).item (w := w) (r s) (reg _ (le s) _ (fi s) (r s)) (fun i j ⟨g, hg, e⟩ => hw.inj i j g hg e)
    (fun i => have ⟨v, hv, g, hg, e⟩ := hw.mem i; e ▸ (th s v hv).2.smul (r s).reached.le_K (r s).isChar' hg) ∅ (fun i _ x d l => by
      obtain ⟨v, hv, g, hg, e⟩ := hw.mem i
      rw [← e, Place.mem_D_smul] at d
      rw [← k.mul.conj (inv_mem (le s hg)) (le s l), inv_inv]
      exact tr v (th s v hv).1 _ d (mul_mem (mul_mem (inv_mem (le s hg)) (le s l)) (le s hg)))
    i (fun v n => (mv' _ (le s) _ (fi s) v n).imp id fun m => .inr (.of_moves m)) hev (PowerSeries.C.comp (i.comp ev)) (by simp [hev.alg]) (by simp) (t := 0) (fun _ _ => rfl)
    (fun _ m => absurd m (by simp)) (e := t s) (by rw [ev_at_zero, one]; exact isUnit_one) (J := .univ) (by simp)
  rwa [slope_zero one, Ctx.P, eq, eq] at this

theorem dominates (o : IsPointOfTwistFamily L γ χ₀ χ) (tr : ∀ v ∈ W, Triv L γ v.D) (c : C.IsChar L χ) (b : Bdd Q) (mv : ∀ v ∈ Q, v ∉ D.pR → C.Moves L χ v)
    (ex : ∀ v, ¬ Triv L γ v.I → v ∈ Q ∨ ∃ a, IsAdd L Q W a ∧ Has L γ a ∧ ∃ g ∈ v.D ⊓ L, a g ≠ 0) : C.Dominates L W ψ χ := by
  obtain ⟨χ', c', o', d, m⟩ := System.prime_induction ⟨h.hom.mul.stable, h.hom.bdd⟩
    (P := fun Y => ∃ χ', C.IsChar L χ' ∧ IsPointOfTwistFamily L γ χ₀ χ' ∧ C.Dominates L W χ' χ ∧ ∀ v ∈ Y, v ∉ Q → C.Moves L χ' v) ⟨χ, c, o, dominates_refl, by simp⟩ (by
      rintro Y - - v₀ hv - ⟨χ', c', o', d, m⟩
      by_cases sub : v₀.prime L ⊆ Q
      · exact ⟨χ', c', o', d, fun x hx n => m x (hx.resolve_right fun e => n (sub e)) n⟩
      obtain ⟨v, vp, nq⟩ := Set.not_subset.1 sub
      rw [← Place.prime_eq_of_mem vp]
      obtain ⟨a, k, ⟨l, hl⟩, g, hg, ne⟩ := (ex v (System.prime_subset h.hom.mul.stable hv vp)).resolve_left nq
      obtain ⟨χ'', G⟩ := exists_gen (k.toHom b) c'
      refine ⟨χ'', G.isChar c', ?_, dominates_trans (G.dominates₁ on_self k.triv c' fun x n => (em' (x ∈ Q)).imp (k.unr x) fun q => d.moves x (mv x q n)) d, ?_⟩
      · obtain ⟨R, θ, G, -, e⟩ := G.out
        obtain ⟨ρ, s, e'⟩ := o'
        exact ⟨ρ * θ.comp l, s.mul ((generic_small G).comp l), fun g m => by simp [e g m, e' g m, hl g m, mul_assoc]⟩
      · obtain ⟨_, _, _, _, ab⟩ := G.above on_self
        rintro x (hx | ⟨y, hy : y ∈ L, rfl⟩) n
        · exact ab.moves (.inr (m x hx n))
        · exact G.moves fun t => ne ((k.conj hy hg.2).symm.trans (t _ (Place.conj_mem_D_smul.2 hg.1) (mul_mem (mul_mem hy hg.2) (inv_mem hy)))))
  exact dominates_trans (h.dominates₁ o' tr c' fun v n => or_iff_not_imp_left.2 fun r => (em (v ∈ Q)).elim (fun q => d.moves v (mv v q n)) (m v r)) d
end Gen
end ArtinSoluble.G.CharacterDominance
