import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.ArtinFormalism.ProductFormula
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.ArtinFormalism.Derivatives
namespace ArtinSoluble.G
open R Charts
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' L'' : LimitField p} {ι ι' σ B : Type} [CommRing B]
  {χ χ' χ'' η : C.UnitValuedFunctions} {w : ι → Place p} {w' : ι' → Place p} {c : ι → ι} {π : ι' → ι} {v : Place p} {W Z F : Set (Place p)}
variable [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
namespace Ctx
theorem Dual.reg_iff [Fintype σ] {η : σ → C.UnitValuedFunctions} (h : C.Dual L L' η) (hχ : C.IsChar L χ) (m : C.MovesOn L L' χ) :
    C.Reg L' χ ↔ ∀ s, C.Reg L (χ * η s) := Artin.reg_iff h hχ m
theorem Dual.reg [Fintype σ] {η : σ → C.UnitValuedFunctions} (h : C.Dual L L' η) (hχ : C.IsChar L χ) (m : C.MovesOn L L' χ) (r : C.Reg L χ)
    (r' : L = D.K → L' = D.Kω → C.Reg L (χ * C.om)) : C.Reg L' χ := by
  refine (h.reg_iff hχ m).2 fun s => ?_
  rcases h.degree with ⟨rfl, rfl⟩ | ⟨n, hn⟩
  · obtain ⟨b, hb⟩ := h.exists_bool
    specialize hb s
    cases e : b s <;> rw [e] at hb
    · exact r.congr fun g hg => (mul_eq_left.2 (hb g hg)).symm
    · exact (r' rfl rfl).congr fun g hg => congrArg (χ g * ·) (mul_right_cancel ((Char.omega_mul_self g).trans (hb g hg).symm))
  have pw : ∀ g ∈ L, η s g ^ p ^ n = 1 := fun g hg => by
    obtain ⟨m, hm⟩ := Subgroup.index_dvd_of_le (H := L'.toSubgroup.subgroupOf L) (K := (h.toHom s).ker) fun x hx => h.triv s x hx
    have : η s g ^ _ = 1 := (map_pow _ _ _).symm.trans ((h.toHom s).ker.pow_index_mem ⟨g, hg⟩)
    rw [← hn, Subgroup.relIndex, hm, pow_mul, this, one_pow]
  refine (r.mul (isChar_of_finite h.lower.le_K (h.mul s) (h.triv s) pw) (RingHom.ker_ne_top C.red) (fun g hg => ?_)
    fun v hv => (m v hv).imp_left fun u g a b => h.triv s g (u ⟨a, b⟩)).1
  refine RingHom.mem_ker.2 (IsNilpotent.eq_zero ⟨p ^ n, ?_⟩)
  rw [map_sub, sub_pow_char_pow, ← map_pow, ← Units.val_pow_eq_pow_val, pw g hg]; simp
theorem Reg.layer (r : C.Reg L χ) (r' : L = D.K → C.Reg L (χ * C.om)) (hχ : C.IsChar L χ) (h : IsLayer D L) (h' : IsLayer D L') (le : L' ≤ L)
    (m : C.MovesOn L L' χ) : C.Reg L' χ :=
  h.induction (P := (C.Reg · χ)) h' le r fun _ _ _ _ a b s k =>
    (s.exists_char C).choose_spec.2.2.2.reg (hχ.mono b)
      (fun v hv => (m v hv).imp (fun u _ x => a (u ⟨x.1, b x.2⟩)) (Artin.moves_up hχ s.lower.reached.le_K b)) k fun e _ => by
        obtain rfl := le_antisymm (h.isFld.reached.le_K.trans e.ge) b
        exact r' e

structure IsArtinFormalismSituation [Fintype σ] (C : Ctx D) (L L' : LimitField p) (η : σ → C.UnitValuedFunctions) (χ : C.UnitValuedFunctions) (w : ι → Place p) (w' : ι' → Place p) (π : ι' → ι) : Prop where
  dual : C.Dual L L' η
  above : Over L L' w w' π
  isChar : C.IsChar L χ
  moves : C.MovesOn L L' χ
  reg : C.Reg L' χ
  through : ∀ a, C.Through L' χ (w' a)

open Classical in
noncomputable def down (C : Ctx D) (L L' : LimitField p) (ψ : C.UnitValuedFunctions) (w : ι → Place p) (t : ι → B) (i : ι) : B :=
  if C.Through L ψ (w i) then deg L L' (w i) * t i else 0

variable [Fintype σ] {η : σ → C.UnitValuedFunctions}
theorem IsArtinFormalismSituation.invariant (h : C.IsArtinFormalismSituation L L' η χ w w' π) {g} (hg : g ∈ L) {δ : ι' → ι'} (hδ : ∀ a, g • w' a ∈ (w' (δ a)).prime L') (e) :
    part δ (C.A L' χ w' e) = C.A L' χ w' e := by
  rw [← A_comp, ← A_congr_prime (w := w' ∘ δ) hδ, (Artin.conj h.dual h.isChar h.reg h.through hg).2]

open Classical in
theorem down_eq_cast (ψ : C.UnitValuedFunctions) (t : ι → B) :
    C.down L L' ψ w t = fun i => ((if C.Through L ψ (w i) then deg L L' (w i) else 0 : ℕ) : B) * t i := by ext; simp [down]

open Classical in
theorem IsArtinFormalismSituation.factors (h : C.IsArtinFormalismSituation L L' η χ w w' π) (e) : Artin.Factors (C.A L' χ w' e) π (fun s => C.A L (χ * η s) w e)
    fun s i => if C.Through L (χ * η s) (w i) then deg L L' (w i) else 0 := by
  refine ⟨fun t => by simpa using Artin.prod h.dual h.above h.isChar h.moves h.reg h.through e t, fun k l hl => ?_⟩
  obtain ⟨ρ, h1, h2, -⟩ := h.above.exists_action h.dual.isGaloisExt
  obtain ⟨g, hg⟩ := (h2 k l).1 hl.symm
  exact ⟨ρ g, fun k => ((h2 _ _).2 ⟨g, rfl⟩).symm, h.invariant g.2 (fun a => (h1 g a _).1 rfl) e, hg⟩

theorem IsArtinFormalismSituation.card_through (h : C.IsArtinFormalismSituation L L' η χ w w' π) (i) : Nat.card {s // C.Through L (χ * η s) (w i)} * deg L L' (w i) = Fintype.card σ :=
  Artin.card_through h.dual h.isChar (Artin.through_below h.dual h.above h.isChar h.through i)

theorem IsArtinFormalismSituation.at_free (h : C.IsArtinFormalismSituation L L' η χ w w' π) {i} (hi : (w i).Split L L') :
    deg L L' (w i) = 1 ∧ Nat.card {a // π a = i} = Fintype.card σ ∧ ∀ s, C.Through L (χ * η s) (w i) := by
  have d : deg L L' (w i) = 1 := Subgroup.relIndex_eq_one.2 hi
  refine ⟨d, by rw [h.dual.card, ← h.above.card_fibre h.dual.isGaloisExt i, d, mul_one], fun s => by_contra fun n => ?_⟩
  exact (Finite.card_subtype_lt (p := fun s => C.Through L (χ * η s) (w i)) n).ne
    (by rw [Nat.card_eq_fintype_card (α := σ), ← h.card_through i, d, mul_one])

theorem IsArtinFormalismSituation.artin (h : C.IsArtinFormalismSituation L L' η χ w w' π) (j : C.O →+* B) (e) (t : ι → B) :
    ev (C.P L' j χ w' e) (t ∘ π) = ∏ s, ev (C.P L j (χ * η s) w e) (C.down L L' (χ * η s) w t) := by
  simp only [down_eq_cast]; exact (h.factors e).map j t
theorem IsArtinFormalismSituation.deriv (h : C.IsArtinFormalismSituation L L' η χ w w' π) (j : C.O →+* B) (e) (t : ι → B) (u : IsUnit (ev (C.P L' j χ w' e) (t ∘ π))) {a} (ha : (w (π a)).Split L L') :
    Fintype.card σ * slope (C.P L' j χ w' e) (t ∘ π) {a} = ∑ s, slope (C.P L j (χ * η s) w e) (C.down L L' (χ * η s) w t) {π a} := by
  obtain ⟨d, n, th⟩ := h.at_free ha
  rw [← n]
  refine ((h.factors e).deriv j t u a).trans (Finset.sum_congr rfl fun s _ => ?_)
  rw [if_pos (th s), d, Nat.cast_one, mul_one, down_eq_cast]; rfl
theorem IsArtinFormalismSituation.hub (h : C.IsArtinFormalismSituation L L' η χ w w' π) (j : C.O →+* B) (e) (t : ι → B) (u : IsUnit (ev (C.P L' j χ w' e) (t ∘ π))) {a z} (ne : a ≠ z)
    (ha : (w (π a)).Split L L') (hz : deg L L' (w (π z)) = L'.toSubgroup.relIndex L) (tz : C.Through L χ (w (π z))) :
    br (slope (C.P L' j χ w' e) (t ∘ π)) z a = br (slope (C.P L j χ w e) (C.down L L' χ w t)) (π z) (π a) := by
  obtain ⟨d, n, th⟩ := h.at_free ha
  obtain ⟨o, ho⟩ := h.dual.exists_toHom 1 fun _ _ => rfl
  have eq : ∀ g ∈ L, (χ * η o) g = χ g := fun g hg => mul_eq_left.2 (DFunLike.congr_fun ho ⟨g, hg⟩)
  have cg : ∀ {χ χ' : C.UnitValuedFunctions} {v}, (∀ g ∈ L, χ' g = χ g) → C.Through L χ v → C.Through L χ' v := fun e t =>
    ⟨t.line, t.unram, fun g a b => (e g b).trans (t.unr g a b), by rw [e _ (mark_isDeep h.dual.lower.le_K t.line t.unram).isFrob.1, t.eq]⟩
  have iff : ∀ v, C.Through L (χ * η o) v ↔ C.Through L χ v := fun v => ⟨cg fun g hg => (eq g hg).symm, cg eq⟩
  have d0 : deg L L' (w (π z)) ≠ 0 := Subgroup.FiniteIndex.index_ne_zero (H := L'.toSubgroup.subgroupOf _)
  have one := (Nat.card_eq_one_iff_unique.1 ((mul_eq_right₀ d0).1 ((h.card_through _).trans (h.dual.card.trans hz.symm)))).1
  rw [show C.P L j χ w e = C.P L j (χ * η o) w e by unfold P A; rw [coef_congr eq],
    show C.down L L' χ w t = C.down L L' (χ * η o) w t by ext; rw [down, down, propext (iff _)], down_eq_cast]
  exact (h.factors e).hub j t u (o := o) ne ((mul_eq_right₀ d0).1 ((h.above.card_fibre h.dual.isGaloisExt _).trans hz.symm))
    (fun s hs => if_neg fun k => hs (congrArg Subtype.val (one.elim ⟨s, k⟩ ⟨o, cg eq tz⟩))) ((if_pos (th o)).trans d)
    ((if_pos (cg eq tz)).trans (hz.trans (n.trans h.dual.card).symm))
end Ctx
end ArtinSoluble.G
