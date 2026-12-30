import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Descent.Lemmas
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Dominance.GenericCoefficient
noncomputable section
namespace ArtinSoluble.G.Real
open R Charts Char Ctx
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' : LimitField p} {ι ι' : Type} {χ χ' ψ : C.UnitValuedFunctions}
  {w : ι → Place p} {c : ι → ι} {v : Place p} {S Z : Set (Place p)} {k : ℕ} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
open Iwasawa IsLocalRing
open MvPolynomial (aeval)
open CharacterDominance (Triv IsSmallEvaluation)
variable {T : Type} [CommGroup T] [TopologicalSpace T] [IsFiniteZpModule p T] [IsMulTorsionFree T] {γ : 𝔾 p → T}

theorem exists_local {B O : Type} (K : Type) [CommRing B] [IsDomain B] [CommRing O] [IsLocalRing O] [Field K] [Algebra B K] [IsFractionRing B K]
    (x : B →+* O) : ∃ (B' : Type) (_ : CommRing B') (l : B →+* B') (y : B' →+* O) (k : B' →+* K),
      (∀ b, IsUnit (x b) → IsUnit (l b)) ∧ y.comp l = x ∧ Function.Injective k ∧ k.comp l = algebraMap B K := by
  let M := ((maximalIdeal O).comap x).primeCompl
  let B' := Localization.subalgebra K M (Ideal.primeCompl_le_nonZeroDivisors _)
  exact ⟨B', inferInstance, algebraMap _ _, _, B'.val.toRingHom, fun b e => IsLocalization.map_units (M := M) _ ⟨b, fun k => k e⟩,
    IsLocalization.lift_comp (M := M) fun b => not_not.1 b.2, Subtype.val_injective, rfl⟩

theorem exists_numerator {A B : Type} (O : Type) [CommRing A] [PComplete p A] [CommRing B] [IsDomain B] [CommRing O] [IsLocalRing O]
    (θ : Bool → System L.toSubgroup A) (Q : ι → Marked p) (Φ : Iwasawa A (Cl L.toSubgroup S) →+* B) (u : Bool → B)
    (root : ∀ e i, Φ ((θ e).euler S (Q i).w (Q i).φ) = 0) (f : MvPolynomial (Bool × Finset ι) ℤ) :
    ∃ n : B, ∀ (x : B →+* O) (a : Bool → Finset ι → O), (∀ e, (θ e).Through S Q (x.comp Φ) ∧ IsUnit (x (u e)) ∧
      (θ e).IsKurihara S Q (x.comp Φ) fun J => x (u e) * a e J) → (aeval a.uncurry f = 0 → x n = 0) ∧ (n = 0 → aeval a.uncurry f = 0) := by
  obtain ⟨K, _, _, _⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra B K), IsFractionRing B K :=
    ⟨FractionRing B, inferInstance, inferInstance, inferInstance⟩
  let i := algebraMap B K
  obtain ⟨⟨n, d⟩, hn⟩ := IsLocalization.surj (nonZeroDivisors B) (aeval (fun s => (θ s.1).kurihara S Q (i.comp Φ) s.2 / i (u s.1)) f)
  refine ⟨n, fun x a h => ?_⟩
  obtain ⟨B', _, l, y, k, un, hy, inj, hk : _ = i⟩ := exists_local K x
  have hy' : ∀ b, y (l b) = x b := DFunLike.congr_fun hy
  have hk' : ∀ b, k (l b) = i b := DFunLike.congr_fun hk
  have t : ∀ e, (θ e).Through S Q (l.comp Φ) := fun e => (h e).1.of_isUnit (fun _ => un _) (by simp [root])
  choose b hb using fun s : Bool × Finset ι => (un _ (h s.1).2.1).dvd (a := (θ s.1).kurihara S Q (l.comp Φ) s.2)
  have e1 : y (aeval b f) = aeval a.uncurry f := (map_aeval_int₂ _ _ _).trans (congrArg (aeval · f) (funext fun s => by
    have := (t s.1).kurihara_map y s.2
    rw [← RingHom.comp_assoc, hy, (h _).1.eq (h _).2.2, hb, map_mul, hy'] at this
    exact (h _).2.1.mul_left_cancel this.symm))
  have e2 : aeval b f * l d = l n := inj (by
    rw [map_mul, hk', hk', map_aeval_int₂]
    refine .trans (congrArg (aeval · f * i d) (funext fun s => ?_)) hn
    have := (t s.1).kurihara_map k s.2
    rw [← RingHom.comp_assoc, hk] at this
    rw [this, hb, map_mul, ← hk', mul_div_cancel_left₀ _ ((un _ (h _).2.1).map k).ne_zero])
  refine ⟨fun z => by rw [← hy', ← e2, map_mul, e1, z, zero_mul], fun z => ?_⟩
  have := inj.isDomain k
  rw [z, map_zero] at e2
  rw [← e1, (mul_eq_zero.1 e2).resolve_right fun e =>
    (IsLocalization.map_units K d).ne_zero ((hk' _).symm.trans (by rw [e, map_zero])), map_zero]

theorem rational (h : C.Passes L χ w) (d : Distinct L w) (k : CharacterDominance.Hom L γ) (tr : ∀ i, Triv L γ (w i).D) {R} (s : C.Small R)
    (m : ∀ g ∈ L, (χ g : C.O) ∈ R) (f : MvPolynomial (Bool × Finset ι) ℤ) :
    ∃ n : Iwasawa R T, ∀ {θ j ψ}, IsSmallEvaluation R θ j → C.Passes L ψ w → (∀ g ∈ L, ψ g = χ g * θ (γ g)) → (∀ v ∉ D.pR, Triv L γ v.I ∨ C.Moves L ψ v) →
      (aeval (C.A L ψ w).uncurry f = 0 → j n = 0) ∧ (n = 0 → aeval (C.A L ψ w).uncurry f = 0) := by
  have le := h.reg.reached.le_K
  have := CharacterDominance.pComplete s
  have := PComplete.of_mem _ C.X.p_mem_maximalIdeal
  obtain ⟨S, hS, mem⟩ : ∃ S, IsLevel L S ∧ ∀ v, v ∉ S ↔ v ∉ D.pR ∧ C.Unr L χ v ∧ Triv L γ v.I :=
    ⟨_, (D.isGoodModulus_basePlaces.toIsLevel.mono le).union ((CharacterDominance.ram_primeSet h.reg.isChar').union ⟨k.mul.stable, k.bdd⟩),
      fun v => not_or.trans (and_congr_right' (by simp))⟩
  have hw : ∀ i, w i ∉ S := fun i => (mem _).2 ⟨CharacterDominance.line_notMem (h.through i).line, (h.through i).unr, fun g a => tr i g (Place.I_le_D _ a)⟩
  obtain ⟨_, _, pt⟩ := h.twist.1
  obtain ⟨_, pt⟩ := pt.exists_level hS (fun v r => by_contra fun n => ((mem v).1 n).1 (.inr r)) fun v n => ((mem v).1 n).2.1
  obtain ⟨Φ, alg, hΦ, pts⟩ := CharacterDominance.exists_lift pt k (fun v n => ((mem v).1 n).2.2) CharacterDominance.hasSmallValues_one (by simp) s m
  obtain ⟨n, hn⟩ := exists_numerator C.O (fun e => C.I.sys e false L le) (fun i => C.mark L (w i)) Φ (fun e => Φ (C.I.Θ e false L S))
    (fun e i => by
      have t := h.through i
      have fr := (mark_isDeep (C := C) le t.line t.unram).isFrob
      obtain ⟨r, hr⟩ := hΦ _ fr.1
      rw [tr i _ fr.mem_D fr.1, map_one, mul_one] at hr
      obtain ⟨r', hr'⟩ : ∃ r' : R, Φ ((C.I.sys e false L le).euler S (w i) (C.mark L (w i)).φ) = algebraMap R _ r' :=
        ⟨Polynomial.eval₂ (algebraMap _ R) r ((C.I.sys e false L le).H (w i)), by
          rw [System.euler, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.hom_eval₂, hr]
          exact congrArg (Polynomial.eval₂ · _ _) (RingHom.ext alg)⟩
      obtain ⟨j, hj⟩ := (CharacterDominance.hasSmallValues_one (T := T)).ev s
      obtain ⟨f', pt, hf'⟩ := pts (ψ := χ) hj (by simp)
      have z := (pt.line h.reg.reached (hw i) t e).1
      rw [hf', hr', hj.alg] at z
      exact hr'.trans (by rw [show r' = 0 from Subtype.ext z, map_zero])) f
  refine ⟨n, fun {θ j ψ} hj ps eq mv => hn j _ fun e => ?_⟩
  obtain ⟨f', pt, hf'⟩ := pts hj eq
  rw [← hf', ← show f'.toRingHom = j.comp Φ from RingHom.ext hf']
  exact ⟨CharacterDominance.sys_through ps.reg pt d ps.through hw e, ps.reg.isUnit pt (fun v a b u => (mv v b).resolve_left fun t =>
    (mem v).2 ⟨b, fun g x y => by simpa [eq g y, t g x y] using u g x y, t⟩ a) e, (ps.reg.isKurihara_iff pt d ps.through hw e _).2 fun _ => rfl⟩

variable (D L w S γ) in
structure Fam : Prop where
  mul : CharacterDominance.Mul L γ
  cont : ContinuousOn γ L
  unr : ∀ v ∉ S, Triv L γ v.I
  triv : ∀ i, Triv L γ (w i).D

variable (D L S) in
structure Mod : Prop extends IsCStablePrimeSet D L S where
  split : ∀ v, Inert D L v → v ∉ S

theorem Mod.union (h : Mod D L S) (h' : Mod D L Z) : Mod D L (S ∪ Z) :=
  ⟨CharacterDominance.cSet_union h.1 h'.1, fun v i => not_or.2 ⟨h.2 v i, h'.2 v i⟩⟩

namespace Fam
variable (h : Fam L w S γ)
include h

theorem hom (m : Mod D L S) : CharacterDominance.Hom L γ := ⟨h.mul, h.cont, CharacterDominance.bdd_subset m.finite fun v n => by_contra fun e => n (h.unr v e)⟩

theorem isTwist (m : Mod D L S) {ρ : T →* C.Oˣ} (s : CharacterDominance.HasSmallValues ρ) : C.IsTwist L fun g => ρ (γ g) :=
  s.isTwist (h.hom m) fun v i => h.unr v (m.2 v i)

theorem prod {T' : Type} [CommGroup T'] [TopologicalSpace T'] {γ' : 𝔾 p → T'} (h' : Fam L w Z γ') : Fam L w (S ∪ Z) fun g => (γ g, γ' g) :=
  ⟨fun g a x b => Prod.ext (h.1 g a x b) (h'.1 g a x b), h.2.prodMk h'.2,
    fun v n g a b => Prod.ext (h.3 v (n ∘ .inl) g a b) (h'.3 v (n ∘ .inr) g a b), fun i g a b => Prod.ext (h.4 i g a b) (h'.4 i g a b)⟩

theorem sym (hL : IsFld D L) (hw : Lines D L w id) (m : Mod D L S) (n : ℤ) : Fam L w S fun g => γ g * γ (D.c * g * D.c⁻¹) ^ n := by
  refine ⟨fun g a x b => ?_, h.2.mul ((h.2.comp (f := (D.c * · * D.c⁻¹)) (by fun_prop) hL.conj_mem).zpow n), fun v hv g a b => ?_, fun i g a b => ?_⟩
  · beta_reduce
    rw [← conj_mul, h.1 _ (hL.conj_mem g a) _ (hL.conj_mem x b), h.1 g a x b, mul_zpow, mul_mul_mul_comm]
  · simp [h.3 v hv g a b, h.3 _ ((CharacterDominance.c_mem_iff hL m.1).not.2 hv) _ (Place.conj_mem_I_smul.2 a) (hL.conj_mem g b)]
  · obtain ⟨x, hx, e : _ = w i⟩ := PlaceDescent.mem_prime_symm (hw.conj i)
    have := h.4 i _ (e ▸ Place.conj_mem_D_smul.2 (Place.conj_mem_D_smul.2 a)) (PlaceDescent.self_conj hx _ (hL.conj_mem g b))
    rw [h.1.conj hx (hL.conj_mem g b)] at this
    simp [this, h.4 i g a b]

theorem cc (hL : IsFld D L) {g} (hg : g ∈ L) : γ (D.c * (D.c * g * D.c⁻¹) * D.c⁻¹) = γ g := by
  simpa [mul_assoc] using h.1.conj (CharacterDominance.cc hL) hg

theorem exists_mover (m : Mod D L S) (ps : C.Passes L χ w) (d : Distinct L w) (mv : ∀ v ∈ S, C.Moves L χ v) :
    ∃ θ : T →* C.Oˣ, CharacterDominance.HasSmallValues θ ∧ C.Passes L (χ * fun g => θ (γ g)) w ∧
      (∀ v, ¬ Triv L γ v.D ∨ C.Moves L χ v → C.Moves L (χ * fun g => θ (γ g)) v) ∧
      Spec (C.A L (χ * fun g => θ (γ g)) w).uncurry (C.A L χ w).uncurry := by
  obtain ⟨R₀, s, mem⟩ := CharacterDominance.char_mem ps.twist.1
  obtain ⟨θ, gen⟩ := CharacterDominance.exists_genericOver T s
  obtain ⟨R, j, le, -, G⟩ := gen ∅ (by simp)
  have ab : CharacterDominance.Above L χ χ (χ * fun g => θ (γ g)) γ 1 θ j := ⟨h.hom m, G, CharacterDominance.hasSmallValues_one, fun g a => le (mem g a), fun _ _ => rfl, by simp⟩
  have mv' : ∀ v ∉ D.pR, Triv L γ v.I ∨ C.Moves L χ v := fun v _ => (em' _).imp (h.3 v) (mv v)
  have ps' : C.Passes L (χ * fun g => θ (γ g)) w := ⟨ps.twist.mul (h.isTwist m (CharacterDominance.generic_small gen)), ab.reg ps.reg mv',
    fun i => ab.through ps.reg.reached.le_K (ps.through i) (h.4 i)⟩
  refine ⟨θ, CharacterDominance.generic_small gen, ps', fun _ => ab.moves, fun f z => ?_⟩
  obtain ⟨n, hn⟩ := rational ps d ab.hom h.4 G.base ab.mem f
  obtain ⟨k, hk⟩ := (CharacterDominance.hasSmallValues_one (T := T)).ev G.base
  have := G.gauss ⊥ n ((hn (CharacterDominance.gauss_ev G) ps' ab.up fun v _ => or_iff_not_imp_left.2 fun e =>
    ab.moves (.inl fun t => e fun g a => t g (v.I_le_D a))).1 z)
  exact (hn hk ps ab.down mv').2 (mapCoeff_injective (f := (Ideal.Quotient.mk (⊥ : Ideal C.O)).comp R.val.toRingHom)
    (fun _ _ e => Subtype.ext (sub_eq_zero.1 (Ideal.mem_bot.1 (Ideal.Quotient.eq.1 e)))) (this.trans (RingHom.map_zero _).symm))

end Fam
end ArtinSoluble.G.Real
