import Gln.ArtinConjecture.AllFields.CharacterSpaces.Basic
import Gln.ArtinConjecture.AllFields.RigidSpaces.Stalk
noncomputable section
namespace ArtinAllFields.BaseChange₃.FormalExpansion
open ArtinSoluble IsLocalRing Fld.Lev
variable {p : ℕ} [hp : Fact p.Prime]

variable (p) in
theorem isCoef_witt (K : Type) [Field K] [CharP K p] [IsAlgClosed K] : IsCoef p (WittVector p K) := by
  have e := (WittVector.irreducible (k := K) p).maximalIdeal_eq
  have := Stalk.wittVector_isCompleteNoetherianLocal p K
  have : CharZero (WittVector p K) := charZero_of_inj_zero fun n h => by
    by_contra h0
    obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 p hp.out.ne_one
    have : (m : WittVector p K) = 0 := by simpa [WittVector.p_nonzero p K] using h
    exact hm ((CharP.cast_eq_zero_iff K p m).1 (by rw [← map_natCast (WittVector.constantCoeff (p := p)), this, map_zero]))
  have : IsAlgClosed (ResidueField (WittVector p K)) := .of_ringEquiv K _ ((Ideal.quotEquivOfEq e).trans WittVector.quotientPEquiv).symm
  exact { maximalIdeal_eq := e }

variable {W : Type} [CommRing W] [IsCoef p W]

include hp

open PowerSeries in
theorem exists_eval₁ {f : W⟦X⟧} (h : f ≠ 0) : ∃ φ : W⟦X⟧ →+* W, Function.Surjective φ ∧ φ f ≠ 0 := by
  by_contra! H
  refine h (constantCoeff_divXPowOrder_eq_zero_iff.1 ((Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal W).ne_top).le
    (Ideal.mem_iInf.2 fun n => ?_)))
  have m := PComplete.mem_maximalIdeal p W
  obtain ⟨φ, su, (hC : ∀ a, φ (PowerSeries.C a) = a), hX, -⟩ := Stalk.exists_surjective (.id W) (residue W) residue_surjective (fun _ : Unit => (p : W) ^ n * p)
    (fun _ => (residue_eq_zero_iff _).2 (Ideal.mul_mem_left _ _ m)) (by simp)
  replace hX : φ PowerSeries.X = _ := hX ()
  have z := H φ su
  rw [← X_pow_order_mul_divXPowOrder (f := f), map_mul, mul_eq_zero_iff_left (by simp [hX, hp.out.ne_zero]),
    eq_X_mul_shift_add_const f.divXPowOrder, map_add, map_mul, hC, hX] at z
  rw [eq_neg_of_add_eq_zero_right z]
  exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow m n)))

theorem exists_eval (n : ℕ) {R : Type} [CommRing R] (e : R ≃+* MvPowerSeries (Fin n) W) {f : R} (h : f ≠ 0) :
    ∃ φ : R →+* W, Function.Surjective φ ∧ φ f ≠ 0 := by
  induction n generalizing R with
  | zero => have e := e.trans (MvPowerSeries.isEmptyEquiv _ _).toRingEquiv; exact ⟨e, e.surjective, by simpa⟩
  | succ n ih =>
    have e := e.trans (MvPowerSeries.finSuccEquiv _ _).toRingEquiv
    obtain ⟨k, hk⟩ := PowerSeries.exists_coeff_ne_zero_iff_ne_zero.2 (e.map_ne_zero_iff.2 h)
    obtain ⟨φ, s, hφ⟩ := ih (.refl _) hk
    obtain ⟨ψ, s', H⟩ := exists_eval₁ (f := (e f).map φ) fun z => hφ (by simpa using congrArg (PowerSeries.coeff k) z)
    exact ⟨ψ.comp ((PowerSeries.map φ).comp e), s'.comp ((PowerSeries.map_surjective φ s).comp e.surjective), H⟩

variable {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O B : Type} [CommRing O] [IsCoef p O] [CommRing B] [IsLocalRing B]

theorem mem_sheet_of_points {Th : Theory E O} (P : Th.ComplexesTheorems) (hS : S.Large) {x : Pt O (S.Tor (n + 1)) B} {𝔰 𝔱} (h𝔰 : S.IsSeedPt 𝔰)
    (hx : Sheet.IsAlong p (S.eis O _) 𝔰 x) (h𝔱 : S.IsSeedPt 𝔱) (le : 𝔱 ≤ 𝔰) {b : B}
    (H : ∀ (W : Type) [CommRing W] [IsCoef p W] (g : B →+* W), Th.IsPointOfSheet (x.map g) → (x.map g).centre = 𝔱 → g b = 0) : b ∈ Th.sheet x := by
  have := h𝔱.prime; have := hx.noetherian; have := hx.isFFinite
  have := FFinite.of_completeNoetherianLocal p O
  obtain ⟨K, _, _, z, hz⟩ : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (z : S.𝔸 O (n + 1) →+* K), ∀ a, z a = 0 ↔ a ∈ 𝔱 :=
    ⟨AlgebraicClosure 𝔱.ResidueField, _, inferInstance, (algebraMap 𝔱.ResidueField _).comp (algebraMap _ _), by simp⟩
  have : CharP K p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by simpa using (hz _).2 (h𝔱.eis_le p_mem_eis))
  obtain ⟨W, _, _, et, ⟨w, sw⟩⟩ : ∃ (W : Type) (_ : CommRing W) (_ : IsCoef p W), PEtale p (Int.castRingHom W) ∧ ∃ w : W →+* K, Function.Surjective w :=
    ⟨WittVector p K, _, isCoef_witt p K, .wittVector p K, _, WittVector.constantCoeff_surjective p⟩
  obtain ⟨R, _, (y : Pt O _ R), r, st, rfl⟩ := exists_isStalk p z
  have := st.cnl; have ff := Stalk.isFFinite p st.surj
  have kr := ker_eq_maximalIdeal r st.surj
  have c : Pt.centre y = 𝔱 := by ext a; rw [← hz, Ideal.mem_comap, ← kr]; rfl
  have near : S.Near y := .of_complete (c ▸ h𝔱)
  obtain ⟨g, (rfl : y = x.map g), -⟩ := hx.lift R y near.complete (near.over (c.le.trans le)).isUnit
  obtain ⟨j, ⟨-, rfl⟩, -⟩ := Stalk.lift et st.surj (Int.castRingHom R) w (Subsingleton.elim _ _)
  let _ := j.toAlgebra
  have := near.pComplete
  choose a _ ha using near.seed.exists_isT hS
  obtain ⟨m, e, -⟩ := P.exists_powerSeries hS ⟨near, inferInstance, st.flat, st.etale, ff⟩ (fun j => ha j.succ) W <|
    residue_surjective.forall.2 fun s => (sw (r s)).imp fun a h => Ideal.Quotient.eq.2 (kr.le ((RingHom.sub_mem_ker_iff r).2 h))
  rw [← P.comap_sheet hS ⟨⟨hx.complete, by rwa [Pt.centre, hx.comap]⟩, hx.noetherian, hx.flat, hx.etale, hx.isFFinite⟩
    ((st.etale.of_comp hx.etale).flat (maximalIdeal_le_jacobson _ (PComplete.mem_maximalIdeal p R))) near,
    Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
  by_contra h
  obtain ⟨φ, su, hφ⟩ := exists_eval _ (e.trans (MvPowerSeries.renameEquiv W finSumFinEquiv)).toRingEquiv h
  have : IsLocalHom (φ.comp (Ideal.Quotient.mk _)) := .of_surjective _ (su.comp Ideal.Quotient.mk_surjective)
  have c' := ((x.map g).centre_map (φ.comp (Ideal.Quotient.mk _))).trans c
  exact hφ (H W ((φ.comp (Ideal.Quotient.mk _)).comp g) ((P.on_map_iff hS near (g := φ.comp (Ideal.Quotient.mk _)) (.of_complete (c' ▸ h𝔱))).2
    fun s h => by simp [Ideal.Quotient.eq_zero_iff_mem.2 h]) c')

end ArtinAllFields.BaseChange₃.FormalExpansion
