import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part01
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetInduction.BoxSums

open Matrix Fintype Function
noncomputable section
namespace TranscendenceDegreeOne.E.DF
open AbcFoundations HeightLimitLattices JetModuleSystems Classical Ca
open JetTheory (NameSampleSpace Indep FunOf pair coord nm)
open JetTheory.FiniteVariables
variable {B : Type} [AddCommGroup B] (H : AddSubgroup B)
def rep (a : B) : B := a - (QuotientAddGroup.mk a : B ⧸ H).out
theorem rep_mem (a : B) : rep H a ∈ H := QuotientAddGroup.eq_iff_sub_mem.1 (QuotientAddGroup.out_eq' _).symm
theorem rep_add (a : B) {h} (m : h ∈ H) : rep H (a + h) = h + rep H a := by
  rw [rep, rep, QuotientAddGroup.mk_add_of_mem a m]; abel
variable {L τ σ : Type} [Fintype L] [Fintype τ] [Fintype σ] {N : ℕ}
abbrev lc (w : τ → σ → ZMod N) : (τ → ZMod N) →+ σ → ZMod N := (Fintype.linearCombination (ZMod N) w).toAddMonoidHom
theorem ind_rep [NeZero N] {W : NameSampleSpace → L → ZMod N} (u : JetTheory.Unif W) {ρ : τ → L} (i : Injective ρ) (π : σ → Out ρ) (w : τ → σ → ZMod N) :
    Indep (fun ω => rep (lc w).range ((fun α => W ω (π α)) + lc w fun t => W ω (ρ t))) fun ω (x : Out ρ) => W ω x := by
  have a : JetTheory.Unif (pair (fun ω t => W ω (ρ t)) fun ω (x : Out ρ) => W ω x) :=
    JetTheory.unif_pair_iff.2 ⟨unif_sub u i, unif_inst' (unif_sub u (ρ := fun x : Out ρ => x.1) Subtype.val_injective), indep_out u i⟩
  have b := a.comp (JetTheory.balanced_hom ((lc w).rangeRestrict.prodMap (.id _)) ((lc w).rangeRestrict_surjective.prodMap surjective_id))
  have d := unif_equiv b (Equiv.prodCongrLeft fun r : Out ρ → ZMod N => Equiv.addRight (⟨_, rep_mem (lc w).range (r ∘ π)⟩ : (lc w).range))
  refine (JetTheory.unif_pair_iff.1 d).2.2.mono (fun ω ω' e => ?_) fun _ _ e => e
  simp only [rep_add _ _ (AddMonoidHom.mem_range.2 ⟨_, rfl⟩)]
  exact congrArg Subtype.val e
theorem determines_coset_representative [NeZero N] {H : AddSubgroup (σ → ZMod N)} {u : ℕ} (z : u ≠ 0) (h : ∀ a, u • a ∈ H) (Y : NameSampleSpace → σ → ZMod N) :
    Dt (u ^ card σ) Y (fun ω => rep H (Y ω)) ∧ Dt (u ^ card σ) (fun ω => rep H (Y ω)) Y :=
  ⟨(Det.of_le fun _ _ e => congrArg (rep H) e).mono (Nat.one_le_pow _ _ (Nat.pos_of_ne_zero z)), det_ker_iff.2 fun ω =>
    ⟨Finset.univ.image fun d : σ → Fin u => rep H (Y ω) + (QuotientAddGroup.mk fun α => ((d α : ℕ) : ZMod N) : _ ⧸ H).out, Finset.card_image_le.trans (by simp), fun ω' e =>
      Finset.mem_image.2 ⟨fun α => ⟨(Y ω' α).val % u, Nat.mod_lt _ (Nat.pos_of_ne_zero z)⟩, Finset.mem_univ _, by
        rw [show rep H (Y ω) = rep H (Y ω') from e, ← QuotientAddGroup.mk_add_of_mem _ (h fun α => ((Y ω' α).val / u : ℕ)), rep, sub_add_eq_add_sub, sub_eq_iff_eq_add]
        congr 3
        funext α
        rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]⟩⟩⟩
theorem unif_val [NeZero N] {β e : L → ℕ} (t : ∀ x, 2 ≤ β x) (d : ∀ x, N ∣ β x) (i : Injective e) : JetTheory.Unif fun ω x => ((coord (β x) (e x) ω).val : ZMod N) := by
  haveI : ∀ x, NeZero (β x) := fun x => ⟨by have := t x; omega⟩
  have := (U.unif_coords t (l := e) fun _ _ q => i (congrArg Prod.snd q)).comp (JetTheory.balanced_hom
    (Pi.addMonoidHom fun x => (ZMod.castHom (d x) (ZMod N)).toAddMonoidHom.comp (Pi.evalAddMonoidHom (fun x => ZMod (β x)) x))
    (Surjective.piMap fun x => ZMod.castHom_surjective (d x)))
  simp only [ZMod.natCast_val]
  exact unif_inst' this
theorem clear {l : ℕ} [Fact l.Prime] (w : τ → σ → ℤ_[l]) (h : Submodule.span ℚ_[l] (Set.range fun i t => (w i t : ℚ_[l])) = ⊤) :
    ∃ u : ℕ, u ≠ 0 ∧ ∀ v : σ → ℤ_[l], ∃ x : τ → ℤ_[l], ∑ i, x i • w i = u • v := by
  choose y hy using fun s : σ => (Submodule.mem_span_range_iff_exists_fun ℚ_[l]).1 (h ▸ Submodule.mem_top (x := Pi.single s 1))
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[l]) fun q : σ × τ => y q.1 q.2
  choose x hx using hb
  obtain ⟨ε, m, z⟩ : ∃ (ε : ℤ_[l]ˣ) (m : ℕ), b.1 = ε * l ^ m := ⟨_, _, PadicInt.unitCoeff_spec (nonZeroDivisors.ne_zero b.2)⟩
  refine ⟨l ^ m, pow_ne_zero _ (Fact.out : l.Prime).ne_zero, fun v => ⟨fun i => ε⁻¹.1 * ∑ s, v s * x (s, i), funext fun t => ?_⟩⟩
  have e : ∀ s, ∑ i, x (s, i) * w i t = if t = s then b.1 else 0 := fun s => IsFractionRing.injective _ ℚ_[l] (by
    have := congrFun (hy s) t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [map_sum, map_mul, hx, Algebra.smul_def, mul_assoc, ← Finset.mul_sum]
    rw [show ∑ i, y s i * algebraMap _ _ (w i t) = _ from this, Pi.single_apply]
    split_ifs <;> simp)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, e, z]
  simp [mul_left_comm (v t), mul_comm (v t)]

end TranscendenceDegreeOne.E.DF
