import Gln.AnabelianGeometry.CoveringTowers.Cyclic.BrauerCompletion
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.BrauerFrame
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.BrauerGluing
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.BrauerSplitting

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic

open IsLocalRing

namespace Brauer

theorem injective_of_ker_le_sq {R R' : Type} [CommRing R] [CommRing R'] [IsRegularLocalRing R]
    [IsRegularLocalRing R'] {f : R →+* R'} (hf : Function.Surjective f)
    (h : RingHom.ker f ≤ maximalIdeal R ^ 2) : Function.Injective f := by
  have := RegularLocal.isDomain R
  have := IsLocalHom.of_surjective f hf
  obtain ⟨n, y, hy⟩ := RegularLocal.exists_isRegularSystem R'
  obtain ⟨x, rfl⟩ := hf.comp_left y
  have hs : Ideal.span (Set.range x) ⊔ RingHom.ker f = maximalIdeal R := by
    rw [← Ideal.comap_map_of_surjective' f hf, Ideal.map_span, ← Set.range_comp, hy.span_eq,
      maximalIdeal_comap]
  have hx : Ideal.span (Set.range x) = maximalIdeal R :=
    le_antisymm (le_sup_left.trans hs.le) <| Submodule.le_of_le_smul_of_le_jacobson_bot
      (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson _)
      (hs.ge.trans (sup_le_sup_left (h.trans (sq _).le) _))
  refine (injective_iff_map_eq_zero f).2 fun a ha => by_contra fun h0 => ?_
  have hd := (ringKrullDim_succ_le_of_surjective f hf (mem_nonZeroDivisors_of_ne_zero h0) ha).trans
    (ringKrullDim_le_spanFinrank_maximalIdeal R)
  rw [hy.ringKrullDim_eq, ← hx] at hd
  exact (RegularLocal.spanFinrank_le_card x).not_gt (Nat.add_one_le_iff.1 (by exact_mod_cast hd))

variable {S O : Type} [CommRing S] [IsNoetherianRing S] [Ring O] [Algebra S O] [Module.Finite S O]
  {tr : O →ₗ[S] S}

theorem isSplitAt_of_hyperplane {P Q : Ideal S} [IsDomain (S ⧸ Q)] [IsRegularLocalRing (S ⧸ P)]
    [CharZero (S ⧸ P)] {t : S} [IsPrecomplete (Ideal.span {t}) S] (ht : Prime (Ideal.Quotient.mk Q t))
    (hP : ∀ s, s ∈ P ↔ Ideal.Quotient.mk Q t ∣ Ideal.Quotient.mk Q s)
    (hc : ∀ a b, tr (a * b) = tr (b * a))
    (h4 : 4 ≤ ((goldmanIdeal tr).map (Ideal.Quotient.mk P)).height) (hs : IsSplitAt tr P) :
    IsSplitAt tr Q := by
  have := RegularLocal.isDomain (S ⧸ P)
  obtain ⟨V, _, _, _, _, hV, hker, hm⟩ := exists_isCompletion Ideal.Quotient.mk_surjective ht
  simp only [← hP] at hm
  have := hV.complete
  obtain ⟨n, ρ, hn, hρ⟩ := exists_isSplitting hm
    (by rw [← Ideal.Quotient.eq_zero_iff_mem, map_ofNat]; exact two_ne_zero) hc
    (fun h => by rw [Ideal.map_mk_eq_bot_of_le h, Ideal.height_bot] at h4; simp at h4) hs
  have h0 : ∀ s, algebraMap S (ResidueField V) s = 0 ↔ s ∈ P := fun s =>
    (residue_eq_zero_iff (algebraMap S V s)).trans (hm s)
  let _ := (Ideal.Quotient.lift P (algebraMap S (ResidueField V)) fun s => (h0 s).2).toAlgebra
  have : IsScalarTower S (S ⧸ P) (ResidueField V) := .of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul (S ⧸ P) (ResidueField V) := (faithfulSMul_iff_algebraMap_injective _ _).2
    (RingHom.lift_injective_of_ker_le_ideal P (fun s => (h0 s).2) fun s => (h0 s).1)
  have : IsFractionRing (S ⧸ P) (ResidueField V) := .of_field _ _ fun v => by
    obtain ⟨v, rfl⟩ := residue_surjective v
    obtain ⟨a, b, hb, h⟩ := hV.dense v
    rw [← Ideal.mem_span_singleton, ← hV.maximalIdeal_eq, ← residue_eq_zero_iff, map_sub, map_mul,
      sub_eq_zero, mul_comm] at h
    exact ⟨Ideal.Quotient.mk P a, Ideal.Quotient.mk P b,
      eq_div_of_mul_eq (hb.map (residue V)).ne_zero h⟩
  obtain ⟨ι, f, w, l, hf, hg, hw⟩ :=
    exists_isResidualFrame (R := S ⧸ P) Ideal.Quotient.mk_surjective hc hn hρ h4
  simpa only [hker, Ideal.mk_ker] using isSplitAt_ker hV hf hρ hg hw

end Brauer

theorem brauerLefschetz : BrauerLefschetz := by
  intro S O _ _ _ _ _ _ _ tr P hP _ _ hc h4 hs
  suffices h : ∀ Q ≤ P, IsRegularLocalRing (S ⧸ Q) →
      IsSplitAt tr Q ∧ 4 ≤ ((goldmanIdeal tr).map (Ideal.Quotient.mk Q)).height from
    (h ⊥ bot_le (.of_ringEquiv (RingEquiv.quotientBot S).symm)).1
  intro Q
  induction Q using WellFoundedGT.induction with | _ Q ih
  intro hQ _
  by_cases hi : Function.Injective (Ideal.Quotient.factor hQ)
  · obtain rfl : Q = P := hQ.antisymm fun s h => Ideal.Quotient.eq_zero_iff_mem.1
      ((injective_iff_map_eq_zero _).1 hi _ (Ideal.Quotient.eq_zero_iff_mem.2 h))
    exact ⟨hs, h4⟩
  obtain ⟨t, ht, ht2⟩ := SetLike.not_le_iff_exists.1
    (mt (Brauer.injective_of_ker_le_sq (Ideal.Quotient.factor_surjective hQ)) hi)
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
  have htP : Ideal.span {t} ≤ P :=
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.Quotient.eq_zero_iff_mem.1 ht)
  have htm := le_maximalIdeal (RingHom.ker_ne_top _) ht
  have hp := RegularLocal.prime_of_notMem_sq htm ht2
  have := RegularLocal.isDomain (S ⧸ Q)
  have hle : Q ≤ Ideal.span {t} ⊔ Q := le_sup_right
  have hmem : ∀ s, s ∈ Ideal.span {t} ⊔ Q ↔ Ideal.Quotient.mk Q t ∣ Ideal.Quotient.mk Q s := fun s => by
    rw [← Ideal.mem_quotient_iff_mem_sup, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  have hker : RingHom.ker (Ideal.Quotient.factor hle) = Ideal.span {Ideal.Quotient.mk Q t} :=
    Ideal.ext <| Ideal.Quotient.mk_surjective.forall.2 fun s => by
      rw [Ideal.mem_span_singleton, ← hmem]
      exact Ideal.Quotient.eq_zero_iff_mem
  have := RegularLocal.quotient_span_singleton htm ht2
  have hreg : IsRegularLocalRing (S ⧸ Ideal.span {t} ⊔ Q) := .of_ringEquiv
    ((Ideal.quotEquivOfEq hker.symm).trans
      (RingHom.quotientKerEquivOfSurjective (Ideal.Quotient.factor_surjective hle)))
  obtain ⟨hs', h4'⟩ := ih _ (hle.lt_of_not_ge fun h =>
    hp.ne_zero (Ideal.Quotient.eq_zero_iff_mem.2 (h ((hmem t).2 dvd_rfl)))) (sup_le htP hQ) hreg
  have := (Ideal.Quotient.factor (sup_le htP hQ)).charZero
  have := Brauer.isPrecomplete_of_le (htP.trans (le_maximalIdeal hP.ne_top))
  refine ⟨Brauer.isSplitAt_of_hyperplane hp hmem hc h4' hs', h4'.trans ?_⟩
  rw [← Ideal.Quotient.factor_comp_mk hle, ← Ideal.map_map]
  exact (IsCohenMacaulay.of_isRegularLocalRing (S ⧸ Q)).height_map_le
    (.singleton (.of_ne_zero hp.ne_zero)) (Ideal.Quotient.factor_surjective hle)
    (by rw [hker, Set.range_const]) _

end MainClauses.AnabelianReciprocity.Tower.Cyclic
