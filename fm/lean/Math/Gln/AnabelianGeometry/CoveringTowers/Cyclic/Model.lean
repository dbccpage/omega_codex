import Gln.AnabelianGeometry.CoveringTowers.Cyclic.BrauerLefschetz
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Divisor
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Purity

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic.Data

variable {p : ℕ} [Fact p.Prime] {r : ℕ} {T T₀ C : Type} [CommGroup T] [TopologicalSpace T]
  [CommGroup T₀] [TopologicalSpace T₀] [Group C] [IsFree p T] [IsFree p T₀] (D : Data p r T T₀ C)

theorem isSplitAt_bot {O : Type} [Ring O] [Algebra (Iwasawa p T) O] [Module.Finite (Iwasawa p T) O]
    {tr : O →ₗ[Iwasawa p T] Iwasawa p T} (hc : ∀ a b, tr (a * b) = tr (b * a)) (ρ : C →* O)
    (hρ : ∀ c, tr (ρ c) = D.τ c) (h : ∀ q, IsGoodPrime D.j q → ¬ goldmanIdeal tr ≤ q) :
    IsSplitAt tr ⊥ := by
  obtain ⟨k, hk⟩ := D.cover.exists_four_le_height h
  obtain ⟨q, hq, hle⟩ := D.cover.exists_isGoodPrime_ker_le k
  obtain ⟨z, l, hl, hz⟩ := D.exists_trace_pow k
  obtain ⟨l, rfl⟩ := D.cover.toDivisor_surjective k l
  let e := RingHom.quotientKerEquivOfSurjective (D.cover.toDivisor_surjective k)
  have := RingHom.ker_isPrime (D.cover.toDivisor k)
  have := IsRegularLocalRing.of_ringEquiv e.symm
  have := e.toRingHom.charZero
  have hlift (y) : tr (MonoidAlgebra.lift (Iwasawa p T) O C ρ y) = D.linearTrace y := by
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single c a => rw [MonoidAlgebra.lift_single, map_smul, hρ, D.linearTrace_single, smul_eq_mul]
  refine brauerLefschetz _ O tr (RingHom.ker (D.cover.toDivisor k)) hc ?_
    (Goldman.isSplitAt_of_trace_pow hc (fun hg => h q hq (hg.trans hle))
      (z := MonoidAlgebra.lift (Iwasawa p T) O C ρ z) (l := l) hl fun n => ?_)
  · rw [← e.height_map]
    exact hk.trans (Ideal.height_mono (Ideal.map_le_iff_le_comap.2 fun a ha =>
      Ideal.mem_map_of_mem e (Ideal.mem_map_of_mem (Ideal.Quotient.mk _) ha)))
  · rw [RingHom.sub_mem_ker_iff, ← map_pow, hlift, hz, map_pow]

theorem exists_model :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module (Iwasawa p T) M), Nonempty (Model D M) := by
  obtain ⟨Ω, _, i, ρ, hi, hρ⟩ := D.pseudo
  let _ := i.toAlgebra
  have : FaithfulSMul (Iwasawa p T) Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 hi
  have h : Order.IsUnramified (Iwasawa p T) ρ := ⟨D.τ, hρ, D.hasCoprimeDiscriminants⟩
  obtain ⟨tr, htr⟩ := h.exists_trace
  let ρ' : C →* h.order := ρ.codRestrict h.order h.apply_mem
  have hρ' (c) : tr (ρ' c) = D.τ c := hi ((htr _).trans (hρ c))
  have hc (a b) : tr (a * b) = tr (b * a) :=
    hi ((htr _).trans ((Matrix.trace_mul_comm a.1 b.1).trans (htr (b * a)).symm))
  have hg (q) (hq : IsGoodPrime D.j q) : ¬ goldmanIdeal tr ≤ q :=
    have := hq.isPrime
    h.not_goldmanIdeal_le htr q (D.isPure Ω ρ hρ q hq)
  obtain ⟨q, hq⟩ := D.cover.exists_isGoodPrime
  obtain ⟨M, _, _, f, hfin, hrefl, hrank, hf⟩ := Order.exists_module hc
    (fun h0 => hg q hq (h0.trans_le bot_le)) (D.isSplitAt_bot hc ρ' hρ' hg)
  refine ⟨M, _, _, ⟨hfin, hrefl, ?_, fun q _ hq => auslanderGoldman _ _ M tr f hc hrank q (hg q hq),
    f.toMonoidHom.comp ρ', fun c => hρ' c ▸ hf (ρ' c)⟩⟩
  exact Nat.cast_injective (hrank.symm.trans (hi ((htr 1).trans (by simp))))

end MainClauses.AnabelianReciprocity.Tower.Cyclic.Data
