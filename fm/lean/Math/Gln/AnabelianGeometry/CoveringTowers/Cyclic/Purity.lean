import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Binomial
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Discriminant
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Element
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Order
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.SelfDual
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Logarithm

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic

open Polynomial (X aeval)

theorem Order.IsUnramified.exists_selfDual {S Ω C : Type} [CommRing S] [IsDomain S]
    [IsNoetherianRing S] [UniqueFactorizationMonoid S] [Field Ω] [Algebra S Ω] [FaithfulSMul S Ω]
    [Group C] {n : ℕ} {ρ : C →* Matrix (Fin n) (Fin n) Ω} (h : Order.IsUnramified S ρ) :
    ∃ (O : Type) (_ : Ring O) (_ : Algebra S O) (_ : Module.Finite S O) (_ : O ≃ₗ[S] dualOrder S ρ)
      (ι : O →ₐ[S] Matrix (Fin n) (Fin n) Ω) (tr : O →ₗ[S] S) (π : MonoidAlgebra S C →ₐ[S] O),
      Function.Injective ι ∧ (∀ c s, ι (π (.single c s)) = s • ρ c) ∧
        (∀ z, algebraMap S Ω (tr z) = (ι z).trace) ∧
        ∀ (s : S) (z : O), (∀ w, s ∣ tr (z * w)) → ∃ y, z = s • y := by
  obtain ⟨tr, htr⟩ := h.exists_trace
  refine ⟨h.order, inferInstance, inferInstance, inferInstance, .refl _ _, h.order.val, tr,
    MonoidAlgebra.lift S _ C (ρ.codRestrict h.order h.apply_mem), Subtype.val_injective,
    fun c s => by rw [MonoidAlgebra.lift_single]; rfl, htr, fun s z hz =>
      ReflexiveModule.exists_eq_smul_of_forall_dvd fun φ => ?_⟩
  obtain ⟨w, hw⟩ := h.exists_eq_trace_mul htr φ
  have : tr (w * z) = tr (z * w) := FaithfulSMul.algebraMap_injective S Ω (by
    rw [htr, htr]
    exact Matrix.trace_mul_comm _ _)
  rw [← hw, this]
  exact hz w

variable {p : ℕ} [Fact p.Prime] {r : ℕ} {T T₀ C : Type} [CommGroup T] [TopologicalSpace T]
  [CommGroup T₀] [TopologicalSpace T₀] [Group C]

theorem Data.isPure (D : Data p r T T₀ C) : D.IsPure := by
  have := D.cover.isFree_up
  have := D.cover.isFree_down
  intro Ω _ _ _ ρ hρ q _ hq
  obtain ⟨O, _, _, _, e, ι, tr, π, hι, hπ, htr, hsat⟩ :=
    Order.IsUnramified.exists_selfDual ⟨D.τ, hρ, D.hasCoprimeDiscriminants⟩
  suffices Module.Free (Localization.AtPrime q) (LocalizedModule q.primeCompl O) from
    .of_equiv (.ofBijective (LocalizedModule.map q.primeCompl e.toLinearMap)
      ⟨LocalizedModule.map_injective _ _ e.injective, LocalizedModule.map_surjective _ _ e.surjective⟩)
  have hτ (z) : (ι (π z)).trace = algebraMap _ Ω (D.linearTrace z) := by
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, Matrix.trace_add, ha, hb]
    | single c s => rw [hπ, D.linearTrace_single, Matrix.trace_smul, hρ, map_mul, Algebra.smul_def]
  have hchar (z s) (h : ∀ k, D.base.trace (D.linearRep z ^ (k + 1)) =
      (Iwasawa.map p D.j s * D.cover.root) ^ (k + 1)) :=
    Binomial.exists_charpoly (FaithfulSMul.algebraMap_injective (Iwasawa p T) Ω)
      (Iwasawa.map p D.j).toRingHom (NeZero.pos p)
      (Nat.le_mul_of_pos_right p (two_pos.trans_le D.two_le)) (A := ι (π z))
      (t := fun k => D.linearTrace (z ^ k)) (fun k => by rw [← hτ, map_pow, map_pow])
      fun k => D.map_linearTrace_of_trace_eq_pow (s := s) (by rw [map_pow, h])
  obtain ⟨a, s, hs, ha, hfull⟩ := D.exists_element hq
  obtain ⟨F, hF, hFj⟩ := hchar a s ha
  obtain ⟨δ, hδ, hδu⟩ := D.exists_derivation_radicand
  obtain ⟨q₀, hq₀, hp, -, rfl⟩ := hq
  have hy : Iwasawa.map p D.j s * D.cover.root ∉ q₀ :=
    hq₀.mul_notMem hs (Ideal.notMem_of_isUnit q₀ ((Group.isUnit _).map (Iwasawa.of p)))
  have hw : Iwasawa.map p D.j (s ^ p * D.cover.radicand) =
      (Iwasawa.map p D.j s * D.cover.root) ^ p := by
    rw [map_mul, map_pow, D.cover.map_radicand, mul_pow]
  generalize Iwasawa.map p D.j s * D.cover.root = y at hy hw hFj
  have hδw : Iwasawa.map p D.j (δ (s ^ p * D.cover.radicand)) ∉ q₀ := by
    rw [δ.leibniz, hδu, smul_eq_mul, map_add, hw, δ.leibniz_pow, smul_comm, map_nsmul, nsmul_eq_mul,
      q₀.add_mem_iff_left (q₀.mul_mem_right _ hp)]
    exact fun h => hy (hq₀.mem_of_pow_mem p h)
  refine free_of_selfDual ι tr htr hsat (π a) F hF _
    (q₀.comap (Polynomial.eval₂RingHom (Iwasawa.map p D.j).toRingHom y)) ?_ ?_
    (Binomial.independent hp (fun _ => Binomial.mem_of_mul_mem_sq Iwasawa.frobeniusLift.toRingHom
      (fun b => dvd_sub_comm.1 (Iwasawa.dvd_pow_sub_frobeniusLift b)) hp) hy hw hFj δ hδ hδw)
    (Binomial.root_unique hp hw hFj) fun N => ?_
  · rw [Ideal.mem_comap, Polynomial.coe_eval₂RingHom, ← Polynomial.eval_map, hFj]
    simp
  · rw [Ideal.mem_comap, Polynomial.coe_eval₂RingHom, Binomial.eval₂_derivative hFj]
    exact q₀.mul_mem_right _ hp
  obtain ⟨t, ht, m, u, v, huv⟩ := hfull N
  obtain ⟨z, hz⟩ : ∃ z, z = t • 1 - ∑ i, u i * a ^ N * v i := ⟨_, rfl⟩
  have hz₀ : D.linearRep z = 0 := by rw [hz, map_sub, huv, D.linearRep_smul, map_one, sub_self]
  obtain ⟨P, hP, hPj⟩ := hchar z 0 fun k => by simp [hz₀]
  refine ⟨P.eval t, fun h => ht (hq₀.mem_of_pow_mem (p * r - p + p) ?_), ?_⟩
  · have := Polynomial.eval_map_apply (Iwasawa.map p D.j).toRingHom (p := P) t
    rw [hPj] at this
    replace h : (Iwasawa.map p D.j).toRingHom (P.eval t) ∈ q₀ := h
    rw [← this] at h
    simpa [NeZero.ne p, pow_add] using h
  have hroot : aeval (π z) P = 0 := hι (by
    rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_map_algebraMap Ω, hP,
      Matrix.aeval_self_charpoly, map_zero])
  obtain ⟨P', hP'⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := t) (p := P)
  replace hP' := congrArg (aeval (π z)) hP'
  simp only [map_sub, map_mul, hroot, Polynomial.aeval_C, Polynomial.aeval_X, zero_sub] at hP'
  rw [neg_eq_iff_eq_neg.1 hP', ← neg_mul, neg_sub]
  refine TwoSidedIdeal.mul_mem_right _ _ _ ?_
  rw [hz, map_sub, ← Algebra.algebraMap_eq_smul_one, π.commutes, sub_sub_cancel, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul, map_mul, map_pow]
  exact TwoSidedIdeal.mul_mem_right _ _ _
    (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span (Set.mem_insert _ _)))

end MainClauses.AnabelianReciprocity.Tower.Cyclic
