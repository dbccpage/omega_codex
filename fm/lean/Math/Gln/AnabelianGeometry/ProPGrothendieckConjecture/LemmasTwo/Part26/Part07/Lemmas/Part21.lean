import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part07.Lemmas.Part20

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.G
open Filter Topology
variable {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] {c : MulAut P} {U : Subgroup P} {p q : ℕ}
theorem exists_stable_quotient_prime_pow_dvd_outer_order (hq : q.Prime) (pq : HasOrderPrimeToP p c) (oU : IsOpen (U : Set P)) (h : ∀ y, c y ∈ U ↔ y ∈ U) {m : ℕ}
    (hz : ∀ d : U, ∃ (O : Subgroup U) (y y' : U), IsOpenNormalOfPrimePowerIndex q O ∧ y'.1 = (c ^ m) y ∧ y'⁻¹ * (d * y * d⁻¹) ∉ O)
    (hf : ∀ f : U →* Multiplicative (ZMod q), Continuous f → ∀ d d' : U, d'.1 = c d → f d' = f d) :
    ∃ Q : Subgroup U, IsOpenNormalOfPrimePowerIndex q Q ∧ (∀ κ ∈ tw_K c U, ∀ d ∈ Q, κ d ∈ Q) ∧ ∀ (i : ℕ) (r : U), (∀ u, r * (tw_k c U h ^ i) u * r⁻¹ * u⁻¹ ∈ Q) → ∀ j, q ^ j ∣ q * m → q ^ j ∣ i := by
  have := Fact.mk hq
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen oU).isCompact
  choose O y y' lO e1 e2 using hz
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun d => {d' : U | (y' d)⁻¹ * (d' * y d * d'⁻¹) ∉ O d}) fun d _ =>
    (((O d).isClosed_of_isOpen (lO d).1).isOpen_compl.preimage (by fun_prop : Continuous fun d' : U => (y' d)⁻¹ * (d' * y d * d'⁻¹))).mem_nhds (e2 d)
  obtain ⟨Q, lQ, -, le, st⟩ := tw_core (S := ∅) (T := ⋂ d ∈ t, (O d : Set U)) hq pq oU (isOpen_biInter_finset fun d _ => (lO d).1) (by simp) (fun _ _ _ a => a.elim)
  refine ⟨Q, lQ, st, fun i r hr j dj => ?_⟩
  obtain ⟨oQ, nQ, e, iQ⟩ := lQ
  generalize hk : tw_k c U h = k at hr
  have ck : Continuous k := hk ▸ (pq.1.comp continuous_subtype_val).subtype_mk _
  have k1 : ∀ d, (k d).1 = c d := fun _ => hk ▸ rfl
  have kQ : ∀ d, k d ∈ Q ↔ d ∈ Q := fun d => (Subgroup.mem_map_iff_mem U.subtype_injective (x := k d)).symm.trans (((k1 d).symm ▸ cm_iff pq ⟨Q.map U.subtype, oU.isOpenMap_subtype_val _ oQ⟩
    (by rintro _ ⟨d, a, rfl⟩; exact ⟨k d, st k.toMonoidHom ⟨ck, .inl k1⟩ d a, k1 d⟩) d.1).trans (Subgroup.mem_map_iff_mem U.subtype_injective))
  have : Finite (U ⧸ Q) := Q.quotient_finite_of_isOpen oQ
  have g : IsPGroup q (U ⧸ Q) := .of_card iQ
  let α : MulAut (U ⧸ Q) := QuotientGroup.congr Q Q k (Subgroup.ext fun y => ⟨fun ⟨z, a, o⟩ => o ▸ (kQ z).2 a, fun a => ⟨k⁻¹ y, (kQ _).1 (by simpa using a), k.apply_symm_apply y⟩⟩)
  have cn : ∀ (n : ℕ) (y : U), (α ^ n) y = (k ^ n) y := fun n => n.rec (fun _ => rfl) fun n w y => by rw [pow_succ, pow_succ]; exact w (k y)
  have := QuotientGroup.discreteTopology oQ
  refine tw_out g α (fun f => (QuotientGroup.mk_surjective).forall.2 fun y => hf (f.comp (QuotientGroup.mk' Q)) ((continuous_of_discreteTopology (f := f)).comp QuotientGroup.continuous_mk) y (k y) (k1 y)) (m := m) ?_ ?_ dj
  · rintro ⟨b, eb⟩
    obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective b
    obtain ⟨d0, dt, hd⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ d))
    refine hd (le (O d0) (lO d0) (Set.biInter_subset_of_mem dt) (Set.empty_subset _) (QuotientGroup.eq.1 ?_))
    have := DFunLike.congr_fun eb (y d0 : U ⧸ Q)
    rw [cn, show (k ^ m) (y d0) = y' d0 from Subtype.ext ((hk ▸ coe_restrict_aut_pow_apply c U h m _).trans (e1 d0).symm)] at this
    exact this.symm
  · refine ⟨((r⁻¹ : U) : U ⧸ Q), MulEquiv.ext ((QuotientGroup.mk_surjective).forall.2 fun u => ?_)⟩
    rw [cn]
    have := (QuotientGroup.eq_one_iff _).2 (hr u)
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at this
    rw [mul_inv_eq_one] at this
    rw [MulAut.conj_apply, ← this]
    simp [mul_assoc]
end ProPGrothendieck.MotivicMarkedExtensions.T1.G
