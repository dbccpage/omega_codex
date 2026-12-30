import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Malnormality.CuspGroupsModKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.OpenSubgroupCharacters

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProPQuotientSignature
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality AbsoluteGrothendieck.CrossedProductTowers.CP
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {n : ℕ} {x : Fin n → F} {U : Subgroup F}

omit [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
theorem cu_mul_eq_conj {U' : Subgroup F} (s t z : F)
    (h : ∀ i : ℤ, s * (t * z * t⁻¹) ^ i * s⁻¹ ∈ U' ↔ (t * z * t⁻¹) ^ i ∈ U) :
    cu U' (s * t) z = s * cu U t z * s⁻¹ := by
  have e : s * t * z * (s * t)⁻¹ = s * (t * z * t⁻¹) * s⁻¹ := by group
  have k : U'.relIndex (Subgroup.zpowers (s * (t * z * t⁻¹) * s⁻¹)) = U.relIndex (Subgroup.zpowers (t * z * t⁻¹)) := by
    rw [← Subgroup.range_zpowersHom, ← Subgroup.range_zpowersHom, ← Subgroup.index_comap, ← Subgroup.index_comap]
    congr 1
    ext i
    rw [Subgroup.mem_comap, Subgroup.mem_comap, zpowersHom_apply, zpowersHom_apply, conj_zpow, h]
  rw [cu, cu, e, k, conj_pow]

theorem exists_lst_of_isOpen (hU : IsOpen (U : Set F)) : ∃ (n1 : ℕ) (cb : Fin n1 → Fin n) (tb : Fin n1 → F), ListsCuspDoubleCosets x U cb tb := by
  have : Finite (F ⧸ U) := U.quotient_finite_of_isOpen hU
  let S : Setoid (Fin n × F) :=
    { r := fun a b => b.1 = a.1 ∧ ∃ u ∈ U, ∃ z ∈ Cyc (x a.1), a.2 = u * b.2 * z
      iseqv := ⟨fun a => ⟨rfl, 1, one_mem _, 1, one_mem _, by simp⟩,
        fun {a b} ⟨h, u, hu, z, hz, e⟩ => ⟨h.symm, u⁻¹, inv_mem hu, z⁻¹, h ▸ inv_mem hz, by rw [e]; group⟩,
        fun {a b c} ⟨h, u, hu, z, hz, e⟩ ⟨h', u', hu', z', hz', e'⟩ =>
          ⟨h'.trans h, u * u', mul_mem hu hu', z' * z, mul_mem (h ▸ hz') hz, by rw [e, e']; group⟩⟩ }
  have : Finite (Quotient S) := Finite.of_surjective
    (fun a : Fin n × (F ⧸ U) => Quotient.mk S (a.1, a.2.out⁻¹)) fun w => by
      obtain ⟨⟨c, f⟩, rfl⟩ := Quotient.exists_rep w
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U f⁻¹
      exact ⟨(c, (f⁻¹ : F)), Quotient.sound ⟨rfl, u⁻¹, inv_mem u.2, 1, one_mem _, by simp [hu]⟩⟩
  let e := (Finite.equivFin (Quotient S)).symm
  refine ⟨_, fun b => (e b).out.1, fun b => (e b).out.2, fun c f => ?_⟩
  have k : ∀ b, ((e b).out.1 = c ∧ ∃ u ∈ U, ∃ z ∈ Cyc (x c), f = u * (e b).out.2 * z) ↔
      b = e.symm (Quotient.mk S (c, f)) := fun b => by
    rw [Equiv.eq_symm_apply, eq_comm (a := e b), Quotient.mk_eq_iff_out]
    rfl
  exact ⟨_, (k _).2 rfl, fun b hb => (k b).1 hb⟩

omit [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
theorem listsCuspDoubleCosets_mul_left {n1 : ℕ} {cb : Fin n1 → Fin n} {tb : Fin n1 → F} (h : ListsCuspDoubleCosets x U cb tb) (u : Fin n1 → U) :
    ListsCuspDoubleCosets x U cb fun b : Fin n1 => (u b : F) * tb b := fun c f => by
  refine (existsUnique_congr fun b => and_congr_right fun _ => ⟨?_, ?_⟩).1 (h c f)
  · rintro ⟨v, hv, z, hz, e⟩
    exact ⟨v * (u b : F)⁻¹, mul_mem hv (inv_mem (u b).2), z, hz, by rw [e]; group⟩
  · rintro ⟨v, hv, z, hz, e⟩
    exact ⟨v * u b, mul_mem hv (u b).2, z, hz, by rw [e]; group⟩

theorem cuspElement_quotientKernel_eq_conj {p : ℕ} [Fact p.Prime] (hU : IsOpen (U : Set F)) {n1 : ℕ} {cb : Fin n1 → Fin n} {tb : Fin n1 → F}
    (hL : ListsCuspDoubleCosets x U cb tb) (κ : U →* Multiplicative (ZMod p)) (hκ : IsLocallyConstant κ) (s : U)
    (hs : κ s = Multiplicative.ofAdd 1)
    (h0 : ∀ b : Fin n1, κ ⟨_, cu_mem_of_isOpen hU (tb b) (x (cb b))⟩ = 1) {N : ℕ} (e : Fin N ≃ Fin n1 × ZMod p) :
    IsOpen (QuotientKernel κ : Set F) ∧ ListsCuspDoubleCosets x (QuotientKernel κ) (fun i => cb (e i).1) (fun i => ((s ^ (e i).2.val : U) : F) * tb (e i).1) ∧
      ∀ (b : Fin n1) (v : U), cu (QuotientKernel κ) ((v : F) * tb b) (x (cb b)) = v * cu U (tb b) (x (cb b)) * (v : F)⁻¹ := by
  have ho : IsOpen (QuotientKernel κ : Set F) := hU.isOpenEmbedding_subtypeVal.isOpenMap _ (hκ.isOpen_fiber 1)
  have hc : ∀ (b : Fin n1) (w : F), w ∈ Cyc (tb b * x (cb b) * (tb b)⁻¹) → w ∈ U → w ∈ QuotientKernel κ := fun b w h1 h2 =>
    procyclic_le_of_isClosed₄ ((QuotientKernel κ).isClosed_of_isOpen ho) ((coe_mem_quotientKernel_iff ⟨_, cu_mem_of_isOpen hU _ _⟩).2 (h0 b)) ((procyclic_cuspElement_eq_inf hU _ _).ge ⟨h1, h2⟩)
  have hp : ∀ j : ZMod p, κ (s ^ j.val) = Multiplicative.ofAdd j := fun j => by
    rw [map_pow, hs, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]
  refine ⟨ho, fun c f => ?_, fun b v => cu_mul_eq_conj _ _ _ fun i => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨b, ⟨rfl, u, hu, z, hz, rfl⟩, hb⟩ := hL c f
    refine ⟨e.symm (b, (κ ⟨u, hu⟩).toAdd), ⟨by simp, ((⟨u, hu⟩ * (s ^ (κ ⟨u, hu⟩).toAdd.val)⁻¹ : U) : F),
      (coe_mem_quotientKernel_iff _).2 (by rw [map_mul, map_inv, hp, ofAdd_toAdd, mul_inv_cancel]), z, hz, by simp [mul_assoc]⟩, ?_⟩
    rintro i ⟨e0, u', hu', z', hz', e1⟩
    rw [Equiv.eq_symm_apply]
    beta_reduce at e0 e1
    generalize e i = a at e0 e1
    obtain ⟨b', j⟩ := a
    have hu'' := quotientKernel_le hu'
    obtain rfl : b' = b := hb b' ⟨e0, u' * ((s ^ j.val : U) : F), mul_mem hu'' (s ^ j.val).2, z', hz', by
      rw [e1]; group⟩
    have k1 : (((⟨u', hu''⟩ * s ^ j.val)⁻¹ * ⟨u, hu⟩ : U) : F) = tb b' * (z' * z⁻¹) * (tb b')⁻¹ := by
      change (u' * ((s ^ j.val : U) : F))⁻¹ * u = _
      rw [show u = u' * (((s ^ j.val : U) : F) * tb b') * z' * z⁻¹ * (tb b')⁻¹ by rw [← e1]; group]
      group
    have k2 := (coe_mem_quotientKernel_iff _).1 (hc b' _ (by
      rw [k1, mem_cyc_conj_iff_conj_mem_cyc]
      simpa [mul_assoc] using mul_mem hz' (inv_mem hz)) (Subtype.property _))
    rw [map_mul, map_inv, inv_mul_eq_one, map_mul, (coe_mem_quotientKernel_iff ⟨u', hu''⟩).1 hu', one_mul, hp] at k2
    rw [← k2, toAdd_ofAdd]
  · have := U.mul_mem (U.mul_mem (U.inv_mem v.2) (quotientKernel_le h)) v.2
    simpa [mul_assoc] using this
  · refine (coe_mem_quotientKernel_iff (q := κ) (v * ⟨_, h⟩ * v⁻¹)).2 ?_
    rw [map_mul, map_mul, (coe_mem_quotientKernel_iff ⟨_, h⟩).1 (hc b _ (zpow_mem (self_mem_procyclic _) i) h), map_inv, mul_one, mul_inv_cancel]

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProPQuotientSignature
