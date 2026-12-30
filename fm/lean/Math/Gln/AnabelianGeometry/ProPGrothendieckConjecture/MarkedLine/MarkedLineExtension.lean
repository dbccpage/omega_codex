import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.FamilyFibres
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.GaloisAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.PuncturedLineGroup

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField
theorem mk_ex (p : ℕ) [Fact p.Prime] {n : ℕ} (h : 3 ≤ n) {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {t : Ω} (o : Transcendental K t) [Algebra.IsAlgebraic K⟮t⟯ Ω]
    (sp : IsSubPadic p K) : ∃ (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q) (_ : CompactSpace Q) (_ : T2Space Q) (_ : TotallyDisconnectedSpace Q) (x : Fin n → Q),
      IsProPPuncturedSphereGroup p x ∧ ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 (show 0 < n by omega)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨D, Q, _, _, _, _, y, i, -, f, q, -⟩ := punctured_line_free_quotient p n o (emb p _ K sp).1
  obtain ⟨_, _, g⟩ := compact_totallyDisconnected_proP_of_qt _ q
  refine ⟨Q, _, _, ‹_›, ‹_›, ‹_›, ‹_›, Fin.cons (List.ofFn y).prod⁻¹ y, ⟨h, by simp, fun P _ _ c ξ r => (existsUnique_congr fun t => and_congr_right' ⟨fun u => funext (Fin.cases ?_ (congrFun u)),
    fun u => funext fun i => congrFun u i.succ⟩).1 (f P c (ξ ∘ Fin.succ))⟩, openSubgroup_index_eq_prime_pow_of_proP g⟩
  rw [List.ofFn_succ, List.prod_cons, mul_eq_one_iff_eq_inv] at r
  simp [r, map_list_prod, List.map_ofFn, u, Function.comp_def]
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {n : ℕ} {x : Fin n → Q} {k κ : Type} [Field k] [CharZero k] [Field κ] [Algebra k κ] {ζ : ℕ → κ} {a : Fin n → k} (T : MarkedPuncturedLine p x ζ a)
omit [Fact p.Prime] in
theorem exists_group_extension_of_markedLine_action [IsAlgClosure k κ] [T2Space Q] : ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E) (_ : T2Space E) (j : Q →* E) (π : E →* κ ≃ₐ[k] κ),
    Continuous j ∧ Function.Injective j ∧ Continuous π ∧ Function.Surjective π ∧ π.ker = j.range ∧ ∀ σ c, (∃ e, π e = σ ∧ ∀ q, j (c q) = e * j q * e⁻¹) ↔ T.IsGaloisActionOnMarkedLine σ c := by
  have := compactSpace_Ge T.M
  have := hs_gal T.M
  obtain ⟨E, _, _, _, _, m, m1, m2, m3⟩ := mvQ (N := T.h.ker.map (Ge T.M).subtype) (T.hk ▸ normal_map_Nu ..) ((isClosed_singleton.preimage T.hc).isCompact.image continuous_subtype_val).isClosed
  obtain ⟨ψ, q1, q2, q3, q4⟩ := ac_pi T
  have q5 : ∀ u : Ge T.M, ψ u = 1 := fun u => AlgEquiv.ext fun y => T.θ.injective ((q3 _ y).trans ((hs_mem _).1 u.2 _ ((Algebra.IsAlgebraic.isAlgebraic y).algHom T.θ)))
  obtain ⟨π, p1, p2⟩ := hs_via (.id E) m ψ continuous_id m1 q1 m2 (m3.le.trans (by rintro _ ⟨u, -, rfl⟩; exact q5 u))
  obtain ⟨j, j1, j2⟩ := hs_via (.id Q) T.h (m.comp (Ge T.M).subtype) continuous_id T.hc (m1.comp continuous_subtype_val) T.hs fun u o => m3.ge ⟨u, o, rfl⟩
  replace p2 : ∀ s, π (m s) = ψ s := fun s => p2 (m s) s rfl
  replace j2 : ∀ u, j (T.h u) = m u := fun u => j2 (T.h u) u rfl
  have ji : Function.Injective j := (injective_iff_map_eq_one j).2 (T.hs.forall.2 fun u o => (Subgroup.mem_map_iff_mem (Ge T.M).subtype_injective).1 (m3.le ((j2 u).symm.trans o)))
  refine ⟨E, _, _, ‹_›, ⟨m2.range_eq ▸ isCompact_range m1⟩, ‹_›, j, π, j1, ji, p1, q2.forall.2 fun s => ⟨_, p2 s⟩, le_antisymm (m2.forall.2 fun s o => ⟨_, j2 ⟨s, q4 ((p2 s).symm.trans o)⟩⟩)
    (fun _ ⟨q, o⟩ => let ⟨u, e⟩ := T.hs q; by rw [← o, ← e, j2, MonoidHom.mem_ker, p2, q5]), fun σ c => m2.exists.trans (exists_congr fun s => and_congr ⟨fun o y => by rw [← o, p2, q3],
      fun o => (p2 s).trans (AlgEquiv.ext fun y => T.θ.injective ((q3 s y).trans (o y).symm))⟩ ⟨fun o u v e => ji (by rw [o, j2, j2, e, map_mul, map_mul, map_inv]), fun o => T.hs.forall.2 fun u => ?_⟩)⟩
  rw [← o u ⟨_, (Ge_normal₃ _).1 _ u.2 s⟩ rfl, j2, j2, map_mul, map_mul, map_inv]
end ProPGrothendieck.MarkedLine
