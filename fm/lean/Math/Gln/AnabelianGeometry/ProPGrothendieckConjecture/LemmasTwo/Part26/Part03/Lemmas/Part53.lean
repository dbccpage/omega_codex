import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part08

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.C
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel)
attribute [local instance] normal_sInf_pcS
theorem is_cm {l : ℕ} [Fact l.Prime] {V W : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [Group W] [TopologicalSpace W] (f : V →* W) (c : Continuous f) {x}
    (m : x ∈ sInf (pcS l V)) : f x ∈ sInf (pcS l W) := Subgroup.mem_sInf.2 fun U u => Subgroup.mem_sInf.1 m (U.comap f)
  (pPower_index_of_forall_pow_prime_pow_mem (u.1.comap f) (u.2.1.preimage c) fun y => (exists_pow_prime_pow_mem_of_pPower_index u (f y)).imp fun k o => by rwa [Subgroup.mem_comap, map_pow])
theorem proPKernel_top_eq_sInf (l : ℕ) [Fact l.Prime] (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] : ProPQuotientKernel l ⊤ = sInf (pcS l P) := by
  have : CompactSpace (⊤ : Subgroup P) := isCompact_iff_compactSpace.1 isCompact_univ
  rw [ProPQuotientKernel, show {O : Subgroup (⊤ : Subgroup P) | IsOpenNormalOfPrimePowerIndex l O} = pcS l _ from Set.ext fun _ => and_left_comm]
  refine le_antisymm ?_ fun x m => ⟨_, is_cm ((MonoidHom.id P).codRestrict ⊤ Subgroup.mem_top) (continuous_id.subtype_mk _) m, rfl⟩
  rintro _ ⟨x, m, rfl⟩
  exact is_cm _ continuous_subtype_val m
theorem is_fp {E E' H : Type} [Group E] [TopologicalSpace E] [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [Group H] (Ψ : E →* H) (Ψ' : E' →* H)
    (r : ∀ e, ∃ e', Ψ e = Ψ' e') (r' : ∀ e', ∃ e, Ψ e = Ψ' e') (c : IsClosed {z : E × E' | Ψ z.1 = Ψ' z.2}) :
    ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F) (_ : T2Space F) (a : E →* F) (a' : E' →* F), Continuous a ∧ Function.Surjective a ∧ Continuous a' ∧ Function.Surjective a' ∧
      ∀ e e', a e = a' e' ↔ Ψ e = Ψ' e' := by
  have : IsClosed (Ψ'.ker : Set E') := by
    convert c.preimage (Continuous.prodMk_right 1) using 1
    ext; simp [eq_comm]
  choose T hT using r
  let j := QuotientGroup.mk' Ψ'.ker
  have key (s t) : j (T s) = j t ↔ Ψ s = Ψ' t := by
    rw [hT]
    exact QuotientGroup.eq.trans (by simp [inv_mul_eq_one])
  let φ := MonoidHom.mk' (fun s => j (T s)) fun a b => by rw [← map_mul, key, map_mul, map_mul, hT a, hT b]
  have jc : Continuous j := QuotientGroup.continuous_mk
  refine ⟨_, _, _, inferInstance, inferInstance, φ, j, continuous_iff_isClosed.2 fun F hF => ?_, (QuotientGroup.mk'_surjective _).forall.2 fun t => (r' t).imp fun s => (key s t).2, jc, QuotientGroup.mk'_surjective _, key⟩
  convert isClosedMap_fst_of_compactSpace _ (c.inter (hF.preimage (jc.comp continuous_snd))) using 1
  ext s
  refine ⟨fun h => ⟨(s, T s), ⟨hT s, h⟩, rfl⟩, ?_⟩
  rintro ⟨⟨s, t⟩, ⟨a, b⟩, rfl⟩
  exact Set.mem_of_eq_of_mem (s := F) ((key s t).2 a) b
section
variable {K κ P E E' : Type} [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [MeasureValuedCocycles.Pf P] [Group E] [TopologicalSpace E] [MeasureValuedCocycles.Pf E] [Group E'] [TopologicalSpace E'] [MeasureValuedCocycles.Pf E']
  {j : P →* E} {π : E →* (κ ≃ₐ[K] κ)} {j' : P →* E'} {π' : E' →* (κ ≃ₐ[K] κ)} {l : ℕ} [Fact l.Prime]
omit [MeasureValuedCocycles.Pf P] [MeasureValuedCocycles.Pf E] in
theorem exists_eq_conj_of_isGaloisExtensionByGroup (x : IsGaloisExtensionByGroup j π) (e y) : ∃ z, j z = e * j y * e⁻¹ := x.2.2.2.2.le (π.normal_ker.conj_mem _ (x.2.2.2.2.ge ⟨y, rfl⟩) e)
theorem is_act (x : IsGaloisExtensionByGroup j π) (z : Subgroup.center (P ⧸ sInf (pcS l P)) = ⊥) : ∃ ρ : E →* MulAut (P ⧸ sInf (pcS l P)), (∀ y, Continuous fun e => ρ e y) ∧
    (∀ e y z, j z = e * j y * e⁻¹ → (z : P ⧸ sInf (pcS l P)) = ρ e y) ∧ (∀ q, ρ (j q) = MulAut.conj (q : P ⧸ sInf (pcS l P))) ∧ ∀ e, π.prod ρ e = 1 ↔ e ∈ (sInf (pcS l P)).map j := by
  choose c hc using exists_eq_conj_of_isGaloisExtensionByGroup x
  have i := x.2.1
  let σ : E →* MulAut P := .mk' (fun e => ⟨⟨c e, c e⁻¹, fun y => i (by simp [hc, mul_assoc]), fun y => i (by simp [hc, mul_assoc])⟩, fun y z => i (by simp [hc, mul_assoc])⟩)
    fun a b => MulEquiv.ext fun y => i (show j (c _ _) = j (c _ (c _ _)) by simp [hc, mul_assoc])
  obtain ⟨ρ, r1, r2⟩ := exists_continuous_action_proP_quotient (p := l) σ ((x.1.isClosedEmbedding i).isInducing.continuous_iff.2 (by
    have := x.1
    exact (show Continuous fun z : E × P => z.1 * j z.2 * z.1⁻¹ by fun_prop).congr fun z => (hc _ _).symm))
  have r3 : ∀ e y z, j z = e * j y * e⁻¹ → (z : P ⧸ sInf (pcS l P)) = ρ e y := fun e y z o => by
    rw [i (o.trans (hc e y).symm)]
    exact r2 e y
  have r4 : ∀ q, ρ (j q) = MulAut.conj (q : P ⧸ sInf (pcS l P)) := fun q => MulEquiv.ext (QuotientGroup.mk_surjective.forall.2 fun y => (r3 _ y (q * y * q⁻¹) (by simp)).symm)
  refine ⟨ρ, fun y => r1.comp (continuous_id.prodMk continuous_const), r3, r4, fun e => ⟨fun o => ?_, ?_⟩⟩
  · obtain ⟨q, rfl⟩ := x.2.2.2.2.le (congrArg Prod.fst o)
    exact ⟨q, (QuotientGroup.eq_one_iff q).1 (z.le (Subgroup.mem_center_iff.2 fun g => (mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun ((r4 q).symm.trans (congrArg Prod.snd o)) g)).symm)), rfl⟩
  · rintro ⟨q, m, rfl⟩
    exact Prod.ext (x.2.2.2.2.ge ⟨q, rfl⟩) ((r4 q).trans (by rw [(QuotientGroup.eq_one_iff q).2 m, map_one]; rfl))
theorem is_grp [Algebra.IsAlgebraic K κ] (x : IsGaloisExtensionByGroup j π) (x' : IsGaloisExtensionByGroup j' π') (z : Subgroup.center (P ⧸ sInf (pcS l P)) = ⊥) (o : CarriesOuterActionModulo j π j' π' id (sInf (pcS l P))) :
    ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F) (_ : T2Space F) (a : E →* F) (a' : E' →* F), Continuous a ∧ Function.Surjective a ∧ Continuous a' ∧ Function.Surjective a' ∧
      a.ker = (sInf (pcS l P)).map j ∧ a'.ker = (sInf (pcS l P)).map j' ∧ ∀ e e', a e = a' e' → π e = π' e' := by
  obtain ⟨ρ, r1, r2, r3, r4⟩ := is_act x z
  obtain ⟨τ, t1, t2, t3, t4⟩ := is_act x' z
  have := isClosed_sInf_pcS (p := l) (V := P)
  have k : ∀ e e', π e = π' e' → ∃ q : P, MulAut.conj (q : P ⧸ sInf (pcS l P)) * ρ e = τ e' := fun e e' h => (o e e' h).imp fun q u => MulEquiv.ext (QuotientGroup.mk_surjective.forall.2 fun y => by
    obtain ⟨w, hw⟩ := exists_eq_conj_of_isGaloisExtensionByGroup x e y
    obtain ⟨w', hw'⟩ := exists_eq_conj_of_isGaloisExtensionByGroup x' e' y
    rw [MulAut.mul_apply, ← r2 _ _ _ hw, ← t2 _ _ _ hw']
    exact QuotientGroup.eq.2 (u y w w' hw hw'))
  have p1 : ∀ q, π (j q) = 1 := fun q => x.2.2.2.2.ge ⟨q, rfl⟩
  have p2 : ∀ q, π' (j' q) = 1 := fun q => x'.2.2.2.2.ge ⟨q, rfl⟩
  obtain ⟨F, _, _, _, _, a, a', a1, a2, a3, a4, a5⟩ := is_fp (π.prod ρ) (π'.prod τ) (fun e => by
      obtain ⟨e', h⟩ := x'.2.2.2.1 (π e)
      obtain ⟨q, u⟩ := k e e' h.symm
      exact ⟨(j' q)⁻¹ * e', Prod.ext (by simp [p2, h]) (by simp [t3, ← u])⟩)
    (fun e' => by
      obtain ⟨e, h⟩ := x.2.2.2.1 (π' e')
      obtain ⟨q, u⟩ := k e e' h
      exact ⟨j q * e, Prod.ext (by simp [p1, h]) (by simp [r3, ← u])⟩) (by
    convert (isClosed_eq (x.2.2.1.comp continuous_fst) (x'.2.2.1.comp continuous_snd)).inter (isClosed_iInter fun y => isClosed_eq ((r1 y).comp continuous_fst) ((t1 y).comp continuous_snd)) using 1
    ext
    simp [Prod.ext_iff, MulEquiv.ext_iff])
  refine ⟨F, _, _, ‹_›, ‹_›, a, a', a1, a2, a3, a4, Subgroup.ext fun e => ?_, Subgroup.ext fun e => ?_, fun e e' h => congrArg Prod.fst ((a5 e e').1 h)⟩
  · rw [← r4, MonoidHom.mem_ker, ← a'.map_one, a5, map_one]
  · rw [← t4, MonoidHom.mem_ker, ← a.map_one, eq_comm, a5, map_one, eq_comm]
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.C
