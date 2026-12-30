import Gln.ArtinConjecture.AllFieldsProofs.Selmer.FreeComplement.Defs
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.FreeComplement.WildSubgroupSaturated
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.LocalGroup
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FreeLiftOfSaturation
open ArtinAllFields ArtinAllFields.EF ArtinSoluble Gal IsLocalRing

variable {p : ℕ} [Fact p.Prime]

theorem free_quot {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [T2Space G] (W : Subgroup G)
    (hW : IsClosed (W : Set G)) (psat : ∀ c : G, c ^ p ∈ W → c ∈ W) (tors : ∀ c : G, IsOfFinOrder c → c ∈ W) :
    ∃ (r : ℕ) (q : G →* Multiplicative (Fin r → ℤ_[p])) (s : Multiplicative (Fin r → ℤ_[p]) →* G),
      (∀ z, q (s z) = z) ∧ (∀ c ∈ W, q c = 1) ∧ ∀ c, q c = 1 → c ∈ W := by
  classical
  obtain ⟨n, q0, s0, qs0, hq0⟩ := IsFiniteZpModule.exists_torus (p := p) G
  let f : Multiplicative (Fin n → ℤ_[p]) →ₜ* G := ⟨(s0 : Multiplicative (Fin n → ℤ_[p]) →* G), IsFiniteZpModule.continuous (p := p) _⟩
  obtain ⟨M, hM⟩ := IsFiniteZpModule.exists_submodule f W hW
  have hM' : ∀ x, x ∈ M ↔ s0 (Multiplicative.ofAdd x) ∈ W := hM
  have back : ∀ c : G, s0 (q0 c) * c⁻¹ ∈ W := fun c => tors _ ((hq0 _).2 (by simp [qs0]))
  have memW : ∀ c, c ∈ W ↔ s0 (q0 c) ∈ W := fun c =>
    ⟨fun h => by simpa using W.mul_mem (back c) h, fun h => by simpa using W.mul_mem (W.inv_mem (back c)) h⟩
  have satk : ∀ (k : ℕ) (x : Fin n → ℤ_[p]), ((p : ℤ_[p]) ^ k) • x ∈ M → x ∈ M := by
    intro k
    induction k with
    | zero => intro x h; simpa using h
    | succ k ih =>
      intro x h
      rw [pow_succ, mul_smul] at h
      have h2 := ih _ h
      rw [hM'] at h2 ⊢
      apply psat
      have e : Multiplicative.ofAdd x ^ p = Multiplicative.ofAdd ((p : ℤ_[p]) • x) := by
        rw [← ofAdd_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[p]]
      rw [← map_pow, e]; exact h2
  have : NoZeroSMulDivisors ℤ_[p] ((Fin n → ℤ_[p]) ⧸ M) := ⟨fun {a y} h => by
    induction y using Submodule.Quotient.induction_on with
    | _ x =>
      by_cases ha : a = 0
      · exact Or.inl ha
      right
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h
      rw [Submodule.Quotient.mk_eq_zero]
      have e2 : ((PadicInt.unitCoeff ha)⁻¹ : ℤ_[p]ˣ) * a = (p : ℤ_[p]) ^ a.valuation := by
        rw [Units.inv_mul_eq_iff_eq_mul]; exact PadicInt.unitCoeff_spec ha
      apply satk a.valuation x
      have h3 := M.smul_mem (((PadicInt.unitCoeff ha)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) h
      rwa [← mul_smul, e2] at h3⟩
  have : Module.Free ℤ_[p] ((Fin n → ℤ_[p]) ⧸ M) := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasis ℤ_[p] ((Fin n → ℤ_[p]) ⧸ M)
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property M.mkQ LinearMap.id M.mkQ_surjective
  let L1 : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] (Fin _ → ℤ_[p]) := b.equivFun.toLinearMap ∘ₗ M.mkQ
  let L2 : (Fin _ → ℤ_[p]) →ₗ[ℤ_[p]] (Fin n → ℤ_[p]) := σ ∘ₗ b.equivFun.symm.toLinearMap
  have L12 : ∀ z, L1 (L2 z) = z := fun z => by
    change b.equivFun (M.mkQ (σ (b.equivFun.symm z))) = z
    have h := LinearMap.congr_fun hσ (b.equivFun.symm z)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
    rw [h]; exact b.equivFun.apply_symm_apply z
  have L1z : ∀ x, L1 x = 0 ↔ x ∈ M := fun x => by
    simp only [L1, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨_, (AddMonoidHom.toMultiplicative L1.toAddMonoidHom).comp q0.toMonoidHom, s0.toMonoidHom.comp (AddMonoidHom.toMultiplicative L2.toAddMonoidHom),
    fun z => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · simp only [MonoidHom.comp_apply]
    exact Multiplicative.toAdd.injective (by simpa [qs0] using L12 (Multiplicative.toAdd z))
  · simp only [MonoidHom.comp_apply]
    have : L1 (Multiplicative.toAdd (q0 c)) = 0 := (L1z _).2 ((hM' _).2 (by simpa using (memW c).1 hc))
    exact Multiplicative.toAdd.injective (by simpa using this)
  · simp only [MonoidHom.comp_apply] at hc
    have : L1 (Multiplicative.toAdd (q0 c)) = 0 := by
      have := congrArg Multiplicative.toAdd hc; simpa using this
    exact (memW c).2 (by simpa using (hM' _).1 ((L1z _).1 this))

theorem wildCl_closed {D : ArtinAllFields.EF.Setting p} (S : D.K.Lev) : IsClosed (wildCl S : Set S.LevelClassGroup) := by
  classical
  have : Fintype (ArtinAllFields.EF.RankInduction₂.WildPrime D.K) := Fintype.ofFinite _
  let K : ArtinAllFields.EF.RankInduction₂.WildPrime D.K → Subgroup S.LevelClassGroup := fun v => (Dec v.1).map S.toCl.toMonoidHom
  have cK : ∀ v, IsCompact (K v : Set S.LevelClassGroup) := fun v => by
    have h : IsCompact (Dec v.1 : Set D.K.G) :=
      (v.1.place.isClosed_D.preimage continuous_subtype_val).isCompact
    simpa [K] using h.image S.toCl.continuous
  have e : wildCl S = ⨆ v, K v := by
    rw [wildCl, ← Set.iUnion_subtype (fun v : D.K.Prime => Wild v) (fun v => (S.toCl : D.K.G → S.LevelClassGroup) '' (Dec v.1 : Set D.K.G)),
      Subgroup.closure_iUnion]
    congr 1; funext v
    rw [show (S.toCl : D.K.G → S.LevelClassGroup) '' (Dec v.1 : Set D.K.G) = (K v : Set S.LevelClassGroup) by simp [K]]
    exact Subgroup.closure_eq _
  have fin : ∀ s : Finset (ArtinAllFields.EF.RankInduction₂.WildPrime D.K), IsCompact (((⨆ v ∈ s, K v : Subgroup S.LevelClassGroup)) : Set S.LevelClassGroup) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s _ ih =>
      rw [Finset.iSup_insert, Subgroup.mul_normal]
      exact (cK a).mul ih
  rw [e]
  simpa using (fin Finset.univ).isClosed

theorem full_of {E : ImagQuad p} {F : Fld E} {S : F.Lev} (hF : F.F1) (hS : S.L1) : S.Full :=
  ⟨⟨E.v, ⟨1, one_mem _, one_smul ..⟩, hF _ E.v_mem⟩, ⟨E.star.v, E.star_P ▸ ⟨1, one_mem _, one_smul ..⟩, hF _ E.star.v_mem⟩, hS⟩

theorem sat_of {D : ArtinAllFields.EF.Setting p} {S : D.K.Lev} (hS : S.L1) (hd : S.IsDeep) : Sat S := by
  obtain ⟨r, q, s, qs, qW, qk⟩ := free_quot (wildCl S) (wildCl_closed S)
    (fun c hc => ThetaMeasures.WildClassSaturation.wildCl_sat (full_of (Setting.f1 D) hS) hd hc)
    (fun c o => ThetaMeasures.WildClassSaturation.torsion_wild (Setting.f1 D) hS hd o)
  exact ⟨r, q, s, qs, qW, fun c hc => ⟨c, qk c hc, 1, IsOfFinOrder.one, (mul_one c).symm⟩⟩

end ArtinAllFieldsProofs.FreeLiftOfSaturation
