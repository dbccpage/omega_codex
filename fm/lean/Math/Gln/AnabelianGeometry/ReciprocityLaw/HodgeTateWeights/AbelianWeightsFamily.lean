import Gln.AnabelianGeometry.ReciprocityLaw.Motives.Embedding
import Gln.AnabelianGeometry.ReciprocityLaw.Motives.TorsionBases

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights.AbelianWeights
open ProPGrothendieck.FW Motives

section constants
variable {k k' F : Type} [Field k] [Field k'] [Field F] [Algebra k F] [Algebra k' F]
  (h : Set.range (algebraMap k F) = Set.range (algebraMap k' F))

def placeEquiv : Pl k F ≃ Pl k' F :=
  Equiv.subtypeEquivRight fun V => and_congr_left' <|
    (Set.range_subset_iff (s := (V : Set F))).symm.trans (h ▸ Set.range_subset_iff)

theorem principal_le_comap : Embed.principal k F ≤
    (Embed.principal k' F).comap (Finsupp.domCongr (M := ℤ) (placeEquiv h)).toAddMonoidHom := by
  rw [AddSubgroup.closure_le]
  rintro D ⟨f, hf, hD⟩
  exact AddSubgroup.subset_closure ⟨f, hf, fun V => hD ((placeEquiv h).symm V)⟩

include h in
theorem exists_torsionEquiv :
    ∃ t : To k F ≃+ To k' F, ∀ (s : F →+* F) (x y : To k F), Ph s x y → Ph s (t x) (t y) := by
  let e := placeEquiv h
  let c : Pic k F ≃+ Pic k' F :=
    QuotientAddGroup.congr (Embed.principal k F) (Embed.principal k' F) (Finsupp.domCongr e) <|
      le_antisymm (AddSubgroup.map_le_iff_le_comap.2 (principal_le_comap h)) fun D hD =>
        ⟨_, principal_le_comap h.symm hD, (Finsupp.domCongr e).apply_symm_apply D⟩
  let t : To k F ≃+ To k' F := (c.addSubgroupMap _).trans (.addSubgroupCongr c.map_torsion)
  have ht {x : To k F} {D : Pl k F →₀ ℤ} (hx : x.1 = D) :
      (t x).1 = (D.mapDomain e : Pl k' F →₀ ℤ) := by
    rw [← Finsupp.equivMapDomain_eq_mapDomain]
    exact congrArg c hx
  refine ⟨t, fun s x y ⟨D, r, hr, hx, hy⟩ => ⟨_, e ∘ r ∘ e.symm, fun W => hr _, ht hx, ?_⟩⟩
  rw [ht hy, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  rfl

end constants

theorem exists_algebra {k k' F : Type} [Field k] [Field k'] [Field F] [Algebra k' F]
    (τ : k' ≃+* k) {J : Set F} (hJ : IntermediateField.adjoin k' J = ⊤) :
    ∃ _ : Algebra k F, (∀ c, algebraMap k F (τ c) = algebraMap k' F c) ∧
      IntermediateField.adjoin k J = ⊤ ∧ Algebra.trdeg k F = Algebra.trdeg k' F := by
  let _ := τ.toRingHom.toAlgebra
  let A := ((algebraMap k' F).comp τ.symm.toRingHom).toAlgebra
  have h (c) : algebraMap k F (τ c) = algebraMap k' F c := congrArg _ (τ.symm_apply_apply c)
  have : IsScalarTower k' k F := .of_algebraMap_eq fun c => (h c).symm
  have : Algebra.IsAlgebraic k' k := ⟨τ.surjective.forall.2 isAlgebraic_algebraMap⟩
  refine ⟨A, h, IntermediateField.adjoin_eq_top_of_adjoin_eq_top k' hJ, ?_⟩
  rw [← trdeg_add_eq k' k (A := F), trdeg_eq_zero (A := k), zero_add]

variable {ℓ : ℕ} [Fact ℓ.Prime]

def IsTorsionBasis {T : Type} [AddCommGroup T] {w : ℕ} (b : (Fin w → ℚ_[ℓ]) →+ T) : Prop :=
  (∀ v, b v = 0 ↔ ∀ i, ‖v i‖ ≤ 1) ∧ ∀ x (n : ℕ), ℓ ^ n • x = 0 → x ∈ b.range

theorem IsTorsionBasis.exists_equiv_pi {r w : ℕ} {n : Fin r → ℕ} {T T' : Fin r → Type}
    [∀ i, AddCommGroup (T i)] [∀ i, AddCommGroup (T' i)] {b : (Fin w → ℚ_[ℓ]) →+ ∀ i, T i}
    (hb : IsTorsionBasis b) (t : ∀ i, T i ≃+ T' i) {c : ∀ i, (Fin (n i) → ℚ_[ℓ]) →+ T' i}
    (hc : ∀ i, IsTorsionBasis (c i)) :
    ∃ E : (Fin w → ℚ_[ℓ]) ≃ₗ[ℚ_[ℓ]] ∀ i, Fin (n i) → ℚ_[ℓ], ∀ v i, c i (E v i) = t i (b v i) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ i, Fin (n i))
  let P : (Fin m → ℚ_[ℓ]) ≃ₗ[ℚ_[ℓ]] ∀ i, Fin (n i) → ℚ_[ℓ] :=
    (LinearEquiv.funCongrLeft _ _ e).trans (.piCurry _ fun _ _ => ℚ_[ℓ])
  let d : (Fin m → ℚ_[ℓ]) →+ ∀ i, T i := .mk' (fun v i => (t i).symm (c i (P v i)))
    fun v v' => funext fun i => by simp only [map_add, Pi.add_apply]
  have hd : IsTorsionBasis d := by
    refine ⟨fun v => ?_, fun x j hx => ?_⟩
    · rw [funext_iff, e.surjective.forall, Sigma.forall]
      exact forall_congr' fun i => (t i).symm.map_eq_zero_iff.trans ((hc i).1 _)
    · choose v hv using fun i => (hc i).2 (t i (x i)) j (by
        rw [← map_nsmul, AddEquiv.map_eq_zero_iff]
        exact congrFun hx i)
      obtain ⟨v, rfl⟩ := P.surjective v
      exact ⟨v, funext fun i => (t i).symm_apply_eq.2 (hv i)⟩
  obtain ⟨E, hE⟩ := exists_equiv_of_torsion b d hb.1 hd.1 hb.2 hd.2
  exact ⟨E.trans P, fun v i => (t i).symm_apply_eq.1 (congrFun (hE v) i)⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights.AbelianWeights
