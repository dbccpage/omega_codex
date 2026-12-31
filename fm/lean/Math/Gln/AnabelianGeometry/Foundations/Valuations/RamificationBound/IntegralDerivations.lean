import Gln.AnabelianGeometry.Foundations.Valuations.RamificationBound.FieldOfCover
import Gln.AnabelianGeometry.Foundations.Curves.Residues.ExactDifferentialDivisor
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.IntegralDerivations
open HE HR LocalFrobenius ComapCoprimePartFixed FieldOfCover FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂
section I
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] [Finite ka] (p : ℕ) [Fact p.Prime] [CharP ka p] (hK : B.IsFunField ka K)
  {v : B.HPlace ka K} {t u : K} (ht : B.IsUnif v t) (hu : u ∈ v.1)
include p hK ht hu
theorem derivation_mem_valuationSubring (δ : Derivation ka K K) (h1 : δ t = 1) : δ u ∈ v.1 := by
  by_contra hn
  have hb := base_holds ka K hK
  obtain ⟨τ, h⟩ := FunctionFieldResidues₂.exists_res hK
  obtain ⟨f, hf, hf0⟩ := ExactWeilDifferential.tr_ne hb v
  have d0 : δ u ≠ 0 := fun e => hn (e ▸ v.1.zero_mem)
  have o : Og v (δ u)⁻¹ 1 := BoundedPoleProjection.of_lt (by
    rw [← ValuationSubring.valuation_le_one_iff, not_le] at hn
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hn)
  apply hf0
  rw [← h.sim v t f ht hf, ← inv_mul_cancel_right₀ d0 (f * t⁻¹), ← DerivationPairingChainRule.chain p hK _ (h.L v) δ t h1, ← zpow_neg_one t]
  exact h.reg v _ _ (BoundedPoleProjection.mono (BoundedPoleProjection.mul (BoundedPoleProjection.mul (BoundedPoleProjection.of_mem hf) (BoundedPoleProjection.pw ht _)) o) (by omega)) (BoundedPoleProjection.of_mem hu)
theorem int1 {E : Type} [Field E] (φ : K →+* E) (δ : K →+ E) (hd : ∀ x y, δ (x * y) = φ x * δ y + φ y * δ x) (h1 : δ t = 1) :
    ∃ a ∈ v.1, φ a = δ u := by
  let _ : Algebra K E := φ.toAlgebra
  let _ : Algebra ka E := (φ.comp (algebraMap ka K)).toAlgebra
  have : IsScalarTower ka K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hφ : ∀ x, φ x = algebraMap K E x := fun _ => rfl
  have hp : ∀ (x : K) n, δ (x ^ (n + 1)) = (n + 1 : ℕ) * φ x ^ n * δ x := fun x n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, hd, ih, map_pow]; push_cast; ring
  have hc : ∀ c : ka, δ (algebraMap ka K c) = 0 := fun c => by
    have := Fintype.ofFinite ka
    have := hp (algebraMap ka K c) (Fintype.card ka - 1)
    rwa [Nat.sub_add_cancel Fintype.card_pos, ← map_pow, FiniteField.pow_card, ← map_natCast (algebraMap ka E),
      FiniteField.cast_card_eq_zero, map_zero, zero_mul, zero_mul] at this
  let d : K →ₗ[ka] E := ⟨δ.toAddHom, fun c x => by
    show δ (c • x) = c • δ x
    rw [Algebra.smul_def, hd, hc, mul_zero, add_zero, Algebra.smul_def]; rfl⟩
  have hdd : ∀ x, d x = δ x := fun _ => rfl
  obtain ⟨r, hr⟩ := (Algebra.linearMap K E).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap K E).injective)
  let δ0 : Derivation ka K K := Derivation.mk' (r.restrictScalars ka ∘ₗ d) fun a b => by
    show r (δ (a * b)) = a • r (δ b) + b • r (δ a)
    rw [hd, ← r.map_smul, ← r.map_smul, ← map_add, Algebra.smul_def, Algebra.smul_def]; rfl
  have h0 : δ0 t = 1 := by
    show r (δ t) = 1
    have := LinearMap.congr_fun hr 1
    simpa [h1] using this
  refine ⟨δ0 u, derivation_mem_valuationSubring p hK ht hu δ0 h0, sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ka _).1 fun la => ?_)⟩
  have := DerivationPairingChainRule.chain p hK (LinearMap.mk₂ ka (fun f g => la (f • d g)) (fun a b c => by simp [add_smul])
    (fun a b c => by simp [smul_assoc]) (fun a b c => by simp) (fun a b c => by rw [d.map_smul, smul_comm, la.map_smul]))
    (fun f g h => by
      simp only [LinearMap.mk₂_apply, hdd, hd, ← map_add, Algebra.smul_def, map_mul, hφ]; congr 1; ring) δ0 t h0 1 u
  simp only [LinearMap.mk₂_apply, hdd, h1, one_mul, Algebra.smul_def, mul_one, map_one] at this
  rw [map_sub, this, hφ, sub_self]
end I
variable {K : Type} [Field K] {H : Subgroup (GK K)} {s : ClosureValuationSubring K} {t : Cl K}
theorem uf_map_iff_isUnif {ka' K' : Type} [Field ka'] [Field K'] [Algebra ka' K'] (φ : K' →+* Cl K) (h : ∀ y, ProductFormulaTraceTheory.IsSeparableFixedBy H y ↔ ∃ x, y = φ x)
    (v : B.HPlace ka' K') (hv : s.comap φ = v.1) (a : K') : IsUniformizerFixedBy H s (φ a) ↔ B.IsUnif v a := by
  obtain ⟨v, hv'⟩ := v
  subst hv
  refine ⟨fun e => ⟨(vlt _ _ _).2 e.2.1, fun b hb => (vle _ _ _ _).2 (e.2.2 _ ((h _).2 ⟨b, rfl⟩) ((vlt _ _ _).1 hb))⟩,
    fun e => ⟨(h _).2 ⟨a, rfl⟩, (vlt _ _ _).1 e.1, fun y hy hl => ?_⟩⟩
  obtain ⟨b, rfl⟩ := (h y).1 hy
  exact (vle _ _ _ _).1 (e.2 b ((vlt _ _ _).2 hl))
theorem out_ne (hs : s ≠ ⊤) : (mk H s).out ≠ ⊤ := by
  obtain ⟨g, -, e⟩ := (mk_eq (mk H s)).1 rfl
  exact e ▸ act_ne g hs
theorem out_cm {K' : Type} [Field K'] (φ : K' →+* Cl K) (h : ∀ x, ProductFormulaTraceTheory.IsSeparableFixedBy H (φ x)) : (mk H s).out.comap φ = s.comap φ := by
  obtain ⟨g, hg, e⟩ := (mk_eq (mk H s)).1 rfl
  ext x
  rw [← e, ValuationSubring.mem_comap, ValuationSubring.mem_comap, mem_act, (h x).2 _ (H.inv_mem hg)]
def GaloisDiscreteIntegralDerivations (K : Type) [Field K] : Prop := ∀ H : Subgroup (GK K), IsOpenGaloisSubgroup₂ H → (∀ g : GK K, (∀ y, ProductFormulaTraceTheory.IsSeparableFixedBy H y → g y = y) → g ∈ H) ∧
  ∀ s ≠ ⊤, ∀ t, IsUniformizerFixedBy H s t → 0 < s.valuation t ∧ (∀ y, ProductFormulaTraceTheory.IsSeparableFixedBy H y → y ≠ 0 → ∃ c : ℤ, s.valuation y = s.valuation t ^ c) ∧
    ∀ δ : Cl K →+ Cl K, (∀ x y, ProductFormulaTraceTheory.IsSeparableFixedBy ⊥ x → ProductFormulaTraceTheory.IsSeparableFixedBy ⊥ y → δ (x * y) = x * δ y + y * δ x) → δ t = 1 → ∀ u, ProductFormulaTraceTheory.IsSeparableFixedBy H u → u ∈ s → δ u ∈ s
theorem lk (hD : FieldOfCoverExists) {l p : ℕ} [Fact l.Prime] {ka : Type} [Field ka] [Algebra ka K] (hB : IsFunctionFieldCharPrimeToEll l p ka K) : GaloisDiscreteIntegralDerivations K := by
  intro H hH
  obtain ⟨ka', K', _, _, _, j, i, r, b, hB', -, h1, h2, h3⟩ := hD l p ka K hB H hH
  let φ : K' →+* Cl K := j.toRingHom.comp (algebraMap K' _)
  have hφ : ∀ x, ProductFormulaTraceTheory.IsSeparableFixedBy H (φ x) := fun x => (h2 _).2 ⟨x, rfl⟩
  obtain ⟨hp, -, _, _, hK⟩ := hB'
  have := Fact.mk hp
  refine ⟨fun g hg => ?_, fun s hs t ht => ?_⟩
  · let g' : GK K' := { (j.trans g.toRingEquiv).trans j.symm with
      commutes' := fun x => j.symm_apply_eq.2 (hg _ (hφ x)) }
    have : g = (i g').1 := AlgEquiv.ext fun x => by
      obtain ⟨x, rfl⟩ := j.surjective x
      rw [← h1]; exact (j.apply_symm_apply _).symm
    exact this ▸ (i g').2
  obtain ⟨v, hv⟩ : ∃ v : B.HPlace ka' K', s.comap φ = v.1 := by
    refine ⟨b.symm ⟨mk H s, out_ne hs⟩, ?_⟩
    rw [← (h3 _).1, b.apply_symm_apply, ← out_cm φ hφ]; rfl
  obtain ⟨a, rfl⟩ : ∃ a, t = φ a := (h2 t).1 ht.1
  have ha := (uf_map_iff_isUnif φ h2 v hv a).1 ht
  refine ⟨zero_lt_iff.2 (by simpa using BoundedPoleProjection.ne0 ha), fun y hy y0 => ?_, fun δ hd d1 u hu hus => ?_⟩
  · obtain ⟨x, rfl⟩ : ∃ a, y = φ a := (h2 y).1 hy
    obtain ⟨D, hD⟩ := (base_holds ka' K' hK).2.2.2.2.1 x (by simpa using y0)
    have := hD v a ha
    rw [← hv] at this
    exact ⟨D v, (comap_valuation_eq_zpow_iff _ _ _ _ _).1 this⟩
  · obtain ⟨x, rfl⟩ : ∃ a, u = φ a := (h2 u).1 hu
    obtain ⟨z, hz, e⟩ := int1 p hK ha (u := x) (hv ▸ hus) φ (δ.comp φ.toAddMonoidHom)
      (fun x y => (congrArg δ (map_mul φ x y)).trans (hd _ _ (fixedBy_of_le bot_le (hφ x)) (fixedBy_of_le bot_le (hφ y)))) d1
    rw [← hv] at hz
    exact (show φ z = δ (φ x) from e) ▸ hz
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.IntegralDerivations
