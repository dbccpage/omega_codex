import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.InfinitePlaces
import Gln.AutomorphicForms.GeneralLinear.Assembly.Theorems.AllNumberFields

open NumberField Filter RamanujanSelberg Matrix

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top

theorem irr_proj {d : ℕ} (W : Submodule ℂ (Fin d → ℂ)) : ∃ P : Matrix (Fin d) (Fin d) ℂ, IsStarProjection P ∧ (∀ x, P *ᵥ x ∈ W) ∧ ∀ x ∈ W, P *ᵥ x = x := by
  let W' : Submodule ℂ (EuclideanSpace ℂ (Fin d)) := W.comap (WithLp.linearEquiv 2 ℂ (Fin d → ℂ)).toLinearMap
  have e : ∀ x, (toEuclideanCLM (𝕜 := ℂ) (n := Fin d)).symm W'.starProjection *ᵥ x = (W'.starProjection (WithLp.toLp 2 x)).ofLp := fun x => by
    conv_rhs => rw [← (toEuclideanCLM (𝕜 := ℂ) (n := Fin d)).apply_symm_apply W'.starProjection]
    rfl
  refine ⟨_, (isStarProjection_starProjection (U := W')).map (toEuclideanCLM (𝕜 := ℂ) (n := Fin d)).symm, fun x => ?_, fun x hx => ?_⟩
  · rw [e]
    exact W'.starProjection_apply_mem _
  · rw [e, Submodule.starProjection_eq_self_iff.2 (show WithLp.toLp 2 x ∈ W' from hx)]

theorem irr_split {H : Type} [Group H] [TopologicalSpace H] {d : ℕ} (ρ : Param H d) (fin : (Set.range ρ).Finite) (W : Submodule ℂ (Fin d → ℂ))
    (h : ∀ g, ∀ x ∈ W, (ρ g).val *ᵥ x ∈ W) (h0 : W ≠ ⊥) (h1 : W ≠ ⊤) : ∃ (e e' : ℕ) (σ : Param H e) (σ' : Param H e'), e ≠ 0 ∧ e' ≠ 0 ∧
      (Set.range σ).Finite ∧ (Set.range σ').Finite ∧ ∀ g, (ρ g).val.charpoly.roots = (σ g).val.charpoly.roots + (σ' g).val.charpoly.roots := by
  obtain ⟨P, p1, m, fx⟩ := irr_proj W
  have p2 : P ≠ 0 := fun e => h0 (W.eq_bot_iff.2 fun x hx => by rw [← fx x hx, e, zero_mulVec])
  have p3 : 1 - P ≠ 0 := fun e => h1 (Submodule.eq_top_iff'.2 fun x => by simpa [← sub_eq_zero.1 e] using m x)
  have k : ∀ g, P * (ρ g).val * P = (ρ g).val * P := fun g => ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, fx _ (h g _ (m x))]
  have p4 : ∀ g, Commute P (ρ g).val := fun g => by
    have := congrArg conjTranspose (k g⁻¹)
    have s : Pᴴ = P := p1.isSelfAdjoint.star_eq
    simp only [param_inv, conjTranspose_mul, conjTranspose_conjTranspose, s, ← mul_assoc] at this
    exact this.symm.trans (k g)
  have p5 : ∀ g, Commute (1 - P) (ρ g).val := fun g => (Commute.one_left _).sub_left (p4 g)
  obtain ⟨e, σ, V, -, v2, v3⟩ := cut_param H d ρ P p1 p4
  obtain ⟨e', σ', U, -, w2, w3⟩ := cut_param H d ρ _ p1.one_sub p5
  have tr : ∀ g, (ρ g).val.trace = (σ g).val.trace + (σ' g).val.trace := fun g => by
    rw [v3, w3, trace_cut, trace_cut, v2, w2, ← trace_add, ← add_mul, add_sub_cancel, one_mul]
  have f : ∀ {e : ℕ} (σ : Param H e) (V : Matrix (Fin d) (Fin e) ℂ), (∀ g, (σ g).val = Vᴴ * (ρ g).val * V) → (Set.range σ).Finite := fun σ V v =>
    ((fin.image fun A => Vᴴ * A.val * V).preimage Subtype.val_injective.injOn).subset (by rintro _ ⟨g, rfl⟩; exact ⟨_, ⟨g, rfl⟩, (v g).symm⟩)
  refine ⟨e, e', σ, σ', ?_, ?_, f σ V v3, f σ' U w3, fun g => vandermonde_moment_uniqueness.2 _ _ (fun z => ?_) fun j _ => ?_⟩
  · rintro rfl; exact p2 (by rw [← v2]; ext; simp [mul_apply])
  · rintro rfl; exact p3 (by rw [← w2]; ext; simp [mul_apply])
  · simp only [Multiset.mem_add] at z
    rcases z with z | z | z <;> simpa using s_uni _ _ _ z
  · rw [Multiset.map_add, Multiset.sum_add, uni_pow, uni_pow, uni_pow, ← map_pow, ← map_pow, ← map_pow, tr]

theorem s_irr : St_irr := by
  intro unz abs F K _ _ i b gal f S a r hf fin hr V hV
  by_contra! hn
  obtain ⟨P, hP⟩ := unz _ _ r.toMonoidHom fin
  let ρ : Param (GaloisGroup K) f.n := ⟨⟨⟨fun g => ⟨_, hP g⟩, Subtype.ext (by simp)⟩, fun g g' => Subtype.ext (by simp [mul_assoc])⟩,
    (Units.continuous_val.comp ((continuous_const.mul r.continuous).mul continuous_const)).subtype_mk _⟩
  have e : ∀ g, (ρ g).val = P.val * (r g).val * P⁻¹.val := fun _ => rfl
  have fρ : (Set.range ρ).Finite := ((fin.image fun A => P.val * A.val * P⁻¹.val).preimage Subtype.val_injective.injOn).subset
    (by rintro _ ⟨g, rfl⟩; exact ⟨_, ⟨g, rfl⟩, rfl⟩)
  have c : ∀ x, P⁻¹.val *ᵥ P.val *ᵥ x = x := fun x => by rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  obtain ⟨e1, e2, σ, σ', n1, n2, f1, f2, sp⟩ := irr_split ρ fρ (V.comap (mulVecLin P⁻¹.val)) (fun g x hx => by
      show P⁻¹.val *ᵥ _ ∈ V
      rw [e, ← mulVec_mulVec, ← mulVec_mulVec, c]
      exact hV g _ hx)
    (fun h => hn.1 (V.eq_bot_iff.2 fun x hx => by
      rw [← c x, (Submodule.eq_bot_iff _).1 h (P.val *ᵥ x) (show P⁻¹.val *ᵥ _ ∈ V by rwa [c]), mulVec_zero]))
    fun h => hn.2 (Submodule.eq_top_iff'.2 fun x => c x ▸ Submodule.eq_top_iff'.1 h (P.val *ᵥ x))
  obtain ⟨β, rβ, hβ⟩ := gal _ σ f1
  obtain ⟨γ, rγ, hγ⟩ := gal _ σ' f2
  obtain ⟨E, hE⟩ := (s_eig K).1 f S a hf
  refine (((endAll F.toFrame3 K).1 i b).2 _ f.pos E).2 β γ rβ rγ ?_
  filter_upwards [ev_notMem S, hr, hβ, hγ] with v hv h h1 h2
  obtain ⟨⟨𝔓, p1, p2⟩, ex⟩ := abs K v
  obtain ⟨g, hg⟩ := ex 𝔓 p1 p2
  have rt : ∀ {Q : Polynomial ℂ} {m}, Q = pol m → m = Q.roots := fun h => by rw [h, pol, Polynomial.roots_multiset_prod_X_sub_C]
  have b1 : β v = (σ g).val.charpoly.roots := rt ((h1 𝔓 p1 p2 g).2 hg)
  have b2 : γ v = (σ' g).val.charpoly.roots := rt ((h2 𝔓 p1 p2 g).2 hg)
  refine ⟨fun z => n1 ?_, fun z => n2 ?_, ?_⟩
  · rw [← uni_card (σ g), ← b1, z, Multiset.card_zero]
  · rw [← uni_card (σ' g), ← b2, z, Multiset.card_zero]
  · rw [hE v hv, b1, b2, ← sp, rt ((h 𝔓 p1 p2 g).2 hg), e, coe_units_inv, charpoly_units_conj]

end GeneralLinearForms.LanglandsGroupStatements
