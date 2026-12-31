import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.Main
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.PrincipalSeries
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.FrameConstruction
open Ch ArtinAllFields.Cx
open scoped CategoryTheory ArtinAllFields.CyclicPatchedModules
open CyclicPatchedModules (mat Cap capDeg ParameterIdeal spanPSupIU)
variable {p n q r : ℕ} [Fact p.Prime] {K A R R' : Type} [Field K] [NumberField K] [CommRing A] [Algebra ℤ_[p] A] [CommRing R] [Algebra ℤ_[p] R]
  [CommRing R'] [Algebra ℤ_[p] R'] {X : Side p K} {S T : Set (Pl K)} {la : (Af K)ˣ → A}
  {δ : Fin (n + 1) → (Af K)ˣ →* Aˣ} {χ : (Af K)ˣ →* Aˣ} {u : Fin (r + 1) → Kˣ} {σ : Fin (r + 1)} {τ : Fin (r + 1) → Chr q K} {ψ : Fin (r + 1) → Chr p K}
  {𝓘 : Types} {s D : ℕ} [NeZero q] (κ : X.KroneckerData A) (pos : n ≠ 0) (hs : S.ncard ≤ s) (hD : deg K ≤ D) (ba : IsBasis S u σ τ ψ) (st : IsStage X S δ χ u τ)
  (pr : IsProper n 𝓘) (b : Bool)

def frameBound (n s D : ℕ) : ℕ := (bounded n s D).choose

include pos hs hD ba st pr

theorem exists_setup : Nonempty (Setup κ (psHyp X S 𝓘 fun i : Fin n => δ i.castSucc / χ) (δ (.last n) / χ) (params S (δ (.last n)) u) τ ψ b (frameBound n s D)) := by
  obtain ⟨ch, cl, gl, co, fr⟩ := st
  generalize eU : params S (δ (.last n)) u = U at *
  have sm (i) : IsLocallyConstant (⇑(δ i / χ) ∘ part S) := (ch.smooth i).div (cl.smooth.comp_continuous (Lc.continuous_part S))
  have hγ : IsChar p S fun i : Fin n => δ i.castSucc / χ := ⟨ch.lev, ch.nil, fun _ => sm _⟩
  have ok : (psHyp X S 𝓘 fun i : Fin n => δ i.castSucc / χ).Ok (δ (.last n) / χ) := ⟨⟨ch.lev, ch.nil, fun _ => sm _⟩, pos, pr, .inl ⟨_, rfl⟩⟩
  obtain ⟨R₁, R₂, _, _, _, _, φ₁, φ, s₁, s₂, k₁, k₂, z, fr⟩ : ∃ (R₁ R₂ : Type) (_ : CommRing R₁) (_ : CommRing R₂) (_ : Algebra ℤ_[p] R₁) (_ : Algebra ℤ_[p] R₂)
      (φ₁ : A →+* R₁) (φ : R₁ →+* R₂), Function.Surjective φ₁ ∧ Function.Surjective (φ.comp φ₁) ∧ RingHom.ker φ₁ = ParameterIdeal U ∧ RingHom.ker (φ.comp φ₁) = spanPSupIU p U ∧
      (p : R₂) = 0 ∧ TorFree p R₂ S X.P fun i : Fin n => eps p .univ R₂ * chr (φ.comp φ₁) (δ i.castSucc / χ) := by
    have z : (p : A ⧸ spanPSupIU p U) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
    refine ⟨A ⧸ ParameterIdeal U, A ⧸ spanPSupIU p U, inferInstance, inferInstance, inferInstance, inferInstance, Ideal.Quotient.mk _, Ideal.Quotient.factor le_sup_right, ?_⟩
    rw [Ideal.Quotient.factor_comp_mk]
    refine ⟨Ideal.Quotient.mk_surjective, Ideal.Quotient.mk_surjective, Ideal.mk_ker, Ideal.mk_ker, z, fun Δ a b c ρ e => fr Δ a b c ρ fun t w => (e t w).trans ?_⟩
    simp only [MonoidHom.mul_apply, eps_one X z, one_mul, chr_val, Algebra.smul_def, map_prod, Algebra.algebraMap_self_apply, Ideal.Quotient.algebraMap_eq]
  have one (x) : φ₁ ((δ (.last n) / χ) (part S x)) = 1 := by rw [div_val, map_mul, (RingHom.sub_mem_ker_iff _).1 (k₁.ge (gl x)), ← map_mul, inv_val, map_one]
  have q₁ := quo_ps hγ ok s₁ one
  have q₂ := quo_ps hγ ok s₂ fun x => (congrArg φ (one x)).trans φ.map_one
  have q₃ := quo_ps (φ := φ) (isChar_map hγ φ₁) q₁.tgt (Function.Surjective.of_comp (g := φ₁) s₂) fun _ => φ.map_one
  have c₂ := isChar_eps X (isChar_map hγ (φ.comp φ₁))
  have ps : IsPrincipalSeries (psHyp X S 𝓘 fun i : Fin n => chr (φ.comp φ₁) (δ i.castSucc / χ)) := ⟨inferInstanceAs (Module.Projective R₂ R₂), _, c₂, rfl⟩
  have mp : Modp _ u σ τ ψ := ⟨q₂.tgt, z, ba, ps.deforms, ps.ext.deforms⟩
  obtain ⟨κ₁, e₁⟩ := exists_isKroneckerKernelImage κ ch.nil φ₁
  obtain ⟨κ₂, e₂⟩ := exists_isKroneckerKernelImage κ ch.nil (φ.comp φ₁)
  obtain ⟨⟨v, hv⟩, le⟩ := X.nonempty
  refine ⟨⟨R₁, R₂, φ₁, φ.comp φ₁, φ, _, _, _, _, _, κ₁, κ₂, u, σ, ?_, k₁, k₂, s₂, fun _ => rfl, ?_, e₁, e₂, q₁, q₂, q₃.1, mp, ?_, ?_, fun a => ?_⟩⟩
  · rw [← eU]; funext a; simp only [params, MonoidHom.div_apply, cls_unit cl (ba.unit a), div_one]
  · exact fun _ => rfl
  · refine (bounded n s D).choose_spec p K R₂ R₂ X S ch.lev c₂.nil hs hD _ c₂ v (ch.lev.wild (le.1 hv))
      (fun Δ a b c => fr Δ a b fun t m e => c t m fun i => ?_) _ (X.isSupp_allow ch.lev)
    rw [← Set.inter_eq_left.2 (Set.singleton_subset_iff.2 hv), ← part_part, e, map_one]
  · exact (control n s D).imp fun B h => h p K R₂ R₂ X S ch.lev c₂.nil hs hD _ c₂ fr 𝓘 b pos pr
  obtain ⟨Δ, au, va⟩ : ∃ Δ : A →+* Cyc R₂ q, (∀ x, Cyc.aug R₂ q (Δ x) = φ.comp φ₁ x) ∧
      ∀ i x, Δ (δ i (part S x)) = .single (if i = .last n then τ a (part S x) else 1) (φ.comp φ₁ (δ i (part S x))) := by
    obtain ⟨Δ, au, va⟩ := co a
    generalize φ.comp φ₁ = f
    refine ⟨(MonoidAlgebra.mapRingHom _ f).comp Δ, fun x => Eq.trans ?_ (congrArg f (au x)), by simp [va]⟩
    rw [RingHom.comp_apply]
    induction Δ x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ a b => simp only [map_add, a, b]
    | single g a => simp [aug_single]
  obtain ⟨F, hF, e⟩ := exists_coact (δ := fun i => δ i / χ) cl au (fun i x => by
    rw [← Units.val_mul, MonoidHom.div_apply, div_mul_cancel]; exact va i x) q₂.1 (mp.quo a).1 rfl rfl
    ((LinearMap.toSpanSingleton (Cyc R₂ q) _ (Hyp.upW q _ (1 : R₂))).comp Δ.toSemilinearMap) (fun x => by
      rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, map_smulₛₗ, down_up]; exact (mul_one _).trans (au x)) {b}
  refine ⟨Δ, F, hF, e, au, fun a' => ?_⟩
  have : φ.comp φ₁ (U a') = 0 := k₂.ge (Ideal.mem_sup_right (Ideal.subset_span ⟨a', rfl⟩))
  rw [← eU, params, map_sub, map_one] at this ⊢
  rw [va, if_pos rfl, ba.dual, sub_eq_zero.1 this]
  split_ifs <;> simp [per, MonoidAlgebra.one_def]

theorem exists_stage {ΨE : OrdinaryCoefficientSystem n K A A} {ΨY : OrdinaryCoefficientSystem (n + 1) K A A} (hE : IsDifferentialGraded A ΨE.Ch) (hY : IsDifferentialGraded A ΨY.Ch) (eE : ΨE = X.ord S (δ ·.castSucc) (X.allow S 𝓘) A)
    (eY : ΨY = X.ord S δ (X.allow S (step n 𝓘 {b})) A) :
    ∃ (P : Setup κ (psHyp X S 𝓘 fun i : Fin n => δ i.castSucc / χ) (δ (.last n) / χ) (params S (δ (.last n)) u) τ ψ b (frameBound n s D))
      (D : Data ⟨_, _, .ofSys κ hE, .ofSys κ hY, χ, b⟩ P), IsTwist X (χ / eps p .univ A) hE D.m₀.E ∧ IsTwist X χ hY D.m₀.Y := by
  obtain ⟨P⟩ := exists_setup κ pos hs hD ba st pr b
  have ch := st.char
  obtain ⟨E, iE, tE⟩ := exists_twist (χ := χ / eps p .univ A) (Ψ' := (psHyp X S 𝓘 fun i : Fin n => δ i.castSucc / χ).low) κ pos (δ := (δ ·.castSucc))
    (δ' := fun i => eps p .univ A * (δ i.castSucc / χ)) ⟨ch.lev, ch.nil, fun _ => ch.smooth _⟩ (cls_map₂ st.cls (cls_eps X ch.lev ch.nil) (· / ·))
    (fun i x => by simp [mul_assoc]) hE eE rfl
  obtain ⟨Y, iY, tY⟩ := exists_twist (Ψ' := (psHyp X S 𝓘 fun i : Fin n => δ i.castSucc / χ).high (δ (.last n) / χ) {b}) κ n.succ_ne_zero (δ' := fun i => δ i / χ) ch st.cls
    (by simp) hY eY (by rw [Side.ord, Side.ps, BorelIwasawa.principalSeries_succ_eq_ind])
  obtain ⟨D, rfl, rfl⟩ := exists_data (G := ⟨_, _, .ofSys κ hE, .ofSys κ hY, χ, b⟩) P tE tY
  exact ⟨P, D, iE, iY⟩

end ArtinAllFields.Zeta.FrameConstruction
