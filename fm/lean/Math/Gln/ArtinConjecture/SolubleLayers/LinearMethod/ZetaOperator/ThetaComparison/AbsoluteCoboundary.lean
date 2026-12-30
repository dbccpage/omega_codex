import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Kernel
noncomputable section
open Matrix
namespace ArtinSoluble.L.Op.ThetaComparison
set_option linter.unusedSectionVars false
open Loc
open C.Rec ArtinSoluble.L.Op.Ker MeasureTheory
open Z.K (cob herm Frac gauss push prism)
open scoped ComplexOrder
variable {p : ℕ} [Fact p.Prime] {k J J' Γ : Type} [Field k] [NumberField k] [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J'] [Group Γ]

def re (o : J ≃ J') : Frac J' →ₗ[ℂ] Frac J := ⟨⟨fun α z u => α (z ∘ o.symm) (u ∘ o.symm), fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem herm_sub (o : J ≃ J') (H : Matrix J' J' ℂ) (z w) : herm (H.submatrix o o) z w = herm H (z ∘ o.symm) (w ∘ o.symm) := by
  rw [herm, herm, submatrix_mulVec_equiv, comp_equiv_symm_dotProduct]; rfl

theorem gauss_re (o π : J ≃ J') (H : J' → Matrix J' J' ℂ) (α : Frac J') :
    gauss (fun j => (H (π j)).submatrix o o) (re o α) = (Equiv.Perm.sign (π.trans o.symm) : ℤ) * gauss H α := by
  have mp := volume_preserving_arrowCongr' π.symm (.refl ℝ) (.id _)
  rw [gauss, gauss, ← integral_const_mul, ← mp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)]
  refine congrArg₂ (fun s (f : (J' → ℝ) → ℂ) => ∫ t in s, f t) (Set.ext fun t => π.forall_congr_right (q := (0 < t ·))) (funext fun t => ?_)
  show Z.K.gaussAt _ _ (t ∘ π) = _
  have e : ∑ j, ((t ∘ π) j : ℂ) • (H (π j)).submatrix o o = (∑ j, (t j : ℂ) • H j).submatrix o o := by
    ext; simp [Matrix.sum_apply, ← π.sum_comp]
  rw [Z.K.gaussAt, Z.K.gaussAt, e, ← tsum_mul_left, ← (o.arrowCongr (.refl ℂ)).tsum_eq]
  refine tsum_congr fun z => ?_
  rw [mul_left_comm, ← det_submatrix_equiv_self o, ← det_permute, herm_sub]
  refine congrArg₂ (fun u (A : Matrix J J ℂ) => α (z ∘ o.symm) u * _ * A.det) ?_ ?_ <;> ext <;> simp [submatrix_mulVec_equiv] <;> rfl

def sgn (o : J ≃ J') : ℤˣ := Equiv.Perm.sign
  (((Fintype.equivFin J).trans ((finCongr (Fintype.card_congr o)).trans (Fintype.equivFin J').symm)).trans o.symm)

theorem push_push (a b : GL J ℂ) (α) : push a (push b α) = push (a * b) α := by ext; simp [push, mul_assoc]

theorem prism_map {I V A : Type} [AddCommGroup A] {f g : I → V} {a : I → I} {b : V → V} (hf : ∀ i, f (a i) = b (f i))
    (hg : ∀ i, g (a i) = b (g i)) (c : List V → A) (t : List I) : prism f g c (t.map a) = prism f g (fun t => c (t.map b)) t := by
  induction t generalizing c <;> simp [prism, Function.comp_def, *]

variable [Nonempty J] {𝔈 : Curve p} {Q : Quad p k 𝔈} {s : Bool} {𝔠 : Cut p} {Ω : ℂ_[p]} {μ : (k → ℤ) → Pole p Unit → ℂ_[p]}
  {κ : List (FramedVertex k J) → ((J → k) → ℤ) → Pole p J → ℂ_[p]} (h : Q.IsKernel 𝔠 μ κ) (ρ : Γ →* GL J k) {v : Γ → FramedVertex k J}
  (hv : ∀ γ i : Γ, v (γ • i) = ρ γ • v i) (d d' : ℕ)

theorem smul_bot (γ i : Γ) : (⟨ρ (γ • i), ⊥⟩ : FramedVertex k J) = ρ γ • ⟨ρ i, ⊥⟩ := FramedVertex.ext (ρ.map_mul _ _) (Submodule.map_bot _).symm

include h hv

variable (s) in
theorem exists_prism : ∃ β : List Γ → Frac J →ₛₗ[Q.ι] ℂ_[p], Z.K.IsCochain ((GeneralLinearGroup.map (Q.emb s)).comp ρ) β ∧
    ∀ (t : List Γ) φ, Good 𝔠 (insert ⊥ (Set.range fun γ => (v γ).U)) φ → ∀ x : Data p J d d',
      M.pair (κ (t.map v) φ) (x.vec Q s) = M.pair (κ (t.map (⟨ρ ·, ⊥⟩)) φ) (x.vec Q s) + cob (β · (x.fr Q s φ)) t := by
  set 𝒰 := insert ⊥ (Set.range fun γ => (v γ).U)
  let b (i : Γ) : FramedVertex k J := ⟨ρ i, ⊥⟩
  have C {c c' : List (FramedVertex k J) → Dual Q J} (t) (e : ∀ t, subs FramedVertex.U t ⊆ 𝒰 → c t = c' t) : prism b v c t = prism b v c' t := by
    rw [← sub_eq_zero, ← Z.K.prism_sub]
    refine Z.K.prism_mem (S := (⊥ : AddSubgroup (Dual Q J))) fun t m _ => sub_eq_zero.2 (e t (Set.image_subset_iff.2 fun i hi => ?_))
    obtain ⟨x, -, rfl | rfl⟩ := m i hi
    exacts [.inl rfl, .inr ⟨x, rfl⟩]
  have st (γ : Γ) {U} (m : U ∈ 𝒰) : U.map (ρ γ).val.mulVecLin ∈ 𝒰 := by
    obtain rfl | ⟨i, rfl⟩ := m
    exacts [.inl (Submodule.map_bot _), .inr ⟨_, congrArg FramedVertex.U (hv γ i)⟩]
  obtain ⟨β, hβ, S⟩ := exists_choice (ι := Q.ι) (I := Γ) ((GeneralLinearGroup.map (Q.emb s)).comp ρ) (fun _ _ => mul_eq_right.1)
    (fun t L => ∀ φ, Good 𝔠 𝒰 φ → ∀ x : Data p J d d', L (x.fr Q s φ) = Dual.ev (x.vec Q s) (prism b v (lift h.1 · φ) t))
    (by simp [prism])
    (fun t => exists_form s (fun _ => Data.fac_vec Q s _) fun φ ψ a a' => funext fun x => by
      rw [Pi.add_apply, ← sub_eq_iff_eq_add, ← map_sub, ← Z.K.prism_sub,
        C t fun t m => sub_eq_of_eq_add ((eqv_lift h.1).add t φ ψ (a.mono le_rfl m) (a'.mono le_rfl m))])
    fun γ t L S φ a x => by
      have a' : Good 𝔠 𝒰 _ := (good_comp a (ρ γ⁻¹)).mono le_rfl fun U m => ⟨_, st γ⁻¹ m, (map_eq_iff.1 rfl).symm⟩
      have := S _ a' (x.act Q s (ρ γ)⁻¹)
      have sm (c) : prism b v (fun t => ρ γ • c t) t = ρ γ • prism b v c t :=
        (Z.K.map_prism (DistribMulAction.toAddEquiv (Dual Q J) (ρ γ)) b v c t).symm
      rwa [prism_map (f := b) (smul_bot ρ γ) (hv γ), C t fun t m => (eqv_lift h.1).smul (ρ γ) t _ (a'.mono le_rfl
          (Set.image_subset_iff.2 (List.forall_mem_map.2 fun i hi => st γ (m ⟨i, hi, rfl⟩)))), sm, Dual.ev_smul, Data.pull_vec,
        ← Data.push_fr Q s _ (ρ γ), ← Data.act_mul, inv_mul_cancel, Data.act_one, MonoidHom.id_apply,
        show (φ ∘ (ρ γ⁻¹).val.mulVec) ∘ (ρ γ).val.mulVec = φ by ext; simp] at this
  refine ⟨β, hβ, fun t φ a x => ?_⟩
  simp only [S _ φ a]
  rw [← Z.K.map_cob, Z.K.cob_prism, C t fun t m => (lift_closed h (a.mono le_rfl m)).trans (sub_self 0).symm, Z.K.prism_sub, sub_self,
    sub_zero, map_sub]
  exact (add_sub_cancel _ _).symm

theorem exists_abs (hμ : Q.IsEis s Ω μ) (o : J ≃ J') (E : GL J ℂ) {ρ' : Γ →* GL J' ℂ} {H : Γ → Matrix J' J' ℂ} (hH : Z.K.IsMetric ρ' H)
    (hE : ∀ γ, E.val * (ρ γ).val.map (Q.emb s) = (ρ' γ).val.submatrix o o * E.val) :
    ∃ β : List Γ → Frac J' →ₛₗ[Q.ι] ℂ_[p], Z.K.IsCochain ρ' β ∧ ∀ t : List Γ, t.length = Fintype.card J →
      ∀ {n : ℕ} {φ : Fin n → (J → k) → ℤ}, (∀ i, Good 𝔠 (insert ⊥ (Set.range fun γ => (v γ).U)) (φ i)) →
      ∀ (c : Fin n → ℂ) (x : Data p J d d') α, push E⁻¹ (re o α) = ∑ i, c i • x.fr Q s (φ i) →
      ∑ i, Q.ι (c i) * M.pair (κ (t.map v) (φ i)) (x.vec Q s) = Q.per Ω (d + Fintype.card J) d' *
        Q.ι ((sgn o : ℤ) * gauss (fun i => H (t.getD (Fintype.equivFin J' i) 1)) α) + cob (β · α) t := by
  let G (γ) := E.valᵀ * (H γ).submatrix o o * E.valᵀᴴ
  have hG (γ z w) : herm (G γ) z w = herm ((H γ).submatrix o o) (E.val *ᵥ z) (E.val *ᵥ w) := by
    rw [herm, herm, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_vecMul, vecMul_transpose, vecMul_transpose]
  have pos (γ) : (G γ).PosDef := ((hH.pos γ).submatrix o.injective).mul_mul_conjTranspose_same
    (vecMul_injective_of_isUnit ((isUnit_transpose _).2 E.isUnit))
  have form (γ) : IsForm (Q.emb s) ⊥ (G γ) := ⟨(pos γ).posSemidef, fun z => by
    obtain rfl | n := eq_or_ne z 0
    · simp [herm]
    · simpa [herm, n] using ((pos γ).dotProduct_mulVec_pos (star_ne_zero.2 n)).ne'⟩
  obtain ⟨β, hβ, -, e⟩ := compares d d' (I := Γ) (v := (⟨ρ ·, ⊥⟩)) h hμ ρ (fun _ _ => mul_eq_right.1) (smul_bot ρ) form fun γ i z w => by
    simp only [hG, mulVec_mulVec, hE]
    simp only [← mulVec_mulVec, herm_sub, submatrix_mulVec_equiv, Function.comp_assoc, o.self_comp_symm, Function.comp_id, hH.smul]
  obtain ⟨β', hβ', e'⟩ := exists_prism s h ρ hv d d'
  have T (γ α) : push E⁻¹ (re o (push (ρ' γ) α)) = push ((GeneralLinearGroup.map (Q.emb s)).comp ρ γ) (push E⁻¹ (re o α)) := by
    obtain ⟨g, hg⟩ := (isUnit_submatrix_equiv o o).2 (ρ' γ).isUnit
    have : re o (push (ρ' γ) α) = push g (re o α) := by
      ext; simp [push, re, hg, submatrix_mulVec_equiv, submatrix_vecMul_equiv, Function.comp_assoc]
    have c : E * (GeneralLinearGroup.map (Q.emb s)).comp ρ γ = g * E := Units.ext ((hE γ).trans (by rw [← hg]; rfl))
    rw [this, push_push, push_push, (SemiconjBy.inv_symm_left c).eq]
  refine ⟨fun t => (Q.per Ω (d + Fintype.card J) d' • β t + β' t).comp (push E⁻¹ ∘ₗ re o), ⟨by simp [hβ.nil, hβ'.nil], fun γ t α => ?_⟩,
    fun t l n φ a c x α hα => ?_⟩ <;> simp only [LinearMap.comp_apply]
  · simp only [T, LinearMap.add_apply, LinearMap.smul_apply, hβ.smul, hβ'.smul]
  obtain ⟨u, rfl⟩ := (length_ne_card_or_eq_tup J t).neg_resolve_left l
  rw [sgn, ← gauss_re, ← gauss_push E⁻¹ (H' := G ∘ u) fun i z w => by simp [hG, tup], hα,
    th_sum (H := G ∘ u) (fun i => form (u i)) fun i => (a i).mono le_rfl (by simp)]
  simp only [map_sum, map_smulₛₗ, Z.K.cob_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e' _ _ (a i), map_tup_eq_tup_comp, e u _ ((a i).mono le_rfl (by simp))]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Z.K.cob_mul, Z.K.cob_add]
  ring

end ArtinSoluble.L.Op.ThetaComparison
