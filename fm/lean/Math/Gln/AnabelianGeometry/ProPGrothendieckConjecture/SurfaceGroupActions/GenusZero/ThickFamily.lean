import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.MovedGeneratorStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.PartialCoefficients

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ n : Type} [Fintype n] [DecidableEq n] {ρ : X.Q →* Matrix n n (PS p σ)}
omit [Fintype n] in
theorem constCoeff_sub_one_apply (A : Matrix n n (PS p σ)) (k l) : (A - 1) k l 0 = A k l 0 - (1 : Matrix n n ℂ_[p]) k l := by
  change MvPowerSeries.coeff 0 (A k l - (1 : Matrix n n (PS p σ)) k l) = MvPowerSeries.coeff 0 (A k l) - _
  by_cases h : k = l <;> simp [one_apply, h]
theorem At_unique₂ {t} {a b : X.Q →* Matrix n n (PS p Empty)} (h : IsSpecialisationAt ρ t a) (h' : IsSpecialisationAt ρ t b) : a = b :=
  MonoidHom.ext fun q => Matrix.ext fun k l => funext fun I => Subsingleton.elim 0 I ▸ (h.2 q k l).unique (h'.2 q k l)
variable [Finite σ] (rp : FamiliesFromGenerators₂)
include rp
theorem integralFamily_ext_generators {a : X.Q →* Matrix n n (PS p σ)} (f : IsIntegralFamily₂ ρ) (g : IsIntegralFamily₂ a) (h : ∀ i, a (X.z i) = ρ (X.z i)) : a = ρ :=
  (rp.1 p X σ n (ρ ∘ X.z) fun _ k l I => (f k l I).2 _).unique ⟨g, funext h⟩ ⟨f, rfl⟩
theorem exists_thickening_of_isIntegralFamily (f : IsIntegralFamily₂ ρ) : ∃ ρ', IsGeneratorMovedFamily ρ ρ' := by
  have j : Function.Injective (Finsupp.mapDomain (M := ℕ) (Sum.inl : σ → σ ⊕ X.I × n × n)) := Finsupp.mapDomain_injective Sum.inl_injective
  obtain ⟨α, u, v⟩ : ∃ α : X.I → Matrix n n (PS p (σ ⊕ X.I × n × n)), (∀ i k l J, α i k l (J.mapDomain .inl) = ρ (X.z i) k l J) ∧
      ∀ i k l I, (¬ ∃ J : σ →₀ ℕ, J.mapDomain .inl = I) → α i k l I = if I = .single (.inr (i, k, l)) 1 then 1 else 0 :=
    ⟨fun i k l => Function.extend (γ := ℂ_[p]) (Finsupp.mapDomain .inl) (ρ (X.z i) k l) fun I => if I = .single (.inr (i, k, l)) 1 then 1 else 0,
      fun i k l => j.extend_apply (γ := ℂ_[p]) (ρ (X.z i) k l) _, fun i k l => Function.extend_apply' (γ := ℂ_[p]) (ρ (X.z i) k l) _⟩
  obtain ⟨r, ⟨a, rfl⟩, -⟩ := rp.1 p X _ n α fun i k l I => ⟨by
    by_cases e : ∃ J : σ →₀ ℕ, J.mapDomain .inl = I
    · obtain ⟨J, rfl⟩ := e
      exact u i k l J ▸ ((f k l _).2 _).1
    · rw [v i k l I e]; split_ifs <;> simp, by rw [constCoeff_sub_one_apply, ← Finsupp.mapDomain_zero (f := Sum.inl), u, ← constCoeff_sub_one_apply]; exact ((f k l 0).2 _).2⟩
  have o : partialCoeff (0 : X.I × n × n →₀ ℕ) (1 : PS p (σ ⊕ X.I × n × n)) = 1 := MvPowerSeries.ext fun I => by
    change MvPowerSeries.coeff (Finsupp.sumElim I 0) (1 : PS p (σ ⊕ X.I × n × n)) = _
    rw [← mapDomain_inl_eq_sumElim, MvPowerSeries.coeff_one, MvPowerSeries.coeff_one, ← Finsupp.mapDomain_zero (f := Sum.inl)]; exact if_congr j.eq_iff rfl rfl
  let s : X.Q →* Matrix n n (PS p σ) := ⟨⟨fun q => (r q).map (partialCoeff 0), by rw [map_one]; exact Matrix.map_one _ (map_zero _) o⟩,
    fun x y => by dsimp only; rw [map_mul]; exact (map_partialCoeff_matrix_mul 0 _ _ fun _ h => (not_lt_bot h).elim).1⟩
  have e : ∀ q k l I, s q k l I = r q k l (I.mapDomain .inl) := fun q k l I => by rw [mapDomain_inl_eq_sumElim]; rfl
  refine ⟨r, a, integralFamily_ext_generators rp f (a := s) (fun k l I => ⟨(a k l _).1, fun q => ⟨((a k l _).2 q).1, ?_⟩⟩) (fun i => Matrix.ext fun k l => funext fun I => ?_) ▸ e,
    fun i k l I h => v i k l I fun ⟨J, u⟩ => h J u.symm⟩
  · rw [constCoeff_sub_one_apply, e, Finsupp.mapDomain_zero, ← constCoeff_sub_one_apply]; exact ((a k l 0).2 q).2
  · exact (e _ k l I).trans (u i k l I)
variable [Nonempty n]
theorem isIntegralFamily_of_isSpecialisationAt (f : IsIntegralFamily₂ ρ) {t ρ'} (h : IsSpecialisationAt ρ t ρ') : IsIntegralFamily₂ ρ' :=
  let ⟨_, a, b⟩ := (rp.2 p X σ n ρ f).2.2.2.2.2 t h.1; At_unique₂ a h ▸ b
theorem exists_isSpecialisationAt_of_thickening {ρ'} (h : IsGeneratorMovedFamily ρ ρ') {ρ1 : X.Q →* Matrix n n (PS p Empty)} (f : IsIntegralFamily₂ ρ1) : ∃ t, IsSpecialisationAt ρ' t ρ1 := by
  obtain ⟨r, a, b⟩ := (rp.2 p X _ n ρ' h.1).2.2.2.2.2 (Sum.elim 0 fun x => ρ1 (X.z x.1) x.2.1 x.2.2 0 - ρ' (X.z x.1) x.2.1 x.2.2 0) (by
    rintro (_ | ⟨i, k, l⟩)
    · simp
    · rw [Sum.elim_inr, ← sub_sub_sub_cancel_right _ _ ((1 : Matrix n n ℂ_[p]) k l), ← constCoeff_sub_one_apply, ← constCoeff_sub_one_apply, sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((f k l 0).2 _).2 ((norm_neg _).trans_lt ((h.1 k l 0).2 _).2)))
  refine ⟨_, integralFamily_ext_generators rp f b (fun i => Matrix.ext fun k l => funext fun I => Subsingleton.elim 0 I ▸ ?_) ▸ a⟩
  have u : ∀ J : σ →₀ ℕ, .single (Sum.inr (i, k, l)) 1 ≠ J.mapDomain Sum.inl := fun J e => by simpa [mapDomain_inl_eq_sumElim] using DFunLike.congr_fun e (.inr (i, k, l))
  refine .symm (.trans ?_ ((hasSum_sum_of_ne_finset_zero (s := {0, Finsupp.single (.inr (i, k, l)) 1}) fun I m => ?_).unique (a.2 _ k l)))
  · rw [Finset.sum_pair (Finsupp.single_ne_zero.2 one_ne_zero).symm, h.2.2 i k l _ u]; simp
  by_cases e : ∃ J : σ →₀ ℕ, I = J.mapDomain .inl
  · obtain ⟨J, rfl⟩ := e
    obtain ⟨s, e⟩ := Finsupp.ne_iff.1 (show J ≠ 0 by rintro rfl; simp at m)
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := .inl s) (by simpa [mapDomain_inl_eq_sumElim] using e) (by simpa [mapDomain_inl_eq_sumElim] using e))
  · rw [h.2.2 i k l I (not_exists.1 e), if_neg (by rintro rfl; simp at m), zero_mul]
end ProPGrothendieck.SurfaceGroupOuterActions.K
