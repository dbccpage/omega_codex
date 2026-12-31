import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.FirstDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.ThirdDefs
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}


theorem oneAddPadicPow_zero {τ S : Type} [CommRing S] [Algebra (ResidueField O) S] (f : MvPowerSeries τ S)
    (hf : MvPowerSeries.constantCoeff f = 0) : oneAddPadicPow O (0 : ℤ_[p]) f = 1 := by
  have hs : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero hf
  rw [oneAddPadicPow, PowerSeries.binomialSeries_zero, map_one, ← PowerSeries.coe_substAlgHom hs, map_one]

theorem oneAddPadicPow_add {τ S : Type} [CommRing S] [Algebra (ResidueField O) S] (c c' : ℤ_[p]) (f : MvPowerSeries τ S)
    (hf : MvPowerSeries.constantCoeff f = 0) : oneAddPadicPow O (c + c') f = oneAddPadicPow O c f * oneAddPadicPow O c' f := by
  have hs : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero hf
  rw [oneAddPadicPow, oneAddPadicPow, oneAddPadicPow, PowerSeries.binomialSeries_add, map_mul, ← PowerSeries.coe_substAlgHom hs, map_mul]

theorem oneAddPadicPow_neg_mul {τ S : Type} [CommRing S] [Algebra (ResidueField O) S] (c : ℤ_[p]) (f : MvPowerSeries τ S)
    (hf : MvPowerSeries.constantCoeff f = 0) : oneAddPadicPow O (-c) f * oneAddPadicPow O c f = 1 := by
  rw [← oneAddPadicPow_add _ _ _ hf, neg_add_cancel, oneAddPadicPow_zero _ hf]

theorem chr_eq_oneAddPadicPow {τ : Type} (c : ℤ_[p]) (f : MvPowerSeries τ (ResidueField O)) : chr O c f = oneAddPadicPow O c f := rfl

theorem isAnti_zero {F' : Subgroup (𝔾 p)} {Q : Set (Place p)} {γ : 𝔾 p → ℤ_[p]} (a : IsAnti D F' Q γ) : γ 1 = 0 := by
  have := a.add 1 (one_mem _) 1 (one_mem _); simpa using this

theorem fv_constantCoeff₂ (a n M : ℕ) (x : Fin (n + 1)) : MvPowerSeries.constantCoeff (fv (O := O) D a n M x) = 0 := by
  unfold fv; split_ifs <;> simp

theorem kindOf_add (s : Seeds D) (m : ℕ) {g k : 𝔾 p} (hg : g ∈ (s.F' : Subgroup (𝔾 p)) ⊓ D.E.E) (hk : k ∈ (s.F' : Subgroup (𝔾 p)) ⊓ D.E.E) :
    kindOf s m (g * k) = kindOf s m g + kindOf s m k := by
  unfold kindOf; split_ifs
  · exact s.anti'.add g hg k hk
  · exact s.anti.add g hg k hk


theorem deformedCharacter_mul (s : Seeds D) (a n : ℕ) (f : Fin (n + 1) → R0 O n) (hf : ∀ x, MvPowerSeries.constantCoeff (f x) = 0)
    (T : Finset D.K.Prime) (γ : D.K.Prime → 𝔾 p → ℤ_[p]) (hγ : ∀ v ∈ T, IsAnti D s.F' (⋃ w ∈ T, w.place.prime s.F') (γ v))
    (x : Fin (n + 1)) {g k : 𝔾 p} (hg : g ∈ (s.F' : Subgroup (𝔾 p)) ⊓ D.E.E) (hk : k ∈ (s.F' : Subgroup (𝔾 p)) ⊓ D.E.E) :
    deformedCharacter s a n f T γ x (g * k) = deformedCharacter s a n f T γ x g * deformedCharacter s a n f T γ x k := by
  have e : ∀ v : T, oneAddPadicPow O (γ v.1 (g * k)) (MvPowerSeries.X (some (x, v)) : FirstStepSeriesRing O n T) =
      oneAddPadicPow O (γ v.1 g) (MvPowerSeries.X (some (x, v))) * oneAddPadicPow O (γ v.1 k) (MvPowerSeries.X (some (x, v))) := fun v => by
    rw [(hγ v.1 v.2).add g hg k hk, oneAddPadicPow_add _ _ _ (MvPowerSeries.constantCoeff_X _)]
  simp only [deformedCharacter, kindOf_add s _ hg hk, s.anti₁.add g hg k hk, mul_add, chr_eq_oneAddPadicPow, oneAddPadicPow_add _ _ _ (hf x),
    oneAddPadicPow_add _ _ _ (MvPowerSeries.constantCoeff_X _), map_mul, e, Finset.prod_mul_distrib]
  ring

theorem deformedCharacter_eq_one_of_eq_zero (s : Seeds D) (a n : ℕ) (f : Fin (n + 1) → R0 O n) (hf : ∀ x, MvPowerSeries.constantCoeff (f x) = 0)
    (T : Finset D.K.Prime) (γ : D.K.Prime → 𝔾 p → ℤ_[p]) (x : Fin (n + 1)) {g : 𝔾 p}
    (h0 : kindOf s (a + x.1) g = 0) (h1 : s.γ₁ g = 0) (h2 : ∀ v ∈ T, γ v g = 0) :
    deformedCharacter s a n f T γ x g = 1 := by
  have e : ∀ v : T, oneAddPadicPow O (γ v.1 g) (MvPowerSeries.X (some (x, v)) : FirstStepSeriesRing O n T) = 1 := fun v => by
    rw [h2 v.1 v.2, oneAddPadicPow_zero _ (MvPowerSeries.constantCoeff_X _)]
  simp only [deformedCharacter, h0, h1, mul_zero, chr_eq_oneAddPadicPow, oneAddPadicPow_zero _ (hf x), oneAddPadicPow_zero _ (MvPowerSeries.constantCoeff_X _), e,
    map_one, Finset.prod_const_one, mul_one]

theorem deformedCharacter_one (s : Seeds D) (a n : ℕ) (f : Fin (n + 1) → R0 O n) (hf : ∀ x, MvPowerSeries.constantCoeff (f x) = 0)
    (T : Finset D.K.Prime) (γ : D.K.Prime → 𝔾 p → ℤ_[p]) (hγ : ∀ v ∈ T, IsAnti D s.F' (⋃ w ∈ T, w.place.prime s.F') (γ v))
    (x : Fin (n + 1)) : deformedCharacter s a n f T γ x 1 = 1 :=
  deformedCharacter_eq_one_of_eq_zero s a n f hf T γ x (by unfold kindOf; split_ifs; exacts [isAnti_zero s.anti', isAnti_zero s.anti])
    (isAnti_zero s.anti₁) fun v hv => isAnti_zero (hγ v hv)

theorem deformedCharacter_conj_mul_self (s : Seeds D) (a n : ℕ) (f : Fin (n + 1) → R0 O n) (hf : ∀ x, MvPowerSeries.constantCoeff (f x) = 0)
    (T : Finset D.K.Prime) (γ : D.K.Prime → 𝔾 p → ℤ_[p]) (hγ : ∀ v ∈ T, IsAnti D s.F' (⋃ w ∈ T, w.place.prime s.F') (γ v))
    (x : Fin (n + 1)) {g : 𝔾 p} (hg : g ∈ (s.F' : Subgroup (𝔾 p)) ⊓ D.E.E) :
    deformedCharacter s a n f T γ x (complexConjugation p * g * (complexConjugation p)⁻¹) * deformedCharacter s a n f T γ x g = 1 := by
  have k : kindOf s (a + x.1) (complexConjugation p * g * (complexConjugation p)⁻¹) = - kindOf s (a + x.1) g := by
    unfold kindOf; split_ifs; exacts [s.anti'.anti g hg, s.anti.anti g hg]
  have e : ∀ v : T, oneAddPadicPow O (γ v.1 (complexConjugation p * g * (complexConjugation p)⁻¹)) (MvPowerSeries.X (some (x, v)) : FirstStepSeriesRing O n T) *
      oneAddPadicPow O (γ v.1 g) (MvPowerSeries.X (some (x, v))) = 1 := fun v => by
    rw [(hγ v.1 v.2).anti g hg]; exact oneAddPadicPow_neg_mul _ _ (MvPowerSeries.constantCoeff_X _)
  have e0 : oneAddPadicPow O (kindOf s (a + x.1) (complexConjugation p * g * (complexConjugation p)⁻¹)) (f x) * oneAddPadicPow O (kindOf s (a + x.1) g) (f x) = 1 := by
    rw [k]; exact oneAddPadicPow_neg_mul _ _ (hf x)
  have e1 : oneAddPadicPow O ((p : ℤ_[p]) ^ x.1 * s.γ₁ (complexConjugation p * g * (complexConjugation p)⁻¹)) (MvPowerSeries.X none : FirstStepSeriesRing O n T) *
      oneAddPadicPow O ((p : ℤ_[p]) ^ x.1 * s.γ₁ g) (MvPowerSeries.X none) = 1 := by
    rw [s.anti₁.anti g hg, mul_neg]; exact oneAddPadicPow_neg_mul _ _ (MvPowerSeries.constantCoeff_X _)
  simp only [deformedCharacter, chr_eq_oneAddPadicPow]
  calc _ = MvPowerSeries.C (oneAddPadicPow O (kindOf s (a + x.1) (complexConjugation p * g * (complexConjugation p)⁻¹)) (f x) * oneAddPadicPow O (kindOf s (a + x.1) g) (f x)) *
      (oneAddPadicPow O ((p : ℤ_[p]) ^ x.1 * s.γ₁ (complexConjugation p * g * (complexConjugation p)⁻¹)) (MvPowerSeries.X none : FirstStepSeriesRing O n T) *
        oneAddPadicPow O ((p : ℤ_[p]) ^ x.1 * s.γ₁ g) (MvPowerSeries.X none)) *
      ∏ v : T, (oneAddPadicPow O (γ v.1 (complexConjugation p * g * (complexConjugation p)⁻¹)) (MvPowerSeries.X (some (x, v)) : FirstStepSeriesRing O n T) *
        oneAddPadicPow O (γ v.1 g) (MvPowerSeries.X (some (x, v)))) := by rw [map_mul, Finset.prod_mul_distrib]; ring
    _ = 1 := by rw [e0, e1, Finset.prod_congr rfl fun v _ => e v]; simp

theorem deformedCharacter_eq_one_of_mem_inertia (s : Seeds D) (a n : ℕ) (f : Fin (n + 1) → R0 O n) (hf : ∀ x, MvPowerSeries.constantCoeff (f x) = 0)
    (T : Finset D.K.Prime) (γ : D.K.Prime → 𝔾 p → ℤ_[p]) (hγ : ∀ v ∈ T, IsAnti D s.F' (⋃ w ∈ T, w.place.prime s.F') (γ v))
    (x : Fin (n + 1)) {g : 𝔾 p} (hg : g ∈ (s.F' : Subgroup (𝔾 p)) ⊓ D.E.E) {w : Place p}
    (hw : w ∉ pPlaces p ∪ (s.S.set ∪ ⋃ v ∈ T, v.place.prime s.F')) (hI : g ∈ w.I) : deformedCharacter s a n f T γ x g = 1 := by
  have n0 : w ∉ pPlaces p ∪ ∅ := fun h => hw (h.elim .inl nofun)
  refine deformedCharacter_eq_one_of_eq_zero s a n f hf T γ x ?_ (s.anti₁.unr w n0 g hg hI) fun v hv => (hγ v hv).unr w (fun h => hw (h.elim .inl (.inr ∘ .inr))) g hg hI
  unfold kindOf; split_ifs
  · exact s.anti'.unr w (fun h => hw (h.elim .inl (.inr ∘ .inl))) g hg hI
  · exact s.anti.unr w n0 g hg hI

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}


theorem oneAddPadicPow_natCast_mul {τ : Type} (m : ℕ) (c : ℤ_[p]) (f : MvPowerSeries τ (ResidueField O)) (hf : MvPowerSeries.constantCoeff f = 0) :
    oneAddPadicPow O ((m : ℤ_[p]) * c) f = oneAddPadicPow O c f ^ m := by
  induction m with
  | zero => simp only [Nat.cast_zero, zero_mul, pow_zero]; exact oneAddPadicPow_zero f hf
  | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, oneAddPadicPow_add _ _ _ hf, ih, pow_succ]

theorem exists_oneAddPadicPow_eq_one_add_mul_unit {τ : Type} (u : ℤ_[p]) (hu : IsUnit u) (f : MvPowerSeries τ (ResidueField O))
    (hf : MvPowerSeries.constantCoeff f = 0) : ∃ V, IsUnit V ∧ oneAddPadicPow O u f = 1 + f * V := by
  have hs : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero hf
  have c0 : PowerSeries.constantCoeff ((PowerSeries.binomialSeries ℤ_[p] u).map ((residue O).comp (padicIntHom p O)) - 1) = 0 := by
    rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.binomialSeries_constantCoeff, map_one, sub_self]
  obtain ⟨B1, e1⟩ := PowerSeries.X_dvd_iff.2 c0
  have h1 : PowerSeries.coeff 0 B1 = ((residue O).comp (padicIntHom p O)) u := by
    have := congrArg (PowerSeries.coeff 1) e1
    rw [show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul] at this
    rw [← this, map_sub, PowerSeries.coeff_map, PowerSeries.binomialSeries_coeff, Ring.choose_one_right, PowerSeries.coeff_one]
    simp
  have c1 : PowerSeries.constantCoeff (B1 - PowerSeries.C (((residue O).comp (padicIntHom p O)) u)) = 0 := by
    rw [map_sub, PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h1, sub_self]
  obtain ⟨B2, e2⟩ := PowerSeries.X_dvd_iff.2 c1
  refine ⟨PowerSeries.subst f B1, ?_, ?_⟩
  · rw [MvPowerSeries.isUnit_iff_constantCoeff]
    have eB1 : B1 = PowerSeries.C (((residue O).comp (padicIntHom p O)) u) + PowerSeries.X * B2 := by rw [← e2]; ring
    rw [eB1, ← PowerSeries.coe_substAlgHom hs, map_add, map_mul, PowerSeries.coe_substAlgHom hs, PowerSeries.subst_C,
      PowerSeries.subst_X hs, map_add, map_mul, hf, zero_mul, add_zero, MvPowerSeries.constantCoeff_C]
    exact isUnit_iff_ne_zero.2 ((IsLocalRing.residue_ne_zero_iff_isUnit _).2 (hu.map (padicIntHom p O)))
  · have eB : (PowerSeries.binomialSeries ℤ_[p] u).map ((residue O).comp (padicIntHom p O)) = 1 + PowerSeries.X * B1 := by rw [← e1]; ring
    rw [oneAddPadicPow, eB, ← PowerSeries.coe_substAlgHom hs, map_add, map_one, map_mul, PowerSeries.coe_substAlgHom hs, PowerSeries.subst_X hs]

theorem charP_res : CharP (ResidueField O) p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    have := (IsLocalRing.residue_eq_zero_iff (p : O)).2 IsScal.p_mem
    simpa using this)

theorem charP_ser (τ : Type) : CharP (MvPowerSeries τ (ResidueField O)) p :=
  haveI := charP_res (p := p) (O := O)
  charP_of_injective_algebraMap (algebraMap (ResidueField O) (MvPowerSeries τ (ResidueField O))).injective p

theorem exists_oneAddPadicPow_eq_one_add_pow {τ : Type} (c : ℤ_[p]) (hc : c ≠ 0) (f : MvPowerSeries τ (ResidueField O))
    (hf : MvPowerSeries.constantCoeff f = 0) : ∃ (k : ℕ) (V : MvPowerSeries τ (ResidueField O)), IsUnit V ∧
      oneAddPadicPow O c f = 1 + (f * V) ^ (p ^ k) := by
  haveI := charP_ser (p := p) (O := O) τ
  obtain ⟨V, hV, e⟩ := exists_oneAddPadicPow_eq_one_add_mul_unit (PadicInt.unitCoeff hc : ℤ_[p]) (Units.isUnit _) f hf
  refine ⟨c.valuation, V, hV, ?_⟩
  have ec : c = ((p ^ c.valuation : ℕ) : ℤ_[p]) * (PadicInt.unitCoeff hc : ℤ_[p]) := by
    conv_lhs => rw [PadicInt.unitCoeff_spec hc]
    push_cast; ring
  rw [congrArg (oneAddPadicPow O · f) ec, oneAddPadicPow_natCast_mul _ _ _ hf, e, add_pow_char_pow, one_pow]


theorem exists_oneAddPadicPow_eq_one_add_mul {τ S : Type} [CommRing S] [Algebra (ResidueField O) S] (c : ℤ_[p]) (f : MvPowerSeries τ S) (hf : MvPowerSeries.constantCoeff f = 0) :
    ∃ W, oneAddPadicPow O c f = 1 + f * W := by
  have hs : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero hf
  have c0 : PowerSeries.constantCoeff ((PowerSeries.binomialSeries ℤ_[p] c).map ((residue O).comp (padicIntHom p O)) - 1) = 0 := by
    rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.binomialSeries_constantCoeff, map_one, sub_self]
  obtain ⟨B1, e1⟩ := PowerSeries.X_dvd_iff.2 c0
  have eB : (PowerSeries.binomialSeries ℤ_[p] c).map ((residue O).comp (padicIntHom p O)) = 1 + PowerSeries.X * B1 := by rw [← e1]; ring
  exact ⟨PowerSeries.subst f B1, by rw [oneAddPadicPow, eB, ← PowerSeries.coe_substAlgHom hs, map_add, map_one, map_mul,
    PowerSeries.coe_substAlgHom hs, PowerSeries.subst_X hs]⟩

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}


theorem oneAddPadicPow_ne_of_ne_zero {σ : Type} (ψ : MvPowerSeries σ (ResidueField O) →+* MvPowerSeries σ (ResidueField O))
    [IsDomain (MvPowerSeries σ (ResidueField O))]
    {f1 f2 : MvPowerSeries σ (ResidueField O)} (hf1 : MvPowerSeries.constantCoeff f1 = 0) (hf2 : MvPowerSeries.constantCoeff f2 = 0)
    (k1 : ψ f1 = 0) (k2 : ψ f2 = f2) (ne : f2 ≠ 0) {c1 c2 : ℤ_[p]} (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0) :
    oneAddPadicPow O c1 f1 ≠ oneAddPadicPow O c2 f2 := by
  intro heq
  obtain ⟨q1, V1, -, e1⟩ := exists_oneAddPadicPow_eq_one_add_pow c1 hc1 f1 hf1
  obtain ⟨q2, V2, hV2, e2⟩ := exists_oneAddPadicPow_eq_one_add_pow c2 hc2 f2 hf2
  rw [e1, e2, add_right_inj] at heq
  have := congrArg ψ heq
  rw [map_pow, map_pow, map_mul, map_mul, k1, k2, zero_mul, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at this
  have h0 := pow_eq_zero_iff (pow_ne_zero q2 (Fact.out : p.Prime).ne_zero) |>.1 this.symm
  rcases mul_eq_zero.1 h0 with h | h
  · exact ne h
  · exact (hV2.map ψ).ne_zero h

theorem chr_ne (a n M : ℕ) {x y : Fin (n + 1)} (hxy : x ≠ y) {c c' : ℤ_[p]} (hc : c ≠ 0) (hc' : c' ≠ 0) :
    chr O c (fv (O := O) D a n M x) ≠ chr O c' (fv (O := O) D a n M y) := by
  have kill : ∀ j : Fin (n + 1), ∃ ψ : R0 O n →+* R0 O n, ψ (MvPowerSeries.X j) = 0 ∧ ∀ i, i ≠ j → ψ (MvPowerSeries.X i) = MvPowerSeries.X i := by
    intro j
    have hs : MvPowerSeries.HasSubst (fun i : Fin (n + 1) => if i = j then (0 : R0 O n) else MvPowerSeries.X i) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by split_ifs <;> simp
    refine ⟨(MvPowerSeries.substAlgHom (R := ResidueField O) hs).toRingHom, ?_, fun i hi => ?_⟩
    · simpa using MvPowerSeries.substAlgHom_X (R := ResidueField O) hs j
    · simpa [hi] using MvPowerSeries.substAlgHom_X (R := ResidueField O) hs i
  have mixfix : ∀ (ψ : R0 O n →+* R0 O n) (j : Fin (n + 1)), (∀ i, i ≠ j → ψ (MvPowerSeries.X i) = MvPowerSeries.X i) →
      ¬ 3 * D.N ≤ a + j.1 → ψ (mix (O := O) D a n) = mix D a n := by
    intro ψ j hψ hj
    unfold mix
    rw [map_prod]
    refine Finset.prod_congr rfl fun y _ => ?_
    split_ifs with hy
    · have hyj : y ≠ j := fun e => hj (e ▸ hy)
      rw [map_mul, hψ y hyj, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun y' _ => ?_
      split_ifs with hy'
      · rw [map_sub, hψ y hyj, hψ y' fun e => hj (e ▸ hy'.1)]
      · exact map_one ψ
    · exact map_one ψ
  have fvfix : ∀ (ψ : R0 O n →+* R0 O n) (j v : Fin (n + 1)), (∀ i, i ≠ j → ψ (MvPowerSeries.X i) = MvPowerSeries.X i) →
      j ≠ v → (¬ 3 * D.N ≤ a + j.1 ∨ ¬ (3 * D.N ≤ a + n ∧ a + v.1 < 3 * D.N)) → ψ (fv (O := O) D a n M v) = fv D a n M v := by
    intro ψ j v hψ hjv h
    unfold fv
    split_ifs with hv
    · rw [map_mul, map_pow, hψ v (Ne.symm hjv), mixfix ψ j hψ (h.resolve_right (not_not.2 hv))]
    · exact hψ v (Ne.symm hjv)
  have dvd : ∀ u, MvPowerSeries.X u ∣ fv (O := O) D a n M u := fun u => by
    unfold fv; split_ifs
    · exact dvd_mul_right _ _
    · exact dvd_refl _
  have Xne : ∀ i : Fin (n + 1), (MvPowerSeries.X i : R0 O n) ≠ 0 := fun i e => by
    have := congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) e
    simp [MvPowerSeries.coeff_X] at this
  have fvne : ∀ v, fv (O := O) D a n M v ≠ 0 := by
    intro v
    have mixne : mix (O := O) D a n ≠ 0 := by
      unfold mix
      refine Finset.prod_ne_zero_iff.2 fun y _ => ?_
      split_ifs
      · refine mul_ne_zero (Xne y) (Finset.prod_ne_zero_iff.2 fun y' _ => ?_)
        split_ifs with hy'
        · intro e
          have := congrArg (MvPowerSeries.coeff (Finsupp.single y 1)) e
          simp [MvPowerSeries.coeff_X, Finsupp.single_eq_single_iff, hy'.2.ne] at this
        · exact one_ne_zero
      · exact one_ne_zero
    unfold fv; split_ifs
    · exact mul_ne_zero (Xne v) (pow_ne_zero _ mixne)
    · exact Xne v
  have core : ∀ j u v : Fin (n + 1), j = u → u ≠ v → (¬ 3 * D.N ≤ a + j.1 ∨ ¬ (3 * D.N ≤ a + n ∧ a + v.1 < 3 * D.N)) →
      ∀ {c1 c2 : ℤ_[p]}, c1 ≠ 0 → c2 ≠ 0 → chr O c1 (fv (O := O) D a n M u) ≠ chr O c2 (fv D a n M v) := by
    rintro j u v rfl huv h c1 c2 h1 h2
    obtain ⟨ψ, ψj, ψi⟩ := kill j
    obtain ⟨g, hg⟩ := dvd j
    exact oneAddPadicPow_ne_of_ne_zero ψ (fv_constantCoeff₂ a n M j) (fv_constantCoeff₂ a n M v) (by rw [hg, map_mul, ψj, zero_mul])
      (fvfix ψ j v ψi huv h) (fvne v) h1 h2
  by_cases hx : 3 * D.N ≤ a + n ∧ a + x.1 < 3 * D.N
  · exact core x x y rfl hxy (.inl (by omega)) hc hc'
  · by_cases hy : 3 * D.N ≤ a + n ∧ a + y.1 < 3 * D.N
    · exact fun e => core y y x rfl (Ne.symm hxy) (.inr hx) hc' hc e.symm
    · exact core x x y rfl hxy (.inr hy) hc hc'

theorem mk_span_X_oneAddPadicPow_X {τ S : Type} [CommRing S] [Algebra (ResidueField O) S] (c : ℤ_[p]) (i : τ) :
    Ideal.Quotient.mk (Ideal.span (Set.range (MvPowerSeries.X : τ → MvPowerSeries τ S))) (oneAddPadicPow O c (MvPowerSeries.X i)) = 1 := by
  have hs : PowerSeries.HasSubst (MvPowerSeries.X i : MvPowerSeries τ S) := PowerSeries.HasSubst.X i
  have hB : PowerSeries.constantCoeff ((PowerSeries.binomialSeries ℤ_[p] c).map ((residue O).comp (padicIntHom p O)) - 1) = 0 := by
    rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.binomialSeries_constantCoeff, map_one, sub_self]
  obtain ⟨B', e⟩ := PowerSeries.X_dvd_iff.2 hB
  have eB : (PowerSeries.binomialSeries ℤ_[p] c).map ((residue O).comp (padicIntHom p O)) = 1 + PowerSeries.X * B' := by
    rw [← e]; ring
  have : oneAddPadicPow O c (MvPowerSeries.X i : MvPowerSeries τ S) = 1 + MvPowerSeries.X i * PowerSeries.subst (MvPowerSeries.X i) B' := by
    rw [oneAddPadicPow, eB, ← PowerSeries.coe_substAlgHom hs, map_add, map_one, map_mul,
      PowerSeries.coe_substAlgHom hs, PowerSeries.subst_X hs]
  rw [this, map_add, map_one, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_range_self i)), zero_mul, add_zero]

theorem mk_deformedCharacter (s : Seeds D) (a n : ℕ) (f : Fin (n + 1) → R0 O n) (T : Finset D.K.Prime) (γ : D.K.Prime → 𝔾 p → ℤ_[p])
    (x : Fin (n + 1)) (g : 𝔾 p) :
    Ideal.Quotient.mk (Ideal.span (Set.range (MvPowerSeries.X : _ → FirstStepSeriesRing O n T))) (deformedCharacter s a n f T γ x g) =
      Ideal.Quotient.mk _ (MvPowerSeries.C (chr O (kindOf s (a + x.1) g) (f x))) := by
  simp only [deformedCharacter, map_mul, map_prod, mk_span_X_oneAddPadicPow_X, Finset.prod_const_one, mul_one]


theorem deformedCharacterImage_frob_ne (s : Seeds D)
    (h : ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0)
    (a n : ℕ) (T : Finset D.K.Prime) (γ : D.K.Prime → 𝔾 p → ℤ_[p])
    {R : Type} [CommRing R] [Algebra (FirstStepSeriesRing O n T) R] (𝔮 : Ideal R)
    (hq : 𝔮.comap ((algebraMap (FirstStepSeriesRing O n T) R).comp MvPowerSeries.C) = ⊥)
    (hX : ∀ i, algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.X i) ∈ 𝔮)
    (v : D.K.Prime) (hA : v.place ∈ A.set) {x y : Fin (n + 1)} (hxy : x ≠ y) :
    deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R x (frob v) ≠ deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R y (frob v) := by
  intro e1
  obtain ⟨h1, h2, -⟩ := h v hA
  have hk : ∀ m, kindOf s m (frob v) ≠ 0 := fun m => by unfold kindOf; split_ifs; exacts [h2, h1]
  have hI : Ideal.map (algebraMap (FirstStepSeriesRing O n T) R) (Ideal.span (Set.range MvPowerSeries.X)) ≤ 𝔮 := by
    rw [Ideal.map_span, Ideal.span_le]; rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact hX i
  let φq : FirstStepSeriesRing O n T ⧸ Ideal.span (Set.range MvPowerSeries.X) →+* R ⧸ 𝔮 :=
    Ideal.quotientMap 𝔮 (algebraMap (FirstStepSeriesRing O n T) R) (Ideal.map_le_iff_le_comap.1 hI)
  have key : ∀ x, Ideal.Quotient.mk 𝔮 (deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R x (frob v)) =
      Ideal.Quotient.mk 𝔮 (algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.C (chr O (kindOf s (a + x.1) (frob v)) (fv D a n (RootBound₂ O s h a n) x)))) :=
    fun x => by
      have := congrArg φq (mk_deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x (frob v))
      simpa [φq, Ideal.quotientMap_mk, deformedCharacterImage] using this
  have e2 := Ideal.Quotient.eq.1 ((key x).symm.trans ((congrArg _ e1).trans (key y)))
  have e3 : chr O (kindOf s (a + x.1) (frob v)) (fv D a n (RootBound₂ O s h a n) x) -
      chr O (kindOf s (a + y.1) (frob v)) (fv D a n (RootBound₂ O s h a n) y) ∈ 𝔮.comap ((algebraMap (FirstStepSeriesRing O n T) R).comp MvPowerSeries.C) :=
    Ideal.mem_comap.2 (by simpa [map_sub] using e2)
  rw [hq, Ideal.mem_bot, sub_eq_zero] at e3
  exact chr_ne a n _ hxy (hk _) (hk _) e3

end ArtinAllFieldsProofs.GrowthAtP
end
end
