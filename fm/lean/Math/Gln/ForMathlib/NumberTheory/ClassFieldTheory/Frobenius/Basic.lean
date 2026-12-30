import Gln.ForMathlib.NumberTheory.ClassFieldTheory.Frobenius.Defs
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.IdealNorm
import Gln.ForMathlib.NumberTheory.NumberField.FrobeniusPowers
import Gln.ForMathlib.NumberTheory.NumberField.GaloisExtensions

noncomputable section
namespace ClassFieldTheory
open NumberField IsDedekindDomain AlgebraicNumberTheory
open scoped Classical IsMulCommutative Pointwise

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem isFrobeniusAbove_frobeniusElement [IsGalois K L] (v : NonzeroPrime K) : IsFrobeniusAbove v (frobeniusElement L v) := by
  have h : ∃ σ : Gal(L/K), IsFrobeniusAbove v σ := by
    obtain ⟨w, hw⟩ := exists_under_eq (L := L) v
    obtain ⟨σ, hσ⟩ := exists_isArithFrobAt (K := K) w
    exact ⟨σ, w, hw, hσ⟩
  rw [frobeniusElement, dif_pos h]
  exact h.choose_spec

example (v : NonzeroPrime K) : IsFrobeniusAbove v (1 : Gal(K/K)) :=
  Subsingleton.elim (frobeniusElement K v) 1 ▸ isFrobeniusAbove_frobeniusElement v

theorem IsFrobeniusAbove.conj (v : NonzeroPrime K) (σ τ : Gal(L/K)) (h : IsFrobeniusAbove v σ) : IsFrobeniusAbove v (τ * σ * τ⁻¹) := by
  obtain ⟨w, hw, hσ⟩ := h
  exact ⟨τ • w, (under_gal_smul τ w).trans hw, hσ.conj τ⟩

theorem isConj_of_isFrobeniusAbove [IsGalois K L] (v : NonzeroPrime K) (hv : Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) (σ τ : Gal(L/K)) (h : IsFrobeniusAbove v σ) (h' : IsFrobeniusAbove v τ) : IsConj σ τ := by
  obtain ⟨w, hw, hσ⟩ := h
  obtain ⟨w', hw', hτ⟩ := h'
  obtain ⟨g, rfl⟩ := exists_gal_smul_eq_of_under_eq (hw'.trans hw.symm)
  refine isConj_iff.mpr ⟨g, ?_⟩
  subst hw'
  exact eq_of_mk_smul_eq hv fun x => (AlgHom.IsArithFrobAt.mk_apply (hσ.conj g) x).trans (AlgHom.IsArithFrobAt.mk_apply hτ x).symm

theorem isFrobeniusAbove_iff_frobeniusElement_eq [IsAbelianGalois K L] (v : NonzeroPrime K) (hv : Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) (σ : Gal(L/K)) :
    IsFrobeniusAbove v σ ↔ frobeniusElement L v = σ :=
  ⟨fun h => isConj_iff_eq.mp (isConj_of_isFrobeniusAbove v hv _ _ (isFrobeniusAbove_frobeniusElement v) h), fun h => h ▸ isFrobeniusAbove_frobeniusElement v⟩

theorem isUnramifiedIn_and_isFrobeniusAbove_one_iff [IsGalois K L] (v : NonzeroPrime K) : (Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal ∧ IsFrobeniusAbove v (1 : Gal(L/K))) ↔
    ∀ w : NonzeroPrime L, w.under (𝓞 K) = v → MulAction.stabilizer Gal(L/K) w.asIdeal = ⊥ := by
  constructor
  · rintro ⟨hv, w₀, hw₀, h1⟩ w hw
    subst hw₀
    have : w.asIdeal.LiesOver (w₀.under (𝓞 K)).asIdeal := hw ▸ liesOver_under w
    have hf := (orderOf_eq_inertiaDeg_of_isArithFrobAt w₀ hv 1 h1).1
    rw [orderOf_one] at hf
    refine Subgroup.eq_bot_of_card_eq _ ?_
    rw [card_stabilizer_eq_inertiaDeg (hw ▸ hv : Algebra.IsUnramifiedIn (𝓞 L) (w.under (𝓞 K)).asIdeal),
      Ideal.inertiaDeg_eq_of_isGaloisGroup (w₀.under (𝓞 K)).asIdeal w.asIdeal w₀.asIdeal Gal(L/K), hf]
  · intro h
    obtain ⟨w, hw⟩ := exists_under_eq (L := L) v
    subst hw
    refine ⟨(isUnramifiedIn_under_iff_inertia_eq_bot w).mpr (le_bot_iff.mp ((Ideal.inertia_le_stabilizer _).trans (h w rfl).le)), ?_⟩
    obtain ⟨σ, hσ⟩ := exists_isArithFrobAt (K := K) w
    have h1 := hσ.mem_stabilizer
    rw [h w rfl, Subgroup.mem_bot] at h1
    exact ⟨w, rfl, h1 ▸ hσ⟩

theorem IsFrobeniusAbove.restrictNormal {M : Type} [Field M] [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K L]
    (v : NonzeroPrime K) (σ : Gal(M/K)) (h : IsFrobeniusAbove v σ) : IsFrobeniusAbove v (σ.restrictNormal L) := by
  obtain ⟨u, hu, hσ⟩ := h
  refine ⟨u.under (𝓞 L), (under_under_eq u).trans hu, fun a => ?_⟩
  change σ.restrictNormal L • a - a ^ Nat.card (𝓞 K ⧸ (u.asIdeal.under (𝓞 L)).under (𝓞 K)) ∈ _
  rw [Ideal.under_under, ← Ideal.Quotient.eq, ← mk_algebraMap_eq_mk_algebraMap_iff, map_pow,
    ← gal_smul_algebraMap_eq_restrictNormal, map_pow]
  exact (AlgHom.IsArithFrobAt.mk_apply hσ _).trans rfl

theorem IsFrobeniusAbove.exists_restrictNormal_eq {M : Type} [Field M] [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K L] [IsGalois K M]
    (v : NonzeroPrime K) (σ : Gal(L/K)) (h : IsFrobeniusAbove v σ) : ∃ τ : Gal(M/K), IsFrobeniusAbove v τ ∧ τ.restrictNormal L = σ := by
  obtain ⟨w, hw, hσ⟩ := h
  obtain ⟨u, hu⟩ := exists_under_eq (L := M) w
  subst hu
  have : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  obtain ⟨τ₀, hτ₀⟩ := exists_isArithFrobAt (K := K) u
  obtain ⟨τ₁, hτ₁⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) M σ
  change τ₁.restrictNormal L = σ at hτ₁
  obtain ⟨u', hu'⟩ : ∃ u' : NonzeroPrime M, u'.asIdeal = τ₁ • u.asIdeal := ⟨τ₁ • u, rfl⟩
  have hu'L : u'.asIdeal.LiesOver (u.under (𝓞 L)).asIdeal := by
    constructor
    ext a
    change a ∈ (u.under (𝓞 L)).asIdeal ↔ algebraMap (𝓞 L) (𝓞 M) a ∈ u'.asIdeal
    rw [hu', Ideal.mem_pointwise_smul_iff_inv_smul_mem, gal_smul_algebraMap_eq_restrictNormal (L := L)]
    change _ ↔ (τ₁⁻¹.restrictNormal L) • a ∈ (u.under (𝓞 L)).asIdeal
    rw [show τ₁⁻¹.restrictNormal L = σ⁻¹ by rw [← hτ₁]; exact map_inv (AlgEquiv.restrictNormalHom L) τ₁,
      ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, MulAction.mem_stabilizer_iff.mp hσ.mem_stabilizer]
  obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (u.under (𝓞 L)).asIdeal u'.asIdeal u.asIdeal Gal(M/L)
  let τ₂ : Gal(M/K) := g.restrictScalars K * τ₁
  have hτ₂ : τ₂.restrictNormal L = σ := by
    change AlgEquiv.restrictNormalHom L (g.restrictScalars K * τ₁) = σ
    rw [map_mul]
    change (g.restrictScalars K).restrictNormal L * τ₁.restrictNormal L = σ
    rw [restrictNormal_restrictScalars_eq_one, hτ₁, one_mul]
  have hτ₂u : τ₂ • u.asIdeal = u.asIdeal := by
    rw [mul_smul, ← hu']
    exact hg
  obtain ⟨h, hh⟩ := exists_gal_mk_smul_eq (L := L) u (τ₀ * τ₂⁻¹)
    (by rw [mul_smul, inv_smul_eq_iff.mpr hτ₂u.symm, MulAction.mem_stabilizer_iff.mp hτ₀.mem_stabilizer])
    (fun a => by
      have e : τ₂⁻¹.restrictNormal L = σ⁻¹ := by
        rw [← hτ₂]; exact map_inv (AlgEquiv.restrictNormalHom L) τ₂
      rw [mul_smul, gal_smul_algebraMap_eq_restrictNormal (L := L) τ₂⁻¹, e]
      refine (AlgHom.IsArithFrobAt.mk_apply hτ₀ _).trans ?_
      rw [← map_pow, ← map_pow, mk_algebraMap_eq_mk_algebraMap_iff, map_pow]
      have := AlgHom.IsArithFrobAt.mk_apply hσ (σ⁻¹ • a)
      rw [MulSemiringAction.toAlgHom_apply, smul_inv_smul] at this
      rw [this]
      exact congrArg (fun I => _ ^ Nat.card (𝓞 K ⧸ I)) (Ideal.under_under u.asIdeal).symm)
  refine ⟨h.restrictScalars K * τ₂, ⟨u, by rw [← hw, under_under_eq], fun x => ?_⟩, ?_⟩
  · change (h.restrictScalars K * τ₂) • x - _ ∈ _
    rw [mul_smul, restrictScalars_smul_ringOfIntegers, ← Ideal.Quotient.eq, hh, mul_smul, inv_smul_smul, Ideal.Quotient.eq]
    exact hτ₀ x
  · change AlgEquiv.restrictNormalHom L (h.restrictScalars K * τ₂) = σ
    rw [map_mul]
    change (h.restrictScalars K).restrictNormal L * τ₂.restrictNormal L = σ
    rw [restrictNormal_restrictScalars_eq_one, hτ₂, one_mul]

theorem isArithFrobAt_restrictScalars_iff {M : Type} [Field M] [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    (W : NonzeroPrime M) (τ : Gal(M/L)) : IsArithFrobAt (𝓞 K) (τ.restrictScalars K) W.asIdeal ↔
      (W.under (𝓞 L)).asIdeal.inertiaDeg (𝓞 K) = 1 ∧ IsArithFrobAt (𝓞 L) τ W.asIdeal := by
  rw [← isFrobeniusPowerAt_one_iff, ← isFrobeniusPowerAt_one_iff, ← isFrobeniusPowerAt_restrictScalars_iff (K := K) 1 W τ]
  refine ⟨fun h => ?_, fun ⟨hd, h⟩ => by rwa [hd] at h⟩
  have hd := Nat.dvd_one.1 h.inertiaDeg_dvd
  exact ⟨hd, by rwa [hd]⟩

theorem IsFrobeniusAbove.restrictScalars {M : Type} [Field M] [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    (w : NonzeroPrime L) (hw : w.asIdeal.inertiaDeg (𝓞 K) = 1) (τ : Gal(M/L)) (h : IsFrobeniusAbove w τ) : IsFrobeniusAbove (w.under (𝓞 K)) (τ.restrictScalars K) := by
  obtain ⟨u, rfl, hτ⟩ := h
  exact ⟨u, (under_under_eq u).symm, (isArithFrobAt_restrictScalars_iff u τ).2 ⟨hw, hτ⟩⟩

theorem exists_isFrobeniusAbove_of_restrictScalars {M : Type} [Field M] [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    (v : NonzeroPrime K) (τ : Gal(M/L)) (h : IsFrobeniusAbove v (τ.restrictScalars K)) :
    ∃ w : NonzeroPrime L, w.under (𝓞 K) = v ∧ w.asIdeal.inertiaDeg (𝓞 K) = 1 ∧ IsFrobeniusAbove w τ := by
  obtain ⟨u, hu, hτ⟩ := h
  obtain ⟨hd, hτ⟩ := (isArithFrobAt_restrictScalars_iff u τ).1 hτ
  exact ⟨u.under (𝓞 L), (under_under_eq u).trans hu, hd, u, rfl, hτ⟩

theorem artinMap_ofPrime [IsAbelianGalois K L] (v : NonzeroPrime K) : artinMap L (ofPrime v) = frobeniusElement L v := idealLift_ofPrime _ v

theorem IsFrobeniusAbove.exists_restrictNormal_eq_pow {E M : Type} [Field E] [NumberField E] [Field M] [NumberField M] [Algebra K E] [Algebra K M]
    [Algebra E M] [Algebra L M] [IsScalarTower K E M] [IsScalarTower K L M] [IsGalois K L]
    (w : NonzeroPrime E) (hu : Algebra.IsUnramifiedIn (𝓞 L) (w.under (𝓞 K)).asIdeal) (τ : Gal(M/E)) (h : IsFrobeniusAbove w τ) :
    ∃ σ : Gal(L/K), IsFrobeniusAbove (w.under (𝓞 K)) σ ∧
      (τ.restrictScalars K).restrictNormal L = σ ^ (w.asIdeal.inertiaDeg (𝓞 K)) := by
  obtain ⟨W, rfl, hW⟩ := h
  set P : NonzeroPrime L := W.under (𝓞 L)
  have hb : P.under (𝓞 K) = HeightOneSpectrum.under (𝓞 K) (W.under (𝓞 E)) := (under_under_eq W).trans (under_under_eq W).symm
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAt (K := K) P
  refine ⟨σ, ⟨P, hb, hσ⟩, ?_⟩
  refine eq_of_mk_smul_eq (hb.symm ▸ hu) fun a => ?_
  rw [mk_pow_smul_of_isArithFrobAt hσ, ← map_pow, ← mk_algebraMap_eq_mk_algebraMap_iff, map_pow, map_pow,
    ← gal_smul_algebraMap_eq_restrictNormal, HeightOneSpectrum.under_asIdeal, Ideal.under_under,
    ← card_quotient_under_eq_pow_inertiaDeg]
  exact AlgHom.IsArithFrobAt.mk_apply hW _

theorem algebraMap_artinMap_idealNorm {E M : Type} [Field E] [NumberField E] [Field M] [NumberField M] [Algebra K E] [Algebra K M] [Algebra E M] [Algebra L M]
    [IsScalarTower K E M] [IsScalarTower K L M] [IsAbelianGalois K L] [IsAbelianGalois E M]
    (m : Ideal (𝓞 K)) (hm : UnramifiedOutside L m) (d : IdealGroup E) (hd : d ∈ coprimeIdeals (extendIdeal E m)) (x : L) :
    algebraMap L M (artinMap L (idealNorm K E d) x) = artinMap M d (algebraMap L M x) := by
  induction hd using Subgroup.closure_induction generalizing x with
  | mem d hd =>
    obtain ⟨w, hw, rfl⟩ := hd
    have hv : Algebra.IsUnramifiedIn (𝓞 L) (w.under (𝓞 K)).asIdeal := hm _ (fun h => hw ((dvd_extendIdeal_iff m w).mpr h))
    simp only [artinMap, idealNorm, idealLift_ofPrime, map_pow]
    obtain ⟨σ, hσ, e⟩ := IsFrobeniusAbove.exists_restrictNormal_eq_pow w hv _
      (isFrobeniusAbove_frobeniusElement (L := M) w)
    rw [(isFrobeniusAbove_iff_frobeniusElement_eq _ hv σ).1 hσ, ← e, AlgEquiv.restrictNormal_commutes]
    rfl
  | one => simp
  | mul d₁ d₂ _ _ ih₁ ih₂ => simp only [map_mul, AlgEquiv.mul_apply, ih₁, ih₂]
  | inv d _ ih =>
    apply (artinMap M d).injective
    rw [← ih, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel]
    simp

theorem map_idealNorm_le_ker_artinMap [IsAbelianGalois K L] (m : Ideal (𝓞 K)) (hm : UnramifiedOutside L m) : (coprimeIdeals (extendIdeal L m)).map (idealNorm K L) ≤ (artinMap L).ker := by
  rintro _ ⟨d, hd, rfl⟩
  rw [MonoidHom.mem_ker]
  ext x
  have h := algebraMap_artinMap_idealNorm (L := L) (E := L) (M := L) m hm d hd x
  simpa [Subsingleton.elim (artinMap L d) 1] using h

theorem unramifiedOutside_tower_bot {M : Type} [Field M] [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    (m : Ideal (𝓞 K)) (hr : UnramifiedOutside M m) : UnramifiedOutside L m :=
  fun v hv => ((isUnramifiedIn_tower_iff (L := L) (M := M) v).mp (hr v hv)).1

theorem artinMap_eq_restrictNormalHom {M : Type} [Field M] [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [IsAbelianGalois K L] [IsAbelianGalois K M] (m : Ideal (𝓞 K)) (hr : UnramifiedOutside M m) (d : IdealGroup K) (hd : d ∈ coprimeIdeals m) :
    artinMap L d = AlgEquiv.restrictNormalHom L (artinMap M d) := by
  refine MonoidHom.eqOn_closure (f := artinMap L) (g := (AlgEquiv.restrictNormalHom L).comp (artinMap M)) ?_ hd
  rintro _ ⟨v, hv, rfl⟩
  simp only [MonoidHom.comp_apply, artinMap, idealLift_ofPrime]
  exact (isFrobeniusAbove_iff_frobeniusElement_eq v (unramifiedOutside_tower_bot m hr v hv) _).1
    (IsFrobeniusAbove.restrictNormal (L := L) v _ (isFrobeniusAbove_frobeniusElement v))

theorem ofPrime_mem_normGroup_of_isFrobeniusAbove_one [IsGalois K L] (m : Ideal (𝓞 K)) (v : NonzeroPrime K) (hm : ¬ v.asIdeal ∣ m) (hu : Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal)
    (hf : IsFrobeniusAbove v (1 : Gal(L/K))) : ofPrime v ∈ normGroup L m := by
  obtain ⟨w, rfl, hw⟩ := hf
  obtain ⟨h1, -, -⟩ := orderOf_eq_inertiaDeg_of_isArithFrobAt w hu 1 hw
  refine Subgroup.mem_sup_right ⟨ofPrime w, ofPrime_mem_coprimeIdeals _ w fun h => hm ((dvd_extendIdeal_iff m w).mp h), ?_⟩
  rw [idealNorm_ofPrime, ← h1, orderOf_one, pow_one]

end ClassFieldTheory
