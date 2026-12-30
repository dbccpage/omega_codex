import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Setting
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalClassFieldTheory
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Parameters.UnramifiedCharacters
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineJets
open Multivectors.Par

theorem prod_norm {F K M C : Type} [Field F] [CharZero F] [Field K] [Field M] [Field C] [IsAlgClosed C] [Algebra F K] [Algebra F M] [Algebra F C]
    [FiniteDimensional F K] [FiniteDimensional F M] (φ : K →ₐ[F] M) (u : M) : letI := φ.toAlgebra
    Algebra.norm F (Algebra.norm K u) = Algebra.norm F u ∧ ∀ w : _ → ℤ, ∏ σ : M →ₐ[F] C, σ u ^ w (σ.comp φ) = ∏ σ : K →ₐ[F] C, σ (Algebra.norm K u) ^ w σ := by
  let _ := φ.toAlgebra
  have := FiniteDimensional.right F K M
  have := Algebra.isSeparable_tower_top_of_isSeparable F K M
  refine ⟨Algebra.norm_norm, fun w => ?_⟩
  classical
  rw [← Finset.prod_fiberwise _ fun σ : M →ₐ[F] C => σ.comp φ]
  refine Finset.prod_congr rfl fun σ _ => ?_
  let _ := σ.toAlgebra
  rw [show σ (Algebra.norm K u) = _ from Algebra.norm_eq_prod_embeddings K C u, ← Finset.prod_zpow]
  exact Finset.prod_bij' (fun τ h => ⟨τ.toRingHom, AlgHom.congr_fun (Finset.mem_filter.1 h).2⟩) (fun τ _ => τ.restrictScalars F) (by simp)
    (fun τ _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, AlgHom.ext τ.commutes⟩) (fun _ _ => rfl) (fun _ _ => rfl) fun τ h => congrArg (τ u ^ w ·) (Finset.mem_filter.1 h).2

variable {p : ℕ} [hp : Fact p.Prime] {g g' a : 𝔾 p}

theorem exists_ext {K : PField p} (σ : Emb p K) : ∃ s : PadicAbsoluteGaloisGroup₂ p, s.toAlgHom.comp K.val = σ :=
  ⟨.ofBijective (σ.liftNormal (PadicAlgCl p)) (Algebra.IsAlgebraic.algHom_bijective _), AlgHom.ext (σ.liftNormal_commutes _)⟩

theorem val_iff {K : PField p} [FiniteDimensional ℚ_[p] K] (u : Kˣ) (n : ℕ) : ‖u.1‖ ^ Module.finrank ℚ_[p] K = ‖(p : ℚ_[p])‖ ^ n ↔ (unif K).f * Multivectors.Par.ord u = n := by
  have : ‖Algebra.norm ℚ_[p] u.1‖ = ‖u.1‖ ^ Module.finrank ℚ_[p] K := by
    rw [← norm_algebraMap' (PadicAlgCl p), Algebra.norm_eq_prod_embeddings, norm_prod, ← AlgHom.card ℚ_[p] K (PadicAlgCl p)]
    refine Finset.prod_eq_pow_card fun σ _ => ?_
    obtain ⟨s, rfl⟩ := exists_ext σ
    exact (spectralNorm_eq_of_equiv s _).symm
  rw [← this, Padic.norm_eq_zpow_neg_valuation (u.map (Algebra.norm ℚ_[p])).ne_zero (x := Algebra.norm ℚ_[p] u.1), valuation_norm, Padic.norm_p, ← zpow_natCast, inv_zpow',
    zpow_right_inj₀ (mod_cast hp.out.pos) (mod_cast hp.out.ne_one), neg_inj]

variable (p) in
theorem exists_deg : ∃ d : PadicAbsoluteGaloisGroup₂ p →ₜ* Multiplicative ℤ_[p], ∀ s n, HasDeg s n → (d s).toAdd = n := by
  obtain ⟨K, _, m⟩ : ∃ K : PField p, FiniteDimensional ℚ_[p] K ∧ ∀ s, s ∈ K.fixingSubgroup := ⟨⊥, inferInstance, by simp⟩
  obtain ⟨d, h⟩ := onUnits_surjective ⟨unr K (Multiplicative.ofAdd ((unif K).f : ℤ_[p])), (smooth_of_unram (unram_unr _)).continuous⟩
  refine ⟨d.comp ⟨(MonoidHom.id _).codRestrict _ m, continuous_id.subtype_mk m⟩, fun s n k => ?_⟩
  obtain ⟨u, a, b⟩ := exists_artin_eq (s := ⟨s, m s⟩) k
  change (d ⟨s, m s⟩).toAdd = _
  rw [← onUnits_eq d b, h]
  change Multivectors.Par.ord u • ((unif K).f : ℤ_[p]) = _
  rw [zsmul_eq_mul']; exact_mod_cast (val_iff u n).1 a

structure Deg (B : Base p) where
  d : Place p → 𝔾 p → ℤ_[p]
  mul : ∀ w ∈ pPlaces p, ∀ x ∈ w.D, ∀ y ∈ w.D, d w (x * y) = d w x + d w y
  cont : ∀ w ∈ pPlaces p, ContinuousOn (d w) w.D
  smul : ∀ w ∈ pPlaces p, ∀ x ∈ w.D, ∀ a, d (a • w) (a * x * a⁻¹) = d w x
  inertia : ∀ w ∈ pPlaces p, ∀ x ∈ w.I, d w x = 0
  art : ∀ g (K : PField p) [FiniteDimensional ℚ_[p] K] u, d (B.place g) (B.dec g (art K u)) = Multivectors.Par.ord u • ((unif K).f : ℤ_[p])

instance (B : Base p) : Nonempty (Deg B) := by
  obtain ⟨δ, hδ⟩ := exists_deg p
  obtain ⟨d, h⟩ : ∃ d : Place p → 𝔾 p → ℤ_[p], ∀ g s, d (B.place g) (B.dec g s) = (δ s).toAdd := by
    refine ⟨fun w x => (δ (Function.invFun (B.dec (B.place.invFun w)) x)).toAdd, fun g s => ?_⟩
    obtain ⟨t, e⟩ := B.place_eq_iff.1 (Function.apply_invFun_apply (f := B.place) (a := g))
    rw [show B.dec g s = B.dec (B.dec₀ t * g) (t * s * t⁻¹) by simp [B.dec_apply, mul_assoc]]
    dsimp only
    rw [e, Function.leftInverse_invFun (B.dec_injective _)]; simp
  have all {P : Place p → Prop} (k : ∀ g, P (B.place g)) (w) (m : w ∈ pPlaces p) : P w := by obtain ⟨g, -, rfl⟩ := B.exists_place m; exact k g
  refine ⟨d, all fun g => ?_, all fun g => ?_, all fun g x m a => ?_, all fun g x m => ?_, fun g K _ u => ?_⟩
  · simp only [B.mem_D]
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    rw [← map_mul, h, h, h, map_mul, toAdd_mul]
  · rw [show ((B.place g).D : Set (𝔾 p)) = B.dec g '' .univ from Set.ext (by simp [B.mem_D]),
      ((map_continuous (B.dec g)).isClosedEmbedding (B.dec_injective g)).continuousOn_image_iff]
    exact (continuous_toAdd.comp (map_continuous δ)).continuousOn.congr fun s _ => h g s
  · obtain ⟨s, rfl⟩ := B.mem_D.1 m
    rw [h, ← h (g * a⁻¹), B.place_mul]; simp [B.dec_apply, mul_assoc]
  · obtain ⟨s, rfl⟩ := B.mem_D.1 (Place.I_le_D _ m)
    rw [h, hδ _ _ (B.dec_mem_I.1 m), Nat.cast_zero]
  · have : δ (art K u) = δ (art K (ϖ K)) ^ Multivectors.Par.ord u := eq_zpow (η := (onUnits (δ.comp ⟨K.fixingSubgroup.subtype, continuous_subtype_val⟩)).toMonoidHom)
      (fun u n => toAdd_eq_zero.1 ((hδ (art K u) 0 (hasDeg_artinMap (by rw [n]; simp))).trans Nat.cast_zero)) u
    rw [h, this, toAdd_zpow, hδ _ (unif K).f (hasDeg_artinMap ((val_iff _ _).2 (by simp)))]

variable {D : Setting p} (S : D.Seed) {L : LimitField p}

def sat (g : 𝔾 p) (j : ZMod p) {K : PField p} [FiniteDimensional ℚ_[p] K] (u : Kˣ) : PadicAlgCl p :=
  S.ψ j (D.B.dec g (art K u)) / ∏ σ : Emb p K, σ u ^ S.w (D.B.place g) j (side σ)

theorem sat_ne (g j) {K : PField p} [FiniteDimensional ℚ_[p] K] (u : Kˣ) : sat S g j u ≠ 0 :=
  div_ne_zero (Units.ne_zero _) (Finset.prod_ne_zero_iff.2 fun σ _ => zpow_ne_zero _ ((map_ne_zero σ.toRingHom).2 u.ne_zero))

theorem dec_mem (le : L ≤ D.K) (s : (D.B.fld L g).fixingSubgroup) : D.B.dec g s ∈ D.K1 :=
  D.K1_split _ (D.B.place_mem g) ⟨D.B.mem_D.2 ⟨s, rfl⟩, D.K_le_F (le (D.B.loc L g s).2)⟩

theorem exists_char (le : L ≤ D.K) (g j) : ∃ χ : (D.B.fld L g).fixingSubgroup →ₜ* (PadicAlgCl p)ˣ, ∀ s, χ s = S.ψ j (D.B.dec g s) :=
  ⟨(S.char j).comp ⟨((D.B.dec g).toMonoidHom.comp (Subgroup.subtype _)).codRestrict _ (dec_mem le),
    ((D.B.dec g).continuous.comp continuous_subtype_val).subtype_mk _⟩, fun _ => rfl⟩

theorem ψ_conj (ha : a ∈ D.K) {x} (hx : x ∈ D.K1) (j) : S.ψ (D.act a j) (a * x * a⁻¹) = S.ψ j x := by
  have := S.ψ_mul j _ (D.K_le_kF (D.conj_mem_K (D.K_le_F ha) (D.K1_le_K hx))) a (D.K_le_kF ha)
  rw [inv_mul_cancel_right, S.ψ_mul j a (D.K_le_kF ha) x (D.K_le_kF (D.K1_le_K hx)), D.act_K1 hx, mul_comm, mul_left_inj] at this
  exact this.symm

variable (hg : g ∈ D.B.E₀)
include hg

theorem sat_zpow (le : L ≤ D.K) (j) (u : (D.B.fld L g)ˣ) : sat S g j u = sat S g j (ϖ (D.B.fld L g)) ^ Multivectors.Par.ord u := by
  obtain ⟨χ, h⟩ := exists_char S le g j
  obtain ⟨η, e⟩ : ∃ η : (D.B.fld L g)ˣ →* (PadicAlgCl p)ˣ, ∀ u, η u = sat S g j u := ⟨.mk' (fun u => .mk0 _ (sat_ne S g j u)) fun u v => Units.ext (by
    simp only [Units.val_mul, Units.val_mk0, sat, ← h, ← onUnits_apply, map_mul, mul_zpow, Finset.prod_mul_distrib, mul_div_mul_comm]), fun _ => rfl⟩
  rw [← e, ← e, eq_zpow (η := η) (fun u n => Units.ext ?_) u, Units.val_zpow_eq_zpow_val]
  rw [e, sat, ← S.crys L le g hg j u n]; exact div_self (Units.ne_zero _)

theorem sat_generic (le : L ≤ D.K) {i j} {n : ℤ} (e : sat S g i (ϖ (D.B.fld L g)) = p ^ n * sat S g j (ϖ (D.B.fld L g))) : i = j := by
  obtain ⟨η, h, one, inj⟩ := S.generic L le g hg (ϖ _)
  change ∀ j, _ = algebraMap _ ℂ_[p] (sat S g j (ϖ (D.B.fld L g))) at h
  replace e : η i = p ^ n * η j := D.B.ι.injective (by simp only [h, e, map_mul, map_zpow₀, map_natCast])
  obtain rfl : n = 0 := (zpow_eq_one_iff_right₀ (a := (p : ℝ)) (by simp) (mod_cast hp.out.ne_one)).1 (by simpa [one] using congrArg norm e.symm)
  exact inj (unif _).lt.ne (by simpa using e)

theorem sat_res (le : L ≤ D.K) : ∃ e : ℕ, (unif (D.B.fld L g)).f = (unif (D.B.fld D.K g)).f * e ∧
    ∀ j, sat S g j (ϖ (D.B.fld L g)) = sat S g j (ϖ (D.B.fld D.K g)) ^ e := by
  have h : D.B.fld D.K g ≤ D.B.fld L g := IntermediateField.fixedField_le fun _ m => le m
  have := D.isOver (L := L) (le.trans D.K_le_kF)
  obtain ⟨nm, pr⟩ := prod_norm (C := PadicAlgCl p) (IntermediateField.inclusion h) (ϖ _).1
  have v := (valuation_norm (normUnits h (ϖ _))).symm.trans (congrArg Padic.valuation nm)
  rw [valuation_norm, ord_ϖ, mul_one] at v
  obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (nonneg_of_mul_nonneg_right (v.ge.trans' (by simp)) (mod_cast (unif _).f_pos))
  refine ⟨e, by zify; rw [← v, he], fun j => ?_⟩
  obtain ⟨χ, a⟩ := exists_char S le_rfl g j
  obtain ⟨χ', b⟩ := exists_char S le g j
  rw [← zpow_natCast, ← he, ← sat_zpow S hg le_rfl, sat, sat, ← a, ← b, ← onUnits_apply, onUnits_res h χ χ' fun s t e => by rw [a, b, e], onUnits_apply]
  refine congrArg _ (.trans (Finset.prod_congr rfl fun σ _ => ?_) (pr fun σ => S.w (D.B.place g) j (side σ)))
  obtain ⟨s, rfl⟩ := exists_ext σ
  rw [D.B.side_eq hg, ← D.B.side_eq (L := D.K) hg]; rfl

theorem sat_conj' (hg' : g' ∈ D.B.E₀) (ha : a ∈ D.K) (pl : D.B.place g' = a • D.B.place g) : ∃ e : ℤ, (unif (D.B.fld D.K g)).f = (unif (D.B.fld D.K g')).f * e ∧
    ∀ j, sat S g j (ϖ (D.B.fld D.K g)) = sat S g' (D.act a j) (ϖ (D.B.fld D.K g')) ^ e := by
  obtain ⟨s, e⟩ := (D.B.place_eq_iff (a := g') (g := g * a⁻¹)).1 (by rw [pl, D.B.place_mul, inv_inv])
  have d (t) : D.B.dec g' (s * t * s⁻¹) = a * D.B.dec g t * a⁻¹ := by simp [e, D.B.dec_apply, mul_assoc]
  have h : (D.B.fld D.K g).map s.toAlgHom = D.B.fld D.K g' := by
    refine (InfiniteGalois.fixedField_fixingSubgroup _).symm.trans (congrArg IntermediateField.fixedField ((IsGalois.map_fixingSubgroup _ s).trans ?_))
    refine Subgroup.ext ((MulAut.conj s).surjective.forall.2 fun t => (Subgroup.smul_mem_pointwise_smul_iff (a := MulAut.conj s) (x := t)).trans ?_)
    rw [D.B.fixingSubgroup_fld]
    change D.B.dec g t ∈ D.K ↔ D.B.dec g' (s * t * s⁻¹) ∈ D.K
    rw [d, mul_mem_cancel_right (inv_mem ha), mul_mem_cancel_left ha]
  obtain ⟨E, hE⟩ : ∃ E : D.B.fld D.K g ≃ₐ[ℚ_[p]] D.B.fld D.K g', ∀ x, (E x).1 = s x := by rw [← h]; exact ⟨IntermediateField.intermediateFieldMap s _, fun _ => rfl⟩
  obtain ⟨v, hv⟩ := (ϖ _).isUnit.map E
  refine ⟨Multivectors.Par.ord v, by rw [← valuation_norm, hv, Algebra.norm_eq_of_algEquiv, valuation_norm, ord_ϖ, mul_one], fun j => ?_⟩
  obtain ⟨χ, b⟩ := exists_char S le_rfl g j
  obtain ⟨χ', c⟩ := exists_char S le_rfl g' (D.act a j)
  rw [← sat_zpow S hg' le_rfl, sat, sat, ← b, ← c, ← onUnits_apply χ', onUnits_conj s h χ χ'
    (fun s t e => by rw [b, c, e, d, ψ_conj S ha (dec_mem le_rfl _)]) (ϖ _) v (by rw [hv, hE]), onUnits_apply]
  refine congrArg _ (Fintype.prod_equiv (E.symm.arrowCongr .refl) _ _ fun σ => ?_).symm
  obtain ⟨t, rfl⟩ := exists_ext σ
  rw [show E.symm.arrowCongr .refl (t.toAlgHom.comp (D.B.fld D.K g').val) = (t * s).toAlgHom.comp (D.B.fld D.K g).val from AlgHom.ext fun x => congrArg t (hE x),
    D.B.side_eq hg, D.B.side_eq hg', pl, S.w_smul _ (D.B.place_mem g) a (D.K_le_kF ha), hv]
  refine congrArg₂ (t · ^ S.w _ j ·) (hE _) ?_
  rw [e, map_mul, ← mul_assoc, ← mul_assoc]
  exact decide_eq_decide.2 (mul_mem_cancel_right (inv_mem (D.kF_le (D.K_le_kF ha))))

theorem sat_conj (hg' : g' ∈ D.B.E₀) (ha : a ∈ D.K) (pl : D.B.place g' = a • D.B.place g) : (unif (D.B.fld D.K g')).f = (unif (D.B.fld D.K g)).f ∧
    ∀ j, sat S g' (D.act a j) (ϖ (D.B.fld D.K g')) = sat S g j (ϖ (D.B.fld D.K g)) := by
  obtain ⟨e, h, k⟩ := sat_conj' S hg hg' ha pl
  obtain ⟨e', h', -⟩ := sat_conj' S hg' hg (inv_mem ha) (by rw [pl, inv_smul_smul])
  have f := Nat.dvd_antisymm (Int.natCast_dvd_natCast.1 ⟨e, h⟩) (Int.natCast_dvd_natCast.1 ⟨e', h'⟩)
  rw [f, left_eq_mul₀ (mod_cast (unif _).f_pos.ne')] at h
  exact ⟨f, fun j => by rw [k, h, zpow_one]⟩

end ArtinSoluble.L.Crys.CrystallineJets
