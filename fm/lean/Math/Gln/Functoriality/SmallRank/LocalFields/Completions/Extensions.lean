import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.CyclicBaseChange
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.StandardAdditiveCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FieldIsomorphismTransport
section
open scoped NumberField Topology Classical
open IsDedekindDomain NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.CompletionExtension₄
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
theorem isExt_iff {u : Pl F} {x : Pl L} (ι : Fv F u →+* Fv L x) : IsExt ι ↔ WeilDeligneTheory.F.Ex (algebraMap F L) ι := Iff.rfl
def dn (x : Pl L) : Pl F := HeightOneSpectrum.under (𝓞 F) x
theorem mapRingHom_eq : (RingOfIntegers.mapRingHom (algebraMap F L)) = algebraMap (𝓞 F) (𝓞 L) :=
  RingHom.ext fun _ => RingOfIntegers.ext rfl
theorem liesOver_placeBelow (x : Pl L) : WeilDeligneTheory.F.PlaceLiesOverAlong₂ (algebraMap F L) (dn x) x := by
  rw [WeilDeligneTheory.F.PlaceLiesOverAlong₂, mapRingHom_eq]; rfl
theorem liesOver_iff_placeBelow_eq {u : Pl F} {x : Pl L} : WeilDeligneTheory.F.PlaceLiesOverAlong₂ (algebraMap F L) u x ↔ dn x = u := by
  constructor
  · intro h; exact HeightOneSpectrum.ext ((liesOver_placeBelow x).symm.trans h)
  · rintro rfl; exact liesOver_placeBelow x
theorem exists_ext (x : Pl L) : ∃ ι : Fv F (dn x) →+* Fv L x, IsExt ι := (liesOver_placeBelow x).ex
theorem v_int_lt {K : Type} [Field K] [NumberField K] (v : Pl K) (a : 𝓞 K) :
    Valued.v (algebraMap K (Fv K v) a) < 1 ↔ a ∈ v.asIdeal := by
  rw [WeilDeligneTheory.F.val_alg, HeightOneSpectrum.valuation_of_algebraMap]
  exact v.intValuation_lt_one_iff_mem a
theorem v_int_le {K : Type} [Field K] [NumberField K] (v : Pl K) (a : 𝓞 K) :
    Valued.v (algebraMap K (Fv K v) a) ≤ 1 := by
  rw [WeilDeligneTheory.F.val_alg, HeightOneSpectrum.valuation_of_algebraMap]
  exact v.intValuation_le_one a
theorem IsExt.dn_eq {u : Pl F} {x : Pl L} {ι : Fv F u →+* Fv L x} (h : IsExt ι) : dn x = u := by
  by_contra hne
  obtain ⟨a, ha, ha'⟩ : ∃ a ∈ u.asIdeal, a ∉ (dn x).asIdeal := by
    by_contra! H
    exact hne (HeightOneSpectrum.ext ((u.isMaximal.eq_of_le (dn x).isPrime.ne_top H).symm))
  have h1 : Tendsto (fun n : ℕ => algebraMap F (Fv F u) (a : F) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
      rw [Valued.toNormedField.norm_lt_one_iff]; exact (v_int_lt u a).2 ha)
  have h2 := (h.1.tendsto 0).comp h1
  rw [map_zero] at h2
  have h3 : {y : Fv L x | ‖y‖ < 1} ∈ 𝓝 (0 : Fv L x) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)
  obtain ⟨n, hn⟩ := (h2.eventually h3).exists
  simp only [Function.comp, map_pow, h.2] at hn
  rw [Valued.toNormedField.norm_lt_one_iff] at hn
  have e : algebraMap L (Fv L x) (algebraMap F L (a : F)) = algebraMap L (Fv L x) (algebraMap (𝓞 F) (𝓞 L) a : 𝓞 L) := rfl
  rw [e] at hn
  have : ¬ Valued.v (algebraMap L (Fv L x) (algebraMap (𝓞 F) (𝓞 L) a : 𝓞 L)) < 1 := by
    rw [v_int_lt]; exact ha'
  have hle := v_int_le x (algebraMap (𝓞 F) (𝓞 L) a)
  have h1' : Valued.v (algebraMap L (Fv L x) (algebraMap (𝓞 F) (𝓞 L) a : 𝓞 L)) = 1 := le_antisymm hle (not_lt.1 this)
  rw [map_pow, h1', one_pow] at hn; exact lt_irrefl _ hn
end SimpleTraceFormula.CompletionExtension₄
end
end
section
open scoped NumberField Topology Classical WithZeroTopology
open IsDedekindDomain NumberField Filter Ideal
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.CompletionExtension₄
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
instance liesOver_dn (x : Pl L) : x.asIdeal.LiesOver (dn x : Pl F).asIdeal := ⟨rfl⟩
variable (F) in
abbrev eX (x : Pl L) : ℕ := x.asIdeal.ramificationIdx (𝓞 F)
variable (F) in
abbrev fX (x : Pl L) : ℕ := x.asIdeal.inertiaDeg (𝓞 F)
theorem map_ne_bot (u : Pl F) : u.asIdeal.map (algebraMap (𝓞 F) (𝓞 L)) ≠ ⊥ := by
  rw [Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L))]
  exact u.ne_bot
theorem eX_eq (x : Pl L) : (dn x : Pl F).asIdeal.ramificationIdx' x.asIdeal = eX F x :=
  Ideal.ramificationIdx'_eq_ramificationIdx' _ _ (map_ne_bot _)
theorem eX_pos (x : Pl L) : 0 < eX F x := by
  rw [← eX_eq]; exact Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver x.asIdeal (dn x).ne_bot)
theorem val_alg_pow (x : Pl L) (a : F) :
    x.valuation L (algebraMap F L a) = (dn x : Pl F).valuation F a ^ eX F x := by
  rw [← HeightOneSpectrum.valuation_liesOver (A := 𝓞 F) (K := F) (B := 𝓞 L) L (dn x) x a, eX_eq]
theorem v_ext {u : Pl F} {x : Pl L} {ι : Fv F u →+* Fv L x} (h : IsExt ι) (y : Fv F u) :
    Valued.v (ι y) = Valued.v y ^ eX F x := by
  obtain rfl := IsExt.dn_eq h
  rw [← map_pow]
  exact WeilDeligneTheory.F.dense_ext ((WeilDeligneTheory.F.cont_val x).comp h.1) ((WeilDeligneTheory.F.cont_val _).comp (continuous_pow _))
    (fun a => by simp only [Function.comp, h.2, map_pow, WeilDeligneTheory.F.val_alg, val_alg_pow]) y
theorem zero_lt_fX (x : Pl L) : 0 < fX F x := by
  have : x.asIdeal.IsMaximal := x.isMaximal
  have : (dn x : Pl F).asIdeal.IsMaximal := (dn x).isMaximal
  show 0 < x.asIdeal.inertiaDeg (𝓞 F)
  rw [← Ideal.inertiaDeg'_eq_inertiaDeg (dn x : Pl F).asIdeal]
  exact Ideal.inertiaDeg'_pos _ _
theorem residueCard_eq_pow_inertiaDeg₃ (x : Pl L) : SymplecticTransfer.qv x = SymplecticTransfer.qv (dn x : Pl F) ^ fX F x := by
  have : x.asIdeal.IsMaximal := x.isMaximal
  have : (dn x : Pl F).asIdeal.IsMaximal := (dn x).isMaximal
  have h := Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver x.asIdeal (dn x : Pl F).asIdeal (dn x).isPrime (dn x).ne_bot
  rw [Ideal.inertiaDeg'_eq_inertiaDeg] at h
  simp only [SymplecticTransfer.qv, h, Nat.cast_pow]
theorem norm_ext {u : Pl F} {x : Pl L} {ι : Fv F u →+* Fv L x} (h : IsExt ι) (y : Fv F u) :
    ‖ι y‖ = ‖y‖ ^ (eX F x * fX F x) := by
  obtain rfl := IsExt.dn_eq h
  by_cases hy : y = 0
  · subst hy; simp [zero_pow (Nat.mul_pos (eX_pos x) (zero_lt_fX x)).ne']
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Valued.v y = WithZero.exp k :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hy)).symm⟩
  have h1 := SymplecticTransfer.norm_of_val _ hk
  have h2 : Valued.v (ι y) = WithZero.exp ((eX F x : ℤ) * k) := by
    rw [v_ext h, hk, ← WithZero.exp_nsmul, nsmul_eq_mul]
  rw [SymplecticTransfer.norm_of_val _ h2, h1, residueCard_eq_pow_inertiaDeg₃ (F := F) x, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul]
  congr 1; push_cast; ring
section gal
variable [IsGalois F L]
theorem primesOver_eq (u : Pl F) :
    primesOver u.asIdeal (𝓞 L) = (fun x : Pl L => x.asIdeal) '' {x | dn x = u} := by
  ext P; constructor
  · rintro ⟨hP, hl⟩
    have hne : P ≠ ⊥ := fun e => u.ne_bot (by
      rw [hl.over, e, Ideal.under, Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L))])
    refine ⟨⟨P, hP, hne⟩, HeightOneSpectrum.ext hl.over.symm, rfl⟩
  · rintro ⟨x, rfl, rfl⟩; exact ⟨x.isPrime, inferInstance⟩
theorem card_placesOver_eq_ncard_primesOver (u : Pl F) : (WeilDeligneTheory.F.PlacesOverHom (algebraMap F L) u).card = (primesOver u.asIdeal (𝓞 L)).ncard := by
  rw [primesOver_eq, Set.ncard_image_of_injective _ (fun a b h => HeightOneSpectrum.ext h), ← Set.ncard_coe_finset]
  congr 1; ext x; simp [WeilDeligneTheory.F.mem_placesOverHom, liesOver_iff_placeBelow_eq]
theorem fund (x : Pl L) :
    (WeilDeligneTheory.F.PlacesOverHom (algebraMap F L) (dn x)).card * (eX F x * fX F x) = Module.finrank F L := by
  rw [card_placesOver_eq_ncard_primesOver]
  show _ * (x.asIdeal.ramificationIdx (𝓞 F) * x.asIdeal.inertiaDeg (𝓞 F)) = _
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx (dn x : Pl F).asIdeal x.asIdeal (L ≃ₐ[F] L),
    ← Ideal.inertiaDegIn_eq_inertiaDeg (dn x : Pl F).asIdeal x.asIdeal (L ≃ₐ[F] L),
    Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn _ (𝓞 L) (L ≃ₐ[F] L), Nat.card_eq_fintype_card]
  convert IsGalois.card_aut_eq_finrank F L using 1
  exact Nat.card_eq_fintype_card.symm
end gal
end SimpleTraceFormula.CompletionExtension₄
end
end
section
open scoped NumberField Topology Classical Pointwise
open IsDedekindDomain NumberField Filter Ideal
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.CompletionExtension₄
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
abbrev PlaceEquivOfAlgEquiv (τ : L ≃ₐ[F] L) : Pl L ≃ Pl L := AutomorphicRepresentationsGL.plE τ.toRingEquiv
theorem mapRingHom_alg (τ : L ≃ₐ[F] L) (a : 𝓞 F) :
    RingOfIntegers.mapRingHom τ.toRingEquiv.toRingHom (algebraMap (𝓞 F) (𝓞 L) a) = algebraMap (𝓞 F) (𝓞 L) a :=
  RingOfIntegers.ext (τ.commutes (a : F))
theorem placeBelow_placeEquivOfAlgEquiv (τ : L ≃ₐ[F] L) (x : Pl L) : dn (PlaceEquivOfAlgEquiv τ x) = (dn x : Pl F) := by
  refine HeightOneSpectrum.ext (Ideal.ext fun a => ?_)
  change algebraMap (𝓞 F) (𝓞 L) a ∈ (PlaceEquivOfAlgEquiv τ x).asIdeal ↔ algebraMap (𝓞 F) (𝓞 L) a ∈ x.asIdeal
  rw [AutomorphicRepresentationsGL.over_placeTransport τ.toRingEquiv x, mapRingHom_alg]
theorem Pe_mul_apply (τ ρ : L ≃ₐ[F] L) (x : Pl L) : PlaceEquivOfAlgEquiv (τ * ρ) x = PlaceEquivOfAlgEquiv ρ (PlaceEquivOfAlgEquiv τ x) :=
  (AutomorphicRepresentationsGL.Over.eq (σ := (τ * ρ).toRingEquiv) fun a => by
    rw [AutomorphicRepresentationsGL.over_placeTransport, AutomorphicRepresentationsGL.over_placeTransport]; exact Iff.rfl).symm
theorem Pe_one_apply (x : Pl L) : PlaceEquivOfAlgEquiv (1 : L ≃ₐ[F] L) x = x :=
  (AutomorphicRepresentationsGL.Over.eq (σ := (1 : L ≃ₐ[F] L).toRingEquiv) fun _ => Iff.rfl).symm
theorem Pe_pow_eq_iterate (σ : L ≃ₐ[F] L) (j : ℕ) (x : Pl L) : PlaceEquivOfAlgEquiv (σ ^ j) x = (PlaceEquivOfAlgEquiv σ)^[j] x := by
  induction j with
  | zero => exact Pe_one_apply x
  | succ j ih => rw [pow_succ, Pe_mul_apply, ih, Function.iterate_succ_apply']
variable [IsGalois F L]
theorem exists_placeEquivOfAlgEquiv_eq (x y : Pl L) (h : dn x = (dn y : Pl F)) : ∃ τ : L ≃ₐ[F] L, x = PlaceEquivOfAlgEquiv τ y := by
  have : x.asIdeal.LiesOver (dn y : Pl F).asIdeal := h ▸ liesOver_dn x
  obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (dn y : Pl F).asIdeal y.asIdeal x.asIdeal (L ≃ₐ[F] L)
  have hy : y = PlaceEquivOfAlgEquiv τ x := AutomorphicRepresentationsGL.Over.eq (σ := τ.toRingEquiv) fun a => by
    rw [← hτ, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    have : τ⁻¹ • RingOfIntegers.mapRingHom τ.toRingEquiv.toRingHom a = a :=
      
      (show RingOfIntegers.mapRingHom τ.toRingEquiv.toRingHom a = τ • a from rfl) ▸ inv_smul_smul τ a
    rw [this]
  refine ⟨τ⁻¹, ?_⟩
  rw [hy, ← Pe_mul_apply, mul_inv_cancel, Pe_one_apply]
theorem exists_pow (σ : L ≃ₐ[F] L) (ho : orderOf σ = Module.finrank F L) (τ : L ≃ₐ[F] L) :
    ∃ j < Module.finrank F L, τ = σ ^ j := by
  have htop : Subgroup.zpowers σ = ⊤ := Subgroup.eq_top_of_card_eq _ (by
    rw [Nat.card_zpowers, ho]; exact (IsGalois.card_aut_eq_finrank F L).symm)
  obtain ⟨n, hn⟩ := (mem_powers_iff_mem_zpowers (y := τ)).2 (htop ▸ Subgroup.mem_top τ)
  refine ⟨n % orderOf σ, ho ▸ Nat.mod_lt _ (orderOf_pos σ), ?_⟩
  rw [pow_mod_orderOf]; exact hn.symm
theorem Pe_iterate_orderOf (σ : L ≃ₐ[F] L) (x : Pl L) : (PlaceEquivOfAlgEquiv σ)^[orderOf σ] x = x := by
  rw [← Pe_pow_eq_iterate, pow_orderOf_eq_one, Pe_one_apply]
end SimpleTraceFormula.CompletionExtension₄
end
end
section
open scoped NumberField Topology Classical
open IsDedekindDomain NumberField Filter Ideal
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.CompletionExtension₄
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
theorem mem_Tv' {u : Pl F} {x : Pl L} : x ∈ WeilDeligneTheory.F.PlacesOverHom (algebraMap F L) u ↔ dn x = u := by
  rw [WeilDeligneTheory.F.mem_placesOverHom, liesOver_iff_placeBelow_eq]
def dg {u : Pl F} {x : Pl L} (ι : Fv F u →+* Fv L x) : ℕ := letI := ι.toAlgebra; Module.finrank (Fv F u) (Fv L x)
theorem localDegree_pos₂ {u : Pl F} {x : Pl L} {ι : Fv F u →+* Fv L x} (h : IsExt ι) : 0 < dg ι := by
  let _ := ι.toAlgebra
  have := WeilDeligneTheory.F.Ex.fin h
  exact Module.finrank_pos
theorem dg_eq_one_iff_surjective {u : Pl F} {x : Pl L} {ι : Fv F u →+* Fv L x} (h : IsExt ι) :
    dg ι = 1 ↔ Function.Surjective ι := by
  let _ := ι.toAlgebra
  have := WeilDeligneTheory.F.Ex.fin h
  rw [dg, ← Subalgebra.bot_eq_top_iff_finrank_eq_one]
  constructor
  · intro e y
    have : y ∈ (⊥ : Subalgebra (Fv F u) (Fv L x)) := e ▸ Algebra.mem_top
    obtain ⟨a, ha⟩ := Algebra.mem_bot.1 this
    exact ⟨a, ha⟩
  · intro s; exact eq_top_iff.2 fun y _ => Algebra.mem_bot.2 (s y)
theorem sum_localDegree_eq_finrank (u : Pl F) :
    ∑ w : WeilDeligneTheory.F.PlacesOverHom (algebraMap F L) u, dg (WeilDeligneTheory.F.exT w) = Module.finrank F L := by
  refine (WeilDeligneTheory.F.finrank_sum (c := algebraMap F L) u).trans ?_
  rw [show (algebraMap F L).toAlgebra = ‹Algebra F L› from Algebra.algebra_ext _ _ fun _ => rfl]
theorem dg_exT_eq_dg {u : Pl F} {x : Pl L} {ι : Fv F u →+* Fv L x} (h : IsExt ι) (hx : x ∈ WeilDeligneTheory.F.PlacesOverHom (algebraMap F L) u) :
    dg (WeilDeligneTheory.F.exT ⟨x, hx⟩) = dg ι := by
  rw [WeilDeligneTheory.F.Ex.uniq (WeilDeligneTheory.F.isContinuousExtension_placesOverHom ⟨x, hx⟩) h]
section gal
variable [IsGalois F L]
variable (L) in
abbrev NP (u : Pl F) : ℕ := (WeilDeligneTheory.F.PlacesOverHom (algebraMap F L) u).card
theorem exists_over (u : Pl F) : ∃ x : Pl L, dn x = u := by
  have h := IsDedekindDomain.primesOver_ncard_ne_zero u.asIdeal (𝓞 L)
  rw [primesOver_eq] at h
  obtain ⟨_, x, hx, -⟩ := Set.nonempty_of_ncard_ne_zero h
  exact ⟨x, hx⟩
theorem NP_eq_finrank_or_eq_one (hp : (Module.finrank F L).Prime) (u : Pl F) :
    (NP L u = Module.finrank F L ∧ ∀ x : Pl L, dn x = u → eX F x = 1 ∧ fX F x = 1) ∨
    (NP L u = 1 ∧ ∀ x : Pl L, dn x = u → eX F x * fX F x = Module.finrank F L) := by
  obtain ⟨x₀, rfl⟩ := exists_over (L := L) u
  have h0 := fund (F := F) x₀
  rcases hp.eq_one_or_self_of_dvd _ (Dvd.intro _ h0) with h | h
  · refine .inr ⟨h, fun x hx => ?_⟩
    have := fund (F := F) x; rw [hx, h, one_mul] at this; exact this
  · refine .inl ⟨h, fun x hx => ?_⟩
    have := fund (F := F) x; rw [hx, h] at this
    have e1 : eX F x * fX F x = 1 := by
      have hp0 := hp.pos
      have : Module.finrank F L * (eX F x * fX F x) = Module.finrank F L * 1 := by rw [mul_one]; exact this
      exact Nat.eq_of_mul_eq_mul_left hp0 this
    exact ⟨Nat.eq_one_of_mul_eq_one_right e1, Nat.eq_one_of_mul_eq_one_left e1⟩
end gal
end SimpleTraceFormula.CompletionExtension₄
end
end
section
open scoped NumberField Topology Classical
open IsDedekindDomain NumberField Filter Ideal
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.CompletionExtension₄
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
theorem localDegree_eq_one_of_split {u : Pl F} (hN : NP L u = Module.finrank F L) {x : Pl L} {ι : Fv F u →+* Fv L x}
    (h : IsExt ι) : dg ι = 1 := by
  have hx : x ∈ WeilDeligneTheory.F.PlacesOverHom (algebraMap F L) u := mem_Tv'.2 (IsExt.dn_eq h)
  rw [← dg_exT_eq_dg h hx]
  by_contra hne
  have hlt : ∑ _w : WeilDeligneTheory.F.PlacesOverHom (algebraMap F L) u, 1 < ∑ w : WeilDeligneTheory.F.PlacesOverHom (algebraMap F L) u, dg (WeilDeligneTheory.F.exT w) :=
    Finset.sum_lt_sum (fun w _ => localDegree_pos₂ (WeilDeligneTheory.F.isContinuousExtension_placesOverHom w))
      ⟨⟨x, hx⟩, Finset.mem_univ _, lt_of_le_of_ne (localDegree_pos₂ (WeilDeligneTheory.F.isContinuousExtension_placesOverHom _)) (Ne.symm hne)⟩
  rw [sum_localDegree_eq_finrank, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_one] at hlt
  exact lt_irrefl _ (hN ▸ hlt)
theorem uniq_nonsplit {u : Pl F} (hN : NP L u = 1) {x x' : Pl L} (hx : dn x = u) (hx' : dn x' = u) : x = x' :=
  Finset.card_le_one.1 hN.le x (mem_Tv'.2 hx) x' (mem_Tv'.2 hx')
theorem dg_eq_finrank_of_NP_eq_one {u : Pl F} (hN : NP L u = 1) {x : Pl L} {ι : Fv F u →+* Fv L x} (h : IsExt ι) :
    dg ι = Module.finrank F L := by
  have hx : x ∈ WeilDeligneTheory.F.PlacesOverHom (algebraMap F L) u := mem_Tv'.2 (IsExt.dn_eq h)
  rw [← dg_exT_eq_dg h hx, ← sum_localDegree_eq_finrank u]
  refine (Finset.sum_eq_single (f := fun w : WeilDeligneTheory.F.PlacesOverHom (algebraMap F L) u => dg (WeilDeligneTheory.F.exT w)) ⟨x, hx⟩ ?_ ?_).symm
  · intro w _ hw
    exact absurd (Subtype.ext (uniq_nonsplit hN (mem_Tv'.1 w.2) (mem_Tv'.1 hx))) hw
  · intro h'; exact absurd (Finset.mem_univ _) h'
theorem split_iff (hp : (Module.finrank F L).Prime) (u : Pl F) : Splits L u ↔ NP L u = Module.finrank F L := by
  constructor
  · rintro ⟨x, ι, h, hs⟩
    rcases NP_eq_finrank_or_eq_one hp u with ⟨hN, -⟩ | ⟨hN, -⟩
    · exact hN
    · have := dg_eq_finrank_of_NP_eq_one hN h
      rw [(dg_eq_one_iff_surjective h).2 hs] at this; exact absurd this.symm hp.one_lt.ne'
  · intro hN
    obtain ⟨x, rfl⟩ := exists_over (L := L) u
    obtain ⟨ι, h⟩ := exists_ext (F := F) x
    exact ⟨x, ι, h, (dg_eq_one_iff_surjective h).1 (localDegree_eq_one_of_split hN h)⟩
theorem norm_unif_ext {u : Pl F} {x : Pl L} {ι : Fv F u →+* Fv L x} (h : IsExt ι) :
    ‖ι (SymplecticTransfer.unif u).val‖ = (SymplecticTransfer.qv x)⁻¹ ↔ eX F x = 1 := by
  obtain rfl := IsExt.dn_eq h
  have hq := SymplecticTransfer.one_lt_residueCard₇ (dn x : Pl F)
  rw [norm_ext h, SymplecticTransfer.norm_unif, residueCard_eq_pow_inertiaDeg₃ (F := F) x, ← inv_pow,
    pow_right_inj₀ (inv_pos.2 (by linarith)) (inv_lt_one_of_one_lt₀ hq).ne]
  constructor
  · intro e; exact Nat.eq_of_mul_eq_mul_right (zero_lt_fX x) (by rw [one_mul]; exact e)
  · intro e; rw [e, one_mul]
theorem unram_iff (u : Pl F) : Unram L u ↔ ∀ x : Pl L, dn x = u → eX F x = 1 := by
  constructor
  · rintro hu x rfl
    obtain ⟨ι, h⟩ := exists_ext (F := F) x
    exact (norm_unif_ext h).1 (hu x ι h)
  · intro H x ι h
    exact (norm_unif_ext h).2 (H x (IsExt.dn_eq h))
theorem unram_cofinite : ∀ᶠ u : Pl F in cofinite, Unram L u := by
  have hD : {x : Pl L | x.asIdeal ∣ differentIdeal (𝓞 F) (𝓞 L)}.Finite :=
    Ideal.finite_factors differentIdeal_ne_bot
  refine Filter.eventually_cofinite.2 ((hD.image dn).subset fun u hu => ?_)
  simp only [Set.mem_ofPred_eq, unram_iff, not_forall] at hu
  obtain ⟨x, rfl, he⟩ := hu
  refine ⟨x, ?_, rfl⟩
  have he2 : eX F x ≠ 0 := (eX_pos x).ne'
  have hP : x.asIdeal ^ eX F x ∣ (dn x : Pl F).asIdeal.map (algebraMap (𝓞 F) (𝓞 L)) := by
    rw [Ideal.dvd_iff_le, ← eX_eq]; exact Ideal.le_pow_ramificationIdx'
  have := pow_sub_one_dvd_differentIdeal_aux (𝓞 F) F L x.asIdeal he2 (dn x).ne_bot hP
  exact (dvd_pow_self _ (by omega)).trans this
theorem qv_eq_ite_of_unramified (hp : (Module.finrank F L).Prime) {u : Pl F} {x : Pl L} {ι : Fv F u →+* Fv L x}
    (h : IsExt ι) (hu : Unram L u) :
    SymplecticTransfer.qv x = if Splits L u then SymplecticTransfer.qv u else SymplecticTransfer.qv u ^ Module.finrank F L := by
  have e1 := (unram_iff u).1 hu x (IsExt.dn_eq h)
  obtain rfl := IsExt.dn_eq h
  rw [residueCard_eq_pow_inertiaDeg₃ (F := F) x]
  rcases NP_eq_finrank_or_eq_one hp (dn x) with ⟨hN, H⟩ | ⟨hN, H⟩
  · rw [if_pos ((split_iff hp _).2 hN), (H x rfl).2, pow_one]
  · have := H x rfl
    rw [e1, one_mul] at this
    rw [if_neg (fun hs => by rw [(split_iff hp _).1 hs] at hN; exact hp.one_lt.ne' hN), this]
end SimpleTraceFormula.CompletionExtension₄
end
end
section
open scoped NumberField Topology Classical
open IsDedekindDomain NumberField Filter Ideal
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.CompletionExtension₄
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
theorem ov_Pe_self (τ : L ≃ₐ[F] L) (x : Pl L) : WeilDeligneTheory.F.PlaceLiesOverAlong₂ τ.toRingEquiv.toRingHom (PlaceEquivOfAlgEquiv τ x) x :=
  Ideal.ext fun a => (AutomorphicRepresentationsGL.over_placeTransport τ.toRingEquiv x a).symm
theorem ex_pow {x : Pl L} (σ : L ≃ₐ[F] L) (s : Fv L x ≃+* Fv L x) (hs : WeilDeligneTheory.F.Ex σ.toRingEquiv.toRingHom s.toRingHom)
    (k : ℕ) : WeilDeligneTheory.F.Ex (σ ^ k).toRingEquiv.toRingHom (s ^ k).toRingHom := by
  induction k with
  | zero => exact ⟨continuous_id, fun _ => rfl⟩
  | succ k ih =>
    refine ⟨ih.1.comp hs.1, fun a => ?_⟩
    have h1 : (s ^ k) (algebraMap L (Fv L x) (σ a)) = algebraMap L (Fv L x) ((σ ^ k) (σ a)) := ih.2 (σ a)
    have h2 : s (algebraMap L (Fv L x) a) = algebraMap L (Fv L x) (σ a) := hs.2 a
    change (s ^ (k + 1)) (algebraMap L (Fv L x) a) = algebraMap L (Fv L x) ((σ ^ (k + 1)) a)
    rw [pow_succ, pow_succ]
    change (s ^ k) (s _) = _
    rw [h2, h1]; rfl
theorem orderOf_ext {x : Pl L} (σ : L ≃ₐ[F] L) (s : Fv L x ≃+* Fv L x)
    (hs : WeilDeligneTheory.F.Ex σ.toRingEquiv.toRingHom s.toRingHom) : orderOf s = orderOf σ := by
  have key : ∀ k, s ^ k = 1 ↔ σ ^ k = 1 := fun k => by
    have hk := ex_pow σ s hs k
    constructor
    · intro e
      refine AlgEquiv.ext fun a => (algebraMap L (Fv L x)).injective ?_
      have := hk.2 a
      rw [e] at this
      exact this.symm.trans rfl
    · intro e
      rw [e] at hk
      refine RingEquiv.ext fun y => WeilDeligneTheory.F.dense_ext hk.1 continuous_id (fun a => hk.2 a) y
  exact orderOf_eq_orderOf_iff.2 key
theorem fix_ext {u : Pl F} {x : Pl L} {ι : Fv F u →+* Fv L x} (hι : IsExt ι) (σ : L ≃ₐ[F] L)
    (s : Fv L x ≃+* Fv L x) (hs : WeilDeligneTheory.F.Ex σ.toRingEquiv.toRingHom s.toRingHom)
    (hdeg : dg ι = orderOf σ) (y : Fv L x) : s y = y ↔ y ∈ ι.range := by
  have hsι : ∀ t, s (ι t) = ι t := fun t => by
    have : s.toRingHom.comp ι = ι := WeilDeligneTheory.F.Ex.uniq ⟨hs.1.comp hι.1, fun a => by
      simp only [RingHom.comp_apply]; rw [hι.2]
      exact (hs.2 _).trans (congrArg _ (σ.commutes a))⟩ hι
    exact RingHom.congr_fun this t
  constructor
  · intro hy
    let _ := ι.toAlgebra
    have := WeilDeligneTheory.F.Ex.fin hι
    let sA : Fv L x ≃ₐ[Fv F u] Fv L x := AlgEquiv.ofRingEquiv (f := s) hsι
    have hpow : ∀ k : ℕ, ∀ z, (sA ^ k) z = (s ^ k) z := by
      intro k; induction k with
      | zero => intro z; rfl
      | succ k ih => intro z; rw [pow_succ, pow_succ, AlgEquiv.mul_apply, ih]; rfl
    have hord : orderOf sA = orderOf s := orderOf_eq_orderOf_iff.2 fun k => by
      rw [AlgEquiv.ext_iff, RingEquiv.ext_iff]; simp only [hpow]; rfl
    have hsk : ∀ k : ℕ, (s ^ k) y = y := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ]; change (s ^ k) (s y) = y; rw [hy, ih]
    have hfix : y ∈ IntermediateField.fixedField (Subgroup.zpowers sA) := by
      rw [IntermediateField.mem_fixedField_iff]
      intro g hg
      obtain ⟨k, rfl⟩ := (mem_powers_iff_mem_zpowers (y := g)).2 hg
      change (sA ^ k) y = y
      rw [hpow, hsk]
    have h1 : Module.finrank (IntermediateField.fixedField (Subgroup.zpowers sA)) (Fv L x) = orderOf σ := by
      rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, hord, orderOf_ext σ s hs]
    have h2 := Module.finrank_mul_finrank (Fv F u) (IntermediateField.fixedField (Subgroup.zpowers sA)) (Fv L x)
    have h3 : Module.finrank (Fv F u) (Fv L x) = orderOf σ := hdeg
    rw [h1, h3] at h2
    have hpos : 0 < orderOf σ := orderOf_pos σ
    have h4 : Module.finrank (Fv F u) (IntermediateField.fixedField (Subgroup.zpowers sA)) = 1 :=
      Nat.eq_of_mul_eq_mul_right hpos (by rw [one_mul]; exact h2)
    rw [IntermediateField.finrank_eq_one_iff] at h4
    rw [h4] at hfix
    obtain ⟨t, ht⟩ := IntermediateField.mem_bot.1 hfix
    exact ⟨t, ht⟩
  · rintro ⟨t, rfl⟩; exact hsι t
theorem ev_transport {y y' z : Pl L} (h : y' = y) (c : L →+* L) (f : Fv L y' →+* Fv L z) (g : Fv L y →+* Fv L z)
    (hf : WeilDeligneTheory.F.Ex c f) (hg : WeilDeligneTheory.F.Ex c g) (a : AutomorphicRepresentationsGL.FiniteAdeles₄ L) : f (AutomorphicRepresentationsGL.ev y' a) = g (AutomorphicRepresentationsGL.ev y a) := by
  subst h; rw [WeilDeligneTheory.F.Ex.uniq hf hg]
theorem localEquiv_extends (σ : L ≃+* L) (y : Pl L) : WeilDeligneTheory.F.Ex σ.toRingHom (AutomorphicRepresentationsGL.completionTransportEquiv σ y).toRingHom :=
  ⟨AutomorphicRepresentationsGL.continuous_completionTransportEquiv y, fun e => AutomorphicRepresentationsGL.completionTransportEquiv_toV y e⟩
end SimpleTraceFormula.CompletionExtension₄
end
end
section
open scoped NumberField Topology Classical WithZeroTopology
open IsDedekindDomain NumberField Filter Ideal
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.CompletionExtension₄
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
theorem norm_eq_of_v {x : Pl L} {y z : Fv L x} (h : Valued.v y = Valued.v z) : ‖y‖ = ‖z‖ := by
  by_cases hz : z = 0
  · subst hz; rw [map_zero, Valuation.zero_iff] at h; rw [h]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Valued.v z = WithZero.exp k :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hz)).symm⟩
  rw [SymplecticTransfer.norm_of_val _ hk, SymplecticTransfer.norm_of_val _ (h.trans hk)]
theorem norm_ext_self {x : Pl L} (σ : L ≃+* L) (hx : AutomorphicRepresentationsGL.Over σ x x) (s : Fv L x →+* Fv L x)
    (hs : WeilDeligneTheory.F.Ex σ.toRingHom s) (y : Fv L x) : ‖s y‖ = ‖y‖ :=
  norm_eq_of_v (WeilDeligneTheory.F.dense_ext ((WeilDeligneTheory.F.cont_val x).comp hs.1) (WeilDeligneTheory.F.cont_val x) (fun a => by
    simp only [Function.comp, hs.2, WeilDeligneTheory.F.val_alg]; exact hx.val a) y)
variable [IsGalois F L]
theorem Pe_eq_self_of_NP_eq_one {u : Pl F} (hN : NP L u = 1) (τ : L ≃ₐ[F] L) {x : Pl L} (hx : dn x = u) : PlaceEquivOfAlgEquiv τ x = x :=
  uniq_nonsplit hN ((placeBelow_placeEquivOfAlgEquiv τ x).trans hx) hx
theorem liesOver_self_of_nonsplit {u : Pl F} (hN : NP L u = 1) (τ : L ≃ₐ[F] L) {x : Pl L} (hx : dn x = u) :
    WeilDeligneTheory.F.PlaceLiesOverAlong₂ τ.toRingEquiv.toRingHom x x := by
  have := ov_Pe_self τ x; rwa [Pe_eq_self_of_NP_eq_one hN τ hx] at this
def leN (σ : L ≃ₐ[F] L) {m : ℕ} (hp : (m + 1).Prime) (hd : Module.finrank F L = m + 1) (ho : orderOf σ = m + 1)
    {u : Pl F} (hN : NP L u = 1) {x : Pl L} (hx : dn x = u) : LocalCyclicExtension u x (m + 1) where
  ι := (liesOver_iff_placeBelow_eq.2 hx).ex.choose
  s := (WeilDeligneTheory.F.PlaceLiesOverAlong₂.equiv (σ := σ.toRingEquiv) (liesOver_self_of_nonsplit hN σ hx)).choose
  nι y := by
    rw [norm_ext (liesOver_iff_placeBelow_eq.2 hx).ex.choose_spec]
    rcases NP_eq_finrank_or_eq_one (hd ▸ hp) u with ⟨h, -⟩ | ⟨-, H⟩
    · rw [hN, hd] at h; rw [← h] at hp; exact absurd hp Nat.not_prime_one
    · rw [H x hx, hd]
  ns y := by
    have hO : AutomorphicRepresentationsGL.Over σ.toRingEquiv x x := by
      have := AutomorphicRepresentationsGL.over_placeTransport σ.toRingEquiv x; rwa [show AutomorphicRepresentationsGL.plE σ.toRingEquiv x = x from Pe_eq_self_of_NP_eq_one hN σ hx] at this
    exact norm_ext_self _ hO _ (WeilDeligneTheory.F.PlaceLiesOverAlong₂.equiv (σ := σ.toRingEquiv) (liesOver_self_of_nonsplit hN σ hx)).choose_spec y
  fix y := fix_ext (liesOver_iff_placeBelow_eq.2 hx).ex.choose_spec σ _ (WeilDeligneTheory.F.PlaceLiesOverAlong₂.equiv (σ := σ.toRingEquiv) (liesOver_self_of_nonsplit hN σ hx)).choose_spec
    (by rw [dg_eq_finrank_of_NP_eq_one hN (liesOver_iff_placeBelow_eq.2 hx).ex.choose_spec, hd, ho]) y
  ord := by rw [orderOf_ext σ _ (WeilDeligneTheory.F.PlaceLiesOverAlong₂.equiv (σ := σ.toRingEquiv) (liesOver_self_of_nonsplit hN σ hx)).choose_spec, ho]
theorem isExt_nonsplitExtension (σ : L ≃ₐ[F] L) {m : ℕ} (hp : (m + 1).Prime) (hd : Module.finrank F L = m + 1)
    (ho : orderOf σ = m + 1) {u : Pl F} (hN : NP L u = 1) {x : Pl L} (hx : dn x = u) :
    IsExt (leN σ hp hd ho hN hx).ι := (liesOver_iff_placeBelow_eq.2 hx).ex.choose_spec
theorem localEquiv_eval_nonsplitExtension (σ : L ≃ₐ[F] L) {m : ℕ} (hp : (m + 1).Prime) (hd : Module.finrank F L = m + 1)
    (ho : orderOf σ = m + 1) {u : Pl F} (hN : NP L u = 1) {x : Pl L} (hx : dn x = u) (a : AutomorphicRepresentationsGL.FiniteAdeles₄ L) :
    AutomorphicRepresentationsGL.completionTransportEquiv σ.toRingEquiv x (AutomorphicRepresentationsGL.ev (AutomorphicRepresentationsGL.plE σ.toRingEquiv x) a) = (leN σ hp hd ho hN hx).s (AutomorphicRepresentationsGL.ev x a) :=
  ev_transport (Pe_eq_self_of_NP_eq_one hN σ hx) σ.toRingEquiv.toRingHom (AutomorphicRepresentationsGL.completionTransportEquiv σ.toRingEquiv x).toRingHom _
    (localEquiv_extends _ x) (WeilDeligneTheory.F.PlaceLiesOverAlong₂.equiv (σ := σ.toRingEquiv) (liesOver_self_of_nonsplit hN σ hx)).choose_spec a
end SimpleTraceFormula.CompletionExtension₄
end
end
section
open scoped NumberField Topology Classical
open IsDedekindDomain NumberField Filter Ideal
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.CompletionExtension₄
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
theorem ev_transport2 {u : Pl F} {y y' z : Pl L} (h : y' = y) (c : L ≃ₐ[F] L) (f : Fv L y' →+* Fv L z)
    (hf : WeilDeligneTheory.F.Ex c.toRingEquiv.toRingHom f) (ι₁ : Fv F u ≃+* Fv L y) (h1 : IsExt ι₁.toRingHom)
    (ι₂ : Fv F u ≃+* Fv L z) (h2 : IsExt ι₂.toRingHom) (a : AutomorphicRepresentationsGL.FiniteAdeles₄ L) :
    ι₂.symm (f (AutomorphicRepresentationsGL.ev y' a)) = ι₁.symm (AutomorphicRepresentationsGL.ev y a) := by
  subst h
  have e : f.comp ι₁.toRingHom = ι₂.toRingHom := WeilDeligneTheory.F.Ex.uniq ⟨hf.1.comp h1.1, fun b => by
    simp only [RingHom.comp_apply]; rw [h1.2]
    exact (hf.2 _).trans (congrArg _ (c.commutes b))⟩ h2
  rw [ι₂.symm_apply_eq]
  have := RingHom.congr_fun e (ι₁.symm (AutomorphicRepresentationsGL.ev y' a))
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply] at this
  exact this
variable [IsGalois F L]
def w0 (L : Type) [Field L] [NumberField L] [Algebra F L] [IsGalois F L] (u : Pl F) : Pl L :=
  (exists_over (L := L) u).choose
theorem dn_w0 (u : Pl F) : dn (w0 L u) = u := (exists_over (L := L) u).choose_spec
def wT' (σ : L ≃ₐ[F] L) (m : ℕ) (u : Pl F) (k : Fin (m + 1)) : Pl L := (PlaceEquivOfAlgEquiv σ)^[k.val] (w0 L u)
theorem dn_iter (σ : L ≃ₐ[F] L) (j : ℕ) (x : Pl L) : dn ((PlaceEquivOfAlgEquiv σ)^[j] x) = (dn x : Pl F) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', placeBelow_placeEquivOfAlgEquiv, ih]
theorem placeBelow_indexedPlaceAbove (σ : L ≃ₐ[F] L) (m : ℕ) (u : Pl F) (k : Fin (m + 1)) : dn (wT' σ m u k) = u :=
  (dn_iter σ _ _).trans (dn_w0 u)
theorem Pe_wT_eq_succ (σ : L ≃ₐ[F] L) {m : ℕ} (ho : orderOf σ = m + 1) (u : Pl F) (k : Fin (m + 1)) :
    PlaceEquivOfAlgEquiv σ (wT' σ m u k) = wT' σ m u (k + 1) := by
  have hper : Function.IsPeriodicPt (PlaceEquivOfAlgEquiv σ) (m + 1) (w0 L u) := ho ▸ Pe_iterate_orderOf σ (w0 L u)
  unfold wT'
  rw [← Function.iterate_succ_apply' (PlaceEquivOfAlgEquiv σ), ← hper.iterate_mod_apply, Fin.val_add, Fin.val_one',
    Nat.add_mod_mod]
theorem ext_w (σ : L ≃ₐ[F] L) (m : ℕ) (u : Pl F) (k : Fin (m + 1)) :
    IsExt (liesOver_iff_placeBelow_eq.2 (placeBelow_indexedPlaceAbove σ m u k)).ex.choose := (liesOver_iff_placeBelow_eq.2 (placeBelow_indexedPlaceAbove σ m u k)).ex.choose_spec
def ιT' (σ : L ≃ₐ[F] L) (m : ℕ) {u : Pl F} (hN : NP L u = Module.finrank F L) (k : Fin (m + 1)) :
    Fv F u ≃+* Fv L (wT' σ m u k) :=
  RingEquiv.ofBijective (liesOver_iff_placeBelow_eq.2 (placeBelow_indexedPlaceAbove σ m u k)).ex.choose
    ⟨RingHom.injective _, (dg_eq_one_iff_surjective (ext_w σ m u k)).1 (localDegree_eq_one_of_split hN (ext_w σ m u k))⟩
theorem ιT'_ext (σ : L ≃ₐ[F] L) (m : ℕ) {u : Pl F} (hN : NP L u = Module.finrank F L) (k : Fin (m + 1)) :
    IsExt (ιT' σ m hN k).toRingHom := ext_w σ m u k
theorem ramificationIdx_inertiaDeg_eq_one_of_split (hp : (Module.finrank F L).Prime) {u : Pl F} (hN : NP L u = Module.finrank F L) {x : Pl L}
    (hx : dn x = u) : eX F x = 1 ∧ fX F x = 1 := by
  rcases NP_eq_finrank_or_eq_one hp u with ⟨-, H⟩ | ⟨h1, -⟩
  · exact H x hx
  · rw [hN] at h1; exact absurd h1 hp.one_lt.ne'
theorem ιT'_norm (σ : L ≃ₐ[F] L) (m : ℕ) (hp : (Module.finrank F L).Prime) {u : Pl F}
    (hN : NP L u = Module.finrank F L) (k : Fin (m + 1)) (a : Fv F u) : ‖ιT' σ m hN k a‖ = ‖a‖ := by
  have e := ramificationIdx_inertiaDeg_eq_one_of_split hp hN (placeBelow_indexedPlaceAbove σ m u k)
  change ‖(liesOver_iff_placeBelow_eq.2 (placeBelow_indexedPlaceAbove σ m u k)).ex.choose a‖ = _
  rw [norm_ext (ext_w σ m u k), e.1, e.2, mul_one, pow_one]
theorem qv_wT_of_NP_eq_finrank (σ : L ≃ₐ[F] L) (m : ℕ) (hp : (Module.finrank F L).Prime) {u : Pl F}
    (hN : NP L u = Module.finrank F L) (k : Fin (m + 1)) : SymplecticTransfer.qv (wT' σ m u k) = SymplecticTransfer.qv u := by
  rw [residueCard_eq_pow_inertiaDeg₃ (F := F), placeBelow_indexedPlaceAbove, (ramificationIdx_inertiaDeg_eq_one_of_split hp hN (placeBelow_indexedPlaceAbove σ m u k)).2, pow_one]
theorem no_period (σ : L ≃ₐ[F] L) {m : ℕ} (hp : (m + 1).Prime) (hd : Module.finrank F L = m + 1)
    (ho : orderOf σ = m + 1) {u : Pl F} (hN : NP L u = Module.finrank F L) {d : ℕ} (hd0 : 0 < d) (hdl : d < m + 1)
    (h : (PlaceEquivOfAlgEquiv σ)^[d] (w0 L u) = w0 L u) : False := by
  have h1 : Function.IsPeriodicPt (PlaceEquivOfAlgEquiv σ) d (w0 L u) := h
  have h2 : Function.IsPeriodicPt (PlaceEquivOfAlgEquiv σ) (m + 1) (w0 L u) := ho ▸ Pe_iterate_orderOf σ _
  have h3 := h1.gcd h2
  rw [Nat.Coprime.gcd_eq_one (Nat.coprime_of_lt_prime hd0.ne' hdl hp).symm] at h3
  have h4 : Function.IsFixedPt (PlaceEquivOfAlgEquiv σ) (w0 L u) := h3
  have hall : ∀ x : Pl L, dn x = u → x = w0 L u := fun x hx => by
    obtain ⟨τ, hτ⟩ := exists_placeEquivOfAlgEquiv_eq x (w0 L u) (hx.trans (dn_w0 u).symm)
    obtain ⟨j, -, rfl⟩ := exists_pow σ (ho.trans hd.symm) τ
    rw [hτ, Pe_pow_eq_iterate]; exact h4.iterate j
  have : NP L u ≤ 1 := Finset.card_le_one.2 fun a ha b hb =>
    (hall a (mem_Tv'.1 ha)).trans (hall b (mem_Tv'.1 hb)).symm
  rw [hN, hd] at this; have := hp.two_le; omega
theorem indexedPlaceAbove_injective (σ : L ≃ₐ[F] L) {m : ℕ} (hp : (m + 1).Prime) (hd : Module.finrank F L = m + 1)
    (ho : orderOf σ = m + 1) {u : Pl F} (hN : NP L u = Module.finrank F L) {i j : Fin (m + 1)}
    (h : wT' σ m u i = wT' σ m u j) : i = j := by
  have key : ∀ i j : Fin (m + 1), i ≤ j → wT' σ m u i = wT' σ m u j → i = j := by
    intro i j hij h
    unfold wT' at h
    rw [show j.val = i.val + (j.val - i.val) by omega, Function.iterate_add_apply] at h
    have h' := (PlaceEquivOfAlgEquiv σ).injective.iterate i.val h
    by_contra hne
    have : i.val < j.val := lt_of_le_of_ne hij (fun e => hne (Fin.ext e))
    exact no_period σ hp hd ho hN (by omega) (by omega) h'.symm
  rcases le_total i j with hij | hij
  · exact key i j hij h
  · exact (key j i hij h.symm).symm
theorem wT_all (σ : L ≃ₐ[F] L) {m : ℕ} (hp : (m + 1).Prime) (hd : Module.finrank F L = m + 1)
    (ho : orderOf σ = m + 1) {u : Pl F} (hN : NP L u = Module.finrank F L) (x : Pl L) (hx : dn x = u) :
    ∃! k, x = wT' σ m u k := by
  obtain ⟨τ, hτ⟩ := exists_placeEquivOfAlgEquiv_eq x (w0 L u) (hx.trans (dn_w0 u).symm)
  obtain ⟨j, hj, rfl⟩ := exists_pow σ (ho.trans hd.symm) τ
  refine ⟨⟨j, hd ▸ hj⟩, by rw [hτ, Pe_pow_eq_iterate]; rfl, fun k hk => indexedPlaceAbove_injective σ hp hd ho hN (hk.symm.trans ?_)⟩
  rw [hτ, Pe_pow_eq_iterate]; rfl
theorem splitCompletionEquiv_conj (σ : L ≃ₐ[F] L) {m : ℕ} (ho : orderOf σ = m + 1) {u : Pl F} (hN : NP L u = Module.finrank F L)
    (k : Fin (m + 1)) (a : AutomorphicRepresentationsGL.FiniteAdeles₄ L) :
    (ιT' σ m hN k).symm (AutomorphicRepresentationsGL.completionTransportEquiv σ.toRingEquiv (wT' σ m u k) (AutomorphicRepresentationsGL.ev (AutomorphicRepresentationsGL.plE σ.toRingEquiv (wT' σ m u k)) a)) =
      (ιT' σ m hN (k + 1)).symm (AutomorphicRepresentationsGL.ev (wT' σ m u (k + 1)) a) :=
  ev_transport2 (Pe_wT_eq_succ σ ho u k) σ _ (localEquiv_extends _ _) (ιT' σ m hN (k + 1)) (ιT'_ext σ m hN _) (ιT' σ m hN k)
    (ιT'_ext σ m hN k) a
end SimpleTraceFormula.CompletionExtension₄
end
end
section
open scoped NumberField Topology Classical
open NumberField NumberField.InfinitePlace
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.CompletionExtension₄
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
theorem isComplex_of_isComplex_comap {w : InfinitePlace L} (h : (w.comap (algebraMap F L)).IsComplex) : w.IsComplex :=
  IsComplex.of_comap _ h
variable [IsTotallyComplex F]
variable (F) in
def dnI (w : AutomorphicRepresentationsGL.CP L) : AutomorphicRepresentationsGL.CP F := ⟨w.1.comap (algebraMap F L), IsTotallyComplex.isComplex _⟩
variable [IsGalois F L]
theorem exists_infinitePlace_comap_eq (p : AutomorphicRepresentationsGL.CP F) : ∃ w : InfinitePlace L, w.comap (algebraMap F L) = p.1 := comap_surjective p.1
variable (L) in
def chosenComplexPlaceAbove (p : AutomorphicRepresentationsGL.CP F) : AutomorphicRepresentationsGL.CP L :=
  ⟨(exists_infinitePlace_comap_eq (L := L) p).choose, isComplex_of_isComplex_comap (F := F) (by rw [(exists_infinitePlace_comap_eq (L := L) p).choose_spec]; exact p.2)⟩
theorem complexPlaceBelow_chosenComplexPlaceAbove (p : AutomorphicRepresentationsGL.CP F) : dnI F (chosenComplexPlaceAbove L p) = p :=
  Subtype.ext (exists_infinitePlace_comap_eq (L := L) p).choose_spec
abbrev cI (σ : L ≃ₐ[F] L) : AutomorphicRepresentationsGL.CP L ≃ AutomorphicRepresentationsGL.CP L := AutomorphicRepresentationsGL.cpE σ.toRingEquiv
theorem complexPlaceConj_iterate (σ : L ≃ₐ[F] L) (j : ℕ) (w : AutomorphicRepresentationsGL.CP L) :
    ((cI σ)^[j] w).1 = w.1.comap (σ ^ j).toRingEquiv.toRingHom := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    change ((cI σ)^[j] w).1.comap σ.toRingEquiv.toRingHom = _
    rw [ih, ← comap_comp]; rfl
theorem complexPlaceBelow_iterate (σ : L ≃ₐ[F] L) (j : ℕ) (w : AutomorphicRepresentationsGL.CP L) : dnI F ((cI σ)^[j] w) = dnI F w := by
  refine Subtype.ext ?_
  change ((cI σ)^[j] w).1.comap _ = w.1.comap _
  rw [complexPlaceConj_iterate, ← comap_comp]
  congr 1; exact RingHom.ext fun a => (σ ^ j).commutes a
theorem complexPlaceConj_iterate_orderOf (σ : L ≃ₐ[F] L) (w : AutomorphicRepresentationsGL.CP L) : (cI σ)^[orderOf σ] w = w :=
  Subtype.ext (by rw [complexPlaceConj_iterate, pow_orderOf_eq_one]; rfl)
theorem exists_eq_complexPlaceConj_iterate (σ : L ≃ₐ[F] L) (ho : orderOf σ = Module.finrank F L) (w w' : AutomorphicRepresentationsGL.CP L)
    (h : dnI F w = dnI F w') : ∃ j, w = (cI σ)^[j] w' := by
  obtain ⟨τ, hτ⟩ := exists_smul_eq_of_comap_eq (k := F) (w := w.1) (w' := w'.1) (congrArg Subtype.val h)
  obtain ⟨j, -, rfl⟩ := exists_pow σ ho τ
  refine ⟨j, Subtype.ext ?_⟩
  rw [complexPlaceConj_iterate, ← hτ, smul_eq_comap, ← comap_comp]
  convert (comap_id w.1).symm
  exact RingHom.ext fun a => (σ ^ j).symm_apply_apply a
theorem no_periodI (σ : L ≃ₐ[F] L) {m : ℕ} (hp : (m + 1).Prime) (ho : orderOf σ = m + 1) (w : AutomorphicRepresentationsGL.CP L) {d : ℕ}
    (hd0 : 0 < d) (hdl : d < m + 1) (h : (cI σ)^[d] w = w) : False := by
  have h1 : Function.IsPeriodicPt (cI σ) d w := h
  have h2 : Function.IsPeriodicPt (cI σ) (m + 1) w := ho ▸ complexPlaceConj_iterate_orderOf σ w
  have h3 := h1.gcd h2
  rw [Nat.Coprime.gcd_eq_one (Nat.coprime_of_lt_prime hd0.ne' hdl hp).symm] at h3
  have h4 : (cI σ w).1 = w.1 := congrArg Subtype.val (show cI σ w = w from h3)
  have hu : IsUnramified F w.1 := isUnramified_iff.2 (.inr (IsTotallyComplex.isComplex _))
  have hst := hu.stabilizer_eq_bot
  have : σ⁻¹ ∈ MulAction.stabilizer (L ≃ₐ[F] L) w.1 := by
    rw [MulAction.mem_stabilizer_iff, smul_eq_comap]; exact h4
  rw [hst, Subgroup.mem_bot, inv_eq_one] at this
  rw [this, orderOf_one] at ho; rw [← ho] at hp; exact Nat.not_prime_one hp
end SimpleTraceFormula.CompletionExtension₄
end
end
section
open scoped NumberField Topology Classical ComplexConjugate
open NumberField NumberField.InfinitePlace
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.CompletionExtension₄
def IsIdOrConj (f : ℂ →+* ℂ) : Prop := f = RingHom.id ℂ ∨ f = starRingEnd ℂ
theorem IsIdOrConj.comp {f g : ℂ →+* ℂ} (hf : IsIdOrConj f) (hg : IsIdOrConj g) : IsIdOrConj (f.comp g) := by
  rcases hf with rfl | rfl <;> rcases hg with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl
  · exact .inr rfl
  · exact .inl (RingHom.ext fun z => by simp)
theorem IsIdOrConj.invol {f : ℂ →+* ℂ} (hf : IsIdOrConj f) (z : ℂ) : f (f z) = z := by
  rcases hf with rfl | rfl <;> simp
theorem IsIdOrConj.im {f : ℂ →+* ℂ} (hf : IsIdOrConj f) {z : ℂ} (hz : z.im ≠ 0) : (f z).im ≠ 0 := by
  rcases hf with rfl | rfl <;> simpa using hz
theorem IsIdOrConj.eq {f g : ℂ →+* ℂ} (hf : IsIdOrConj f) (hg : IsIdOrConj g) {z : ℂ} (hz : z.im ≠ 0) (h : f z = g z) : f = g := by
  rcases hf with rfl | rfl <;> rcases hg with rfl | rfl
  · rfl
  · exact absurd (Complex.conj_eq_iff_im.1 h.symm) hz
  · exact absurd (Complex.conj_eq_iff_im.1 h) hz
  · rfl
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
theorem exists_nonreal (p : AutomorphicRepresentationsGL.CP F) : ∃ a : F, (AutomorphicRepresentationsGL.coE p a).im ≠ 0 := by
  by_contra H
  push Not at H
  have := isComplex_iff.1 p.2
  exact this (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun a => Complex.conj_eq_iff_im.2 (H a)))
variable [IsTotallyComplex F]
theorem exists_κ (w : AutomorphicRepresentationsGL.CP L) :
    ∃ κ : ℂ →+* ℂ, IsIdOrConj κ ∧ ∀ a : F, AutomorphicRepresentationsGL.coE w (algebraMap F L a) = κ (AutomorphicRepresentationsGL.coE (dnI F w) a) := by
  have : mk ((AutomorphicRepresentationsGL.coE w).comp (algebraMap F L)) = mk (AutomorphicRepresentationsGL.coE (dnI F w)) := by
    rw [← comap_mk, AutomorphicRepresentationsGL.coE, AutomorphicRepresentationsGL.coE, mk_embedding, mk_embedding]; rfl
  rcases mk_eq_iff.1 this with h | h
  · exact ⟨RingHom.id ℂ, .inl rfl, fun a => RingHom.congr_fun h a⟩
  · refine ⟨starRingEnd ℂ, .inr rfl, fun a => ?_⟩
    have := RingHom.congr_fun h a
    rw [ComplexEmbedding.conjugate_coe_eq] at this
    rw [← this]; simp
variable [IsGalois F L]
def indexedComplexPlaceAbove (σ : L ≃ₐ[F] L) (m : ℕ) (pk : AutomorphicRepresentationsGL.CP F × Fin (m + 1)) : AutomorphicRepresentationsGL.CP L := (cI σ)^[pk.2.val] (chosenComplexPlaceAbove L pk.1)
theorem complexPlaceBelow_indexedComplexPlaceAbove (σ : L ≃ₐ[F] L) (m : ℕ) (pk : AutomorphicRepresentationsGL.CP F × Fin (m + 1)) : dnI F (indexedComplexPlaceAbove σ m pk) = pk.1 :=
  (complexPlaceBelow_iterate σ _ _).trans (complexPlaceBelow_chosenComplexPlaceAbove _)
theorem wIf_bij (σ : L ≃ₐ[F] L) {m : ℕ} (hp : (m + 1).Prime) (hd : Module.finrank F L = m + 1)
    (ho : orderOf σ = m + 1) : Function.Bijective (indexedComplexPlaceAbove σ m) := by
  have hper : ∀ w, Function.IsPeriodicPt (cI σ) (m + 1) w := fun w => ho ▸ complexPlaceConj_iterate_orderOf σ w
  constructor
  · rintro ⟨p, i⟩ ⟨q, j⟩ h
    have hpq : p = q := (complexPlaceBelow_indexedComplexPlaceAbove σ m (p, i)).symm.trans ((congrArg (dnI F) h).trans (complexPlaceBelow_indexedComplexPlaceAbove σ m (q, j)))
    subst hpq
    have key : ∀ i j : Fin (m + 1), i ≤ j → indexedComplexPlaceAbove σ m (p, i) = indexedComplexPlaceAbove σ m (p, j) → i = j := by
      intro i j hij h
      unfold indexedComplexPlaceAbove at h
      rw [show j.val = i.val + (j.val - i.val) by omega, Function.iterate_add_apply] at h
      have h' := (cI σ).injective.iterate i.val h
      by_contra hne
      have : i.val < j.val := lt_of_le_of_ne hij (fun e => hne (Fin.ext e))
      exact no_periodI σ hp ho _ (by omega) (by omega) h'.symm
    rcases le_total i j with hij | hij
    · rw [key i j hij h]
    · rw [key j i hij h.symm]
  · intro w
    obtain ⟨j, hj⟩ := exists_eq_complexPlaceConj_iterate σ (ho.trans hd.symm) w (chosenComplexPlaceAbove L (dnI F w)) (complexPlaceBelow_chosenComplexPlaceAbove _).symm
    refine ⟨(dnI F w, ⟨j % (m + 1), Nat.mod_lt _ (by omega)⟩), ?_⟩
    show (cI σ)^[j % (m + 1)] (chosenComplexPlaceAbove L (dnI F w)) = w
    rw [(hper _).iterate_mod_apply]; exact hj.symm
theorem conj_indexedComplexPlaceAbove (σ : L ≃ₐ[F] L) {m : ℕ} (ho : orderOf σ = m + 1) (p : AutomorphicRepresentationsGL.CP F) (k : Fin (m + 1)) :
    cI σ (indexedComplexPlaceAbove σ m (p, k)) = indexedComplexPlaceAbove σ m (p, k + 1) := by
  have hper : Function.IsPeriodicPt (cI σ) (m + 1) (chosenComplexPlaceAbove L p) := ho ▸ complexPlaceConj_iterate_orderOf σ _
  unfold indexedComplexPlaceAbove
  rw [← Function.iterate_succ_apply' (cI σ), ← hper.iterate_mod_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
def κI (σ : L ≃ₐ[F] L) (m : ℕ) (pk : AutomorphicRepresentationsGL.CP F × Fin (m + 1)) : ℂ →+* ℂ := (exists_κ (F := F) (indexedComplexPlaceAbove σ m pk)).choose
theorem κI_spec (σ : L ≃ₐ[F] L) (m : ℕ) (pk : AutomorphicRepresentationsGL.CP F × Fin (m + 1)) : IsIdOrConj (κI σ m pk) ∧
    ∀ a : F, AutomorphicRepresentationsGL.coE (indexedComplexPlaceAbove σ m pk) (algebraMap F L a) = κI σ m pk (AutomorphicRepresentationsGL.coE pk.1 a) := by
  obtain ⟨h1, h2⟩ := (exists_κ (F := F) (indexedComplexPlaceAbove σ m pk)).choose_spec
  exact ⟨h1, fun a => (h2 a).trans (congrArg (fun q : AutomorphicRepresentationsGL.CP F => κI σ m pk (AutomorphicRepresentationsGL.coE q a)) (complexPlaceBelow_indexedComplexPlaceAbove σ m pk))⟩
theorem complexPlaceEmbedding_comp_conj (σ : L ≃ₐ[F] L) {m : ℕ} (ho : orderOf σ = m + 1) (p : AutomorphicRepresentationsGL.CP F) (k : Fin (m + 1)) :
    (κI σ m (p, k)).comp (AutomorphicRepresentationsGL.tau σ.toRingEquiv (indexedComplexPlaceAbove σ m (p, k))) = κI σ m (p, k + 1) := by
  obtain ⟨a0, ha0⟩ := exists_nonreal p
  have hκ := κI_spec σ m (p, k)
  have hκ' := κI_spec σ m (p, k + 1)
  have ht := AutomorphicRepresentationsGL.tau_or σ.toRingEquiv (indexedComplexPlaceAbove σ m (p, k))
  have e1 : AutomorphicRepresentationsGL.tau σ.toRingEquiv (indexedComplexPlaceAbove σ m (p, k)) (κI σ m (p, k + 1) (AutomorphicRepresentationsGL.coE p a0)) = κI σ m (p, k) (AutomorphicRepresentationsGL.coE p a0) := by
    rw [← hκ'.2, ← hκ.2, ← conj_indexedComplexPlaceAbove σ ho p k, AutomorphicRepresentationsGL.complexEmbedding_transport]
    exact congrArg _ (σ.commutes a0)
  refine (hκ.1.comp (ht.elim (fun h => .inl h) (fun h => .inr h))).eq hκ'.1 (hκ'.1.im ha0) ?_
  rw [RingHom.comp_apply, e1, hκ.1.invol, hκ'.1.invol]
end SimpleTraceFormula.CompletionExtension₄
end
end
section
open scoped NumberField Topology Classical
open IsDedekindDomain NumberField
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.CompletionExtension₄
def glE {A B : Type} [CommRing A] [CommRing B] [TopologicalSpace A] [TopologicalSpace B] (n : ℕ) (ρ : A ≃+* B)
    (h1 : Continuous ρ) (h2 : Continuous ρ.symm) : Matrix.GeneralLinearGroup (Fin n) A ≃ₜ* Matrix.GeneralLinearGroup (Fin n) B where
  toFun := Matrix.GeneralLinearGroup.map ρ.toRingHom
  invFun := Matrix.GeneralLinearGroup.map ρ.symm.toRingHom
  left_inv _ := Units.ext (Matrix.ext fun _ _ => ρ.symm_apply_apply _)
  right_inv _ := Units.ext (Matrix.ext fun _ _ => ρ.apply_symm_apply _)
  map_mul' := map_mul _
  continuous_toFun := AutomorphicRepresentationsGL.glmap_cont (f := ρ.toRingHom) h1
  continuous_invFun := AutomorphicRepresentationsGL.glmap_cont (f := ρ.symm.toRingHom) h2
theorem cont_of_norm {A B : Type} [NormedField A] [NormedField B] (ρ : A ≃+* B) (h : ∀ a, ‖ρ a‖ = ‖a‖) :
    Continuous ρ ∧ Continuous ρ.symm :=
  ⟨AddMonoidHomClass.continuous_of_bound ρ 1 fun a => by rw [h, one_mul],
   AddMonoidHomClass.continuous_of_bound ρ.symm 1 fun b => by
    rw [one_mul, ← h, RingEquiv.apply_symm_apply]⟩
theorem IsIdOrConj.cont {f : ℂ →+* ℂ} (hf : IsIdOrConj f) : Continuous f := by
  rcases hf with rfl | rfl
  exacts [continuous_id, Complex.continuous_conj]
def idOrConjEquiv {f : ℂ →+* ℂ} (hf : IsIdOrConj f) : ℂ ≃+* ℂ :=
  RingEquiv.ofRingHom f f (RingHom.ext hf.invol) (RingHom.ext hf.invol)
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
variable (L) in
def SLf (S : Finset (Pl F)) : Finset (Pl L) := S.biUnion fun u => WeilDeligneTheory.F.PlacesOverHom (algebraMap F L) u
theorem mem_SL {S : Finset (Pl F)} {x : Pl L} : x ∈ SLf L S ↔ dn x ∈ S := by
  simp only [SLf, Finset.mem_biUnion, mem_Tv']
  exact ⟨fun ⟨u, hu, e⟩ => e ▸ hu, fun h => ⟨_, h, rfl⟩⟩
variable [IsGalois F L]
def eSf (σ : L ≃ₐ[F] L) (m : ℕ) (T N : Finset (Pl F)) :
    (T × Fin (m + 1)) ⊕ N → SLf L (T ∪ N)
  | .inl tk => ⟨wT' σ m tk.1.1 tk.2, mem_SL.2 ((placeBelow_indexedPlaceAbove σ m _ _).symm ▸ Finset.mem_union_left _ tk.1.2)⟩
  | .inr u => ⟨w0 L u.1, mem_SL.2 ((dn_w0 (L := L) u.1).symm ▸ Finset.mem_union_right _ u.2)⟩
theorem eSf_bij (σ : L ≃ₐ[F] L) {m : ℕ} (hp : (m + 1).Prime) (hd : Module.finrank F L = m + 1)
    (ho : orderOf σ = m + 1) {T N : Finset (Pl F)} (hT : ∀ u ∈ T, NP L u = Module.finrank F L)
    (hN : ∀ u ∈ N, NP L u = 1) (hTN : Disjoint T N) : Function.Bijective (eSf σ m T N) := by
  constructor
  · rintro (⟨u, k⟩ | u) (⟨u', k'⟩ | u') h <;> simp only [eSf, Subtype.mk.injEq] at h
    · have hu : u = u' := Subtype.ext ((placeBelow_indexedPlaceAbove σ m _ k).symm.trans ((congrArg dn h).trans (placeBelow_indexedPlaceAbove σ m _ k')))
      subst hu
      rw [indexedPlaceAbove_injective σ hp hd ho (hT u.1 u.2) h]
    · exact absurd ((placeBelow_indexedPlaceAbove σ m _ k).symm.trans ((congrArg dn h).trans (dn_w0 (L := L) u'.1)) ▸ u.2)
        (Finset.disjoint_left.1 hTN |> fun H hx => H hx u'.2)
    · exact absurd ((placeBelow_indexedPlaceAbove σ m _ k').symm.trans ((congrArg dn h.symm).trans (dn_w0 (L := L) u.1)) ▸ u'.2)
        (Finset.disjoint_left.1 hTN |> fun H hx => H hx u.2)
    · exact congrArg Sum.inr (Subtype.ext ((dn_w0 (L := L) u.1).symm.trans ((congrArg dn h).trans (dn_w0 u'.1))))
  · rintro ⟨z, hz⟩
    rcases Finset.mem_union.1 (mem_SL.1 hz) with h | h
    · obtain ⟨k, hk, -⟩ := wT_all σ hp hd ho (hT _ h) z rfl
      exact ⟨.inl (⟨_, h⟩, k), Subtype.ext hk.symm⟩
    · exact ⟨.inr ⟨_, h⟩, Subtype.ext (uniq_nonsplit (hN _ h) (dn_w0 _) rfl)⟩
end SimpleTraceFormula.CompletionExtension₄
end
end
section
open scoped NumberField Topology Classical
open IsDedekindDomain NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.CompletionExtension₄
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
def eFf (hS : Soft F n) (T N : Finset (Pl F)) (hTN : Disjoint T N) :
    AutomorphicRepresentationsGL.GA F (Fin n) ≃ₜ* (G0 n T × ∀ u : N, GLv (Fin n) u.1) × FiniteAdelicGLAwayFrom₂ n (T ∪ N) where
  toFun g := (((g.1, fun u : T => cp u.1 g.2), fun u : N => cp u.1 g.2), ((hS.spl (T ∪ N)).choose g.2).1)
  invFun y := (y.1.1.1, (hS.spl (T ∪ N)).choose.symm (y.2, fun v => if h : v.1 ∈ T then y.1.1.2 ⟨v.1, h⟩
    else y.1.2 ⟨v.1, (Finset.mem_union.1 v.2).resolve_left h⟩))
  left_inv g := by
    refine Prod.ext rfl ?_
    have hs := (hS.spl (T ∪ N)).choose_spec g.2
    change (hS.spl (T ∪ N)).choose.symm _ = g.2
    rw [(ContinuousMulEquiv.symm_apply_eq _).2]
    refine Prod.ext rfl (funext fun v => ?_)
    dsimp only
    split_ifs <;> exact (hs.1 v).symm
  right_inv y := by
    have hs := (hS.spl (T ∪ N)).choose_spec
    set z := (hS.spl (T ∪ N)).choose.symm (y.2, fun v => if h : v.1 ∈ T then y.1.1.2 ⟨v.1, h⟩
      else y.1.2 ⟨v.1, (Finset.mem_union.1 v.2).resolve_left h⟩) with hz
    have ez := (hS.spl (T ∪ N)).choose.apply_symm_apply (y.2, fun v => if h : v.1 ∈ T then y.1.1.2 ⟨v.1, h⟩
      else y.1.2 ⟨v.1, (Finset.mem_union.1 v.2).resolve_left h⟩)
    rw [← hz] at ez
    refine Prod.ext (Prod.ext (Prod.ext rfl (funext fun u => ?_)) (funext fun u => ?_)) ?_
    · change cp u.1 z = _
      rw [← (hs z).1 ⟨u.1, Finset.mem_union_left _ u.2⟩, ez]; exact dif_pos u.2
    · change cp u.1 z = _
      rw [← (hs z).1 ⟨u.1, Finset.mem_union_right _ u.2⟩, ez]
      exact dif_neg (Finset.disjoint_right.1 hTN u.2)
    · change ((hS.spl (T ∪ N)).choose z).1 = _
      rw [ez]
  map_mul' g h := by
    refine Prod.ext (Prod.ext (Prod.ext rfl (funext fun u => ?_)) (funext fun u => ?_)) ?_
    · exact map_mul (cp u.1) g.2 h.2
    · exact map_mul (cp u.1) g.2 h.2
    · exact congrArg Prod.fst (map_mul (hS.spl (T ∪ N)).choose g.2 h.2)
  continuous_toFun := ((continuous_fst.prodMk (continuous_pi fun u => (hS.continuousLocalComponent u.1).comp continuous_snd)).prodMk
    (continuous_pi fun u => (hS.continuousLocalComponent u.1).comp continuous_snd)).prodMk
    (continuous_fst.comp ((hS.spl (T ∪ N)).choose.continuous.comp continuous_snd))
  continuous_invFun := continuous_fst.fst.fst.prodMk ((hS.spl (T ∪ N)).choose.symm.continuous.comp
    (continuous_snd.prodMk (continuous_pi fun v => by
      split_ifs
      · exact (continuous_apply _).comp continuous_fst.fst.snd
      · exact (continuous_apply _).comp continuous_fst.snd)))
theorem eFf_apply (hS : Soft F n) (T N : Finset (Pl F)) (hTN : Disjoint T N) (g : AutomorphicRepresentationsGL.GA F (Fin n)) :
    eFf hS T N hTN g = (((g.1, fun u : T => cp u.1 g.2), fun u : N => cp u.1 g.2),
      ((hS.spl (T ∪ N)).choose g.2).1) := rfl
theorem eFf_S (hS : Soft F n) (T N : Finset (Pl F)) (hTN : Disjoint T N) (g : AutomorphicRepresentationsGL.GA F (Fin n)) (u : Pl F)
    (hu : u ∉ T ∪ N) : cp u (eFf hS T N hTN g).2.1 = cp u g.2 :=
  ((hS.spl (T ∪ N)).choose_spec g.2).2 u hu
end SimpleTraceFormula.CompletionExtension₄
end
end
section
open scoped NumberField Topology Classical
open IsDedekindDomain NumberField NumberField.InfinitePlace
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.CompletionExtension₄
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
structure Dat (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L] where
  σ : L ≃ₐ[F] L
  m : ℕ
  T : Finset (Pl F)
  N : Finset (Pl F)
  hp : (m + 1).Prime
  hd : Module.finrank F L = m + 1
  ho : orderOf σ = m + 1
  hT : ∀ u ∈ T, NP L u = Module.finrank F L
  hN : ∀ u ∈ N, NP L u = 1
  hTN : Disjoint T N
namespace Dat
variable (D : Dat F L)
theorem hp' (D : Dat F L) : (Module.finrank F L).Prime := D.hd ▸ D.hp
abbrev SL : Finset (Pl L) := SLf L (D.T ∪ D.N)
def eS : (D.T × Fin (D.m + 1)) ⊕ D.N ≃ D.SL := Equiv.ofBijective _ (eSf_bij D.σ D.hp D.hd D.ho D.hT D.hN D.hTN)
abbrev wT (u : D.T) (k : Fin (D.m + 1)) : Pl L := wT' D.σ D.m u.1 k
abbrev w (u : D.N) : Pl L := w0 L u.1
def ιT (u : D.T) (k : Fin (D.m + 1)) : Fv F u.1 ≃+* Fv L (D.wT u k) := ιT' D.σ D.m (D.hT u.1 u.2) k
theorem ιT_norm (u : D.T) (k : Fin (D.m + 1)) (a : Fv F u.1) : ‖D.ιT u k a‖ = ‖a‖ :=
  ιT'_norm D.σ D.m D.hp' _ k a
def splitPlaceGLEquiv₂ (n : ℕ) (u : D.T) (k : Fin (D.m + 1)) : GLv (Fin n) u.1 ≃ₜ* GLv (Fin n) (D.wT u k) :=
  glE n (D.ιT u k) (cont_of_norm _ (D.ιT_norm u k)).1 (cont_of_norm _ (D.ιT_norm u k)).2
variable [IsTotallyComplex F]
def wI : AutomorphicRepresentationsGL.CP F × Fin (D.m + 1) ≃ AutomorphicRepresentationsGL.CP L := Equiv.ofBijective _ (wIf_bij D.σ D.hp D.hd D.ho)
abbrev κ (pk : AutomorphicRepresentationsGL.CP F × Fin (D.m + 1)) : ℂ →+* ℂ := κI D.σ D.m pk
theorem kappa_idOrConj (pk : AutomorphicRepresentationsGL.CP F × Fin (D.m + 1)) : IsIdOrConj (D.κ pk) := (κI_spec D.σ D.m pk).1
def jK (n : ℕ) (pk : AutomorphicRepresentationsGL.CP F × Fin (D.m + 1)) : Matrix.GeneralLinearGroup (Fin n) ℂ ≃ₜ* Matrix.GeneralLinearGroup (Fin n) ℂ :=
  glE n (idOrConjEquiv (D.kappa_idOrConj pk)) (D.kappa_idOrConj pk).cont (D.kappa_idOrConj pk).cont
theorem jK_involutive (n : ℕ) (pk : AutomorphicRepresentationsGL.CP F × Fin (D.m + 1)) (g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    D.jK n pk (D.jK n pk g) = g :=
  Units.ext (Matrix.ext fun _ _ => (D.kappa_idOrConj pk).invol _)
theorem isEmpty_realPlace_base (_D : Dat F L) : IsEmpty (AutomorphicRepresentationsGL.RP F) :=
  ⟨fun w => not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
theorem isEmpty_realPlace_extension (_D : Dat F L) : IsEmpty (AutomorphicRepresentationsGL.RP L) :=
  ⟨fun w => not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex (w.1.comap (algebraMap F L))) (w.2.comap _)⟩
end Dat
end SimpleTraceFormula.CompletionExtension₄
end
end
section
open scoped NumberField Topology Classical
open IsDedekindDomain NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.CompletionExtension₄
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
  [IsTotallyComplex F]
namespace Dat
variable (D : Dat F L) {n : ℕ} (hS : Soft L n)
abbrev Tgt (n : ℕ) : Type := ((Fin (D.m + 1) → G0 n D.T) × ∀ u : D.N, GLv (Fin n) (D.w u)) × FiniteAdelicGLAwayFrom₂ n D.SL
def adelicToLocalComponents (x : AutomorphicRepresentationsGL.GA L (Fin n)) : D.Tgt n :=
  ((fun k => ((fun _ => 1, fun p => D.jK n (p, k) (x.1.2 (D.wI (p, k)))),
    fun u => (D.splitPlaceGLEquiv₂ n u k).symm (cp (D.wT u k) x.2)), fun u => cp (D.w u) x.2), ((hS.spl D.SL).choose x.2).1)
def Φ (y : D.Tgt n) : ∀ v : D.SL, GLv (Fin n) v.1 :=
  Homeomorph.piCongrLeft (Y := fun v : D.SL => GLv (Fin n) v.1) D.eS
    ((Homeomorph.sumPiEquivProdPi _ _ (fun i => GLv (Fin n) (D.eS i).1)).symm
      (fun tk => D.splitPlaceGLEquiv₂ n tk.1 tk.2 ((y.1.1 tk.2).2 tk.1), fun u => y.1.2 u))
theorem Φ_inl (y : D.Tgt n) (tk : D.T × Fin (D.m + 1)) :
    D.Φ y (D.eS (.inl tk)) = D.splitPlaceGLEquiv₂ n tk.1 tk.2 ((y.1.1 tk.2).2 tk.1) := by
  unfold Φ; rw [Homeomorph.piCongrLeft_apply_apply]; rfl
theorem Φ_inr (y : D.Tgt n) (u : D.N) : D.Φ y (D.eS (.inr u)) = y.1.2 u := by
  unfold Φ; rw [Homeomorph.piCongrLeft_apply_apply]; rfl
theorem Φ_cont : Continuous (D.Φ (n := n)) :=
  (Homeomorph.piCongrLeft _).continuous.comp ((Homeomorph.sumPiEquivProdPi _ _ _).symm.continuous.comp
    ((continuous_pi fun tk => (D.splitPlaceGLEquiv₂ n tk.1 tk.2).continuous.comp ((continuous_apply tk.1).comp
      ((continuous_apply tk.2).comp continuous_fst.fst).snd)).prodMk
      (continuous_pi fun u => (continuous_apply u).comp continuous_fst.snd)))
def eLinv (y : D.Tgt n) : AutomorphicRepresentationsGL.GA L (Fin n) :=
  ((fun _ => 1, fun w => D.jK n (D.wI.symm w) ((y.1.1 (D.wI.symm w).2).1.2 (D.wI.symm w).1)),
    (hS.spl D.SL).choose.symm (y.2, D.Φ y))
theorem adelicToLocalComponents_leftInverse (x : AutomorphicRepresentationsGL.GA L (Fin n)) : D.eLinv hS (D.adelicToLocalComponents hS x) = x := by
  have := D.isEmpty_realPlace_extension
  refine Prod.ext (Prod.ext (funext fun r => (IsEmpty.false r).elim) (funext fun w => ?_)) ?_
  · change D.jK n (D.wI.symm w) (D.jK n (D.wI.symm w) (x.1.2 (D.wI (D.wI.symm w)))) = x.1.2 w
    rw [D.jK_involutive, Equiv.apply_symm_apply]
  · change (hS.spl D.SL).choose.symm (((hS.spl D.SL).choose x.2).1, D.Φ (D.adelicToLocalComponents hS x)) = x.2
    rw [ContinuousMulEquiv.symm_apply_eq]
    refine Prod.ext rfl (funext fun v => ?_)
    have hs := ((hS.spl D.SL).choose_spec x.2).1
    obtain ⟨i, rfl⟩ := D.eS.surjective v
    rcases i with tk | u
    · change D.Φ (D.adelicToLocalComponents hS x) (D.eS (.inl tk)) = _
      rw [Φ_inl]
      change D.splitPlaceGLEquiv₂ n _ _ ((D.splitPlaceGLEquiv₂ n _ _).symm _) = _
      rw [ContinuousMulEquiv.apply_symm_apply]; exact (hs (D.eS (.inl tk))).symm
    · change D.Φ (D.adelicToLocalComponents hS x) (D.eS (.inr u)) = _
      rw [Φ_inr]; exact (hs (D.eS (.inr u))).symm
theorem adelicToLocalComponents_rightInverse (y : D.Tgt n) : D.adelicToLocalComponents hS (D.eLinv hS y) = y := by
  have := D.isEmpty_realPlace_base
  unfold eLinv
  have ez := ContinuousMulEquiv.apply_symm_apply (hS.spl D.SL).choose (y.2, D.Φ y)
  have hs := ((hS.spl D.SL).choose_spec ((hS.spl D.SL).choose.symm (y.2, D.Φ y))).1
  generalize (hS.spl D.SL).choose.symm (y.2, D.Φ y) = z at ez hs ⊢
  refine Prod.ext (Prod.ext (funext fun k => Prod.ext (Prod.ext (funext fun r => (IsEmpty.false r).elim)
    (funext fun p => ?_)) (funext fun u => ?_)) (funext fun u => ?_)) ?_
  · change D.jK n (p, k) (D.jK n (D.wI.symm (D.wI (p, k))) ((y.1.1 (D.wI.symm (D.wI (p, k))).2).1.2
      (D.wI.symm (D.wI (p, k))).1)) = (y.1.1 k).1.2 p
    rw [Equiv.symm_apply_apply, D.jK_involutive]
  · change (D.splitPlaceGLEquiv₂ n u k).symm (cp (D.wT u k) z) = (y.1.1 k).2 u
    have h1 : cp (D.wT u k) z = D.Φ y (D.eS (.inl (u, k))) := (hs (D.eS (.inl (u, k)))).symm.trans (by rw [ez])
    rw [h1, Φ_inl, ContinuousMulEquiv.symm_apply_apply]
  · change cp (D.w u) z = y.1.2 u
    have h1 : cp (D.w u) z = D.Φ y (D.eS (.inr u)) := (hs (D.eS (.inr u))).symm.trans (by rw [ez])
    rw [h1, Φ_inr]
  · change ((hS.spl D.SL).choose z).1 = y.2
    rw [ez]
def eL : AutomorphicRepresentationsGL.GA L (Fin n) ≃ₜ* D.Tgt n where
  toFun := D.adelicToLocalComponents hS
  invFun := D.eLinv hS
  left_inv := D.adelicToLocalComponents_leftInverse hS
  right_inv := D.adelicToLocalComponents_rightInverse hS
  map_mul' a b := by
    refine Prod.ext (Prod.ext (funext fun k => Prod.ext (Prod.ext (funext fun _ => (mul_one 1).symm)
      (funext fun p => map_mul (D.jK n (p, k)) _ _)) (funext fun u => ?_)) (funext fun u => map_mul (cp (D.w u)) _ _))
      (congrArg Prod.fst (map_mul (hS.spl D.SL).choose a.2 b.2))
    change (D.splitPlaceGLEquiv₂ n u k).symm (cp (D.wT u k) (a.2 * b.2)) = _
    rw [map_mul, map_mul]; rfl
  continuous_toFun := ((continuous_pi fun k => (continuous_const.prodMk (continuous_pi fun p =>
    (D.jK n (p, k)).continuous.comp ((continuous_apply _).comp continuous_fst.snd))).prodMk
    (continuous_pi fun u => (D.splitPlaceGLEquiv₂ n u k).symm.continuous.comp ((hS.continuousLocalComponent _).comp continuous_snd))).prodMk
    (continuous_pi fun u => (hS.continuousLocalComponent _).comp continuous_snd)).prodMk
    (continuous_fst.comp ((hS.spl D.SL).choose.continuous.comp continuous_snd))
  continuous_invFun := (continuous_const.prodMk (continuous_pi fun w => (D.jK n (D.wI.symm w)).continuous.comp
    ((continuous_apply (D.wI.symm w).1).comp ((continuous_apply (D.wI.symm w).2).comp continuous_fst.fst).fst.snd))).prodMk
    ((hS.spl D.SL).choose.symm.continuous.comp (continuous_snd.prodMk D.Φ_cont))
theorem decomposition_eq_adelicToLocalComponents (x : AutomorphicRepresentationsGL.GA L (Fin n)) : D.eL hS x = D.adelicToLocalComponents hS x := rfl
end Dat
end SimpleTraceFormula.CompletionExtension₄
end
end
section
open scoped NumberField Topology Classical
open IsDedekindDomain NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.CompletionExtension₄
theorem mem_trivialAt_iff_component_eq_one {K : Type} [Field K] [NumberField K] {n : ℕ} {S : Finset (Pl K)} {g : GF K n} :
    g ∈ FiniteAdelicGLAwayFrom₂ n S ↔ ∀ v ∈ S, cp v g = 1 := by
  simp [FiniteAdelicGLAwayFrom₂, Subgroup.mem_iInf, MonoidHom.mem_ker]
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
theorem cp_map_afH {n : ℕ} (ρ : L ≃+* L) (y : Pl L) (g : GF L n) :
    cp y (Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.afH ρ) g) =
      Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.completionTransportEquiv ρ y).toRingHom (cp (AutomorphicRepresentationsGL.plE ρ y) g) := Units.ext (Matrix.ext fun _ _ => rfl)
theorem galois_map_mem_trivialAt {n : ℕ} (τ : L ≃ₐ[F] L) (S : Finset (Pl F)) (g : FiniteAdelicGLAwayFrom₂ n (SLf L S)) :
    Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.afH τ.toRingEquiv) g.1 ∈ FiniteAdelicGLAwayFrom₂ n (SLf L S) := by
  refine mem_trivialAt_iff_component_eq_one.2 fun y hy => ?_
  rw [cp_map_afH, mem_trivialAt_iff_component_eq_one.1 g.2 _ (mem_SL.2 ((placeBelow_placeEquivOfAlgEquiv τ y).symm ▸ mem_SL.1 hy)), map_one]
theorem inv_toRingEquiv (τ : L ≃ₐ[F] L) : (τ⁻¹).toRingEquiv = τ.toRingEquiv.symm := RingEquiv.ext fun _ => rfl
def θSf (n : ℕ) (σ : L ≃ₐ[F] L) (S : Finset (Pl F)) : FiniteAdelicGLAwayFrom₂ n (SLf L S) ≃ₜ* FiniteAdelicGLAwayFrom₂ n (SLf L S) where
  toFun g := ⟨_, galois_map_mem_trivialAt σ S g⟩
  invFun g := ⟨_, galois_map_mem_trivialAt σ⁻¹ S g⟩
  left_inv g := Subtype.ext (Units.ext (Matrix.ext fun _ _ => by
    change AutomorphicRepresentationsGL.afH (σ⁻¹).toRingEquiv (AutomorphicRepresentationsGL.afH σ.toRingEquiv _) = _
    rw [inv_toRingEquiv]; exact AutomorphicRepresentationsGL.finiteAdeleTransport_symm_apply _))
  right_inv g := Subtype.ext (Units.ext (Matrix.ext fun _ _ => by
    change AutomorphicRepresentationsGL.afH σ.toRingEquiv (AutomorphicRepresentationsGL.afH (σ⁻¹).toRingEquiv _) = _
    rw [inv_toRingEquiv]; exact AutomorphicRepresentationsGL.finiteAdeleTransport_symm_apply (σ := σ.toRingEquiv.symm) _))
  map_mul' a b := Subtype.ext (map_mul _ _ _)
  continuous_toFun := ((AutomorphicRepresentationsGL.glmap_cont AutomorphicRepresentationsGL.continuous_finiteAdeleTransport).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((AutomorphicRepresentationsGL.glmap_cont AutomorphicRepresentationsGL.continuous_finiteAdeleTransport).comp continuous_subtype_val).subtype_mk _
theorem θSf_spec (n : ℕ) (σ : L ≃ₐ[F] L) (S : Finset (Pl F)) (g : FiniteAdelicGLAwayFrom₂ n (SLf L S)) :
    ((1, (θSf n σ S g).1) : AutomorphicRepresentationsGL.GA L (Fin n)) = AutomorphicRepresentationsGL.cjE σ.toRingEquiv (1, g.1) :=
  (AutomorphicRepresentationsGL.adelicTransport_finite σ.toRingEquiv g.1).symm
end SimpleTraceFormula.CompletionExtension₄
end
end
section
open scoped NumberField Topology Classical
open IsDedekindDomain NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.CompletionExtension₄
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
theorem map_integralGLSubgroup {u : Pl F} {y : Pl L} {ι : Fv F u →+* Fv L y} (h : IsExt ι) {n : ℕ} {g : GLv (Fin n) u}
    (hg : g ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n)) : Matrix.GeneralLinearGroup.map ι g ∈ SymplecticTransfer.IntegralGLSubgroup y (Fin n) := by
  have hn : ∀ a : Fv F u, ‖a‖ ≤ 1 → ‖ι a‖ ≤ 1 := fun a ha => by
    rw [norm_ext h]; exact pow_le_one₀ (norm_nonneg _) ha
  refine (Subgroup.closure_le (K := (SymplecticTransfer.IntegralGLSubgroup y (Fin n)).comap (Matrix.GeneralLinearGroup.map ι))).2 ?_ hg
  rintro g ⟨h1, h2⟩
  refine Subgroup.subset_closure ⟨fun i j => hn _ (h1 i j), fun i j => ?_⟩
  rw [← map_inv]; exact hn _ (h2 i j)
def ιy (y : Pl L) : Fv F (dn y) →+* Fv L y := (exists_ext (F := F) y).choose
theorem ιy_ext (y : Pl L) : IsExt (ιy (F := F) y) := (exists_ext (F := F) y).choose_spec
variable {n : ℕ}
theorem glue_ae (hSF : Soft F n) (S : Finset (Pl F)) (g : FiniteAdelicGLAwayFrom₂ n S) : ∀ᶠ y : Pl L in cofinite,
    Matrix.GeneralLinearGroup.map (ιy y) (cp (dn y) g.1) ∈ SymplecticTransfer.IntegralGLSubgroup y (Fin n) := by
  have h := hSF.ae g.1
  rw [Filter.eventually_cofinite] at h ⊢
  refine (h.preimage' (f := dn) fun b _ => (WeilDeligneTheory.F.PlacesOverHom (algebraMap F L) b).finite_toSet.subset
    fun y hy => mem_Tv'.2 hy).subset fun y hy => ?_
  exact fun h' => hy (map_integralGLSubgroup (ιy_ext y) h')
def jSv (hSF : Soft F n) (hSL : Soft L n) (S : Finset (Pl F)) (g : FiniteAdelicGLAwayFrom₂ n S) : GF L n := (hSL.glue _ (glue_ae hSF S g)).choose
theorem cp_jSv_eq_map (hSF : Soft F n) (hSL : Soft L n) (S : Finset (Pl F)) (g : FiniteAdelicGLAwayFrom₂ n S) (y : Pl L) :
    cp y (jSv hSF hSL S g) = Matrix.GeneralLinearGroup.map (ιy y) (cp (dn y) g.1) :=
  (hSL.glue _ (glue_ae hSF S g)).choose_spec y
theorem jSv_mem (hSF : Soft F n) (hSL : Soft L n) (S : Finset (Pl F)) (g : FiniteAdelicGLAwayFrom₂ n S) : jSv hSF hSL S g ∈ FiniteAdelicGLAwayFrom₂ n (SLf L S) :=
  mem_trivialAt_iff_component_eq_one.2 fun y hy => by rw [cp_jSv_eq_map, mem_trivialAt_iff_component_eq_one.1 g.2 _ (mem_SL.1 hy), map_one]
def baseChangeHomAwayFrom (hSF : Soft F n) (hSL : Soft L n) (S : Finset (Pl F)) : FiniteAdelicGLAwayFrom₂ n S →* FiniteAdelicGLAwayFrom₂ n (SLf L S) :=
  MonoidHom.mk' (fun g => ⟨jSv hSF hSL S g, jSv_mem hSF hSL S g⟩) fun a b => Subtype.ext (hSL.ext _ _ fun y => by
    change cp y (jSv hSF hSL S (a * b)) = cp y (jSv hSF hSL S a * jSv hSF hSL S b)
    rw [map_mul, cp_jSv_eq_map, cp_jSv_eq_map, cp_jSv_eq_map, Subgroup.coe_mul, map_mul, map_mul])
theorem jSf_spec (hSF : Soft F n) (hSL : Soft L n) (S : Finset (Pl F)) (g : FiniteAdelicGLAwayFrom₂ n S) (u : Pl F) (y : Pl L) (ι : Fv F u →+* Fv L y) (h : IsExt ι) :
    cp y (baseChangeHomAwayFrom hSF hSL S g).1 = Matrix.GeneralLinearGroup.map ι (cp u g.1) := by
  obtain rfl := IsExt.dn_eq h
  rw [show ι = ιy y from WeilDeligneTheory.F.Ex.uniq h (ιy_ext y)]; exact cp_jSv_eq_map hSF hSL S g y
end SimpleTraceFormula.CompletionExtension₄
end
end
section
open scoped NumberField Topology Classical
open IsDedekindDomain NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.CompletionExtension₄
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
  [IsTotallyComplex F]
namespace Dat
variable (D : Dat F L) {n : ℕ}
def le (u : D.N) : LocalCyclicExtension u.1 (D.w u) (D.m + 1) := leN D.σ D.hp D.hd D.ho (D.hN u.1 u.2) (dn_w0 u.1)
theorem decomposition_galois_conj (hSL : Soft L n) (x : AutomorphicRepresentationsGL.GA L (Fin n)) :
    D.eL hSL (AutomorphicRepresentationsGL.cjE D.σ.toRingEquiv x) = ((fun k => (D.eL hSL x).1.1 (k + 1),
      fun u => (D.le u).θ n ((D.eL hSL x).1.2 u)), θSf n D.σ (D.T ∪ D.N) (D.eL hSL x).2) := by
  have := D.isEmpty_realPlace_base
  refine Prod.ext (Prod.ext (funext fun k => Prod.ext (Prod.ext (funext fun r => (IsEmpty.false r).elim)
    (funext fun p => ?_)) (funext fun u => ?_)) (funext fun u => ?_)) ?_
  · have e1 : AutomorphicRepresentationsGL.cpE D.σ.toRingEquiv (D.wI (p, k)) = D.wI (p, k + 1) := conj_indexedComplexPlaceAbove D.σ D.ho p k
    change D.jK n (p, k) (Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.tau D.σ.toRingEquiv (D.wI (p, k)))
      (x.1.2 (AutomorphicRepresentationsGL.cpE D.σ.toRingEquiv (D.wI (p, k))))) = D.jK n (p, k + 1) (x.1.2 (D.wI (p, k + 1)))
    rw [e1]
    exact Units.ext (Matrix.ext fun i j => RingHom.congr_fun (complexPlaceEmbedding_comp_conj D.σ D.ho p k) _)
  · exact Units.ext (Matrix.ext fun i j => splitCompletionEquiv_conj D.σ D.ho (D.hT u.1 u.2) k (x.2.val i j))
  · exact Units.ext (Matrix.ext fun i j => localEquiv_eval_nonsplitExtension D.σ D.hp D.hd D.ho (D.hN u.1 u.2) (dn_w0 u.1) (x.2.val i j))
  · refine Subtype.ext (hSL.ext _ _ fun y => ?_)
    change cp y ((hSL.spl D.SL).choose (Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.afH D.σ.toRingEquiv) x.2)).1.1 =
      cp y (Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.afH D.σ.toRingEquiv) ((hSL.spl D.SL).choose x.2).1.1)
    by_cases hy : y ∈ D.SL
    · rw [mem_trivialAt_iff_component_eq_one.1 ((hSL.spl D.SL).choose _).1.2 y hy]
      exact (mem_trivialAt_iff_component_eq_one.1 (θSf n D.σ (D.T ∪ D.N) ((hSL.spl D.SL).choose x.2).1).2 y hy).symm
    · have hy' : AutomorphicRepresentationsGL.plE D.σ.toRingEquiv y ∉ D.SL := fun h => hy (mem_SL.2 ((placeBelow_placeEquivOfAlgEquiv D.σ y) ▸ mem_SL.1 h))
      rw [((hSL.spl D.SL).choose_spec _).2 y hy, cp_map_afH, cp_map_afH, ((hSL.spl D.SL).choose_spec _).2 _ hy']
end Dat
end SimpleTraceFormula.CompletionExtension₄
end
end
section
open scoped NumberField Topology Classical
open IsDedekindDomain NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.CompletionExtension₄
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
  [IsTotallyComplex F]
namespace Dat
variable (D : Dat F L) {n : ℕ}
theorem decomposition_rational (hSF : Soft F n) (hSL : Soft L n) (γ : Matrix.GeneralLinearGroup (Fin n) F) :
    D.eL hSL (AutomorphicRepresentationsGL.rationalToAdelicGL₄ L _ (Matrix.GeneralLinearGroup.map (algebraMap F L) γ)) =
      ((fun _ => (eFf hSF D.T D.N D.hTN (AutomorphicRepresentationsGL.rationalToAdelicGL₄ F _ γ)).1.1,
        fun u => (D.le u).j n ((eFf hSF D.T D.N D.hTN (AutomorphicRepresentationsGL.rationalToAdelicGL₄ F _ γ)).1.2 u)),
        baseChangeHomAwayFrom hSF hSL (D.T ∪ D.N) (eFf hSF D.T D.N D.hTN (AutomorphicRepresentationsGL.rationalToAdelicGL₄ F _ γ)).2) := by
  have := D.isEmpty_realPlace_base
  refine Prod.ext (Prod.ext (funext fun k => Prod.ext (Prod.ext (funext fun r => (IsEmpty.false r).elim)
    (funext fun p => ?_)) (funext fun u => ?_)) (funext fun u => ?_)) ?_
  · refine Units.ext (Matrix.ext fun i j => ?_)
    exact (congrArg (κI D.σ D.m (p, k)) ((κI_spec D.σ D.m (p, k)).2 (γ.val i j))).trans
      ((κI_spec D.σ D.m (p, k)).1.invol _)
  · refine Units.ext (Matrix.ext fun i j => ?_)
    exact (RingEquiv.symm_apply_eq _).2 ((ιT'_ext D.σ D.m (D.hT u.1 u.2) k).2 (γ.val i j)).symm
  · refine Units.ext (Matrix.ext fun i j => ?_)
    exact ((isExt_nonsplitExtension D.σ D.hp D.hd D.ho (D.hN u.1 u.2) (dn_w0 u.1)).2 (γ.val i j)).symm
  · refine Subtype.ext (hSL.ext _ _ fun y => ?_)
    change cp y ((hSL.spl D.SL).choose (AutomorphicRepresentationsGL.rationalToAdelicGL₄ L _ (Matrix.GeneralLinearGroup.map (algebraMap F L) γ)).2).1.1 =
      cp y (baseChangeHomAwayFrom hSF hSL (D.T ∪ D.N) ((hSF.spl (D.T ∪ D.N)).choose (AutomorphicRepresentationsGL.rationalToAdelicGL₄ F _ γ).2).1).1
    by_cases hy : y ∈ D.SL
    · rw [mem_trivialAt_iff_component_eq_one.1 ((hSL.spl D.SL).choose _).1.2 y hy]
      exact (mem_trivialAt_iff_component_eq_one.1 (baseChangeHomAwayFrom hSF hSL (D.T ∪ D.N) _).2 y hy).symm
    · rw [((hSL.spl D.SL).choose_spec _).2 y hy, jSf_spec hSF hSL _ _ (dn y) y (ιy y) (ιy_ext y), ((hSF.spl (D.T ∪ D.N)).choose_spec _).2 _
        (fun h => hy (mem_SL.2 h))]
      exact Units.ext (Matrix.ext fun i j => ((ιy_ext y).2 (γ.val i j)).symm)
theorem generalLinearGroup_map_scalar_of_im_eq_zero {f : ℂ →+* ℂ} (hf : IsIdOrConj f) (z : ℂˣ) (hz : (z : ℂ).im = 0) :
    Matrix.GeneralLinearGroup.map f (Matrix.GeneralLinearGroup.scalar (Fin n) z) =
      Matrix.GeneralLinearGroup.scalar (Fin n) z := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rcases hf with rfl | rfl
  · rfl
  · change starRingEnd ℂ ((Matrix.scalar (Fin n) (z : ℂ)) i j) = (Matrix.scalar (Fin n) (z : ℂ)) i j
    by_cases h : i = j
    · subst h; simp [Complex.conj_eq_iff_im.2 hz]
    · simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ h]
theorem decomposition_centralScalar (hSF : Soft F n) (hSL : Soft L n) (t : ℝ) :
    D.eL hSL (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t)) = ((fun _ => (eFf hSF D.T D.N D.hTN (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t))).1.1, 1), 1) := by
  have := D.isEmpty_realPlace_base
  have h1L : (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) : AutomorphicRepresentationsGL.GA L (Fin n)).2 = 1 := map_one _
  have h1F : (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) : AutomorphicRepresentationsGL.GA F (Fin n)).2 = 1 := map_one _
  refine Prod.ext (Prod.ext (funext fun k => Prod.ext (Prod.ext (funext fun r => (IsEmpty.false r).elim)
    (funext fun p => ?_)) (funext fun u => ?_)) (funext fun u => ?_)) ?_
  · exact generalLinearGroup_map_scalar_of_im_eq_zero (D.kappa_idOrConj (p, k)) _ (by
      change (Complex.exp t).im = 0
      rw [← Complex.ofReal_exp]; exact Complex.ofReal_im _)
  · change (D.splitPlaceGLEquiv₂ n u k).symm (cp (D.wT u k) (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) : AutomorphicRepresentationsGL.GA L (Fin n)).2) =
      cp u.1 (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) : AutomorphicRepresentationsGL.GA F (Fin n)).2
    rw [h1L, h1F, map_one, map_one, map_one]
  · change cp (D.w u) (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) : AutomorphicRepresentationsGL.GA L (Fin n)).2 = 1
    rw [h1L, map_one]
  · change ((hSL.spl D.SL).choose (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) : AutomorphicRepresentationsGL.GA L (Fin n)).2).1 = 1
    rw [h1L, map_one]; rfl
end Dat
end SimpleTraceFormula.CompletionExtension₄
end
end
section
open scoped NumberField Topology Classical
open IsDedekindDomain NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.CompletionExtension₄
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
  [IsTotallyComplex F]
namespace Dat
variable (D : Dat F L) {n : ℕ}
def bc (hSF : Soft F n) (hSL : Soft L n) : BaseChangeDecomposition D.σ D.m n D.T D.N where
  SL := D.SL
  w := D.w
  le := D.le
  wT := D.wT
  ιT := D.ιT
  wI := D.wI
  κ := D.κ
  eF := eFf hSF D.T D.N D.hTN
  eL := D.eL hSL
  jS := baseChangeHomAwayFrom hSF hSL (D.T ∪ D.N)
  θS := θSf n D.σ (D.T ∪ D.N)
  SL_iff u x ι h := by rw [mem_SL, IsExt.dn_eq h]
  le_ext u := isExt_nonsplitExtension D.σ D.hp D.hd D.ho (D.hN u.1 u.2) (dn_w0 u.1)
  w_uniq u x ι h := uniq_nonsplit (D.hN u.1 u.2) (IsExt.dn_eq h) (dn_w0 u.1)
  ιT_ext u k := ⟨ιT'_ext D.σ D.m (D.hT u.1 u.2) k, D.ιT_norm u k, qv_wT_of_NP_eq_finrank D.σ D.m D.hp' (D.hT u.1 u.2) k⟩
  wT_all u x ι h := wT_all D.σ D.hp D.hd D.ho (D.hT u.1 u.2) x (IsExt.dn_eq h)
  κ_spec p := ⟨D.kappa_idOrConj p, (κI_spec D.σ D.m p).2⟩
  F_inf _ := rfl
  F_T _ _ := rfl
  F_N _ _ := rfl
  F_S g u hu := eFf_S hSF D.T D.N D.hTN g u hu
  L_inf _ p := Units.ext (Matrix.ext fun _ _ => ((D.kappa_idOrConj p).invol _).symm)
  L_T _ u k := (ContinuousMulEquiv.apply_symm_apply (D.splitPlaceGLEquiv₂ n u k) _).symm
  L_N _ _ := rfl
  L_S x y hy := ((hSL.spl D.SL).choose_spec x.2).2 y hy
  j_S g u y ι h := jSf_spec hSF hSL _ g u y ι h
  θ_S g := θSf_spec n D.σ _ g
  cj := D.decomposition_galois_conj hSL
  rat := D.decomposition_rational hSF hSL
  cen := D.decomposition_centralScalar hSF hSL
end Dat
end SimpleTraceFormula.CompletionExtension₄
end
end
section
open scoped NumberField Topology Classical
open IsDedekindDomain NumberField
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
theorem lf : AdelicGroupProperties → LF := by
  intro hS F L _ _ _ _ _ _ _ σ m n hp hd ho _
  refine ⟨fun x => ⟨CompletionExtension₄.dn x, CompletionExtension₄.exists_ext x⟩, fun x u u' ι ι' h h' => (CompletionExtension₄.IsExt.dn_eq h).symm.trans
    (CompletionExtension₄.IsExt.dn_eq h'), fun x u ι ι' h h' => WeilDeligneTheory.F.Ex.uniq h h', CompletionExtension₄.unram_cofinite,
    fun x u ι h hu => by rw [CompletionExtension₄.qv_eq_ite_of_unramified (hd ▸ hp) h hu, hd], fun T N hT hN => ?_⟩
  have hT' : ∀ u ∈ T, CompletionExtension₄.NP L u = Module.finrank F L := fun u hu => (CompletionExtension₄.split_iff (hd ▸ hp) u).1 (hT u hu)
  have hN' : ∀ u ∈ N, CompletionExtension₄.NP L u = 1 := fun u hu => by
    rcases CompletionExtension₄.NP_eq_finrank_or_eq_one (hd ▸ hp) u with ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd ((CompletionExtension₄.split_iff (hd ▸ hp) u).2 h) (hN u hu)
    · exact h
  let D : CompletionExtension₄.Dat F L := ⟨σ, m, T, N, hp, hd, ho, hT', hN',
    Finset.disjoint_left.2 fun u h1 h2 => hN u h2 (hT u h1)⟩
  exact ⟨D.bc (hS F n) (hS L n)⟩
end SimpleTraceFormula
end
end
