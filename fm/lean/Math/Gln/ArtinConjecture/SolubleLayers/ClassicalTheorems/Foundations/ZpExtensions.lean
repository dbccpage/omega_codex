import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Foundations.Logarithm
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Foundations.ClassFieldTheory.Part23
open ComplementsTheory
open scoped NumberField Pointwise
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F WeilGroupLocal.A WeilGroupLocal.R IsDedekindDomain NumberField Filter Topology
noncomputable section
namespace ArtinSoluble.CFT0
variable {p : ℕ} [hp : Fact p.Prime]

theorem local_rank {k : Type} [Field k] [NumberField k] {v : HeightOneSpectrum (𝓞 k)} (h : (p : 𝓞 k) ∈ v.asIdeal) {n : ℕ}
    (hn : letI := RationalPlaceCompletion.PadicCompletionRank.padicCompletionAlgebra h; n ≤ Module.finrank ℚ_[p] (AdicCompletionAt v)) :
    ∃ (u : Fin n → LocalUnitGroup v) (l : Fin n → LocalUnitGroup v →* Multiplicative ℤ_[p]), (∀ i, Continuous (l i)) ∧ ∀ i j, l i (u j) = 1 ↔ i ≠ j := by
  let _ := RationalPlaceCompletion.PadicCompletionRank.padicCompletionAlgebra h
  have := (RationalPlaceCompletion.PadicCompletionRank.fin_rank h).1
  have : ContinuousSMul ℚ_[p] (AdicCompletionAt v) := continuousSMul_of_algebraMap _ _ (RationalPlaceCompletion.PadicCompletionRank.phi_cont h)
  have : CharZero (AdicCompletionAt v) := charZero_of_injective_algebraMap (algebraMap ℚ_[p] (AdicCompletionAt v)).injective
  have : CompactSpace (LocalUnitGroup v) := isCompact_iff_compactSpace.1 (isCompact_localUnitGroup v)
  obtain ⟨U, L, hU, hL, n1, d⟩ := exists_log (F := AdicCompletionAt v) (p := p) (Nat.cast_ne_zero.2 hp.out.ne_zero)
    (Valued.toNormedField.norm_lt_one_iff.2 (by simpa using RationalPlaceCompletion.PadicCompletionRank.phi_l h))
  obtain ⟨m, m0, hm⟩ := exists_localUnit_pow_mem_of_isOpen hU
  let r : LocalUnitGroup v →* U := ((powMonoidHom m).comp (LocalUnitGroup v).subtype).codRestrict U fun a => hm _ a.2
  refine exists_dual (fun a => (L (r a)).toAdd) (hL.comp ((continuous_subtype_val.pow m).subtype_mk _)) (by simp) (d.mono ?_) hn
  rintro y ⟨u, j, e⟩
  refine ⟨⟨u, mem_localUnitGroup_iff_valued.2 (le_antisymm (Valued.toNormedField.norm_le_one_iff.1 (n1 _ u.2).le)
    (Valued.toNormedField.one_le_norm_iff.1 (n1 _ u.2).ge))⟩, m * p ^ j, by simp [m0.ne', hp.out.ne_zero], ?_⟩
  show (L (u ^ m)).toAdd = _
  simp [e, Algebra.smul_def, mul_assoc]

variable {k : Fld} [NumberField k] {Z : Type} [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [T2Space Z]

theorem exists_hecke [CompactSpace Z] [TotallyDisconnectedSpace Z] (μ : IdeleGroup₂ k →* Z) (h : Continuous μ) (h1 : ∀ u, μ (principalIdele₃ k u) = 1) :
    ∃ θ : Gal k →* Z, Continuous θ ∧ WeilGroupLocal.hecke k θ = μ := by
  have key : ∀ s ∈ 𝓝 (1 : Z), ∃ N : Fld, FiniteDimensional ℚ N ∧
      ∀ a (g : Gal k), globalArtinMap k a = toAb g → (g : G) ∈ Gal N → (μ a)⁻¹ ∈ s := fun s hs => by
    obtain ⟨B, b⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 hs)
    obtain ⟨χ, N, hN, e1, -, e2, -⟩ := exists_gal (k := k) (A := Z ⧸ B.toSubgroup) (hecke' IdelicClassFields.classFieldTheoryStatements_holds WeilGroupLocal.weil) ((QuotientGroup.mk' _).comp μ)
      (by rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']; exact B.isOpen.preimage h) fun u => by simp [h1]
    refine ⟨N, hN, fun a g e hg => interior_subset (b (B.toSubgroup.inv_mem ?_))⟩
    have := e2 a g e
    rw [e1 g hg, inv_one] at this
    exact (QuotientGroup.eq_one_iff _).1 this
  have k1 : ∀ a b, globalArtinMap k a = globalArtinMap k b → μ a = μ b := fun a b e => by
    by_contra hn
    obtain ⟨N, -, hN⟩ := key {(μ a)⁻¹ * μ b}ᶜ (isOpen_compl_singleton.mem_nhds fun e => hn (inv_mul_eq_one.1 (Eq.symm e)))
    exact hN (b⁻¹ * a) 1 (by simp [e, toAb_one]) (one_mem _) (by simp)
  choose a ha using GaloisLiftingCohomology.GaloisCohomology.IdelicGaloisModules.phi_onto (k := k)
  refine ⟨MonoidHom.mk' (fun g => (μ (a g))⁻¹) fun s t => ?_, continuous_of_continuousAt_one _ fun s hs => ?_,
    hecke_eq fun b g eb => ?_⟩
  · rw [← mul_inv, ← map_mul, k1 _ (a s * a t) (by rw [map_mul, ha, ha, ha]; rfl)]
  · rw [map_one] at hs
    obtain ⟨N, _, hN⟩ := key s hs
    exact Filter.mem_map.2 (mem_of_superset (((isOpen_Gal N).preimage continuous_subtype_val).mem_nhds
      (one_mem (Gal N))) fun g hg => hN _ g (ha g) hg)
  · exact (k1 _ _ (eb.trans (ha g).symm)).trans (inv_inv _).symm

variable (k) in
def classNo : ℕ := ((principalIdele₃ k).range ⊔ UnitIdelesOutside ∅).index
theorem classNo_ne : classNo k ≠ 0 :=
  (IdelicClassFields.B.fin_idx (Subgroup.isOpen_mono le_sup_right (isOpen_unitIdelesOutside ∅)) le_sup_left).index_ne_zero

def recI (v : HeightOneSpectrum (𝓞 k)) (P : Ideal AlgebraicIntegers₂) (hP : P.IsMaximal) (ho : P.under (𝓞 k) = v.asIdeal) (g : Gal k)
    (hg : g.1 ∈ Ine P) : LocalUnitGroup v :=
  have h : g.1 ∈ InertiaSubgroupOver k P := ⟨hg, g.2⟩
  ⟨localWeilReciprocity ⟨k, inferInstance, v, P, hP, ho⟩ ⟨g, inertiaSubgroupOver_le_localWeilGroup h⟩,
    (ord_localReciprocity_eq_neg_deg IdelicClassFields.classFieldTheoryStatements_holds ⟨k, inferInstance, v, P, hP, ho⟩ _).trans (neg_eq_zero.2 ((deg_eq_zero (inertiaSubgroupOver_le_localWeilGroup h)).2 h))⟩

theorem inertiaReciprocity_surjective₂ (v : HeightOneSpectrum (𝓞 k)) (P hP ho) (b : LocalUnitGroup v) : ∃ g hg, recI v P hP ho g hg = b := by
  obtain ⟨b, hb⟩ := b
  obtain ⟨w, rfl⟩ := rec_surj IdelicClassFields.classFieldTheoryStatements_holds ⟨k, inferInstance, v, P, hP, ho⟩ b
  have hw : (w : G) ∈ InertiaSubgroupOver k P := (deg_eq_zero w.2).1
    (neg_eq_zero.1 ((ord_localReciprocity_eq_neg_deg IdelicClassFields.classFieldTheoryStatements_holds ⟨k, inferInstance, v, P, hP, ho⟩ w).symm.trans hb))
  exact ⟨⟨w, hw.2⟩, hw.1, rfl⟩

theorem hecke_inertiaReciprocity₂ {θ : Gal k →* Z} (h : Continuous θ) (v P hP ho g hg) : WeilGroupLocal.hecke k θ (atF v (recI v P hP ho g hg).1) = θ g :=
  hecke_loc IdelicClassFields.classFieldTheoryStatements_holds h v P hP ho ⟨g, inertiaSubgroupOver_le_localWeilGroup ⟨hg, g.2⟩⟩ _ _ rfl (isLocalIdeleAt_finiteLocalIdele _ _)

theorem pow_eq_one_of_unramified {θ : Gal k →* Z} (h : Continuous θ)
    (u : ∀ P : Ideal AlgebraicIntegers₂, P.IsMaximal → ∀ g : Gal k, g.1 ∈ Ine P → θ g = 1) (g) : θ g ^ (classNo k * 2) = 1 := by
  obtain ⟨F, hF, -, e⟩ := hecke_lift h
  have c : Continuous (WeilGroupLocal.hecke k θ) := (hF.comp (globalArtinMap_spec IdelicClassFields.classFieldTheoryStatements_holds.gr k).1).inv.congr fun a => (e a).symm
  have : (principalIdele₃ k).range ⊔ UnitIdelesOutside ∅ ≤ (WeilGroupLocal.hecke k θ ^ 2).ker := by
    refine sup_le ?_ fun a ha => mem_of_loc (isClosed_eq (c.pow 2) continuous_const) (hecke_sq IdelicClassFields.classFieldTheoryStatements_holds.gr k h _) fun v => ?_
    · rintro _ ⟨x, rfl⟩; simp [e, (IdelicClassFields.classFieldTheoryStatements_holds.gr k).2.1]
    obtain ⟨P, hP, ho⟩ := exists_over k v
    obtain ⟨g, hg, e⟩ := inertiaReciprocity_surjective₂ v P hP ho ⟨evI v a, mem_localUnitGroup_iff_valued.2 (mem_unitIdelesOutside_iff.1 ha v id)⟩
    have := hecke_inertiaReciprocity₂ h v P hP ho g hg
    rw [e, u P hP g hg] at this
    exact (congrArg (· ^ 2) this).trans (one_pow 2)
  obtain ⟨a, ha⟩ := GaloisLiftingCohomology.GaloisCohomology.IdelicGaloisModules.phi_onto g
  have : WeilGroupLocal.hecke k θ (a ^ classNo k) ^ 2 = 1 := this (Subgroup.pow_index_mem _ a)
  simpa [hecke_spec h a g ha, pow_mul] using this

open Classical in
theorem exists_char [CompactSpace Z] [TotallyDisconnectedSpace Z] {ι : Type} [Fintype ι] {v : ι → HeightOneSpectrum (𝓞 k)}
    (hv : Function.Injective v) (l : ∀ i, LocalUnitGroup (v i) →* Z) (hl : ∀ i, Continuous (l i))
    (h : ∀ (x : kˣ) (u : ∀ i, LocalUnitGroup (v i)), IsIntegral ℤ x.1 → IsIntegral ℤ x⁻¹.1 → (∀ i, (u i).1.1 = algebraMap k _ x.1) → ∏ i, l i (u i) = 1) :
    ∃ θ : Gal k →* Z, Continuous θ ∧ (∀ i P hP ho g hg, θ g = l i (recI (v i) P hP ho g hg) ^ classNo k) ∧
      ∀ P : Ideal AlgebraicIntegers₂, P.IsMaximal → (∀ i, P.under (𝓞 k) ≠ (v i).asIdeal) → ∀ g : Gal k, g.1 ∈ Ine P → θ g = 1 := by
  let ev : ∀ w : HeightOneSpectrum (𝓞 k), UnitIdelesOutside (k := k) ∅ →* LocalUnitGroup w := fun w =>
    ((evI w).comp (UnitIdelesOutside ∅).subtype).codRestrict _ fun a => mem_localUnitGroup_iff_valued.2 (mem_unitIdelesOutside_iff.1 a.2 w id)
  have int : ∀ x, principalIdele₃ k x ∈ UnitIdelesOutside ∅ → IsIntegral ℤ x.1 := fun x hx => by
    obtain ⟨y, e⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 k) k x.1 fun w =>
      ((GaloisLiftingCohomology.GaloisCohomology.IdelicGaloisModules.valued_finiteComponent_principalIdele w x).symm.trans (mem_unitIdelesOutside_iff.1 hx w id)).le
    exact e ▸ y.isIntegral_coe
  obtain ⟨μ, c, μ1, μ2⟩ := exists_extend (P := (principalIdele₃ k).range) (isOpen_unitIdelesOutside ∅)
    (MonoidHom.mk' (fun a => ∏ i, l i (ev _ a)) fun a b => by simp only [map_mul, Finset.prod_mul_distrib])
    (continuous_finset_prod _ fun i _ => (hl i).comp (((continuous_ideleComponent₂ _).comp continuous_subtype_val).subtype_mk _)) (by
      rintro ⟨_, hx⟩ ⟨x, rfl⟩
      exact h x _ (int _ hx) (int _ (by rw [map_inv]; exact inv_mem hx)) fun _ => rfl)
  obtain ⟨θ, hθ, rfl⟩ := exists_hecke μ c fun u => μ1 _ ⟨u, rfl⟩
  have key : ∀ w P hP ho g hg, ∃ u : ∀ w, LocalUnitGroup w, u w = recI w P hP ho g hg ∧ (∀ w' ≠ w, u w' = 1) ∧ θ g = (∏ i, l i (u _)) ^ classNo k := by
    intro w P hP ho g hg
    rw [← hecke_inertiaReciprocity₂ hθ w P hP ho g hg]
    generalize recI w P hP ho g hg = b
    have s := isLocalIdeleAt_finiteLocalIdele w b.1
    have m : atF w b.1 ∈ UnitIdelesOutside ∅ := mem_unitIdelesOutside_iff.2 fun w' _ => by
      obtain rfl | ne := eq_or_ne w' w
      · rw [s.self]; exact mem_localUnitGroup_iff_valued.1 b.2
      · simp [s.ne ne]
    exact ⟨fun w' => ev w' ⟨_, m⟩, Subtype.ext s.self, fun _ ne => Subtype.ext (s.ne ne), μ2 ⟨_, m⟩⟩
  refine ⟨θ, hθ, fun i P hP ho g hg => ?_, fun P hP ne g hg => ?_⟩
  · obtain ⟨u, a, b, e⟩ := key _ P hP ho g hg
    rw [e, Fintype.prod_eq_single i fun j hj => by rw [b _ (hv.ne hj), map_one], a]
  · obtain ⟨w, ho⟩ : ∃ w : HeightOneSpectrum (𝓞 k), P.under (𝓞 k) = w.asIdeal := ⟨(ptP k inferInstance P hP).v, rfl⟩
    obtain ⟨u, -, b, e⟩ := key w P hP ho g hg
    rw [e, Finset.prod_eq_one fun j _ => by rw [b (v j) fun e => ne j (by rw [e, ho]), map_one], one_pow]

theorem exists_complexConjugation₄ (j : Qb →+* ℂ) : ∃ c : G, ∀ z, j (c z) = starRingEnd ℂ (j z) := by
  let _ := j.toAlgebra
  have : IsScalarTower ℚ Qb ℂ := .of_algebraMap_eq' (Subsingleton.elim _ _)
  exact ⟨(Complex.conjAe.restrictScalars ℚ).restrictNormal Qb, AlgEquiv.restrictNormal_commutes _ Qb⟩

theorem exists_pair {σ : k ≃+* k} {c : G} (hc : ∀ a, (σ a : Qb) = c a) (cm : ∀ (φ : k →+* ℂ) x, ‖φ (σ x)‖ = ‖φ x‖)
    (v : HeightOneSpectrum (𝓞 k)) (P : Ideal AlgebraicIntegers₂) (hP ho) (ne : (c • P).under (𝓞 k) ≠ P.under (𝓞 k))
    (l : LocalUnitGroup v →* Multiplicative ℤ_[p]) (hl : Continuous l) :
    ∃ θ : Gal k →* Multiplicative ℤ_[p], Continuous θ ∧
      (∀ (g : Gal k) hg (g' : Gal k), g'.1 = c * g.1 * c⁻¹ → θ g / θ g' = l (recI v P hP ho g hg) ^ (classNo k * 2)) ∧
      ∀ Q : Ideal AlgebraicIntegers₂, Q.IsMaximal → Q.under (𝓞 k) ≠ P.under (𝓞 k) → Q.under (𝓞 k) ≠ (c • P).under (𝓞 k) →
        ∀ g : Gal k, g.1 ∈ Ine Q → θ g = 1 := by
  have hP' := WeilGroupLocal.A.max_smul hP c
  obtain ⟨v', ho'⟩ : ∃ w : HeightOneSpectrum (𝓞 k), (c • P).under (𝓞 k) = w.asIdeal := ⟨(ptP k inferInstance _ hP').v, rfl⟩
  obtain ⟨F, t⟩ : ∃ F : AdicCompletionAt v ≃+* AdicCompletionAt v', _ := exists_completion_transport (x := ⟨k, inferInstance, v, P, hP, ho⟩) (x' := ⟨k, inferInstance, v', c • P, hP', ho'⟩) (σ := σ) hc rfl
  have val : ∀ a : AdicCompletionAt v, Valued.v (F a) = Valued.v a := t.val
  let e : LocalUnitGroup v ≃* LocalUnitGroup v' := ⟨(Units.mapEquiv F.toMulEquiv).toEquiv.subtypeEquiv fun a => by
    rw [mem_localUnitGroup_iff_valued, mem_localUnitGroup_iff_valued, ← val]; rfl, fun a b => Subtype.ext (Units.ext (F.map_mul _ _))⟩
  have he : ∀ a, (e a).1.1 = F a.1.1 := fun _ => rfl
  have : CompactSpace (LocalUnitGroup v) := isCompact_iff_compactSpace.1 (isCompact_localUnitGroup v)
  have ce : Continuous e.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv)
    (((Continuous.units_map F.toRingHom.toMonoidHom t.ex.1).comp continuous_subtype_val).subtype_mk _)
  clear_value e
  have ne' : v' ≠ v := fun e => ne (by rw [ho, ho', e])
  have tors : ∀ (x : kˣ) (a : LocalUnitGroup v) (b : LocalUnitGroup v'), IsIntegral ℤ x.1 → IsIntegral ℤ x⁻¹.1 → a.1.1 = algebraMap k _ x.1 →
      b.1.1 = algebraMap k _ x.1 → l a / l (e.symm b) = 1 := fun x a b i1 i2 ha hb => by
    have hb' : (e.symm b).1.1 = algebraMap k _ (σ.symm x.1) := F.injective (by
      rw [← he, e.apply_symm_apply, hb]
      exact ((t.ex.2 _).trans (congrArg (algebraMap k (AdicCompletionAt v')) (σ.apply_symm_apply _))).symm)
    obtain ⟨n, n0, hn⟩ := Embeddings.pow_eq_one_of_norm_eq_one k ℂ (i1.mul (map_isIntegral_int σ.symm i2)) fun φ => by
      rw [map_mul, norm_mul, ← cm φ (σ.symm _)]; simp
    rw [← map_div, ← pow_eq_one_iff_left n0.ne', ← map_pow, ← l.map_one]
    refine congrArg l (Subtype.ext (Units.ext ?_))
    simpa only [map_pow, map_mul, map_one, map_inv₀, Units.val_inv_eq_inv_val, ← ha, ← hb', Subgroup.coe_pow, Subgroup.coe_mul, Subgroup.coe_inv,
      div_eq_mul_inv, Units.val_pow_eq_pow_val, Units.val_mul, Subgroup.coe_one, Units.val_one] using congrArg (algebraMap k (AdicCompletionAt v)) hn
  obtain ⟨θ, hθ, h1, h2⟩ := exists_char (Z := Multiplicative ℤ_[p]) (v := fun b : Bool => b.rec v' v) (Bool.injective_iff.2 ne')
    (fun b => match b with | true => l | false => (l.comp e.symm.toMonoidHom)⁻¹)
    (by rintro (_ | _); exacts [(hl.comp ce).inv, hl])
    fun x u i1 i2 hu => by rw [Fintype.prod_bool]; exact (div_eq_mul_inv _ _).symm.trans (tors x _ _ i1 i2 (hu true) (hu false))
  refine ⟨θ, hθ, fun g hg g' eg => ?_, fun Q hQ a b => h2 Q hQ (by rintro (_ | _); exacts [b.trans_eq ho', a.trans_eq ho])⟩
  have hg' : g'.1 ∈ Ine (c • P) := fun x => by
    show g'.1 • x - x ∈ c • P
    simpa [Ideal.mem_pointwise_smul_iff_inv_smul_mem, eg, mul_smul, smul_sub] using hg (c⁻¹ • x)
  have r : recI v' _ hP' ho' g' hg' = e (recI v P hP ho g hg) := by
    obtain ⟨⟨w, hw⟩, a, b⟩ := t.rc IdelicClassFields.classFieldTheoryStatements_holds ⟨g, inertiaSubgroupOver_le_localWeilGroup ⟨hg, g.2⟩⟩
    obtain rfl : w = g'.1 := a.trans eg.symm
    refine Subtype.ext (Units.ext ?_)
    rw [he]; exact congrArg Units.val b
  have a : θ g = l (recI v P hP ho g hg) ^ classNo k := h1 true P hP ho g hg
  have b : θ g' = (l (e.symm (recI v' _ hP' ho' g' hg')))⁻¹ ^ classNo k := h1 false _ hP' ho' g' hg'
  rw [a, b, r, e.symm_apply_apply, inv_pow, div_inv_eq_mul, pow_mul, pow_two]

theorem exists_anticyclotomic_characters {F : Fld} [NumberField F] (hle : Gal k ≤ Gal F) (h2 : (Gal k).relIndex (Gal F) = 2)
    (hc : ∀ c : G, IsComplexConjugation₅ c → c ∈ Gal F ∧ c ∉ Gal k) {P : Ideal AlgebraicIntegers₂} (hP : P.IsMaximal) (hv : (p : AlgebraicIntegers₂) ∈ P)
    (hs : Dec P ⊓ Gal F ≤ Gal k) {n : ℕ} (hn : n ≤ (Gal k).relIndex (Dec P)) :
    ∃ (g : Fin n → Gal k) (a : Fin n → Gal k →ₜ* Multiplicative ℤ_[p]), (∀ i, (g i).1 ∈ Ine P) ∧
      (∀ i j, a i (g j) = 1 ↔ i ≠ j) ∧
      (∀ i, ∀ c ∈ Gal F, c ∉ Gal k → ∀ x y : Gal k, y.1 = c * x * c⁻¹ → a i y = (a i x)⁻¹) ∧
      ∀ i (Q : Ideal AlgebraicIntegers₂), Q.IsMaximal → (∀ s ∈ Gal F, s • P ≠ Q) → ∀ x : Gal k, x.1 ∈ Ine Q → a i x = 1 := by
  have le : F ≤ k := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup k]; exact (IntermediateField.le_iff_le _ _).2 hle
  obtain ⟨σ, q⟩ := exists_isQuadraticExtensionPair le h2
  obtain ⟨c, c1, c2⟩ := q.ex
  have cm : ∀ (φ : k →+* ℂ) x, ‖φ (σ x)‖ = ‖φ x‖ := fun φ x => by
    obtain ⟨j, hj⟩ := WeilGroupLocal.R.ext_emb (algebraMap k Qb) φ
    obtain ⟨s, e⟩ := exists_complexConjugation₄ j
    simp [← hj, q.res s (hc s ⟨j, e⟩).1 (hc s ⟨j, e⟩).2, e]
  obtain ⟨v, ho⟩ : ∃ w : HeightOneSpectrum (𝓞 k), P.under (𝓞 k) = w.asIdeal := ⟨(ptP k inferInstance P hP).v, rfl⟩
  have hp := (WeilGroupLocal.R.mem_over ho).1 hv
  obtain ⟨u, l, hl, d⟩ := local_rank hp (hn.trans ((RationalBaseField.RationalPrimeIdeal.degree_eq₂ hp hP ho).trans (Subgroup.inf_relIndex_left _ _)).ge)
  choose g hg eg using fun i => inertiaReciprocity_surjective₂ v P hP ho (u i)
  have hP' := WeilGroupLocal.A.max_smul hP c
  choose θ hθ θ1 θ2 using fun i => exists_pair (q.res c c1 c2) cm v P hP ho (fun e => by
    obtain ⟨t, ht, e⟩ := trans_primes k (c • P) P e
    exact c2 ((mul_mem_cancel_left ht).1 (hs ⟨(mul_smul t c P).trans e.symm, mul_mem (hle ht) c1⟩))) (l i) (hl i)
  let C : Gal k →* Gal k := ((MulAut.conj c).toMonoidHom.comp (Gal k).subtype).codRestrict _ fun x => conj_mem_gal_of_relIndex_two h2 le c1 x.2
  have hC : ∀ x, (C x).1 = c * x * c⁻¹ := fun _ => rfl
  have cC : Continuous C := Continuous.subtype_mk (f := fun x : Gal k => c * x * c⁻¹) (by fun_prop) _
  have inner : ∀ i, ∀ t ∈ Gal k, ∀ x y : Gal k, y.1 = t * x * t⁻¹ → θ i y = θ i x := fun i t ht x y e => by
    rw [show y = ⟨t, ht⟩ * x * ⟨t, ht⟩⁻¹ from Subtype.ext e]; simp
  have unr : ∀ i (Q : Ideal AlgebraicIntegers₂), Q.IsMaximal → (∀ s ∈ Gal F, s • P ≠ Q) → ∀ x : Gal k, x.1 ∈ Ine Q → θ i x = 1 := fun i Q hQ h =>
    θ2 i Q hQ (fun e => let ⟨t, ht, e⟩ := trans_primes k P Q e.symm; h t (hle ht) e.symm)
      fun e => let ⟨t, ht, e⟩ := trans_primes k (c • P) Q e.symm; h (t * c) (mul_mem (hle ht) c1) (by rw [mul_smul, e])
  refine ⟨g, fun i => ⟨θ i / (θ i).comp C, (hθ i).div' ((hθ i).comp cC)⟩, hg, fun i j => ?_, fun i s s1 s2 x y e => ?_, fun i Q hQ h x hx => ?_⟩
  · show θ i (g j) / θ i (C (g j)) = 1 ↔ _
    rw [θ1 i _ (hg j) _ (hC _), eg, pow_eq_one_iff_left (mul_ne_zero classNo_ne two_ne_zero), d]
  · show θ i y / θ i (C y) = (θ i x / θ i (C x))⁻¹
    rw [inv_div, inner i (s * c⁻¹) ((WeilGroupLocal.A.mul_iff h2 s1 (inv_mem c1)).2 (by simp [s2, c2])) (C x) y (by rw [e, hC]; group),
      inner i (c * s) ((WeilGroupLocal.A.mul_iff h2 c1 s1).2 (by simp [s2, c2])) x (C y) (by rw [hC, e]; group)]
  · show θ i x / θ i (C x) = 1
    rw [unr i Q hQ h x hx, unr i (c • Q) (WeilGroupLocal.A.max_smul hQ c) (fun s hs e => h (c⁻¹ * s) (mul_mem (inv_mem c1) hs) (by
      rw [mul_smul, e, inv_smul_smul])) (C x) fun z => ?_, div_one]
    show (C x).1 • z - z ∈ c • Q
    simpa [Ideal.mem_pointwise_smul_iff_inv_smul_mem, hC, mul_smul, smul_sub] using hx (c⁻¹ • z)

end ArtinSoluble.CFT0
