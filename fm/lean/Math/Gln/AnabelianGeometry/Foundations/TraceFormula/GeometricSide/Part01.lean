import Gln.AnabelianGeometry.Foundations.TraceFormula.GeometricSide.PicardQuotientFinite
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.TestFunctionPair
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ}

theorem exists_divisor_hom (hK : B.IsFunField ka K) {A : Type} [Group A] (f : A →* (P ka K → Kˣ)) (hf : ∀ a, f a ∈ FunctionFieldLFunctionRoots.Ide ka K) :
    ∃ D : A →* Multiplicative (B.HDiv ka K), ∀ a F, (D a).toAdd = F ↔ ∀ (V : P ka K) t, B.IsUnif V t → V.1.valuation (f a V) = V.1.valuation t ^ F V := by
  choose D hD using fun a => IdeleDivisorExistence.idDiv hK ⟨_, hf a⟩
  have : ∀ a F, D a = F ↔ ∀ (V : P ka K) t, B.IsUnif V t → V.1.valuation (f a V) = V.1.valuation t ^ F V := fun a F => ⟨fun h => h ▸ hD a, fun h => by
    ext V
    obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₂ hK V
    rw [← PrincipalDivisorDegreeZero₃.valuation_unif_zpow_eq_zpow_iff ht, ← hD a V t ht, ← h V t ht]⟩
  exact ⟨MonoidHom.mk' (fun a => .ofAdd (D a)) fun a b => congrArg Multiplicative.ofAdd ((this _ (D a + D b)).2 fun V t ht => by
    rw [map_mul, Pi.mul_apply, Units.val_mul, map_mul, Finsupp.add_apply, zpow_add₀ (valuation_unif_pos₃ ht).ne', ← hD a V t ht, ← hD b V t ht]), this⟩

theorem mem_centralizer_iff_commute {γ e : GL (Fin k) K} : e ∈ TwistedCentralizer₂ (one ka K) γ ↔ Commute γ e := by
  rw [mem_zc_iff, twist_trivial_extension, mul_assoc, inv_mul_eq_iff_eq_mul]; rfl

theorem mem_level_zero_iff_mem_integral {x : P ka K} {g : GL (Fin k) K} : g ∈ Kb (one ka K) x 0 ↔ g ∈ Kx k x :=
  (mem_level_zero_iff_forall_over (X := one ka K)).trans ⟨fun h => h x rfl, fun h V hV => by rwa [show V = x from Subtype.ext hV]⟩

theorem twistedCentralizerUnits_iff_valuation [Finite ka] (hK : B.IsFunField ka K) (hk : 1 ≤ k) (γ : GL (Fin k) K) (hγ : Irreducible γ.val.charpoly) :
    ∃ (c E : Type) (_ : Field c) (_ : Field E) (_ : Algebra c E) (_ : Finite c) (_ : B.IsFunField c E) (ρ : TwistedCentralizer₂ (one ka K) γ ≃* Eˣ) (b : P c E → P ka K),
      (∀ x, {w | b w = x}.Finite) ∧ ∀ x y, (y ∈ TwistedCentralizerUnits (one ka K) x γ ↔ ∀ w, b w = x → w.1.valuation (ρ y) = 1) ∧ (y ∈ TwistedCentralizerUnits (one ka K) x γ → x.1.valuation y.1.val.det = 1) := by
  have : Fact (Irreducible γ.val.charpoly) := ⟨hγ⟩
  let E := AdjoinRoot γ.val.charpoly
  have : FiniteDimensional K E := (AdjoinRoot.powerBasis hγ.ne_zero).finite
  obtain ⟨ψ, r, re, hr, -⟩ := exists_regularRepresentation_det_eq_norm hk γ.val hγ (AdjoinRoot.root _ : E) (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) AdjoinRoot.adjoinRoot_eq_top
  have ri : Function.Injective r := fun a b h => by
    have := hr a 1
    rw [h, hr, mul_one, mul_one] at this
    exact ψ.injective this.symm
  let ρ : Eˣ →* TwistedCentralizer₂ (one ka K) γ := (Units.map r.toMonoidHom).codRestrict _ fun y => mem_centralizer_iff_commute.2 (Commute.units_val_iff.1 (by
    have := (Commute.all (AdjoinRoot.root γ.val.charpoly) y.1).map r
    rwa [re] at this))
  have hs : Function.Surjective ρ := fun ⟨g, hg⟩ => by
    have h1 : ∀ z, Commute (r z) g.val := fun z => by
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
      rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply, re, aeval_eq_sum_range]
      exact Commute.sum_left _ _ _ fun i _ => ((Commute.units_val_iff.2 (mem_centralizer_iff_commute.1 hg)).pow_left i).smul_left _
    have h5 : ψ.symm (g.val *ᵥ ψ 1) ≠ 0 := fun h => by
      have := congrArg (g⁻¹.val *ᵥ ·) (ψ.symm.map_eq_zero_iff.1 h)
      simp at this
    refine ⟨Units.mk0 _ h5, Subtype.ext (Units.ext (Matrix.ext_iff_mulVec.2 fun v => ?_))⟩
    obtain ⟨z, rfl⟩ := ψ.surjective v
    refine (hr _ z).trans ?_
    rw [mul_comm, ← hr, Units.val_mk0, ψ.apply_symm_apply, mulVec_mulVec, (h1 z).eq, ← mulVec_mulVec, hr, mul_one]
  let σ := MulEquiv.ofBijective ρ ⟨fun a b h => Units.ext (ri (congrArg (fun c : TwistedCentralizer₂ (one ka K) γ => c.1.val) h)), hs⟩
  obtain ⟨b, hb, hi⟩ := exists_place_map_isIntegral_iff (E := E) hK
  refine ⟨_, E, _, _, _, (isFunField_algebraicClosure_of_finiteDimensional hK).1, (isFunField_algebraicClosure_of_finiteDimensional hK).2, σ.symm, b, hb, fun x y => ?_⟩
  have key : ∀ y : TwistedCentralizer₂ (one ka K) γ, (∃ g, g⁻¹ * y.1 * g ∈ Kb (one ka K) x 0) ↔ ∀ w, b w = x → w.1.valuation (σ.symm y) = 1 := fun y => by
    obtain ⟨y, rfl⟩ := σ.surjective y
    simp only [mem_level_zero_iff_mem_integral, MulEquiv.symm_apply_apply]
    refine (exists_conj_integral_iff_isIntegral hK r ri x y).trans ?_
    rw [hi, hi, ← forall₂_and]
    refine forall₂_congr fun w _ => ?_
    rw [← w.1.valuation_le_one_iff, ← w.1.valuation_le_one_iff, Units.val_inv_eq_inv_val, map_inv₀, inv_le_one₀ (by simp [pos_iff_ne_zero]), le_antisymm_iff]
  refine ⟨⟨fun h w hw => ?_, fun h => Subgroup.subset_closure ((key y).2 h)⟩, fun h => ?_⟩
  · induction h using Subgroup.closure_induction with
    | mem g hg => exact (key g).1 hg w hw
    | one => simp
    | mul a b _ _ ha hb => simp [ha, hb]
    | inv a _ ha => simp [ha]
  · induction h using Subgroup.closure_induction with
    | mem c hg =>
      obtain ⟨g, hg⟩ := hg
      obtain ⟨u, e⟩ := mem_level_zero_iff_mem_integral.1 hg
      rw [← Matrix.det_units_conj' g, ← Units.val_mul, ← Units.val_mul, ← e]
      exact (congrArg _ (x.1.subtype.map_det u.val).symm).trans (x.1.valuation_unit (Matrix.GeneralLinearGroup.det u))
    | one => simp
    | mul a b _ _ ha hb => simp [ha, hb]
    | inv a _ ha => simp [ha]

theorem geometricSide_lemma_one : E0 → ClosureApproximationDescent → TwistedClassNorms → AdjoinRingOverPlace → MatrixToTensorAlgebra → OrbitalSumFiniteness → CentralizerIdeleProperty := by
  intro _ _ _ _ _ _ ka K _ _ _ X Om _ _ k hX hk γ A hγ hA U Γ
  have := hX.1
  have : Finite ka := .of_injective _ (algebraMap ka X.kb).injective
  have hK := hX.2.1
  obtain ⟨c, E, _, _, _, _, hE, ρ, b, hb, hU⟩ := twistedCentralizerUnits_iff_valuation hK hk γ hγ
  have hB := FunctionFieldLFunctionRoots.base_holds c E hE
  have h1 : Γ ≤ A := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨D, hD⟩ := hB.2.2.2.2.1 _ (ρ y).ne_zero
    refine (hA _).2 ((D.support.finite_toSet.image b).subset fun x hx => by_contra fun h => hx ((hU x y).1.2 fun w hw => ?_))
    obtain ⟨t, ht⟩ := hB.1 w
    rw [hD w t ht, Finsupp.notMem_support_iff.1 fun h' => h ⟨w, h', hw⟩, zpow_zero]
  obtain ⟨D, hD⟩ := exists_divisor_hom hE (MonoidHom.mk' (fun (a : A) w => ρ (a.1 (b w))) fun _ _ => funext fun _ => map_mul ρ _ _) fun a =>
    (((hA _).1 a.2).biUnion fun x _ => hb x).subset fun w hw => Set.mem_biUnion (x := b w) (fun h => hw ((hU _ _).1.1 h w rfl)) rfl
  obtain ⟨D', hD'⟩ := exists_divisor_hom hK (MonoidHom.mk' (fun (a : A) x => GeneralLinearGroup.det (a.1 x).1) fun _ _ => funext fun _ => map_mul _ _ _) fun a =>
    ((hA _).1 a.2).subset fun x hx h => hx ((hU _ _).2 h)
  let dg : A →* Multiplicative ℤ := (AddMonoidHom.toMultiplicative (B.degHom ka K)).comp D'
  have h2 : ∀ a, IsDeg (fun x => (a.1 x).1 : Fam ka K k) (dg a).toAdd := fun a => ⟨_, rfl, (hD' a _).1 rfl⟩
  have h3 : U ⊔ Γ.subgroupOf A ≤ dg.ker := by
    refine sup_le (fun a ha => ?_) fun a ⟨y, e⟩ => ?_
    · exact isDeg_unique hK (h2 a) ⟨0, map_zero (B.degHom ka K), fun V t _ => by simpa using (hU _ _).2 (ha V trivial)⟩
    · refine isDeg_unique hK (h2 a) ?_
      rw [show a.1 = _ from e.symm]; exact isDeg_cst_zero hK y.1
  have h4 : ∀ a, (D a).toAdd ∈ B.Prin c E → a ∈ U ⊔ Γ.subgroupOf A := fun a ⟨f, hf, h⟩ => by
    let g : A := ⟨_, h1 ⟨ρ.symm (Units.mk0 f hf), rfl⟩⟩
    rw [← inv_mul_cancel_right a g]
    refine Subgroup.mul_mem_sup (fun x _ => (hU _ _).1.2 ?_) ⟨_, rfl⟩
    rintro w rfl
    obtain ⟨t, ht⟩ := hB.1 w
    have : w.1.valuation (ρ (a.1 (b w))) = w.1.valuation f := ((hD a _).1 rfl w t ht).trans (h w t ht).symm
    show w.1.valuation (ρ (a.1 (b w) * (ρ.symm (Units.mk0 f hf))⁻¹)) = 1
    simp [this, hf]
  refine ⟨h1, ?_, dg, h2, h3, fun a ha => ?_⟩
  · have := hB.2.1 0
    have : Finite (B.LSp (0 : B.HDiv c E)) := Module.finite_of_finite c
    choose y hy using fun a : ↥(U ⊓ Γ.subgroupOf A) => a.2.2
    refine .of_injective (β := B.LSp (0 : B.HDiv c E)) (fun a => ⟨ρ (y a), Submodule.subset_span fun w t _ => ?_⟩) fun a a' h => ?_
    · have := a.2.1 (b w) trivial
      rw [← hy a] at this
      simpa using ((hU _ _).1.1 this w rfl).le
    · exact Subtype.ext (Subtype.ext ((hy a).symm.trans ((congrArg _ (ρ.injective (Units.ext (congrArg Subtype.val h)))).trans (hy a'))))
  · obtain ⟨n, hn, h⟩ | h := torsion_or_finite_picard_quotient hE (D a).toAdd
    · have := h3 (h4 (a ^ n) (by rwa [map_zpow]))
      rw [MonoidHom.mem_ker, map_zpow] at this
      exact absurd (show dg a = 1 from (smul_eq_zero_iff_right hn).1 (show n • (dg a).toAdd = 0 from congrArg Multiplicative.toAdd this)) ha
    · let q := (AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' (B.Prin c E ⊔ AddSubgroup.zmultiples (D a).toAdd))).comp D
      refine ne_zero_of_dvd_ne_zero (q.ker.index_ne_zero_of_finite) (Subgroup.index_dvd_of_le fun g hg => ?_)
      obtain ⟨p, hp, _, ⟨n, rfl⟩, e⟩ := AddSubgroup.mem_sup.1 ((QuotientAddGroup.eq_zero_iff (D g).toAdd).1 hg)
      rw [← inv_mul_cancel_right g (a ^ n)]
      refine Subgroup.mul_mem_sup (h4 _ ?_) ⟨n, rfl⟩
      simpa [← e] using hp
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
