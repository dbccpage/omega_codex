import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.DegreeOfRationalElements
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.Part03
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteExtension.FunctionField
import Gln.AnabelianGeometry.Foundations.Curves.DivisorFiniteness.PlacesOfGivenDegree
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics
variable {ka K E : Type} [Field ka] [Field K] [Algebra ka K] [Field E] [Algebra K E] {k : ℕ}

theorem isFunField_algebraicClosure_of_finiteDimensional [Finite ka] [Algebra ka E] [IsScalarTower ka K E] [FiniteDimensional K E] (hK : B.IsFunField ka K) :
    Finite (algebraicClosure ka E) ∧ B.IsFunField (algebraicClosure ka E) E := by
  set c := algebraicClosure ka E with hc
  have hcf : Finite c := ConstantFieldFinite.const_finite (ka := ka) (E := K) (E₁ := E) hK.2.2
  have hgen : Algebra.adjoin c (Set.range (AlgHom.id c E)) = ⊤ := by
    rw [AlgHom.coe_id, Set.range_id, Algebra.adjoin_univ]
  obtain ⟨t, ht, htA⟩ := hK.2.1
  exact ⟨hcf, ConstantExtensionClosed.fg (c := c) (k := c) hK (AlgHom.id c E) hgen, ⟨_, ConstantExtensionClosed.transc (c := c) (k := c) (E₁ := E) ht (AlgHom.id c E),
    ConstantExtensionFunctionField.alg (c := c) (k := c) htA (AlgHom.id c E) hgen⟩, fun x hx => ⟨⟨x, mem_algebraicClosure_iff.2 (isIntegral_trans (A := c) x hx.isIntegral).isAlgebraic⟩, rfl⟩⟩

theorem mem_valuationSubring_of_isIntegral₁₃ {R : Type} [CommRing R] [Algebra R E] (W : ValuationSubring E) (h : ∀ a, algebraMap R E a ∈ W) {y : E} (hy : IsIntegral R y) : y ∈ W := by
  have : IsIntegral W y := hy.map_of_comp_eq ((algebraMap R E).codRestrict W h) (RingHom.id E) rfl
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact z.2

theorem isIntegral_of_forall_valuationSubring {R : Type} [CommRing R] [Algebra R E] {y : E} (h : ∀ W : ValuationSubring E, (∀ a, algebraMap R E a ∈ W) → y ∈ W) : IsIntegral R y := by
  have : y ∈ (integralClosure (Subring.closure ((integralClosure R E).toSubring : Set E)) E).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    exact fun V => h V.1 fun a => V.2 (algebraMap_mem (integralClosure R E) a)
  rw [Subring.closure_eq] at this
  exact isIntegral_trans (A := integralClosure R E) y this

theorem exists_place_map_isIntegral_iff [Finite ka] [Algebra ka E] [IsScalarTower ka K E] [FiniteDimensional K E] (hK : B.IsFunField ka K) :
    ∃ b : P (algebraicClosure ka E) E → P ka K, (∀ x, {w | b w = x}.Finite) ∧ ∀ (x : P ka K) (y : E), IsIntegral x.1 y ↔ ∀ w, b w = x → y ∈ w.1 := by
  obtain ⟨h1, h2⟩ := isFunField_algebraicClosure_of_finiteDimensional (E := E) hK
  let b : P (algebraicClosure ka E) E → P ka K := fun w => ⟨w.1.comap (algebraMap K E), fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact w.2.1 (algebraMap ka _ a), fun h => w.2.2 (eq_top_iff.2 fun y _ =>
      mem_valuationSubring_of_isIntegral₁₃ (R := K) w.1 (fun a => ValuationSubring.mem_comap.1 (h ▸ ValuationSubring.mem_top a)) (Algebra.IsIntegral.isIntegral y))⟩
  refine ⟨b, fun x => ?_, fun x y => ⟨?_, fun h => isIntegral_of_forall_valuationSubring fun W hW => ?_⟩⟩
  · obtain ⟨a, ha⟩ : ∃ a, a ∉ x.1 := not_forall.1 fun h => x.2.2 (eq_top_iff.2 fun a _ => h a)
    refine (finite_places_not_mem₅ h2 (algebraMap K E a)).subset ?_
    rintro w rfl; exact ha
  · rintro h w rfl
    exact mem_valuationSubring_of_isIntegral₁₃ w.1 (fun a => a.2) h
  · by_cases e : W = ⊤
    · exact e ▸ ValuationSubring.mem_top y
    let w : P (algebraicClosure ka E) E := ⟨W, fun a => mem_valuationSubring_of_isIntegral₁₃ (R := ka) W (fun a => by
      rw [IsScalarTower.algebraMap_apply ka K E]; exact hW ⟨_, x.2.1 a⟩) (mem_algebraicClosure_iff.1 a.2).isIntegral, e⟩
    have := PadicSections.H.place_isDiscreteValuationRing₂ hK x
    exact h w (Subtype.ext (ValuationSubring.eq_of_le_of_ne_top _ (fun a ha => hW ⟨a, ha⟩) (b w).2.2).symm)

theorem exists_bound_of_fg (hK : B.IsFunField ka K) (r : E →ₐ[K] Matrix (Fin k) (Fin k) K) {x : P ka K} {t} (ht : B.IsUnif x t) (S : Submodule x.1 E) (hS : S.FG) :
    ∃ n : ℤ, ∀ z ∈ S, r z ∈ BoundedValuationMatrices k x (x.1.valuation t ^ n) := by
  refine Submodule.fg_induction (motive := fun (S : Submodule x.1 E) _ => ∃ n : ℤ, ∀ z ∈ S, r z ∈ BoundedValuationMatrices k x (x.1.valuation t ^ n)) (fun z => ?_) ?_ S hS
  · obtain ⟨n, hn⟩ := exists_mem_boundedValuationMatrices hK ht (r z)
    refine ⟨-n, fun v hv a b => ?_⟩
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
      rw [show c • z = c.1 • z from rfl, map_smul, Matrix.smul_apply, smul_eq_mul, map_mul]
      exact (mul_le_of_le_one_left' (x.1.valuation_le_one c)).trans (hn a b)
  · rintro A B _ _ ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨min n m, fun v hv => ?_⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add]
    exact add_mem (fun i j => (hn a ha i j).trans (zpow_le_zpow_right_of_le_one₀ (valuation_unif_pos₃ ht) ht.1.le (min_le_left _ _)))
      fun i j => (hm b hb i j).trans (zpow_le_zpow_right_of_le_one₀ (valuation_unif_pos₃ ht) ht.1.le (min_le_right _ _))

theorem exists_conj_integral_iff_isIntegral (hK : B.IsFunField ka K) (r : E →ₐ[K] Matrix (Fin k) (Fin k) K) (hr : Function.Injective r) (x : P ka K) (y : Eˣ) :
    (∃ g, g⁻¹ * Units.map r.toMonoidHom y * g ∈ Kx k x) ↔ IsIntegral x.1 y.1 ∧ IsIntegral x.1 y⁻¹.1 := by
  have key : ∀ (y : Eˣ) (g : GL (Fin k) K), g⁻¹ * Units.map r.toMonoidHom y * g ∈ Kx k x → IsIntegral x.1 y.1 := fun y g ⟨u, e⟩ => by
    refine ⟨u.val.charpoly, u.val.charpoly_monic, hr ?_⟩
    have e2 : u.val.map (algebraMap x.1 K) = g⁻¹.val * r y * g.val := congrArg Units.val e
    rw [← aeval_def, ← aeval_map_algebraMap K, ← Matrix.charpoly_map, e2, Matrix.charpoly_mul_comm, Units.mul_inv_cancel_left, ← aeval_algHom_apply,
      aeval_self_charpoly, map_zero]
  refine ⟨fun ⟨g, h⟩ => ⟨key y g h, key y⁻¹ g (by simpa [mul_assoc] using inv_mem h)⟩, fun ⟨h, h'⟩ => ?_⟩
  obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₂ hK x
  obtain ⟨n, hn⟩ := exists_bound_of_fg hK r ht _ (fg_adjoin_of_finite (s := {y.1, y⁻¹.1}) (Set.toFinite _) (by rintro _ (rfl | rfl) <;> assumption))
  refine lattice_exists_conj_mem_maximalCompact_of_bounded_zpow hK _ (t ^ n) fun i => ?_
  rw [map_zpow₀, ← map_zpow (Units.map r.toMonoidHom)]
  refine hn (y ^ i).1 ?_
  obtain ⟨m, rfl | rfl⟩ := i.eq_nat_or_neg
  · rw [zpow_natCast, Units.val_pow_eq_pow_val]; exact pow_mem (Algebra.subset_adjoin (R := x.1) (by simp)) m
  · rw [_root_.zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]; exact pow_mem (Algebra.subset_adjoin (R := x.1) (by simp)) m

theorem torsion_or_finite_picard_quotient [Finite ka] (hK : B.IsFunField ka K) (D : B.HDiv ka K) :
    (∃ n : ℤ, n ≠ 0 ∧ n • D ∈ B.Prin ka K) ∨ Finite (B.HDiv ka K ⧸ (B.Prin ka K ⊔ AddSubgroup.zmultiples D)) := by
  choose S hS using (FunctionFieldLFunctionRoots.functionFieldDivisorFiniteness_holds ka K hK).2.1
  have dz : ∀ n : ℤ, (n • D).deg = n * D.deg := fun n => map_zsmul (B.degHom ka K) n D
  by_cases h : D.deg = 0
  · choose f hf hp using fun n : ℤ => hS 0 (n • D) (by rw [dz, h, mul_zero])
    obtain ⟨a, b, hab, e⟩ := Finite.exists_ne_map_eq_of_infinite fun n => (⟨f n, hf n⟩ : S 0)
    refine .inl ⟨a - b, sub_ne_zero.2 hab, ?_⟩
    have := sub_mem (hp a) (hp b)
    rwa [show f a = f b from congrArg Subtype.val e, sub_sub_sub_cancel_right, ← sub_smul] at this
  · refine .inr (Set.finite_univ_iff.1 ((((Finset.Ico 0 |D.deg|).biUnion S).finite_toSet.image QuotientAddGroup.mk).subset ?_))
    rintro ⟨F⟩ -
    obtain ⟨F', h1, h2⟩ := hS (F.deg % D.deg) (F - (F.deg / D.deg) • D) (by
      rw [show (F - _ : B.HDiv ka K).deg = F.deg - _ from map_sub (B.degHom ka K) _ _, Int.emod_def, mul_comm]; exact congrArg _ (dz _))
    refine ⟨F', Finset.mem_biUnion.2 ⟨_, Finset.mem_Ico.2 ⟨Int.emod_nonneg _ h, Int.emod_lt_abs _ h⟩, h1⟩, QuotientAddGroup.eq.2 ?_⟩
    convert AddSubgroup.add_mem_sup h2 (AddSubgroup.zsmul_mem_zmultiples D (F.deg / D.deg)) using 1
    abel
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
