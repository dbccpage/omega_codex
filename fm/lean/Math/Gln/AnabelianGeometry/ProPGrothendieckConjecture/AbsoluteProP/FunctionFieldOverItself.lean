import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.SymbolSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Families.GroupQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MarkedLine.IntegerPoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.AddedCuspUniqueness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.SystemsOfRoots
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.Torsion.CuspSeparation

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Multiplicative AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.CurveSurfaceGroup (Grp NuO Ine)
section
variable {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P]
theorem range_eq_closure_zpowers [T2Space P] (e : Multiplicative ℤ_[p] →* P) (ec : Continuous e) : Set.range e = closure (Subgroup.zpowers (e (ofAdd 1)) : Set P) := by
  refine Set.Subset.antisymm ?_ (closure_minimal (t := (e.range : Set P)) (Subgroup.zpowers_le_of_mem ⟨_, rfl⟩) (isCompact_range ec).isClosed)
  rintro _ ⟨t, rfl⟩
  refine (PadicInt.denseRange_natCast (p := p)).induction_on (p := fun s => e (ofAdd s) ∈ closure (Subgroup.zpowers (e (ofAdd 1)) : Set P)) (toAdd t)
    (isClosed_closure.preimage (ec.comp continuous_ofAdd)) fun m => subset_closure ?_
  rw [← nsmul_one, ofAdd_nsmul, map_pow]
  exact pow_mem (Subgroup.mem_zpowers _) m
variable [MeasureValuedCocycles.Pf P]
theorem marks_malnormal {g n : ℕ} (T : CuspidalExtension.ProPSurfaceGroup p g n P) (hy : 2 < 2 * g + n) {i i' : Fin n} {y : P} {s t} (e : y * T.c i s * y⁻¹ = T.c i' t) (h : T.c i' t ≠ 1) :
    i = i' ∧ ∃ r, y = T.c i r := by
  obtain ⟨x, -, hx, -⟩ := CuspidalExtension.finiteOrderExponent_CZ_holds p g n P T _ hy h
  have cu := (CuspidalExtension.unitriangular_CU_holds p g n P T hy).2.2
  obtain ⟨a, ha⟩ := (hx (T.c i' (ofAdd 1))).1 ((Commute.all _ _).map (T.c i'))
  obtain ⟨b, hb⟩ := (hx (y * T.c i (ofAdd 1) * y⁻¹)).1 (e ▸ ((Commute.all _ _).map (T.c i)).map (MulAut.conj y))
  have c : Commute (y * T.c i (ofAdd 1) * y⁻¹) (T.c i' (ofAdd 1)) := by rw [ha, hb]; exact (Commute.all _ _).map x
  obtain ⟨u, hu⟩ := (cu i').2.1 _ c
  obtain ⟨v, hv⟩ := (cu i).2.1 (y⁻¹ * T.c i' (ofAdd 1) * y) (by
    have := c.symm.map (MulAut.conj y⁻¹)
    simpa [mul_assoc] using this)
  have k := MeasureValuedCocycles.map_apply_ofAdd_eq_conj_of_one (T.c i) (T.c i') (.id P) continuous_id (toAdd u) y⁻¹ (by rw [ofAdd_toAdd, ← hu]; simp [mul_assoc]) (toAdd v)
  rw [ofAdd_toAdd, MonoidHom.id_apply, ← hv, inv_inv] at k
  have w : IsUnit (toAdd u) := .of_mul_eq_one _ ((cu i').1 (mul_left_cancel (mul_right_cancel k))).symm
  obtain ⟨rfl, o⟩ := (cu i).2.2 i' w.unit (isConj_iff.2 ⟨y, hu⟩).symm
  obtain rfl : u = ofAdd 1 := congrArg Units.val o
  exact ⟨rfl, (cu _).2.1 y (mul_inv_eq_iff_eq_mul.1 hu)⟩
theorem exists_ker_conj_valuationSubring_of_inertia_image_eq {C : CuspidalExtension.FunctionFieldGaloisData} {S : Finset (Place C.k C.M)} {π : C.H →* P} (hπ : Grp p S π) (nc : ∃ x y : P, ¬ Commute x y) {V : Place C.k C.M} {O : ValuationSubring C.Ω} (hO : O.comap (algebraMap C.M C.Ω) = V.1) :
    (∃ e : Multiplicative ℤ_[p] →ₜ* P, π '' {δ | Ine V O δ} = Set.range e) ∧
      ∀ (V' : Place C.k C.M) O' δ δ', Ine V O δ → Ine V' O' δ' → π δ = π δ' → π δ ≠ 1 → ∃ n, π n = 1 ∧ ∀ z, n z ∈ O' ↔ z ∈ O := by
  obtain ⟨⟨ε, hε⟩, -, gx⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.curveGroupExists_holds p C.k C.M C.Ω S
  have hP := CuspidalExtension.Pp_of_proP (gx P π hπ).1
  replace gx := (gx P π hπ).2 ε hε
  refine ⟨?_, fun V' O' δ δ' h h' e o => ?_⟩
  · obtain ⟨ν, hν⟩ := gx _ O hO
    obtain ⟨c, hc⟩ := ((CuspidalExtension.padicPowersInProPGroups_holds p).2.2 P hP (π ν)).exists
    exact ⟨c, AbsoluteGenusZero.image_inertia_eq_range_oneParameter hP hπ.1 hε hν c.toMonoidHom c.continuous hc⟩
  let b : Fin S.card → Place C.k C.M := fun c => S.equivFin.symm c
  have mS : ∀ V, V ∈ S ↔ ∃ a, b a = V := fun V => ⟨fun hV => ⟨S.equivFin ⟨V, hV⟩, by simp [b]⟩, fun ⟨c, hc⟩ => hc ▸ (S.equivFin.symm c).2⟩
  have m : ∀ {V O δ}, Ine V O δ → π δ ≠ 1 → ∃ a, b a = V := fun h o => (mS _).1 (by_contra fun k => o ((hπ.2.2 _).2 fun U _ _ _ hU => hU _ _ _ k h))
  obtain ⟨a, rfl⟩ := m h o
  obtain ⟨a', rfl⟩ := m h' (e ▸ o)
  have pw := fun V => AbsoluteGrothendieck.CurveSurfaceGroup.inertia_image_finite_pGroup_holds p C.k C.M C.Ω ε V hε
  have : ∀ a, ∃ ν, AbsoluteGrothendieck.CurveSurfaceGroup.IsCanonicalGeneratorAt₂ p ε (b a) ν := fun a => by
    obtain ⟨O, h⟩ := (pw (b a)).1
    obtain ⟨ν, hν⟩ := gx _ O h
    exact ⟨ν, O, hν⟩
  choose ν n1 using this
  obtain ⟨g, T, -, t2, -⟩ := CuspidalExtension.exists_system_cusps_isConj_and_eq (x := fun a => π (ν a)) hε hπ ⟨Subtype.val_injective.comp S.equivFin.symm.injective, mS, fun a => ⟨_, n1 a, .refl _⟩⟩ a
  have hy := OrbifoldSurfaceGroup.to_hyp T (.id _) Function.surjective_id nc
  have im : ∀ a (O : ValuationSubring C.Ω), O.comap (algebraMap C.M C.Ω) = (b a).1 → ∃ q, π '' {δ | Ine (b a) O δ} = Set.range fun t => q * T.c a t * q⁻¹ := fun a O e => by
    obtain ⟨μ, hμ⟩ := gx _ O e
    have := CuspidalExtension.isConj_cyclotomic_map_conj_inertia_generator (γ := 1) (δ := μ) hP hπ.1 hε ⟨O, hμ⟩ (n1 a) (fun z z' e => by rw [(algebraMap C.M C.Ω).injective e]) (by simp) _ (t2 a)
    rw [map_one] at this
    obtain ⟨q, hq⟩ := isConj_iff.1 this
    exact ⟨q, AbsoluteGenusZero.image_inertia_eq_range_oneParameter hP hπ.1 hε hμ ((MulAut.conj q).toMonoidHom.comp (T.c a).toMonoidHom) (show Continuous fun t => q * T.c a t * q⁻¹ by fun_prop) hq⟩
  obtain ⟨q, hq⟩ := im a O hO
  obtain ⟨q', hq'⟩ := im a' O' h'.1
  obtain ⟨s, hs⟩ := hq.le ⟨δ, h, rfl⟩
  obtain ⟨t, ht⟩ := hq'.le ⟨δ', h', e.symm⟩
  dsimp only at hs ht
  have s1 : T.c a s ≠ 1 := fun k => o (by rw [← hs, k]; simp)
  obtain rfl := (marks_malnormal T hy (i := a') (y := q⁻¹ * q') (s := t) (by
    rw [mul_inv_rev, inv_inv, show q⁻¹ * q' * T.c a' t * (q'⁻¹ * q) = q⁻¹ * (q' * T.c a' t * q'⁻¹) * q by group, ht, ← hs]; group) s1).1
  obtain ⟨d, hd⟩ := (pw _).2.1 O O' hO h'.1
  obtain ⟨r, hr⟩ := hq.le ⟨d⁻¹ * δ' * d, ⟨hO, fun z => by
    rw [hd, h'.2, hd]
    exact Iff.of_eq (congrArg _ (d.apply_symm_apply _).symm)⟩, rfl⟩
  dsimp only at hr
  rw [map_mul, map_mul, map_inv, ← e, ← hs] at hr
  obtain ⟨-, w, hw⟩ := marks_malnormal T hy (i := a') (y := q⁻¹ * π d * q) (s := r) (by
    rw [show q⁻¹ * π d * q * T.c a' r * (q⁻¹ * π d * q)⁻¹ = q⁻¹ * π d * (q * T.c a' r * q⁻¹) * (π d)⁻¹ * q by group, hr]; group) s1
  obtain ⟨η, h1, h2⟩ := hq.ge ⟨w, rfl⟩
  refine ⟨d * η⁻¹, by rw [map_mul, map_inv, h2]; dsimp only; rw [← hw]; group, fun z => ?_⟩
  rw [AlgEquiv.mul_apply, ← hd, h1.2]
  exact Iff.of_eq (congrArg _ (η.apply_symm_apply z))
end
def functionFieldOverSelf (k M Ω : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
    [Field Ω] [Algebra M Ω] [IsAlgClosed Ω] [a : Algebra.IsAlgebraic M Ω] : CuspidalExtension.FunctionFieldGaloisData :=
  haveI : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  { k := k, M := M, Ω := Ω, L := M, i11 := ⟨inferInstance, a⟩, i16 := (isGalois_and_compactSpace_of_isAlgClosed M Ω).1, kp := fun γ c => ⟨c, γ.commutes _⟩ }
theorem inertiaUniquePlaceCyclic_holds : InertiaUniquePlaceCyclic := by
  rintro p hp K Ω E _ _ _ _ _ _ L _ _ _ _ j p2 ⟨⟨C, c, k⟩, jc, -, x, x1, y, y1, n⟩ V hV
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have := algebraicClosure.isAlgClosure K Ω
  have := IsAlgClosure.isAlgClosed K (K := algebraicClosure K Ω)
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  let h := j.subgroupMap (Ge L)
  have h1 : Continuous h := (jc.comp continuous_subtype_val).subtype_mk _
  have h2 : Function.Surjective h := j.subgroupMap_surjective _
  have h3 : h.ker = MaxProPUnramifiedKernel L C p := by
    ext s
    rw [MonoidHom.mem_ker, Subtype.ext_iff, ← Subgroup.mem_map_iff_mem (Ge L).subtype_injective, ← k]
    rfl
  obtain ⟨⟨_, _, -⟩, -⟩ := ProSigmaSurfaceGroups.res_main K Ω L C c {p} _ h h1 h2 (by rw [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel L C hp.out, h3])
  have : MeasureValuedCocycles.Pf ((Ge L).map j) := {}
  obtain ⟨⟨_, _, _, _, -⟩, al, -, -, ψ, S, q1, -, q2, -, q3⟩ := geometricGroup_comparison p K Ω L C c
  let D := functionFieldOverSelf (algebraicClosure K Ω) (CurvesBelowTowersStatements.GeometricFunctionField L) Ω
  let π := h.comp ψ.toMonoidHom
  have hπ : Grp p S π := ⟨h1.comp q1, h2.comp ψ.surjective, fun γ => (SetLike.ext_iff.1 h3 _).trans (q3 γ)⟩
  let f := fun (W : ValuationSubring Ω) (hW : IsPlaceTrivialOnConstants K W) => (⟨W.comap (algebraMap (CurvesBelowTowersStatements.GeometricFunctionField L) Ω), fun c => hW.2 _ (mem_algebraicClosure_iff.1 c.2), fun e => hW.1
    (valuationSubring_eq_top_of_isAlgebraic (A := CurvesBelowTowersStatements.GeometricFunctionField L) W fun a => (show a ∈ W.comap (algebraMap (CurvesBelowTowersStatements.GeometricFunctionField L) Ω) from e ▸ trivial))⟩ : Place (algebraicClosure K Ω) (CurvesBelowTowersStatements.GeometricFunctionField L))
  have key : ∀ W hW u, u ∈ DecompositionImage j W ∩ (Ge L).map j ↔ ∃ δ, Ine (f W hW) W δ ∧ (π δ).1 = u := fun W hW u => by
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, t, ht, e⟩
      obtain ⟨w, -, hw⟩ := k.le (show t⁻¹ * s ∈ j.ker by rw [MonoidHom.mem_ker, map_mul, map_inv, e, inv_mul_cancel])
      have : s ∈ Ge L := by simpa using mul_mem ht (hw ▸ w.2 : t⁻¹ * s ∈ Ge L)
      obtain ⟨δ, hδ⟩ := ψ.surjective ⟨s, this⟩
      exact ⟨δ, ⟨rfl, fun z => by rw [← q2, hδ]; exact (hs z).symm⟩, congrArg (fun a : Ge L => j a) hδ⟩
    · rintro ⟨δ, hδ, rfl⟩
      exact ⟨⟨ψ δ, fun z => by rw [q2]; exact (hδ.2 z).symm, rfl⟩, (π δ).2⟩
  obtain ⟨⟨e, he⟩, H⟩ := exists_ker_conj_valuationSubring_of_inertia_image_eq (C := D) hπ ⟨h ⟨x, x1⟩, h ⟨y, y1⟩, fun o => n (by
    rw [map_mul, map_mul]; exact congrArg Subtype.val o.eq)⟩ (V := f V hV) (O := V) rfl
  refine ⟨⟨_, Eq.trans (Set.ext fun u => (key V hV u).trans ?_) (range_eq_closure_zpowers (((Ge L).map j).subtype.comp e.toMonoidHom) (continuous_subtype_val.comp e.continuous))⟩,
    fun W hW u u1 u2 u3 u4 => ?_⟩
  · refine ⟨fun ⟨δ, a, b⟩ => ?_, fun ⟨t, b⟩ => ?_⟩
    · obtain ⟨t, ht⟩ := he.le ⟨δ, a, rfl⟩
      exact ⟨t, (congrArg Subtype.val ht).trans b⟩
    · obtain ⟨δ, a, ht⟩ := he.ge ⟨t, rfl⟩
      exact ⟨δ, a, (congrArg Subtype.val ht).trans b⟩
  obtain ⟨δ, a, rfl⟩ := (key V hV u).1 ⟨u3, u1⟩
  obtain ⟨δ', a', b⟩ := (key W hW _).1 ⟨u4, u1⟩
  obtain ⟨m, m1, m2⟩ := H _ W δ δ' a a' (Subtype.ext b.symm) fun o => u2 (congrArg Subtype.val o)
  exact ⟨ψ m, congrArg Subtype.val m1, fun z => (Iff.of_eq (congrArg (· ∈ W) (q2 m z))).trans (m2 z)⟩
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
