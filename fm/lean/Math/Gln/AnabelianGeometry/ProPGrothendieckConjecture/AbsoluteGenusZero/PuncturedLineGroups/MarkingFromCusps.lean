import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CurveGroupSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MarkedLine.Main

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.CurveSurfaceGroup (Grp IsCuspGeneratorFamily NuO Ine Eps FixesMaxProPUnramifiedExtension)
variable {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] [Pf P]
theorem conj_padic_hom_mul_of_conj (f g : Multiplicative ℤ_[p] →ₜ* P) {u v : ℤ_[p]} (q : P) (h : q * f (ofAdd u) * q⁻¹ = g (ofAdd v)) (t : ℤ_[p]) : q * f (ofAdd (u * t)) * q⁻¹ = g (ofAdd (v * t)) :=
  DFunLike.congr_fun (continuous_hom_padicInt_ext_one (((MulAut.conj q).toMonoidHom.comp f.toMonoidHom).comp (AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft u)))
    (g.toMonoidHom.comp (AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft v))) (show Continuous fun t : Multiplicative ℤ_[p] => q * f (ofAdd (u * toAdd t)) * q⁻¹ by fun_prop)
    (show Continuous fun t : Multiplicative ℤ_[p] => g (ofAdd (v * toAdd t)) by fun_prop) (by simpa using h)) (ofAdd t)
theorem range_conj_cusp_ne_singleton_one {r : ℕ} (T : CuspidalExtension.ProPSurfaceGroup p 0 r P) (hr : 2 < r) (i q) : (Set.range fun t => q * T.c i t * q⁻¹) ≠ {1} := fun e =>
  one_ne_zero (α := ℤ_[p]) (((unitriangular_CU_holds p 0 r P T (by omega)).2.2 i).1 (a₁ := ofAdd 1) (a₂ := 1) ((conj_eq_one_iff.1 (e.le ⟨_, rfl⟩)).trans (map_one _).symm))
theorem exists_injective_isConj_cusp_of_subset {r r' : ℕ} (T : CuspidalExtension.ProPSurfaceGroup p 0 r P) (T' : CuspidalExtension.ProPSurfaceGroup p 0 r' P) (hr : 2 < r) (h : CuspidalInertiaGroups T ⊆ CuspidalInertiaGroups T') :
    ∃ (σ : Fin r → Fin r') (u : ℤ_[p]ˣ), Function.Injective σ ∧ ∀ i, IsConj (T'.c (σ i) (ofAdd u.1)) (T.c i (ofAdd 1)) := by
  classical
  have cu := (unitriangular_CU_holds p 0 r P T (by omega)).2.2
  have : ∀ i, ∃ (a : Fin r') (u : ℤ_[p]ˣ) (q : P), q * T'.c a (ofAdd u.1) * q⁻¹ = T.c i (ofAdd 1) := fun i => by
    obtain ⟨a, q, e⟩ := (h (.inr ⟨i, 1, rfl⟩)).resolve_left (range_conj_cusp_ne_singleton_one T hr i 1)
    obtain ⟨u, e1⟩ := e.le ⟨ofAdd 1, rfl⟩
    obtain ⟨v, e2⟩ := e.ge ⟨ofAdd 1, rfl⟩
    simp only [one_mul, inv_one, mul_one] at e1 e2
    have := conj_padic_hom_mul_of_conj (T'.c a) (T.c i) (v := toAdd v) q e2.symm (toAdd u)
    rw [one_mul] at this
    exact ⟨a, Units.mkOfMulEqOne (toAdd u) (toAdd v) (mul_comm (toAdd v) _ ▸ congrArg toAdd ((cu i).1 (this.symm.trans e1))), q, e1⟩
  choose σ u q e using this
  have inj : Function.Injective σ := fun i j k => by
    have := conj_padic_hom_mul_of_conj _ _ _ (e i) ((u i)⁻¹ * u j).1
    rw [one_mul, ← Units.val_mul, mul_inv_cancel_left, k] at this
    exact ((cu j).2.2 i _ ((isConj_iff.2 ⟨_, this⟩).symm.trans (isConj_iff.2 ⟨_, e j⟩))).1
  refine ⟨σ, u ⟨0, by omega⟩, inj, fun i => ?_⟩
  generalize (⟨0, _⟩ : Fin r) = j
  have := (padicPowersInProPGroups_holds p).1
  obtain ⟨l, -, -, l1⟩ := (surfaceUniversalProperty_holds p 0 r' P T' _ (padicPowersInProPGroups_holds p).2.1 Fin.elim0 Fin.elim0 (fun a => ofAdd ((Pi.single (σ i) 1 - Pi.single (σ j) 1 : Fin r' → ℤ_[p]) a)) (by
    simp [CuspidalExtension.rel, List.prod_ofFn, ← ofAdd_sum, -ofAdd_sub])).exists
  have k : ∀ a, l (T.c a (ofAdd 1)) = ofAdd ((Pi.single (σ i) 1 - Pi.single (σ j) 1 : Fin r' → ℤ_[p]) (σ a) * u a) := fun a => by
    have := conj_padic_hom_mul_of_conj (l.comp (T'.c (σ a))) (.id _) 1 (u := 1) (by rw [one_mul, inv_one, mul_one]; exact l1 _) (u a)
    rw [← e, map_mul, map_mul, map_inv, mul_inv_cancel_comm]
    simpa using this
  have o := congrArg (fun x => toAdd (l x)) T.one
  simp only [CuspidalExtension.rel, List.ofFn_zero, List.prod_nil, one_mul, map_list_prod, List.map_ofFn, List.prod_ofFn, Function.comp_def, k, toAdd_prod, toAdd_ofAdd, map_one, toAdd_one, Pi.sub_apply,
    Pi.single_apply, inj.eq_iff, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at o
  rw [← sub_eq_zero.1 o]
  exact isConj_iff.2 ⟨_, e i⟩
variable {C : FunctionFieldGaloisData} {S : Finset (Place C.k C.M)} {π : C.H →* P} {ε : ℕ → C.k}
variable (π) in
def placeInertiaImages : Set (Set P) := {H | ∃ (V : Place C.k C.M) (O : ValuationSubring C.Ω), O.comap (algebraMap C.M C.Ω) = V.1 ∧ H = π '' {δ | Ine V O δ}}
omit [Fact p.Prime] [Pf P] in
theorem inertia_image_eq_one_of_notMem (hπ : Grp p S π) {O : ValuationSubring C.Ω} {V : Place C.k C.M} (e : O.comap (algebraMap C.M C.Ω) = V.1) (hV : V ∉ S) : π '' {δ | Ine V O δ} = {1} :=
  Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, ⟨e, fun _ => Iff.rfl⟩, map_one _⟩, by
    rintro _ ⟨δ, hδ, rfl⟩
    exact (hπ.2.2 _).2 fun U _ _ _ hU => hU V O δ hV hδ⟩
theorem exists_inertia_image_eq_range_conj_cusp {r : ℕ} {T : CuspidalExtension.ProPSurfaceGroup p 0 r P} {b} (hπ : Grp p S π) (hε : Eps p ε) (hb : IsCuspGeneratorFamily p ε S π b fun a => T.c a (ofAdd 1)) {O : ValuationSubring C.Ω} {a} (e : O.comap (algebraMap C.M C.Ω) = (b a).1) :
    ∃ q, π '' {δ | Ine (b a) O δ} = Set.range fun t => q * T.c a t * q⁻¹ := by
  obtain ⟨μ, hμ⟩ := ((AbsoluteGrothendieck.CurveSurfaceGroup.curveGroupExists_holds p C.k C.M C.Ω S).2.2 P π hπ).2 ε hε _ O e
  obtain ⟨ν, n1, n2⟩ := hb.2.2 a
  have := isConj_cyclotomic_map_conj_inertia_generator (γ := 1) (δ := μ) T.pro hπ.1 hε ⟨O, hμ⟩ n1 (fun z z' e => by rw [(algebraMap C.M C.Ω).injective e]) (by simp) _ n2
  rw [map_one] at this
  obtain ⟨q, hq⟩ := isConj_iff.1 this
  exact ⟨q, image_inertia_eq_range_oneParameter T.pro hπ.1 hε hμ ((MulAut.conj q).toMonoidHom.comp (T.c a).toMonoidHom) (show Continuous fun t => q * T.c a t * q⁻¹ by fun_prop) hq⟩
theorem inertia_groups_eq_of_cus {r : ℕ} {T : CuspidalExtension.ProPSurfaceGroup p 0 r P} {b} (hπ : Grp p S π) (hε : Eps p ε) (hb : IsCuspGeneratorFamily p ε S π b fun a => T.c a (ofAdd 1)) : CuspidalInertiaGroups T = placeInertiaImages π := by
  refine Set.ext fun H => ⟨?_, ?_⟩
  · rintro (rfl | ⟨a, q, rfl⟩)
    · have : Infinite (Place C.k C.M) := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.infinite_places
      obtain ⟨V, m⟩ := Infinite.exists_notMem_finset S
      obtain ⟨O, e⟩ := (AbsoluteGrothendieck.CurveSurfaceGroup.inertia_image_finite_pGroup_holds p C.k C.M C.Ω ε V hε).1
      exact ⟨V, O, e, (inertia_image_eq_one_of_notMem hπ e m).symm⟩
    · obtain ⟨ν, ⟨O, hO⟩, n2⟩ := hb.2.2 a
      obtain ⟨w, hw⟩ := isConj_iff.1 n2
      obtain ⟨g, hg⟩ := hπ.2.1 (q * w)
      obtain ⟨O', hO'⟩ := exists_nuO_conj hO g
      refine ⟨_, O', hO'.1.1, (image_inertia_eq_range_oneParameter T.pro hπ.1 hε hO' ((MulAut.conj q).toMonoidHom.comp (T.c a).toMonoidHom) (show Continuous fun t => q * T.c a t * q⁻¹ by fun_prop) ?_).symm⟩
      change q * T.c a (ofAdd 1) * q⁻¹ = _
      rw [map_mul, map_mul, map_inv, hg, show T.c a (ofAdd 1) = _ from hw.symm]
      group
  · rintro ⟨V, O, e, rfl⟩
    by_cases hV : V ∈ S
    · obtain ⟨a, rfl⟩ := (hb.2.1 _).1 hV
      exact .inr ⟨a, exists_inertia_image_eq_range_conj_cusp hπ hε hb e⟩
    · exact .inl (inertia_image_eq_one_of_notMem hπ e hV)
theorem exists_cus_of_inertia_groups_eq {r : ℕ} (T : CuspidalExtension.ProPSurfaceGroup p 0 r P) (hr : 2 < r) (hg : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen C.k C.M = 0) (hπ : Grp p S π) (h : CuspidalInertiaGroups T = placeInertiaImages π) : ∃ ε b, Eps p ε ∧ IsCuspGeneratorFamily p ε S π b fun a => T.c a (ofAdd 1) := by
  obtain ⟨⟨ε, hε⟩, -, gx⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.curveGroupExists_holds p C.k C.M C.Ω S
  have nu : ∀ ε, Eps p ε → ∀ V, ∃ ν : C.H, AbsoluteGrothendieck.CurveSurfaceGroup.IsCanonicalGeneratorAt₂ p ε V ν := fun ε hε V => by
    obtain ⟨O, h⟩ := (AbsoluteGrothendieck.CurveSurfaceGroup.inertia_image_finite_pGroup_holds p C.k C.M C.Ω ε V hε).1
    exact ((gx P π hπ).2 ε hε _ O h).imp fun ν hν => ⟨O, hν⟩
  choose ν n1 using nu ε hε
  let b : Fin S.card → Place C.k C.M := fun a => S.equivFin.symm a
  have bi : Function.Injective b := Subtype.val_injective.comp S.equivFin.symm.injective
  have mS : ∀ V, V ∈ S ↔ ∃ a, b a = V := fun V => ⟨fun m => ⟨S.equivFin ⟨V, m⟩, by simp [b]⟩, fun ⟨a, e⟩ => e ▸ (S.equivFin.symm a).2⟩
  obtain ⟨V, O, e, f⟩ := h.le (.inr ⟨⟨0, by omega⟩, 1, rfl⟩)
  obtain ⟨o, -⟩ := (mS V).1 (by_contra fun m => range_conj_cusp_ne_singleton_one T hr _ _ (f.trans (inertia_image_eq_one_of_notMem hπ e m)))
  obtain ⟨g, T', t1, t2, -⟩ := exists_system_cusps_isConj_and_eq (x := fun a => π (ν (b a))) hε hπ ⟨bi, mS, fun a => ⟨_, n1 _, .refl _⟩⟩ o
  obtain rfl : g = 0 := by omega
  have k := h.trans (inertia_groups_eq_of_cus (T := T') hπ hε ⟨bi, mS, fun a => ⟨_, n1 _, t2 a⟩⟩).symm
  obtain ⟨σ, u, s1, s2⟩ := exists_injective_isConj_cusp_of_subset T T' hr k.le
  have l1 : r ≤ S.card := by simpa using Fintype.card_le_of_injective σ s1
  obtain ⟨τ, -, s3, -⟩ := exists_injective_isConj_cusp_of_subset T' T (by omega) k.ge
  have s4 := (Fintype.bijective_iff_injective_and_card σ).2 ⟨s1, le_antisymm (Fintype.card_le_of_injective σ s1) (Fintype.card_le_of_injective τ s3)⟩
  refine ⟨_, b ∘ σ, rootSystem_pow_padic_unit hε u, bi.comp s1, fun V => (mS V).trans s4.2.exists, fun a => ?_⟩
  obtain ⟨μ, O, hμ⟩ := nu _ (rootSystem_pow_padic_unit hε u) (b (σ a))
  exact ⟨μ, ⟨O, hμ⟩, (puncturedCurve_key' T.pro hπ.1 hε (n1 _) hμ.1 (fun t e r h1 h2 => by rw [hμ.2 t e r h1 h2]; simp only [map_pow]) _ (t2 _)).symm.trans (s2 a)⟩
end ProPGrothendieck.AbsoluteGenusZero
