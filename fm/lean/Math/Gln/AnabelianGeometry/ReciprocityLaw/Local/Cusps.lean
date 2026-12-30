import Gln.AnabelianGeometry.ReciprocityLaw.Local.CuspsStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.RootsOfUnityTheorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Local
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc ConjCyc)
open AbsoluteGrothendieck.ClassGroupPTorsion (GaM)
open AbsoluteGrothendieck.CurveSurfaceGroup (Ine)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll)
open AbsoluteGrothendieck.NodalCurveGraphOfGroups (ProfiniteInt₂ PwA)

namespace Cusps

theorem rel_eq_prod {Q : Type} [CommGroup Q] {g n : ℕ} (a b : Fin g → Q) (c : Fin n → Q) :
    AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel a b c = ∏ i, c i := by
  simp [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel, List.prod_ofFn]

variable {F : Type} [Group F] [TopologicalSpace F] {g n : ℕ} {a b : Fin g → F} {c : Fin n → F}

theorem card_unramified (h : PreAll a b c) :
    Nat.card {χ : F →* ℤˣ // IsLocallyConstant χ ∧ ∀ i, χ (c i) = 1} = 2 ^ (g + g) := by
  have universal (x y : Fin g → ℤˣ) := h.2 ℤˣ x y (fun _ => 1) (by simp [rel_eq_prod])
  let e (χ : {χ : F →* ℤˣ // IsLocallyConstant χ ∧ ∀ i, χ (c i) = 1}) :
      (Fin g → ℤˣ) × (Fin g → ℤˣ) := (χ.1 ∘ a, χ.1 ∘ b)
  rw [Nat.card_eq_of_bijective e ⟨fun χ χ' hχ => ?_, fun z => ?_⟩]
  · simp [pow_add]
  · exact Subtype.ext ((universal (χ'.1 ∘ a) (χ'.1 ∘ b)).unique
      ⟨χ.2.1, congrFun (congrArg Prod.fst hχ), congrFun (congrArg Prod.snd hχ), χ.2.2⟩
      ⟨χ'.2.1, fun _ => rfl, fun _ => rfl, χ'.2.2⟩)
  · obtain ⟨χ, hχ, ha, hb, hc⟩ := (universal z.1 z.2).exists
    exact ⟨⟨χ, hχ, hc⟩, Prod.ext (funext ha) (funext hb)⟩

variable [IsTopologicalGroup F] {x y z : F}

theorem mem_cyc (x : F) : x ∈ Cyc x := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers x)

theorem eq_one_of_mem_cyc {Q : Type} [Group Q] {χ : F →* Q} (hχ : IsLocallyConstant χ) (hx : χ x = 1)
    (hy : y ∈ Cyc x) : χ y = 1 :=
  Subgroup.topologicalClosure_minimal (t := χ.ker) _ (Subgroup.zpowers_le.2 hx)
    (hχ.isClosed_fiber 1) hy

theorem eq_one_of_conjCyc {Q : Type} [Group Q] {χ : F →* Q} (hχ : IsLocallyConstant χ) (hx : χ x = 1)
    (h : ConjCyc x y) : χ y = 1 := by
  obtain ⟨d, hd⟩ := h
  exact eq_one_of_mem_cyc hχ (x := d * x * d⁻¹) (by simp [hx]) (hd.le (mem_cyc y))

theorem prod_eq_one (h : PreAll a b c) {x : Fin n → F} (hx : x ∈ Cyc c) {Q : Type} [CommGroup Q]
    {χ : F →* Q} (hχ : IsLocallyConstant χ) : ∏ i, χ (x i) = 1 := by
  let _ : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  let ψ : (Fin n → F) →* Q := .mk' (fun x => ∏ i, χ (x i)) (by simp [Finset.prod_mul_distrib])
  have hψ : Continuous ψ := (continuous_of_discreteTopology (f := fun q : Fin n → Q => ∏ i, q i)).comp
    (continuous_pi fun i => hχ.continuous.comp (continuous_apply i))
  refine eq_one_of_mem_cyc (χ := ψ) ((IsLocallyConstant.iff_continuous _).2 hψ) ?_ hx
  change ∏ i, χ (c i) = 1
  simpa [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel, map_list_prod, List.prod_ofFn] using congrArg χ h.1

variable [CompactSpace F]

theorem image_cyc {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (f : F →* H) (hf : Continuous f) (x : F) : f '' Cyc x = Cyc (f x) := by
  rw [Cyc, Cyc, Subgroup.topologicalClosure_coe, Subgroup.topologicalClosure_coe,
    ← hf.isClosedMap.closure_image_eq_of_continuous hf, ← MonoidHom.map_zpowers, Subgroup.coe_map]

theorem cyc_map {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (f : F →* H) (hf : Continuous f) (h : Cyc x = Cyc y) : Cyc (f x) = Cyc (f y) :=
  SetLike.coe_injective (by rw [← image_cyc f hf, h, image_cyc f hf])

variable [T2Space F]

theorem cyc_conj (d : F) (h : Cyc x = Cyc y) : Cyc (d * x * d⁻¹) = Cyc (d * y * d⁻¹) :=
  cyc_map (MulAut.conj d).toMonoidHom (IsTopologicalGroup.continuous_conj d) h

theorem conjCyc_of_eq {d e : F} (h : Cyc (d * x * d⁻¹) = Cyc (e * y * e⁻¹)) : ConjCyc x y :=
  ⟨e⁻¹ * d, by simpa [mul_assoc] using (cyc_conj e⁻¹ h).symm⟩

theorem conjCyc_symm (h : ConjCyc x y) : ConjCyc y x :=
  h.elim fun e he => conjCyc_of_eq (d := 1) (e := e) (by simpa using he)

theorem conjCyc_of_common (h : ConjCyc x z) (h' : ConjCyc y z) : ConjCyc x y := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨e, he⟩ := h'
  exact conjCyc_of_eq (hd.symm.trans he)

theorem exists_image_inertia {k M : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M]
    [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M]
    [IsScalarTower k (RatFunc k) M] {P : Fin n → AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k M} {ρ : GaM M →* F}
    (h : AbsoluteGrothendieck.CurveGroupType.GeneratesInertiaImages P ρ c) {i : Fin n} {O' : ValuationSubring (AlgebraicClosure M)}
    (hO' : O'.comap (algebraMap M _) = (P i).1) :
    ∃ d, ρ '' {γ | Ine (P i) O' γ} = Cyc (d * c i * d⁻¹) := by
  obtain ⟨O, hO, hc⟩ := h i
  obtain ⟨δ, hδ⟩ := AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure.as_conj hO hO'
  refine ⟨ρ δ, .trans (Set.Subset.antisymm ?_ ?_)
    (image_cyc (MulAut.conj (ρ δ)).toMonoidHom (IsTopologicalGroup.continuous_conj _) (c i))⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨_, (hc _).1 ⟨_, AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure.inertia_conj_of_valuationSubring_iff (g := δ⁻¹) hγ hO (by simp [hδ]), rfl⟩,
      by simp [mul_assoc]⟩
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨γ, hγ, rfl⟩ := (hc f).2 hf
    exact ⟨_, AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure.inertia_conj_of_valuationSubring_iff hγ hO' hδ, by simp⟩

variable [TotallyDisconnectedSpace F]

theorem eq_of_conjCyc (h : PreAll a b c) (hgn : 2 < 2 * g + n) {i j : Fin n}
    (hij : ConjCyc (c i) (c j)) : i = j := by
  obtain ⟨d, hd⟩ := hij
  exact ((AbsoluteGrothendieck.NodalCurveGraphOfGroups.cusp_groups_holds 3 (by decide) F g n a b c h hgn).2 i j d⁻¹ 1 one_pos
    (by simpa using hd.ge (mem_cyc _))).1.symm

theorem exists_equiv {g' n' : ℕ} {a' b' : Fin g' → F} {c' : Fin n' → F} (h : PreAll a b c)
    (h' : PreAll a' b' c') (hgn : 2 < 2 * g + n) (forth : ∀ i, ∃ j, ConjCyc (c' j) (c i))
    (back : ∀ j, ∃ i, ConjCyc (c' j) (c i)) :
    g' = g ∧ ∃ e : Fin n ≃ Fin n', ∀ i j, ConjCyc (c' j) (c i) ↔ j = e i := by
  choose f hf using forth
  have card : 2 ^ (g' + g') = 2 ^ (g + g) := by
    rw [← card_unramified h, ← card_unramified h']
    exact Nat.card_congr (.subtypeEquivRight fun χ => and_congr_right fun hχ =>
      ⟨fun one i => eq_one_of_conjCyc hχ (one _) (hf i),
        fun one j => (back j).elim fun i hi => eq_one_of_conjCyc hχ (one i) (conjCyc_symm hi)⟩)
  have genus : g' + g' = g + g := Nat.pow_right_injective le_rfl card
  have injective : Function.Injective f := fun i j hij =>
    eq_of_conjCyc h hgn (conjCyc_of_common (conjCyc_symm (hf i)) (hij ▸ conjCyc_symm (hf j)))
  have le : n ≤ n' := by simpa using Fintype.card_le_of_injective f injective
  have unique {i j} (hij : ConjCyc (c' j) (c i)) : j = f i :=
    eq_of_conjCyc h' (by omega) (conjCyc_of_common hij (hf i))
  exact ⟨by omega, .ofBijective f ⟨injective, fun j => (back j).imp fun _ hi => (unique hi).symm⟩,
    fun i j => ⟨unique, fun hj => hj ▸ hf i⟩⟩

theorem exists_unit (h : PreAll a b c) (hgn : 2 < 2 * g + n) {x : Fin n → F}
    (hx : ∀ i, ConjCyc (c i) (x i))
    (hprod : ∀ (Q : Type) [CommGroup Q] (χ : F →* Q), IsLocallyConstant χ → ∏ i, χ (x i) = 1) :
    ∃ u : ProfiniteInt₂ˣ, ∀ i, ∃ d, PwA (c i) u (d * x i * d⁻¹) := by
  choose d hd using fun i => conjCyc_symm (hx i)
  choose u hu using fun i =>
    AbsoluteGrothendieck.NodalCurveGraphOfGroups.exists_unit_profinitePow_of_procyclic_eq ((AbsoluteGrothendieck.NodalCurveGraphOfGroups.cusp_groups_holds 3 (by decide) F g n a b c h hgn).1 i) (hd i).symm
  have same (i j : Fin n) : u i = u j := Units.ext <| AbsoluteGrothendieck.NodalCurveGraphOfGroups.profiniteInt_eq_of_residue_modEq fun m => by
    let z (l : Fin n) : ZMod m := (if l = i then 1 else 0) - if l = j then 1 else 0
    obtain ⟨χ, hχ, -, -, hc⟩ := (h.2 (Multiplicative (ZMod m)) 1 1 (fun l => .ofAdd (z l))
      (by rw [rel_eq_prod, ← ofAdd_sum]; simp [z])).exists
    have power (l) : (χ (x l)).toAdd = AbsoluteGrothendieck.NodalCurveGraphOfGroups.ex (u l) m * z l := by
      simpa [hc] using congrArg Multiplicative.toAdd
        (AbsoluteGrothendieck.NodalCurveGraphOfGroups.map_profinitePow_eq_pow_residue χ hχ (hu l) m (Multiplicative.toAdd.injective (by simp)))
    rw [← ZMod.natCast_eq_natCast_iff, ← sub_eq_zero]
    simpa [power, z, mul_sub] using congrArg Multiplicative.toAdd (hprod _ χ hχ)
  obtain hn | ⟨⟨j⟩⟩ := isEmpty_or_nonempty (Fin n)
  · exact ⟨1, hn.elim⟩
  · exact ⟨u j, fun i => ⟨d i, same i j ▸ hu i⟩⟩

end Cusps

open Cusps in
theorem cuspsOfPresentation (p : ℕ) [Fact p.Prime] : CuspsOfPresentation p := by
  intro _ M _ _ _ _ _ F _ _ _ _ _ _ S ρ g n a b c x hρ hs hker hgn h hx hI
  have hxc (i) : Cyc (x i) = Cyc (c i) :=
    cyc_map (Pi.evalMonoidHom (fun _ => F) i) (continuous_apply i) hx
  obtain ⟨m, P, hP, hS⟩ := S.finite_toSet.fin_param
  replace hS (V) : V ∈ S ↔ ∃ j, P j = V := (Set.ext_iff.1 hS V).symm
  have riemann (ε) := AbsoluteGrothendieck.CurveGroupType.curveGroupTypeMarked_holds (AbsoluteGrothendieck.L0.Qb p) M F m P S ρ ε (AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure.as_card p) ⟨hP, hS⟩
    ⟨hρ, hs, hker⟩
  obtain ⟨ε, hε⟩ := AbsoluteGrothendieck.NodalCurveGraphOfGroups.in_eps p
  obtain ⟨a', b', c', h', inertia, canonical⟩ := riemann ε hε
  have conj {i j O d} (hO : ValuationSubring.comap O (algebraMap M (AlgebraicClosure M)) = (P j).1)
      (hd : ρ '' {γ | Ine (P j) O γ} = procyclicClosure (d * x i * d⁻¹)) : ConjCyc (c' j) (c i) := by
    obtain ⟨d', hd'⟩ := exists_image_inertia inertia hO
    exact conjCyc_of_eq ((SetLike.coe_injective (hd'.symm.trans hd)).trans (cyc_conj d (hxc i)))
  obtain ⟨genus, e, he⟩ := exists_equiv h h' hgn
    (fun i => by
      obtain ⟨V, hV, O, hO, hd⟩ := (hI _).2 ⟨i, 1, rfl⟩
      obtain ⟨j, rfl⟩ := (hS V).1 hV
      exact ⟨j, conj hO hd.symm⟩)
    fun j => by
      obtain ⟨O, hO, -⟩ := inertia j
      obtain ⟨i, d, hd⟩ := (hI _).1 ⟨P j, (hS _).2 ⟨j, rfl⟩, O, hO, rfl⟩
      exact ⟨i, conj hO hd⟩
  have hn : n = m := Fin.equiv_iff_eq.1 ⟨e⟩
  obtain ⟨u, hu⟩ := exists_unit h' (by omega) (x := fun j => x (e.symm j))
    (fun j => ((he _ j).2 (e.apply_symm_apply j).symm).imp fun _ hd => (hxc _).trans hd)
    fun Q _ χ hχ => (e.symm.prod_comp fun i => χ (x i)).trans (prod_eq_one h (hx.le (mem_cyc x)) hχ)
  have hε' := AbsoluteGrothendieck.NodalCurveGraphOfGroups.rootsOfUnity_system_pow_unit hε u
  refine ⟨genus, P ∘ e, _, hP.comp e.injective, fun V => (hS V).trans e.surjective.exists, hε',
    fun i => ?_, fun V hV O i d hO hd => ?_⟩
  · obtain ⟨-, -, _, -, -, canonical'⟩ := riemann _ hε'
    obtain ⟨γ', hγ', -⟩ := canonical' (e i)
    obtain ⟨γ, hγ, hc⟩ := canonical (e i)
    obtain ⟨f, hf⟩ := AbsoluteGrothendieck.NodalCurveGraphOfGroups.canonicalGenerator_change_rootsOfUnity hρ hε (b := u) (fun _ => rfl) hγ hγ'
    obtain ⟨t, ht⟩ := isConj_iff.1 (hc.symm.trans (isConj_iff.2 ⟨f, rfl⟩))
    obtain ⟨d, hd⟩ := hu (e i)
    rw [← ht] at hf
    refine ⟨γ', hγ', (isConj_iff.2 ⟨t * d, ?_⟩).symm⟩
    simpa [mul_assoc] using AbsoluteGrothendieck.NodalCurveGraphOfGroups.profinitePow_unique (AbsoluteGrothendieck.NodalCurveGraphOfGroups.profinitePow_conj t hd) hf
  · obtain ⟨j, rfl⟩ := (hS V).1 hV
    exact congrArg P ((he i j).1 (conj hO hd))

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Local
