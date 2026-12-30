import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.InertPlaceTraces
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.M9
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem good_up {c c' : Cfg} {X : Type} [MulAction (Gal c.F) X] (h' : c.F ≤ c'.F) (eA : c'.sys.A = c.sys.A.comap (inc h'))
    {e : Coc (Gal c.F) X} {w : PrimeWithFrobenius c.F} {w' : PrimeWithFrobenius c'.F} (hP : w'.P = w.P) (g : c.sys.Good e w) :
    letI := MulAction.compHom X (inc h'); c'.sys.Good (e.comp (inc h')) w' := by
  letI := MulAction.compHom X (inc h')
  have key : ∀ a ∈ c'.sys.In w', inc h' a ∈ c.sys.In w := fun a ha =>
    Subgroup.mem_subgroupOf.2 (hP ▸ Subgroup.mem_subgroupOf.1 ha)
  refine ⟨fun a ha => ?_, comp_kill _ g.2 key⟩
  rw [eA]
  exact g.1 (key a ha)
theorem unit_order {r : ℕ} (r0 : 0 < r) : ∃ ζ : ℂˣ, orderOf ζ = r := by
  have hz := Complex.isPrimitiveRoot_exp r r0.ne'
  refine ⟨(hz.isUnit r0.ne').unit, ?_⟩
  rw [← orderOf_units, IsUnit.unit_spec]
  exact hz.eq_orderOf.symm
theorem core (hR : Ref) (hK : Kap) (hU : Up) {n : ℕ} (H : ∀ c : Cfg, c.F.relfinrank c.M ≤ n → c.sys.Ax ∧ T9 c)
    (c : Cfg) (hc : c.F.relfinrank c.M ≤ n) {X : Type} [MulAction (Gal c.F) X] (φ : Coc (Gal c.F) X) (aφ : c.sys.Adm φ)
    (ok : c.sys.Ok (φ ^ c.p)) (trs : Trs X c.sys.η.ker) (L : Fld) (fL : FiniteDimensional ℚ L) (gL : GalOver c.F L)
    (hML : c.M ≤ L) (k : φ.Kill (RelativeGaloisSubgroup c.F L)) (y : CF c.F) (dy : c.sys.Dn y (φ ^ c.p).ch)
    (ty : ∀ w, c.sys.Good φ w → (c.sys.sat y w).sum = (φ ^ c.p).ch w.g) (w₀ : PrimeWithFrobenius c.F) (G₀ : c.sys.Good φ w₀)
    (e₀ : c.sys.η w₀.g ≠ 1) (c₀ : (φ ^ c.p).ch w₀.g ≠ 0) (w : PrimeWithFrobenius c.F) (gw : c.sys.Good φ w) (nv : w.v ≠ w₀.v)
    (r : ℕ) (r0 : 0 < r) : ((c.sys.sat y w).map (· ^ r)).sum = (φ ^ c.p).ch (w.g ^ r) := by
  obtain ⟨ζ, oζ⟩ := unit_order r0
  obtain ⟨r1, -, -⟩ := hR c X (φ ^ c.p) ok
  let z : AutomorphicTensorProduct.Pl c.F → ℂˣ := fun v => if v = w.v then ζ else 1
  have zw : z w.v = ζ := if_pos rfl
  have z0 : z w₀.v = 1 := if_neg nv.symm
  have hfin : ∀ v ∈ ({w.v, w₀.v} : Finset (AutomorphicTensorProduct.Pl c.F)), IsOfFinOrder (z v) := by
    intro v hv
    rcases Finset.mem_insert.1 hv with e | e
    · rw [e, zw]; exact orderOf_pos_iff.1 (oζ ▸ r0)
    · rw [Finset.mem_singleton.1 e, z0]; exact orderOf_pos_iff.1 (by simp)
  obtain ⟨F', κ, sol', hκ, dis, val⟩ := hK c.F L {w.v, w₀.v} z fL gL hfin
  haveI : NumberField F' := { to_finiteDimensional := sol'.2.1 }
  obtain ⟨c', h', e1, e2, e3, eη, eA, U⟩ := hU c F' L sol'.1 sol' fL gL hML dis
  subst e1
  obtain ⟨w', P', g', f', u'⟩ := lift h' w κ ζ r r0 oζ hκ fun g hg => by
    have := val w.P w.hP (by simp) g hg
    rwa [zw] at this
  obtain ⟨v', Pv, gv, fv, uv⟩ := lift h' w₀ κ 1 1 one_pos orderOf_one hκ fun g hg => by
    have := val w₀.P w₀.hP (by simp) g hg
    rwa [z0] at this
  letI := MulAction.compHom X (inc h')
  obtain ⟨ok', dvd_trace_prod_sub_trace_prod, D⟩ := U X (φ ^ c.p) (kill_pow k _) ok trs
  obtain ⟨y₁, dy₁, bc⟩ := D y dy
  obtain ⟨ax', t9⟩ := H c' (e3.trans hc)
  have pw : (φ.comp (inc h')) ^ c'.p = (φ ^ c.p).comp (inc h') := by rw [e2]; exact comp_pow _ _ _
  have a' : c'.sys.Adm (φ.comp (inc h')) := by
    refine ⟨aφ.1, fun a ha x => aφ.2.1 (inc h' a) (Subgroup.mem_comap.1 (eA ▸ ha)) x, RelativeGaloisSubgroup c'.F (L ⊔ c'.F),
      ⟨L ⊔ c'.F, fd_sup fL c'.nF.to_finiteDimensional, gal_step gL h', rfl⟩, comp_kill _ k fun a ha => ?_⟩
    exact Subgroup.mem_subgroupOf.2 (IntermediateField.fixingSubgroup_le le_sup_left (Subgroup.mem_subgroupOf.1 ha))
  obtain ⟨y', dy', ty'⟩ := t9 X (φ.comp (inc h')) a' (pw ▸ ok') dvd_trace_prod_sub_trace_prod
  rw [pw] at dy' ty'
  obtain ⟨j, sj⟩ := ax'.uq X ((φ ^ c.p).comp (inc h')) ok' y' y₁ dy' dy₁
  have place : ∀ (u : PrimeWithFrobenius c.F) (u' : PrimeWithFrobenius c'.F) (m : ℕ), u'.P = u.P → (u'.g : G) = (u.g : G) ^ m → fd h' u'.v = m →
      und h' u'.v = u.v → c.sys.Good φ u → ((c.sys.sat y u).map (· ^ m)).sum =
        ((c.sys.η (u.g ^ m) : ℂˣ) : ℂ) ^ j * (φ ^ c.p).ch (u.g ^ m) := by
    intro u u' m hP hg hf hu g
    have b := bc u'.v (by rw [hu]; exact (r1 y u dy (good_pow g _)).1)
    rw [hu, hf] at b
    have s := sj u' (good_up h' eA hP (good_pow g _))
    have t := ty' u' (good_up h' eA hP g)
    have gi : inc h' u'.g = u.g ^ m := Subtype.ext (by simpa [inc] using hg)
    have et : c'.sys.η u'.g = c.sys.η (u.g ^ m) := by
      rw [eη, MonoidHom.comp_apply, gi]
    change satI {y₁} u'.v = _ at b
    change (Multiset.map (· ^ m) (satI {y} u.v)).sum = _
    rw [← b]
    change (c'.sys.sat y₁ u').sum = _
    rw [s, Multiset.sum_map_mul_left, Multiset.map_id']
    change ((c'.sys.η u'.g : ℂˣ) : ℂ) ^ j * (c'.sys.sat y' u').sum = _
    rw [t, et, cocycle_comp_character, gi]
  have p0 := place w₀ v' 1 Pv gv fv uv G₀
  simp only [pow_one, Multiset.map_id'] at p0
  rw [ty w₀ G₀] at p0
  have e : ((c.sys.η w₀.g : ℂˣ) : ℂ) ^ j = 1 := (mul_eq_right₀ c₀).1 p0.symm
  have d := dvd_of (H c hc).1.base e₀ e
  rw [place w w' r P' g' f' u' gw, eta_pow (H c hc).1.base _ d, one_mul]
end SolubleTowers.M9
namespace SolubleTowers
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction M9
theorem M9.transitiveAutomorphyStep_holds (hR : Ref) (hE : MtE) (hM : MonomialRepresentationOfCocycle) (hK : Kap) (hU : Up) : TransitiveAutomorphyStep := by
  intro n H c hc X _ φ aφ ok trs
  obtain ⟨ax, t9⟩ := H c hc
  obtain ⟨y, dy, ty⟩ := t9 X φ aφ ok trs
  refine ⟨y, dy, ?_⟩
  have aφ' := aφ
  obtain ⟨fi, fx, N, ⟨L₀, fL₀, gL₀, rfl⟩, k₀⟩ := aφ'
  haveI := fi
  have fL : FiniteDimensional ℚ (L₀ ⊔ c.M : Fld) := M9.fd_sup fL₀ c.nM.to_finiteDimensional
  have gL := gal_sup gL₀ (gal_sol c.sol)
  have k : φ.Kill (RelativeGaloisSubgroup c.F (L₀ ⊔ c.M)) := fun a ha x =>
    k₀ a (Subgroup.mem_subgroupOf.2 (IntermediateField.fixingSubgroup_le le_sup_left (Subgroup.mem_subgroupOf.1 ha))) x
  obtain ⟨r1, -, ine⟩ := hR c X (φ ^ c.p) ok
  obtain ⟨w₀, -, i₀, g₀, e₀, c₀⟩ := ine trs _ ∅ fL gL
  have G₀ : c.sys.Good φ w₀ := good_lvl k i₀ g₀.1
  obtain ⟨x₀, -⟩ := fix_of c₀
  obtain ⟨B₁, hB₁⟩ := (hE c.F).2.1 _ fL
  obtain ⟨B₂, hB₂⟩ := (hE c.F).2.2.1 {w₀.v}
  refine ((hE c.F).2.2.2 {y} _ (chf hM ok.1 x₀)).2.1 (fun π m => ?_) ⟨B₁ ∪ B₂, fun w o j => ?_⟩
  · rw [Multiset.mem_singleton.1 m]; exact dy.1
  have o₁ : Off B₁ w.P := fun p m => o p (Finset.mem_union_left _ m)
  have o₂ : Off B₂ w.P := fun p m => o p (Finset.mem_union_right _ m)
  have iL := hB₁ w.P w.hP o₁
  have nv : w.v ≠ w₀.v := fun e => hB₂ w.P w.hP o₂ (Finset.mem_singleton.2 e)
  have gw : c.sys.Good φ w := good_lvl k (inf_le_left.trans iL) fun a ha =>
    Subgroup.mem_subgroupOf.2 (IntermediateField.fixingSubgroup_le le_sup_right (iL (Subgroup.mem_subgroupOf.1 ha)))
  rcases Nat.eq_zero_or_pos j with rfl | j0
  · have := (ax.pw X (φ ^ c.p) ok y dy w (good_pow gw _)).1 0
    change ((c.sys.sat y w).map (· ^ 0)).sum = _
    simpa using this
  · exact core hR hK hU H c hc φ aφ ok trs _ fL gL le_sup_right k y dy ty w₀ G₀ e₀ c₀ w gw nv j j0
end SolubleTowers
end
end
section
noncomputable section
namespace SolubleTowers
theorem m9 (hR : Ref) (hE : MtE) (hM : MonomialRepresentationOfCocycle) : M9 := M9.m9_aux hR hE hM
theorem m10 (hR : Ref) (hE : MtE) (hM : MonomialRepresentationOfCocycle) (hK : Kap) (hU : Up) : TransitiveAutomorphyStep := M9.transitiveAutomorphyStep_holds hR hE hM hK hU
end SolubleTowers
end
end
