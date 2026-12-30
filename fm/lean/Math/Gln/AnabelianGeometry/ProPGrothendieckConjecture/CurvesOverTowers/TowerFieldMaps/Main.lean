import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.LyingOver
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.TowerFieldMaps.FieldMapExistence

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open ProPGrothendieck.Birational₂ IntermediateField Filter Topology
variable {p n : ℕ} [hp : Fact p.Prime] {X Y : HyperbolicCurve} {α : X.P ≃ₜ* Y.P} {τ : X.kb ≃+* Y.kb}
theorem exists_not_fixes_of_hasTameConstantExtension (h : HasTameConstantExtension p X.F) : ∃ g : X.P, ¬ X.FixesConstants₄ g := by
  by_contra! o
  obtain ⟨m, a, b⟩ := h
  obtain ⟨_, k⟩ := f_p0 X
  have m0 : 0 < m := Nat.pos_of_ne_zero fun e => a (e ▸ dvd_zero p)
  refine b (.of_splits_map (algebraMap X.F X.Ω) (IsAlgClosed.splits _) fun z r => ?_)
  have c : IsAlgebraic X.L z := .of_pow m0 (by
    have := (Polynomial.mem_roots'.1 r).2
    rw [show z ^ m = p by simpa [sub_eq_zero] using this]; exact isAlgebraic_natCast _)
  obtain ⟨y, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := X.F) (⟨z, k z (mem_algebraicClosure_iff.2 c)⟩ : X.T)).2 fun g => o g _ c
  exact ⟨y, congrArg Subtype.val e⟩
theorem not_isAlgClosed_of_not_fixes {g : X.P} (h : ¬ X.FixesConstants₄ g) : ¬ IsAlgClosed X.L := fun _ => h fun z a => by
  obtain ⟨y, e⟩ := minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible a.isIntegral))
  rw [show z = algebraMap X.F X.T (algebraMap X.L X.F y) from Subtype.ext e.symm]
  exact g.commutes _
theorem f_t (α : X.P ≃ₜ* Y.P) : Tendsto α (𝓝 1) (𝓝 1) := (map_continuous α).tendsto' _ _ (map_one α)
theorem lyingOver_symm (h : LiesOverNearOne α τ) : LiesOverNearOne α.symm τ.symm := ((f_t α.symm).eventually h).mono fun g o a b y x e f u => by
  have := o _ ⟨_, apply_mem_constants_of_mem (α.symm g) (f ▸ (τ.symm a).2 :)⟩ x y f (by simpa using e) rfl
  rw [α.apply_symm_apply, u] at this
  rw [Subtype.ext this, τ.symm_apply_apply]
theorem exists_ringHom_tower_eventually_equivariant (p2 : p ≠ 2) (y : Birational₂.IsGaloisOrFiniteTower ℚ_[p] n Y.L) (nc : ¬ IsAlgClosed Y.L) (h : LiesOverNearOne α τ) :
    ∃ θ : Y.T →+* X.T, (∀ (a : X.kb) (y : Y.T), (y : Y.Ω) = τ a → (θ y : X.Ω) = a) ∧ ∀ᶠ g in 𝓝 (1 : X.P), ∀ y, θ (α g y) = g (θ y) := by
  have := (f_p0 X).1
  obtain ⟨E, _, h⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 h
  obtain ⟨_, -, -, al, -⟩ := auxiliary_proposition_holds ℚ_[p] Y.L (AlgebraicClosure Y.L) n y
  obtain ⟨θ, a, b⟩ := f_p5 p2 (pt_gt p ℚ_[p] (.id _) n _ y) ((HyperbolicCurves.nonclosedMissesAlgebraic_holds p Y.L nc).2 al) τ ⟨_, E.fixingSubgroup_isOpen⟩ (α.toMulEquiv.toMonoidHom.comp E.fixingSubgroup.subtype) ((map_continuous α).comp continuous_subtype_val)
    (α.toHomeomorph.isOpenMap.comp E.fixingSubgroup_isOpen.isOpenMap_subtype_val).isOpen_range fun g => h g.2
  exact ⟨θ, a, mem_of_superset (E.fixingSubgroup_isOpen.mem_nhds (one_mem _)) fun g o => b ⟨g, o⟩⟩
theorem f_id (p2 : p ≠ 2) (x : Birational₂.IsGaloisOrFiniteTower ℚ_[p] n X.L) (nc : ¬ IsAlgClosed X.L) (c : X.T →+* X.T) (a : ∀ z : X.T, z.1 ∈ X.kb → c z = z) (h : ∀ᶠ g in 𝓝 (1 : X.P), ∀ z, c (g z) = g (c z)) : c = .id _ := by
  have : Algebra.IsAlgebraic X.T X.Ω := .tower_top (K := X.F) _
  have : IsScalarTower X.L X.T X.Ω := .of_algebraMap_eq fun _ => rfl
  obtain ⟨θ, e⟩ := IsAlgClosed.surjective_restrictDomain_of_isAlgebraic (K := X.L) (L := X.T) (M := X.Ω) (E := X.Ω)
    ⟨X.T.val.toRingHom.comp c, fun y => congrArg Subtype.val (a _ (X.kb.algebraMap_mem y))⟩
  exact RingHom.ext (f_z3 p2 x nc c (.ofBijective θ (ModelsAndCentres.dn_bij ((hs_tr X.F).symm.trans X.one) θ)) (fun z => DFunLike.congr_fun e z) h)
theorem wf_of (tb : MapOfConstants) : AffineCurveIsomorphismTheorem := by
  intro p n _ X Y α p2 x y af nt k
  obtain ⟨g, o⟩ := exists_not_fixes_of_hasTameConstantExtension nt
  have cx := not_isAlgClosed_of_not_fixes o
  replace k := k.elim id fun k g => ⟨fun a => by simpa using f_kl α.symm y x k.1 cx _ a, f_kl α x y k.2.1 k.2.2 g⟩
  have cy := not_isAlgClosed_of_not_fixes (mt (k g).1 o)
  obtain ⟨τ, h⟩ := tb p n X Y α p2 x y af nt k
  obtain ⟨θ, a, a'⟩ := exists_ringHom_tower_eventually_equivariant p2 y cy h
  obtain ⟨θ', b, b'⟩ := exists_ringHom_tower_eventually_equivariant p2 x cx (lyingOver_symm h)
  have e : ∀ᶠ g in 𝓝 (1 : X.P), ∀ x, θ' (g x) = α g (θ' x) := ((f_t α).eventually b').mono fun g o x => by simpa using o x
  have e' : ∀ᶠ g in 𝓝 (1 : Y.P), ∀ x, θ (g x) = α.symm g (θ x) := ((f_t α.symm).eventually a').mono fun g o x => by simpa using o x
  obtain ⟨Θ, e⟩ : ∃ Θ : X.T ≃+* Y.T, ∀ᶠ g in 𝓝 (1 : X.P), ∀ x, Θ (g x) = α g (Θ x) := ⟨.ofRingHom θ' θ
    (f_id p2 y cy _ (fun z m => Subtype.ext (b ⟨z, m⟩ _ (a _ z (by simp)))) ((b'.and e').mono fun g o z => (congrArg θ' (o.2 z)).trans (o.1 _)))
    (f_id p2 x cx _ (fun z m => Subtype.ext (a ⟨z, m⟩ _ (b _ z (by simp)))) ((a'.and e).mono fun g o z => (congrArg θ (o.2 z)).trans (o.1 _))), e⟩
  have : IsAlgClosure X.T X.Ω := ⟨inferInstance, .tower_top (K := X.F) _⟩
  have u : ∀ Φ : X.T ≃+* Y.T, (∀ᶠ g in 𝓝 (1 : X.P), ∀ x, Φ (g x) = α g (Φ x)) → ∀ z, Φ z = Θ z := fun Φ o z => Θ.symm_apply_eq.1
    (f_z3 p2 x cx (Φ.trans Θ.symm) _ (IsAlgClosure.equivOfEquiv_algebraMap X.Ω X.Ω (Φ.trans Θ.symm)) ((o.and e).mono fun g c z => Θ.symm_apply_eq.2 ((c.1 z).trans (by simp [c.2]))) z)
  refine ⟨Θ, fun g z => (α g).symm_apply_eq.1 (u (g.toRingEquiv.trans (Θ.trans (α g).symm.toRingEquiv)) ?_ z), fun Φ o => RingEquiv.ext (u Φ (.of_forall o))⟩
  refine (((IsTopologicalGroup.continuous_conj g).tendsto' 1 1 (by simp)).eventually e).mono fun s o z => (α g).symm_apply_eq.2 ?_
  simpa using o (g z)
end ProPGrothendieck.CurvesOverTowers
