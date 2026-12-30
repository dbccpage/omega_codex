import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.FractionMapStatements
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField Filter Topology
theorem ringHom_isAlgebraic_int_iff {A B : Type} [Field A] [Field B] (f : A →+* B) (x : A) : IsAlgebraic ℤ (f x) ↔ IsAlgebraic ℤ x := isAlgebraic_algHom_iff f.toIntAlgHom f.injective
variable {X Y : Bd}
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem nearOne_iff_eventually_nhds_one {R : X.P → Prop} : HoldsNearIdentity₂ X R ↔ ∀ᶠ g in 𝓝 1, R g := by
  classical
  refine ⟨fun ⟨S, h⟩ => ((eventually_all_finset S).2 fun x _ => (stabilizer_isOpen_of_isIntegral (K := X.F) x).mem_nhds (one_mem _)).mono h, fun h => ?_⟩
  obtain ⟨E, _, h⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 h
  let b := Module.finBasis X.F E
  refine ⟨Finset.univ.image fun i => b i, fun g o => h ((E.mem_fixingSubgroup_iff _).2 fun x hx => ?_)⟩
  exact LinearMap.congr_fun (b.ext (f₁ := g.toLinearMap ∘ₗ E.val.toLinearMap) (f₂ := E.val.toLinearMap) fun i => o _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) ⟨x, hx⟩
variable (α : X.P ≃ₜ* Y.P) (τ : X.kb ≃+* Y.kb)
theorem localLift_tendsto_nhds_one : Tendsto α (𝓝 1) (𝓝 1) := (map_continuous α).tendsto' _ _ (map_one α)
def wbR : Prop := ∀ᶠ g in 𝓝 (1 : X.P), ∀ (a b : X.kb) (x : X.T) (y : Y.T), (x : X.Ω) = a → (y : Y.Ω) = τ a → (g x : X.Ω) = b → (α g y : Y.Ω) = τ b
def wbS (θ : Y.T →+* X.T) : Prop := (∀ (a : X.kb) (y : Y.T), (y : Y.Ω) = τ a → (θ y : X.Ω) = a) ∧ ∀ᶠ g in 𝓝 (1 : X.P), ∀ y, θ (α g y) = g (θ y)
variable {α τ}
theorem wbR_symm (w0 : W0) (h : wbR α τ) : wbR α.symm τ.symm := ((localLift_tendsto_nhds_one α.symm).eventually h).mono fun g o a b y x e f u => by
  have m : (α.symm g x : X.Ω) ∈ X.kb := ((w0 X).2.1 _).1.1 ((ringHom_isAlgebraic_int_iff ((algebraMap X.T X.Ω).comp (α.symm g : X.T →+* X.T)) x).2 ((ringHom_isAlgebraic_int_iff (algebraMap X.T X.Ω) x).1 (((w0 X).2.1 _).1.2 (f ▸ (τ.symm a).2 :))))
  have := o _ ⟨_, m⟩ x y f (by simpa using e) rfl
  rw [α.apply_symm_apply, u] at this
  rw [Subtype.ext this, τ.symm_apply_apply]
theorem exists_wbS_of_wbR (p5 : P5) (y : Y.HasOddPrimeBaseCondition) (h : wbR α τ) : ∃ θ, wbS α τ θ := by
  obtain ⟨E, _, h⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 h
  obtain ⟨θ, a, b⟩ := p5 X Y τ ⟨_, E.fixingSubgroup_isOpen⟩ (α.toMulEquiv.toMonoidHom.comp E.fixingSubgroup.subtype) y ((map_continuous α).comp continuous_subtype_val)
    (α.toHomeomorph.isOpenMap.comp E.fixingSubgroup_isOpen.isOpenMap_subtype_val).isOpen_range fun g => h g.2
  exact ⟨θ, a, mem_of_superset (E.fixingSubgroup_isOpen.mem_nhds (one_mem _)) fun g o => b ⟨g, o⟩⟩
theorem eventually_nhds_one_equivariant {θ} (h : wbS α.symm τ.symm θ) : ∀ᶠ g in 𝓝 (1 : X.P), ∀ x, θ (g x) = α g (θ x) := ((localLift_tendsto_nhds_one α).eventually h.2).mono fun g o x => by simpa using o x
theorem wbS_comp_symm_eq_id (w0 : W0) (z1 : Z1) (x : X.HasOddPrimeBaseCondition) {θ θ'} (h : wbS α τ θ) (h' : wbS α.symm τ.symm θ') : θ.comp θ' = .id _ :=
  congrArg Subtype.val (z1 X ⟨θ.comp θ', fun z o => Subtype.ext (h.1 ⟨z, ((w0 X).2.1 _).1.1 ((ringHom_isAlgebraic_int_iff (algebraMap X.T X.Ω) z).2 o)⟩ _ (h'.1 _ z (by simp)))⟩ 1 x
    (nearOne_iff_eventually_nhds_one.2 ((h.2.and (eventually_nhds_one_equivariant h')).mono fun g o _ => ⟨g, fun z => ⟨(congrArg θ (o.2 z)).trans (o.1 _), rfl⟩⟩)))
theorem grothendieckOverSubPadicTowers_of (w0 : W0) (p5 : P5) (z1 : Z1) (z2 : Z2) (tb : ConjugateEmbeddingStatement) : GrothendieckOverSubPadicTowers := by
  intro X Y α x y k
  obtain ⟨τ, h⟩ := tb X Y α x y k
  replace h : wbR α τ := nearOne_iff_eventually_nhds_one.1 h
  obtain ⟨θ, a⟩ := exists_wbS_of_wbR p5 y h
  obtain ⟨θ', b⟩ := exists_wbS_of_wbR p5 x (wbR_symm w0 h)
  obtain ⟨Θ, e⟩ : ∃ Θ : X.T ≃+* Y.T, ∀ᶠ g in 𝓝 (1 : X.P), ∀ x, Θ (g x) = α g (Θ x) := ⟨.ofRingHom θ' θ (wbS_comp_symm_eq_id w0 z1 y b a) (wbS_comp_symm_eq_id w0 z1 x a b), eventually_nhds_one_equivariant b⟩
  have u : ∀ Φ : X.T ≃+* Y.T, (∀ᶠ g in 𝓝 (1 : X.P), ∀ x, Φ (g x) = α g (Φ x)) → ∀ z, Φ z = Θ z := fun Φ o z => Θ.symm_apply_eq.1
    (z2 X (Φ.trans Θ.symm) x (nearOne_iff_eventually_nhds_one.2 ((o.and e).mono fun g c _ z => Θ.symm_apply_eq.2 ((c.1 z).trans (by simp [c.2])))) z)
  refine ⟨Θ, fun g z => (α g).symm_apply_eq.1 (u (g.toRingEquiv.trans (Θ.trans (α g).symm.toRingEquiv)) ?_ z), fun Φ o => RingEquiv.ext (u Φ (.of_forall o))⟩
  refine (((IsTopologicalGroup.continuous_conj g).tendsto' 1 1 (by simp)).eventually e).mono fun s o z => (α g).symm_apply_eq.2 ?_
  simpa using o (g z)
end ProPGrothendieck.Birational₂
