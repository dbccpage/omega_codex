import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.SurfaceSystems.SystemsOnGraph

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (rel)
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Cmp Over)
variable {k n : ℕ} {S : NodalGraphShape k n} {D : Fin (S.r + 1) → Type} [∀ v : Fin (S.r + 1), Group (D v)]
  [∀ v : Fin (S.r + 1), TopologicalSpace (D v)] [∀ v : Fin (S.r + 1), IsTopologicalGroup (D v)]
  (y : ∀ v : Fin (S.r + 1), S.Fa v → D v) (α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v) {P : Type} [Group P]

def systemOfGraphMap (φ : ∀ v : Fin (S.r + 1), D v →* P) (s : Fin k → P) : graphSystem₂ S P :=
  ⟨fun v i => φ v (α v i), fun v i => φ v (β v i), fun b => φ _ (y _ ⟨b, rfl⟩), s⟩

theorem systemOfGraphMap_flag_apply (φ : ∀ v : Fin (S.r + 1), D v →* P) (s : Fin k → P) (v : Fin (S.r + 1)) (b : S.Fa v) :
    (systemOfGraphMap y α β φ s).ξ b.1 = φ v (y v b) := by
  obtain ⟨b, rfl⟩ := b
  rfl

variable {y α β}
theorem graphSystemRelations_systemOfGraphMap (hV : ProfiniteVertexGroupsMarked y α β) {φ : ∀ v : Fin (S.r + 1), D v →* P} {s : Fin k → P} (h : Cmp y φ s) :
    graphSystemRelations (systemOfGraphMap y α β φ s) := by
  refine ⟨fun v => ?_, h⟩
  have := ProfiniteNodalTheorem.VertexGroupPresentation₂.map_surfaceRelator₂ (φ v) (α v) (β v) fun j => y v (S.ev v j)
  rw [(hV v).1, map_one] at this
  simp only [systemOfGraphMap_flag_apply]
  exact this.symm

theorem exists_graphMap_of_graphSystemRelations (hV : ProfiniteVertexGroupsMarked y α β) [Finite P] (τ : graphSystem₂ S P) (h : graphSystemRelations τ) :
    ∃ φ : ∀ v : Fin (S.r + 1), D v →* P, (∀ v, IsLocallyConstant (φ v)) ∧ Cmp y φ τ.s ∧ systemOfGraphMap y α β φ τ.s = τ := by
  choose φ h1 h2 h3 h4 using fun v => ((hV v).2 P _ _ _ (h.1 v)).exists
  have e : systemOfGraphMap y α β φ τ.s = τ := by
    refine graphSystem₂.ext (funext fun v => funext (h2 v)) (funext fun v => funext (h3 v)) (funext fun b => ?_) rfl
    have := h4 (S.vx b) ((S.ev _).symm ⟨b, rfl⟩)
    simp only [Equiv.apply_symm_apply] at this
    exact this
  refine ⟨φ, h1, ?_, e⟩
  have := h.2
  rw [← e] at this
  exact this

theorem vertexGroup_hom_ext_of_isLocallyConstant (hV : ProfiniteVertexGroupsMarked y α β) [Finite P] (v : Fin (S.r + 1)) {f f' : D v →* P} (hf : IsLocallyConstant f)
    (hf' : IsLocallyConstant f') (h1 : ∀ i, f (α v i) = f' (α v i)) (h2 : ∀ i, f (β v i) = f' (β v i))
    (h3 : ∀ b, f (y v b) = f' (y v b)) : f = f' := by
  have := ProfiniteNodalTheorem.VertexGroupPresentation₂.map_surfaceRelator₂ f' (α v) (β v) fun j => y v (S.ev v j)
  rw [(hV v).1, map_one] at this
  exact ((hV v).2 P _ _ _ this.symm).unique ⟨hf, h1, h2, fun _ => h3 _⟩ ⟨hf', fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {i : ∀ v : Fin (S.r + 1), D v →* F}
  {t : Fin k → F}

theorem hom_ext_of_graphSystem (hV : ProfiniteVertexGroupsMarked y α β) (hU : IsProfiniteFundamentalGroup y i t) [Finite P] {r : Fin (S.r + 1) → F} (hr : r 0 = 1) {ψ ψ' : F →* P}
    (h : IsLocallyConstant ψ) (h' : IsLocallyConstant ψ')
    (h1 : ∀ v, containsVertexElements (systemOfGraphMap y α β i t) r (ψ.eqLocus ψ') v) (h2 : ∀ e, conjEdgeElement (systemOfGraphMap y α β i t) r e ∈ ψ.eqLocus ψ') :
    ψ = ψ' := by
  let φ : (F →* P) → ∀ v, D v →* P := fun ψ v => ψ.comp ((MulAut.conj (r v)).toMonoidHom.comp (i v))
  have hφ : ∀ ψ v d, φ ψ v d = ψ (r v * i v d * (r v)⁻¹) := fun _ _ _ => rfl
  let s : (F →* P) → Fin k → P := fun ψ e => ψ (r (S.vt e) * t e * (r (S.vo e))⁻¹)
  have lc : ∀ ψ : F →* P, IsLocallyConstant ψ → ∀ v, IsLocallyConstant (φ ψ v) := fun ψ h v =>
    h.comp_continuous ((continuous_const.mul (hU.1 v)).mul continuous_const)
  have ov : ∀ ψ : F →* P, Over i t (φ ψ) (s ψ) ψ fun v => (ψ (r v))⁻¹ := fun ψ =>
    ⟨fun v d => by simp only [hφ, map_mul, map_inv]; group, fun e => by simp only [s, map_mul, map_inv]; group⟩
  have e1 : φ ψ = φ ψ' := funext fun v => vertexGroup_hom_ext_of_isLocallyConstant hV v (lc _ h v) (lc _ h' v) (fun j => ((h1 v).1 j).1)
    (fun j => ((h1 v).1 j).2) fun b => by
      obtain ⟨b, rfl⟩ := b
      exact (h1 _).2 b rfl
  have e2 : s ψ = s ψ' := funext h2
  have cm : Cmp y (φ ψ) (s ψ) := fun e => by
    simp only [hφ, s, ← map_inv, ← map_mul]
    rw [eq_inv_of_mul_eq_one_right (hU.2.1 e), ← map_one ψ]
    congr 1
    group
  have o' := ov ψ'
  rw [← e1, ← e2] at o'
  exact congrArg Prod.fst ((hU.2.2 P _ _ (lc _ h) cm).unique (y₁ := (ψ, _)) (y₂ := (ψ', _))
    ⟨h, by simp [hr], ov ψ⟩ ⟨h', by simp [hr], o'⟩)

theorem mem_of_surface_relation {G : Type} [Group G] {g m : ℕ} {a b : Fin g → G} {x : Fin (m + 1) → G} (h : rel a b x = 1)
    {K : Subgroup G} (ka : ∀ j, a j ∈ K) (kb : ∀ j, b j ∈ K) (ky : ∀ j : Fin m, x j.castSucc ∈ K) (j : Fin (m + 1)) :
    x j ∈ K := by
  refine Fin.lastCases ?_ ky j
  rw [rel, List.ofFn_succ', List.prod_concat, ← mul_assoc] at h
  rw [eq_inv_of_mul_eq_one_right h]
  refine K.inv_mem (K.mul_mem (K.list_prod_mem ?_) (K.list_prod_mem ?_))
  · exact List.forall_mem_ofFn_iff.2 fun i =>
      K.mul_mem (K.mul_mem (K.mul_mem (ka i) (kb i)) (K.inv_mem (ka i))) (K.inv_mem (kb i))
  · exact List.forall_mem_ofFn_iff.2 ky

end AbsoluteGrothendieck.NodalCurveGraphOfGroups
