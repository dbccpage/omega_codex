import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Nodes.Graph.Average
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Nodes.Graph.Gluing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Lemmas.Part29
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part26

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes.Graph
open AbsoluteGrothendieck.MarkedGraphOfGroups ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [TotallyDisconnectedSpace F]
  {p k genus n : ℕ} [Fact p.Prime] {G : CuspidalGraphOfGroups F k 0} {legs : Fin 0 → F} (good : G.Good p legs genus) {V : Subgroup F}
  (hV : IsOpen (V : Set F)) {t : Character p V} (ht : IsOpen (t.ker : Set V)) (power : ∀ q g : F, g * q ^ n * g⁻¹ ∈ V)
  (edges : ∀ e g (z : V), z.1 = g * G.c e ^ n * g⁻¹ → t z ≠ 1)
include good hV ht power edges

theorem eq_zero_of_vertices (positive : 0 < k) {f : V → PadicAlgCl p} (hf : f ∈ cohomology t)
    (vanish : ∀ A ∈ LayerVertexGroups G V, ∀ y : V, y.1 ∈ A → f y = 0) : f = 0 := by
  obtain ⟨γ, hγ⟩ : ∃ γ, (t γ).val - 1 ≠ 0 :=
    ⟨_, sub_ne_zero.2 (mt Units.val_eq_one.1 (edges ⟨0, positive⟩ 1 ⟨_, power _ _⟩ rfl))⟩
  let c (y : V) := f (γ * y * γ⁻¹ * y⁻¹)
  have mul (x y) : c (x * y) = c x + t x * c y := apply_commutator_mul hf γ x y
  have kernel {y} (hy : t y = 1) : c y = ((t γ).val - 1) * f y := apply_commutator_of_mem_ker hf γ hy
  have : c ∈ MemberwiseBoundingCocycles ((Units.coeHom _).comp t) (LayerVertexGroups G V) := by
    refine ⟨Submodule.subset_span ⟨hf.1.1.comp (by fun_prop), mul⟩, fun A hA y z hy hz => ?_⟩
    have one : t (y * z * (z * y)⁻¹) = 1 := by simp [← mul_assoc]
    have := mul (y * z * (z * y)⁻¹) (z * y)
    rw [inv_mul_cancel_right, kernel one, one, mul, mul, Units.val_one,
      vanish A hA _ (mul_mem (mul_mem hy hz) (inv_mem (mul_mem hz hy)))] at this
    change c y * ((t z).val - 1) = c z * ((t y).val - 1)
    linear_combination -this
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (mv_two good.2.2.1 good.1 positive hV ((Units.coeHom _).comp t)
    ((isLocallyConstant_of_isOpen_ker ht).comp Units.val).continuous n power
    (fun e g z eq => mt Units.val_eq_one.1 (edges e g z eq)) this)
  funext y
  by_cases hy : t y = 1
  · simpa [kernel hy, hy, hγ] using (congrFun ha y).symm
  · exact hf.1.2.1 y hy

theorem exists_extension_by_zero₂ [T2Space F] (hF : AbsoluteGrothendieck.SecondMomentDistributions.ProP p F) (rigid : G.Rig) {A : Subgroup F} (hA : A ∈ LayerVertexGroups G V)
    (le : A ≤ V) {h : A → PadicAlgCl p} (hh : h ∈ cohomology (t.comp (Subgroup.inclusion le))) :
    ∃ f ∈ cohomology t, (∀ y, f (Subgroup.inclusion le y) = h y) ∧ ∀ B ∈ OtherVertexGroups G V A, ∀ y : V, y.1 ∈ B → f y = 0 := by
  obtain ⟨v, g, rfl⟩ := hA
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hV).isCompact
  let N := t.ker.map V.subtype
  have hN (y : V) : y.1 ∈ N ↔ t y = 1 := Subgroup.mem_map_iff_mem V.subtype_injective
  have small : N ≤ V := Subgroup.map_subtype_le _
  let j : piece N (G.D v) g →* piece V (G.D v) g := Subgroup.inclusion (inf_le_inf_right _ small)
  let φ : piece N (G.D v) g →* Multiplicative (PadicAlgCl p) := .mk' (fun y => .ofAdd (h (j y))) fun x y =>
    hh.1.2.2 (j x) ((hN _).1 x.2.1) (j y) ((hN _).1 y.2.1)
  obtain ⟨ψ, hψ, restrict, others⟩ := exists_extension_by_one (O := N) hF good (hV.isOpenMap_subtype_val _ ht) φ
    (hh.1.1.comp (continuous_subtype_val.subtype_mk _)) fun e a y edge => by
      by_cases one : y = 1
      · rw [one, map_one]
      have edge' : a * (a⁻¹ * G.c e ^ n * a⁻¹⁻¹) * a⁻¹ ∈ Cyc (G.c e) :=
        Subgroup.le_topologicalClosure _ (by simp [mul_assoc])
      let z : piece V (G.D v) g := ⟨_, mem_piece.2 ⟨power _ _,
        S.edge_group_mem_vertex_group_of_meet good.1 rigid (fun eq => one (Subtype.ext eq)) edge (mem_piece.1 y.2).2 edge'⟩⟩
      have commute : z * j y = j y * z := Subtype.ext ((MulAut.conj a).injective
        ((map_mul _ _ _).trans ((S.mul_comm_of_mem_procyclic₅ edge' edge).trans (map_mul (MulAut.conj a) _ _).symm)))
      have := hh.2 z (j y)
      rw [commute, mul_inv_cancel_right] at this
      exact eq_zero_of_mul_eq_self_left (mt Units.val_eq_one.1 (edges e a⁻¹ _ rfl)) this.symm
  obtain ⟨ρ, hρ, value⟩ := exists_mem_layer ht (ψ.comp (V.subtype.subgroupMap t.ker))
    (hψ.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
  have inside (y) : ρ (Subgroup.inclusion le y) = h y := by
    by_cases hy : t (Subgroup.inclusion le y) = 1
    · exact (value ⟨_, hy⟩).trans (restrict ⟨y, (hN _).2 hy, y.2.2⟩)
    · rw [hρ.2.1 _ hy, hh.1.2.1 y hy]
  have outside {w a} (γ y : V) (hy : y.1 ∈ piece V (G.D w) a) (far : w = v → ∀ d ∈ G.D v, γ * (a * d * g⁻¹) ∉ N) :
      ρ (γ * y * γ⁻¹) = 0 := by
    by_cases kernel : t (γ * y * γ⁻¹) = 1
    · exact (value ⟨_, kernel⟩).trans (others w (γ * a) (by simpa only [mul_assoc] using far) ⟨_, (hN _).2 kernel⟩
        (by simpa [mul_assoc] using (mem_piece.1 hy).2))
    · exact hρ.2.1 _ kernel
  obtain ⟨f, hf, same, zero⟩ := exists_average ht hρ (Set.range (Subgroup.inclusion le)) ⟨1, rfl⟩
    (by
      rintro _ ⟨a, rfl⟩ _ ⟨y, rfl⟩
      rw [← map_inv, ← map_mul, ← map_mul, inside, inside]
      exact hh.2 a y)
    (by
      rintro γ far _ ⟨y, rfl⟩
      refine outside γ _ y.2 fun _ d hd mem => ?_
      let a : piece V (G.D v) g := ⟨g * d * g⁻¹, (mul_mem_cancel_left γ.2).1 (small mem), d, hd, rfl⟩
      refine far _ ⟨a⁻¹, rfl⟩ ?_
      rw [map_inv, map_inv, eq_inv_iff_mul_eq_one, ← map_mul]
      exact (hN _).1 mem)
  refine ⟨f, hf, fun y => (same _ ⟨y, rfl⟩).trans (inside y), ?_⟩
  rintro _ ⟨⟨w, a, rfl⟩, apart⟩ y hy
  refine zero y fun γ => outside γ y hy ?_
  rintro rfl d hd mem
  have := (mul_mem_cancel_left γ.2).1 (small mem)
  exact apart _ this (S.inf_conj_vertex_group_eq_map_conj hd this)

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes.Graph
