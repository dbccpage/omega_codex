import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Coordinates
import Gln.AnabelianGeometry.CoveringTowers.Exact.Chai.Square
import Gln.AnabelianGeometry.CoveringTowers.Exact.Span.Defs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Span

open Iwasawa

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G} {M : Model Φ} (e : Φ.group)

theorem squareMap_legMap (f : Layer Φ.kernel →ₜ* Layer Φ.kernel) (i : Fin 3)
    (a : Iwasawa p (Layer Φ.kernel)) : squareMap p f (legMap p _ i a) = legMap p _ i (map p f a) := by
  have : (f.prodMap f).comp (leg _ i) = (leg _ i).comp f := by
    fin_cases i <;> ext <;> simp [leg]
  rw [legMap_apply, legMap_apply, squareMap_reduce, map_map, map_map, this]

theorem isTrilinear_conjugate {F : Form M} (hF : IsTrilinear (legMap p (Layer Φ.kernel)) F) :
    IsTrilinear (legMap p (Layer Φ.kernel)) (conjugate M e F) := by
  constructor <;> intros <;> simp only [conjugate, map_add, M.action.semilinear, hF.add₀, hF.add₁, hF.add₂,
    hF.smul₀, hF.smul₁, hF.smul₂, map_mul, squareMap_legMap, map_leftInverse (layerAction_self_inv Φ e) _]

theorem conjugate_conjugate_inv (F : Form M) : conjugate M e (conjugate M e⁻¹ F) = F := by
  funext u v w
  obtain ⟨a, ha⟩ := reduce_surjective p (F u v w)
  simp only [conjugate, Representation.inv_self_apply, ← ha, squareMap_reduce]
  rw [map_leftInverse fun x => by simp]

variable (M) in
noncomputable def conjugateMap : Form M →ₛₗ[squareMap p (layerAction Φ e)] Form M where
  toFun := conjugate M e
  map_add' _ _ := funext₃ fun _ _ _ => map_add (squareMap p _) _ _
  map_smul' _ _ := funext₃ fun _ _ _ => map_mul (squareMap p _) _ _

theorem exists_finsupp_smul_mem (h : Φ.LiesOver ρ) {N : Submodule (SquareRing p (Layer Φ.kernel)) (Form M)}
    (hs : ∀ e, ∀ F ∈ N, conjugate M e F ∈ N) {r : SquareRing p (Layer Φ.kernel)} (h0 : r ≠ 0)
    (hr : ∀ F, IsTrilinear (legMap p (Layer Φ.kernel)) F → r • F ∈ N) :
    ∃ φ : Layer Φ.kernel × Layer Φ.kernel →₀ ZMod p, φ ≠ 0 ∧ ∀ F, IsTrilinear (legMap p (Layer Φ.kernel)) F →
      reduce p (φ.sum fun x a => a.val • of p x) • F ∈ N := by
  obtain ⟨I, hI⟩ : ∃ I : Ideal (Iwasawa p (Layer Φ.kernel × Layer Φ.kernel)), ∀ a, a ∈ I ↔
      ∀ F, IsTrilinear (legMap p (Layer Φ.kernel)) F → reduce p a • F ∈ N :=
    ⟨(N.colon {F | IsTrilinear (legMap p (Layer Φ.kernel)) F}).comap (reduce p),
      fun _ => Ideal.mem_comap.trans Submodule.mem_colon⟩
  obtain ⟨a, rfl⟩ := reduce_surjective p r
  have stable : ChaiPart1.IsDiagonallyStable (layerEquiv h) I :=
    .of_finiteIndex (ρ.comap Φ.proj Φ.proj_surjective) (layerEquiv_layerAction h) ⊤ fun e _ _ b hb =>
      (hI _).2 fun F hF => by
        rw [← conjugate_conjugate_inv e F, ← squareMap_reduce]
        exact Set.mem_of_eq_of_mem ((conjugateMap M e).map_smulₛₗ _ _).symm
          (hs e _ ((hI b).1 hb _ (isTrilinear_conjugate e⁻¹ hF)))
  simp only [← hI]
  refine stable.exists_groupRing_mem ((hI _).2 fun F _ => ?_)
    fun hle => h0 (reduce_eq_zero.2 (Ideal.mem_span_singleton.1 (hle ((hI a).2 hr))))
  rw [reduce_eq_zero.2 dvd_rfl, zero_smul]
  exact N.zero_mem

end MainClauses.AnabelianReciprocity.Tower.Exact.Span
