import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorrespondence.DeterminantsFromTraces
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.SeparatedSlopes
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.ContragredientPairing
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Topology ComplexConjugate

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.SymmetricFunctions
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Pairs (Place)
open GeneralLinearForms.Cuspidal (Eff)
open GeneralLinearForms.Deligne (Weil IsArtinMap)

namespace ContragredientDual
open BijectionDeterminantsTwists ParameterSlopeDecomposition
theorem exists_bilinear {V V' W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W] [Module ℂ W] (b : InnerProductSpace.Core ℂ W)
    (f : V →ₗ[ℂ] W) (f' : V' →ₗ⋆[ℂ] W) : ∃ β : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ, ∀ x y, β x y = b.inner (f' y) (f x) :=
  letI := b.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore b.toCore
  ⟨LinearMap.mk₂ ℂ (fun x y => inner ℂ (f' y) (f x)) (by simp [inner_add_right]) (by simp) (by simp [inner_add_left]) (by simp [mul_comm]), fun _ _ => rfl⟩
variable {K : Type} [Field K] {p : Nat.Primes} {t : K →+* PadicAlgCl p} {φ : CompletionLanglandsSubgroup t → ℂ} {S T : Set ℝ} {x : ℝ}
theorem slopes_inv (h : Slopes φ S) (e : ∀ y ∈ S, -y ∈ T) : Slopes (fun g => φ g⁻¹) T := slopes_induction (P := fun φ => Slopes (fun g => φ g⁻¹) T) h slopes_zero
  (fun y a θ ⟨_, b⟩ => by convert slopes_single (e y a) ⟨_, b.star⟩ using 2; simp [BoundedParameterInverseRoots.nu_inv, b.map_inv]) fun _ _ => slopes_add
theorem slopes_gap : Slopes φ (Set.Ioi x) → ∃ y > x, Slopes φ (Set.Ioi y) := fun ⟨a, b, c⟩ =>
  have ⟨y, d, e⟩ := ((((eventually_all_finset a.support).2 fun _ i => eventually_lt_nhds (b i)).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi x))).exists
  ⟨y, e, a, d, c⟩
variable [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {L : Place v} {R : Family} {par : Map v t} {n : ℕ}
theorem dual_of_bar {π π' : Irr v n} {A B : Space L n} (r : A.Regular) (h : π.Fits A) (h' : π'.Fits B) (e : ↑B.W = Lim.bar '' (A.W : Set (GLv v n → ℂ))) : π.IsContragredient π' := by
  obtain ⟨⟨Λ, h⟩, Λ', h'⟩ := And.intro h h'
  obtain ⟨b, c⟩ := (s_form L).inner n A
  have m y : Lim.bar (π'.matrixCoefficientLinearMap Λ' y) ∈ A.W := by
    obtain ⟨w, i, j⟩ := e.le (h'.mapsTo (Set.mem_univ y))
    rwa [Adm.matrixCoefficientLinearMap_apply, ← j, Lim.bar_bar]
  let f : π.V →ₗ[ℂ] A.W := (π.matrixCoefficientLinearMap Λ).codRestrict _ fun x => h.mapsTo trivial
  let f' : π'.V →ₗ⋆[ℂ] A.W := ⟨⟨fun y => ⟨_, m y⟩, fun _ _ => Subtype.ext (funext fun _ => by simp [Lim.bar, -Adm.matrixCoefficientLinearMap_apply])⟩,
    fun _ _ => Subtype.ext (funext fun _ => by simp [Lim.bar, -Adm.matrixCoefficientLinearMap_apply])⟩
  obtain ⟨β, d⟩ := exists_bilinear b f f'
  refine ⟨β, fun z => ?_, fun g x y => ?_⟩
  · obtain ⟨y, i⟩ := exists_ne (0 : π'.V)
    obtain ⟨x, -, j⟩ := h.surjOn (m y)
    have := d x y
    rw [z, show f x = f' y from Subtype.ext j] at this
    exact i (h'.injOn trivial trivial (Function.Involutive.injective Lim.bar_bar (congrArg Subtype.val ((b.definite _ this.symm).trans (map_zero f').symm))))
  · rw [d, d, c, c, ← (s_form L).invariant n A g r _ (f x).2 _ (f' y).2]
    congr 1
    exacts [π.coef_move Λ g x, funext fun _ => by simp [f', Lim.bar, Adm.coef]]
theorem par_dual [Footing] (H : Setting t L R) (hpar : Built L R par) (π π' : Irr v n) (d : π.IsContragredient π') : par π' = fun g => par π g⁻¹ := by
  induction n, π using induction L with
  | tempered n π h =>
    obtain ⟨M, a, M', -, σ, b, b', -, c, e, -⟩ := hpar.byLimits.conjugate H h
    rw [(hpar.bijection.injective _ _).2 ((d.iso_iff (dual_of_bar (H.regular h b) b b' e)).1 (.refl π)), c]
    exact funext fun g => ((hpar.byLimits.isChar h).map_inv g).symm
  | twist n π σ x a b =>
    obtain ⟨σ', c⟩ := π'.exists_twist x
    rw [hpar.bijection.twist _ _ _ c.absPow_neg, b σ' (d.twist a.symm (by simpa using c)), hpar.bijection.twist _ _ _ a]
    exact funext fun g => by simp [BoundedParameterInverseRoots.nu_inv]
  | datum n m m' h π x τ τ' a b b' =>
    obtain ⟨c, c', e⟩ := datum hpar a
    obtain ⟨y, f, c'⟩ := slopes_gap c'
    replace b := b _ τ.dual_dual
    replace b' := b' _ τ'.dual_dual
    have := s_separated H hpar n m' m _ π' _ _ (-y) ((s_pairing L).2 n m m' h π π' x τ τ' _ _ a d τ.dual_dual τ'.dual_dual)
    beta_reduce at this
    rw [b, b'] at this
    rw [this (slopes_inv c' fun _ i => by simpa using i.out.le) (slopes_inv c fun _ i => by simpa [Set.eq_of_mem_singleton i] using f), e, add_comm]
    rfl
end ContragredientDual

theorem s_duals [Footing] {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} (H : Setting t L R) {par : Map v t} (hpar : Built L R par) : St_duals par :=
  fun _ π π' => ⟨fun h => congrFun (ContragredientDual.par_dual H hpar π π' h), fun h =>
    Irr.dual_iff.2 ((hpar.bijection.injective _ _).1 ((ContragredientDual.par_dual H hpar π _ π.dual_dual).trans (funext h).symm))⟩

end GeneralLinearForms.LocalBijection
