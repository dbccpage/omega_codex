import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.Statement
import Gln.AutomorphicForms.GeneralLinear.Assembly.Lifts.UnitaryDiagonalisation
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.RepresentationOperations.SymmetricExteriorPowers

open RamanujanSelberg Matrix Polynomial

namespace GeneralLinearForms.Link
open GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements
variable {k : Type} [Field k] [NumberField k]

theorem ExactLifts.functor (h : ExactLifts k) {Φ : Multiset ℂ → Multiset ℂ} (hΦ : LanglandsGroupTheory.Forms.IsFunctor Φ) (f : Form k) (hf : Eigen f) :
    ∃ Y : RealIsobaricSum k, Y.Unitary ∧ ∀ v a, Sat v f.φ a → Y.HasIsobaricSatakeParameters v (Φ a) := by
  obtain ⟨κ, _, _, F, c, s, d⟩ := hΦ f.n
  let e := reindexAlgEquiv ℂ ℂ (Fintype.equivFin κ)
  have es : ∀ A, star (e (F A)) = e (F (star A)) := fun A => by rw [star_eq_conjTranspose A, s]; rfl
  have c0 : Continuous fun U : UnitaryGroupProduct fun _ : Fin 1 => f.n => F (U 0).val := c.comp (continuous_subtype_val.comp (continuous_apply 0))
  let r : Param (UnitaryGroupProduct fun _ : Fin 1 => f.n) (Fintype.card κ) :=
    ⟨⟨⟨fun U => ⟨e (F (U 0).val), mem_unitaryGroup_iff.2 (by rw [es, ← map_mul, ← map_mul, mem_unitaryGroup_iff.1 (U 0).2, map_one, map_one])⟩, Subtype.ext (by simp)⟩,
      fun U V => Subtype.ext (by simp)⟩, (c0.matrix_reindex _ _).subtype_mk _⟩
  obtain ⟨ex, h⟩ := h 1 (fun _ => f) fun _ => hf
  obtain ⟨Y, -, u, hY⟩ := h _ r
  refine ⟨Y, u, fun v a ha => ?_⟩
  obtain ⟨U, hU⟩ := ex v fun _ => ⟨a, ha⟩
  obtain rfl := Main.Top.satake_uniqueness k f v _ _ ha (hU 0)
  obtain ⟨V, l, v1, -, eU⟩ := uni_diag (U 0)
  obtain ⟨y, h1, h2⟩ := d l
  convert hY v U hU
  show _ = (reindex _ _ (F (U 0).val)).charpoly.roots
  rw [charpoly_reindex, eU, roots_conj v1, ← h2, map_mul, map_mul, charpoly_mul_comm, ← mul_assoc, ← map_mul, v1, map_one, one_mul, h1, charpoly_diagonal,
    ← roots_multiset_prod_X_sub_C (Finset.univ.val.map y), Multiset.map_map]
  rfl

theorem ExactLifts.powers (h : ExactLifts k) (f : Form k) (hf : Eigen f) (m : ℕ) :
    (∃ Y : RealIsobaricSum k, Y.Unitary ∧ ∀ v a, Sat v f.φ a → Y.HasIsobaricSatakeParameters v (LanglandsGroupTheory.Statement.exterior m a)) ∧
    ∃ Y : RealIsobaricSum k, Y.Unitary ∧ ∀ v a, Sat v f.φ a → Y.HasIsobaricSatakeParameters v (LanglandsGroupTheory.Statement.symmetric m a) :=
  ⟨h.functor (LanglandsGroupTheory.Forms.isFunctor_exterior m) f hf, h.functor (LanglandsGroupTheory.Forms.isFunctor_symmetric m) f hf⟩

end GeneralLinearForms.Link
