import Gln.GaussianModel.FiniteCovers.ApproximateModules.Defs
import Gln.GaussianModel.FiniteCovers.ApproximateModules.SmallHeight.Roots

noncomputable section
namespace FiniteCoverTheory.ApproximateModules
open GaussianFoundations GaussianFoundations.Galois Maass _root_.FiniteCoverTheory.ApproximateModules.Small

variable {L L' : Lin} [World L] [World L']

theorem closed_small (s : (Neutral : Class L).HasSwaps) {Ω : SubField L} (const : (Neutral : Class L) ≤ Ω.toClass) (cl : IsClosure Ω Ω)
    {𝒰 : Ultrafilter ℕ} (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun _ => 1) L') {k : SubField L'}
    (mem : ∀ {ι : Type} [Finite ι] (Y : L'.Sub ι), k Y ↔ Neutral Y ∧ ∃ X, (∀ n, Ω (X n)) ∧ Λ.To X Y) : Closed k.lin := by
  have strict : Λ.Strict ≤ k.toClass := fun _ _ Y ⟨X, t, n⟩ => (mem Y).2 ⟨t.neutral n, X, fun i => const (n i), t⟩
  have rk : k.Rich := .of_hasSwaps (fun ι _ _ => (Λ.strict_packing fun _ => World.exists_packing ι).imp fun _ h => ⟨h.1, strict h.2⟩)
    ((Λ.exactSwaps fun _ => s).mono strict).hasSwaps le_rfl
  have rich : (⊤ : SubField k.lin).Rich := .of_image k.incl (k.range_incl.symm ▸ rk : k.incl.range.Rich)
  refine ⟨rich, fun E gal => ?_⟩
  have := Unbounded.of_le_atTop Λ.le_atTop
  have rE : E.j.range.Rich := rich.image E.j
  obtain ⟨j, hj⟩ := Small.exists_toUPow Λ
  obtain ⟨τ, alg, comm⟩ : ∃ τ : SitedFieldEmbedding E.Ω (FieldUltrapower 𝒰 L), (∀ {ι : Type} [Finite ι] (Y : E.Ω.Sub ι), Ω.upow 𝒰 (τ Y)) ∧
      ∀ {ι : Type} [Finite ι] (Y : k.lin.Sub ι), τ (E.j Y) = j (k.incl Y) := by
    obtain ⟨v, hv⟩ := E.j.exists_inverse
    obtain ⟨τ, l, q⟩ := (cl.isClosure_ultrapower (.of_hasSwaps (k := Roots.neutralSubfield L) World.exists_packing s const) 𝒰).embeds gal.top rE
      ((j.comp k.incl).compPartialFieldEmb v) (by
        intro ι _ W w
        obtain ⟨_, y, rfl⟩ := (PartialFieldEmb.range_apply _).1 w
        obtain ⟨-, X, x, t⟩ := (mem _).1 (k.incl_mem (v ‹_›))
        exact ⟨X, inferInstance, x, (hj.1 t).symm⟩)
    exact ⟨τ.total, fun Y => (l (X := Y) trivial).2, fun Y => (q (E.j.range_self Y)).trans (by simp [hv])⟩
  suffices top : E.j.range = ⊤ from fun {_} _ Y => E.j.range_apply.1 (top.ge trivial)
  obtain ⟨G, _, _, _, _, _, ρ, f, fix⟩ := gal
  refine generated_by_lie ρ f fun N H _ _ _ _ lie D ι _ Y y => ?_
  rw [fix] at D
  obtain ⟨X, -, x, e⟩ := alg Y
  have low : Low 𝒰 (fun _ => 1) X := low_of_root D rE lie s Λ.le_atTop (τ.toPartialFieldEmb N) (fun ι _ W X w e => by
    obtain ⟨W, rfl⟩ := E.j.range_apply.1 w
    exact (Small.neutral_iff (hj.2 (e.trans (comm W)).symm)).1 ((mem _).1 (k.incl_mem W)).1) y e
  obtain ⟨W, t⟩ := Λ.exists_lim (X := X) fun ε p => ⟨ε, low ε p⟩
  obtain ⟨W, rfl⟩ := k.exists_incl ((mem W).2 ⟨(Small.neutral_iff t).2 low, X, x, t⟩)
  exact E.j.range_apply.2 ⟨W, τ.eq_iff.1 ((comm W).trans ((hj.1 t).trans e))⟩

end FiniteCoverTheory.ApproximateModules
