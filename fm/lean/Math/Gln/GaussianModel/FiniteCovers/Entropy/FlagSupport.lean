import Gln.GaussianModel.FiniteCovers.Entropy.GaussianModel

noncomputable section
namespace FiniteCoverTheory.Entropy
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Function

variable {L : Lin} [World L] {C : Constants L} {G : Gauss C} {Ω : Type} {α : Type*} {S T : Finset Reg}

abbrev Gauss.sitesOf (G : Gauss C) (T : Set Reg) : Set Site := G.site '' (Prod.fst ⁻¹' T)

theorem Gauss.disjoint_sitesOf (G : Gauss C) {S T} (d : Disjoint S T) : Disjoint (G.sitesOf S) (G.sitesOf T) :=
  (Set.disjoint_image_iff G.site.injective).2 (d.preimage _)

def padded (T : Finset Reg) (z : States T) : State := fun r => if h : r ∈ T then z ⟨r, h⟩ else 0

theorem padded_restrict (s : State) {r} (h : r ∈ T) : padded T (T.restrict s) r = s r := by simp [padded, h]
theorem padded_of_notMem (z) {r} (h : r ∉ T) : padded T z r = 0 := by simp [padded, h]

namespace Model
variable (M : Model G Ω)

theorem sited_flag (d : DependsOn M.lens.get T) (k : Ω → α) : (M.flag k).In (On (G.sitesOf T) ·) := by
  have e s : M.lens.get (padded T (T.restrict s)) = M.lens.get s := d fun _ => padded_restrict s
  rw [flag, show Setoid.ker _ = shows T fun z => (⟦M.lens.get (padded T z)⟧ : Quotient (.ker k)) from
    Setoid.ext fun _ _ => by rw [shows_iff, e, e, Quotient.eq]; rfl]
  exact G.on_flag _ _

theorem sited_total (d : DependsOn M.lens.get T) (h : ∀ a, ActsOn T (M.lens.set a)) (t) : (M.total t).In (On (G.sitesOf T) ·) := by
  have smul {y : L.SubspaceFlag} (h : y.In (On (G.sitesOf T) ·)) (c : ℝ) : (c • y).In (On (G.sitesOf T) ·) := h.smul (isLat_class _) c
  unfold total; split
  · exact smul (M.sited_flag d _) _
  refine smul ?_ _
  rw [show Setoid.ker _ = hides T fun z a => T.restrict (M.lens.set a (padded T z)) from Setoid.ext fun s s' => ?_]
  · exact G.on_neg _ _
  have e a s : T.restrict (M.lens.set a (padded T (T.restrict s))) = T.restrict (M.lens.set a s) :=
    funext fun r => (h a).reads (fun _ => padded_restrict s) r r.2
  simp only [hides_iff, e]
  simp only [Setoid.ker_def, funext_iff, Lens.rest, Finset.restrict_def]
  refine ⟨fun k => ⟨fun a r => k a r, fun r n => ?_⟩, fun k a r => ?_⟩
  · simpa [(h _).writes _ r n] using k (M.lens.get s) r
  · by_cases m : r ∈ T
    · exact k.1 a ⟨r, m⟩
    · simpa [(h _).writes _ r m] using k.2 r m

end Model
end FiniteCoverTheory.Entropy
