import Gln.AnabelianGeometry.Foundations.Statements.FiniteLevel.PositiveDegreeSpan
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CharacterIndependence.FrobeniusElements
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.TraceMeansPart02
open Function PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution PadicSections.G.FiniteLevelTraceSums.PointsToLevelStatements PadicSections.G.FunctionFieldLanglands
theorem exc (hM : Mean) {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A : Type} [CommRing A] [IsDomain A] [Algebra ka A] {a : A} {d : ℕ}
    (io : PadicAlgCl l →+* ℂ) (hb : Base ka kb l) (h : Nice ka A a) (hd : Algebra.trdeg ka A = d) :
    ∃ c, 1 ≤ c ∧ ∀ n, 1 ≤ n → (c ∣ n ↔ ∃ g : FractionFieldGaloisGroup A, Deg ka g n) := by
  let P : FunctionFieldLanglands.LocalSystemEquidistribution.LadicGaloisSystem l A := ⟨0, 1, fun i => i.elim0, ⊥, inferInstance, fun _ i => i.elim0⟩
  obtain ⟨c, -, -, -, -, c0, hc, -⟩ := hM ka kb l A a d P io hb h hd (fun _ _ _ _ => rfl) (fun n _ z _ x hx => by
    exfalso
    unfold LadicGaloisSystem.ev at hx
    split_ifs at hx
    · have := (Polynomial.card_roots' _).trans_lt' (Multiset.card_pos_iff_exists_mem.2 ⟨x, hx⟩)
      rw [Matrix.charpoly_natDegree_eq_dim] at this
      simp [P] at this
    · simp at hx)
  exact ⟨c, c0, hc⟩
theorem main : Mean → PositiveDegreeSpanStatement := by
  intro hM ka kb _ _ _ l _ A _ _ _ a d io hb h hd R hR
  obtain ⟨c, c0, hc⟩ := exc hM io hb h hd
  obtain ⟨F, hF⟩ := (hc c c0).1 dvd_rfl
  have := hb.1
  by_contra e
  obtain ⟨φ, φ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 e)
  have ct : Continuous fun g : FractionFieldGaloisGroup A => φ (R.ρ g).val := by
    have : (fun g : FractionFieldGaloisGroup A => φ (R.ρ g).val) = fun g => ∑ i, ∑ j, (R.ρ g).val i j * φ (Matrix.single i j 1) := by
      funext g
      conv_lhs => rw [Matrix.matrix_eq_sum_single (R.ρ g).val]
      simp only [map_sum, ← smul_eq_mul, ← map_smul, Matrix.smul_single]
      simp
    rw [this]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (R.cont i j).mul continuous_const
  have z : (fun g : FractionFieldGaloisGroup A => φ (R.ρ (g * F)).val) = fun _ => 0 := by
    refine Continuous.ext_on (FrobeniusDegreeDensity.dense c0 hF) (ct.comp (continuous_id.mul continuous_const)) continuous_const ?_
    rintro g ⟨n, hg⟩
    exact hφ (Submodule.subset_span ⟨_, ⟨n + c, by omega, FrobeniusDegreeDensity.deg_mul hg hF⟩, rfl⟩)
  refine φ0 (LinearMap.ker_eq_top.1 (top_le_iff.1 (hR.2 ▸ Submodule.span_le.2 ?_)))
  rintro _ ⟨g, rfl⟩
  simpa using congrFun z (g * F⁻¹)
end PadicSections.G.TraceMeansPart02
