import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.BoundedFamilies

noncomputable section
namespace ProPGrothendieck.SeriesGrowthTranscendence
open PowerSeries
theorem sy_map_apply_eq_map_sy {R S : Type} [CommRing R] [CommRing S] {h : ℕ} (φ : R →+* S) (u v : Ix h → R) :
    sy (fun i => φ (u i)) (fun i => φ (v i)) = φ (sy u v) := by
  simp [sy]
section
variable {p h : ℕ} {K D : Type} [NormedField K] [CharZero K] [Algebra Ab K] [NormedField D] [CharZero D] [Algebra Ab D] (φ : K →+* D)
omit [Algebra Ab K] [Algebra Ab D] in
theorem map_expSeries (u : K) : PowerSeries.map φ (ex u) = ex (φ u) := by
  ext k
  simp [ex, coeff_rescale, coeff_exp]
theorem dd_comp_eq_map_dd (hφ : ∀ x, φ (algebraMap Ab K x) = algebraMap Ab D x) (α : Ix h → K) (ζ : Ix h → Ab) (i : Ix h) :
    dd (φ ∘ α) ζ i = PowerSeries.map φ (dd α ζ i) := by
  rw [dd, dd, map_sub, map_one, Function.comp_apply, ← map_expSeries, ← hφ]
  generalize algebraMap Ab K (ζ i) = c
  ext k
  simp
theorem tr_map₂ (hφ : ∀ x, φ (algebraMap Ab K x) = algebraMap Ab D x) (α : Ix h → K) (n : ℕ) (a : Ix h → ℕ) (F : (Ix h → Ab) → K⟦X⟧) :
    tr p (φ ∘ α) n a (fun ζ => PowerSeries.map φ (F ζ)) = PowerSeries.map φ (tr p α n a F) := by
  have hi : Function.Injective (PowerSeries.map φ).toAddMonoidHom := PowerSeries.map_injective φ φ.injective
  rw [tr, tr]
  refine Eq.symm ((AddMonoidHom.map_finsum_of_injective _ hi _).trans (finsum_congr fun ζ => ?_))
  refine (AddMonoidHom.map_finsum_of_injective _ hi _).trans (finsum_congr fun _ => ?_)
  simp [dd_comp_eq_map_dd φ hφ]
theorem germsBoundedOnDisc_map_iff (hn : ∀ x, ‖φ x‖ = ‖x‖) (hφ : ∀ x, φ (algebraMap Ab K x) = algebraMap Ab D x) (α : Ix h → K) (L : ℝ) (n : ℕ) (M : ℝ) (F : (Ix h → Ab) → K⟦X⟧) :
    GermsBoundedOnDisc p (φ ∘ α) L n M (fun ζ => PowerSeries.map φ (F ζ)) ↔ GermsBoundedOnDisc p α L n M F := by
  refine forall₂_congr fun a k => ?_
  have : (fun ζ => PowerSeries.map φ (F ζ)) ^ k = fun ζ => PowerSeries.map φ ((F ^ k) ζ) := funext fun ζ => by simp
  rw [this, tr_map₂ φ hφ]
  simp only [Bd, coeff_map, hn]
end
theorem rowsTransportAlongIsometry_holds : RowsTransportAlongIsometry := by
  intro p h K D _ _ _ _ _ _ φ α y θ b F _ hn hφ
  have hi : Function.Injective (PowerSeries.map φ) := PowerSeries.map_injective φ φ.injective
  have h1 : ∀ ζ i j, PowerSeries.map φ (F i j ζ) = -PowerSeries.map φ (F j i ζ) ↔ F i j ζ = -F j i ζ := fun ζ i j => by
    rw [← map_neg, hi.eq_iff]
  have h2 : ∀ ζ i, sy (fun j => PowerSeries.map φ (F i j ζ)) (dd (φ ∘ α) ζ) = 0 ↔ sy (F i · ζ) (dd α ζ) = 0 := fun ζ i => by
    rw [show dd (φ ∘ α) ζ = fun j => PowerSeries.map φ (dd α ζ j) from funext (dd_comp_eq_map_dd φ hφ α ζ), sy_map_apply_eq_map_sy, map_eq_zero_iff _ hi]
  have h3 : ∀ i j k, dd (φ ∘ α) 1 i * PowerSeries.map φ (F j k 1) + dd (φ ∘ α) 1 j * PowerSeries.map φ (F k i 1) + dd (φ ∘ α) 1 k * PowerSeries.map φ (F i j 1) = 0 ↔
      dd α 1 i * F j k 1 + dd α 1 j * F k i 1 + dd α 1 k * F i j 1 = 0 := fun i j k => by
    simp only [dd_comp_eq_map_dd φ hφ, ← map_mul, ← map_add, map_eq_zero_iff _ hi]
  have h4 : ∀ i j, (coeff 0 (PowerSeries.map φ (F i j 1)) = 0 ∧ coeff 1 (PowerSeries.map φ (F i j 1)) = (φ ∘ α) i * (φ ∘ y) j - (φ ∘ α) j * (φ ∘ y) i) ↔
      (coeff 0 (F i j 1) = 0 ∧ coeff 1 (F i j 1) = α i * y j - α j * y i) := fun i j => by
    simp only [coeff_map, Function.comp_apply, ← map_mul, ← map_sub, map_eq_zero_iff _ φ.injective, φ.injective.eq_iff]
  constructor
  · intro R
    refine ⟨fun i j n => (germsBoundedOnDisc_map_iff φ hn hφ α _ _ _ _).1 (R.gr i j n), fun m ζ hζ i j => (h1 ζ i j).1 (R.alt m ζ hζ i j),
      fun m ζ hζ i => (h2 ζ i).1 (R.ker m ζ hζ i), fun m ζ _ i v hv => ?_, fun i j k => (h3 i j k).1 (R.kos i j k), fun i j => (h4 i j).1 (R.one i j)⟩
    rw [(Submodule.mem_bot _).1 hv]
    simp [sy]
  · intro R
    refine ⟨fun i j n => (germsBoundedOnDisc_map_iff φ hn hφ α _ _ _ _).2 (R.gr i j n), fun m ζ hζ i j => (h1 ζ i j).2 (R.alt m ζ hζ i j),
      fun m ζ hζ i => (h2 ζ i).2 (R.ker m ζ hζ i), fun m ζ _ i v hv => ?_, fun i j k => (h3 i j k).2 (R.kos i j k), fun i j => (h4 i j).2 (R.one i j)⟩
    rw [(Submodule.mem_bot _).1 hv]
    simp [sy]
end ProPGrothendieck.SeriesGrowthTranscendence
