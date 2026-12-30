import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Flanders.LengthCategory
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.RowModule
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.CategoryTheory.Localization.Linear

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far.Wild

open CategoryTheory Limits RamanujanBound GenericFibreTheory.Rational Transport.Frame Filter Topology
open Grand.ParametrisedFamilies (gauge)

variable {R M : Type} [Ring R] [BigLength R] [AddCommGroup M] [Module R M] {A B E : Spaces R} {x ε η : ℝ}

theorem elen_submodule_eq_gauge_bot (N : Submodule R M) : elen (.of R N) = gauge R N ⊥ := by
  have : Mono (ModuleCat.ofHom N.subtype) := (ModuleCat.mono_iff_injective _).2 N.injective_subtype
  rw [← imageLength_of_mono (ModuleCat.ofHom N.subtype), Transport.Frame.erank_eq, ModuleCat.hom_ofHom, N.range_subtype]

theorem length_quotient_eq_gauge (N : Submodule R M) : elen (.of R (M ⧸ N)) = gauge R ⊤ N := by
  have : Epi (ModuleCat.ofHom N.mkQ) := (ModuleCat.epi_iff_surjective _).2 N.mkQ_surjective
  rw [← imageLength_of_epi (ModuleCat.ofHom N.mkQ), Transport.Frame.erank_eq, ModuleCat.hom_ofHom, (gauge R).range_left, Submodule.comap_bot, N.ker_mkQ]

theorem gauge_iInf {N : ℕ → Submodule R M} (anti : Antitone N) : gauge R ⊤ (⨅ n, N n) ≤ ⨆ n, gauge R ⊤ (N n) := by
  have e n : ((N n).map (⨅ n, N n).mkQ).comap (⨅ n, N n).mkQ = N n := (Submodule.comap_map_mkQ ..).trans (sup_of_le_right (iInf_le N n))
  refine (length_quotient_eq_gauge _).ge.trans ((elength_le_iSup_quot _ (fun n => (N n).map (⨅ n, N n).mkQ) (fun _ _ l => Submodule.map_mono (anti l)) ?_).trans (iSup_mono fun n => ?_))
  · exact Submodule.comap_injective_of_surjective (⨅ n, N n).mkQ_surjective (by simp only [Submodule.comap_iInf, e, Submodule.comap_bot, Submodule.ker_mkQ])
  · rw [length_quotient_eq_gauge, ← (⨅ n, N n).range_mkQ, (gauge R).range_left, e]

noncomputable abbrev onPoints (f : A ⟶ B) := ((points R).map f.hom).hom

theorem onPoints_comp (f : A ⟶ B) (g : B ⟶ E) : onPoints (f ≫ g) = onPoints g ∘ₗ onPoints f := congr($((points R).map_comp f.hom g.hom).hom)

theorem gauge_range (f : A ⟶ B) : gauge R (onPoints f).range ⊥ = .ofReal (rank f) := (Transport.Frame.erank_eq _).symm.trans (erank_points f)

theorem gauge_top (A : Spaces R) : gauge R (⊤ : Submodule R ((points R).obj A.obj)) ⊥ = .ofReal (len A) := by
  rw [← length_points_obj, ← imageLength_of_epi (𝟙 _), Transport.Frame.erank_eq, ModuleCat.hom_id, LinearMap.range_id]

theorem exists_subspace (N : Submodule R ((points R).obj A.obj)) : ∃ (T : Spaces R) (i : T ⟶ A), Mono i ∧ .ofReal (len T) = gauge R N ⊥ ∧
    (∀ {Z} (c : A ⟶ Z), N ≤ (onPoints c).ker → i ≫ c = 0) ∧ ∀ {Y} (m : Y ⟶ A), (onPoints m).range ≤ N → ∃ g, g ≫ i = m := by
  have e : serreQuotientLength ((toQuot R).obj (.of R N)) = gauge R N ⊥ := by rw [serreQuotientLength_obj, elen_submodule_eq_gauge_bot]
  have fin := e.trans_ne (ne_top_of_le_ne_top ((gauge_top A).trans_ne ENNReal.ofReal_ne_top) ((gauge R).mono_left le_top))
  have : Mono (ModuleCat.ofHom N.subtype) := (ModuleCat.mono_iff_injective _).2 N.injective_subtype
  refine ⟨⟨_, fin⟩, ObjectProperty.homMk ((toQuot R).map (ModuleCat.ofHom N.subtype) ≫ (pointsIso R).inv.app A.obj),
    (isFinite R).ι.mono_of_mono_map (mono_comp ((toQuot R).map (ModuleCat.ofHom N.subtype)) ((pointsIso R).app A.obj).inv), (ENNReal.ofReal_toReal fin).trans e,
    fun c l => ObjectProperty.hom_ext _ ?_, fun {Y} m l => ⟨ObjectProperty.homMk ((pointsIso R).hom.app Y.obj ≫
      (toQuot R).map (ModuleCat.ofHom ((onPoints m).codRestrict N fun v => l ⟨v, rfl⟩))), ObjectProperty.hom_ext _ ?_⟩⟩
  · have z : ModuleCat.ofHom N.subtype ≫ (points R).map c.hom = 0 := ModuleCat.hom_ext (LinearMap.ext fun v => l v.2)
    refine (Category.assoc ..).trans ((_ ≫= ((pointsIso R).inv.naturality c.hom).symm).trans ?_)
    rw [Functor.comp_map, ← Functor.map_comp_assoc, z, Functor.map_zero, zero_comp]; rfl
  · refine .trans ?_ (NatIso.naturality_2 (pointsIso R) m.hom)
    exact (Category.assoc ..).trans (_ ≫= ((toQuot R).map_comp_assoc ..).symm)

theorem exists_inter {K : ℕ → Spaces R} (k : ∀ n, K n ⟶ A) [∀ n, Mono (k n)] (anti : ∀ n, ∃ u, u ≫ k n = k (n + 1)) (l : ∀ n, len A ≤ len (K n) + x) :
    ∃ (T : Spaces R) (i : T ⟶ A), Mono i ∧ len A ≤ len T + x ∧ ∀ n, ∃ u, u ≫ k n = i := by
  have small n : rank (cokernel.π (k n)) ≤ x := by linarith [l n, rank_add_rank_le (cokernel.condition (k n)), rank_of_mono (k n)]
  have x0 := (rank_nonneg _).trans (small 0)
  obtain ⟨T, i, mono, e, zero, -⟩ := exists_subspace (⨅ n, (onPoints (cokernel.π (k n))).ker)
  refine ⟨T, i, mono, ?_, fun n => ⟨_, Abelian.monoLift_comp (k n) i (zero _ (iInf_le _ n))⟩⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (len_nonneg _) x0), ENNReal.ofReal_add (len_nonneg _) x0, e, ← gauge_top, add_comm]
  refine ((gauge R).triangle ..).trans (add_le_add ((gauge_iInf (antitone_nat_of_succ_le fun n => ?_)).trans (iSup_le fun n => ?_)) le_rfl)
  · obtain ⟨u, e⟩ := anti n
    rw [← cokernel.π_desc (k (n + 1)) (cokernel.π (k n)) (by simp [← e]), onPoints_comp]
    exact LinearMap.ker_le_ker_comp ..
  · rw [← Submodule.comap_bot, ← (gauge R).range_left, gauge_range]; exact ENNReal.ofReal_le_ofReal (small n)

theorem exists_union {Y : ℕ → Spaces R} (m : ∀ n, Y n ⟶ B) (mono : ∀ n, ∃ u, u ≫ m (n + 1) = m n) (l : ∀ n, rank (m n) ≤ x) :
    ∃ (T : Spaces R) (i : T ⟶ B), Mono i ∧ len T ≤ x ∧ ∀ n, ∃ g, g ≫ i = m n := by
  obtain ⟨T, i, inj, e, -, lift⟩ := exists_subspace (⨆ n, (onPoints (m n)).range)
  refine ⟨T, i, inj, (ENNReal.ofReal_le_ofReal_iff ((rank_nonneg _).trans (l 0))).1 (e.trans_le ((gauge R).le_of_fg fun Z le fg => ?_)),
    fun n => lift _ (le_iSup (fun n => (onPoints (m n)).range) n)⟩
  have up : Monotone fun n => (onPoints (m n)).range := monotone_nat_of_le_succ fun n => by
    obtain ⟨u, e⟩ := mono n
    rw [← e, onPoints_comp]; exact LinearMap.range_comp_le_range ..
  obtain ⟨s, rfl⟩ := fg
  obtain ⟨n, mem⟩ := ((s.eventually_all (l := atTop)).2 fun v k => let ⟨n, h⟩ := (Submodule.mem_iSup_of_directed _ up.directed_le).1 (le (Submodule.subset_span k))
    (eventually_ge_atTop n).mono fun _ l => up l h).exists
  exact ((gauge R).mono_left (Submodule.span_le.2 mem)).trans ((gauge_range _).trans_le (ENNReal.ofReal_le_ofReal (l n)))

open scoped ModuleCat.Algebra in
theorem exists_corner [Algebra ℚ R] {G : Type*} [AddCommMonoid G] (f : G →+ (A ⟶ B)) (l : ∀ b, rank (f b) ≤ η) (p : 0 < ε) :
    ∃ c : Corner A B, c.IsLarge (η + ε) ∧ ∀ b, c.k ≫ f b ≫ c.q = 0 := by
  let _ : Linear ℚ (Serre.Quot (BigLength.null R)) := Localization.linear ℚ (toQuot R) (BigLength.null R).isoModSerre
  obtain ⟨c, h⟩ := Corner.exists_chain f l p
  obtain ⟨K, k, _, large, down⟩ := exists_inter (fun n => (c n).k) (fun n => (h n).1.1) fun n => (h n).2.1.1
  obtain ⟨T, i, _, small, up⟩ := exists_union (x := η + ε) (fun n => kernel.ι (c n).q)
    (fun n => let ⟨v, e⟩ := (h n).1.2; ⟨_, kernel.lift_ι _ _ (by simp [← e])⟩)
    fun n => by linarith [(h n).2.1.2, rank_add_rank_le (kernel.condition (c n).q), rank_of_epi (c n).q]
  refine ⟨⟨k, cokernel.π i⟩, ⟨large, by linarith [len_cokernel i, rank_of_mono i]⟩, fun b => RamanujanBound.rank_eq_zero_iff.1 (le_antisymm ?_ (rank_nonneg _))⟩
  refine ge_of_tendsto' (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)).const_div_atTop ε) fun n => le_trans ?_ ((h n).2.2 b)
  obtain ⟨⟨u, e⟩, g, w⟩ := And.intro (down n) (up n)
  have z : kernel.ι (c n).q ≫ cokernel.π i = 0 := by simp [← w]
  simpa [reassoc_of% e] using rank_comp_comp_le u ((c n).k ≫ f b ≫ (c n).q) (Abelian.epiDesc _ _ z)

end FormsAsCovers.Summit.Far.Wild
