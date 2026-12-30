import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.RealTowers
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation
open ArtinSoluble ArtinSoluble.L Gal ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem keep_smul_top_entry {n : ℕ} {R : Type} [CommRing R] {I : Ideal R} {e : Mat n R} (he : e ∈ I • (⊤ : Submodule R (Mat n R)))
    (a b : Fin (n + 1)) : e a b ∈ I := by
  induction he using Submodule.smul_induction_on' with
  | smul r hr x _ => exact I.mul_mem_right _ hr
  | add x _ y _ hx hy => exact I.add_mem hx hy

theorem keep_cong_map {n : ℕ} {R : Type} [CommRing R] {I : Ideal R} {a b : Mat n R} (h : Cong (I • ⊤) a b) :
    a.map (Ideal.Quotient.mk I) = b.map (Ideal.Quotient.mk I) := by
  obtain ⟨e, he, rfl⟩ := h
  rw [Matrix.map_mul, Matrix.map_add _ (map_add _)]
  have z : e.map (Ideal.Quotient.mk I) = 0 := by
    ext a c
    exact Ideal.Quotient.eq_zero_iff_mem.2 (keep_smul_top_entry he a c)
  rw [z, Matrix.map_one _ (map_zero _) (map_one _), add_zero, one_mul]

theorem keep_coeff_one {j : ℕ} (hj : 2 ≤ j) {n : ℕ} {a b : Mat n (PowerSeries (ZMod p))}
    (h : a.map (Ideal.Quotient.mk (Ideal.span {PowerSeries.X ^ j})) = b.map (Ideal.Quotient.mk (Ideal.span {PowerSeries.X ^ j}))) :
    a.map (PowerSeries.coeff 1) = b.map (PowerSeries.coeff 1) := by
  ext s t
  have e : a s t - b s t ∈ Ideal.span {(PowerSeries.X : PowerSeries (ZMod p)) ^ j} :=
    Ideal.Quotient.eq.1 (congrFun (congrFun h s) t)
  have d := PowerSeries.X_pow_dvd_iff.1 (Ideal.mem_span_singleton.1 e) 1 (by omega)
  rw [map_sub, sub_eq_zero] at d
  exact d

theorem keep_isLocallyConstant {T : Type} [TopologicalSpace T] {n : ℕ} {f : T → Mat n (PowerSeries (ZMod p))}
    (h : IsCont (PowerSeries (ZMod p)) f) (j : ℕ) :
    IsLocallyConstant fun t => (f t).map (Ideal.Quotient.mk (Ideal.span {PowerSeries.X ^ j})) := by
  obtain ⟨N, -, -, c⟩ := h
  have jac : Ring.jacobson (PowerSeries (ZMod p)) = Ideal.span {PowerSeries.X} := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, PowerSeries.maximalIdeal_eq_span_X]
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => (c j t).mono fun t' ht => ?_
  rw [jac, Ideal.span_singleton_pow] at ht
  ext s u
  exact Ideal.Quotient.eq.2 (keep_smul_top_entry (Submodule.smul_mono le_rfl le_top ht) s u)

theorem isIrreducibleBaseSolution_and_indep_baseChange {D D' : Setting p} {T T' : Finset ℕ} {n j : ℕ} {ι : Type} (G : Guards D T T') (a : Further D T T' D') (hj : 2 ≤ j)
    {y : ι → Arc p n} (hy : ∀ i, IsFirstOrderSurjectiveSolution D (pPlaces p) j (.span {PowerSeries.X ^ j}) (y i)) (hi : Indep D y) :
    (∀ i, IsFirstOrderSurjectiveSolution D' (pPlaces p) j (.span {PowerSeries.X ^ j}) (y i)) ∧ Indep D' y := by
  set q : Mat n (PowerSeries (ZMod p)) → Mat n (PowerSeries (ZMod p) ⧸ Ideal.span {(PowerSeries.X : PowerSeries (ZMod p)) ^ j}) :=
    fun A => A.map (Ideal.Quotient.mk _) with hq
  have qmul : ∀ A B, q (A * B) = q A * q B := fun A B => Matrix.map_mul
  have qone : q 1 = 1 := Matrix.map_one _ (map_zero _) (map_one _)
  have image : (fun g i => q (y i g)) '' (D'.Γ : Set (𝔾 p)) = (fun g i => q (y i g)) '' (D.Γ : Set (𝔾 p)) := by
    refine a.image G ?_ ?_ ?_
    · intro g hg h hh
      funext i
      exact (keep_cong_map ((hy i).mul g (D.K_le_k hg) h (D.K_le_k hh))).trans (qmul _ _)
    · have lc : ∀ i, IsLocallyConstant fun g : D.K.G => q (y i g) := fun i =>
        keep_isLocallyConstant ((hy i).cont.comp (f := fun g : D.K.G => (⟨g.1, D.K_le_k g.2⟩ : D.k.toSubgroup))
          (continuous_subtype_val.subtype_mk _)) j
      have e : {g : D.K.G | (fun i => q (y i g)) = 1} = ⋂ i, {g : D.K.G | q (y i g) = 1} := by
        ext g; simp [funext_iff]
      rw [e]
      exact isClosed_iInter fun i => (lc i).isClosed_fiber 1
    · intro w hw g hg
      funext i
      exact (keep_cong_map ((hy i).unr w hw g hg.1 (D.K_le_k hg.2))).trans qone
  have keep : ∀ g ∈ D.Γ, ∃ g' ∈ D'.Γ, ∀ i, (y i g').map (PowerSeries.coeff 1) = (y i g).map (PowerSeries.coeff 1) := by
    intro g hg
    obtain ⟨g', hg', e⟩ : (fun i => q (y i g)) ∈ (fun g i => q (y i g)) '' (D'.Γ : Set (𝔾 p)) := image ▸ ⟨g, hg, rfl⟩
    exact ⟨g', hg', fun i => keep_coeff_one hj (congrFun e i)⟩
  obtain ⟨F', h, -, rfl⟩ := a
  have le : ∀ g ∈ (D.extend h).k, g ∈ D.k := fun g hg => ⟨h.le hg.1, hg.2⟩
  refine ⟨fun i => ?_, fun X hX => ?_⟩
  · exact
      { cont := (hy i).cont.comp (f := fun g : (D.extend h).k.toSubgroup => (⟨g.1, le g g.2⟩ : D.k.toSubgroup))
          (continuous_subtype_val.subtype_mk _)
        res := fun g hg => (hy i).res g (le g hg)
        mul := fun g hg k hk => (hy i).mul g (le g hg) k (le k hk)
        pol := fun g hg => (hy i).pol g (le g hg)
        unr := fun w hw g hw' hg => (hy i).unr w hw g hw' (le g hg)
        chart := fun r hr o => absurd ⟨p, hr⟩ o.moving
        det := fun g hg => (hy i).det g (le g hg)
        wild := fun w hw g hw' hg => (hy i).wild w hw g hw' (le g hg)
        onto := fun X hX => by
          obtain ⟨g, hg, e⟩ := (hy i).onto X hX
          obtain ⟨g', hg', e'⟩ := keep g hg
          exact ⟨g', hg', (e' i).trans e⟩ }
  · obtain ⟨g, hg, e⟩ := hi X hX
    obtain ⟨g', hg', e'⟩ := keep g hg
    exact ⟨g', hg', fun i => (e' i).trans (e i)⟩

end ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation
