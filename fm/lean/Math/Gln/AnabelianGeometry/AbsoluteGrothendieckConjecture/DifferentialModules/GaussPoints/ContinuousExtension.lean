import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GaussPoints.ConvergentSeries

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {m : ℕ}

namespace FaceGaussPointField
variable {Ψ : Type} [NormedField Ψ] [NormedAlgebra CC Ψ] {S : Fin (m + 1) → Prop} {ρ : Fin (m + 1) → ℝ}
  (x : FaceGaussPointField (CC := CC) Ψ S ρ)

theorem dense_gaussPoint_ev_image : Dense {z : Ψ | ∃ y ∈ x.L, x.ev y = z} := by
  rw [Metric.dense_iff]
  intro z r hr
  obtain ⟨y, hy, h⟩ := x.dense z r hr
  exact ⟨x.ev y, by rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact h, y, hy, rfl⟩

theorem continuous_ext_of_eq_on_ev {T : Type} [TopologicalSpace T] [T2Space T] {f g : Ψ → T} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ y ∈ x.L, f (x.ev y) = g (x.ev y)) : f = g :=
  Continuous.ext_on x.dense_gaussPoint_ev_image hf hg (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)

theorem denseRange_gaussPoint_hom_range_val : DenseRange (Subtype.val : x.gaussPointEvalHom.range → Ψ) :=
  Metric.denseRange_iff.2 fun z r hr => by
    obtain ⟨y, hy, h⟩ := x.dense z r hr
    exact ⟨⟨x.ev y, RingHom.mem_range.2 ⟨⟨y, hy⟩, rfl⟩⟩, by rw [dist_eq_norm]; exact h⟩

variable {V : Type} [NormedAddCommGroup V]

theorem eq_of_hom_eq_of_norm_le (δ : x.L →+ V) {C : ℝ} (hδ : ∀ y : x.L, ‖δ y‖ ≤ C * ‖x.ev y‖) {a b : x.L}
    (h : x.gaussPointEvalHom a = x.gaussPointEvalHom b) : δ a = δ b := by
  have h1 := hδ (a - b)
  rw [← x.gaussPoint_hom_apply, map_sub x.gaussPointEvalHom a b, h, sub_self, norm_zero, mul_zero] at h1
  rw [← sub_eq_zero, ← map_sub]
  exact norm_le_zero_iff.1 h1

def boundedAddHomOnEvalRange (δ : x.L →+ V) {C : ℝ} (hδ : ∀ y : x.L, ‖δ y‖ ≤ C * ‖x.ev y‖) : x.gaussPointEvalHom.range →+ V where
  toFun z := δ (RingHom.mem_range.1 z.2).choose
  map_zero' := by
    have h := (RingHom.mem_range.1 (0 : x.gaussPointEvalHom.range).2).choose_spec
    rw [x.eq_of_hom_eq_of_norm_le δ hδ (h.trans (map_zero x.gaussPointEvalHom).symm), map_zero]
  map_add' a b := by
    have ha := (RingHom.mem_range.1 a.2).choose_spec
    have hb := (RingHom.mem_range.1 b.2).choose_spec
    have hab := (RingHom.mem_range.1 (a + b).2).choose_spec
    rw [← map_add]
    apply x.eq_of_hom_eq_of_norm_le δ hδ
    rw [map_add, hab, ha, hb]
    rfl

theorem dl_ev_eq (δ : x.L →+ V) {C : ℝ} (hδ : ∀ y : x.L, ‖δ y‖ ≤ C * ‖x.ev y‖) (y : x.L) :
    x.boundedAddHomOnEvalRange δ hδ ⟨x.ev y, RingHom.mem_range.2 ⟨y, rfl⟩⟩ = δ y :=
  x.eq_of_hom_eq_of_norm_le δ hδ (RingHom.mem_range.1 (⟨x.ev y, RingHom.mem_range.2 ⟨y, rfl⟩⟩ : x.gaussPointEvalHom.range).2).choose_spec

theorem norm_dl_le (δ : x.L →+ V) {C : ℝ} (hδ : ∀ y : x.L, ‖δ y‖ ≤ C * ‖x.ev y‖) (z : x.gaussPointEvalHom.range) :
    ‖x.boundedAddHomOnEvalRange δ hδ z‖ ≤ C * ‖z‖ := by
  have h := (RingHom.mem_range.1 z.2).choose_spec
  have h1 := hδ (RingHom.mem_range.1 z.2).choose
  rw [← x.gaussPoint_hom_apply, h] at h1
  exact h1

theorem exists_continuous_extension_addHom [CompleteSpace V] (δ : x.L →+ V) {C : ℝ} (hδ : ∀ y : x.L, ‖δ y‖ ≤ C * ‖x.ev y‖) :
    ∃ δ' : Ψ →+ V, Continuous δ' ∧ (∀ y : x.L, δ' (x.ev y) = δ y) ∧ ∀ z, ‖δ' z‖ ≤ C * ‖z‖ := by
  have hu : UniformContinuous (x.boundedAddHomOnEvalRange δ hδ) :=
    AddMonoidHomClass.uniformContinuous_of_bound (x.boundedAddHomOnEvalRange δ hδ) C (x.norm_dl_le δ hδ)
  have hi : IsUniformInducing (Subtype.val : x.gaussPointEvalHom.range → Ψ) :=
    isUniformEmbedding_subtype_val.isUniformInducing
  have hd := x.denseRange_gaussPoint_hom_range_val
  have hF : Continuous ((hi.isDenseInducing hd).extend (x.boundedAddHomOnEvalRange δ hδ)) :=
    (uniformContinuous_uniformly_extend hi hd hu).continuous
  have hFe : ∀ a : x.gaussPointEvalHom.range, (hi.isDenseInducing hd).extend (x.boundedAddHomOnEvalRange δ hδ) (a : Ψ) = x.boundedAddHomOnEvalRange δ hδ a :=
    fun a => (hi.isDenseInducing hd).extend_eq hu.continuous a
  set F := (hi.isDenseInducing hd).extend (x.boundedAddHomOnEvalRange δ hδ) with hFdef
  have hadd : ∀ a b, F (a + b) = F a + F b := fun a b => by
    refine hd.induction_on₂ (p := fun a b => F (a + b) = F a + F b) ?_ (fun a b => ?_) a b
    · exact isClosed_eq (hF.comp continuous_add) ((hF.comp continuous_fst).add (hF.comp continuous_snd))
    · have e : (a : Ψ) + b = ((a + b : x.gaussPointEvalHom.range) : Ψ) := rfl
      rw [e, hFe, hFe, hFe, map_add]
  have hle : ∀ z, ‖F z‖ ≤ C * ‖z‖ := fun z => by
    refine hd.induction_on (p := fun z => ‖F z‖ ≤ C * ‖z‖) z ?_ (fun a => ?_)
    · exact isClosed_le (continuous_norm.comp hF) (continuous_const.mul continuous_norm)
    · rw [hFe]
      exact x.norm_dl_le δ hδ a
  have h0 : F 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    simpa using h
  refine ⟨{ toFun := F, map_zero' := h0, map_add' := hadd }, hF, fun y => ?_, hle⟩
  show F (x.ev y) = δ y
  have e : x.ev y = ((⟨x.ev y, RingHom.mem_range.2 ⟨y, rfl⟩⟩ : x.gaussPointEvalHom.range) : Ψ) := rfl
  rw [e, hFe]
  exact x.dl_ev_eq δ hδ y

theorem exists_continuous_extension_ringHom {K : Type} [NormedField K] [CompleteSpace K] (φ : x.L →+* K) {C : ℝ}
    (hφ : ∀ y : x.L, ‖φ y‖ ≤ C * ‖x.ev y‖) :
    ∃ φ' : Ψ →+* K, Continuous φ' ∧ (∀ y : x.L, φ' (x.ev y) = φ y) ∧ ∀ z, ‖φ' z‖ ≤ C * ‖z‖ := by
  obtain ⟨d, hd, hdy, hdle⟩ := x.exists_continuous_extension_addHom φ.toAddMonoidHom hφ
  have hmul : ∀ a b, d (a * b) = d a * d b := fun a b => by
    refine x.denseRange_gaussPoint_hom_range_val.induction_on₂ (p := fun a b => d (a * b) = d a * d b) ?_ (fun a b => ?_) a b
    · exact isClosed_eq (hd.comp continuous_mul) ((hd.comp continuous_fst).mul (hd.comp continuous_snd))
    · obtain ⟨ya, ha⟩ := RingHom.mem_range.1 a.2
      obtain ⟨yb, hb⟩ := RingHom.mem_range.1 b.2
      have e1 : (a : Ψ) * b = x.ev ((ya * yb : x.L) : LeafSeriesFractionField m CC) := by
        rw [← ha, ← hb, ← map_mul]
        rfl
      have e2 : (a : Ψ) = x.ev ya := by rw [← ha]; rfl
      have e3 : (b : Ψ) = x.ev yb := by rw [← hb]; rfl
      rw [e1, e2, e3, hdy, hdy, hdy]
      exact map_mul φ ya yb
  have h1 : d 1 = 1 := by
    have h := hdy 1
    have e : x.ev ((1 : x.L) : LeafSeriesFractionField m CC) = 1 := x.gaussPoint_ev_one
    rw [e] at h
    rw [h]
    exact map_one φ
  exact ⟨{ toFun := d, map_one' := h1, map_mul' := hmul, map_zero' := map_zero d, map_add' := map_add d },
    hd, fun y => hdy y, hdle⟩

end FaceGaussPointField
end
end AbsoluteGrothendieck.DifferentialModuleFamily
