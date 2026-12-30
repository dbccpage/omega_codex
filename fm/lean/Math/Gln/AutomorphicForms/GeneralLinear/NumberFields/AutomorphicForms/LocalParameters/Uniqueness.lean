import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.StepStatements
import Gln.GaussianModel.QuaternionForms.WeilGroup.NumberFields.DecompositionGroups

open NumberField Filter RamanujanSelberg MeasureTheory Topology
open QuaternionForms QuaternionForms.Local QuaternionForms.Local.Fields
open GaussianFoundations.Motives (Qbar GalQ)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements

namespace Uniq
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}

theorem mem_embeddingStabilizer_iff_apply {t : K →+* PadicAlgCl p} {g : LG p} : g ∈ CompletionLanglandsSubgroup t ↔ ∀ a, g.1 • t a = t a := by
  simp [CompletionLanglandsSubgroup, Subgroup.mem_iInf]

def imageFixingSubgroup (ε : K →+* Qbar) : Subgroup GalQ := ε.toRatAlgHom.fieldRange.fixingSubgroup

theorem mem_fixer {ε : K →+* Qbar} {σ : GalQ} : σ ∈ imageFixingSubgroup ε ↔ ∀ a, σ (ε a) = ε a := by
  rw [imageFixingSubgroup, IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h a => h _ ⟨a, rfl⟩, fun h _ ⟨a, e⟩ => e ▸ h a⟩

theorem isOpen_fixer (ε : K →+* Qbar) : IsOpen (imageFixingSubgroup ε : Set GalQ) :=
  have : FiniteDimensional ℚ ε.toRatAlgHom.fieldRange := (AlgEquiv.ofInjectiveField ε.toRatAlgHom).toLinearEquiv.finiteDimensional
  IntermediateField.fixingSubgroup_isOpen _

variable (e : Qbar →ₐ[ℚ] PadicAlgCl p)
def π : WeilGroup p →* GalQ := (PadicAbsoluteGaloisGroup.restrict e).comp WeilGroup.gal

theorem π_apply (w : WeilGroup p) (a : Qbar) : e (π e w a) = w • e a := PadicAbsoluteGaloisGroup.restrict_apply e _ a

theorem continuous_π : Continuous (π e) := (Weil.continuous_restrict e).comp continuous_gal

theorem mem_Fx_iff_mem_fixer (ε : K →+* Qbar) (g : LG p) : g ∈ CompletionLanglandsSubgroup (e.toRingHom.comp ε) ↔ π e g.1 ∈ imageFixingSubgroup ε :=
  mem_embeddingStabilizer_iff_apply.trans <| .trans (forall_congr' fun a => by rw [← e.injective.eq_iff]; exact (π_apply e g.1 (ε a)).congr_left.symm) mem_fixer.symm

theorem exists_open (w : WeilGroup p) (hw : 0 < WeilGroup.deg w) (G : Subgroup GalQ) (hG : IsOpen (G : Set GalQ)) (wG : π e w ∈ G) (V : Set GalQ) (hV : IsOpen V) (h1 : 1 ∈ V) :
    ∃ H ≤ G, IsOpen (H : Set GalQ) ∧ π e w ∈ H ∧ ∀ τ ∈ WeilGroup.inertia p, π e τ ∈ H → π e τ ∈ V := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hw.le
  have k0 : 0 < k := by omega
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hV.inter hG) ⟨h1, G.one_mem⟩
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have a0 : 0 < N.toSubgroup.index * k := Nat.mul_pos (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) k0
  have p1 := Nat.one_lt_pow a0.ne' p.2.one_lt
  have : NeZero ((p : ℕ) ^ (N.toSubgroup.index * k) - 1) := ⟨by omega⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar ((p : ℕ) ^ (N.toSubgroup.index * k) - 1)
  have T : Teich (e ζ) := ⟨_, a0, by rw [← Nat.sub_add_cancel p1.le, pow_succ, ← map_pow, hζ.pow_eq_one, map_one, one_mul]⟩
  obtain ⟨N', hN'⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (N.isOpen.inter (stabilizer_isOpen_of_isIntegral ζ)) ⟨N.one_mem', one_smul _ _⟩
  refine ⟨Subgroup.zpowers (π e w) ⊔ N'.toSubgroup, sup_le (Subgroup.zpowers_le.2 wG) fun n h => (hN (hN' h).1).2, Subgroup.isOpen_mono le_sup_right N'.isOpen,
    Subgroup.mem_sup_left (Subgroup.mem_zpowers _), fun τ hτ h => ?_⟩
  obtain ⟨_, ⟨b, rfl⟩, n, hn, h⟩ := Subgroup.mem_sup_of_normal_right.1 h
  have f : π e τ ∈ MulAction.stabilizer GalQ ζ := e.injective ((π_apply e τ ζ).trans (T.inertia hτ))
  rw [← h, Subgroup.mul_mem_cancel_right _ (hN' hn).2] at f
  have f : π e (w ^ b.natAbs) ∈ MulAction.stabilizer GalQ ζ := by
    rw [map_pow, ← zpow_natCast]
    rcases b.natAbs_eq with c | c
    · rwa [← c]
    · rwa [← inv_mem_iff, ← zpow_neg, ← c]
  have f : ζ ^ (p : ℕ) ^ (b.natAbs * k) = ζ := e.injective <| by
    have := T.smul (w := w ^ b.natAbs) (f := b.natAbs * k) (by rw [deg_pow, hk, Nat.cast_mul])
    exact ((map_pow e _ _).trans this.symm).trans ((π_apply e _ ζ).symm.trans (congrArg e f))
  rw [← Nat.sub_add_cancel (Nat.one_le_pow _ _ p.2.pos), pow_succ, mul_eq_right₀ (hζ.ne_zero (NeZero.ne _)), hζ.pow_eq_one_iff_dvd, ← Nat.gcd_eq_left_iff_dvd,
    Nat.pow_sub_one_gcd_pow_sub_one, tsub_left_inj (Nat.one_le_pow _ _ p.2.pos) p1.le, (Nat.pow_right_injective p.2.two_le).eq_iff, Nat.gcd_eq_left_iff_dvd,
    Nat.mul_dvd_mul_iff_right k0, ← Int.natCast_dvd] at f
  obtain ⟨c, rfl⟩ := f
  refine (hN (h ▸ N.toSubgroup.mul_mem ?_ (hN' hn).1)).1
  simp only [zpow_mul, zpow_natCast]
  exact N.toSubgroup.zpow_mem (N.toSubgroup.pow_index_mem _) c

theorem exists_emb (t : K →+* PadicAlgCl p) : ∃ (e : Qbar →ₐ[ℚ] PadicAlgCl p) (ε : K →+* Qbar), e.toRingHom.comp ε = t := by
  let ε : K →ₐ[ℚ] Qbar := IsAlgClosed.lift
  let _ := ε.toRingHom.toAlgebra
  let _ := t.toAlgebra
  have := Algebra.IsAlgebraic.tower_top (K := ℚ) (A := Qbar) K
  let e : Qbar →ₐ[K] PadicAlgCl p := IsAlgClosed.lift
  exact ⟨e.toRingHom.toRatAlgHom, ε, e.comp_algebraMap⟩

theorem degree_pos (v : Pl K) : 0 < primeDegreeK v :=
  ArithmeticFunction.cardFactors_pos_iff_one_lt.2 (HeightOneSpectrum.one_lt_absNorm v)

theorem isOpen_embeddingStabilizer (t : K →+* PadicAlgCl p) : IsOpen (CompletionLanglandsSubgroup t : Set (LG p)) := by
  obtain ⟨e, ε, rfl⟩ := exists_emb t
  convert (isOpen_fixer ε).preimage ((continuous_π e).comp continuous_fst)
  exact Set.ext (mem_Fx_iff_mem_fixer e ε)

theorem exists_field (t : K →+* PadicAlgCl p) (g : LG p) (hg : g ∈ CompletionLanglandsSubgroup t) (k : 0 < WeilGroup.deg g.1) (U : Set (WeilGroup.inertia p)) (hU : U ∈ 𝓝 1) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra K E) (t' : E →+* PadicAlgCl p), t'.comp (algebraMap K E) = t ∧ g ∈ CompletionLanglandsSubgroup t' ∧
      ∀ τ : WeilGroup.inertia p, (τ.1, 1) ∈ CompletionLanglandsSubgroup t' → τ ∈ U := by
  obtain ⟨e, ε, rfl⟩ := exists_emb t
  have emb : IsClosedEmbedding fun τ : WeilGroup.inertia p => π e τ := ((continuous_π e).comp continuous_subtype_val).isClosedEmbedding
    (((Weil.restrict_injective e).comp gal_injective).comp Subtype.val_injective)
  rw [emb.isInducing.nhds_eq_comap] at hU
  obtain ⟨V, hV, h⟩ := hU
  obtain ⟨V', le, o, h1⟩ := mem_nhds_iff.1 hV
  obtain ⟨H, hH, oH, gH, small⟩ := exists_open e g.1 k _ (isOpen_fixer ε) ((mem_Fx_iff_mem_fixer e ε g).1 hg) V' o (map_one (π e) ▸ h1)
  obtain ⟨E, rfl, sub⟩ : ∃ E : IntermediateField ℚ Qbar, E.fixingSubgroup = H ∧ ∀ a, ε a ∈ E :=
    ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen oH⟩, fun a => (IntermediateField.mem_fixedField_iff _ _).2 fun σ h => mem_fixer.1 (hH h) a⟩
  have : FiniteDimensional ℚ E := (InfiniteGalois.isOpen_iff_finite E).1 oH
  have : NumberField E := {}
  have mem : ∀ x, x ∈ CompletionLanglandsSubgroup (e.toRingHom.comp (algebraMap E Qbar)) ↔ π e x.1 ∈ E.fixingSubgroup := fun x => by
    rw [mem_Fx_iff_mem_fixer, mem_fixer, IntermediateField.mem_fixingSubgroup_iff, Subtype.forall]; rfl
  exact ⟨E, inferInstance, this, (ε.codRestrict E sub).toAlgebra, e.toRingHom.comp (algebraMap E Qbar), RingHom.ext fun _ => rfl, (mem g).2 gH,
    fun τ hτ => @h τ (le (small τ τ.2 ((mem (τ, 1)).1 hτ)))⟩

theorem zero_mem {X : Type} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [T2Space X] [CompactSpace X] (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {S : Set X} (hS : IsClopen S) (ne : S.Nonempty) {F F' : X → ℂ} (c : ContinuousOn F S) (c' : ContinuousOn F' S) (h : ⨍ x in S, F x ∂μ = ⨍ x in S, F' x ∂μ)
    {z : ℂ} {η : ℝ} (b : ∀ x ∈ S, F x - F' x ∈ Metric.closedBall z η) : dist 0 z ≤ η := by
  have i := c.integrableOn_compact (μ := μ) hS.1.isCompact
  have i' := c'.integrableOn_compact (μ := μ) hS.1.isCompact
  have := (convex_closedBall z η).set_average_mem Metric.isClosed_closedBall (hS.2.measure_ne_zero μ ne) (measure_ne_top _ _)
    (ae_restrict_of_forall_mem hS.2.measurableSet b) (i.sub i')
  rwa [setAverage_eq, integral_sub i i', smul_sub, ← setAverage_eq, ← setAverage_eq, h, sub_self] at this

end Uniq
open Uniq

theorem s_uniq : St_uniq := fun pos A R R' i i' K _ _ p t γ hγ g hg => by
  obtain ⟨⟨Y, hY⟩, hE⟩ := (A K).1 γ hγ
  obtain ⟨v, -, -, g₀, h₀, d₀⟩ := (A K).2 p t
  refine congrFun (pos p (CompletionLanglandsSubgroup t) _ _ _ _ (i'.char K p t Y γ hY) (i.char K p t Y γ hY) ⟨g₀, h₀, d₀ ▸ Nat.cast_pos.2 (degree_pos v)⟩ fun ⟨g, hg⟩ k => ?_) ⟨g, hg⟩
  have ι : Continuous fun τ : WeilGroup.inertia p => ((τ.1, 1) : LG p) := continuous_subtype_val.prodMk continuous_const
  have cont : ∀ {R : Family}, IsRec R → ∀ τ : WeilGroup.inertia p, (τ.1, 1) ∈ CompletionLanglandsSubgroup t → ContinuousAt (fun τ : WeilGroup.inertia p => R t γ (g * (τ.1, 1))) τ := fun {R} i τ h => by
    obtain ⟨ρ, c, -, h'⟩ := i.char K p t Y γ hY
    have : ContinuousOn (R t γ) (CompletionLanglandsSubgroup t) := continuousOn_iff_continuous_domRestrict.2 (c.matrix_trace.congr h')
    exact (this.continuousAt ((isOpen_embeddingStabilizer t).mem_nhds (mul_mem hg h))).comp (f := fun τ : WeilGroup.inertia p => g * (τ.1, 1)) (continuous_const.mul ι).continuousAt
  refine sub_eq_zero.1 (eq_of_forall_dist_le fun η hη => ?_).symm
  obtain ⟨E, _, _, _, t', rfl, g', small⟩ := exists_field t g hg k _
    (((cont i' 1 (one_mem _)).sub (cont i 1 (one_mem _))).preimage_mem_nhds (Metric.closedBall_mem_nhds _ hη))
  obtain ⟨v', pl, dv, -⟩ := (A E).2 p t'
  obtain ⟨j, hj⟩ := dv g g'
  lift j to ℕ+ using (mul_pos_iff_of_pos_left (Nat.cast_pos.2 (degree_pos v'))).1 (hj ▸ k)
  have hS : IsClopen {τ : WeilGroup.inertia p | (τ.1, 1) ∈ CompletionLanglandsSubgroup t'} := IsClopen.preimage ⟨(CompletionLanglandsSubgroup t').isClosed_of_isOpen (isOpen_embeddingStabilizer t'), isOpen_embeddingStabilizer t'⟩ ι
  have avg := fun {R : Family} (i : IsRec R) => ((i.factor E p t' v' _ (hE E) pl).2 g g' j hj).symm.trans
    (setAverage_congr_fun hS.2.measurableSet (.of_forall fun τ h => i.base K E p t' γ hγ _ (mul_mem g' h)))
  have c := fun {R : Family} (i : IsRec R) => continuousOn_of_forall_continuousAt fun τ (h : τ ∈ {τ : WeilGroup.inertia p | (τ.1, 1) ∈ CompletionLanglandsSubgroup t'}) =>
    cont i τ (mem_embeddingStabilizer_iff_apply.2 fun _ => mem_embeddingStabilizer_iff_apply.1 h _)
  simpa [← Prod.one_eq_mk] using zero_mem _ hS ⟨1, one_mem (CompletionLanglandsSubgroup t')⟩ (c i') (c i) ((avg i').symm.trans (avg i)) small

end GeneralLinearForms.Local
