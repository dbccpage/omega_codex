import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionTwo.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.FullSpaceImage
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.FrobeniusRelation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Determinant
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.DualIdempotents
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobeniusEigenpart.CompositeAutomorphism
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.SaturationTransfer
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantMapCount.MatrixRingMap

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis)
open scoped Classical
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {k k1 : FinitePadicSubfield l}
  {τ : Au l → ConstantPreservingAut₃ Ω F} {T : PicardTorsionBasis l Ω F} {Λ : AbsoluteGenusZero.N.Lw b a ε k1} {M : GaussModel b F}
theorem sectionTwo_lemma11 (l2 : l ≠ 2) (ac : Ac b.j k1 τ) {z : ConstantPreservingAut₃ Ω F} (hOn : OnK z 1) (hl1 : z.σ ^ l = 1) {σ : Au l} (hσ : IsIsometryFixingField k1 σ) (hc : (τ σ).σ * z.σ = z.σ * (τ σ).σ)
    (g : End ℚ_[l] (ms T z - 1).range) (hg : ∀ v, (g v).1 = ms T (τ σ) v) {n : ℕ} (r : finrank ℚ_[l] (ms T z - 1).range = 2 * n) : algebraMap _ ℂ_[l] g.det = chi σ ^ n := by
  obtain ⟨f, hf⟩ := exists_ringEquiv_onK (τ σ)
  have os : AutLiesOver b (τ σ) σ := ⟨f, hf, fun c => by
    obtain ⟨c', e1, e2⟩ := ac.cst σ hσ c
    rw [← e2, (algebraMap Ω F).injective ((hf c).symm.trans e1)]⟩
  have zl : ms T z ^ l = 1 := (PadicSections.G.EquivariantMatrixRingMap.push_pow T z PadicSections.G.EquivariantMatrixRingMap.identityAut l hl1.symm).symm.trans (lq_one T rfl)
  have cm : Commute (ms T (τ σ)) (ms T z) :=
    (lq_mul T (t := CompositeAutomorphism (τ σ) z) rfl).symm.trans ((congrArg (ms T) (lq_ext (s := CompositeAutomorphism (τ σ) z) (t := CompositeAutomorphism z (τ σ)) hc)).trans (lq_mul T (t := CompositeAutomorphism z (τ σ)) rfl))
  exact lq_det s6_holds l2 ac.ff.2.1 T ⟨1, hOn, fun _ => rfl⟩ os zl cm g hg r
set_option maxHeartbeats 3200000 in
theorem sectionTwo_lemma12 (lo : PointsWithGivenLogarithm) (c : AbsoluteGenusZero.N.Lc τ T Λ M) {z : ConstantPreservingAut₃ Ω F} (hkk : k.1 ≤ k1.1) (hDk : IsCommutingOrderPrimeAut τ M.t k z) (h' : (ms T z - 1).range ≤ c.U) (g : Au l → End ℚ_[l] (ms T z - 1).range) (n : ℕ)
    (hd : finrank ℚ_[l] (ms T z - 1).range = 2 * n) (hg : ∀ σ, IsIsometryFixingField k σ → ∀ v, (g σ v).1 = ms T (τ σ) v) (jq : Fin (4 * n) → CoverHom Λ.E c.S) (hjm : ∀ q, jq q ∈ InducedHomLattice c.X Λ.E)
    (hindq : LinearIndependent ℚ_[l] fun q => jq q ∘ₗ c.ι ∘ₗ Submodule.inclusion h') (hTw : ∀ q, ∃ T0 : Tm Λ.E c.S Λ.E.toSv, T0.ComputesComposite (jq q) LinearMap.id) :
    HasRationalLatticeLogarithms Λ.E c.X (c.ι ∘ₗ Submodule.inclusion h') g n := by
  have key1 : ∀ (W A : Type) [AddCommGroup W] [Module ℚ_[l] W] [AddCommGroup A] [Module ℚ_[l] A]
      (io : W →ₗ[ℚ_[l]] A) (g0 : W →ₗ[ℚ_[l]] W) (gA : A →ₗ[ℚ_[l]] A), (∀ x, gA (io x) = io (g0 x)) → io ∘ₗ g0 = gA ∘ₗ io :=
    fun W A _ _ _ _ io g0 gA h1 => LinearMap.ext fun x => (h1 x).symm
  have key2 : ∀ (W A B : Type) [AddCommGroup W] [Module ℚ_[l] W] [AddCommGroup A] [Module ℚ_[l] A] [AddCommGroup B] [Module ℚ_[l] B]
      (j : A →ₗ[ℚ_[l]] B) (io : W →ₗ[ℚ_[l]] A) (g0 : W →ₗ[ℚ_[l]] W) (gA : A →ₗ[ℚ_[l]] A) (gB : B →ₗ[ℚ_[l]] B),
      io ∘ₗ g0 = gA ∘ₗ io → j ∘ₗ gA = gB ∘ₗ j → (j ∘ₗ io) ∘ₗ g0 = gB ∘ₗ (j ∘ₗ io) := by
    intro W A B _ _ _ _ _ _ j io g0 gA gB h1 h2
    rw [LinearMap.comp_assoc, h1, ← LinearMap.comp_assoc, h2, LinearMap.comp_assoc]
  have key3 : ∀ (W A : Type) [AddCommGroup W] [Module ℚ_[l] W] [AddCommGroup A] [Module ℚ_[l] A] (U : Submodule ℚ_[l] A) (io : W →ₗ[ℚ_[l]] A) (Q : A → Prop),
      U = LinearMap.range io → (∀ x, Q (io x)) → ∀ y ∈ U, Q y := by
    intro W A _ _ _ _ U io Q hU hQ y hy
    rw [hU] at hy
    obtain ⟨x, rfl⟩ := hy
    exact hQ x
  have hIc : CoverInclusionCondition c.X T (c.ι ∘ₗ Submodule.inclusion h') := compatible_comp_inclusion c.X T h' c.ι c.ok.2.1
  have hSr := c.ok.2.2.1
  have hk1 : ∀ σ, IsIsometryFixingField k1 σ → IsIsometryFixingField k σ := fun σ hσ => ⟨hσ.1, fun x hx => hσ.2 x (hkk hx)⟩
  have hOn := hDk.1
  have hl1 := hDk.2.1
  have ht := hDk.2.2.1
  have hcomL := hDk.2.2.2
  have hcom' : ∀ σ, IsIsometryFixingField k1 σ → (τ σ).σ * z.σ = z.σ * (τ σ).σ := fun σ hσ => hcomL σ (hk1 σ hσ)
  have hdet : ∀ σ, IsIsometryFixingField k1 σ → algebraMap _ ℂ_[l] (LinearMap.det (g σ)) = chi σ ^ n := fun σ hσ =>
    sectionTwo_lemma11 Λ.E.ok.1 c.X.pl.1.1 hOn hl1 hσ (hcom' σ hσ) (g σ) (hg σ (hk1 σ hσ)) hd
  have hgal := fun σ (hσ : IsIsometryFixingField k1 σ) (v : (ms T z - 1).range) =>
    galois_apply_inclusion_eq Λ.E Λ.Y c.X T _ hIc hSr hσ v (g σ v) (hg σ (hk1 σ hσ) v)
  have he := fun σ (hσ : IsIsometryFixingField k1 σ) => @key1 (ms T z - 1).range c.S.Z _ _ _ c.S.md _ (g σ) (c.S.V.g σ) (hgal σ hσ)
  have hb : ∀ σ, IsIsometryFixingField k1 σ → Bijective (g σ) := fun σ hσ =>
    (Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 fun h => by
      have := hdet σ hσ
      rw [h, map_zero] at this
      exact pow_ne_zero _ (PadicSections.G.LtL_Bd_A.chi_ne σ) this.symm))
  have hinj := injective_of_coverInclusionCondition c.X T _ hIc
  refine Exists.elim (hO6 l Λ.f c.r 0 k1 Λ.ρ Λ.R Ω κ Λ.P b a ε Λ.E c.S Λ.E.toSv F M τ c.X z hOn ht hcom') fun ζ h => Exists.elim h fun s' h6 => ?_
  have hZt := h6.1
  have hex := h6.2.1
  have hIn := h6.2.2.1
  have hcl := h6.2.2.2
  have hVr := span_sub_eq_range_inclusion c.X T _ hIc z hl1 s' rfl hIn
  have h5c := @span_eq_image_of_injective l _ (ms T z - 1).range c.S.Z Λ.E.toSv.Z _ _ _ _ c.S.md _ Λ.E.toSv.md _ hinj _ hVr n hd g c.S.V.g (fun σ => IsIsometryFixingField k1 σ) chi
    (fun σ hσ w => hgal σ hσ w) hdet _ jq hindq
  refine Exists.elim h5c.2.2.1 fun gV hgV => ?_
  have hLa := fun q => ((q3_u4 c).2 (jq q) (hjm q)).2
  refine Exists.elim (exists_linearIndependent_projection_sub Λ.E c.X z _ n gV jq hSr hOn ht hcom' hIn rfl h5c.1 h5c.2.1 hgV (fun q => ⟨hTw q, hLa q⟩) h5c.2.2.2 hZt hex hcl) fun x hx => ?_
  refine Exists.elim (exists_coordinates_independent_and_surjective c.X (Submodule.span ℚ_[l] {x | ∃ u, c.S.at u 0 = 0 ∧ x = s' u - u}) hSr hZt (fun u hu => Submodule.subset_span ⟨u, hu, rfl⟩) n x hx) fun p hp => ?_
  have hLi := hp.1
  have hdd := hp.2
  refine ⟨c.ok.2.2.2, hd, fun σ hσ => ⟨hdet σ hσ, he σ hσ⟩, fun v => ⟨q6_L c.X T _ hIc v, ?_⟩, ⟨LinearMap.range c.ι, inferInstance, fun y hy => mem_range_of_log_eq_zero c y hy⟩, ⟨fun q => ⟨jq q, hjm q⟩, hindq⟩,
    sectionTwo_lemma18 c z hOn hl1 ht h' g n hd hb he, p, fun cc hcc => hLi cc ?_, ?_⟩
  · exact frobenius_relation_on_image q2_holds q4_holds c (sectionTwo_lemma13 k1) g n hd (Submodule.inclusion h') (fun σ o => ⟨hdet σ o, fun v => hg σ (hk1 σ o) v⟩) _ hindq
      (fun q σ hσ => @key2 (ms T z - 1).range c.S.Z Λ.E.toSv.Z _ _ _ c.S.md _ Λ.E.toSv.md (jq q) _ (g σ) _ _ (he σ hσ) (hLa q σ hσ)) v
  · refine @key3 (ms T z - 1).range c.S.Z _ _ _ c.S.md _ _ _ hVr ?_
    exact hcc
  · exact sectionTwo_lemma15 hZt hIn h' n p hdd (lo l Ω κ b a ε k1 Λ F M τ c.r c.S c.X hSr)
set_option maxHeartbeats 3200000 in
theorem fy_of (lo : PointsWithGivenLogarithm) : MovedPartInLargerChart := by
  intro l _ Ω κ F _ _ _ _ b a ε _ τ T hl hSs _ k Λ M c z h g n hDk hd hg hj0
  refine Exists.elim hj0 fun j hj => ?_
  have ac := c.X.pl.1.1
  have hCh : IsAdaptedChart M k τ a z := ⟨fun σ o => (c.X.pl.1.2 σ o).1, hDk.2.2.1, isGoodChart_of_curveAtLevel c⟩
  refine Exists.elim (exists_points_linearIndependent_sum_comp c.X Λ.E (c.ι ∘ₗ Submodule.inclusion h) _ (fun q => exists_multiple_restrict_mem c.X Λ.E c.ι _ (j q).2) hj) fun w hInd => ?_
  refine Exists.elim (hHL_H3 l Ω κ F b a ε k τ z M hl hSs ac hDk.1 hCh _ w ∅ Set.finite_empty) fun t2 h0 => Exists.elim h0 fun h2 h3 =>
    Exists.elim h3.2.2.2 fun Nw h0 => Exists.elim h0 fun cw h3' => ?_
  have hCh2 := h3.1
  have hdisc := h3.2.1
  have hOv := h3.2.2.1
  have hNw := h3'.1
  have hMp := h3'.2
  have thw := fun q => hU7 l Ω κ F b {M with t := t2, ff := h2} k τ a ε (fun i => Nw q • w q i + ct a (cw q)) ∅ ac Set.finite_empty (hMp q)
  refine Exists.elim (Classical.axiomOfChoice thw) fun kw hkw => ?_
  refine Exists.elim (exists_common_extension_field k kw) fun k₁ hk0 => ?_
  have nl := hk0.1
  have hk₁ := hk0.2
  refine ⟨{M with t := t2, ff := h2}, k₁, hCh2.2.2, fun k' Λ' c' hk' => ?_⟩
  have hkk : k.1 ≤ k'.1 := nl.1.trans hk'
  have hds : ∀ s, ∃ s', M.V (c.X.w s).1 = GaussModel.V {M with t := t2, ff := h2} (c'.X.w s').1 ∧
      ∀ Q, M.PlaceReducesTo₂ Q (c.X.w s) ↔ GaussModel.PlaceReducesTo₂ {M with t := t2, ff := h2} Q (c'.X.w s') := by
    intro s
    obtain ⟨s', hs'⟩ := (c'.X.pl.2.2.2.1 (c.X.w s)).mp (hdisc _ ((c.X.pl.2.2.2.1 (c.X.w s)).mpr ⟨s, rfl⟩))
    exact ⟨s', by rw [hs'], fun Q => by rw [hs']; exact (hOv _ Q).symm⟩
  have hc := hCH l Λ.f c.r k Λ.ρ Λ.R Ω κ F Λ.B Λ.P b a ε Λ.E Λ'.f c'.r k' Λ'.ρ Λ'.R
    Λ'.P Λ'.E M {M with t := t2, ff := h2} τ c.S c'.S c.X c'.X hds
  have pf := hc.1
  refine Exists.elim hc.2 fun η1 hη => ?_
  have hη1 := hη.2
  have tsrc := Uc_compatible_of_chart_change hG3 hY0 hU0 c.X Λ.E Λ'.E t2 h2 c'.X η1 hη1
  have i2 : (ms T z - 1).range ≤ c'.U := h.trans (curveAtLevel_subspace_mono c c' pf)
  have Ic1 := compatible_comp_inclusion c.X T h c.ι c.ok.2.1
  have Ic2 := compatible_comp_inclusion c'.X T i2 c'.ι c'.ok.2.1
  have hI2 := LtL_existsEquivariantCorrespondence_H4_ind hG3 hY0 hU0 c.X Λ.E Λ'.E c'.X η1 _ _ _ Ic1 Ic2 tsrc w hInd
  have exw := fun q i => (existsUnique_Uc hG3 hY0 hU0 c'.X Λ'.E i (w q i)).exists
  have exw' := fun q => Classical.axiomOfChoice (exw q)
  refine Exists.elim (Classical.axiomOfChoice exw') fun Jw hJw => ?_
  have hJw' := fun q i =>
    (Uc_add_ct_iff c'.X Λ'.E i _ (cw q) _).2 (Uc_zsmul hG3 hY0 hU0 hE2 c'.X Λ'.E i (hJw q i) (Nw q))
  refine Exists.elim (hU8 l Λ'.f c'.r c'.r k' Λ'.ρ Λ'.R Ω κ Λ'.P b a ε Λ'.E c'.S c'.S) fun x8 h0 => Exists.elim h0 fun y8 h8 => ?_
  have hTw := fun q =>
    hkw q k' Λ'.ρ Λ'.f c'.r 0 Λ'.R Λ'.P Λ'.E c'.S Λ'.E.toSv c'.X x8 y8 1 _ _ ((hk₁ q).trans hk')
      h8.1 h8.2 (fun j h => absurd h one_ne_zero) (hJw' q)
  have hindq := @linearIndependent_smul_sum_comp l _ (ms T z - 1).range c'.S.Z Λ'.E.toSv.Z _ _ _ c'.S.md _ Λ'.E.toSv.md _ _ Jw _ Nw hNw (hI2 Jw hJw)
  refine ⟨i2, sectionTwo_lemma12 lo c' hkk ⟨hDk.1, hDk.2.1, hCh2.2.1, hDk.2.2.2⟩ i2 g n hd hg _ (fun q => ?_) hindq hTw⟩
  exact AddSubgroup.sum_mem _ fun i _ => AddSubgroup.subset_closure ⟨i, _, hJw' q i⟩
end ProPGrothendieck.ProPGrothendieckLemmas
