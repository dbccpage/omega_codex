import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalComponents.ArchimedeanParameter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.SatakeParameters

namespace ArtinSoluble.X.D9
open Filter NumberField ArtinGalois.Fam ArtinGaloisProofs.F8B_loc ComplexEmbedding
open ArtinGaloisProofs.F8B_cen (sat_unique)
open DworkFamily.St (Fld)
open scoped Classical

namespace Arch
variable {K : Fld} [NumberField K] [IsTotallyComplex K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} {p q : (K →+* ℂ) → Multiset (ℤ × ℂ)}

structure Small (p : (K →+* ℂ) → Multiset (ℤ × ℂ)) : Prop where
  lt : ∀ e, ∀ x ∈ p e, |x.2.re| < 1 / 2
  conj : ∀ e, p (conjugate e) = (p e).map fun x => (-x.1, x.2)

theorem Small.ext (a : Small p) (b : Small q) (h : ∀ e, AutomorphicRepresentationsGL.pz (p e) = AutomorphicRepresentationsGL.pz (q e)) (e) : p e = q e :=
  CyclicBaseChange.C.pQ.1 _ _ (fun x m => (Multiset.mem_add.1 m).elim (a.lt e x) (b.lt e x)) (h e) (by
    simpa [a.conj, b.conj, AutomorphicRepresentationsGL.pz, AutomorphicRepresentationsGL.antiholomorphicExponents, neg_div, sub_eq_add_neg] using h (conjugate e))

theorem emb_cases (e : K →+* ℂ) : ∃ w : AutomorphicRepresentationsGL.CP K, e = w.1.embedding ∨ e = conjugate w.1.embedding :=
  ⟨⟨.mk e, IsTotallyComplex.isComplex _⟩, (InfinitePlace.mk_eq_iff.1 (InfinitePlace.mk_embedding _)).imp Eq.symm Eq.symm⟩

theorem small (hn : 0 < n) {π : AutomorphicRepresentationsGL.Cusp K (Fin n)} (u : π.Unitary) : Small π.parameterAtEmbedding := by
  have a (w : AutomorphicRepresentationsGL.CP K) : π.parameterAtEmbedding w.1.embedding = _ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.embeddingParam_complex π w
  have b (w : AutomorphicRepresentationsGL.CP K) : π.parameterAtEmbedding (conjugate w.1.embedding) = _ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.embeddingParam_conj_complex π w
  have l (w) := (RankinSelbergTheory.Main.ms K n π hn u).2 w _ ((LocalHarmonicAnalysis.parC_jC_iff_eq _ _ _).2 rfl)
  constructor <;> intro e <;> obtain ⟨w, rfl | rfl⟩ := emb_cases e
  · exact a w ▸ l w
  · rw [b, Multiset.forall_mem_map_iff]; exact l w
  · rw [a, b]
  · simp [a, b]

theorem Small.embeddingParameter_iff_of_complex (s : Small p) (h : ∀ w hw P, ArtinGalois.Aut.HasComplexLocalParameter w hw φ P ↔ P = p w.embedding) (e P) : HasEmbeddingParameter e φ P ↔ P = p e := by
  simp only [HasEmbeddingParameter, h]
  refine ⟨fun k => ?_, fun k w _ => by simp +contextual [k, s.conj]⟩
  obtain ⟨w, rfl | rfl⟩ := emb_cases e
  · exact (k w w.2).1 rfl
  · simp [s.conj, ← (k w w.2).2 rfl]

theorem embeddingParameter_iff (hn : 0 < n) {π : AutomorphicRepresentationsGL.Cusp K (Fin n)} (u : π.Unitary) (ne : φ ≠ 0) (s : ∀ᶠ v in cofinite, RamanujanSelberg.Sat v φ (RamanujanSelberg.satR π v)) (e P) :
    HasEmbeddingParameter e φ P ↔ P = π.parameterAtEmbedding e := (small hn u).embeddingParameter_iff_of_complex (fun w hw P =>
  (complexParameter_iff₂ hn π u ne s ⟨w, hw⟩ P).trans (AutomorphicRepresentationsGL.GaloisRepresentationBasics.embeddingParam_complex π ⟨w, hw⟩).symm.congr_right) e P

theorem embeddingParameter_rank_zero_iff {φ : RamanujanSelberg.G K 0 → ℂ} (c : IsAlmostSphericalCuspForm φ) (e P) : HasEmbeddingParameter e φ P ↔ P = 0 := by
  refine Small.embeddingParameter_iff_of_complex (p := fun _ => 0) ⟨by simp, by simp⟩ (fun w hw P => ⟨fun ⟨_, _, e, _⟩ => e, fun e => ?_⟩) e P
  refine ⟨Fin.elim0, fun i => i.elim0, e, (LinearMap.proj 1).smulRight φ, fun f _ => ⟨Submodule.smul_mem _ _ (cuspForm_mem_formSpace_self c.1 c.2),
    fun k _ => funext fun g => congrArg₂ (f · * φ ·) (Subsingleton.elim _ _) (Subsingleton.elim _ _), fun X g => ?_⟩,
    fun _ => 1, Submodule.subset_span ⟨?_, ?_, by simp⟩, by simpa using c.1.ne⟩
  · simpa [AutomorphicRepresentationsGL.lieDerivativeAlong, Subsingleton.elim (AutomorphicRepresentationsGL.matrixExpGL X _) 1] using hasDerivAt_const (0 : ℝ) (f 1 * φ g)
  · exact ⟨fun _ => 1, contDiffOn_const, fun _ => rfl⟩
  · exact inferInstanceAs (FiniteDimensional ℂ _)

theorem infinitesimalChar_iff_of_isobaric (hL : ArtinGalois.CuspidalCohomologyInputs.L1b) (c : IsAlmostSphericalCuspForm φ) {S : RamanujanSelberg.RealIsobaricSum K} (u : S.Unitary) (h : ∀ᶠ v in cofinite, ∃ a, RamanujanSelberg.Sat v φ a ∧ S.HasIsobaricSatakeParameters v a)
    (sm : Small p) (inf : ∀ e, S.HasIsobaricInfinitesimalCharacter e (AutomorphicRepresentationsGL.pz (p e))) (e P) : HasEmbeddingParameter e φ P ↔ P = p e := by
  have rk : ∑ i, (S.f i).n = n := by
    obtain ⟨v, _, a, b, hb, rfl⟩ := h.exists
    simpa [(hb _).1] using a.1
  obtain rfl | hn := n.eq_zero_or_pos
  · have : IsEmpty (Fin S.r) := ⟨fun i => (S.f i).pos.ne' (Finset.sum_eq_zero_iff.1 rk i (Finset.mem_univ i))⟩
    rw [embeddingParameter_rank_zero_iff c, Multiset.map_eq_zero.1 ((inf e).choose_spec.2.trans (Finset.sum_of_isEmpty _))]
  have : Subsingleton (Fin S.r) := Fin.subsingleton_iff_le_one.2 (not_lt.1 fun r => hL K ⟨n, hn, φ, c.1⟩ S c.2
    (fun j => h.mono fun _ ⟨_, _, b, hb, _⟩ => ⟨_, hb j⟩) r (h.mono fun _ ⟨_, a, b⟩ _ k => sat_unique c.1.ne a k ▸ b))
  obtain ⟨i, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (rk.trans_ne hn.ne')
  rw [Fintype.sum_subsingleton _ i] at rk
  replace inf (e) : RamanujanSelberg.HasInfinitesimalCharacter e (S.f i).φ (AutomorphicRepresentationsGL.pz (p e)) := by
    obtain ⟨b, hb, k⟩ := inf e
    simpa [k, Fintype.sum_subsingleton _ i, u i] using hb i
  obtain ⟨π, uπ, l⟩ := RamanujanSelberg.down K (S.f i)
  subst rk
  rw [embeddingParameter_iff hn uπ c.1.ne, (small hn uπ).ext sm fun e => (AutomorphicRepresentationsGL.GaloisRepresentationBasics.inf_eq π e).symm.trans (l.2 e _ (inf e))]
  filter_upwards [h] with v ⟨_, a, b, hb, k⟩
  simpa [k, Fintype.sum_subsingleton _ i, u i, ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds _ _ _ π v l).1 _ (hb i)).2] using a

theorem exists_form (hn : 0 < n) (c : IsAlmostSphericalCuspForm φ) : ∃ (f : RamanujanSelberg.Form K) (b : RamanujanSelberg.Pl K → _) (p : _), Small p ∧ (∀ e P, HasEmbeddingParameter e φ P ↔ P = p e) ∧
    (∀ e, RamanujanSelberg.HasInfinitesimalCharacter e f.φ (AutomorphicRepresentationsGL.pz (p e))) ∧ ∀ᶠ v in cofinite, RamanujanSelberg.Sat v φ (b v) ∧ RamanujanSelberg.Sat v f.φ (b v) := by
  obtain ⟨π, u, l⟩ := RamanujanSelberg.down K ⟨n, hn, φ, c.1⟩
  obtain ⟨f, -, s, i⟩ := RamanujanSelberg.up K ⟨⟨n, π⟩, hn, u⟩
  have : ∀ᶠ v in cofinite, RamanujanSelberg.Sat v φ (RamanujanSelberg.satR π v) ∧ RamanujanSelberg.Sat v f.φ (RamanujanSelberg.satR π v) := c.2.mono fun v ⟨a, h⟩ =>
    have k := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds _ _ _ π v l).1 _ h
    ⟨k.2 ▸ h, s v k.1⟩
  exact ⟨f, _, _, small hn u, embeddingParameter_iff hn u c.1.ne (this.mono fun _ => And.left), fun e => AutomorphicRepresentationsGL.GaloisRepresentationBasics.inf_eq π e ▸ i e, this⟩

end Arch
open Arch

theorem baseChangeAtInfinityOfMultOne_holds : BaseChangeAtInfinityOfMultOne := by
  intro _ _ hL K K' _ _ _ h l σ η hl hc _ _ _ n
  let _ := alg h
  have : IsTotallyComplex K' := isTotallyComplex_of_algebra K K'
  obtain ⟨ai, bc⟩ := (CyclicBaseChange.baseChangeC K K').1 (isTower h hl hc)
  refine ⟨fun φ φ' ⟨c, c', s, s', b⟩ e P => ?_, fun m φ' φ c' c a e P hP => ?_⟩
  · obtain rfl | hn := n.eq_zero_or_pos
    · rw [embeddingParameter_rank_zero_iff ⟨c, s⟩, embeddingParameter_rank_zero_iff ⟨c', s'⟩]
    obtain ⟨f, _, p, sm, par, inf, sat⟩ := exists_form hn ⟨c, s⟩
    obtain ⟨S, -, u, hs, hi⟩ := bc f
    rw [par, infinitesimalChar_iff_of_isobaric (p := fun e => p (e.comp (algebraMap K K'))) hL ⟨c', s'⟩ u ?_ ⟨fun _ => sm.lt _, fun e => sm.conj (e.comp _)⟩ fun e => hi e _ (inf _)]
    · rfl
    filter_upwards [b, ev_under h sat] with w b s using ⟨_, b _ _ _ (ovDeg_under h w) s.1, hs w _ s.2⟩
  have up {R : RamanujanSelberg.Pl K' → Prop} (r : ∀ᶠ w in cofinite, R w) : ∀ᶠ v : RamanujanSelberg.Pl K in cofinite, ∀ w : RamanujanSelberg.Pl K', w.under (𝓞 K) = v → R w :=
    ((eventually_cofinite.1 r).image (·.under (𝓞 K))).eventually_cofinite_notMem.mono fun v n w e => by_contra fun k => n ⟨w, k, e⟩
  have key {b : RamanujanSelberg.Pl K' → _} (s : ∀ᶠ w in cofinite, RamanujanSelberg.Sat w φ' (b w)) : ∀ᶠ v in cofinite,
      RamanujanSelberg.Sat v φ (∑ᶠ w ∈ {w : RamanujanSelberg.Pl K' | w.under (𝓞 K) = v}, (b w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 K)))) := by
    filter_upwards [a, up s, c.2] with v a s ⟨x, hx⟩
    have ov (w : RamanujanSelberg.Pl K') : PlaceLiesAbove w v ↔ w.under (𝓞 K) = v := ⟨fun o => IsDedekindDomain.HeightOneSpectrum.ext (under_of_liesOver h o), (· ▸ liesOver_under₄ h w)⟩
    simp only [ov] at a
    exact a b (·.asIdeal.inertiaDeg (𝓞 K)) x (fun w e => ⟨e ▸ ovDeg_under h w, s w e⟩) hx ▸ hx
  obtain rfl | hm := m.eq_zero_or_pos
  · obtain ⟨v, s⟩ := (key (.of_forall fun w => sat_zero w φ')).exists
    obtain rfl : 0 = n := by simpa using s.1
    exact (embeddingParameter_rank_zero_iff c _ _).2 (Finset.sum_eq_zero fun e' k => (embeddingParameter_rank_zero_iff c' _ _).1 (hP e' (Finset.mem_filter.1 k).2))
  obtain ⟨f, b, p, sm, par, inf, sat⟩ := exists_form hm c'
  obtain ⟨S, -, u, hs, hi⟩ := ai f
  have ms {β : Type} (g : ℤ × ℂ → β) (s : Finset _) : (∑ e ∈ s, p e).map g = ∑ e ∈ s, (p e).map g := map_sum (Multiset.mapAddMonoidHom g) _ _
  refine (infinitesimalChar_iff_of_isobaric (p := fun e => ∑ e' with e'.comp (algebraMap K K') = e, p e') hL c u ?_
    ⟨fun e x k => (Multiset.mem_sum.1 k).elim fun e' k => sm.lt e' x k.2, fun e => ?_⟩ (fun e => ?_) _ _).2
    (Finset.sum_congr rfl fun e' k => (par _ _).1 (hP e' (Finset.mem_filter.1 k).2))
  · have d : ∀ᶠ w : RamanujanSelberg.Pl K' in cofinite, w.asIdeal.ramificationIdx (𝓞 K) = 1 :=
      (Ideal.finite_factors (differentIdeal_ne_bot (A := 𝓞 K) (B := 𝓞 K'))).eventually_cofinite_notMem.mono fun w n =>
        have : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := not_dvd_differentIdeal_iff.1 n
        Ideal.ramificationIdx_eq_one ..
    filter_upwards [key (sat.mono fun _ => And.left), up sat, up d] with v k s d using ⟨_, k, hs v b fun w e => ⟨d w e, (s w e).2⟩⟩
  · rw [ms]
    exact (Finset.sum_bijective conjugate (involutive_conjugate _).bijective (fun e' => by simp [conjugate_comp]) fun e _ => (sm.conj e).symm).symm
  · rw [AutomorphicRepresentationsGL.pz, ms]; exact hi e _ fun e _ => inf e

end ArtinSoluble.X.D9
