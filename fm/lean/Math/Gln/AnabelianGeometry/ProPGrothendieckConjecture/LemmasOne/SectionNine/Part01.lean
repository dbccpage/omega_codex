import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part06.Part13
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part06.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Determinant

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas.L
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf ProPGrothendieck.CurveTowers.L
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Cor)
open scoped Classical
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {a : κ} {ε : ℤˣ} {k₀ k : FinitePadicSubfield l}
  {τ : Au l → ConstantPreservingAut₃ Ω F} {T : PicardTorsionBasis l Ω F} {Λ : AbsoluteGenusZero.N.Lw b a ε k} (c : AbsoluteGenusZero.N.Lc τ T Λ M) {O O' : Set (Fin M.n)}
def Lp (O : Set (Fin M.n)) : Submodule (RationalSubfieldOfPadics l) (c.U →ₗ[ℚ_[l]] Λ.E.toSv.Z) := .span _ {x | ∃ i ∈ O, ∃ u J, IsInducedByPoint c.X Λ.E i u J ∧ x = J ∘ₗ c.ι}
theorem lp_st {U E : Type} [AddCommGroup U] [Module ℚ_[l] U] [AddCommGroup E] [Module ℚ_[l] E] {s : Set (U →ₗ[ℚ_[l]] E)} {j} (m : j ∈ Submodule.span (RationalSubfieldOfPadics l) s) :
    (∀ A : End ℚ_[l] E, (∀ x ∈ s, A ∘ₗ x ∈ s) → A ∘ₗ j ∈ Submodule.span (RationalSubfieldOfPadics l) s) ∧ ∀ g : End ℚ_[l] U, (∀ x ∈ s, x ∘ₗ g ∈ s) → j ∘ₗ g ∈ Submodule.span (RationalSubfieldOfPadics l) s :=
  ⟨fun A h => (Submodule.span_le (p := (Submodule.span _ s).comap ((LinearMap.llcomp ℚ_[l] _ _ _ A).restrictScalars _))).2 (fun x o => Submodule.subset_span (h x o)) m,
    fun g h => (Submodule.span_le (p := (Submodule.span _ s).comap ((LinearMap.lcomp ℚ_[l] E g).restrictScalars _))).2 (fun x o => Submodule.subset_span (h x o)) m⟩
theorem lp_mono (h : O ⊆ O') : Lp c O ≤ Lp c O' := Submodule.span_mono fun _ ⟨x, m, v⟩ => ⟨x, h m, v⟩
theorem lp_q (q) {i u J} (hJ : IsInducedByPoint c.X Λ.E i u J) : ∃ w, IsInducedByPoint c.X Λ.E i w (Λ.Y.I q ∘ₗ J) := by
  obtain ⟨U⟩ := hY0 l Λ.f c.r k Λ.ρ Λ.R Ω κ F Λ.B Λ.P b a ε Λ.E Λ.Y M τ c.S c.X
  have hXt := U.xt.1 i
  obtain ⟨u', m, e⟩ := (hT1 l κ (M.Fb i) Λ.B (U.L i) hXt a ε Λ.E.ok.2.1 (U.up i u) (rt_range_im _ _ u)).2 (Λ.Y.I' q) (by fin_cases q; exacts [Λ.Y.tt.2.1.1, Λ.Y.tt.2.1.2.1])
  obtain ⟨w, hw⟩ := exists_im_eq_of_rt_range (algebraMap (M.Fb i) (U.L i)) (algebraMap (M.Fb i) (U.L i)).injective (hXt.2.2.2.2.2.2.2.2 a) u' m
  obtain rfl : U.up i w = u' := hw
  obtain ⟨Jw, o, -⟩ := existsUnique_Uc hG3 hY0 hU0 c.X Λ.E i w
  exact ⟨w, reading_eq_comp_of_points_differ hU0 hW1 hN1 U hJ o _ _ (Λ.Y.tt.2.2 q) e ▸ o⟩
theorem lp_s (s : ConstantPreservingAut₃ Ω F) (hs : OnK s 1) (ht : s.σ M.t = M.t) (g : End ℚ_[l] c.U) (hg : ∀ v, (g v).1 = ms T s v) {i u J} (hJ : IsInducedByPoint c.X Λ.E i u J) :
    ∃ i', (∀ z, s.σ z ∈ M.V i ↔ z ∈ M.V i') ∧ ∃ u J', IsInducedByPoint c.X Λ.E i' u J' ∧ (J ∘ₗ c.ι) ∘ₗ g = J' ∘ₗ c.ι := by
  have he : PreservesIntegralConstants b M.t s.σ := preservesIntegralConstants_of_OnK_of_Iso (σ := 1) hs (fun _ => rfl) (Wm_one_zero k).1 ht
  have hκ : ∀ c c' : b.O, s.σ (algebraMap Ω F c.1) = algebraMap Ω F c'.1 → b.r c = b.r c' := fun x y e => congrArg _ (Subtype.ext ((algebraMap Ω F).injective ((hs _).symm.trans e)))
  obtain ⟨s', hIn, h⟩ := isInducedByPoint_transport_comp_comm hU5 hG3 hY0 hU0 hE2 Λ.E Λ.Y c.X s 1 1 1 hs (fun _ => rfl) (Wm_one_zero k) ht (Lf_one₂ hN1 Λ.E) he hκ
  obtain ⟨J', o, -⟩ := existsUnique_Uc hG3 hY0 hU0 c.X Λ.E _ (ComponentPointTransport M a s he hκ ⟨i, u⟩).2
  obtain ⟨g', e1, e2⟩ := q3_res c _ s' hIn
  obtain rfl : g = g' := LinearMap.ext fun v => Subtype.ext ((hg v).trans (e1 v).symm)
  exact ⟨_, fun z => by rw [sourceComponent_spec M s.σ he i, RingEquiv.symm_apply_apply]; rfl, _, J', o, by rw [LinearMap.comp_assoc, e2, ← LinearMap.comp_assoc, ← h ⟨i, u⟩ J J' hJ o]; rfl⟩
theorem lp_sum {j} (h : j ∈ Lp c O) : ∃ N ≠ (0 : ℤ), ∃ (u : ∀ i, PtL a (M.Fb i)) (J : Fin M.n → CoverHom Λ.E c.S), (∀ i, IsInducedByPoint c.X Λ.E i (u i) (J i) ∧ (i ∉ O → J i = 0)) ∧ N • j = (∑ i, J i) ∘ₗ c.ι := by
  have z := Uc_zero_zero hG3 hY0 hU0 hE2 c.X Λ.E
  let A : AddSubgroup (c.U →ₗ[ℚ_[l]] Λ.E.toSv.Z) :=
    { carrier := {j | ∃ (u : ∀ i, PtL a (M.Fb i)) (J : Fin M.n → CoverHom Λ.E c.S), (∀ i, IsInducedByPoint c.X Λ.E i (u i) (J i) ∧ (i ∉ O → J i = 0)) ∧ j = (∑ i, J i) ∘ₗ c.ι}
      zero_mem' := ⟨0, 0, fun i => ⟨z i, fun _ => rfl⟩, by simp⟩
      add_mem' := by
        rintro _ _ ⟨u, J, o, rfl⟩ ⟨u', J', o', rfl⟩
        exact ⟨u + u', J + J', fun i => ⟨Uc_add₂ hG3 hY0 hU0 hE2 c.X Λ.E i (o i).1 (o' i).1, fun n => by simp [(o i).2 n, (o' i).2 n]⟩, by simp [Finset.sum_add_distrib, LinearMap.add_comp]⟩
      neg_mem' := by
        rintro _ ⟨u, J, o, rfl⟩
        exact ⟨-u, -J, fun i => ⟨Uc_neg hG3 hY0 hU0 hE2 c.X Λ.E i (o i).1, fun n => by simp [(o i).2 n]⟩, by simp⟩ }
  refine (q3_sat A j).1 (Submodule.span_mono ?_ h)
  rintro _ ⟨i, m, u, J, o, rfl⟩
  refine ⟨Pi.single i u, Pi.single i J, fun j => ?_, by rw [Fintype.sum_pi_single']⟩
  obtain rfl | n := eq_or_ne j i
  · rw [Pi.single_eq_same, Pi.single_eq_same]; exact ⟨o, (absurd m ·)⟩
  rw [Pi.single_eq_of_ne n, Pi.single_eq_of_ne n]; exact ⟨z j, fun _ => rfl⟩
set_option maxHeartbeats 1000000 in
theorem sectionNine_lemma15 (h : Disjoint O O') : Disjoint (Lp c O) (Lp c O') := Submodule.disjoint_def.2 fun j m m' => by
  have key : ∀ (U V W : Type) [AddCommGroup U] [Module ℚ_[l] U] [AddCommGroup V] [Module ℚ_[l] V] [AddCommGroup W] [Module ℚ_[l] W] (r : ℕ) (N N' : ℤ) (j : U →ₗ[ℚ_[l]] W) (J J' : Fin r → V →ₗ[ℚ_[l]] W) (g : U →ₗ[ℚ_[l]] V), N ≠ 0 → N' ≠ 0 → N • j = (∑ i, J i) ∘ₗ g → N' • j = (∑ i, J' i) ∘ₗ g → (∀ i, J i = 0 ∨ J' i = 0) → ((∑ i, (N' • J i + -N • J' i)) ∘ₗ g = 0 → ∀ i, N' • J i + -N • J' i = 0) → j = 0 := by
    intro U V W _ _ _ _ _ _ r N N' j J J' g n n' e e' d H
    have s := H (by
      refine LinearMap.ext fun v => ?_
      have a := LinearMap.congr_fun e v
      have b := LinearMap.congr_fun e' v
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.zero_apply, Finset.sum_add_distrib, ← Finset.smul_sum] at a b ⊢
      rw [← a, ← b, smul_comm, neg_smul, add_neg_cancel])
    have z (i) : N' • J i = 0 := (d i).elim (fun t => by rw [t, smul_zero]) fun t => by
      have := s i
      rwa [t, smul_zero, add_zero] at this
    exact linearMap_eq_of_zsmul_eq (mul_ne_zero n' n) (LinearMap.ext fun v => by
      have a := LinearMap.congr_fun e v
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_zero] at a ⊢
      rw [mul_smul, a, Finset.smul_sum]; exact Finset.sum_eq_zero fun i _ => LinearMap.congr_fun (z i) _)
  refine Exists.elim (lp_sum c m) fun N n => Exists.elim n.2 fun u p => Exists.elim p fun J q => ?_
  refine Exists.elim (lp_sum c m') fun N' n' => Exists.elim n'.2 fun u' p' => Exists.elim p' fun J' q' => ?_
  have w (i) := Uc_add₂ hG3 hY0 hU0 hE2 c.X Λ.E i (Uc_zsmul hG3 hY0 hU0 hE2 c.X Λ.E i (q.1 i).1 N') (Uc_zsmul hG3 hY0 hU0 hE2 c.X Λ.E i (q'.1 i).1 (-N))
  have z := nz_holds l Ω κ F b a ε k τ T Λ.E.ok.1 Λ.E.ok.2.1 c.X.pl.1.1 k Λ M c _ _ w
  have d (i) := (em (i ∈ O)).symm.imp (q.1 i).2 fun t => (q'.1 i).2 (Set.disjoint_left.1 h t)
  have s (H) (i) := Exists.elim (not_not.1 (z H i)) fun x y => Uc_unique hG3 hY0 hU0 c.X Λ.E i (w i) ((congrArg (fun t => IsInducedByPoint c.X Λ.E i t 0) y).mp (Uc_ct_zero hG3 hY0 hU0 hE2 c.X Λ.E i x))
  exact @key c.U c.S.Z Λ.E.toSv.Z _ _ _ c.S.md _ Λ.E.toSv.md M.n N N' j J J' c.ι n.1 n'.1 q.2 q'.2 d s
set_option maxHeartbeats 1000000 in
theorem lp_j {C z x w i} (hI : Λ.IsCompatibleCyclotomicDatum k₀ C) (hD : IsCommutingOrderPrimeAut τ M.t k z) (hT : IsOnePartOverDisc b z x w (M.V i)) (m : i ∈ O) : CyclicPlaceCondition b (Lp c O) M.t C z (M.V i) := by
  have xm : x ∈ M.V i := (ValuationSubring.valuation_le_one_iff _ _).1 (by simpa using (hT.1.2 0 (zero_mem _)).le)
  obtain ⟨tw, eq⟩ := reduction_transcendental_artinSchreier M i hT.1 hT.2.1 hT.2.2.1
  obtain ⟨L, _, _, x₀, w₀, e₀, h, p₀⟩ := exists_artinSchreier_model_field M Λ.E.ok.1 i tw eq
  obtain ⟨s₀, u, sx, sw, nu, cu⟩ := as_holds l κ L a ε x₀ w₀ Λ.E.ok.2.1 ((hM0 l Ω F).2 κ b).2.1 h
  refine ⟨componentAddHom x w x₀ w₀ c.X Λ.E i u ∘ₗ c.ι, Submodule.subset_span ⟨i, m, _, _, modelPointPartHom_spec x w x₀ w₀ c.X Λ.E u i, rfl⟩, fun h0 => ?_, fun v hv => ?_, fun σ hσ s o st iu v v' hv => ?_⟩
  · refine nz_holds l Ω κ F b a ε k τ T Λ.E.ok.1 Λ.E.ok.2.1 c.X.pl.1.1 k Λ M c (Pi.single i (modelPointOnPart M a x w x₀ w₀ u i)) (Pi.single i (componentAddHom x w x₀ w₀ c.X Λ.E i u)) (fun j => ?_) ?_ i ?_
    · obtain rfl | n := eq_or_ne j i
      · rw [Pi.single_eq_same, Pi.single_eq_same]
        exact modelPointPartHom_spec x w x₀ w₀ c.X Λ.E u j
      · rw [Pi.single_eq_of_ne n, Pi.single_eq_of_ne n]
        exact Uc_zero_zero hG3 hY0 hU0 hE2 c.X Λ.E j
    · rw [Fintype.sum_pi_single']
      exact h0
    rw [Pi.single_eq_same]
    unfold modelPointOnPart
    rw [dif_pos ⟨e₀, p₀⟩]
    exact pointMap_nonconstant a _ nu
  · rw [LinearMap.comp_apply]
    exact componentAddHom_apply_eq_zero_of_fixed c h.2.2.2.2.2.1 ⟨e₀, p₀⟩ z hD hT s₀ sx sw u cu v hv
  · rw [LinearMap.comp_apply, LinearMap.comp_apply]
    exact componentAddHom_equivariant c C hI h.2.2.2.2.2.1 ⟨e₀, p₀⟩ xm hT.2.1 u σ hσ s o st iu v v' hv
set_option maxHeartbeats 1000000 in
theorem lp_pt {C} (hI : Λ.IsCompatibleCyclotomicDatum k₀ C) (d : ConstantPreservingAut₃ Ω F) (hd : OnK d 1) (ht : d.σ M.t = M.t) {r : ℕ} (e : Fin r → Fin M.n) (h : ∀ i j (n : ℤ), (∀ z, (d.σ ^ n) z ∈ M.V (e j) ↔ z ∈ M.V (e i)) → i = j) :
    ∃ K : Fin r → Submodule (RationalSubfieldOfPadics l) (c.U →ₗ[ℚ_[l]] Λ.E.toSv.Z), iSupIndep K ∧ ∀ i, K i ≤ c.lat ∧ (∀ j ∈ K i, (∀ q, C.q q ∘ₗ j ∈ K i) ∧ ∀ g : End ℚ_[l] c.U, (∀ v, (g v).1 = ms T d v) → j ∘ₗ g ∈ K i) ∧
      ∀ z x w, IsCommutingOrderPrimeAut τ M.t k z → IsOnePartOverDisc b z x w (M.V (e i)) → CyclicPlaceCondition b (K i) M.t C z (M.V (e i)) := by
  let O (i) : Set (Fin M.n) := {x | ∃ n : ℤ, ∀ z, (d.σ ^ n) z ∈ M.V (e i) ↔ z ∈ M.V x}
  exact ⟨fun i => Lp c (O i), fun i => (sectionNine_lemma15 c (O' := (O i)ᶜ) disjoint_compl_right).mono_right (iSup₂_le fun j n => lp_mono c (O' := (O i)ᶜ) fun x ⟨s, u⟩ ⟨t, w⟩ => n (h j i (t - s) fun z => by rw [zpow_sub, RingAut.mul_apply, w, ← u, ← RingAut.mul_apply, mul_inv_cancel]; rfl)),
    fun i => ⟨Submodule.span_le.2 (by rintro _ ⟨x, -, u, J, o, rfl⟩; exact comp_inclusion_mem_lattice c (AddSubgroup.subset_closure ⟨x, u, o⟩)), fun j m => ⟨fun q => (lp_st m).1 _ (by
      rintro _ ⟨x, y, u, J, o, rfl⟩
      obtain ⟨w, t⟩ := lp_q c q o
      exact ⟨x, y, w, _, t, by rw [hI.2.1, LinearMap.comp_assoc]⟩), fun g hg => (lp_st m).2 g (by
      rintro _ ⟨x, ⟨n, y⟩, u, J, o, rfl⟩
      obtain ⟨x', t, v⟩ := lp_s c d hd ht g hg o
      exact ⟨x', ⟨n + 1, fun z => by rw [zpow_add_one, RingAut.mul_apply, y, t]⟩, v⟩)⟩, fun z x w dk tu => lp_j c (O := O i) hI dk tu ⟨0, by simp⟩⟩⟩
end ProPGrothendieck.ProPGrothendieckLemmas.L
