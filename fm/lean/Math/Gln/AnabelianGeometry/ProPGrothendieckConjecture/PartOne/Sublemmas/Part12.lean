import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Sublemmas.Part13

noncomputable section
namespace ProPGrothendieck.PlaceModelReduction.L.K
open PadicSections PadicSections.G PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels IntermediateField ProPGrothendieck.AbsoluteGenusZero.N.Pf
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf)
open scoped Classical
theorem place_names_disc_of_single_component : ForAllModels fun _ _ _ _ _ _ _ _ _ _ M => ∀ i, ModelIndexCondition M i → (∀ j, j = i) → ∀ W, M.Gd ⟨i, W⟩ := by
  intro l _ Ω κ F _ _ _ _ b M i hGi h1 W0
  obtain ⟨g, hg, hgi⟩ := hGi
  by_contra hw0
  haveI : IsAlgClosed Ω := b.ok.1.1
  haveI : IsAlgClosed κ := b.ok.1.2.1
  have hgnn : 0 ≤ g := genus_nonneg_of_isFunField₂ M.ff.1 hg
  have hM := hM2 l Ω κ F b M
  have hSm := hM.1
  have hfin := (hM3 l Ω κ F b M).1
  obtain ⟨-, huF, -, -, -, hdegF, -⟩ := PadicSections.V.CBaseT_base Ω F M.ff.1
  have hbF := fun i => PadicSections.V.CBaseT_base κ (M.Fb i) (M.rd i).1
  have hfi : ∀ i, ({W : HPlace κ (M.Fb i) | ¬ M.Gd ⟨i, W⟩}).Finite :=
    fun i => hfin.preimage sigma_mk_injective.injOn
  have hinf : ∀ i, {W : HPlace κ (M.Fb i) | M.Gd ⟨i, W⟩}.Infinite := by
    intro i
    haveI : Infinite (HPlace κ (M.Fb i)) := (hbF i).2.2.2.2.1
    have := Set.infinite_univ.diff (hfi i)
    convert this using 1
    ext W; simp
  set Ei : ∀ i, Finset (HPlace κ (M.Fb i)) := fun i => (hfi i).toFinset with hEidef
  have hEi : ∀ i W, W ∈ Ei i ↔ ¬ M.Gd ⟨i, W⟩ := fun i W => by simp [hEidef]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (Ei i).card + 2 * g.toNat + 1 := ⟨_, rfl⟩
  have hS : ∀ i, ∃ S : Finset (HPlace κ (M.Fb i)), ↑S ⊆ {W | M.Gd ⟨i, W⟩} ∧ S.card = N :=
    fun i => (hinf i).exists_subset_card_eq N
  choose S hSg hScard using hS
  have hQ : ∀ i (W : HPlace κ (M.Fb i)), ∃ Q : HPlace Ω F, M.PlaceReducesTo₂ Q ⟨i, W⟩ :=
    fun i W => (hM.2.2 ⟨i, W⟩).1
  choose Q hQ using hQ
  set D : HDiv Ω F := ∑ i, ∑ W ∈ S i, Finsupp.single (Q i W) 1 with hD
  set Db : ∀ i, HDiv κ (M.Fb i) := fun i => ∑ W ∈ S i, Finsupp.single W 1 with hDbdef
  have hDon : M.IsSupportedOverGoodPoints D := by
    intro Q' hQ'
    by_contra hno
    push Not at hno
    apply Finsupp.mem_support_iff.1 hQ'
    rw [hD, Finsupp.finset_sum_apply]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [Finsupp.finset_sum_apply]
    refine Finset.sum_eq_zero (fun W hW => ?_)
    rw [Finsupp.single_apply, if_neg]
    rintro rfl
    exact hno ⟨i, W⟩ (hSg i hW) (hQ i W)
  have hDb : ∀ i W, Db i W = D.sum fun Q' m => if M.PlaceReducesTo₂ Q' ⟨i, W⟩ then m else 0 := by
    intro i W
    rw [hD, finsupp_sum_sum_single_one M S Q _ (fun _ => by simp) (fun _ _ _ => by split_ifs <;> simp)]
    rw [hDbdef]
    beta_reduce
    rw [RiemannRochSpaceDimensionCount.sum_single_apply, Finset.sum_eq_single i]
    · have e : ∀ W' ∈ S i, (if M.PlaceReducesTo₂ (Q i W') ⟨i, W⟩ then (1 : ℤ) else 0) = if W' = W then 1 else 0 := by
        intro W' hW'
        by_cases h : W' = W
        · subst h; rw [if_pos (hQ i W'), if_pos rfl]
        · rw [if_neg h, if_neg]
          intro hov
          apply h
          have := eq_of_over_of_good M hM2 (hSg i hW') (hQ i W') hov
          exact (sigma_mk_injective this).symm
      rw [Finset.sum_congr rfl e, Finset.sum_ite_eq']
    · intro j _ hj
      refine Finset.sum_eq_zero (fun W' hW' => ?_)
      rw [if_neg]
      intro h
      have := eq_of_over_of_good M hM2 (hSg j hW') (hQ j W') h
      exact hj (congrArg Sigma.fst this).symm
    · simp
  have hDb0 : ∀ i W, ¬ M.Gd ⟨i, W⟩ → Db i W = 0 := by
    intro i W hW
    rw [hDbdef]
    beta_reduce
    rw [RiemannRochSpaceDimensionCount.sum_single_apply, if_neg]
    intro hWS
    exact hW (hSg i hWS)
  have hfdD := (hg.1 D).1
  obtain ⟨e, he, hind⟩ := cyclotomicLemma_OB l Ω κ F b M (fun _ => 1) (LSp D) (fun _ => one_ne_zero) hfdD
  simp only [one_smul] at he hind
  have hcore : ∀ s, (fun i => M.red i (e s)) ∈ GluedRiemannRochSpace M Db :=
    fun s => red_mem_gluedRiemannRochSpace M hM2 hCn D hDon Db hDb (e s) (he s).1 (he s).2
  have hgN : IsGenus κ (M.Fb i) ((g.toNat : ℕ) : ℤ) := by rw [Int.toNat_of_nonneg hgnn]; exact hgi
  have hd1 := (hbF i).2.2.2.2.2.1
  have hdegD : D.deg = N := by
    rw [hD, deg_sum_sum_single_eq_sum_card M hdegF S Q, Fintype.sum_eq_single i (fun j hj => absurd (h1 j) hj), hScard]
  have hdegB : (Db i).deg = N := by
    rw [hDbdef]; beta_reduce; rw [RiemannRochSpaceDimensionCount.deg_sum hd1, hScard]
  have hlow := (hg.1 D).2
  have hRR := PadicSections.K.riemann_roch_large_degree κ (M.Fb i) (M.rd i).1 _ hgN (Db i) (by rw [hdegB, hN]; push_cast; omega)
  rw [hdegB, Int.toNat_of_nonneg hgnn] at hRR
  rw [hdegD] at hlow
  haveI := (hgi.1 (Db i)).1
  have hli : LinearIndependent κ fun s => (⟨M.red i (e s), (hcore s).1 i⟩ : LSp (Db i)) := by
    have h2 := hind.map' (LinearMap.proj i) (LinearMap.ker_eq_bot.2 fun f f' hh => funext fun j => by
      have ej := h1 j
      subst ej
      exact hh)
    exact LinearIndependent.of_comp (LSp (Db i)).subtype h2
  have hcard : Fintype.card (Fin (Module.finrank Ω (LSp D))) = Module.finrank κ (LSp (Db i)) := by
    have := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at this ⊢
    omega
  have hspan := hli.span_eq_top_of_card_eq_finrank' hcard
  have hrep : ∀ h ∈ LSp (Db i), ∃ c : Fin (Module.finrank Ω (LSp D)) → κ, ∑ s, c s • M.red i (e s) = h := fun h hh => by
    have h2 : (⟨h, hh⟩ : LSp (Db i)) ∈ Submodule.span κ (Set.range fun s => (⟨M.red i (e s), (hcore s).1 i⟩ : LSp (Db i))) := hspan ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun κ).1 h2
    exact ⟨c, by simpa using congrArg Subtype.val hc⟩
  have hall : ∀ w' : M.SpecialFibrePlace, ∃ W', w' = ⟨i, W'⟩ := fun ⟨j, W'⟩ => by
    have ej := h1 j
    subst ej
    exact ⟨W', rfl⟩
  have hB0 := hDb0 i W0 hw0
  have hsing : ∀ w', M.SameChartValues ⟨i, W0⟩ w' → w' = ⟨i, W0⟩ := by
    have hg' : ∀ j, IsGenus κ (M.Fb j) g := fun j => by
      have ej := h1 j
      subst ej
      exact hgi
    haveI : Fintype {w : M.SpecialFibrePlace | ¬ M.Gd w} := hfin.fintype
    haveI : Fintype (Quotient (BadPlaceSetoid₂ M hSm)) := Fintype.ofFinite _
    obtain ⟨hfinR, hdim⟩ := finrank_gluedRiemannRochSpace_le M Db hfin hSm hDb0 Ei hEi (fun j => ((hg' j).1 _).1) (fun j => ((hg' j).1 _).1)
    have hliR : LinearIndependent κ (fun s => (⟨_, hcore s⟩ : GluedRiemannRochSpace M Db)) :=
      LinearIndependent.of_comp (GluedRiemannRochSpace M Db).subtype hind
    have hlD : Module.finrank Ω (LSp D) ≤ Module.finrank κ (GluedRiemannRochSpace M Db) := by
      simpa using hliR.fintype_card_le_finrank
    have hdegE : (Db i - ∑ W ∈ Ei i, Finsupp.single W 1).deg = (N : ℤ) - (Ei i).card := by
      rw [divisor_deg_sub₄, hdegB, RiemannRochSpaceDimensionCount.deg_sum hd1]
    have hRE := PadicSections.K.riemann_roch_large_degree κ (M.Fb i) (M.rd i).1 _ hgN (Db i - ∑ W ∈ Ei i, Finsupp.single W 1) (by
      rw [hdegE, hN]; push_cast; omega)
    rw [hdegE, Int.toNat_of_nonneg hgnn] at hRE
    rw [Fintype.sum_eq_single i (fun j hj => absurd (h1 j) hj), Nat.card_eq_fintype_card] at hdim
    let φ : {W // W ∈ Ei i} → Quotient (BadPlaceSetoid₂ M hSm) := fun W => Quotient.mk _ ⟨⟨i, W.1⟩, (hEi i W.1).1 W.2⟩
    have hsur : Function.Surjective φ := fun q => by
      obtain ⟨⟨w, hw⟩, rfl⟩ := Quotient.exists_rep q
      obtain ⟨W, rfl⟩ := hall w
      exact ⟨⟨W, (hEi i W).2 hw⟩, rfl⟩
    have hc1 := Fintype.card_le_of_surjective φ hsur
    rw [Fintype.card_coe] at hc1
    have hbij := (Fintype.bijective_iff_surjective_and_card φ).2 ⟨hsur, by rw [Fintype.card_coe]; omega⟩
    intro w' hs
    obtain ⟨W', rfl⟩ := hall w'
    have hW' := not_good_of_equiv_of_not_good M hSm hw0 hs
    have h7 := hbij.1 (a₁ := ⟨W0, (hEi i W0).2 hw0⟩) (a₂ := ⟨W', (hEi i W').2 hW'⟩) (Quotient.sound hs)
    have h8 : W0 = W' := congrArg Subtype.val h7
    rw [h8]
  obtain ⟨h, hm, hn⟩ := d2_step (M.rd i).1 hgN (Db i - Finsupp.single W0 2) W0 (by
    rw [divisor_deg_sub₄, divisor_deg_single₃, hd1, hdegB, hN]; push_cast; omega)
  obtain ⟨t, ht, h2, h3⟩ := d2_out hm hn
  rw [Finsupp.sub_apply, hB0, Finsupp.single_eq_same] at h2 h3
  have hu : IsUnif W0 h := d2_unif ht (by norm_num at h2 ⊢; exact h2) (by norm_num at h3 ⊢; exact h3)
  have hL : h ∈ LSp (Db i) := d2_mono 1 (by
    rwa [sub_add, ← Finsupp.single_sub, show (2 : ℤ) - 1 = ((1 : ℕ) : ℤ) by norm_num] at hm)
  obtain ⟨c, hc⟩ := hrep h hL
  choose c' hc' using fun s => b.ok.2.1 (c s)
  obtain ⟨x, hx⟩ : ∃ x : F, x = ∑ s, algebraMap Ω F (c' s).1 * e s := ⟨_, rfl⟩
  have xL : x ∈ LSp D := hx ▸ Submodule.sum_mem _ fun s _ => by
    rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ (he s).1
  have cV : ∀ j s, algebraMap Ω F (c' s).1 ∈ M.V j := fun j s => (((M.ff.2.2.2 (M.V j)).2 ⟨j, rfl⟩).1 _).2 (c' s).2
  have xV : ∀ j, x ∈ M.V j := fun j => hx ▸ sum_mem fun s _ => mul_mem (cV j s) ((he s).2 j)
  have xr : M.red i x = h := by
    rw [← hc, reduction_eq_residueMap M i (xV i)]
    have h4 : (⟨x, xV i⟩ : M.V i) = ∑ s, ⟨algebraMap Ω F (c' s).1, cV i s⟩ * ⟨e s, (he s).2 i⟩ := Subtype.ext (by
      rw [AddSubmonoidClass.coe_finset_sum]; exact hx)
    rw [h4, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, (M.rd i).2.2.2 (c' s) _, hc' s, Algebra.smul_def, reduction_eq_residueMap M i ((he s).2 i)]
  obtain ⟨s, sI, sxI, sv⟩ := (cyclotomicLemma_allLayersGenusZero l Ω κ F b M ⟨i, W0⟩).1 x (fun Q' hQ' => by
    obtain ⟨tq, htq⟩ := huF Q'
    have h5 := mem_riemannRochSpace_iff_inL₃.1 xL Q' tq htq
    rw [divisor_apply_eq_zero_of_over_bad M hM2 hDon hw0 hQ', neg_zero, zpow_zero] at h5
    exact (Q'.1.valuation_le_one_iff _).1 h5) (fun w' _ => xV w'.1)
  have hch : M.ch ⟨i, W0⟩ = M.t ∨ M.ch ⟨i, W0⟩ = M.t⁻¹ := by unfold GaussModel.ch; split_ifs <;> simp
  have sV : s ∈ M.V i := (((hM1 l Ω κ F b M _ hch).1 s).1 sI).1 i
  have e1 : W0.1.valuation (M.red i s) = 1 := by
    have h6 := W0.1.valuation.map_one_add_of_lt (show W0.1.valuation (M.red i s - algebraMap κ (M.Fb i) 1) < 1 from sv)
    rwa [map_one, add_sub_cancel] at h6
  refine hw0 ⟨hsing, s * x, sxI, ?_⟩
  show IsUnif W0 (M.red i (s * x))
  rw [LtL_red_mul M sV (xV i), xr]
  exact ⟨by rw [map_mul, e1, one_mul]; exact hu.1, fun a ha => by rw [map_mul, e1, one_mul]; exact hu.2 a ha⟩
theorem d2_holds : ProPGrothendieck.PlaceModelReduction.L.K.D2 := by
  intro l _ Ω κ F _ _ _ _ b M i hGi h1 u hu z hz
  have gd := place_names_disc_of_single_component l Ω κ F b M i hGi h1
  obtain ⟨m, hm⟩ := (hM3 l Ω κ F b M).2
  obtain ⟨a, aI, ha⟩ := hm u hu (fun j => if hj : j = i then hj ▸ z else 0) (fun w hw => by
    obtain ⟨W, rfl⟩ : ∃ W, w = ⟨i, W⟩ := by
      obtain ⟨j, W⟩ := w
      have ej := h1 j
      subst ej
      exact ⟨W, rfl⟩
    show (if hj : i = i then hj ▸ z else 0) ∈ W.1 ∧ _
    exact ⟨by rw [dif_pos rfl]; exact hz W hw, fun n => absurd (gd W) n⟩)
  exact ⟨a, aI, by rw [ha i, dif_pos rfl]⟩
end ProPGrothendieck.PlaceModelReduction.L.K
