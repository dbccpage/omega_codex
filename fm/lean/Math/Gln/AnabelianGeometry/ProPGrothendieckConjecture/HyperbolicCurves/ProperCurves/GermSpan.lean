import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.KoszulCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Forms.FourIndependentForms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.GrowthBounds.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.OpenSubgroupRestriction.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ZerosLemma.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Rows.SeriesValues

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Matrix Pointwise
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (S : NodalCurveWithGroup p Y.Q Y.g) {O : Subgroup Y.Q} {h : ℕ} {x : Ix h → Y.Q}
include S in
theorem germ_eq_zero_at_trivial_character (wa : ProperRingLawsAndGerms) (vn : ProperSmallGrowthVanishing) (cn : AnalyticAlgebraDomainProperties) (fr : Y.IsSurfaceSystemOf O x) (ch : SubgroupLayerCondition O) {l : Y.Q → ℂ_[p]} (hb : IsBoundedHom O l) (fe : HasMinimalKernel O l) {θ : ℝ} (hθ : θ < 1)
    {ρ : CharacterSpace₂ p O → ℂ_[p]} (w : IsAnalyticAlongLineWithGrowth l θ ρ) {R R' : CharacterSpace₂ p O → Prop} (t : HoldsOffThinTorsionSet R) (t' : HoldsOffThinTorsionSet R') (H : ∀ ζ, Tr ζ → R ζ → R' ζ → ρ ζ = 0) (ζ : CharacterSpace₂ p O) (e : ∀ u ∈ O, ζ.1 u = 1) {g} (hg : IsGermAt l ζ ρ g) : g = 0 := by
  obtain ⟨δ₁, d1, d2, d3⟩ := t
  obtain ⟨δ₂, e1, e2, e3⟩ := t'
  have := (cn p Y S O h x fr ch).1
  have dl := mul_mem d1 e1
  have d0 : δ₁ * δ₂ ≠ 0 := fun c => by
    rcases mul_eq_zero.1 (show (⟨δ₁, d1⟩ * ⟨δ₂, e1⟩ : AnalyticFunctionAlgebra₂ p O) = 0 from Subtype.ext c) with h | h
    · exact d2 (congrArg Subtype.val h)
    · exact e2 (congrArg Subtype.val h)
  have k : ∀ ξ, Tr ξ → (δ₁ * δ₂) ξ ≠ 0 → ρ ξ = 0 := fun ξ t c => H ξ t (d3 ξ t (left_ne_zero_of_mul c)) (e3 ξ t (right_ne_zero_of_mul c))
  generalize δ₁ * δ₂ = δ at *
  obtain ⟨a, b⟩ := (wa p Y S O h x fr ch).2 l hb
  have tr : Tr ζ := ⟨0, fun u hu => by simp [e u hu]⟩
  have w' : IsAnalyticAlongLineWithGrowth l (0 + θ) (δ * ρ) := ((b 0 δ (a δ dl)).1 θ ρ w).1
  have z := vn p Y S O h x fr ch l _ _ hb (by rwa [zero_add]) w' fun ξ t => by
    by_cases c : δ ξ = 0
    · simp [c]
    · simp [k ξ t c]
  obtain ⟨f, hf, -⟩ := ((b 0 δ (a δ dl)).2.2 ζ tr).1
  have m := ((((b 0 δ (a δ dl)).2.2 ζ tr).2 f hf).2.2 ρ g hg).2
  have p1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
  have o : IsGermAt l ζ (δ * ρ) 0 := ⟨⟨0, fun k => by simp⟩, fun y ψ hy hψ => by
    rw [z 0 y ψ ⟨by simpa using hy.le.trans p1, fun u hu => ?_⟩]
    · simp [sv]
    · have n : ‖y * l u‖ ≤ (p : ℝ)⁻¹ := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hb.2 u hu)).trans hy.le
      have := exp_mul_intCast_eq_zpow ex_holds₂ Y.odd n ((p ^ (0 + 2) : ℕ) : ℤ)
      rw [hψ u hu, e u hu, one_mul, ← zpow_natCast, ← this]
      congr 1
      push_cast
      ring⟩
  have q := (((b _ _ w').2.2 ζ tr).1).unique m o
  exact (mul_eq_zero.1 q).resolve_left fun c => d0 ((cn p Y S O h x fr ch).2.2 l hb fe δ dl ζ tr (c ▸ hf))
theorem hm_comp_generators_eqOn (fr : Y.IsSurfaceSystemOf O x) {l : Y.Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O 1 l) : Set.EqOn (NodalCurveWithGroup.hm O x (l ∘ x)) l O :=
  (((systemsCocyclesSecondHomology_holds p Y O).2 h x fr).2.2.1 _ _ _ _ (Zc_hm_and_hm_comp₂ fr _).1 z rfl).2 (Zc_hm_and_hm_comp₂ fr _).2
theorem exists_openSubgroup_four_le_genus (Y : ClosedProPSurfaceGroup p) : ∃ N : OpenSubgroup Y.Q, ∀ O ≤ N.toSubgroup, ∀ h (x : Ix h → Y.Q), Y.IsSurfaceSystemOf O x → 4 ≤ h := by
  obtain ⟨h, x, fr⟩ := (systemsCocyclesSecondHomology_holds p Y ⊤).1 isOpen_univ
  have h0 : 0 < h := by rw [((systemsCocyclesSecondHomology_holds p Y ⊤).2 h x fr).1]; omega
  have ne : x (.inl ⟨0, h0⟩) ≠ 1 := fun c => by
    obtain ⟨a, b⟩ := Zc_hm_and_hm_comp₂ fr 1
    have := congrFun b (.inl ⟨0, h0⟩)
    rw [Function.comp, c, show NodalCurveWithGroup.hm ⊤ x 1 1 = 0 by simpa using (a.2.2.2 1 trivial 1 trivial).2] at this
    exact zero_ne_one this
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := x (.inl ⟨0, h0⟩))) ne.symm
  refine ⟨N.toOpenSubgroup, fun O le h' x' fr' => ?_⟩
  obtain ⟨e, he⟩ := Y.pro ⟨O, fr'.1⟩
  have e0 : e ≠ 0 := fun c => by
    rw [c, pow_zero, Subgroup.index_eq_one] at he
    exact hN (le (show _ ∈ O from (show O = ⊤ from he) ▸ trivial)) rfl
  have p3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; have := Y.odd; omega
  have := Nat.mul_le_mul (p3.trans ((Nat.le_self_pow e0 p).trans_eq he.symm)) (show 1 ≤ Y.g - 1 by have := Y.sf.1; omega)
  rw [((systemsCocyclesSecondHomology_holds p Y O).2 h' x' fr').1]
  exact Nat.succ_le_succ this
theorem sy_mulVec_eq_sum {R : Type} [CommRing R] (a b : Ix h → R) (M : Matrix (Ix h) (Ix h) R) : sy a (M *ᵥ b) = ∑ k, a k * ∑ j, Sum.elim (fun k => M (.inr k) j) (fun k => -M (.inl k) j) k * b j := by
  rw [Fintype.sum_sum_type, sy, Finset.sum_sub_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib, mul_neg]
  rfl
theorem symplectic_antisymm {R : Type} [CommRing R] (a b : Ix h → R) : sy a b = -sy b a := by
  rw [sy, sy, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
theorem symplectic_eq_zero_on_span {a : Ix h → ℂ_[p]} {T : Set (Ix h → ℂ_[p])} (H : ∀ w ∈ T, sy a w = 0) : ∀ w ∈ Submodule.span ℂ_[p] T, sy a w = 0 := fun w hw => by
  induction hw using Submodule.span_induction with
  | mem w hw => exact H w hw
  | zero => simp [sy]
  | add _ _ _ _ a b => rw [symplecticForm_add_right₂, a, b, add_zero]
  | smul _ _ _ a => rw [symplecticForm_smul_right₂, a, mul_zero]
end
theorem proSigmaSurfaceGroups_of_properLinesWithZeros (hB : ProPGrothendieck.HyperbolicCurves.CharacterDiscOfFreeGroup ∧ ProPGrothendieck.HyperbolicCurves.ProperRingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.ProperSmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.AnalyticAlgebraDomainProperties ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers ∧ ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂) (rj : ProPGrothendieck.HyperbolicCurves.KoszulCocycleRows) (cq : ProPGrothendieck.HyperbolicCurves.KernelValuesFinrank) (dvp : ProPGrothendieck.HyperbolicCurves.DV') (fq : ProPGrothendieck.HyperbolicCurves.ProperLinesWithZeros) : ProPGrothendieck.HyperbolicCurves.RankTwoKernelComparison := by
  classical
  obtain ⟨-, wa, vn, cn, -⟩ := hB
  intro p _ X Y S A tg cs
  have hp := Y.odd
  obtain ⟨N, hN⟩ := exists_openSubgroup_four_le_genus Y
  refine ⟨N, fun O le h x fr ch A₀ rk th l₀ z₀ b₀ => ?_⟩
  have h4 := hN O le h x fr
  obtain ⟨M, dt, d1, ds⟩ := dvp p Y S O h x fr ch X A tg cs
  have z1 : NodalCurveWithGroup.IsCharacterCocyclePair (p := p) O 1 0 := d1_zero O
  let ι : CharacterSpace₂ p O := ⟨fun u => if u ∈ O then 1 else 0, d1_mono le_rfl z1 fun u hu => if_pos hu, fun u hu => if_neg hu⟩
  have e1 : ∀ u ∈ O, ι.1 u = 1 := fun u hu => if_pos hu
  have tr : Tr ι := ⟨0, fun u hu => by simp [e1 u hu]⟩
  have hx : ∀ j, x j ∈ O := fun j => by obtain ⟨-, z, hz, -⟩ := fr; exact hz j ▸ (z j).2
  have C := fun B : Cu X Y.Q => (co_holds p X hp B.t B.B B.J Y.Q B.π B.mp ⟨O, fr.1⟩).2
  have R := fun B : Cu X Y.Q => rj p Y S O h x fr ch X B
  have hm := fun α => Zc_hm_and_hm_comp₂ (p := p) fr α
  have uq : ∀ (B : Cu X Y.Q) l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → B.bz 1 (NodalCurveWithGroup.hm O x (l ∘ x)) = B.bz 1 l := fun B l z => (C B _ _ (hm _).1).1 _ _ (fun _ _ => rfl) (hm_comp_generators_eqOn fr z)
  have lin : ∀ (B : Cu X Y.Q) (u : ℂ_[p]) a b, B.bz 1 (NodalCurveWithGroup.hm O x (u • a + b)) = u • B.bz 1 (NodalCurveWithGroup.hm O x a) + B.bz 1 (NodalCurveWithGroup.hm O x b) := fun B u a b => by
    refine Eq.trans ?_ ((uq B _ (d1_lin u (hm a).1 (hm b).1)).trans ((C B _ _ (hm a).1).2.1 u _ (hm b).1))
    rw [show (u • NodalCurveWithGroup.hm O x a + NodalCurveWithGroup.hm O x b) ∘ x = u • (NodalCurveWithGroup.hm O x a ∘ x) + NodalCurveWithGroup.hm O x b ∘ x from rfl, (hm a).2, (hm b).2]
  choose y hy using fun (B : Cu X Y.Q) V => exists_sy_eq_of_linear (fun α => B.bz 1 (NodalCurveWithGroup.hm O x α) V) fun u a b => congrFun (lin B u a b) V
  have r4 : A.HasRank₂ O 4 := by
    let L : (Ix h → ℂ_[p]) →ₗ[ℂ_[p]] A.P → ℂ_[p] := ⟨⟨fun α V => sy (y A V) α, fun a b => funext fun V => symplecticForm_add_right₂ _ _ _⟩, fun a b => funext fun V => symplecticForm_smul_right₂ _ _ _⟩
    have hL : ∀ α, L α = A.bz 1 (NodalCurveWithGroup.hm O x α) := fun α => funext fun V => hy A V α
    have k : LinearMap.ker L ≤ A.KernelCocycleValues O x ι.1 := fun α a => Submodule.subset_span ⟨_, d1_mono le_rfl (hm α).1 e1, (hm α).2,
      ((C A _ _ (hm α).1).1 _ _ (fun u hu => (e1 u hu).symm) fun _ _ => rfl).symm.trans ((hL α).symm.trans a)⟩
    have k1 := (Submodule.finrank_mono k).trans_eq (cq p Y S O h x fr ch X A tg cs ι tr)
    have k2 := L.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at k2
    obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (show 4 ≤ Module.finrank ℂ_[p] L.range by omega)
    choose α hα using fun i => (v i).2
    refine ⟨fun i => NodalCurveWithGroup.hm O x (α i), fun i => (hm _).1, ?_⟩
    simp only [← hL, hα]
    exact hv.map' L.range.subtype (Submodule.ker_subtype _)
  obtain ⟨v, hv⟩ := exists_character_inversion (p := p) (O := O)
  have Z : ∀ (B : Cu X Y.Q) w, InfinitelyManyParameterValues X B.t B.B (fun V => sy (y B V) w = 0) → B.bz 1 (NodalCurveWithGroup.hm O x w) = 0 := fun B w h =>
    (zeros_lemma_holds p X hp B.t B.B B.mp.rc.1 B.mp.rc.2.1).1 _ ((C B _ _ (hm w).1).2.2.1 rfl) (Set.Infinite.mono (by
      rintro z ⟨V, a, b⟩
      exact ⟨V, (hy B V w).symm.trans a, b⟩) h)
  have zo : ∀ (B : Cu X Y.Q) l V e, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → B.HasZeroOfOrderAtLeast O l V (e + 1) → sy (l ∘ x) (y B V) = 0 := fun B l V e z ⟨ρ, b, sh, H⟩ => by
    have := H V sh.2.1
    rw [sub_self, norm_zero, zero_pow e.succ_ne_zero] at this
    rw [symplectic_antisymm, hy, uq B l z, norm_le_zero_iff.1 (nonpos_of_mul_nonpos_left this (pow_pos (norm_pos_iff.2 sh.1) _)), neg_zero]
  have key : ∀ V W l, IsBoundedHom O l → HasMinimalKernel O l → A₀.HasZeroOfOrderAtLeast O l V 1 → A.HasZeroOfOrderAtLeast O (-l) W 2 → sy (y A W) (y A₀ V) = 0 := fun V W l hb fe a b => by
    have hb' : IsBoundedHom O (-l) := ⟨by simpa using d1_lin (-1) hb.1 z1, fun u hu => by simpa using hb.2 u hu⟩
    obtain ⟨i, hi⟩ : ∃ i, l (x i) ≠ 0 := ⟨.inl ⟨0, by omega⟩, fun c => one_ne_zero ((congrFun (hm 1).2 _).symm.trans (fe _ (hx _) c _ (hm 1).1))⟩
    obtain ⟨w1, w2⟩ := (wa p Y S O h x fr ch).2 l hb
    have w3 := ((wa p Y S O h x fr ch).2 _ hb').2
    let G : ℝ → (CharacterSpace₂ p O → ℂ_[p]) × ℂ_[p]⟦X⟧ → Prop := fun θ z => IsAnalyticAlongLineWithGrowth l θ z.1 ∧ IsGermAt l ι z.1 z.2
    have mu : ∀ θ θ' z z', G θ z → G θ' z' → G (θ + θ') (z * z') := fun θ θ' z z' a b => ⟨((w2 _ _ a.1).1 _ _ b.1).1, ((((w2 _ _ a.1).2.2 ι tr).2 _ a.2).2.2 _ _ b.2).2⟩
    have su : ∀ θ (f : Ix h → _), (∀ j, G θ (f j)) → G θ (∑ j, f j) := fun θ f H =>
      Finset.sum_induction_nonempty _ _ (fun z z' a b => ⟨((w2 _ _ a.1).1 _ _ b.1).2 le_rfl, ((((w2 _ _ a.1).2.2 ι tr).2 _ a.2).2.2 _ _ b.2).1⟩) ⟨i, Finset.mem_univ i⟩ fun j _ => H j
    have u1 := fun j => ((R A₀ i j).2.2.2 l hb).2 V 1 _ one_pos a rfl
    have u2 := fun j => ((R A i j).2.2.2 _ hb').2 W 2 _ two_pos b rfl
    choose f hf using fun j => ((w2 _ _ (u1 j).1).2.2 ι tr).1.exists
    choose g hg using fun j => ((w3 _ _ (u2 j).1).2.2 ι tr).1.exists
    let P : Ix h → Ix h → AnalyticFunctionAlgebra₂ p O := fun k j => Sum.elim (fun k => M (.inr k) j) (fun k => -M (.inl k) j) k
    have pe : ∀ ψ (a b : Ix h → ℂ_[p]), sy a (M.map (·.1 ψ) *ᵥ b) = ∑ k, a k * ∑ j, (P k j).1 ψ * b j := fun ψ a b => by
      rw [sy_mulVec_eq_sum]
      exact Finset.sum_congr rfl fun k _ => by cases k <;> rfl
    choose m hm' using fun k j => ((w2 _ _ (w1 _ (P k j).2)).2.2 ι tr).1.exists
    have u3 : ∀ j, G (1 / ((2 : ℕ) + 1)) ((fun ψ : CharacterSpace₂ p O => A.bz ψ.1 (kc O x i ψ.1 j) W) ∘ v, g j) := fun j => ⟨neg_neg l ▸ (w3 _ _ (u2 j).1).2.1 v fun ψ => (hv ψ).2, (hg j).1, fun z ψ n e => (hg j).2 z (v ψ) n fun u hu => by
      have o := (hb.1.2.2.2 _ (inv_mem hu) u hu).2
      rw [inv_mul_cancel, show l 1 = 0 by simpa using (hb.1.2.2.2 1 O.one_mem 1 O.one_mem).2, Pi.one_apply, one_mul] at o
      rw [(hv ψ).2, e _ (inv_mem hu), e1 _ hu, e1 _ (inv_mem hu), eq_neg_of_add_eq_zero_left o.symm]; rfl⟩
    have w := su _ _ fun k => mu _ _ (_, f k) _ ⟨(u1 k).1, hf k⟩ (su _ _ fun j => mu _ _ (_, m k j) _ ⟨w1 _ (P k j).2, hm' k j⟩ (u3 j))
    have q := germ_eq_zero_at_trivial_character S wa vn cn fr ch hb fe (by norm_num) w.1 dt th (fun ζ ⟨n, t⟩ c e => by
      have o := congrFun (((R A₀ i i).2.2.2 l hb).1 n 0 ζ ⟨by simp, fun u hu => by rw [pow_add, pow_mul, t u hu]; simp⟩) V
      have := symplectic_eq_zero_on_span (a := fun k => A₀.bz ζ.1 (kc O x i ζ.1 k) V) (by
        rintro _ ⟨c, z, rfl, k⟩
        rw [← (R A₀ i i).2.1 _ c V z (o.trans (by simp)), (e c z).1 k, Pi.zero_apply, mul_zero]) _ (c W i)
      rw [pe] at this
      simp only [Prod.fst_sum, Prod.fst_mul, Finset.sum_apply, Pi.mul_apply, Function.comp, (hv ζ).1]
      exact this) ι e1 w.2
    simp only [Prod.snd_sum, Prod.snd_mul] at q
    have c1 := fun j => (u1 j).2 ι _ _ e1 (hf j) (hy A₀ V)
    have c2 := fun j => (u2 j).2 ι _ _ e1 (hg j) (hy A W)
    choose f' hf' using fun j => X_dvd_iff.2 ((coeff_zero_eq_constantCoeff_apply _).symm.trans (c1 j).1)
    choose g' hg' using fun j => X_dvd_iff.2 ((coeff_zero_eq_constantCoeff_apply _).symm.trans (c2 j).1)
    have q' : (PowerSeries.X * PowerSeries.X) * ∑ k, f' k * ∑ j, m k j * g' j = 0 := by
      rw [← q]
      simp only [hf', hg', Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    have q2 := congrArg constantCoeff ((mul_eq_zero.1 q').resolve_left (mul_ne_zero X_ne_zero X_ne_zero))
    have a1 : ∀ j, constantCoeff (f' j) = 1 * (l (x i) * y A₀ V j - l (x j) * y A₀ V i) := fun j => by
      rw [one_mul, ← (c1 j).2, hf', coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff_apply]
    have a2 : ∀ j, constantCoeff (g' j) = 1 * ((-l) (x i) * y A W j - (-l) (x j) * y A W i) := fun j => by
      rw [one_mul, ← (c2 j).2, hg', coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff_apply]
    have a3 : ∀ k j, constantCoeff (m k j) = (P k j).1 ι := fun k j =>
      (coeff_zero_eq_constantCoeff_apply _).symm.trans (((w2 _ _ (w1 _ (P k j).2)).2.2 ι tr).2 _ (hm' k j)).2.1
    simp only [map_sum, map_mul, map_zero, a1, a2, a3] at q2
    rw [← pe, d1 ι e1, Matrix.one_mulVec] at q2
    have s1 := zo A₀ l V 0 hb.1 a
    have s2 := zo A _ W 1 hb'.1 b
    have ng : ∀ w, sy ((-l) ∘ x) w = -sy (l ∘ x) w := fun w => by
      rw [sy, sy, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by simp only [Function.comp, Pi.neg_apply]; ring
    have r1 := symplecticForm_row 1 (l ∘ x) (y A₀ V) (fun j => 1 * ((-l) (x i) * y A W j - (-l) (x j) * y A W i)) i
    have r2 := fun w => symplecticForm_row 1 ((-l) ∘ x) (y A W) w i
    rw [ng, neg_eq_zero] at s2
    simp only [Function.comp_apply] at r1 r2
    rw [r1, symplectic_antisymm (y A₀ V), symplectic_antisymm (l ∘ x), r2, r2, ng, ng, s1, symplecticForm_self₃, symplectic_antisymm (y A W) (l ∘ x), s2] at q2
    simpa [hi] using q2
  rw [← uq A₀ l₀ z₀]
  refine Z A₀ _ (Set.Infinite.mono ?_ (fq p Y S O h x fr ch X A A₀ rk r4))
  rintro z ⟨V, hV, rfl⟩
  have a := Z A (y A₀ V) (Set.Infinite.mono (by
    rintro z ⟨W, ⟨l, a, b, c, d⟩, rfl⟩
    exact ⟨W, key V W l a b c d, rfl⟩) hV)
  refine ⟨V, symplectic_eq_zero_on_span ?_ _ (ds (Submodule.subset_span ⟨l₀, z₀, rfl, b₀⟩)), rfl⟩
  rintro w ⟨W, hw⟩
  rw [symplectic_antisymm, hw, a, Pi.zero_apply, neg_zero]
end ProPGrothendieck.HyperbolicCurves
