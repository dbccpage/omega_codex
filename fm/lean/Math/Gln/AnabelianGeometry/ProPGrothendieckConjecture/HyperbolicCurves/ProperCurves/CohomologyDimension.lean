import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.Scalars
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.RowIdentity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.GrowthBounds.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.OpenSubgroupRestriction.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
section
variable {K : Type} [Field K] {h r : ℕ} (i : Ix h) (e : Fin r → Ix h) (d : Ix h → K)
def symplecticLinearForm : (Ix h → K) →ₗ[K] K := ⟨⟨sy d, symplecticForm_add_right₂ d⟩, fun a v => symplecticForm_smul_right₂ a d v⟩
def symplecticCoordinateMap : (Ix h → K) →ₗ[K] Fin r → K := LinearMap.pi (fun j => symplecticLinearForm (Pi.single (e j) 1)) ∘ₗ (d i • LinearMap.id - (LinearMap.proj i).smulRight d)
theorem coordMap_smul_self_eq_zero (a : K) : symplecticCoordinateMap i e d (a • d) = 0 := by
  rw [map_smul, symplecticCoordinateMap, LinearMap.comp_apply, show (d i • LinearMap.id - (LinearMap.proj i).smulRight d : _ →ₗ[K] _) d = 0 from sub_self (d i • d), map_zero, smul_zero]
theorem exists_en_of_two_le (h2 : 2 ≤ h) : ∃ (r : ℕ) (i : Ix h) (e : Fin r → Ix h), 1 ≤ r ∧ EnumeratesComplementOfPair₂ i e := by
  let i : Ix h := .inl ⟨0, by omega⟩
  let f := (Fintype.equivFin {j : Ix h // j ≠ i ∧ j ≠ i.swap}).symm
  exact ⟨_, i, Subtype.val ∘ f, Fintype.card_pos_iff.2 ⟨⟨.inl ⟨1, by omega⟩, by simp [i]⟩⟩, Subtype.val_injective.comp f.injective, fun j => by
    rw [f.surjective.range_comp, Subtype.range_coe_subtype]; rfl⟩
variable {i e d} (en : EnumeratesComplementOfPair₂ i e)
include en
theorem coordMap_kv_eq_single (k : Fin r) : symplecticCoordinateMap i e d (kv i (e k) d) = Pi.single k (d i ^ 2) := by
  have ne := fun j => (en.2 (e j)).1 ⟨j, rfl⟩
  have sw : i ≠ i.swap := by rcases i with k | k <;> simp
  have z : kv i (e k) d i = 0 := (symplectic_single_swap_eq_zero_iff _).1 (by rw [symplecticForm_koszulVector, Pi.single_eq_of_ne (ne k).2, Pi.single_eq_of_ne sw]; ring)
  funext j
  change sy (Pi.single (e j) 1) (d i • kv i (e k) d - kv i (e k) d i • d) = _
  rw [z, zero_smul, sub_zero, symplecticForm_smul_right₂, symplecticForm_koszulVector, Pi.single_eq_of_ne (ne j).1.symm]
  by_cases c : j = k
  · subst c; simp [sq]
  · rw [Pi.single_eq_of_ne c, Pi.single_eq_of_ne (en.1.ne (Ne.symm c))]; ring
theorem eq_smul_of_sy_eq_zero_of_coordMap_eq_zero (n : d i ≠ 0) {w : Ix h → K} (s : sy d w = 0) (o : symplecticCoordinateMap i e d w = 0) : w = (w i / d i) • d := by
  have a : sy d (d i • w - w i • d) = 0 := by rw [symplecticForm_sub_right, symplecticForm_smul_right₂, symplecticForm_smul_right₂, s, symplecticForm_self₃]; ring
  have b : ∀ j, sy (Pi.single (e j) 1) (d i • w - w i • d) = 0 := congrFun o
  have c : (d i • w - w i • d) i = 0 := by simp [mul_comm]
  have f : d i • w - w i • d = 0 := by
    generalize d i • w - w i • d = v at *
    have g : v = Pi.single i.swap (v i.swap) := funext fun k => by
      by_cases m : k = i.swap
      · rw [m, Pi.single_eq_same]
      rw [Pi.single_eq_of_ne m]
      by_cases m' : k = i
      · rw [m', c]
      obtain ⟨j, hj⟩ := (en.2 k.swap).2 ⟨fun q => m (by rw [← q, Sum.swap_swap]), fun q => m' (Sum.swap_leftInverse.injective q)⟩
      exact (symplectic_single_swap_eq_zero_iff v).1 (hj ▸ b j)
    rw [g] at a ⊢
    rcases i with k | k <;> simpa [sy, Pi.single_apply, n] using a
  funext k
  have := congrFun f k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
  field_simp
  linear_combination this
end
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} {O : Subgroup Y.Q} {h r : ℕ} {x : Ix h → Y.Q} {i : Ix h} {e : Fin r → Ix h} {ζ : CharacterSpace₂ p O} (sx : Y.IsSurfaceSystemOf O x) (ch : SubgroupLayerCondition O) (tr : Tr ζ)
include sx
theorem generator_mem_subgroup₂ (i) : x i ∈ O := by obtain ⟨-, w, e, -⟩ := sx; rw [e]; exact (w i).2
include ch tr
theorem character_aut_apply_eq_of_tv {g : MulAut Y.Q} (tv : IsTrivialOnHoms p O g) {u} (hu : u ∈ O) : ζ.1 (g u) = ζ.1 u := by
  obtain ⟨m, hm⟩ := tr
  obtain ⟨n, hn⟩ := ((systemsCocyclesSecondHomology_holds p Y O).2 h x sx).2.2.2 u hu
  have := (character_eq_prod_pow_appr sx ζ.2.1 fun i => hm _ (generator_mem_subgroup₂ sx i)).2
  rw [this u hu n hn, this _ ((ch g tv.1 u).2 hu) n fun l z => (tv.2 l z u hu).trans (hn l z)]
variable (S : NodalCurveWithGroup p Y.Q Y.g) (qe : CharacterDiscOfFreeGroup)
include S qe
theorem coordinate_system_of_en (en : EnumeratesComplementOfPair₂ i e) (n : ζ.1 (x i) - 1 ≠ 0) : isCohomologyCoordinateSystem x ζ (symplecticCoordinateMap i e (ζ.1 ∘ x - 1)) (fun k => kc O x i ζ.1 (e k)) ((ζ.1 (x i) - 1) ^ 2) := by
  have k := koszulCocycle_isCocycle_and_comp_eq_koszulVector x i (qe p Y S O h x sx ch).2.2 ζ.2.1
  obtain ⟨-, s1, s2, -⟩ := (systemsCocyclesSecondHomology_holds p Y O).2 h x sx
  obtain ⟨m, hm⟩ := tr
  refine ⟨ch, generator_mem_subgroup₂ sx, pow_ne_zero _ n, fun j => (k _).1, fun j => (congrArg _ (k _).2).trans (coordMap_kv_eq_single en j), fun {c} z => ⟨fun o => ⟨c (x i) / (ζ.1 (x i) - 1), ?_⟩, fun ⟨a, o⟩ => ?_⟩⟩
  · have z' : NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 ((c (x i) / (ζ.1 (x i) - 1)) • (ζ.1 - 1)) := (cocycleSubmodule ζ).smul_mem _ (character_sub_one_isCocycle ζ)
    have f := eq_smul_of_sy_eq_zero_of_coordMap_eq_zero (d := ζ.1 ∘ x - 1) (w := c ∘ x) en n ((s1 (ζ.1 ∘ x) m (fun i => hm _ (generator_mem_subgroup₂ sx i)) _).2 ⟨_, c, z, rfl, rfl⟩) o
    exact fun u hu => (s2 _ c _ _ z z' rfl).2 (funext fun j => congrFun f j) hu
  · have f : LinearMap.funLeft ℂ_[p] ℂ_[p] x c = a • (ζ.1 ∘ x - 1) := funext fun k => o _ (generator_mem_subgroup₂ sx k)
    rw [cochainCoordinateMap, LinearMap.comp_apply, f, coordMap_smul_self_eq_zero]
theorem exists_cocycle_bz_eq_zero_and_exists_bz_ne_zero (cq : KernelValuesFinrank) (A : Cu X Y.Q) (tg : A.IsProPGroupOfCurve₂) (nc : ∀ V, ¬ A.IsCuspPlace V) :
    (∃ c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c ∧ A.bz ζ.1 c = 0 ∧ ¬ CharacterCochainCondition O ζ.1 c) ∧ ∃ c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c ∧ A.bz ζ.1 c ≠ 0 := by
  have d := cq p Y S O h x sx ch X A tg nc ζ tr
  have h2 : 2 ≤ h := by obtain ⟨-, _, -, f⟩ := sx; exact f.1
  constructor
  · by_contra n
    have : A.KernelCocycleValues O x ζ.1 ≤ Submodule.span ℂ_[p] {(ζ.1 - 1) ∘ x} := Submodule.span_le.2 fun w ⟨c, z, f, b⟩ => by
      obtain ⟨a, ha⟩ : CharacterCochainCondition O ζ.1 _ := by_contra fun k => n ⟨_, z, b, k⟩
      exact Submodule.mem_span_singleton.2 ⟨a, funext fun i => ((ha _ (generator_mem_subgroup₂ sx i)).symm.trans (congrFun f i))⟩
    have := (Submodule.finrank_mono this).trans (finrank_span_le_card _)
    simp only [Set.toFinset_singleton, Finset.card_singleton] at this
    omega
  · by_contra n
    have le : LinearMap.ker (symplecticLinearForm (ζ.1 ∘ x - 1)) ≤ A.KernelCocycleValues O x ζ.1 := fun w hw => by
      obtain ⟨c, z, f, -⟩ := ((qe p Y S O h x sx ch).2.2 _ w ζ.2.1).2 hw
      exact Submodule.subset_span ⟨c, z, f, by_contra fun k => n ⟨c, z, k⟩⟩
    have a := Submodule.finrank_mono le
    have b := (symplecticLinearForm (ζ.1 ∘ x - 1)).finrank_range_add_finrank_ker
    have c := (LinearMap.range (symplecticLinearForm (ζ.1 ∘ x - 1))).finrank_le
    simp only [Module.finrank_self, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at b c
    omega
end
theorem goodLayerNormalisedGroup_of_pointwiseDichotomy (hB : ProPGrothendieck.HyperbolicCurves.CharacterDiscOfFreeGroup ∧ ProPGrothendieck.HyperbolicCurves.ProperRingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.ProperSmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.AnalyticAlgebraDomainProperties ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers ∧ ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂) (rj : ProPGrothendieck.HyperbolicCurves.KoszulCocycleRows) (cq : ProPGrothendieck.HyperbolicCurves.KernelValuesFinrank) (dq : ProPGrothendieck.HyperbolicCurves.ProperPointwiseDichotomy) : ProPGrothendieck.HyperbolicCurves.GoodLayerNormalisedGroup := by
  clear rj
  obtain ⟨qe, -, -, -, -, sl, ga, we⟩ := hB
  intro p _ Y S₀ O h x sx ch X A tg nc ky eg N cN nm sc n hn A₁ cm
  have hp := Y.odd
  have co := co_holds
  obtain ⟨r, i₀, η, r1, en⟩ := exists_en_of_two_le (h := h) (by obtain ⟨-, _, -, f⟩ := sx; exact f.1)
  obtain ⟨S, fS, hS⟩ := id nm
  obtain ⟨δ, hδ, δ0, sn⟩ := (dq p Y S₀ O h x sx ch X A tg nc ky r i₀ η (trivialOnHomsSubgroup₃ p ch ⊓ galoisInducedSubgroup A S) en (fun _ h => h.1) ⟨S, fS, fun s hs κ h e he => ⟨1, O.one_mem, by
    have : κ ∈ galoisInducedSubgroup A S := ⟨s, hs, h⟩
    rw [map_one, one_mul]
    exact ⟨tv_conj₂ ch h.1 he.1, (galoisInducedSubgroup A S).mul_mem ((galoisInducedSubgroup A S).mul_mem this he.2) (inv_mem this)⟩⟩⟩).resolve_left fun h =>
      eg ⟨S, fS, fun s hs κ a b => h κ ⟨b, s, hs, a⟩⟩
  refine ⟨δ, hδ, δ0, fun ζ tr ne => ?_⟩
  obtain ⟨n1, sn⟩ := sn ζ tr ne
  replace n1 := sub_ne_zero.2 n1
  have H := coordinate_system_of_en sx ch tr S₀ qe en n1
  have tΓ : ∀ e, IsTrivialOnHoms p O e → e ∈ characterStabilizer₇ ζ := fun e h => mem_characterStabilizer_of_continuous H h.1 fun u hu => character_aut_apply_eq_of_tv sx ch tr h hu
  rw [Set.image_congr (g := automorphismCoordinateMatrix x (symplecticCoordinateMap i₀ η (ζ.1 ∘ x - 1)) fun k => kc O x i₀ ζ.1 (η k)) fun g hg => by
    rw [my, (tΓ g hg.1).2]; rfl] at sn
  obtain ⟨⟨c0, z0, b0, n0⟩, c1, z1, b1⟩ := exists_cocycle_bz_eq_zero_and_exists_bz_ne_zero sx ch tr S₀ qe cq A tg nc
  obtain ⟨m, hm⟩ := tr
  obtain ⟨K1, hK1⟩ := exists_openNormal_trace_normalisedMatrix_ne_zero H r1 sx.1
  obtain ⟨K2, hK2⟩ := d1_ker ⟨O, sx.1⟩ ζ.2.1 hm
  obtain ⟨-, -, ga, -⟩ := ga p X hp Y.Q A tg
  obtain ⟨K', lK, cK⟩ := (ga (K1.toOpenSubgroup ⊓ K2.toOpenSubgroup)).2.1
  let K : OpenNormalSubgroup Y.Q := ⟨K', ⟨fun u hu q => (cK _ (continuous_mulAut_conj q) u).2 hu⟩⟩
  have KO : ∀ u ∈ K', u ∈ O ∧ ζ.1 u = 1 := fun u hu => hK2 u (lK hu).2
  have cn' := cN n hn
  have nK : ∀ u ∈ K', n u ∈ K' := fun u => (cK n cn' u).2
  have C := (co p X hp _ _ _ Y.Q _ A.mp K').2 1
  have zK : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → NodalCurveWithGroup.IsCharacterCocyclePair K'.toSubgroup 1 c := fun c z => d1_mono (fun u hu => (KO u hu).1) z fun u hu => (KO u hu).2.symm
  have e1 : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → A.bz 1 c = A.bz ζ.1 c := fun c z => (C c (zK c z)).1 _ _ (fun u hu => (KO u hu).2.symm) fun _ _ => rfl
  have nΓ : ∀ κ : MulAut Y.Q, Continuous κ → (∀ u, u⁻¹ * κ u ∈ K') → κ ∈ characterStabilizer₇ ζ := fun κ c h => mem_characterStabilizer_of_continuous H c fun u hu => by
    rw [← mul_inv_cancel_left u (κ u), (ζ.2.1.2.2.2 _ hu _ (KO _ (h u)).1).1, (KO _ (h u)).2, mul_one]
  have key := form_comp_eq_zero_iff co sl we hp A tg K cK (cocycleSubmodule ζ) zK cn' ?_ ⟨c0, z0, (e1 _ z0).trans b0, by_contra fun h => n0 (bo_of_vanish_on_openNormalSubgroup (generator_mem_subgroup₂ sx i₀) n1 K z0 fun u hu => by_contra fun e => h ⟨u, hu, e⟩)⟩
    ⟨c1, z1, e1 _ z1 ▸ b1⟩
  · obtain ⟨t, B, J, π, mp⟩ := A₁
    obtain ⟨rfl, rfl, rfl, rfl⟩ := cm
    intro w z
    have e2 : A.bz 1 (w ∘ n) = A.bz (ζ.1 ∘ n) (w ∘ n) := (C _ (zc_comp_mulAut_of_mapsTo (zK _ z) cn' nK)).1 _ _ (fun u hu => (KO _ (nK u hu)).2.symm) fun _ _ => rfl
    have := key _ z
    rw [e1 _ z, e2] at this
    exact this.symm
  obtain ⟨S', fS', hS'⟩ := nearOne_inter (nearOne_inter (ga K').1 nm) (R' := fun s => s (X.c (X.ζ m)) = X.c (X.ζ m)) ⟨{_}, Set.finite_singleton _, fun s hs => mem_pointwiseFixer_iff_forall.1 hs _ rfl⟩
  refine ⟨S', fS', fun s hs => ?_⟩
  obtain ⟨⟨⟨κ, gκ, hκ⟩, nκ⟩, fz⟩ := hS' s hs
  have hκ' : ∀ u, u⁻¹ * κ⁻¹ u ∈ K' := fun u => by simpa using inv_mem (hκ (κ⁻¹ u))
  have cκ := continuous_mulAut_inv₃ gκ.1
  refine ⟨κ, gκ, fun c z => ?_, ?_⟩
  · have z' := twisted_cocycle_comp_aut H (nΓ _ cκ hκ') z
    have fx : ∀ u ∈ O, galoisRingHom₂ (X.res s) (ζ.1 u) = ζ.1 u := fun u hu => by
      obtain ⟨e, -, he⟩ := exists_zeta_pow_eq_of_pow_eq_one X (hm u hu)
      rw [← he, map_pow, ← smul_eq_galoisRingHom, padicAbsGalois_smul_coe, show X.res s (X.ζ m) = X.ζ m from X.c.injective ((c_res_eq_apply_c s _).trans fz)]
    exact ⟨z'.1, (galoisExtendCompletion_continuous (X.res s)).comp_continuousOn z'.2.1, z'.2.2.1, fun u hu v hv => ⟨(z'.2.2.2 u hu v hv).1, by
      rw [Function.comp_apply, (z'.2.2.2 u hu v hv).2, map_add, map_mul, fx u hu]; rfl⟩⟩
  · have cm : Continuous (κ * n * κ⁻¹ * n⁻¹ : MulAut Y.Q) := ((gκ.1.comp cn').comp cκ).comp (continuous_mulAut_inv₃ cn')
    have m1 : ∀ u, u⁻¹ * (κ * n * κ⁻¹ * n⁻¹) u ∈ K' := fun u => by
      simpa [mul_assoc] using mul_mem (nK _ (hκ' (n⁻¹ u))) (hκ (n (κ⁻¹ (n⁻¹ u))))
    have mΓ := nΓ _ cm m1
    generalize hμ : κ * n * κ⁻¹ * n⁻¹ = μ at *
    have tr := hK1 μ fun u => (lK (show _ ∈ K' by simpa using inv_mem (m1 (μ⁻¹ u)))).1
    obtain ⟨q, hq, h1⟩ := nκ κ gκ n hn
    have h2 : MulAut.conj q * μ ∈ N := by rw [← hμ, ← mul_assoc]; exact mul_mem h1 (inv_mem hn)
    have iq := conj_mem_scalar_subgroup H hq
    have νΓ := mul_mem iq.1 mΓ
    have h3 : MulAut.conj q * μ ∈ scalarActingAutomorphisms H := by
      refine cohomologyDim_key H sn νΓ (fun e => tr ?_) ?_
      · obtain ⟨i, a, ha⟩ := inv_mem iq
        rw [← inv_mul_cancel_left (MulAut.conj q) μ, cocycle_rep_mul H i νΓ, ha, smul_mul_assoc, one_mul, Matrix.trace_smul, e, smul_zero]
      · rintro e ⟨tv, s', hs', ge⟩
        refine ⟨tΓ e tv, ?_⟩
        generalize MulAut.conj q * μ = ν at *
        obtain ⟨q', hq', h4⟩ := hS s' hs' e ge ν h2
        have t1 : MulAut.conj q' * (e * ν * e⁻¹) * ν⁻¹ ∈ trivialOnHomsSubgroup₃ p ch := by
          rw [show MulAut.conj q' * (e * ν * e⁻¹) * ν⁻¹ = MulAut.conj q' * (e * (ν * e⁻¹ * ν⁻¹)) by simp only [mul_assoc]]
          exact mul_mem (tv_mulAut_conj_of_mem hq') (mul_mem tv (tv_conj₂ ch νΓ.1 ((trivialOnHomsSubgroup₃ p ch).inv_mem tv)))
        have := (mem_scalarActingAutomorphisms_iff H (tΓ _ t1)).2 (sc _ (mul_mem h4 (inv_mem h2)) t1 ζ)
        rwa [mul_assoc, mul_mem_cancel_left (conj_mem_scalar_subgroup H hq')] at this
    obtain ⟨a, ha⟩ := (mem_scalarActingAutomorphisms_iff H mΓ).1 ((mul_mem_cancel_left iq).1 h3)
    refine ⟨a, fun c z u hu => ?_⟩
    obtain ⟨b, hb⟩ := ha c z
    have := hb u (KO u hu).1
    rw [(KO u hu).2, sub_self, mul_zero] at this
    exact sub_eq_zero.1 this
end ProPGrothendieck.HyperbolicCurves
