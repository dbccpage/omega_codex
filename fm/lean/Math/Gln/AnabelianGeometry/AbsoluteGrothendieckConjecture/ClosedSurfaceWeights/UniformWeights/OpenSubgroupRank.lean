import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.SurfaceIndexP.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.SurfaceNormalForm.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.IndexPInduction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.SurfaceSubgroupLift
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.OperatorExistence.FiniteDimension

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.SurfaceIndexP AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.FreeProPHodgeTateWeights Topology
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]

theorem exists_surfSys_index_p_genus {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (U U' : Subgroup F) (h : ℕ) (hh : 1 ≤ h) (a b : Fin (h + 1) → U)
    (ch : U →* Multiplicative (ZMod p)) (hle : U' ≤ U) (hch : IsLocallyConstant ch)
    (hU' : ∀ x : U, (x : F) ∈ U' ↔ ch x = 1) (hS : SurfSys p U (h + 1) a b)
    (ha0 : ch (a 0) = Multiplicative.ofAdd 1) (ha : ∀ i : Fin h, ch (a i.succ) = 1)
    (hb : ∀ i, ch (b i) = 1) :
    ∃ (a' b' : Fin (p * h + 1) → U'), SurfSys p U' (p * h + 1) a' b' := by
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  have hA : ∀ k, ch (ssA p a k) = 1 := by
    intro k
    refine Fin.cases ?_ (fun k => ?_) k
    · rw [indexPFirstFamily_zero, char_pow_eq_ofAdd_natCast ch (a 0) ha0, ZMod.natCast_self, ofAdd_zero]
    · rw [indexPFirstFamily_succ, char_conjByPow, ha]
  have hB : ∀ k, ch (indexPSecondFamily p a b k) = 1 := by
    intro k
    refine Fin.cases ?_ (fun k => ?_) k
    · rw [indexPSecondFamily_zero, hb]
    · rw [indexPSecondFamily_succ, char_conjByPow, hb]
  have hinc : Continuous (Subgroup.inclusion hle) := continuous_induced_rng.2 continuous_subtype_val
  refine ⟨fun k => ⟨ssA p a k, (hU' _).2 (hA k)⟩, fun k => ⟨indexPSecondFamily p a b k, (hU' _).2 (hB k)⟩,
    ?_, ?_, ?_⟩
  · have := Nat.mul_le_mul hp.out.two_le hh
    omega
  · apply Subgroup.inclusion_injective hle
    rw [map_list_prod, map_one, List.map_ofFn]
    rw [← prod_commutator_indexPFamilies_eq_one (p := p) a b hS.2.1]
    rfl
  · intro P _ _ hP α' β' hrel'
    have := finite_zmodWreathProduct (p := p) P
    let A : Fin h → ZMod p → P := fun i j => α' (blockPlaceIndex j i).succ
    let B : Fin h → ZMod p → P := fun i j => β' (blockPlaceIndex j i).succ
    let Om : ZMod p → P := (List.ofFn fun i : Fin h => A i * B i * (A i)⁻¹ * (B i)⁻¹).prod
    let Ω : ℕ → P := fun n => Om n
    have hΩ : ∀ j : Fin p, Ω j = (List.ofFn fun i : Fin h =>
        α' (Fin.succ ⟨j * h + i, mul_add_fin_lt_mul j j.2 i⟩) * β' (Fin.succ ⟨j * h + i, mul_add_fin_lt_mul j j.2 i⟩) *
        (α' (Fin.succ ⟨j * h + i, mul_add_fin_lt_mul j j.2 i⟩))⁻¹ * (β' (Fin.succ ⟨j * h + i, mul_add_fin_lt_mul j j.2 i⟩))⁻¹).prod := by
      intro j
      simp only [Ω, Om, Pi.list_prod_apply, List.map_ofFn]
      refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
      simp only [Function.comp_apply, Pi.mul_apply, Pi.inv_apply, A, B, blockPlaceIndex_natCast j j.2 i]
    have hrelP : α' 0 * β' 0 * (α' 0)⁻¹ * (β' 0)⁻¹ * ((List.range p).map Ω).prod = 1 := by
      have h0 := hrel'
      rw [List.ofFn_succ, List.prod_cons, List.ofFn_mul, List.prod_flatten, List.map_ofFn] at h0
      rw [← ofFn_range, show (fun j : Fin p => Ω j) = _ from funext hΩ]
      exact h0
    let α : Fin (h + 1) → zmodWreathProduct₂ p P :=
      Fin.cons (α := fun _ => zmodWreathProduct₂ p P) ⟨wreathCoordA (α' 0), Multiplicative.ofAdd 1⟩
        (fun i => SemidirectProduct.inl (A i))
    let β : Fin (h + 1) → zmodWreathProduct₂ p P :=
      Fin.cons (α := fun _ => zmodWreathProduct₂ p P) ⟨wreathCoordB (β' 0) Ω, 1⟩ (fun i => SemidirectProduct.inl (B i))
    have hrelW : (List.ofFn fun i => α i * β i * (α i)⁻¹ * (β i)⁻¹).prod = 1 := by
      rw [List.ofFn_succ, List.prod_cons]
      have e : (List.ofFn fun i : Fin h => α i.succ * β i.succ * (α i.succ)⁻¹ * (β i.succ)⁻¹).prod =
          SemidirectProduct.inl (fun j => Ω j.val) := by
        have hO : (fun j : ZMod p => Ω j.val) = Om := funext fun j => by
          simp only [Ω, ZMod.natCast_zmod_val]
        rw [hO, map_list_prod, List.map_ofFn]
        refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
        simp only [Function.comp_apply, map_mul, map_inv, α, β, Fin.cons_succ]
      rw [e]
      exact zmodWreathProduct_commutator_mul_inl_eq_one (α' 0) (β' 0) Ω hrelP
    obtain ⟨T, ⟨hTl, hTa, hTb⟩, -⟩ := hS.2.2 (zmodWreathProduct₂ p P) (isPGroup_zmodWreathProduct P hP) α β hrelW
    have hC : ∀ i, ch (a i) * ch (b i) * (ch (a i))⁻¹ * (ch (b i))⁻¹ = 1 := fun i => by
      rw [mul_right_comm (ch (a i)), mul_inv_cancel, one_mul, mul_inv_cancel]
    obtain ⟨t0, -, hu⟩ := hS.2.2 (Multiplicative (ZMod p)) zmod_pgroup (fun i => ch (a i))
      (fun i => ch (b i)) (by simp only [hC]; simp)
    have hTr : ∀ y, (T y).right = ch y := by
      have e1 := hu (SemidirectProduct.rightHom.comp T) ⟨(by exact hTl.comp (⇑(SemidirectProduct.rightHom : zmodWreathProduct₂ p P →* Multiplicative (ZMod p)))), fun i => ?_, fun i => ?_⟩
      rotate_left
      · rw [MonoidHom.comp_apply, hTa i]
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [α, ha0]
        · simp [α, ha i]
      · rw [MonoidHom.comp_apply, hTb i]
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [β, hb]
        · simp [β, hb]
      have e2 := hu ch ⟨hch, fun _ => rfl, fun _ => rfl⟩
      intro y
      exact DFunLike.congr_fun (e1.trans e2.symm) y
    have hpow : ∀ n : ℕ, n < p → ((T (a 0)) ^ n).left 0 = 1 := by
      intro n hn
      rw [hTa 0]
      simp only [α, Fin.cons_zero]
      rw [zmodWreathProduct_pow_left]
      exact prod_wreathCoordA_range_eq_one _ n hn
    have hpowr : ∀ n : ℕ, ((T (a 0)) ^ n).right = Multiplicative.ofAdd (n : ZMod p) := by
      intro n
      exact zmodWreathProduct_pow_right _ (by rw [hTa 0]; rfl) n
    have hcn : ∀ (n : ℕ), n < p → ∀ (x : U) (X : ZMod p → P), T x = SemidirectProduct.inl X →
        (T (conjByPow (a 0) n x)).left 0 = X n := by
      intro n hn x X hX
      rw [conjByPow, map_mul, map_mul, map_inv, map_pow, hX, zmodWreathProduct_conj_inl_left, hpow n hn, hpowr,
        toAdd_ofAdd, zero_add]
      simp
    let t := restrictFirstCoord ch hle hU' T hTr
    have htl : IsLocallyConstant t := (hTl.comp_continuous hinc).comp (fun z : zmodWreathProduct₂ p P => z.left 0)
    have htA : ∀ k, t ⟨ssA p a k, (hU' _).2 (hA k)⟩ = α' k := by
      intro k
      refine Fin.cases ?_ (fun k => ?_) k
      · show (T (ssA p a 0)).left 0 = α' 0
        rw [indexPFirstFamily_zero, map_pow, hTa 0]
        simp only [α, Fin.cons_zero]
        rw [zmodWreathProduct_pow_left]
        exact prod_wreathCoordA_range_prime _
      · show (T (ssA p a k.succ)).left 0 = α' k.succ
        rw [indexPFirstFamily_succ, hcn _ (blockOfIndex_lt k) _ (A (placeInBlock k)) (by rw [hTa]; rfl)]
        simp only [A, blockPlaceIndex_blockOfIndex_placeInBlock]
    have htB : ∀ k, t ⟨indexPSecondFamily p a b k, (hU' _).2 (hB k)⟩ = β' k := by
      intro k
      refine Fin.cases ?_ (fun k => ?_) k
      · show (T (indexPSecondFamily p a b 0)).left 0 = β' 0
        rw [indexPSecondFamily_zero, hTb 0]
        simp [β, wreathCoordB]
      · show (T (indexPSecondFamily p a b k.succ)).left 0 = β' k.succ
        rw [indexPSecondFamily_succ, hcn _ (blockOfIndex_lt k) _ (B (placeInBlock k)) (by rw [hTb]; rfl)]
        simp only [B, blockPlaceIndex_blockOfIndex_placeInBlock]
    exact ⟨t, ⟨htl, htA, htB⟩, fun t2 ⟨ht2l, ht2a, ht2b⟩ =>
      eq_of_generators_mem_homEqualizerSubgroup a b ch hle hch hU' hS ha0 ha hb hP t2 t ht2l htl
        (fun k => ⟨(hU' _).2 (hA k), (ht2a k).trans (htA k).symm⟩)
        (fun k => ⟨(hU' _).2 (hB k), (ht2b k).trans (htB k).symm⟩)⟩

theorem index_eq_mul_of_idxP {F : Type} [Group F] [TopologicalSpace F] (U U' : Subgroup F) (hI : IsIndexPKernel p U U') :
    U'.index = p * U.index := by
  obtain ⟨hle, ch, -, hsurj, hker⟩ := hI
  have hsub : U'.subgroupOf U = ch.ker := by
    ext x
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
    exact hker x
  have hrel : U'.relIndex U = p := by
    rw [Subgroup.relIndex, hsub, Subgroup.index_ker, MonoidHom.range_eq_top.2 hsurj, Subgroup.card_top]
    exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p)
  rw [← Subgroup.relIndex_mul_index hle, hrel]

theorem exists_surfSys_of_index_p {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (U U' : Subgroup F) (h : ℕ) (a b : Fin (h + 1) → U)
    (hI : IsIndexPKernel p U U') (hS : SurfSys p U (h + 1) a b) :
    ∃ (a' b' : Fin (p * h + 1) → U'), SurfSys p U' (p * h + 1) a' b' := by
  obtain ⟨hle, ch, hchl, hsurj, hker⟩ := hI
  obtain ⟨a', b', hS', hNc, -⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.SurfaceNormalForm.surfaceSystemNormalForm_holds p F U (h + 1) a b ch hchl hsurj hS
  obtain ⟨hN0, hN1, hN2⟩ := hNc
  have hh : 1 ≤ h := by have := hS.1; omega
  exact exists_surfSys_index_p_genus p U U' h hh a' b' ch hle hchl hker hS' (hN0 0 (by simp))
    (fun i => hN1 i.succ (by simp)) hN2

def padicIntToPadicComplex₅ : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom

theorem continuous_padicIntToPadicComplex : Continuous (padicIntToPadicComplex₅ p) :=
  AddMonoidHomClass.continuous_of_bound (padicIntToPadicComplex₅ p) 1 (fun z => by
    rw [one_mul]
    show ‖algebraMap ℚ_[p] ℂ_[p] (z : ℚ_[p])‖ ≤ ‖z‖
    rw [norm_algebraMap']
    exact le_of_eq (PadicInt.padic_norm_e_of_padicInt z))

theorem isHom_padicIntToPadicComplex_comp {F : Type} [Group F] [TopologicalSpace F] (N : Subgroup F) (l : F → ℤ_[p])
    (hl : IsHom p N l) : isContinuousHomToCp p N (fun x : N => padicIntToPadicComplex₅ p (l x)) := by
  refine ⟨(continuous_padicIntToPadicComplex p).comp (hl.1.comp_continuous continuous_subtype_val (fun x => x.2)),
    fun u v => ?_⟩
  show padicIntToPadicComplex₅ p (l ((u : F) * v)) = _
  rw [hl.2 u u.2 v v.2, map_add]

theorem finrank_hc_eq_two_mul_genus {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    (N : Subgroup F) (hN : IsOpen (N : Set F)) {h : ℕ} (a b : Fin h → N) (hS : SurfSys p N h a b) :
    Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p N) = 2 * h := by
  classical
  let L : ContinuousPadicComplexHoms p N →ₗ[ℂ_[p]] (Fin h ⊕ Fin h → ℂ_[p]) :=
    { toFun := fun f i => (f : N → ℂ_[p]) (Sum.elim a b i)
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    apply Subtype.ext
    exact AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_zero_of_surf (p := p) N hN a b hS _ f.2 (fun i => congrFun hf (Sum.inl i))
      (fun i => congrFun hf (Sum.inr i))
  have hsingle : ∀ j, ∃ f : ContinuousPadicComplexHoms p N, L f = Pi.single j 1 := by
    intro j
    obtain ⟨l, hl, hlv⟩ := AbsoluteGrothendieck.SecondMomentModules.Mod.exists_hom_dual_surfaceGenerators p hS (finSumFinEquiv j)
    refine ⟨⟨fun x => padicIntToPadicComplex₅ p (l x), isHom_padicIntToPadicComplex_comp p N l hl⟩, funext fun s => ?_⟩
    have hs : ((Sum.elim a b s : N) : F) = AbsoluteGrothendieck.SecondMomentModules.Mod.surfaceGenerators a b (finSumFinEquiv s) := by
      cases s with
      | inl i => rw [finSumFinEquiv_apply_left]; exact (Fin.append_left (fun i => (a i : F)) (fun i => (b i : F)) i).symm
      | inr i => rw [finSumFinEquiv_apply_right]; exact (Fin.append_right (fun i => (a i : F)) (fun i => (b i : F)) i).symm
    show padicIntToPadicComplex₅ p (l ((Sum.elim a b s : N) : F)) = (Pi.single j (1 : ℂ_[p]) : Fin h ⊕ Fin h → ℂ_[p]) s
    rw [hs, hlv, Pi.single_apply]
    simp only [finSumFinEquiv.injective.eq_iff]
    split_ifs <;> simp
  have hsurj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun ℂ_[p] (Fin h ⊕ Fin h)).span_eq,
      Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨f, hf⟩ := hsingle j
    exact ⟨f, by rw [hf, Pi.basisFun_apply]⟩
  rw [(LinearEquiv.ofBijective L ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_sum, Fintype.card_fin, two_mul]

theorem riemannHurwitzSurfaceGroup_holds : riemannHurwitzSurfaceGroup p := by
  intro F _ _ _ _ _ _ hP hSurf N hNn hNo
  obtain ⟨g, a, b, hS⟩ := hSurf
  have key : ∀ V : Subgroup F, IsOpen (V : Set F) → ∃ (h : ℕ) (a' b' : Fin h → V),
      SurfSys p V h a' b' ∧ h + V.index = 1 + V.index * g := by
    refine AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.IndexPInduction.openSubgroupIndexPInduction_holds (p := p) F hP (fun V => ∃ (h : ℕ) (a' b' : Fin h → V),
      SurfSys p V h a' b' ∧ h + V.index = 1 + V.index * g) ⟨g, a, b, hS, by rw [Subgroup.index_top]; ring⟩ ?_
    rintro U U' - ⟨h, a1, b1, hS1, he⟩ hI
    have hh := hS1.1
    obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
    obtain ⟨a2, b2, hS2⟩ := exists_surfSys_of_index_p p U U' m a1 b1 hI hS1
    refine ⟨p * m + 1, a2, b2, hS2, ?_⟩
    rw [index_eq_mul_of_idxP p U U' hI]
    have e : m + U.index = U.index * g := by
      have he' := he
      generalize U.index * g = t at he' ⊢
      omega
    calc p * m + 1 + p * U.index = 1 + p * (m + U.index) := by ring
      _ = 1 + p * U.index * g := by rw [e]; ring
  obtain ⟨hN, aN, bN, hSN, heN⟩ := key N hNo
  have hTo : IsOpen ((⊤ : Subgroup F) : Set F) := by simp
  rw [finrank_hc_eq_two_mul_genus p N hNo aN bN hSN, finrank_hc_eq_two_mul_genus p ⊤ hTo a b hS]
  have e2 : N.index * (2 * g) = 2 * (N.index * g) := by ring
  rw [e2]
  generalize N.index * g = t at heN ⊢
  omega

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
