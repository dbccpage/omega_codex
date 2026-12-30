import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.OpenSubgroups.RestrictionSenOperator

namespace AbsoluteGrothendieck.WeightTowerSplitting.Sub
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂ AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F}

theorem characterOnImage_eq_one_of_mem_map (M V' : Subgroup V) (ψ : V' →* ℂ_[p]ˣ) (hψ : ∀ m : V', (m : V) ∈ M → ψ m = 1)
    (v : V'.map V.subtype) (hv : (v : F) ∈ M.map V.subtype) : characterOnImage p V' ψ v = 1 := by
  obtain ⟨m, hm, hmv⟩ := hv
  have h1 : ((V'.equivMapOfInjective V.subtype V.subtype_injective).symm v : V) = m :=
    Subtype.ext ((coe_equivMapOfInjective_symm p V' ψ v).trans hmv.symm)
  show ψ ((V'.equivMapOfInjective V.subtype V.subtype_injective).symm v) = 1
  apply hψ
  rw [h1]
  exact hm

variable [IsTopologicalGroup F] [CompactSpace F]

theorem exists_isotypic_homRestrictToNormal_eq (M V' : Subgroup V) (hMn : M.Normal) (hMV : M ≤ V') (ψ : V' →* ℂ_[p]ˣ)
    (hψ : ∀ m : V', (m : V) ∈ M → ψ m = 1) (N : Subgroup F) (hNn : N.Normal) (hNo : IsOpen (N : Set F))
    (hNB : N ≤ M.map V.subtype) (φN : ContinuousPadicComplexHoms p N)
    (hφN : φN ∈ Iso p N (V'.map V.subtype) (characterOnImage p V' ψ)) :
    ∃ φ : ContinuousPadicComplexHoms p M, homRestrictToNormal p M N hNB φ = φN ∧ φ ∈ Iso p M V' ψ := by
  classical
  have : Finite (F ⧸ N) := N.quotient_finite_of_isOpen hNo
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hNi : N.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  obtain ⟨_⟩ := nonempty_fintype_quotient_subgroupOf (U := M.map V.subtype) hNo
  let mC : F → ℂ_[p] := fun z => if h : z ∈ N then (φN : N → ℂ_[p]) ⟨z, h⟩ else 0
  have hmN : ∀ n : N, mC n = (φN : N → ℂ_[p]) n := fun n => dif_pos n.2
  have hmC : IsContinuousComplexPadicHomOn p N mC := by
    refine ⟨?_, fun x hx y hy => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_congr (fun n => hmN n)).2 φN.2.1
    · simp only [mC, dif_pos (N.mul_mem hx hy), dif_pos hx, dif_pos hy]
      exact φN.2.2 ⟨x, hx⟩ ⟨y, hy⟩
  have hinv : ∀ u ∈ M.map V.subtype, ∀ w ∈ N, mC (u * w * u⁻¹) = mC w := by
    intro u hu w hw
    have hc : u * w * u⁻¹ ∈ N := hNn.conj_mem w hw u
    simp only [mC, dif_pos hc, dif_pos hw]
    have := hφN ⟨u, Subgroup.map_mono hMV hu⟩ ⟨w, hw⟩ ⟨u * w * u⁻¹, hc⟩ rfl
    rw [this, characterOnImage_eq_one_of_mem_map p M V' ψ hψ _ hu]
    simp
  let c : ℂ_[p] := (Fintype.card (M.map V.subtype ⧸ N.subgroupOf (M.map V.subtype)) : ℂ_[p])
  have hc0 : c ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let f : M → ℂ_[p] := fun x => c⁻¹ * corestrictionHom p (M.map V.subtype) N mC (toMapSubtype M x)
  have hupc : Continuous (toMapSubtype M) :=
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  have hf : isContinuousHomToCp p M f := by
    refine ⟨continuous_const.mul ((cor_cont p hNo hmC).comp hupc), fun x y => ?_⟩
    show c⁻¹ * corestrictionHom p (M.map V.subtype) N mC (toMapSubtype M x * toMapSubtype M y) = _
    rw [corestrictionHom_mul p hmC]
    ring
  let φ : ContinuousPadicComplexHoms p M := ⟨f, hf⟩
  have hR : homRestrictToNormal p M N hNB φ = φN := by
    apply Subtype.ext
    funext n
    show c⁻¹ * corestrictionHom p (M.map V.subtype) N mC ⟨n, hNB n.2⟩ = (φN : N → ℂ_[p]) n
    rw [corestrictionHom_eq_card_mul p (fun u _ w hw => hNn.conj_mem w hw u) hinv ⟨n, hNB n.2⟩ n.2]
    show c⁻¹ * (c * mC n) = _
    rw [hmN, inv_mul_cancel_left₀ hc0]
  have hfN : ∀ (x : M) (h : ((x : V) : F) ∈ N), f x = (φN : N → ℂ_[p]) ⟨_, h⟩ := fun x h =>
    congrFun (congrArg Subtype.val hR) ⟨_, h⟩
  refine ⟨φ, hR, fun v x y hxy => ?_⟩
  let conj : M → M := fun z => ⟨(v : V) * z * (v : V)⁻¹, hMn.conj_mem z z.2 v⟩
  have hy : y = conj x := Subtype.ext hxy
  rw [hy]
  have key := hom_eq_zero_of_vanishes_on_preimage p (V.subtype.comp M.subtype) N hNi (fun z => f (conj z) - (ψ v : ℂ_[p]) * f z)
    (fun a b => by
      have e : conj (a * b) = conj a * conj b := Subtype.ext (by
        show (v : V) * ((a * b : M) : V) * (v : V)⁻¹ = ((v : V) * a * (v : V)⁻¹) * ((v : V) * b * (v : V)⁻¹)
        rw [Subgroup.coe_mul]
        group)
      simp only [e, hf.2]
      ring)
    (fun z hz => by
      have hz' : (((conj z : M) : V) : F) ∈ N := by
        have : (((conj z : M) : V) : F) = ((v : V) : F) * ((z : V) : F) * ((v : V) : F)⁻¹ := by
          simp [conj]
        rw [this]
        exact hNn.conj_mem _ hz _
      show f (conj z) - (ψ v : ℂ_[p]) * f z = 0
      rw [hfN _ hz', hfN _ hz]
      have := hφN (V'.equivMapOfInjective V.subtype V.subtype_injective v) ⟨_, hz⟩ ⟨_, hz'⟩ (by
        simp [conj, Subgroup.coe_equivMapOfInjective_apply])
      rw [this, characterOnImage_apply]
      exact sub_self _) x
  exact sub_eq_zero.1 key
end
end
end AbsoluteGrothendieck.WeightTowerSplitting.Sub
