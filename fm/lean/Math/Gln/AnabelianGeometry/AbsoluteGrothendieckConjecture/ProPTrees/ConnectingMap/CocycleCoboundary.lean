import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ConnectingMap.TwistedExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ConnectingMap.LocallyConstantInvariance

namespace AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem isLocallyConstant_quotient_mk_of_isOpen₄ {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (U : Subgroup F)
    [U.Normal] (hU : IsOpen (U : Set F)) : IsLocallyConstant (fun x : F => (x : F ⧸ U)) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨(fun z => x⁻¹ * z) ⁻¹' (U : Set F), hU.preimage (continuous_const.mul continuous_id),
    by simp [U.one_mem], fun z hz => ?_⟩
  rw [QuotientGroup.eq]
  have := U.inv_mem hz
  simpa [mul_inv_rev] using this

theorem coboundaryOfRelatorCentralPartZero_holds : CoboundaryOfRelatorCentralPartZero p := by
  intro F _ _ _ _ _ _ g a b hP hS n m hn β hβ hν
  subst hn
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨hlc, hn1, hn2, hcoc⟩ := hβ
  obtain ⟨U, hUo, hUn, hU⟩ := exists_openNormal_invariant_of_isLocallyConstant_prod (fun q : F × F => β q.1 q.2) hlc
  haveI := hUn
  let Q := F ⧸ U
  let βq : Q → Q → ZMod (p ^ m) := fun x y => Quotient.liftOn₂' x y (fun x y => β x y)
    (fun x y x' y' hx hy => by
      rw [QuotientGroup.leftRel_apply] at hx hy
      have e1 : x' = x * (x⁻¹ * x') := by group
      have e2 : y' = y * (y⁻¹ * y') := by group
      show β x y = β x' y'
      rw [e1, e2]
      exact (hU x y _ hx _ hy).symm)
  have hβq : ∀ x y : F, βq (x : Q) (y : Q) = β x y := fun _ _ => rfl
  have q1 : ∀ x : Q, βq 1 x = 0 := by
    intro x; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    rw [← QuotientGroup.mk_one, hβq, hn1]
  have q2 : ∀ x : Q, βq x 1 = 0 := by
    intro x; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    rw [← QuotientGroup.mk_one, hβq, hn2]
  have qc : ∀ x y z : Q, βq x y + βq (x * y) z = βq y z + βq x (y * z) := by
    intro x y z
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hβq, hβq, hβq, hβq, hcoc]
  letI G := cocycleExtensionGroup₂ βq q1 q2 qc
  haveI hQf : Finite Q := Subgroup.quotient_finite_of_isOpen U hUo
  haveI : Finite (CocycleExtension₂ βq) := inferInstanceAs (Finite (Q × ZMod (p ^ m)))
  obtain ⟨e, he⟩ := hP U hUo hUn
  have hcQ : Nat.card Q = p ^ e := by rw [← he]; rfl
  have hpQ : IsPGroup p Q := IsPGroup.of_card hcQ
  have hpG : IsPGroup p (CocycleExtension₂ βq) := by
    apply IsPGroup.of_card (n := e + m)
    show Nat.card (Q × ZMod (p ^ m)) = _
    rw [Nat.card_prod, hcQ, Nat.card_zmod, pow_add]
  let π : F →* Q := QuotientGroup.mk' U
  have hrelF := hS.2.1
  have hrelF' : (List.ofFn fun i => (a i : F) * (b i : F) * (a i : F)⁻¹ * (b i : F)⁻¹).prod = 1 := by
    have := congrArg (⊤ : Subgroup F).subtype hrelF
    rw [map_list_prod, List.map_ofFn, map_one] at this
    have e : (fun i => (a i : F) * (b i : F) * (a i : F)⁻¹ * (b i : F)⁻¹) =
        ((⊤ : Subgroup F).subtype ∘ fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹) := by
      funext i; simp
    rw [e]; exact this
  have hrelQ : (List.ofFn fun i => π (a i) * π (b i) * (π (a i))⁻¹ * (π (b i))⁻¹).prod = 1 := by
    have := congrArg π hrelF'
    rw [map_list_prod, List.map_ofFn, map_one] at this
    have e : (fun i => π (a i) * π (b i) * (π (a i))⁻¹ * (π (b i))⁻¹) =
        (π ∘ fun i => (a i : F) * (b i : F) * (a i : F)⁻¹ * (b i : F)⁻¹) := by
      funext i; simp
    rw [e]; exact this
  have hνq : relatorCentralPart βq (fun i => π (a i)) (fun i => π (b i)) = 0 := by
    rw [nu_hom π β βq (fun x y => rfl)]; exact hν
  have hrelG : (List.ofFn fun i => cocycleExtensionLift βq (π (a i)) * cocycleExtensionLift βq (π (b i)) *
      (cocycleExtensionLift βq (π (a i)))⁻¹ * (cocycleExtensionLift βq (π (b i)))⁻¹).prod = 1 := by
    rw [prod_commutators_cocycleExtensionLift βq q1 q2 qc, hrelQ, hνq]; rfl
  obtain ⟨t, ⟨htlc, hta, htb⟩, -⟩ := hS.2.2 (CocycleExtension₂ βq) hpG (fun i => cocycleExtensionLift βq (π (a i)))
    (fun i => cocycleExtensionLift βq (π (b i))) hrelG
  let pr : CocycleExtension₂ βq →* Q := MonoidHom.mk' (fun x : CocycleExtension₂ βq => cocycleExtensionFst x) (fun _ _ => rfl)
  let π0 : (⊤ : Subgroup F) →* Q := π.comp (⊤ : Subgroup F).subtype
  have huq := (hS.2.2 Q hpQ (fun i => π (a i)) (fun i => π (b i)) hrelQ).unique
    (y₁ := pr.comp t) (y₂ := π0)
    ⟨by rw [MonoidHom.coe_comp]; exact htlc.comp _, fun i => by simp [pr, hta, cocycleExtensionLift, cocycleExtensionFst], fun i => by simp [pr, htb, cocycleExtensionLift, cocycleExtensionFst]⟩
    ⟨(isLocallyConstant_quotient_mk_of_isOpen₄ U hUo).comp_continuous continuous_subtype_val, fun i => rfl, fun i => rfl⟩
  have ht1 : ∀ x : (⊤ : Subgroup F), cocycleExtensionFst (t x) = ((x : F) : Q) := by
    intro x; exact congrArg (fun f : (⊤ : Subgroup F) →* Q => f x) huq
  refine ⟨fun x => - cocycleExtensionSnd (t ⟨x, trivial⟩), ?_, fun x y => ?_⟩
  · exact (htlc.comp fun e : CocycleExtension₂ βq => - cocycleExtensionSnd e).comp_continuous
      (Continuous.subtype_mk continuous_id _)
  · have hm := t.map_mul ⟨x, trivial⟩ ⟨y, trivial⟩
    have h2 := congrArg cocycleExtensionSnd hm
    have h3 : cocycleExtensionSnd (t ⟨x, trivial⟩ * t ⟨y, trivial⟩) = cocycleExtensionSnd (t ⟨x, trivial⟩) +
        cocycleExtensionSnd (t ⟨y, trivial⟩) + βq (cocycleExtensionFst (t ⟨x, trivial⟩)) (cocycleExtensionFst (t ⟨y, trivial⟩)) := rfl
    rw [h3, ht1, ht1] at h2
    have e : (⟨x, trivial⟩ : (⊤ : Subgroup F)) * ⟨y, trivial⟩ = ⟨x * y, trivial⟩ := rfl
    rw [e] at h2
    show β x y = -_ + -_ - -_
    rw [hβq] at h2
    linear_combination (-1 : ZMod (p ^ m)) * h2
end
end AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap
