import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.LargestProLQuotient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.FreeProLGroups.HomomorphismCount
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.MarkedExtensions.NormalisersSurjective
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.TsenAndLineGroup

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Chi)
variable (l : ℕ) [Fact l.Prime]

theorem co_chi {k : Type} [Field k] [CharZero k] {σ : AbsGaloisGroup₂ k} {j a : ℕ} (h : Chi σ (l ^ j) a) :
    ∃ t : ℤ_[l], (a : ℤ_[l]) = (chi l k σ : ℤ_[l]) + (l ^ j : ℕ) • t := by
  have hp : 0 < l ^ j := pow_pos (Fact.out : l.Prime).pos j
  have : NeZero (l ^ j) := ⟨hp.ne'⟩
  have h1 : Chi σ (l ^ j) (PadicInt.toZModPow j (chi l k σ : ℤ_[l])).val := fun ζ hζ =>
    cyclotomicCharacter.spec l (MulSemiringAction.toRingAut (AbsGaloisGroup₂ k) (Kb k) σ) ζ hζ
  have h2 : ((a : ℕ) : ZMod (l ^ j)) = ((PadicInt.toZModPow j (chi l k σ : ℤ_[l])).val : ℕ) :=
    AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions.chi_eq (M := ⟨l ^ j, hp⟩) h h1
  rw [ZMod.natCast_zmod_val] at h2
  have h3 : (a : ℤ_[l]) - (chi l k σ : ℤ_[l]) ∈ RingHom.ker (PadicInt.toZModPow j : ℤ_[l] →+* ZMod (l ^ j)) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, h2, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h3
  obtain ⟨t, ht⟩ := h3
  exact ⟨t, by rw [nsmul_eq_mul, Nat.cast_pow, ← ht]; ring⟩

theorem co_quo : Quo_Cut l := by
  intro k _ _ E _ _ _ _ _ _ pr m x hc hs hPre hMk
  have := co_cpt hc
  have hN := co_nrm l pr.ker
  have hcl : IsClosed (ProLResidual l pr.ker : Set E) := co_cls l (isClosed_eq hc continuous_const : IsClosed {e : E | pr e = 1})
  have hT : T2Space (E ⧸ ProLResidual l pr.ker) := inferInstance
  have hD := AbsoluteGrothendieck.CurveSurfaceGroup.totallyDisconnectedSpace_quotient_of_isClosed₄ _ hcl
  let pr₁ : E ⧸ ProLResidual l pr.ker →* AbsGaloisGroup₂ k := QuotientGroup.lift _ pr fun e he => ((co_mem l).1 he).1
  have hpr : ∀ e : E, pr₁ (e : E ⧸ ProLResidual l pr.ker) = pr e := fun _ => rfl
  have c1 : Continuous pr₁ := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 hc
  have := co_cpt c1
  let q : pr.ker →* pr₁.ker := ((QuotientGroup.mk' _).comp pr.ker.subtype).codRestrict pr₁.ker fun f => f.2
  have hq : ∀ f : pr.ker, (q f : E ⧸ ProLResidual l pr.ker) = ((f : E) : E ⧸ ProLResidual l pr.ker) := fun _ => rfl
  have qc : Continuous q := continuous_induced_rng.2 (QuotientGroup.continuous_mk.comp continuous_subtype_val)
  have qs : Function.Surjective q := by
    rintro ⟨y, hy⟩
    obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨⟨e, hy⟩, rfl⟩
  have qk : ∀ f : pr.ker, q f = 1 ↔ ∀ V : Subgroup pr.ker, isOpenNormalPowIndex l V → f ∈ V := fun f => by
    rw [Subtype.ext_iff, hq, OneMemClass.coe_one, QuotientGroup.eq_one_iff, co_mem]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨f.2, h⟩⟩
  have hP : ProP l pr₁.ker := proP_of_surjective_of_kills l qc qs fun a => (qk a).2
  refine ⟨hN, hT, hD, pr₁, fun c => q ⟨x c.castSucc, hPre.1 _⟩, hpr, fun _ => rfl,
    ⟨c1, fun σ => (hs σ).elim fun e h => ⟨e, h⟩, fun e₁ c => ?_⟩, hP, fun P _ _ hPl a => ?_⟩
  · obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective e₁
    obtain ⟨f, hf, h⟩ := hMk e c.castSucc
    obtain ⟨ex, he, he1⟩ := AbsoluteGrothendieck.PuncturedLineInertia.proPPadicPowers_holds₂ l pr₁.ker (q ⟨x c.castSucc, hPre.1 _⟩) hP
    refine ⟨q ⟨f, hf⟩, ex, he, he1, Subtype.ext (mul_inv_eq_one.1 (by_contra fun hne => ?_))⟩
    obtain ⟨N₁, n1, n2, n3⟩ := exists_open_normal_subset (isOpen_compl_singleton (x := _)) (Set.mem_compl_singleton_iff.2 (Ne.symm hne))
    refine n3 (a := _) ?_ rfl
    have n4 : IsOpen (N₁.comap (QuotientGroup.mk' (ProLResidual l pr.ker)) : Set E) := n2.preimage QuotientGroup.continuous_mk
    have : Finite (E ⧸ N₁.comap (QuotientGroup.mk' (ProLResidual l pr.ker))) := Subgroup.quotient_finite_of_isOpen _ n4
    obtain ⟨a, ha⟩ := AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions.gr_chi (pr e) ⟨(N₁.comap (QuotientGroup.mk' (ProLResidual l pr.ker))).index,
      Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite⟩
    have h1 := h _ (n1.comap _) n4 a ha
    obtain ⟨j, hj⟩ := hP (N₁.subgroupOf pr₁.ker) (n2.preimage continuous_subtype_val) inferInstance
    have hd : l ^ j ∣ (N₁.comap (QuotientGroup.mk' (ProLResidual l pr.ker))).index := by
      rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _), ← hj]
      exact Subgroup.relIndex_dvd_index_of_normal N₁ pr₁.ker
    obtain ⟨t, ht⟩ := co_chi l (AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions.chi_dvd ha hd)
    have h2 : ex (Multiplicative.ofAdd t) ^ l ^ j ∈ N₁.subgroupOf pr₁.ker := hj ▸ Subgroup.pow_index_mem _ _
    have h3 : q ⟨x c.castSucc, hPre.1 _⟩ ^ a =
        ex (Multiplicative.ofAdd t) ^ l ^ j * ex (Multiplicative.ofAdd (chi l k (pr e) : ℤ_[l])) := by
      rw [← he1, ← map_pow ex, ← map_pow ex, ← map_mul ex, ← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_add, nsmul_one, ht, add_comm]
    have h4 := N₁.mul_mem (Subgroup.mem_comap.1 h1) (Subgroup.mem_subgroupOf.1 h2)
    have h5 := congrArg Subtype.val h3
    rw [Subgroup.coe_mul, Subgroup.coe_pow, hq] at h5
    convert h4 using 1
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply, hq, hq, hpr]
    simp only [map_mul, map_inv, map_pow, QuotientGroup.mk'_apply]
    rw [h5]; group; rfl
  · obtain ⟨t, ⟨t1, t2⟩, tu⟩ := hPre.2.2 P (Fin.snoc a (List.ofFn a).prod⁻¹) (by
      rw [List.ofFn_succ', List.prod_concat]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_inv_cancel])
    obtain ⟨s, s1, s2⟩ := co_fac l qc qs (fun a => (qk a).1) hPl t t1
    refine ⟨s, ⟨s1, fun i => by rw [s2, t2, Fin.snoc_castSucc]⟩, fun s' ⟨h1, h2⟩ => ?_⟩
    have e : s'.comp q = t := tu _ ⟨h1.comp_continuous qc, fun c hx => by
      refine Fin.lastCases (motive := fun c => ∀ hx : x c ∈ pr.ker,
        (s'.comp q) ⟨x c, hx⟩ = (Fin.snoc a (List.ofFn a).prod⁻¹ : Fin (m + 3) → P) c) (fun hx => ?_) (fun i hx => ?_) c hx
      · rw [Fin.snoc_last]
        have p1 : (List.ofFn fun c : Fin (m + 3) => (⟨x c, hPre.1 c⟩ : pr.ker)).prod = 1 := by
          apply Subtype.ext
          rw [Subgroup.val_list_prod, List.map_ofFn]
          exact hPre.2.1
        have p2 := congrArg (s'.comp q) p1
        rw [List.ofFn_succ', List.prod_concat, map_mul, map_one, map_list_prod, List.map_ofFn] at p2
        have p3 : ((s'.comp q) ∘ fun i : Fin (m + 2) => (⟨x i.castSucc, hPre.1 _⟩ : pr.ker)) = a := funext h2
        rw [p3] at p2
        exact eq_inv_of_mul_eq_one_right p2
      · rw [Fin.snoc_castSucc]; exact h2 i⟩
    ext y
    obtain ⟨f, rfl⟩ := qs y
    rw [s2, ← e]; rfl

end AbsoluteGrothendieck.GenusZeroProLGluing
