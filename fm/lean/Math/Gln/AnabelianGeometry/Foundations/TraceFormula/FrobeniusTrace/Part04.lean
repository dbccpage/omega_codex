import Gln.AnabelianGeometry.Foundations.TraceFormula.CocycleTrace.Part01
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR LocalFrobenius ComapCoprimePartFixed Corestriction₂ CocycleTracePart01
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {H H₁ : Subgroup (GK K)} {Z : ValuationSubringSet K} {d n : ℕ}
  {f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} {F g a : GK K} {s : ClosureValuationSubring K}
theorem coset_eq_of_act_act_eq (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hT : IsUnramifiedNormalTower p H H₁ Z f F n) (hs : IsPlaceOff Z s) (a b : GeometricGaloisSubgroup₇ p H) (hg : g ∈ GeometricGaloisSubgroup₇ p H₁) (e : act g (act a s) = act b s) :
    (a : GeometricGaloisSubgroup₇ p H ⧸ (GeometricGaloisSubgroup₇ p H₁).subgroupOf (GeometricGaloisSubgroup₇ p H)) = b := by
  have := geometricSubgroup_subgroupOf_normal hT
  have m := (b⁻¹ * (⟨g, ge_mono hT.2.1 hg⟩ * a)).2
  have k : b⁻¹ * (⟨g, ge_mono hT.2.1 hg⟩ * a) ∈ (GeometricGaloisSubgroup₇ p H₁).subgroupOf (GeometricGaloisSubgroup₇ p H) :=
    ge_of m (hT.2.2.2.1 ⟨m.1, mem_inertiaOff_of_geometric_of_act_eq hB hs m (by
      show act (b.1⁻¹ * (g * a.1)) s = s
      rw [act_mul, act_mul, e, act_inv])⟩)
  rw [QuotientGroup.eq.2 k, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (⟨g, ge_mono hT.2.1 hg⟩ : GeometricGaloisSubgroup₇ p H)).2 hg, one_mul]
theorem exists_mul_out_coset_eq (hT : IsUnramifiedNormalTower p H H₁ Z f F n) (a : GeometricGaloisSubgroup₇ p H) :
    ∃ g ∈ GeometricGaloisSubgroup₇ p H₁, g * (a : GeometricGaloisSubgroup₇ p H ⧸ (GeometricGaloisSubgroup₇ p H₁).subgroupOf (GeometricGaloisSubgroup₇ p H)).out.1 = a := by
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul ((GeometricGaloisSubgroup₇ p H₁).subgroupOf (GeometricGaloisSubgroup₇ p H)) a
  exact ⟨_, (geometricSubgroup_subgroupOf_normal hT).conj_mem _ h⁻¹.2 a, by rw [e]; simp⟩
theorem finsum_tv_eq_finsum_relIndex_mul_tv (h1 : E1) (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hT : IsUnramifiedNormalTower p H H₁ Z f F n) : {o : PlaceOrbitQuotient (GeometricGaloisSubgroup₇ p H) | HasFrobeniusDegreeOff p H Z n o.out}.Finite ∧
    {o : PlaceOrbitQuotient (GeometricGaloisSubgroup₇ p H₁) | HasFrobeniusDegreeOff p H Z n o.out}.Finite ∧ ∑ᶠ (o : PlaceOrbitQuotient (GeometricGaloisSubgroup₇ p H₁)) (_ : HasFrobeniusDegreeOff p H Z n o.out), tv p H f n o.out =
      ∑ᶠ (o : PlaceOrbitQuotient (GeometricGaloisSubgroup₇ p H)) (_ : HasFrobeniusDegreeOff p H Z n o.out), ((GeometricGaloisSubgroup₇ p H₁).relIndex (GeometricGaloisSubgroup₇ p H) : PadicAlgClosure₃ l) * tv p H f n o.out := by
  have hT' := isUnramifiedNormalTower_refl hT
  have hR := hT.2.2.2.2.2.1
  obtain ⟨r', F', hC⟩ := cs hB hT'.1
  have hf := (main h1 hB hT'.1 hR hT.2.2.2.2.2.2.2.1 hC).1
  have := geometricSubgroup_quotient_finite hT
  have := Fintype.ofFinite (GeometricGaloisSubgroup₇ p H ⧸ (GeometricGaloisSubgroup₇ p H₁).subgroupOf (GeometricGaloisSubgroup₇ p H))
  refine ⟨hf, finsum_places_eq_finsum_weighted _ _ (fun g hg => hasFrobeniusDegreeOff_act hB hR g (ge_le hg)) (fun _ => (GeometricGaloisSubgroup₇ p H₁).relIndex (GeometricGaloisSubgroup₇ p H)) (fun o ho => ⟨Finset.univ.image
    fun q : GeometricGaloisSubgroup₇ p H ⧸ (GeometricGaloisSubgroup₇ p H₁).subgroupOf (GeometricGaloisSubgroup₇ p H) => mk (GeometricGaloisSubgroup₇ p H₁) (act q.out.1 o.out), fun o' => ?_, ?_⟩) hf⟩
  · rw [Finset.mem_image]
    refine ⟨fun ⟨q, _, h⟩ => h ▸ orbit_mk_out_mk_act_out (ge_mono hT.2.1) q.out.2 o, fun h => ?_⟩
    obtain ⟨g, hg, e⟩ := (mk_eq' o).1 h
    obtain ⟨b, hb, e'⟩ := exists_mul_out_coset_eq hT ⟨g, hg⟩
    exact ⟨_, Finset.mem_univ _, (mk_eq o').2 ⟨b, hb, by rw [← act_mul, e', e]⟩⟩
  · rw [Finset.card_image_of_injective _ fun a b h => ?_, Finset.card_univ, ← Nat.card_eq_fintype_card]; rfl
    obtain ⟨g, hg, e⟩ := orbit_mk_eq_iff_exists_act.1 h
    simpa using coset_eq_of_act_act_eq hB hT ho.1 _ _ hg e
theorem frobeniusTrace_three_of_fundamentalIdentity (h1 : E1) : T3 := by
  intro l p _ ka K _ _ _ hB H H₁ Z d f F n hT
  obtain ⟨a1, a2, a3⟩ := finsum_tv_eq_finsum_relIndex_mul_tv h1 hB hT
  have := geometricSubgroup_quotient_finite hT
  have := Fintype.ofFinite (GeometricGaloisSubgroup₇ p H ⧸ (GeometricGaloisSubgroup₇ p H₁).subgroupOf (GeometricGaloisSubgroup₇ p H))
  have e : ∀ q : GeometricGaloisSubgroup₇ p H ⧸ (GeometricGaloisSubgroup₇ p H₁).subgroupOf (GeometricGaloisSubgroup₇ p H), fs p H₁ Z f (q.out.1 * F) =
      ∑ o ∈ a2.toFinset, if ∃ g, Kf p H₁ (q.out.1 * F) o.out g then tv p H f n o.out else 0 := fun q => by
    rw [fs_eq hB (isUnramifiedNormalTower_mul_of_geometric hT q.out.2), ← Finset.sum_filter, ← finsum_mem_finset_eq_sum]
    refine finsum_congr fun o => finsum_congr_Prop (propext ?_) fun _ => rfl
    rw [Finset.mem_filter, a2.mem_toFinset]
    exact ⟨fun ⟨h, g, k⟩ => ⟨⟨h, _, kf_fr hB (isUnramifiedNormalTower_mul_of_geometric hT q.out.2) h.1 k⟩, g, k⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun q _ => e q, Finset.sum_comm, fs_self hB (isUnramifiedNormalTower_refl hT)]
  refine (congrArg _ (finsum_mem_eq_finite_toFinset_sum _ a1)).trans ?_
  rw [Finset.mul_sum]
  refine (finsum_mem_eq_finite_toFinset_sum _ a1).symm.trans (a3.symm.trans ((finsum_mem_eq_finite_toFinset_sum _ a2).trans
    (Finset.sum_congr rfl fun o ho => ?_)))
  obtain ⟨hs, g, hg, k⟩ := (isPlaceOff_fixed_iff_hasFrobeniusDegreeOff hB (isUnramifiedNormalTower_refl hT)).2 (a2.mem_toFinset.1 ho)
  obtain ⟨b, hb, e'⟩ := exists_mul_out_coset_eq hT ⟨g, hg⟩
  refine Eq.symm ((Finset.sum_eq_single ((⟨g, hg⟩ : GeometricGaloisSubgroup₇ p H) : GeometricGaloisSubgroup₇ p H ⧸ (GeometricGaloisSubgroup₇ p H₁).subgroupOf (GeometricGaloisSubgroup₇ p H)) (fun q _ hq => if_neg fun ⟨c, hc, k'⟩ => hq ?_) (by simp)).trans
    (if_pos ⟨b, hb, by rw [← mul_assoc, e', k]⟩))
  rw [← coset_eq_of_act_act_eq hB hT (of_act F hs) q.out ⟨g, hg⟩ hc (by rw [← act_mul _ F, ← act_mul, ← act_mul, k, k']), QuotientGroup.out_eq']
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
