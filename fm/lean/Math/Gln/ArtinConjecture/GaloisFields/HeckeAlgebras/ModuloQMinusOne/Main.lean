import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ModuloQMinusOne.OrbitsConvolution
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.f44
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem integralGL_or_parahoric_cases {i : ℕ} {J : Subgroup (GL (Fin n) x.K)}
    (h : J ∈ ({RamanujanSelberg.KO x.v n, J1g i} : Set (Subgroup (GL (Fin n) x.K)))) :
    (∃ k, J = J1g k) ∧ ((J : Set (G x n)) = RamanujanSelberg.KO x.v n ∨ (J : Set (G x n)) = J1 i) := by
  rcases h with rfl | rfl
  · exact ⟨⟨0, parahoricSubgroup_zero.symm⟩, Or.inl rfl⟩
  · exact ⟨⟨i, rfl⟩, Or.inr (coe_parahoricSubgroup i)⟩

variable {B : Type} [CommRing B]

theorem bij (hB : Bruhat) {i : ℕ} {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) {J' J : Subgroup (GL (Fin n) x.K)}
    (hJ' : J' ∈ ({RamanujanSelberg.KO x.v n, J1g i} : Set (Subgroup (GL (Fin n) x.K))))
    (hJ : J ∈ ({RamanujanSelberg.KO x.v n, J1g i} : Set (Subgroup (GL (Fin n) x.K)))) :
    (∀ f : GL (Fin n) x.K → B, BiInv J' J f → HasFiniteCosetSupport J f → (∀ y, Mono ϖ y → f y = 0) → f = 0) ∧
    (∀ f' : GL (Fin n) x.K → B, (∀ y u u', Mono ϖ y → Mono ϖ u → Mono ϖ u' → u ∈ J → u' ∈ J' → f' (u' * y * u) = f' y) →
      Set.Finite {h : ↥(MonomialSubgroup (x := x) (n := n) ϖ) ⧸ J.subgroupOf (MonomialSubgroup ϖ) |
        f' ((Quotient.out h : ↥(MonomialSubgroup (x := x) (n := n) ϖ)) : GL (Fin n) x.K) ≠ 0} →
      ∃ f, BiInv J' J f ∧ HasFiniteCosetSupport J f ∧ ∀ y, Mono ϖ y → f y = f' y) := by
  obtain ⟨⟨k', rfl⟩, hs'⟩ := integralGL_or_parahoric_cases hJ'
  obtain ⟨⟨k, rfl⟩, hs⟩ := integralGL_or_parahoric_cases hJ
  obtain ⟨hex, heq⟩ := hB x n i ϖ hϖ _ _ hs hs'
  refine ⟨fun f hf _ h0 => funext fun g => ?_, fun f' hf' hfin => ?_⟩
  · obtain ⟨y, u, u', hy, hu, hu', rfl⟩ := hex g
    rw [hf y u hu u' hu', h0 y hy, Pi.zero_apply]
  choose Y U U' hY hU hU' hg using hex
  have key : ∀ g y u u', Mono ϖ y → u ∈ J1g k → u' ∈ J1g k' → g = u' * y * u → f' (Y g) = f' y := by
    intro g y u u' hy hu hu' h
    have e : Y g = ((U' g)⁻¹ * u') * y * (u * (U g)⁻¹) :=
      calc Y g = (U' g)⁻¹ * (U' g * Y g * U g) * (U g)⁻¹ := by group
        _ = (U' g)⁻¹ * (u' * y * u) * (U g)⁻¹ := by rw [← hg g, ← h]
        _ = _ := by group
    obtain ⟨a, a', ha, ha', hma, hma', h2⟩ := (heq y (Y g) hy (hY g)).1
      ⟨u * (U g)⁻¹, (U' g)⁻¹ * u', mul_mem hu (inv_mem (hU g)), mul_mem (inv_mem (hU' g)) hu', e⟩
    rw [h2]; exact hf' y a a' hy hma hma' ha ha'
  have hbi : BiInv (J1g k') (J1g k) fun g => f' (Y g) := fun g j hj j' hj' => by
    refine key _ (Y g) (U g * j) (j' * U' g) (hY g) (mul_mem (hU g) hj) (mul_mem hj' (hU' g)) ?_
    conv_lhs => rw [hg g]
    group
  have hres : ∀ y, Mono ϖ y → f' (Y y) = f' y := fun y hy =>
    key y y 1 1 hy (one_mem _) (one_mem _) (by simp)
  refine ⟨fun g => f' (Y g), hbi, ?_, hres⟩
  refine Set.Finite.subset (hfin.biUnion fun c _ => orbit_fin (parahoricSubgroup_le k') (isOpen_parahoricSubgroup k)
    ((Quotient.out c : ↥(MonomialSubgroup (x := x) (n := n) ϖ)) : G x n)) fun h hh => ?_
  simp only [Set.mem_ofPred_eq] at hh
  set g := Quotient.out h with hgdef
  let c : ↥(MonomialSubgroup (x := x) (n := n) ϖ) ⧸ (J1g k).subgroupOf (MonomialSubgroup ϖ) :=
    QuotientGroup.mk ⟨Y g, mem_monomialGroup.2 (hY g)⟩
  obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul ((J1g k).subgroupOf (MonomialSubgroup ϖ)) ⟨Y g, mem_monomialGroup.2 (hY g)⟩
  have hc : ((Quotient.out c : ↥(MonomialSubgroup (x := x) (n := n) ϖ)) : G x n) = Y g * (j.1 : G x n) :=
    congrArg Subtype.val hj
  refine Set.mem_iUnion₂.2 ⟨c, ?_, ⟨⟨U' g, hU' g⟩, ?_⟩⟩
  · show f' _ ≠ 0
    have := hf' (Y g) (j.1 : G x n) 1 (hY g) (mem_monomialGroup.1 j.1.2) (Mono.one ϖ) j.2 (one_mem _)
    rw [one_mul] at this
    rw [hc, this]; exact hh
  · show (QuotientGroup.mk (U' g * _) : G x n ⧸ J1g k) = h
    rw [hc, ← QuotientGroup.out_eq' h, ← hgdef, ← mul_assoc,
      QuotientGroup.mk_mul_of_mem _ (show ((j.1 : G x n)) ∈ J1g k from j.2)]
    conv_rhs => rw [hg g, QuotientGroup.mk_mul_of_mem _ (hU g)]

theorem conv_eq {i1 k i3 : ℕ} {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) (hq : (x.q : B) = 1)
    {f g : G x n → B} (hf : BiInv (J1g i1) (J1g k) f) (hg : BiInv (J1g k) (J1g i3) g) (hfs : HasFiniteCosetSupport (J1g k) f)
    {y : G x n} (hy : Mono ϖ y) :
    conv (J1g k) f g y = monomialConvolution ϖ (J1g k) f g y := by
  let F : G x n ⧸ J1g (x := x) (n := n) k → B := fun h => f (Quotient.out h) * g ((Quotient.out h)⁻¹ * y)
  have F_mk : ∀ a : G x n, F (QuotientGroup.mk a) = f a * g (a⁻¹ * y) := fun a => by
    obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul (J1g (x := x) (n := n) k) a
    show f _ * g (_⁻¹ * y) = _
    rw [hj]
    congr 1
    · simpa using hf a j.1 j.2 1 (one_mem _)
    · simpa [mul_assoc] using hg (a⁻¹ * y) 1 (one_mem _) (j.1⁻¹) (inv_mem j.2)
  have F_inv : ∀ (t : Fin n → (O x)ˣ) h, F (D t • h) = F h := fun t h => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective h
    obtain ⟨t', ht'⟩ := D_conj hy t⁻¹
    show F (QuotientGroup.mk (D t * a)) = _
    rw [F_mk, F_mk]
    congr 1
    · simpa using hf a 1 (one_mem _) (D t) (D_mem t i1)
    · rw [show (D t * a)⁻¹ * y = 1 * (a⁻¹ * y) * D t' by
        rw [_root_.mul_inv_rev, ← map_inv, one_mul, mul_assoc, mul_assoc, ht']]
      exact hg (a⁻¹ * y) (D t') (D_mem t' i3) 1 (one_mem _)
  let ι : ↥(MonomialSubgroup (x := x) (n := n) ϖ) ⧸ (J1g k).subgroupOf (MonomialSubgroup ϖ) → G x n ⧸ J1g (x := x) (n := n) k :=
    fun c => QuotientGroup.mk ((Quotient.out c : ↥(MonomialSubgroup (x := x) (n := n) ϖ)) : G x n)
  have hι : Function.Injective ι := fun c c' e => by
    have e' := QuotientGroup.eq.1 e
    rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c', QuotientGroup.eq]
    exact Subgroup.mem_subgroupOf.2 e'
  have hr : monomialConvolution ϖ (J1g k) f g y = ∑ᶠ h ∈ Set.range ι, F h := by
    rw [finsum_mem_range hι]
    exact finsum_congr fun c => (F_mk _).symm
  have hs : (Function.support F).Finite := hfs.subset fun h hh h0 => hh (by simp [F, h0])
  have hl : conv (J1g k) f g y = ∑ h ∈ hs.toFinset, F h := finsum_eq_sum F hs
  have hzero : ∑ h ∈ hs.toFinset.filter (fun h => h ∉ Set.range ι), F h = 0 := by
    refine sum_inv_zero hϖ hq F F_inv _ (fun h hh t => ?_) (fun a ha => ?_)
    · simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Function.mem_support] at hh ⊢
      refine ⟨by rw [F_inv]; exact hh.1, fun ⟨c, hc⟩ => hh.2 ?_⟩
      obtain ⟨t', ht'⟩ := D_conj (mem_monomialGroup.1 (Quotient.out c).2) t⁻¹
      refine ⟨c, ?_⟩
      have e : D t⁻¹ • ι c = h := by rw [hc, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
      rw [← e]
      show ι c = QuotientGroup.mk (D t⁻¹ * _)
      rw [ht', QuotientGroup.mk_mul_of_mem _ (D_mem t' k)]
    · rintro ⟨w, hw, hwa⟩
      refine (Finset.mem_filter.1 ha).2 ⟨QuotientGroup.mk ⟨w, mem_monomialGroup.2 hw⟩, ?_⟩
      obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul ((J1g k).subgroupOf (MonomialSubgroup ϖ)) ⟨w, mem_monomialGroup.2 hw⟩
      show (QuotientGroup.mk ((Quotient.out _ : ↥(MonomialSubgroup (x := x) (n := n) ϖ)) : G x n) : G x n ⧸ J1g k) = _
      rw [hj, Subgroup.coe_mul, QuotientGroup.mk_mul_of_mem _ (show ((j.1 : G x n)) ∈ J1g k from j.2), QuotientGroup.eq]
      exact hwa
  rw [hr, finsum_mem_eq_sum_filter F _ hs, hl,
    ← Finset.sum_filter_add_sum_filter_not hs.toFinset (fun h => h ∈ Set.range ι) F, hzero, add_zero]

end ArtinGaloisProofs.f44

namespace ArtinGalois.ParahoricJacquetModule
open ArtinGaloisProofs.f44

theorem heckeRestrictionBijectiveOfBruhat_holds : ArtinGalois.ParahoricJacquetModule.HeckeRestrictionBijectiveOfBruhat := by
  intro hB x n i ϖ hϖ _ B _ hq
  refine ⟨fun J' hJ' J hJ => bij hB hϖ hJ' hJ, ?_⟩
  intro J1' h1 J2' h2 J3' h3 f g hf hg hfs _ y hy
  obtain ⟨⟨i1, rfl⟩, -⟩ := integralGL_or_parahoric_cases h1
  obtain ⟨⟨k, rfl⟩, -⟩ := integralGL_or_parahoric_cases h2
  obtain ⟨⟨i3, rfl⟩, -⟩ := integralGL_or_parahoric_cases h3
  exact conv_eq hϖ hq hf hg hfs hy

end ArtinGalois.ParahoricJacquetModule
