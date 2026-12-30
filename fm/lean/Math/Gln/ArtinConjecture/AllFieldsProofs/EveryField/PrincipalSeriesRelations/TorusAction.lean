import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartPrincipalSeries.KoszulExactness
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PrincipalSeriesRelations.BaseFunction
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical Topology
namespace ArtinAllFieldsProofs.PrincipalSeriesBaseFunction
open CategoryTheory _root_.ArtinAllFields.EF.Sh _root_.ArtinAllFields.Cx ArtinAllFieldsProofs.ChartPrincipalSeriesMap
open _root_.ArtinAllFields.Cx.Lc
variable {p N : ℕ} [Fact p.Prime] {K R ι : Type} [Fintype ι] [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  {g : ι → Gen K} {η : ι → Polynomial R} {I : Ideal R} (X : Side p K) {δ : Fin N → (Af K)ˣ →* Rˣ}

theorem isOpen_iwahoriLevel_of_isChart (hc : IsChart p g η I) : IsOpen (iwQ p N g : Set (GA K N)) := by
  have : (iwQ p N g : Set (GA K N)) = ⋂ j, evG (g j).w ⁻¹' (iwahoriAt₂ p N g j : Set _) := by
    ext x; simp [mem_iwahoriLevel_iff_iwahoriAt]
  rw [this]
  exact isOpen_iInter_of_finite fun j => (ArtinAllFields.Loc.isOpen_iwahori₈ (tame hc j)).preimage (continuous_evalGL _)

theorem baseFn_left (hc : IsChart p g η I) (hd : ∀ i a, (δ i a : R) - 1 ∈ I) {q : GA K N} (hq : q ∈ iwQ p N g) (x : GA K N) :
    baseFn X g δ (q * x) = baseFn X g δ x := by
  simp only [baseFn_eq X hc hd, map_mul]
  exact Finset.prod_congr rfl fun j _ => phi_left (mem_iwahoriLevel_iff_iwahoriAt.1 hq j) _

theorem baseFn_tri (hc : IsChart p g η I) (hd : ∀ i a, (δ i a : R) - 1 ∈ I) {b : GA K N} {t : Fin N → (Af K)ˣ}
    (h : X.IsTri (part (pQ g) b) t) (x : GA K N) : baseFn X g δ (x * b) = baseFn X g δ x * X.wt (pQ g) δ t := by
  rw [wt_prod X hc, Units.coe_prod, baseFn_eq X hc hd, baseFn_eq X hc hd, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  obtain ⟨n, hn, e⟩ := tri_at X hc h j
  rw [map_mul, e, ← mul_assoc, phi_unip hn, phi_diag (tame hc j) (chiAt_eq_one_of_mem_dia hc hd j)]

theorem part_apply_mem_ints_of_mem_iwQ (hc : IsChart p g η I) {q : GA K N} (hq : q ∈ iwQ p N g) (i k : Fin N) :
    (part (pQ g) q).val i k ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K := fun v => by
  show Valued.v (ev v ((part (pQ g) q).val i k)) ≤ 1
  show Valued.v ((evG v (part (pQ g) q)).val i k) ≤ 1
  rw [evalGL_part]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    exact Valued.toNormedField.norm_le_one_iff.1 ((ArtinAllFields.Loc.IwahoriGroup₂.mem_maxCompact'.1 (ArtinAllFields.Loc.iwahori_le_maxCompact (tame hc j) (mem_iwahoriLevel_iff_iwahoriAt.1 hq j)) i k).1)
  · rw [Units.val_one, Matrix.one_apply]
    split_ifs <;> simp

theorem baseFn_mem (hc : IsChart p g η I) (hd : ∀ i a, (δ i a : R) - 1 ∈ I) :
    (baseFn X g δ : GA K N → Rep.trivial R Unit R) ∈ indSub (psRel X (pQ g) δ) (Rep.trivial R Unit R) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro b ⟨t, ht, hb⟩ x
    show b.2.2 * baseFn X g δ (x * b.1) = baseFn X g δ x
    rw [baseFn_tri X hc hd ht, hb, mul_left_comm, Units.inv_mul, mul_one]
  · filter_upwards [(isOpen_iwahoriLevel_of_isChart (N := N) hc).mem_nhds (one_mem _)] with x hx y
    exact baseFn_left X hc hd hx y
  · let M : Set (Matrix (Fin N) (Fin N) (Af K)) := Set.univ.pi fun _ => Set.univ.pi fun _ => (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K : Set (Af K))
    refine ⟨{x | x.val ∈ M ∧ x⁻¹.val ∈ M}, isCompact_units (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles), ?_⟩
    intro x hx
    by_contra ne
    rw [baseFn_eq X hc hd] at ne
    have k : ∀ j, ∃ s, Cell (diamondUnitSubgroup p g j) (evG (g j).w x) s := fun j => by
      by_contra kk
      exact ne (Finset.prod_eq_zero (Finset.mem_univ j) (phi_zero kk))
    choose s hs using k
    choose q hq n hn e using fun j => cell_exists (hs j)
    obtain ⟨y, hy, -⟩ := exists_lift hc.inj q
    have yQ : y ∈ iwQ p N g := mem_iwahoriLevel_iff_iwahoriAt.2 fun j => (hy j).symm ▸ hq j
    obtain ⟨b, t, ht, pb, hb⟩ := exists_tri X hc (fun j => (s j)⁻¹) (fun j => ArtinAllFields.Loc.diag (s j) * (n j)⁻¹ * (ArtinAllFields.Loc.diag (s j))⁻¹)
      (fun j => ArtinAllFields.Loc.IwahoriSchwartzHecke.unip_conj _ (ArtinAllFields.Loc.IwahoriSchwartzHecke.unip_inv (hn j)))
    have eb : part (pQ g) (x⁻¹ * part (pQ g) y) = part (pQ g) b := ga_ext fun v => by
      rw [evalGL_part, evalGL_part]
      split_ifs with h
      · obtain ⟨j, rfl⟩ := h
        rw [map_mul, map_inv, evalGL_part, if_pos (Set.mem_range_self j), hy, e j, (hb j).1, map_inv]
        group
      · rfl
    refine hx (x⁻¹ * part (pQ g) y, (), ↑(X.wt (pQ g) δ t)⁻¹) ⟨t, eb.symm ▸ ht, rfl⟩ ?_
    simp only [mul_inv_cancel_left]
    exact ⟨fun i _ k _ => part_apply_mem_ints_of_mem_iwQ hc yQ i k, fun i _ k _ => by rw [← map_inv]; exact part_apply_mem_ints_of_mem_iwQ hc (inv_mem yQ) i k⟩

theorem baseVec_val (hc : IsChart p g η I) (hd : ∀ i a, (δ i a : R) - 1 ∈ I) :
    ((baseVec X g δ).1 : GA K N → R) = baseFn X g δ := by
  rw [baseVec, dif_pos (baseFn_mem X hc hd)]

theorem baseVec_fixed (hc : IsChart p g η I) (hd : ∀ i a, (δ i a : R) - 1 ∈ I) {q : GA K N} (hq : q ∈ iwQ p N g) :
    (ps X (pQ g) δ).ρ q (baseVec X g δ) = baseVec X g δ := by
  refine Subtype.ext (funext fun y => ?_)
  show (indRho _ _ q (baseVec X g δ)).1 y = _
  rw [indRho_apply, baseVec_val X hc hd]
  exact baseFn_left X hc hd (inv_mem hq) y

theorem rho_coset (hc : IsChart p g η I) (hd : ∀ i a, (δ i a : R) - 1 ∈ I) (x : GA K N) :
    (ps X (pQ g) δ).ρ (x : GA K N ⧸ iwQ p N g).out (baseVec X g δ) = (ps X (pQ g) δ).ρ x (baseVec X g δ) := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (iwQ p N g) x
  rw [hu, map_mul, Module.End.mul_apply, baseVec_fixed X hc hd u.2]

theorem toPs_hom (hc : IsChart p g η I) (hd : ∀ i a, (δ i a : R) - 1 ∈ I) (f : GA K N ⧸ iwQ p N g →₀ R) :
    (toPs X g δ).hom f = Finsupp.linearCombination R (fun x : GA K N ⧸ iwQ p N g => (ps X (pQ g) δ).ρ x.out (baseVec X g δ)) f := by
  set L := Finsupp.linearCombination R fun x : GA K N ⧸ iwQ p N g => (ps X (pQ g) δ).ρ x.out (baseVec X g δ) with hL
  have h : ∃ φ : perm R (iwQ p N g) ⟶ ps X (pQ g) δ, ⇑φ.hom = ⇑L := by
    refine ⟨Rep.ofHom ⟨L, fun a => Finsupp.lhom_ext fun x r => ?_⟩, rfl⟩
    induction x using QuotientGroup.induction_on with | H x =>
    show L (Finsupp.mapDomain (a • ·) (Finsupp.single (x : GA K N ⧸ iwQ p N g) r)) = (ps X (pQ g) δ).ρ a (L (Finsupp.single (x : GA K N ⧸ iwQ p N g) r))
    rw [Finsupp.mapDomain_single, hL, Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul,
      MulAction.Quotient.smul_mk, rho_coset X hc hd, rho_coset X hc hd, smul_eq_mul, map_mul, Module.End.mul_apply]
  rw [toPs, lin, dif_pos h]
  exact congrFun h.choose_spec f

theorem tor_toPs (hc : IsChart p g η I) (hd : ∀ i a, (δ i a : R) - 1 ∈ I) (t : Fin N → (Af K)ˣ) :
    hk N R (iwQ p N g) (ArtinAllFields.Cx.diag t) ≫ toPs X g δ = ((∏ i, δ i (part (pQ g) (t i)) : Rˣ) : R) • toPs X g δ := by
  set c : R := ((∏ i, δ i (part (pQ g) (t i)) : Rˣ) : R) with hcdef
  set o := MulAction.orbit (iwQ p N g) ((ArtinAllFields.Cx.diag t : GA K N) : GA K N ⧸ iwQ p N g) with ho
  have fin : o.Finite := finite_orbit hc _
  have eig : ∑ᶠ y ∈ o, (ps X (pQ g) δ).ρ y.out (baseVec X g δ) = c • baseVec X g δ := by
    rw [finsum_mem_eq_finite_toFinset_sum _ fin]
    refine Subtype.ext (funext fun z => ?_)
    rw [Submodule.coe_sum, Finset.sum_apply]
    show ∑ y ∈ fin.toFinset, (indRho _ _ y.out (baseVec X g δ)).1 z = c * (baseVec X g δ).1 z
    simp only [indRho_apply, baseVec_val X hc hd]
    have step : ∀ y : GA K N ⧸ iwQ p N g, baseFn X g δ (y.out⁻¹ * z) =
        ∏ j, phi (diamondUnitSubgroup p g j) (chiAt g δ j) ((comps p N g y j).out⁻¹ * evG (g j).w z) := fun y => by
      rw [baseFn_eq X hc hd]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_mul, map_inv, comps]
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (iwahoriAt₂ p N g j) (evG (g j).w y.out)
      rw [hu, mul_inv_rev, mul_assoc, phi_left (inv_mem u.2)]
    simp only [step]
    rw [← finsum_mem_eq_finite_toFinset_sum (fun y => ∏ j, phi (diamondUnitSubgroup p g j) (chiAt g δ j) ((comps p N g y j).out⁻¹ * evG (g j).w z)) fin, ho,
      sum_orbit hc _ fun j d => phi (diamondUnitSubgroup p g j) (chiAt g δ j) (d.out⁻¹ * evG (g j).w z), baseFn_eq X hc hd, hcdef]
    simp only [localMatrix_diag_eq, phi_tor (ArtinAllFieldsProofs.ChartLocalHeckeOperators.deep hc _) (chiAt_eq_one_of_mem_dia hc hd _)]
    rw [Finset.prod_mul_distrib, ← Units.coe_prod, Finset.prod_inv_distrib, ← wt_prod X hc, wt_Q X hc, Finset.prod_inv_distrib, inv_inv]
  apply Rep.hom_ext
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun f => ?_)
  show (hk N R (iwQ p N g) (ArtinAllFields.Cx.diag t) ≫ toPs X g δ).hom f = (c • toPs X g δ).hom f
  rw [smul_ap, Rep.hom_comp, Representation.IntertwiningMap.comp_apply, toPs_hom X hc hd, toPs_hom X hc hd, hecke_iwahoriLevel_hom_apply]
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, smul_add, ha, hb]
  | single x r =>
    induction x using QuotientGroup.induction_on with | H x =>
    rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, map_smul, smul_comm]
    congr 1
    rw [ArtinAllFields.Loc.hecke_single₂ (iwQ p N g) (iwQ p N g) _ x, finsum_mem_eq_finite_toFinset_sum _ fin, map_sum,
      Finsupp.linearCombination_single, one_smul, rho_coset X hc hd, ← map_smul, ← eig, finsum_mem_eq_finite_toFinset_sum _ fin, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    induction y using QuotientGroup.induction_on with | H y =>
    rw [Finsupp.linearCombination_single, one_smul, MulAction.Quotient.smul_mk, rho_coset X hc hd, rho_coset X hc hd,
      smul_eq_mul, map_mul, Module.End.mul_apply]

end ArtinAllFieldsProofs.PrincipalSeriesBaseFunction
