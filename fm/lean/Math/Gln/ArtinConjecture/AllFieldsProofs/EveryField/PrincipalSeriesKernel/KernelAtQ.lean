import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PrincipalSeriesKernel.LevelProduct
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartPrincipalSeries.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Topology
namespace ArtinAllFieldsProofs.PrincipalSeriesInjectivity
open CategoryTheory _root_.ArtinAllFields.EF.Sh _root_.ArtinAllFields.Cx
open _root_.ArtinAllFields.Cx.Lc
open _root_.ArtinAllFields.Loc.IwahoriSchwartzHecke (Meets mk_eq meets_unip meets_diag meets_smul unip_tri tri_diag)
open ArtinAllFieldsProofs.ChartPrincipalSeriesMap (pQ baseFn baseVec toPs)
open ArtinSoluble.Z.K.Ad (ev_ext)

section Loc
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {F : Type} [NormedField F] [IsUltrametricDist F] [ProperSpace F]
  {Λ : Type} [CommRing Λ] {U : Subgroup Fˣ}

theorem principalSeriesFun_iwahori_mul (hU : ArtinAllFields.Loc.IsTame U) (χ : (ι → Fˣ) →* Λˣ) (hχ : ∀ t, (∀ i, t i ∈ U) → χ t = 1) {a : GL ι F}
    (ha : a ∈ ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal ι U) (g : GL ι F) : psF U χ (a * g) = psF U χ g := by
  have e : ∀ t, Meets (a * g * ArtinAllFields.Loc.diag t) ((1 : GL ι F) : GL ι F ⧸ ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal ι U) ↔ Meets (g * ArtinAllFields.Loc.diag t) ((1 : GL ι F) : GL ι F ⧸ ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal ι U) := fun t => by
    have : a⁻¹ • ((1 : GL ι F) : GL ι F ⧸ ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal ι U) = ((1 : GL ι F) : GL ι F ⧸ ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal ι U) := by
      refine mk_eq.2 ⟨a⁻¹, inv_mem ha, ?_⟩
      simp
    conv_rhs => rw [← this, meets_smul, inv_inv, ← mul_assoc]
  by_cases h : ∃ t, Meets (g * ArtinAllFields.Loc.diag t) ((1 : GL ι F) : GL ι F ⧸ ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal ι U)
  · obtain ⟨t, ht⟩ := h
    rw [principalSeriesFun_eq_of_meets hU χ hχ ht, principalSeriesFun_eq_of_meets hU χ hχ ((e t).2 ht)]
  · rw [psF, psF, dif_neg h, dif_neg fun ⟨t, ht⟩ => h ⟨t, (e t).1 ht⟩]

theorem tri_eq {b : GL ι F} (hb : b.val.BlockTriangular id) {s : ι → Fˣ} (hs : ∀ i, b.val i i = s i) :
    ∃ n ∈ ArtinAllFields.Loc.unip ι F, b = ArtinAllFields.Loc.diag s * n := by
  refine ⟨(ArtinAllFields.Loc.diag s)⁻¹ * b, ?_, by group⟩
  have dT : ((ArtinAllFields.Loc.diag s)⁻¹ : GL ι F).val.BlockTriangular id := by
    rw [← map_inv, ArtinAllFields.Loc.IwahoriSchwartzHecke.diag_val]; exact Matrix.blockTriangular_diagonal _
  refine ⟨fun i j h => ?_, fun i => ?_⟩
  · rw [Units.val_mul]; exact (dT.mul hb) h
  · rw [Units.val_mul, tri_diag dT hb, ← map_inv, ArtinAllFields.Loc.IwahoriSchwartzHecke.diag_val]
    simp [hs]

theorem principalSeriesFun_mul_blockTriangular (hU : ArtinAllFields.Loc.IsTame U) (χ : (ι → Fˣ) →* Λˣ) (hχ : ∀ t, (∀ i, t i ∈ U) → χ t = 1) {b : GL ι F}
    (hb : b.val.BlockTriangular id) {s : ι → Fˣ} (hs : ∀ i, b.val i i = s i) (g : GL ι F) :
    psF U χ (g * b) = ((χ s)⁻¹ : Λˣ) * psF U χ g := by
  obtain ⟨n, hn, rfl⟩ := tri_eq hb hs
  have e : ∀ t, Meets (g * (ArtinAllFields.Loc.diag s * n) * ArtinAllFields.Loc.diag t) ((1 : GL ι F) : GL ι F ⧸ ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal ι U) ↔
      Meets (g * ArtinAllFields.Loc.diag (s * t)) ((1 : GL ι F) : GL ι F ⧸ ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal ι U) := fun t => by
    rw [← meets_unip (g := g * ArtinAllFields.Loc.diag (s * t)) (ArtinAllFields.Loc.IwahoriSchwartzHecke.unip_conj' t hn), map_mul]
    simp only [mul_assoc, mul_inv_cancel_left]
  by_cases h : ∃ t, Meets (g * ArtinAllFields.Loc.diag t) ((1 : GL ι F) : GL ι F ⧸ ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal ι U)
  · obtain ⟨t, ht⟩ := h
    rw [principalSeriesFun_eq_of_meets hU χ hχ ht, principalSeriesFun_eq_of_meets hU χ hχ (t := s⁻¹ * t) ((e _).2 (by simpa using ht)), map_mul, map_inv, Units.val_mul]
  · rw [psF, psF, dif_neg h, dif_neg fun ⟨t, ht⟩ => h ⟨_, (e t).1 ht⟩, mul_zero]

end Loc

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {ι : Type} {g : ι → Gen K}
variable {R : Type} [CommRing R] [Algebra ℤ_[p] R] {N : ℕ}

variable (g) in
def localTorusCharacterAtPrime (δ : Fin N → (Af K)ˣ →* Rˣ) (j : ι) : (Fin N → (LF g j)ˣ) →* Rˣ :=
  ∏ i, (δ i).comp ((ui (g j).w).comp (Pi.evalMonoidHom _ i))

theorem localTorusCharacterAtPrime_apply (δ : Fin N → (Af K)ˣ →* Rˣ) (j : ι) (t : Fin N → (LF g j)ˣ) : localTorusCharacterAtPrime g δ j t = ∏ i, δ i (ui (g j).w (t i)) := by
  simp [localTorusCharacterAtPrime]

theorem isTri_inv {X : Side p K} {b : GA K N} {t : Fin N → (Af K)ˣ} (h : X.IsTri b t) : X.IsTri b⁻¹ t⁻¹ := by
  obtain ⟨m, e⟩ := (BorelIwasawa.isTri_iff_tor X).1 h
  refine (BorelIwasawa.isTri_iff_tor X).2 ⟨inv_mem m, ?_⟩
  have := map_inv (BorelIwasawa.tor X) (⟨b, m⟩ : BorelIwasawa.borel₂ N K)
  rw [e] at this
  exact this

structure Tame (p : ℕ) [Fact p.Prime] (X : Side p K) (g : ι → Gen K) (δ : Fin N → (Af K)ˣ →* Rˣ) [Algebra ℤ_[p] R] : Prop where
  inj : Function.Injective fun j => (g j).w
  notMem : ∀ j, (g j).w ∉ X.P
  deep : ∀ j, ArtinAllFields.Loc.IsDeep R (LocalPowerUnitsAt p g j)
  chi : ∀ j t, (∀ i, t i ∈ LocalPowerUnitsAt p g j) → localTorusCharacterAtPrime g δ j t = 1
  eps : ∀ j (x : (LF g j)ˣ), eps p X.P R (ui (g j).w x) = 1 ∧ eps p X.Pᶜ R (ui (g j).w x) = 1

variable [Fintype ι] {X : Side p K} {δ : Fin N → (Af K)ˣ →* Rˣ}

theorem localMatrix_diag (v : Pl K) (t : Fin N → (Af K)ˣ) :
    evG v (ArtinAllFields.Cx.diag t) = ArtinAllFields.Loc.diag fun i => evU v (t i) := by
  refine Units.ext ?_
  rw [val_evalGL, Lc.map_diag, ArtinAllFields.Loc.IwahoriSchwartzHecke.diag_val]; rfl

theorem Tame.wt_eq (h : Tame p X g δ) (t : Fin N → (Af K)ˣ) :
    X.wt (pQ g) δ t = (∏ j, localTorusCharacterAtPrime g δ j fun i => evU (g j).w (t i))⁻¹ := by
  have e1 : ∀ (S : Set (Pl K)), (∀ j x, _root_.ArtinAllFields.Cx.eps p S R (ui (g j).w x) = 1) → ∀ i, _root_.ArtinAllFields.Cx.eps p S R (part (pQ g) (t i)) = 1 := fun S hS i => by
    rw [part_prod h.inj, map_prod]; exact Finset.prod_eq_one fun j _ => hS j _
  simp only [localTorusCharacterAtPrime_apply, Side.wt, MonoidHom.finsetProd_apply, MonoidHom.comp_apply, Pi.evalMonoidHom_apply, MonoidHom.inv_apply,
    MonoidHom.mul_apply, MonoidHom.pow_apply, e1 _ fun j x => (h.eps j x).1, e1 _ fun j x => (h.eps j x).2, one_pow, mul_one]
  rw [Finset.prod_inv_distrib, Finset.prod_comm]
  refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
  rw [part_prod h.inj, map_prod]

theorem Tame.tri (h : Tame p X g δ) {b : GA K N} {t : Fin N → (Af K)ˣ} (hb : X.IsTri (part (pQ g) b) t) (j : ι) :
    (evG (g j).w b).val.BlockTriangular id ∧ ∀ i, (evG (g j).w b).val i i = (evU (g j).w (t i) : LF g j) := by
  have e : ∀ i k, k ≤ i → (evG (g j).w b).val i k = (evG (g j).w (ArtinAllFields.Cx.diag t)).val i k := fun i k hik => by
    have := congrArg (ev (g j).w) (hb i k hik)
    have e1 : evG (g j).w (part (pQ g) b) = evG (g j).w b := by rw [evalGL_part, if_pos ⟨j, rfl⟩]
    have e2 : evG (g j).w (X.nat (ArtinAllFields.Cx.diag t)) = evG (g j).w (ArtinAllFields.Cx.diag t) := by rw [evalGL_nat, if_neg (h.notMem j)]
    rw [← e1, ← e2]
    exact this
  refine ⟨fun i k (hik : k < i) => ?_, fun i => ?_⟩
  · rw [e i k hik.le, localMatrix_diag, ArtinAllFields.Loc.IwahoriSchwartzHecke.diag_val, Matrix.diagonal_apply_ne _ hik.ne']
  · rw [e i i le_rfl, localMatrix_diag, ArtinAllFields.Loc.IwahoriSchwartzHecke.diag_val, Matrix.diagonal_apply_eq]

theorem Tame.baseFn_eq (h : Tame p X g δ) (x : GA K N) :
    baseFn X g δ x = ∏ j, psF (LocalPowerUnitsAt p g j) (localTorusCharacterAtPrime g δ j) (evG (g j).w x) := by
  have hT := fun j => (h.deep j).toIsTame
  by_cases ex : ∃ (q b : GA K N) (t : Fin N → (Af K)ˣ), q ∈ iwQ p N g ∧ X.IsTri (part (pQ g) b) t ∧ x = q * b
  · rw [baseFn, dif_pos ex]
    have key : ∀ (q b : GA K N) (t : Fin N → (Af K)ˣ), q ∈ iwQ p N g → X.IsTri (part (pQ g) b) t → x = q * b →
        (X.wt (pQ g) δ t : R) = ∏ j, psF (LocalPowerUnitsAt p g j) (localTorusCharacterAtPrime g δ j) (evG (g j).w x) := by
      rintro q b t hq hb rfl
      rw [h.wt_eq, ← Finset.prod_inv_distrib, Units.coe_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      obtain ⟨h1, h2⟩ := h.tri hb j
      have hm : Meets (evG (g j).w q * ArtinAllFields.Loc.diag (1 : Fin N → (LF g j)ˣ)) ((1 : GL (Fin N) (LF g j)) : LocalIwahoriCosetsAt p g N j) :=
        ⟨1, ArtinAllFields.Loc.IwahoriSchwartzHecke.unip_one, mk_eq.2 ⟨_, mem_iwahoriLevel_iff_localPowerUnits.1 hq j, by simp⟩⟩
      rw [map_mul, principalSeriesFun_mul_blockTriangular (hT j) _ (h.chi j) h1 h2, principalSeriesFun_eq_of_meets (hT j) _ (h.chi j) hm, map_one, Units.val_one, mul_one]
    obtain ⟨hq, hb, e⟩ := ex.choose_spec.choose_spec.choose_spec
    exact key _ _ _ hq hb e
  · rw [baseFn, dif_neg ex]
    by_contra ne
    have hall : ∀ j, ∃ t, Meets (evG (g j).w x * ArtinAllFields.Loc.diag t) ((1 : GL (Fin N) (LF g j)) : LocalIwahoriCosetsAt p g N j) := fun j => by
      by_contra hj
      exact ne (Finset.prod_eq_zero (Finset.mem_univ j) (by rw [psF, dif_neg hj])).symm
    choose t ht using hall
    choose n hn hm using ht
    obtain ⟨b, hb, hb'⟩ := exists_puts h.inj fun j => (ArtinAllFields.Loc.diag (t j) * n j)⁻¹
    refine ex ⟨x * b⁻¹, b, fun i => ∏ j, ui (g j).w (t j i)⁻¹, mem_iwahoriLevel_iff_localPowerUnits.2 fun j => ?_, fun i k hik => ev_ext fun v => ?_, by group⟩
    · obtain ⟨c, hc, e⟩ := mk_eq.1 (hm j)
      rw [one_mul] at e
      rw [map_mul, map_inv, hb, inv_inv, ← mul_assoc, e]
      exact hc
    · change (evG v (part (pQ g) b)).val i k = (evG v (X.nat (ArtinAllFields.Cx.diag _))).val i k
      rw [evalGL_part, evalGL_nat, localMatrix_diag]
      by_cases hv : ∃ j, (g j).w = v
      · obtain ⟨j, rfl⟩ := hv
        rw [if_pos ⟨j, rfl⟩, if_neg (h.notMem j), hb]
        simp only [localComponent_prod_singleIdele h.inj fun j => (t j _)⁻¹]
        have dT : (ArtinAllFields.Loc.diag (t j)⁻¹ : GL (Fin N) (LF g j)).val.BlockTriangular id := by
          rw [ArtinAllFields.Loc.IwahoriSchwartzHecke.diag_val]; exact Matrix.blockTriangular_diagonal _
        have nT := unip_tri (ArtinAllFields.Loc.IwahoriSchwartzHecke.unip_inv (hn j))
        rw [mul_inv_rev, ← map_inv, Units.val_mul]
        rcases eq_or_lt_of_le hik with rfl | lt
        · rw [tri_diag nT dT, (ArtinAllFields.Loc.IwahoriSchwartzHecke.unip_inv (hn j)).2, one_mul]
          rfl
        · rw [(nT.mul dT) lt, ArtinAllFields.Loc.IwahoriSchwartzHecke.diag_val, Matrix.diagonal_apply_ne _ lt.ne']
      · have ne' : ∀ j, v ≠ (g j).w := fun j e => hv ⟨j, e.symm⟩
        simp only [localComponent_prod_singleIdele_of_ne (fun j => (t j _)⁻¹) ne']
        rw [if_neg fun ⟨j, e⟩ => hv ⟨j, e⟩, show (fun _ : Fin N => (1 : (v.adicCompletion K)ˣ)) = 1 from rfl, map_one]
        split_ifs <;> simp

theorem isOpen_iwahoriLevel_of_tame (h : Tame p X g δ) : IsOpen (iwQ p N g : Set (GA K N)) := by
  have e : (iwQ p N g : Set (GA K N)) = ⋂ j, evG (g j).w ⁻¹' (ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal (Fin N) (LocalPowerUnitsAt p g j) : Set (GL (Fin N) (LF g j))) := by
    ext a; simp [mem_iwahoriLevel_iff_localPowerUnits]
  rw [e]
  exact isOpen_iInter_of_finite fun j => (ArtinAllFields.Loc.isOpen_iwahori₈ (h.deep j).toIsTame).preimage (continuous_evalGL _)

theorem Tame.baseFn_left (h : Tame p X g δ) {a : GA K N} (ha : a ∈ iwQ p N g) (x : GA K N) :
    baseFn X g δ (a * x) = baseFn X g δ x := by
  rw [h.baseFn_eq, h.baseFn_eq]
  exact Finset.prod_congr rfl fun j _ => by rw [map_mul, principalSeriesFun_iwahori_mul (h.deep j).toIsTame _ (h.chi j) (mem_iwahoriLevel_iff_localPowerUnits.1 ha j)]

theorem Tame.baseFn_mem (h : Tame p X g δ) : baseFn X g δ ∈ indSub (psRel X (pQ g) δ) (Rep.trivial R Unit R) := by
  refine ⟨?_, ?_, (cong 1 K N : Set (GA K N)), isCompact_cong, fun a ha => ?_⟩
  · rintro ⟨b, u, r⟩ ⟨t, hb, hr⟩ a
    change r • baseFn X g δ (a * b) = baseFn X g δ a
    simp only at hr
    rw [hr, h.baseFn_eq, h.baseFn_eq, h.wt_eq, inv_inv, Units.coe_prod, smul_eq_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    obtain ⟨h1, h2⟩ := h.tri hb j
    rw [map_mul, principalSeriesFun_mul_blockTriangular (h.deep j).toIsTame _ (h.chi j) h1 h2, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  · filter_upwards [(isOpen_iwahoriLevel_of_tame h).mem_nhds (one_mem _)] with a ha x
    exact h.baseFn_left ha x
  · by_contra ne
    have ex : ∃ (q b : GA K N) (t : Fin N → (Af K)ˣ), q ∈ iwQ p N g ∧ X.IsTri (part (pQ g) b) t ∧ a = q * b := by
      by_contra ex
      exact ne (by rw [baseFn, dif_neg ex])
    obtain ⟨q, b, t, hq, hb, rfl⟩ := ex
    refine ha ((q * b)⁻¹ * part (pQ g) q, (), ((X.wt (pQ g) δ t⁻¹)⁻¹ : Rˣ)) ⟨t⁻¹, ?_, rfl⟩ ?_
    · change X.IsTri (part (pQ g) ((q * b)⁻¹ * part (pQ g) q)) t⁻¹
      rw [show part (pQ g) ((q * b)⁻¹ * part (pQ g) q) = (part (pQ g) b)⁻¹ by
        rw [map_mul, map_inv, map_mul, part_part, Set.inter_self]; group]
      exact isTri_inv hb
    · change q * b * ((q * b)⁻¹ * part (pQ g) q) ∈ (cong 1 K N : Set (GA K N))
      rw [mul_inv_cancel_left]
      refine HeckeOperators.mem_one.2 fun v => ?_
      rw [evalGL_part]
      split_ifs with hv
      · obtain ⟨j, rfl⟩ := hv
        rw [HeckeOperators.Dvr.mem_K']
        have := ArtinAllFields.Loc.mem_maxCompact.1 (ArtinAllFields.Loc.iwahori_le_maxCompact (h.deep j).toIsTame (mem_iwahoriLevel_iff_localPowerUnits.1 hq j))
        simpa [HeckeOperators.Dvr.IsIntegralMatrix₁₅, HeckeOperators.Dvr.IsIntegralVector₉, HeckeOperators.valuationRing_valuation, Valued.toNormedField.norm_le_one_iff] using
          And.intro (fun i k => (this i k).1) fun i k => (this i k).2
      · exact one_mem _

theorem Tame.baseVec_val (h : Tame p X g δ) : (baseVec X g δ).1 = baseFn X g δ := by
  rw [baseVec, dif_pos h.baseFn_mem]

theorem Tame.toPs_apply (h : Tame p X g δ) (c : perm R (iwQ p N g)) (a : GA K N) :
    ((toPs X g δ).hom c).1 a = Finsupp.linearCombination R (fun x : GA K N ⧸ iwQ p N g => baseFn X g δ (x.out⁻¹ * a)) c := by
  let v := baseVec X g δ
  let f : (GA K N ⧸ iwQ p N g →₀ R) →ₗ[R] ps X (pQ g) δ := Finsupp.linearCombination R fun x => (ps X (pQ g) δ).ρ x.out v
  have fix' : ∀ b ∈ iwQ p N g, (ps X (pQ g) δ).ρ b v = v := fun b hb => Subtype.ext (funext fun y => by
    change v.1 (b⁻¹ * y) = v.1 y
    rw [h.baseVec_val]
    exact h.baseFn_left (inv_mem hb) y)
  have eqv : ∀ b, f ∘ₗ (perm R (iwQ p N g)).ρ b = (ps X (pQ g) δ).ρ b ∘ₗ f := fun b => Finsupp.lhom_ext' fun x => LinearMap.ext_ring (by
    change f (Finsupp.mapDomain (b • ·) (Finsupp.single x 1)) = (ps X (pQ g) δ).ρ b (f (Finsupp.single x 1))
    simp only [f, Finsupp.mapDomain_single, Finsupp.linearCombination_single, one_smul]
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨⟨u, hu⟩, eu⟩ := QuotientGroup.mk_out_eq_mul (iwQ p N g) x
    obtain ⟨⟨u', hu'⟩, eu'⟩ := QuotientGroup.mk_out_eq_mul (iwQ p N g) (b * x)
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, eu, eu', map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      Module.End.mul_apply, fix' u hu, fix' u' hu'])
  have ex : ∃ φ : perm R (iwQ p N g) ⟶ ps X (pQ g) δ, ⇑φ.hom = ⇑f := ⟨Rep.ofHom ⟨f, eqv⟩, rfl⟩
  have e : (toPs X g δ).hom c = f c := by
    rw [toPs, ArtinAllFields.EF.Sh.lin, dif_pos ex]; exact congrFun ex.choose_spec c
  rw [e]
  clear e
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' h1 h2 => rw [map_add, map_add, ← h1, ← h2]; rfl
  | single x r =>
    simp only [f, Finsupp.linearCombination_single]
    change r • v.1 (x.out⁻¹ * a) = r • _
    rw [h.baseVec_val]

theorem Tame.mem_of_toPs (h : Tame p X g δ) (M : Submodule R (perm R (iwQ p N g)))
    (hM : ∀ j (t : Fin N → (LF g j)ˣ) c,
      ArtinAllFields.Loc.hk R (iwQ p N g) (iwQ p N g) (HeckeOperators.put (g j).w (ArtinAllFields.Loc.diag t)) c - (localTorusCharacterAtPrime g δ j t : R) • c ∈ M)
    {c : perm R (iwQ p N g)} (hc : (toPs X g δ).hom c = 0) : c ∈ M := by
  have hT := fun j => (h.deep j).toIsTame
  choose P hP hP0 using fun j => exists_retr (h.deep j) (localTorusCharacterAtPrime g δ j) (h.chi j)
  let e : perm R (iwQ p N g) →ₗ[R] (∀ j, LocalIwahoriCosetsAt p g N j) →₀ R := Finsupp.lmapDomain R R qsplit
  have einj : Function.Injective e := Finsupp.mapDomain_injective qsplit_injective
  suffices e c ∈ M.map e from by
    obtain ⟨d, hd, ed⟩ := this
    exact einj ed ▸ hd
  refine mem_of_kernel (fun j (x : LocalIwahoriCosetsAt p g N j) y => psF (LocalPowerUnitsAt p g j) (localTorusCharacterAtPrime g δ j) (x.out⁻¹ * y)) P (fun j => relχ (LocalPowerUnitsAt p g j) (localTorusCharacterAtPrime g δ j))
    hP hP0 _ (fun y => ?_) _ fun j x a ha => ?_
  · obtain ⟨a, ha, -⟩ := exists_puts h.inj y
    have := congrArg (fun f : ps X (pQ g) δ => f.1 a) hc
    simp only [h.toPs_apply] at this
    change Finsupp.linearCombination R _ (Finsupp.mapDomain qsplit c) = 0
    rw [Finsupp.linearCombination_mapDomain]
    refine Eq.trans (LinearMap.congr_fun (congrArg (Finsupp.linearCombination R) (funext fun x => ?_)) c) this
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    rw [Function.comp_apply, h.baseFn_eq]
    refine Finset.prod_congr rfl fun j _ => ?_
    obtain ⟨⟨u, hu⟩, eu⟩ := QuotientGroup.mk_out_eq_mul (iwQ p N g) x
    obtain ⟨⟨u', hu'⟩, eu'⟩ := QuotientGroup.mk_out_eq_mul (ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal (Fin N) (LocalPowerUnitsAt p g j)) (evG (g j).w x)
    simp only [qsplit_mk, eu, eu', map_mul, map_inv, mul_inv_rev, mul_assoc, ha]
    rw [principalSeriesFun_iwahori_mul (hT j) _ (h.chi j) (inv_mem hu'), principalSeriesFun_iwahori_mul (hT j) _ (h.chi j) (inv_mem (mem_iwahoriLevel_iff_localPowerUnits.1 hu j))]
  · change a ∈ Submodule.comap (Finsupp.lmapDomain R R (Function.update x j)) (M.map e)
    revert a ha
    change relχ (LocalPowerUnitsAt p g j) (localTorusCharacterAtPrime g δ j) ≤ _
    refine iSup_le fun t => ?_
    rintro _ ⟨b, rfl⟩
    induction b using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add b b' h1 h2 => rw [map_add]; exact add_mem h1 h2
    | single y r =>
      rw [← Finsupp.smul_single_one y r, map_smul]
      refine Submodule.smul_mem _ _ ⟨_, hM j t (Finsupp.single (qsplit_surjective h.inj (Function.update x j y)).choose 1), ?_⟩
      have hx := (qsplit_surjective (p := p) (N := N) h.inj (Function.update x j y)).choose_spec
      change Finsupp.mapDomain qsplit _ = Finsupp.mapDomain (Function.update x j) ((_ : Module.End R _) _)
      rw [Finsupp.mapDomain_sub, mapDomain_qsplit_hecke_single_prime h.inj hT, Finsupp.mapDomain_smul, Finsupp.mapDomain_single, hx, Function.update_self,
        show Function.update (Function.update x j y) j = Function.update x j from funext fun _ => Function.update_idem .., LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Finsupp.mapDomain_sub,
        Finsupp.mapDomain_smul, Finsupp.mapDomain_single]
      rfl

end ArtinAllFieldsProofs.PrincipalSeriesInjectivity
