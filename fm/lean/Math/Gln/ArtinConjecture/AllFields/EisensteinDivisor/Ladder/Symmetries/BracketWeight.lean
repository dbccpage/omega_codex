import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.SymbolDerivations.Points
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.CompletedLocalRing
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.InitialPoints.Main
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Site
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Basic
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
namespace ArtinAllFieldsProofs.DerivationDualNumbers
open IsLocalRing ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EisensteinContinuation₃ ArtinAllFields.EisensteinLadder
attribute [local simp] fst_graph snd_graph

theorem der_pow {A : Type} [CommRing A] (ξ : Derivation ℤ A A) (I : Ideal A) : ∀ (k : ℕ), ∀ a ∈ I ^ (k + 1), ξ a ∈ I ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro a ha
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) (fun x y hx hy => by rw [Derivation.map_add]; exact Ideal.add_mem _ hx hy)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hx) (pow_succ' I k ▸ Ideal.mul_mem_mul hy (ih x hx))

theorem adic_facts {L : Type} [CommRing L] [IsNoetherianRing L] (J : Ideal L) :
    (∀ (r : AdicCompletion J L) (k : ℕ), ∃ l, r - algebraMap L _ l ∈ (J.map (algebraMap L (AdicCompletion J L))) ^ k) ∧
    (∀ (k : ℕ) (l : L), algebraMap L (AdicCompletion J L) l ∈ (J.map (algebraMap L (AdicCompletion J L))) ^ k → l ∈ J ^ k) ∧
    ∀ t ∈ nonZeroDivisors L, ∀ r : AdicCompletion J L, algebraMap L _ t * r = 0 → r = 0 := by
  refine ⟨fun r k => ?_, fun k l hl => ?_, fun t ht r hr => ?_⟩
  · obtain ⟨l, hl⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J k r)
    refine ⟨l, ?_⟩
    have h0 : AdicCompletion.evalₐ J k (r - algebraMap L _ l) = 0 := by
      rw [map_sub, AlgHom.commutes, ← hl]; exact sub_self _
    have h1 : AdicCompletion.eval J L k (r - algebraMap L _ l) = 0 := by
      rw [← AdicCompletion.factor_evalₐ_eq_eval J (r - algebraMap L _ l) (by simp), h0, map_zero]
    have h2 : r - algebraMap L _ l ∈ (J ^ k • ⊤ : Submodule L (AdicCompletion J L)) := by
      rw [AdicCompletion.pow_smul_top_eq_ker_eval J.fg_of_isNoetherianRing]; exact h1
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow] at h2
    exact h2
  · rw [← Ideal.map_pow] at hl
    have h := Ideal.mem_map_of_mem (AdicCompletion.evalₐ J k).toRingHom hl
    rw [Ideal.map_map, show (AdicCompletion.evalₐ J k).toRingHom.comp (algebraMap L _) = Ideal.Quotient.mk (J ^ k) from
      RingHom.ext fun l => (AdicCompletion.evalₐ J k).commutes l, Ideal.map_quotient_self, Ideal.mem_bot] at h
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← h]
    exact ((AdicCompletion.evalₐ J k).commutes l).symm
  · refine (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := AdicCompletion J L) ht) (a₂ := 0) ?_
    simp only [Algebra.smul_def, hr, mul_zero]

theorem completed_facts {A : Type} [CommRing A] [IsNoetherianRing A] (P : Ideal A) [P.IsPrime] :
    (∀ (r : CompletedLocal P) (k : ℕ), ∃ s ∉ P, ∃ a, algebraMap A _ s * r - algebraMap A _ a ∈ maximalIdeal (CompletedLocal P) ^ k) ∧
    (∀ (k : ℕ) (x : A), algebraMap A (CompletedLocal P) x ∈ maximalIdeal _ ^ k → ∃ s ∉ P, s * x ∈ P ^ k) ∧
    ∀ t : A, IsDomain A → t ≠ 0 → ∀ r : CompletedLocal P, algebraMap A _ t * r = 0 → r = 0 := by
  obtain ⟨dense, com, reg⟩ := adic_facts (maximalIdeal (Localization.AtPrime P))
  have em : maximalIdeal (CompletedLocal P) = (maximalIdeal (Localization.AtPrime P)).map (CompletedLocal.ofLoc P) :=
    AdicCompletion.maximalIdeal_eq_map (R := Localization.AtPrime P)
  refine ⟨fun r k => ?_, fun k x hx => ?_, fun t hA ht r hr => ?_⟩
  · obtain ⟨l, hl⟩ : ∃ l, r - CompletedLocal.ofLoc P l ∈ maximalIdeal (CompletedLocal P) ^ k := by
      rw [em]; exact dense r k
    obtain ⟨a, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl l
    refine ⟨s, hs, a, ?_⟩
    have e : algebraMap A (CompletedLocal P) a = algebraMap A _ s * CompletedLocal.ofLoc P (IsLocalization.mk' (Localization.AtPrime P) a ⟨s, hs⟩) := by
      rw [← CompletedLocal.ofLoc_algebraMap, ← CompletedLocal.ofLoc_algebraMap, ← map_mul]
      exact congrArg _ (IsLocalization.mk'_spec' (Localization.AtPrime P) a ⟨s, hs⟩).symm
    rw [e, ← mul_sub]
    exact Ideal.mul_mem_left _ _ hl
  · rw [em] at hx
    have h : algebraMap A (Localization.AtPrime P) x ∈ maximalIdeal (Localization.AtPrime P) ^ k :=
      com k (algebraMap A (Localization.AtPrime P) x) hx
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow,
      IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl] at h
    exact h
  · exact reg (algebraMap A _ t) (mem_nonZeroDivisors_of_ne_zero
      ((map_ne_zero_iff _ (IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors)).2 ht) |> fun h => by
        have : IsDomain (Localization.AtPrime P) := IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
        exact h) r hr

theorem finite_of_two {R M : Type} [CommRing R] [CommRing M] (g : R →+* M) (e : M) (h : ∀ x, ∃ u v, x = g u + g v * e) :
    g.Finite := by
  classical
  algebraize [g]
  refine ⟨⟨({1, e} : Finset M), Submodule.eq_top_iff'.2 fun x => ?_⟩⟩
  obtain ⟨u, v, rfl⟩ := h x
  refine Submodule.add_mem _ ?_ ?_
  · rw [show g u = u • (1 : M) by simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rw [show g v * e = v • e by simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

theorem det_quot_ne {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {k : Type} [CommRing k] [IsDomain k] {n : ℕ} (P : GPt F (n + 1) k) {v : F.Prime}
    (t : ∀ j, P.t j = 0) (one : P.x 1 = 1) (mul : ∀ g h, P.x (g * h) = groupLaw₂ P.t (P.x g) (P.x h)) (s : P.Sep v) :
    (P.quot (frob v) - 1).det ≠ 0 := by
  have e : P.χ (.last _) (frob v)⁻¹ * P.χ (.last _) (frob v) = 1 := by
    simpa [one, show P.t = 0 from funext t, triangularAlgebraMul_zero_diag, GPt.χ] using congr($(mul (frob v)⁻¹ (frob v)).y (.last _) (.last _)).symm
  rw [Matrix.det_of_upperTriangular, Finset.prod_ne_zero_iff]
  · intro i _
    have := mul_ne_zero (left_ne_zero_of_mul_eq_one e) (s (Fin.castSucc_ne_last i)).ne_zero
    rw [mul_sub, e] at this
    simpa [GPt.quot, toMat_apply, GPt.χ] using this
  · intro i j (l : j < i)
    have : wt (Fin.init P.t) i j = 0 := Finset.prod_eq_zero (Finset.mem_univ ⟨j, by omega⟩) (by simp [l, t, Fin.init])
    simp [GPt.quot, toMat_apply, this, l.ne']

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O]
  {Th : Theory E O} {n : ℕ} {A : Set (Place p)} {S : F.Lev}

theorem exists_derivation_extension_bracket_eq_mul (H : Hyp Th n) (σ : Site Th n A S) {ξ : Derivation ℤ σ.𝒜.A σ.𝒜.A} {β : σ.𝒜.A} (hξ : IsSymmetry σ.𝒜.P ξ β) :
    ∃ D : Derivation ℤ σ.Γ.C σ.Γ.C, (∀ a, D (σ.Γ.c a) = σ.Γ.c (ξ a)) ∧ (∀ f, D (σ.Γ.j f) = 0) ∧
      D (σ.Γ.diamondElement₂ σ.Γ.a) = σ.Γ.c β * σ.Γ.diamondElement₂ σ.Γ.a := by
  set P₀ := σ.𝒜.AugmentationIdealModP with hP₀
  have hP : P₀.IsPrime := σ.isPrime_I0
  obtain ⟨dA, tA, -, -⟩ := σ.notMem_ideal
  obtain ⟨dC, -⟩ := σ.domain_C
  have dC' := dC
  have hloc := σ.isLocPt
  have hS : S.IsDeep := (σ.onChain H).deep
  have hI0 : ∀ j, σ.𝒜.P.t j ∈ σ.𝒜.AugmentationIdealModP := fun j => Ideal.mem_map_of_mem _ (Ideal.subset_span (.inr ⟨j, rfl⟩))
  have ct : σ.Γ.c (σ.𝒜.P.t (.last n)) = 0 := by
    refine IsHausdorff.haus (I := maximalIdeal σ.Γ.C) inferInstance _ fun k => ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← Ideal.mem_comap, σ.Γ.comap_pow k]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have tmem : σ.𝒜.P.t (.last n) ∈ P₀ := hI0 _
  have com1 : (maximalIdeal σ.Γ.C).comap σ.Γ.c = P₀ := by
    have := σ.Γ.comap_pow 1
    rw [pow_one, pow_one, sup_eq_left.2 ((Ideal.span_singleton_le_iff_mem _).2 tmem)] at this
    exact this
  have hc (a) : IsUnit (σ.Γ.c a) ↔ a ∉ P₀ := by
    rw [← com1, Ideal.mem_comap, IsLocalRing.notMem_maximalIdeal]
  let R := CompletedLocal P₀
  let φ : σ.𝒜.A →+* R := algebraMap _ _
  obtain ⟨π, hπl, hπ⟩ := CompletedLocal.exists_lift P₀ σ.Γ.c hc
  obtain ⟨denseR, comR, regR⟩ := completed_facts P₀
  have hu : ∀ s ∉ P₀, IsUnit (φ s) := fun s h => (CompletedLocal.isUnit_iff P₀ s).2 h
  have mR (a) : φ a ∈ maximalIdeal R ↔ a ∈ P₀ := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, CompletedLocal.isUnit_iff, not_not]
  obtain ⟨DR, hDR⟩ := exists_derivation φ P₀ ξ hu (fun k x hx => by
    obtain ⟨s, hs, hsx⟩ := comR _ x hx
    have h1 : φ (ξ (s * x)) ∈ maximalIdeal R ^ k :=
      Ideal.pow_right_mono (CompletedLocal.maximalIdeal_eq P₀).ge k (Ideal.map_pow φ P₀ k ▸ Ideal.mem_map_of_mem φ (der_pow ξ P₀ k _ hsx))
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul] at h1
    have h2 := Ideal.sub_mem _ h1 (Ideal.mul_mem_right (φ (ξ s)) _ (Ideal.pow_le_pow_right k.le_succ hx))
    rw [add_sub_cancel_right] at h2
    exact (Ideal.unit_mul_mem_iff_mem _ (hu s hs)).1 h2) denseR
  obtain ⟨DC, hDC⟩ := exists_derivation σ.Γ.c P₀ ξ (fun s h => (hc s).2 h) (fun k x hx => by
    rw [← Ideal.mem_comap, σ.Γ.comap_pow] at hx ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [Derivation.map_add, Derivation.leibniz, hξ.t, if_pos rfl]
    refine Submodule.add_mem _ (Ideal.mem_sup_left (der_pow ξ P₀ k a ha)) (Ideal.mem_sup_right (Ideal.mem_span_singleton'.2 ⟨u * -β + ξ u, ?_⟩))
    simp only [smul_eq_mul]; ring) (fun r k => by
      obtain ⟨s, hs, a, h⟩ := σ.Γ.dense r k
      exact ⟨s, hs, a, h⟩)
  have comm (r : R) : DC (π r) = π (DR r) := sub_eq_zero.1 (DFunLike.congr_fun (der_eq_zero φ P₀ hu denseR π
    ((DC : σ.Γ.C →+ σ.Γ.C).comp π.toAddMonoidHom - π.toAddMonoidHom.comp (DR : R →+ R))
    (fun a b => by simp [Derivation.leibniz]; ring) fun a => sub_eq_zero.2 (show DC (π (φ a)) = π (DR (φ a)) by rw [hDR, hπ, hπ, hDC])) r)
  have ht (j) : φ (σ.𝒜.P.t j) ∈ maximalIdeal R := (mR _).2 (hI0 j)
  have hd : ∀ w ∈ S.primes, Deep w → (σ.𝒜.P.map φ).Sep w := fun w hw d i l ne => by
    have := σ.sub_notMem (g := frob w) (.inr ⟨w.place, S.mem_primes.1 hw, d.1.not_mem_pPlaces, isFrob_frob w⟩) ne
    simpa [GPt.χ, map_sub] using hu _ this
  have : HenselianRing R (maximalIdeal R) := IsAdicComplete.henselianRing R (maximalIdeal R)
  obtain ⟨xR, ⟨hxR, hoR⟩, -⟩ := hloc.existsUnique_inOrder hS (algebraMap O σ.𝒜.A) φ (maximalIdeal R) ht hd
  have hδ' := hξ.δ
  have killR := kills_chr hloc hS hxR hoR hd ξ DR hDR hξ.δ hξ.η hξ.charpoly
  have aU : σ.Γ.a ∈ S.U := σ.Γ.mem.1
  have tl := (hloc.torus_last hS hxR ht hoR aU fun w d => .inr (hd w.1 w.2 d)).1
  set t := φ (σ.𝒜.P.t (.last n)) with htdef
  set L := (σ.𝒜.P.map φ).lastTriple S σ.Γ.a with hL
  obtain ⟨r, hr⟩ := tl
  have Dt : DR t = -φ β * t := by rw [htdef, hDR, hξ.t, if_pos rfl, map_mul, map_neg]
  have DL : DR L - φ β * L = t * (2 * φ β * r - DR r) := by
    refine sub_eq_zero.1 (regR (σ.𝒜.P.t (.last n)) dA tA _ ?_)
    have := congrArg DR hr
    simp only [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz, Derivation.leibniz_pow, killR, Dt, smul_eq_mul, nsmul_eq_mul] at this
    show t * _ = 0
    linear_combination (-1 : R) * this
  have brR : σ.Γ.diamondElement₂ σ.Γ.a = π L := by
    have eP : σ.𝒜.P.map σ.Γ.c = (σ.𝒜.P.map φ).map π := by
      refine GPt.ext (funext fun j => (hπ _).symm) (funext fun g => El.ext (Matrix.ext fun i l => (hπ _).symm) (funext fun j => (hπ _).symm))
        (funext fun w => Matrix.ext fun i l => (hπ _).symm) (funext fun w => funext fun i => (hπ _).symm)
    rw [GenericLocalData.diamondElement₂, eP, hL, Tm.lastTriple_eq, Tm.lastTriple_eq, map_sum]
    refine Finset.sum_congr rfl fun v _ => Tm.term_map _ π ?_ _
    obtain w | d := hS _ (S.mem_primes.1 v.2)
    · exact .inl w
    refine .inr ?_
    rw [← residue_ne_zero_iff_isUnit, RingHom.map_det, ← Tm.map_quot]
    refine det_quot_ne _ (fun j => (residue_eq_zero_iff _).2 (ht j)) ?_ (fun g g' => ?_) ?_
    · simp [hloc.one]
    · simp only [GPt.map_x, GPt.map_t, hloc.mul, map_groupMul]
      rfl
    · intro i l ne
      have := (hd v.1 v.2 d ne).map (residue R)
      simp only [GPt.χ, GPt.map, El.map_y, Matrix.map_apply, map_sub] at this ⊢
      exact this
  have brD : DC (σ.Γ.diamondElement₂ σ.Γ.a) = σ.Γ.c β * σ.Γ.diamondElement₂ σ.Γ.a := by
    have := congrArg π DL
    rw [map_mul, htdef, hπ, ct, zero_mul, map_sub, map_mul, hπ, sub_eq_zero] at this
    rw [brR, comm, this]
  have hoC : (σ.𝒜.P.map σ.Γ.c).InOrder S (σ.Γ.x.map σ.Γ.j).chr (maximalIdeal σ.Γ.C) := σ.Γ.sends.order
  have hdC : ∀ w ∈ S.primes, Deep w → (σ.𝒜.P.map σ.Γ.c).Sep w := fun w hw d i l ne => by
    have := (hd w hw d ne).map π
    simp only [GPt.χ, GPt.map, El.map_y, Matrix.map_apply, map_sub] at this ⊢
    erw [hπ, hπ] at this
    exact this
  have killC := kills_chr hloc hS σ.Γ.sends.torus hoC hdC ξ DC hDC hξ.δ hξ.η hξ.charpoly
  have hCNL : IsCNL (TrivSqZeroExt σ.Γ.C σ.Γ.C) := isCNL_trivSqZeroExt
  have := hCNL.isLocalRing
  let i₀ : σ.Γ.C →+* TrivSqZeroExt σ.Γ.C σ.Γ.C := TrivSqZeroExt.inlHom _ _
  have ey : (σ.Γ.x.map σ.Γ.j).map (graph DC) = (σ.Γ.x.map σ.Γ.j).map i₀ := by
    refine Pt.ext_of_sub_mem (maximalIdeal _) ((IsLocalRing.mem_maximalIdeal _).2 ?_) (fun μ => (IsLocalRing.mem_maximalIdeal _).2 ?_)
      (MonoidHom.ext fun a => Units.ext ?_)
    · intro h
      have := TrivSqZeroExt.isUnit_iff_isUnit_fst.1 h
      rw [TrivSqZeroExt.fst_natCast, ← map_natCast σ.Γ.c, hc] at this
      exact this (by rw [hP₀, ← map_natCast σ.𝒜.ι]; exact Ideal.mem_map_of_mem _ (Ideal.subset_span (.inl rfl)))
    · intro h
      have := TrivSqZeroExt.isUnit_iff_isUnit_fst.1 h
      simp [Pt.map_apply, i₀] at this
    · rw [Pt.coe_chr_map, Pt.coe_chr_map]
      ext
      · simp [i₀]
      · simp only [snd_graph, TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.snd_inl, i₀]
        exact killC a
  have hgf : (graph DC).Finite := finite_of_two _ (TrivSqZeroExt.inr 1) fun x =>
    ⟨x.fst, x.snd - DC x.fst, by ext <;> simp⟩
  have hgl : IsLocalHom (graph DC) := isLocalHom_graph DC
  have hon : Th.IsPointOfSheet (σ.Γ.x.map σ.Γ.j) := H.one.on_map (σ.onChain H).large σ.Γ.sheet.on σ.Γ.near_chain.1
  have hon' : Th.IsPointOfSheet ((σ.Γ.x.map σ.Γ.j).map (graph DC)) :=
    H.one.on_map (σ.onChain H).large hon (hon.near.map_finite hgf)
  have lift := σ.Γ.sheet.lift _ ((((graph DC)).comp σ.Γ.j).comp σ.Γ.x) hon' (fun z hz => by
    simp only [Ideal.mem_comap, RingHom.comp_apply] at hz ⊢
    rw [IsLocalRing.mem_maximalIdeal] at hz ⊢
    exact fun u => hz ((u.map σ.Γ.j).map (graph DC)))
  have uq := lift.unique (y₁ := (graph DC).comp σ.Γ.j) (y₂ := i₀.comp σ.Γ.j) rfl ey.symm
  refine ⟨DC, hDC, fun f => ?_, brD⟩
  simpa [i₀] using congrArg TrivSqZeroExt.snd (RingHom.congr_fun uq f)

end ArtinAllFieldsProofs.DerivationDualNumbers
