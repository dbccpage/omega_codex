import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.CyclicExtension
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.FrameExistence
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.Generators
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Matrix Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.r14_3a
open ArtinGalois.ReciprocityTheoremAssembly

theorem p_nonunit (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsO p O] : (p : O) ∈ nonunits O := by
  have hinj : Function.Injective (algebraMap ℤ_[p] O) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    by_contra h
    rw [PadicInt.unitCoeff_spec h, map_mul, map_pow, map_natCast, mul_eq_zero] at hx
    rcases hx with hu | hp
    · exact ((PadicInt.unitCoeff h).isUnit.map (algebraMap ℤ_[p] O)).ne_zero hu
    · exact (Fact.out : p.Prime).ne_zero (Nat.cast_eq_zero.1 (eq_zero_of_pow_eq_zero hp))
  have : IsLocalHom (algebraMap ℤ_[p] O) :=
    RingHom.IsIntegral.isLocalHom (algebraMap_isIntegral_iff.2 inferInstance) hinj
  intro hu
  rw [← map_natCast (algebraMap ℤ_[p] O)] at hu
  exact PadicInt.prime_p.not_isUnit ((isUnit_map_iff (algebraMap ℤ_[p] O) _).1 hu)

theorem p_mem_P {p : ℕ} [Fact p.Prime] {D₀ D : Setting p} {k : PadicCoefficientRing₂ p} {m : ℕ} {X : Fam D k m}
    {ρ : Det D.GK (ZMod p) X.T} (a : AxOn D₀ X ρ) : (p : X.T) ∈ a.P := by
  rw [AxOn.P, RingHom.mem_ker, map_natCast]
  have h : (residue k.O) (p : k.O) = 0 := (residue_eq_zero_iff _).2 (p_nonunit p k.O)
  rw [← map_natCast (MvPowerSeries.C (σ := Fin D₀.d) (R := ResidueField k.O)), ← map_natCast (residue k.O), h,
    map_zero]

theorem local_of_integral {S T : Type} [CommRing S] [CommRing T] [Algebra S T] [Algebra.IsIntegral S T]
    (h : Function.Injective (algebraMap S T)) : IsLocalHom (algebraMap S T) :=
  RingHom.IsIntegral.isLocalHom (algebraMap_isIntegral_iff.2 inferInstance) h

theorem local_over {S T R : Type} [CommRing S] [CommRing T] [CommRing R] [IsLocalRing S] [IsLocalRing T]
    [IsLocalRing R] (f : S →+* T) (hf : f.IsIntegral) (g : T →+* R) (h : IsLocalHom (g.comp f)) : IsLocalHom g := by
  let := f.toAlgebra
  have : Algebra.IsIntegral S T := ⟨hf⟩
  have hc : ((maximalIdeal R).comap g).comap (algebraMap S T) = maximalIdeal S := by
    rw [RingHom.algebraMap_toAlgebra, Ideal.comap_comap]
    exact maximalIdeal_comap (g.comp f)
  have : ((maximalIdeal R).comap g).IsMaximal :=
    CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _ (hc ▸ maximalIdeal.isMaximal S)
  exact ((local_hom_TFAE g).out 1 5).2 (eq_maximalIdeal this)

theorem completeNoetherianLocal_quotient (hB : HatBasic) (hF : HatFinite) {R : Type} [CommRing R] (hR : IsCompleteNoetherianLocal₆ R) {I : Ideal R} (hI : I ≠ ⊤) :
    IsCompleteNoetherianLocal₆ (R ⧸ I) ∧ IsLocalHom (Ideal.Quotient.mk I) := by
  obtain ⟨hN, hl, hc⟩ := hR
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  have hl' : IsLocalRing (R ⧸ I) := .of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hN' : IsNoetherianRing (R ⧸ I) := isNoetherianRing_of_surjective _ _ (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  exact ⟨⟨hN', hl', ArtinGaloisProofs.FrameExistenceUniqueness.complete_of_finite (S := R) hB hF⟩,
    .of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective⟩

theorem map_nonunit {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') [IsLocalHom f] {x : R}
    (hx : x ∈ nonunits R) : f x ∈ nonunits R' := fun h => hx ((isUnit_map_iff f x).1 h)

theorem charpolyRev_map {n R R' : Type} [Fintype n] [DecidableEq n] [CommRing R] [CommRing R'] (f : R →+* R')
    (M : Matrix n n R) : (M.map f).charpolyRev = M.charpolyRev.map f := by
  rw [charpolyRev, charpolyRev, ← Polynomial.coe_mapRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.one_apply, apply_ite (Polynomial.map f)]

theorem isCont_semi {A B R R' T : Type} [TopologicalSpace T] [CommRing A] [CommRing B] [CommRing R] [CommRing R']
    [IsLocalRing A] [IsLocalRing B] [Algebra A R] [Algebra B R'] (b : A →+* B) [hb : IsLocalHom b] (F : R →+* R')
    (hF : ∀ a, F (algebraMap A R a) = algebraMap B R' (b a)) {h : T → R} (hh : IsCont A h) :
    IsCont B fun t => F (h t) := by
  let iAB : Algebra A B := b.toAlgebra
  let iAR : Algebra A R' := ((algebraMap B R').comp b).toAlgebra
  have : IsScalarTower A B R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let F' : R →ₐ[A] R' := { F with commutes' := hF }
  exact (hh.map F'.toLinearMap).extend (IsCont.jacobson_le b)

theorem isCont_extend {A X T T' : Type} [TopologicalSpace T] [TopologicalSpace T'] [CommRing A] [AddCommGroup X]
    [Module A X] {f : T' → T} (hf : IsOpenEmbedding f) (hc : IsClosed (Set.range f)) {h : T' → X}
    (hh : IsCont A h) : IsCont A (Function.extend f h 0) := by
  obtain ⟨N, g, m, c⟩ := hh
  refine ⟨N, g, fun t => ?_, fun n t => ?_⟩
  · by_cases ht : ∃ s, f s = t
    · obtain ⟨s, rfl⟩ := ht
      rw [hf.injective.extend_apply]; exact m s
    · rw [Function.extend_apply' _ _ _ ht]; exact N.zero_mem
  · by_cases ht : ∃ s, f s = t
    · obtain ⟨s, rfl⟩ := ht
      rw [← hf.map_nhds_eq, eventually_map]
      filter_upwards [c n s] with u hu
      rwa [hf.injective.extend_apply, hf.injective.extend_apply]
    · filter_upwards [hc.isOpen_compl.mem_nhds ht] with u hu
      rw [Function.extend_apply' _ _ _ ht, Function.extend_apply' _ _ _ hu]
      simp

theorem cont_of_open {A R G H ι : Type} [CommRing A] [CommRing R] [Algebra A R] [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [CompactSpace G] [Fintype ι] [DecidableEq ι]
    (f : H →* G) (hf : IsOpenEmbedding f) (r : MatRep G ι R) (hr : ∀ i j, IsCont A fun h => r (f h) i j) :
    r.Cont A := by
  intro i j
  have ho : IsOpen (f.range : Set G) := by rw [MonoidHom.coe_range]; exact hf.isOpen_range
  have : Finite (G ⧸ f.range) := Subgroup.quotient_finite_of_isOpen f.range ho
  have := Fintype.ofFinite (G ⧸ f.range)
  have hcl : IsClosed (Set.range f) := by
    rw [← MonoidHom.coe_range]; exact Subgroup.isClosed_of_isOpen _ ho
  have e : (fun g => r g i j) = fun g => ∑ q : G ⧸ f.range, ∑ l,
      r q.out i l • Function.extend f (fun h => r (f h) l j) 0 (q.out⁻¹ * g) := by
    funext g
    rw [Finset.sum_eq_single (QuotientGroup.mk g : G ⧸ f.range)]
    · obtain ⟨h, hh⟩ : (QuotientGroup.mk g : G ⧸ f.range).out⁻¹ * g ∈ f.range := by
        rw [← QuotientGroup.eq, QuotientGroup.out_eq']
      simp only [← hh, hf.injective.extend_apply, smul_eq_mul]
      rw [← Matrix.mul_apply, ← map_mul, hh, mul_inv_cancel_left]
    · intro q _ hq
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [Function.extend_apply', Pi.zero_apply, smul_zero]
      rintro ⟨h, hh⟩
      refine hq ?_
      rw [← q.out_eq', QuotientGroup.eq]
      exact ⟨h, hh⟩
    · exact fun h => (h (Finset.mem_univ _)).elim
  rw [e]
  exact .sum _ fun q _ => .sum _ fun l _ =>
    (((isCont_extend hf hcl (hr l j)).comp (continuous_const.mul continuous_id)).const_smul (r q.out i l))

theorem spans_map {G H n R R' : Type} [Group G] [Group H] [Fintype n] [DecidableEq n] [CommRing R] [CommRing R']
    (F : R →+* R') (f : H → G) (r : G →* Matrix n n R') (r' : H →* Matrix n n R) (h : Spans r')
    (e : ∀ x, r (f x) = (r' x).map F) : Spans r := by
  unfold Spans at h ⊢
  have key : ∀ x ∈ Submodule.span R (Set.range r'), x.map F ∈ Submodule.span R' (Set.range r) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact Submodule.subset_span ⟨f a, e a⟩
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.map_add _ (map_add F)]; exact add_mem hx hy
    | smul a x _ hx => rw [Matrix.map_smul' _ a _ (map_mul F)]; exact Submodule.smul_mem _ _ hx
  refine eq_top_iff.2 fun M _ => ?_
  rw [matrix_eq_sum_single M]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  have := Submodule.smul_mem _ (M i j) (key (single i j 1) (h ▸ Submodule.mem_top))
  simpa [Matrix.map_single, Matrix.smul_single] using this

theorem kernel_pol {G n R : Type} [Group G] [Fintype n] [DecidableEq n] [CommRing R] (r : G →* Matrix n n R)
    (hs : Spans r) (σ : G ≃* G) (hp : ∀ g, (r (σ g)).trace = (r g⁻¹).trace) {g : G} (hg : r g = 1) :
    r (σ g) = 1 := by
  have hi : r g⁻¹ = 1 := by
    calc r g⁻¹ = r g * r g⁻¹ := by rw [hg, one_mul]
      _ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h0 : ∀ h, ((r (σ g) - 1) * r h).trace = 0 := fun h => by
    obtain ⟨x, rfl⟩ := σ.surjective h
    rw [sub_mul, one_mul, trace_sub, ← map_mul, ← map_mul, hp, hp, _root_.mul_inv_rev, map_mul, hi, mul_one, sub_self]
  have h1 : ∀ x, ((r (σ g) - 1) * x).trace = 0 := by
    intro x
    have hx : x ∈ Submodule.span R (Set.range r) := by rw [show Submodule.span R (Set.range r) = ⊤ from hs]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨a, rfl⟩ := hx; exact h0 a
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, trace_add, hx, hy, add_zero]
    | smul a x _ hx => rw [mul_smul_comm, trace_smul, hx, smul_zero]
  refine sub_eq_zero.1 (Matrix.ext fun i j => ?_)
  simpa [Matrix.trace_mul_single] using h1 (single j i 1)

variable {p : ℕ} [Fact p.Prime]

theorem ext_refl (D : Setting p) : Ext D D :=
  ⟨rfl, le_rfl, (inf_eq_left.2 D.K_le_F).symm, rfl, fun _ _ => rfl, by simp, rfl⟩

theorem mem_K' {D D' : Setting p} (he : Ext D D') {g : 𝔾 p} : g ∈ D'.K ↔ g ∈ D.K ∧ g ∈ D'.F := by
  rw [he.K]; exact Iff.rfl

theorem N_le {D D' : Setting p} (he : Ext D D') {n : ℕ} (C : Cyc D.F (p ^ n)) (hc : C.Cuts D'.F) :
    D.N ≤ D'.N := by
  have hm : ∀ {g : 𝔾 p}, g ∈ D'.Kω ↔ g ∈ D.Kω ∧ g ∈ D'.F := by
    intro g
    rw [D'.mem_Kω, D.mem_Kω, mem_K' he, he.ω]
    tauto
  have hU : IsGalPExt p D.Kω.toSubgroup D'.Kω.toSubgroup := by
    refine ⟨D'.Kω.isOpen, fun g hg => (hm.1 hg).1, fun a ha u hu => hm.2 ⟨?_, ?_⟩, n, fun a ha => hm.2 ⟨?_, ?_⟩⟩
    · exact mul_mem (mul_mem ha (hm.1 hu).1) (inv_mem ha)
    · have haF := D.K_le_F (D.Kω_le_K ha)
      have huF := D.K_le_F (D.Kω_le_K (hm.1 hu).1)
      refine (hc.2 (⟨a, haF⟩ * ⟨u, huF⟩ * ⟨a, haF⟩⁻¹)).2 ?_
      rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
      exact (hc.2 ⟨u, huF⟩).1 (hm.1 hu).2
    · exact pow_mem ha _
    · refine (hc.2 (⟨a, D.K_le_F (D.Kω_le_K ha)⟩ ^ p ^ n)).2 ?_
      rw [map_pow]
      have : ∀ x : Multiplicative (ZMod (p ^ n)), x ^ p ^ n = 1 := fun x =>
        Multiplicative.toAdd.injective (by simp)
      exact this _
  intro x hx
  exact mem_proPKer.2 fun U hU' => D.N_le_of_isGalPExt hU.proPKer_le hU' hx

omit [Fact p.Prime] in
theorem inclusion_openEmb {K L : LimitField p} (h : L.toSubgroup ≤ K.toSubgroup) :
    IsOpenEmbedding (Subgroup.inclusion h) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_inclusion h) (Subgroup.inclusion_injective h)
    fun U hU => by
      rw [isOpen_induced_iff]
      refine ⟨Subtype.val '' U, L.isOpen.isOpenMap_subtype_val U hU, ?_⟩
      ext x
      simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun ⟨u, hu, e⟩ => ⟨u, hu, Subtype.ext e⟩, fun ⟨u, hu, e⟩ => ⟨u, hu, e ▸ rfl⟩⟩

omit [Fact p.Prime] in
theorem compact (K : LimitField p) : CompactSpace K.toSubgroup :=
  isCompact_iff_compactSpace.1 K.isClosed.isCompact

end ArtinGaloisProofs.r14_3a
