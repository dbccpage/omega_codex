import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.LefschetzCongruence.HomologyModPowers
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.LefschetzCongruence.Trace
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.LefschetzCongruence.Reduction
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.FreeComplexes
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinAllFieldsProofs.LefschetzTraceCongruence
open CategoryTheory Opposite IsLocalRing ArtinAllFields.Tr

variable {W : Type} [CommRing W] {C P : ModuleComplexCategory W}

theorem cocycle_exact {i : ℕ} (h : Subsingleton ((coh W (i + 1)).obj (op C))) (ξ : C.X (i + 1) →ₗ[W] W)
    (hξ : ∀ z, ξ ((C.d (i + 2) (i + 1)).hom z) = 0) :
    ∃ η : C.X i →ₗ[W] W, ∀ z, ξ z = η ((C.d (i + 1) i).hom z) := by
  have hK : ((cochains W).obj (op C)).ExactAt (i + 1) := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    haveI : Subsingleton (((cochains W).obj (op C)).homology (i + 1)) := h
    exact ModuleCat.isZero_of_subsingleton _
  rw [HomologicalComplex.exactAt_iff' _ i (i + 1) (i + 2) (CochainComplex.prev_nat_succ i) (CochainComplex.next ℕ (i + 1)),
    ShortComplex.moduleCat_exact_iff] at hK
  obtain ⟨η, hη⟩ := hK (ModuleCat.ofHom ξ : C.X (i + 1) ⟶ ModuleCat.of W W) (by
    show C.d (i + 2) (i + 1) ≫ ModuleCat.ofHom ξ = 0
    ext z; exact hξ z)
  change C.d (i + 1) i ≫ η = ModuleCat.ofHom ξ at hη
  exact ⟨η.hom, fun z => (congrArg (fun f => f.hom z) hη).symm⟩

section DVR
variable [IsDomain W] [IsDiscreteValuationRing W] [∀ i, Module.Free W (C.X i)] {π : W}

theorem zero_of_coh (hπ : Irreducible π) {i : ℕ} (h1 : Subsingleton ((coh W (i + 1)).obj (op C)))
    (h2 : Subsingleton ((coh W (i + 2)).obj (op C))) : CyclesModulo C π (i + 1) ≤ BoundariesModulo C π (i + 1) := by
  classical
  intro x hx
  by_contra hB
  haveI : (Ideal.span {π}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ
  letI : Field (W ⧸ Ideal.span {π}) := Ideal.Quotient.field _
  let r := Ideal.Quotient.mk (Ideal.span {π})
  have hker : RingHom.ker r = Ideal.span {π} := Ideal.mk_ker
  let E := (red r).obj C
  have hv : mk r (C.X (i + 1)) x ∉ LinearMap.range (E.d (i + 2) (i + 1)).hom := fun hmem =>
    hB ((homologyClassModulo_eq_zero_iff r Ideal.Quotient.mk_surjective hker (i + 1) ⟨x, hx⟩).1 ((cls_eq_zero _ _ _).2 hmem))
  obtain ⟨f, hfv, hfp⟩ : ∃ f : E.X (i + 1) →ₗ[W ⧸ Ideal.span {π}] (W ⧸ Ideal.span {π}),
      f (mk r (C.X (i + 1)) x) ≠ 0 ∧ LinearMap.range (E.d (i + 2) (i + 1)).hom ≤ LinearMap.ker f :=
    Submodule.exists_le_ker_of_notMem hv
  let b := Module.Free.chooseBasis W (C.X (i + 1))
  choose g hg using fun l => Ideal.Quotient.mk_surjective (f (mk r (C.X (i + 1)) (b l)))
  let ξ := b.constr W g
  have hξ : ∀ y, r (ξ y) = f (mk r (C.X (i + 1)) y) := by
    intro y
    conv_rhs => rw [← b.linearCombination_repr y]
    conv_lhs => rw [← b.linearCombination_repr y]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum, map_sum]
    erw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, smul_eq_mul, map_mul, LinearMap.map_smulₛₗ]
    erw [map_smul]
    rw [show ξ (b l) = g l from b.constr_basis W g l, hg]
    rfl
  have hπdvd : ∀ z, ∃ a, ξ ((C.d (i + 2) (i + 1)).hom z) = π * a := fun z => by
    refine Ideal.mem_span_singleton.1 ?_
    rw [← hker, RingHom.mem_ker, hξ]
    exact LinearMap.mem_ker.1 (hfp ⟨mk r (C.X (i + 2)) z, mk_d r _ _ z⟩)
  choose a ha using hπdvd
  let η : C.X (i + 2) →ₗ[W] W :=
    { toFun := a
      map_add' := fun y z => mul_left_cancel₀ hπ.ne_zero (by rw [mul_add, ← ha, ← ha, ← ha, map_add, map_add])
      map_smul' := fun c z => mul_left_cancel₀ hπ.ne_zero (by
        rw [RingHom.id_apply, smul_eq_mul, mul_left_comm, ← ha, ← ha, map_smul, map_smul, smul_eq_mul]) }
  obtain ⟨θ, hθ⟩ := cocycle_exact h2 η (fun z => mul_left_cancel₀ hπ.ne_zero (by
    rw [show η ((C.d (i + 3) (i + 2)).hom z) = a _ from rfl, ← ha, dd, map_zero, mul_zero]))
  obtain ⟨ω, hω⟩ := cocycle_exact h1 (ξ - π • θ) (fun z => by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, ← hθ, ha, smul_eq_mul]
    exact sub_self _)
  obtain ⟨y, hy⟩ := mem_cyclesModulo_succ.1 hx
  have := hω x
  rw [hy, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_iff_eq_add] at this
  refine hfv ?_
  rw [← hξ, this, ← RingHom.mem_ker, hker, Ideal.mem_span_singleton, smul_eq_mul, smul_eq_mul, ← mul_add]
  exact dvd_mul_right _ _

variable [IsAdicComplete (maximalIdeal W) W] {R : Type} [CommRing R] {φ : W →+* R} {j : ℕ}

theorem finiteCoh_of (hπ : Irreducible π) (hj : 0 < j) (hs : Function.Surjective φ)
    (hker : RingHom.ker φ = Ideal.span {π ^ j}) (hb : ∃ d, ∀ i, d ≤ i → Subsingleton ((coh W i).obj (op C)))
    (h : ∀ i, Module.Finite R (((red φ).obj C).homology i)) : FiniteCoh C := by
  haveI : (Ideal.span {π}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ
  letI : Field (W ⧸ Ideal.span {π}) := Ideal.Quotient.field _
  refine (finiteCoh_iff (r := Ideal.Quotient.mk (Ideal.span {π})) Ideal.Quotient.mk_surjective).2 ⟨fun i => ?_, ?_⟩
  · exact finite_of_fgMod _ Ideal.Quotient.mk_surjective Ideal.mk_ker i
      (pow_one π ▸ fg_below hπ.ne_zero (fun l => fgMod_of_finite φ hs hker l (h l)) i 1 hj)
  · obtain ⟨d, hd⟩ := hb
    refine ⟨d + 1, fun i hi => ?_⟩
    obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
    have := (subsingleton_iff (C := C) _ Ideal.Quotient.mk_surjective Ideal.mk_ker (l + 1)).2
      (zero_of_coh hπ (hd _ (by omega)) (hd _ (by omega)))
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact ModuleCat.isZero_of_subsingleton _

theorem finite_of (hπ : Irreducible π) (hs : Function.Surjective φ) (hker : RingHom.ker φ = Ideal.span {π ^ j})
    (h : FiniteCoh C) (i : ℕ) : Module.Finite R (((red φ).obj C).homology i) := by
  haveI : (Ideal.span {π}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ
  letI : Field (W ⧸ Ideal.span {π}) := Ideal.Quotient.field _
  have h' := ((finiteCoh_iff (r := Ideal.Quotient.mk (Ideal.span {π})) Ideal.Quotient.mk_surjective).1 h).1
  exact finite_of_fgMod φ hs hker i (fg_pow hπ.ne_zero
    (fun l => fgMod_of_finite _ Ideal.Quotient.mk_surjective Ideal.mk_ker l (h' l)) j i)

theorem model_of (hπ : Irreducible π) (j : ℕ) (h : FiniteCoh C) (f : C ⟶ C) :
    ∃ (P : ModuleComplexCategory W) (u : C ⟶ P) (g : P ⟶ P), FiniteFree P ∧ HomologyModSurjective u (π ^ j) ∧ HomologyModInjective u (π ^ j) ∧ lefschetzNumber f = lefschetzNumber g ∧
      ∀ i, ∀ x ∈ CyclesModulo C (π ^ j) i, (u.f i).hom ((f.f i).hom x) - (g.f i).hom ((u.f i).hom x) ∈ BoundariesModulo P (π ^ j) i := by
  haveI : (Ideal.span {π}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ
  letI : Field (W ⧸ Ideal.span {π}) := Ideal.Quotient.field _
  obtain ⟨P, u, hP, hu, hf⟩ := h.exists_model
  haveI : ∀ i, Module.Free W (P.X i) := hP.free
  obtain ⟨g, ⟨H⟩⟩ := hf f
  have hq := (cohIso_iff (r := Ideal.Quotient.mk (Ideal.span {π})) Ideal.Quotient.mk_surjective u).1 hu
  have hs := homologyModSurjective_of_quasiIso _ Ideal.Quotient.mk_surjective Ideal.mk_ker u hq
  have hi := homologyModInjective_of_quasiIso _ Ideal.Quotient.mk_surjective Ideal.mk_ker u hq
  refine ⟨P, u, g, hP, homologyModSurjective_pow hπ.ne_zero u hs hi j, homologyModInjective_pow hπ.ne_zero u hs hi j, hu.lefschetzNumber_eq_of_homotopy H, fun i x hx => ?_⟩
  have := homotopy_sub_mem H hx
  simpa only [HomologicalComplex.comp_f, ModuleCat.comp_apply] using this

end DVR

section Powers

theorem pow_mem_cyclesModulo (f : C ⟶ C) {c : W} {i : ℕ} {x : C.X i} (hx : x ∈ CyclesModulo C c i) (n : ℕ) :
    ((f.f i).hom ^ n) x ∈ CyclesModulo C c i := by
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact map_mem_cyclesModulo f ih

theorem pow_comm (u : C ⟶ P) (f : C ⟶ C) (g : P ⟶ P) {c : W} {i : ℕ}
    (h : ∀ x ∈ CyclesModulo C c i, (u.f i).hom ((f.f i).hom x) - (g.f i).hom ((u.f i).hom x) ∈ BoundariesModulo P c i)
    {x : C.X i} (hx : x ∈ CyclesModulo C c i) (n : ℕ) :
    (u.f i).hom (((f.f i).hom ^ n) x) - ((g.f i).hom ^ n) ((u.f i).hom x) ∈ BoundariesModulo P c i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    rw [← sub_add_sub_cancel _ ((g.f i).hom ((u.f i).hom (((f.f i).hom ^ n) x)))]
    refine Submodule.add_mem _ (h _ (pow_mem_cyclesModulo f hx n)) ?_
    rw [← map_sub]
    exact map_mem_boundariesModulo g ih

theorem pow_mem_boundariesModulo (f : C ⟶ C) {c : W} {i : ℕ} {x : C.X i} (hx : x ∈ BoundariesModulo C c i) (n : ℕ) :
    ((f.f i).hom ^ n) x ∈ BoundariesModulo C c i := by
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact map_mem_boundariesModulo f ih

end Powers

section Hopf
variable [IsDomain W] [IsPrincipalIdealRing W]

abbrev cyc (P : ModuleComplexCategory W) (i : ℕ) : Submodule W (P.X i) := LinearMap.ker (P.d i (i - 1)).hom

abbrev boundary₂ (P : ModuleComplexCategory W) (i : ℕ) : Submodule W (P.X i) := LinearMap.range (P.d (i + 1) i).hom

theorem boundaries_le_cycles₂ (P : ModuleComplexCategory W) (i : ℕ) : boundary₂ P i ≤ cyc P i := by
  rintro _ ⟨z, rfl⟩; exact dd P _ _ _ z

theorem cyc_inv (g : P ⟶ P) (i : ℕ) : ∀ x ∈ cyc P i, (g.f i).hom x ∈ cyc P i := fun x hx => by
  rw [LinearMap.mem_ker] at hx ⊢
  rw [comm_apply, hx, map_zero]

theorem endomorphism_mem_boundaries (g : P ⟶ P) (i : ℕ) : ∀ x ∈ boundary₂ P i, (g.f i).hom x ∈ boundary₂ P i := by
  rintro _ ⟨z, rfl⟩; exact ⟨(g.f (i + 1)).hom z, comm_apply g _ _ z⟩

def dTr (g : P ⟶ P) (i : ℕ) : W :=
  trR (g.f i).hom (cyc P i) (cyc_inv g i) - trR (g.f i).hom (boundary₂ P i) (endomorphism_mem_boundaries g i)

end Hopf

section Hopf2
variable [IsDomain W] [IsDiscreteValuationRing W]

theorem lefschetz_eq_sum_range (hP : FiniteFree P) (g : P ⟶ P) :
    ∃ N, (∀ i, N ≤ i → Subsingleton (P.X i)) ∧ lefschetzNumber g = ∑ i ∈ Finset.range (N + 1), (-1) ^ i * dTr g i := by
  obtain ⟨N, hN⟩ := hP.bounded
  haveI := hP.free
  haveI := hP.finite
  refine ⟨N, hN, ?_⟩
  let T := fun i => LinearMap.trace W _ (g.f i).hom
  let B := fun i => trR (g.f i).hom (boundary₂ P i) (endomorphism_mem_boundaries g i)
  have h0 : T 0 = trR (g.f 0).hom (cyc P 0) (cyc_inv g 0) := by
    refine (trace_restrict_eq_trace_of_smul_mem _ _ _ one_ne_zero fun x => ?_).symm
    rw [one_smul]; exact LinearMap.mem_ker.2 (d_zero x)
  have hsucc : ∀ i, T (i + 1) = trR (g.f (i + 1)).hom (cyc P (i + 1)) (cyc_inv g (i + 1)) + B i := fun i =>
    trace_ker_range (P.d (i + 1) i).hom (g.f (i + 1)).hom (g.f i).hom (comm_apply g (i + 1) i) _ _
  have hsum : ∀ n, ∑ i ∈ Finset.range (n + 1), (-1) ^ i * T i
      = ∑ i ∈ Finset.range (n + 1), (-1) ^ i * dTr g i + (-1) ^ n * B n := by
    intro n
    induction n with
    | zero => simp [h0, dTr, B]
    | succ n ih =>
      rw [Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ (fun i => (-1 : W) ^ i * dTr g i) (n + 1), ih, hsucc]
      simp only [dTr, B]; ring
  have hz : ∀ i, N ≤ i → ∀ (p : Submodule W (P.X i)) hp, trR (g.f i).hom p hp = 0 := fun i hi p hp => by
    haveI := hN i hi
    rw [trR, show (g.f i).hom.restrict hp = 0 from LinearMap.ext fun x => Subsingleton.elim _ _, map_zero]
  have hT : ∀ i, N ≤ i → T i = 0 := fun i hi => by
    haveI := hN i hi
    show LinearMap.trace W _ (g.f i).hom = 0
    rw [show (g.f i).hom = 0 from LinearMap.ext fun x => Subsingleton.elim _ _, map_zero]
  rw [hP.lefschetzNumber_eq_alternating_trace g, finsum_eq_sum_of_support_subset _ (s := Finset.range (N + 1)) ?_]
  · refine (hsum N).trans ?_
    simp only [B, hz N le_rfl, mul_zero, add_zero]
  · intro i hi
    by_contra hn
    rw [Finset.coe_range, Set.mem_Iio] at hn
    exact hi (by show (-1 : W) ^ i * T i = 0; rw [hT i (by omega), mul_zero])

end Hopf2

section DVR
variable [IsDomain W] [IsDiscreteValuationRing W] [∀ i, Module.Free W (C.X i)] {π : W}
  [IsAdicComplete (maximalIdeal W) W] {R : Type} [CommRing R] {φ : W →+* R} {j : ℕ}

theorem pow_dvd_lefschetz_of_nilpotent (hπ : Irreducible π) (hj0 : 0 < j) (hs : Function.Surjective φ)
    (hker : RingHom.ker φ = Ideal.span {π ^ j}) (h : FiniteCoh C) (f : C ⟶ C) {k e : ℕ} (hj : k * e ≤ j)
    (hu : ∀ i, (HomologicalComplex.homologyMap ((red φ).map f) i).hom ^ e = 0) : π ^ k ∣ lefschetzNumber f := by
  obtain ⟨P, u, g, hP, hsu, -, hlef, hcomm⟩ := model_of hπ j h f
  haveI := hP.free
  haveI := hP.finite
  have hC : ∀ i, ∀ x ∈ CyclesModulo C (π ^ j) i, ((f.f i).hom ^ e) x ∈ BoundariesModulo C (π ^ j) i := by
    intro i x hx
    have key : ∀ n, ((HomologicalComplex.homologyMap ((red φ).map f) i).hom ^ n) (homologyClassModulo φ hker i ⟨x, hx⟩)
        = homologyClassModulo φ hker i ⟨_, pow_mem_cyclesModulo f hx n⟩ := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, ih]
        refine (homologyMap_homologyClassModulo φ hker f i _).trans (congrArg _ (Subtype.ext ?_))
        show _ = ((f.f i).hom ^ (n + 1)) x
        rw [pow_succ' (f.f i).hom, Module.End.mul_apply]
    have := key e
    rw [hu, LinearMap.zero_apply] at this
    exact (homologyClassModulo_eq_zero_iff φ hs hker i _).1 this.symm
  obtain ⟨N, hN, hsum⟩ := lefschetz_eq_sum_range hP g
  rw [hlef, hsum]
  refine Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right ?_ _
  rw [dTr, ← trace_restrict_comap_subtype (g.f i).hom (cyc P i) (boundary₂ P i) (boundaries_le_cycles₂ P i) (cyc_inv g i) (endomorphism_mem_boundaries g i)]
  refine dvd_trace_sub hπ.ne_zero _ _ _ hj0 hj ?_
  rintro ⟨p, hp⟩
  have hpow : ∀ n, ((((g.f i).hom.restrict (cyc_inv g i)) ^ n) ⟨p, hp⟩).1 = ((g.f i).hom ^ n) p := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, LinearMap.coe_restrict_apply, ih]
  obtain ⟨x, hx, hxp⟩ := hsu i p (mem_cyclesModulo.2 ⟨0, by rw [smul_zero]; exact hp⟩)
  have : ((g.f i).hom ^ e) p ∈ BoundariesModulo P (π ^ j) i := by
    have h1 := pow_comm u f g (hcomm i) hx e
    have h2 := map_mem_boundariesModulo u (hC i x hx)
    have h3 := pow_mem_boundariesModulo g hxp e
    rw [map_sub] at h3
    simpa using Submodule.sub_mem _ (Submodule.sub_mem _ h2 h1) h3
  obtain ⟨z, w, hzw⟩ := mem_boundariesModulo.1 this
  have hw : w ∈ cyc P i := by
    refine LinearMap.mem_ker.2 (smul_inj (pow_ne_zero j hπ.ne_zero) ?_)
    have hge : ((g.f i).hom ^ e) p ∈ cyc P i := hpow e ▸ Subtype.mem _
    rw [LinearMap.mem_ker, hzw, map_add, map_smul, dd, zero_add] at hge
    rw [hge, smul_zero]
  exact ⟨⟨(P.d (i + 1) i).hom z, boundaries_le_cycles₂ P i ⟨z, rfl⟩⟩, ⟨z, rfl⟩, ⟨w, hw⟩, Subtype.ext ((hpow e).trans hzw)⟩

theorem map_lefschetz_of_single_degree (hπ : Irreducible π) (hj0 : 0 < j) (hs : Function.Surjective φ)
    (hker : RingHom.ker φ = Ideal.span {π ^ j}) (h : FiniteCoh C) {d : ℕ}
    (hd : ∀ i, i ≠ d → Subsingleton (((red φ).obj C).homology i)) (f : C ⟶ C) :
    φ (lefschetzNumber f) = (-1) ^ d * LinearMap.trace R _ (HomologicalComplex.homologyMap ((red φ).map f) d).hom := by
  classical
  obtain ⟨P, u, g, hP, hsu, hiu, hlef, hcomm⟩ := model_of hπ j h f
  haveI := hP.free
  haveI := hP.finite
  obtain ⟨N, hN, hsum⟩ := lefschetz_eq_sum_range hP g
  have hzj : ∀ i, i ≠ d → CyclesModulo P (π ^ j) i ≤ BoundariesModulo P (π ^ j) i := by
    intro i hi p hp
    obtain ⟨x, hx, hxp⟩ := hsu i p hp
    simpa using Submodule.sub_mem _ (map_mem_boundariesModulo u ((subsingleton_iff φ hs hker i).1 (hd i hi) hx)) hxp
  have hz1 : ∀ i, i ≠ d → CyclesModulo P π i ≤ BoundariesModulo P π i := by
    intro i hi
    rw [← pow_one π]
    rcases Nat.lt_or_gt_of_ne hi with hlt | hgt
    · exact zero_below hπ.ne_zero (fun l hl => hzj l hl.ne) i hlt 1 hj0
    · exact zero_above hπ.ne_zero hN (fun l hl => hzj l hl.ne') N i (by omega) hgt 1 hj0
  have hcb : ∀ i, i ≠ d → cyc P i = boundary₂ P i := by
    intro i hi
    refine le_antisymm ?_ (boundaries_le_cycles₂ P i)
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := Ideal.span {π}) (IsNoetherian.noetherian _) ?_ ?_
    · rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, Ideal.span_le, Set.singleton_subset_iff]
      exact (IsLocalRing.mem_maximalIdeal π).2 hπ.not_isUnit
    · intro p hp
      obtain ⟨z, w, rfl⟩ := mem_boundariesModulo.1 (hz1 i hi (mem_cyclesModulo.2 ⟨0, by rw [smul_zero]; exact hp⟩))
      refine Submodule.add_mem_sup ⟨z, rfl⟩ (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self π) ?_)
      refine LinearMap.mem_ker.2 (smul_inj hπ.ne_zero ?_)
      rw [LinearMap.mem_ker, map_add, map_smul, dd, zero_add] at hp
      rw [hp, smul_zero]
  have hdTr : ∀ i, i ≠ d → dTr g i = 0 := fun i hi => sub_eq_zero.2 (trace_restrict_congr _ (hcb i hi) _ _)
  have hl : lefschetzNumber g = (-1) ^ d * dTr g d := by
    rw [hsum, Finset.sum_eq_single d (fun i _ hi => by rw [hdTr i hi, mul_zero]) (fun hn => ?_)]
    haveI := hN d (by simp only [Finset.mem_range] at hn; omega)
    have : cyc P d = boundary₂ P d := Subsingleton.elim _ _
    rw [dTr, trace_restrict_congr (g.f d).hom this (cyc_inv g d) (endomorphism_mem_boundaries g d), sub_self, mul_zero]
  have hsat : ∀ x ∈ cyc P d, π • x ∈ boundary₂ P d → x ∈ boundary₂ P d := by
    intro x _ ⟨z, hz⟩
    obtain ⟨q, t, hqt⟩ := mem_boundariesModulo.1 (hz1 (d + 1) (by omega) (mem_cyclesModulo_succ.2 ⟨x, hz⟩))
    rw [hqt, map_add, map_smul, dd, zero_add] at hz
    exact ⟨t, smul_inj hπ.ne_zero hz⟩
  let Z := cyc P d
  let B' : Submodule W Z := (boundary₂ P d).comap Z.subtype
  let gZ : Z →ₗ[W] Z := (g.f d).hom.restrict (cyc_inv g d)
  have htf : ∀ (a : W) (x : Z ⧸ B'), a • x = 0 → a = 0 ∨ x = 0 := by
    intro a x hax
    refine (em (a = 0)).imp id (fun ha => ?_)
    obtain ⟨⟨x, hx⟩, rfl⟩ := B'.mkQ_surjective x
    obtain ⟨n, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
    rw [← map_smul] at hax
    have hax' : ((v : W) * π ^ n) • x ∈ boundary₂ P d := (Submodule.Quotient.mk_eq_zero B').1 hax
    rw [mul_smul, Submodule.smul_mem_iff_of_isUnit _ v.isUnit] at hax'
    refine (Submodule.Quotient.mk_eq_zero B').2 ?_
    show x ∈ boundary₂ P d
    clear hax
    induction n with
    | zero => simpa using hax'
    | succ n ih =>
      rw [pow_succ', mul_smul] at hax'
      exact ih (mul_ne_zero v.ne_zero (pow_ne_zero _ hπ.ne_zero)) (hsat _ (Submodule.smul_mem _ _ hx) hax')
  haveI : Module.IsTorsionFree W (Z ⧸ B') :=
    Module.IsTorsionFree.of_smul_eq_zero htf
  haveI : Module.Free W (Z ⧸ B') := inferInstance
  have hB' : ∀ x ∈ B', gZ x ∈ B' := fun x hx => endomorphism_mem_boundaries g d x.1 hx
  let G := B'.mapQ B' gZ hB'
  have hD : dTr g d = LinearMap.trace W (Z ⧸ B') G := by
    rw [dTr, ← trace_restrict_comap_subtype (g.f d).hom Z (boundary₂ P d) (boundaries_le_cycles₂ P d) (cyc_inv g d) (endomorphism_mem_boundaries g d)]
    exact trace_sub_free gZ B' hB'
  rw [hlef, hl, hD, map_mul, map_pow, map_neg, map_one]
  congr 1
  let b := Module.Free.chooseBasis W (Z ⧸ B')
  choose z hzl using fun l => B'.mkQ_surjective (b l)
  choose x hx hxz using fun l => hsu d (z l).1 (mem_cyclesModulo.2 ⟨0, by rw [smul_zero]; exact (z l).2⟩)
  let ev := fun l => homologyClassModulo φ hker d ⟨x l, hx l⟩
  let H := ((red φ).obj C).homology d
  have lift : ∀ p : Z, p.1 - ∑ l, b.repr (B'.mkQ p) l • (z l).1 ∈ boundary₂ P d := by
    intro p
    have : p - ∑ l, b.repr (B'.mkQ p) l • z l ∈ B' := by
      refine (Submodule.Quotient.mk_eq_zero B').1 ?_
      show B'.mkQ _ = 0
      rw [map_sub, map_sum]
      simp only [map_smul, hzl, b.sum_repr, sub_self]
    simpa [B', Submodule.mem_comap, AddSubmonoidClass.coe_finsetSum] using this
  have boundary₂_Bc : ∀ p ∈ boundary₂ P d, p ∈ BoundariesModulo P (π ^ j) d := fun p ⟨q, hq⟩ => mem_boundariesModulo.2 ⟨q, 0, by rw [smul_zero, add_zero, hq]⟩
  have toC : ∀ (y : CyclesModulo C (π ^ j) d) (a : _ → W), (u.f d).hom y.1 - ∑ l, a l • (z l).1 ∈ BoundariesModulo P (π ^ j) d →
      homologyClassModulo φ hker d y = ∑ l, φ (a l) • ev l := by
    intro y a hy
    have : homologyClassModulo φ hker d (y - ∑ l, a l • (⟨x l, hx l⟩ : CyclesModulo C (π ^ j) d)) = 0 := by
      refine (homologyClassModulo_eq_zero_iff φ hs hker d _).2 (hiu d _ (Subtype.mem _) ?_)
      rw [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum, map_sub, map_sum]
      simp only [Submodule.coe_smul, map_smul]
      rw [← sub_sub_sub_cancel_right _ _ (∑ l, a l • (z l).1), ← Finset.sum_sub_distrib]
      refine Submodule.sub_mem _ hy (Submodule.sum_mem _ fun l _ => ?_)
      rw [← smul_sub]
      exact Submodule.smul_mem _ _ (hxz l)
    rw [map_sub, sub_eq_zero, map_sum] at this
    rw [this]
    simp only [LinearMap.map_smulₛₗ, ev]
  have hspan : ⊤ ≤ Submodule.span R (Set.range ev) := by
    rintro h -
    obtain ⟨y, rfl⟩ := homologyClassModulo_surjective φ hs hker d h
    have hy' := map_mem_cyclesModulo u y.2
    obtain ⟨p, hp, hpy⟩ : ∃ p ∈ cyc P d, (u.f d).hom y.1 - p ∈ BoundariesModulo P (π ^ j) d := by
      rcases d with _ | d
      · exact ⟨_, LinearMap.mem_ker.2 (d_zero ((u.f 0).hom y.1)), by rw [sub_self]; exact Submodule.zero_mem _⟩
      · obtain ⟨w, hw⟩ := mem_cyclesModulo_succ.1 hy'
        have hw0 : w ∈ cyc P d := LinearMap.mem_ker.2 (smul_inj (pow_ne_zero j hπ.ne_zero)
          (by rw [← map_smul, ← hw, dd, smul_zero]))
        obtain ⟨q, hq⟩ := (hcb d (by omega) ▸ hw0 : w ∈ boundary₂ P d)
        refine ⟨(u.f (d + 1)).hom y.1 - π ^ j • q, LinearMap.mem_ker.2 ?_, mem_boundariesModulo.2 ⟨0, q, by simp⟩⟩
        show (P.d (d + 1) d).hom _ = 0
        rw [map_sub, map_smul, hw, hq, sub_self]
    rw [toC y (fun l => b.repr (B'.mkQ ⟨p, hp⟩) l) (by
      simpa using Submodule.add_mem _ hpy (boundary₂_Bc _ (lift ⟨p, hp⟩)))]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hli : LinearIndependent R ev := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    choose c hc using fun l => hs (a l)
    intro l
    have h0 : homologyClassModulo φ hker d (∑ l, c l • (⟨x l, hx l⟩ : CyclesModulo C (π ^ j) d)) = 0 := by
      rw [map_sum]; simp only [LinearMap.map_smulₛₗ, hc]; exact ha
    have h1 := map_mem_boundariesModulo u ((homologyClassModulo_eq_zero_iff φ hs hker d _).1 h0)
    rw [AddSubmonoidClass.coe_finsetSum, map_sum] at h1
    simp only [Submodule.coe_smul, map_smul] at h1
    have h2 : (∑ l, c l • (z l).1) ∈ BoundariesModulo P (π ^ j) d := by
      have := Submodule.sub_mem _ h1 (Submodule.sum_mem _ fun l (_ : l ∈ Finset.univ) => Submodule.smul_mem _ (c l) (hxz l))
      simpa [smul_sub, Finset.sum_sub_distrib] using this
    obtain ⟨q, w, hqw⟩ := mem_boundariesModulo.1 h2
    have hw : w ∈ Z := by
      refine LinearMap.mem_ker.2 (smul_inj (pow_ne_zero j hπ.ne_zero) ?_)
      have hm : (∑ l, c l • (z l).1) ∈ Z := Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (z l).2
      rw [LinearMap.mem_ker, hqw, map_add, map_smul, dd, zero_add] at hm
      rw [hm, smul_zero]
    have h3 : ∑ l, c l • b l = π ^ j • B'.mkQ ⟨w, hw⟩ := by
      rw [← map_smul, show ∑ l, c l • b l = B'.mkQ (∑ l, c l • z l) by simp only [map_sum, map_smul, hzl]]
      refine (Submodule.Quotient.eq B').2 ?_
      simp only [B', Submodule.mem_comap, Submodule.subtype_apply, AddSubgroupClass.coe_sub,
        AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, hqw, add_sub_cancel_right]
      exact ⟨q, rfl⟩
    have h4 := congrArg (fun v => b.repr v l) h3
    simp only [b.repr_sum_self, map_smul, Finsupp.smul_apply, smul_eq_mul] at h4
    rw [← hc l, ← RingHom.mem_ker, hker, Ideal.mem_span_singleton, h4]
    exact dvd_mul_right _ _
  let eb : Module.Basis _ R H := Module.Basis.mk hli hspan
  rw [LinearMap.trace_eq_matrix_trace W b G, LinearMap.trace_eq_matrix_trace R eb, Matrix.trace, Matrix.trace,
    map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hk : (HomologicalComplex.homologyMap ((red φ).map f) d).hom (eb k)
      = ∑ l, φ (b.repr (G (b k)) l) • eb l := by
    simp only [eb, Module.Basis.mk_apply]
    refine (homologyMap_homologyClassModulo φ hker f d _).trans (toC ⟨_, map_mem_cyclesModulo f (hx k)⟩ _ ?_)
    have hG : G (b k) = B'.mkQ (gZ (z k)) := by rw [← hzl k]; rfl
    rw [hG]
    have h1 := hcomm d (x k) (hx k)
    have h2 := map_mem_boundariesModulo g (hxz k)
    rw [map_sub] at h2
    have h3 := boundary₂_Bc _ (lift (gZ (z k)))
    simpa [gZ] using Submodule.add_mem _ (Submodule.add_mem _ h1 h2) h3
  rw [hk, eb.repr_sum_self]

end DVR
end ArtinAllFieldsProofs.LefschetzTraceCongruence
