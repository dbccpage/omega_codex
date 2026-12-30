import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctorDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GroupRingStageLimit
open _root_.ArtinAllFields _root_.ArtinAllFields.Pat IsLocalRing Filter
open ArtinSoluble (Iwasawa IsFiniteZpModule PComplete)
open ArtinSoluble.Iwasawa (Level)

variable {p : ℕ} [Fact p.Prime] {R : ℕ → Type} [∀ j, CommRing (R j)] {Λ : Type} [CommRing Λ]
variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]

def ψ (U : OpenSubgroup G) (i : StageIndex₂) : Qt G i.1 →* G ⧸ U.toSubgroup := by
  classical
  exact if h : pw G i.1 ≤ U then QuotientGroup.map _ U.toSubgroup (MonoidHom.id G) h else 1

theorem ψ_mk {U : OpenSubgroup G} {i : StageIndex₂} (h : pw G i.1 ≤ U) (g : G) :
    ψ U i (g : Qt G i.1) = (g : G ⧸ U.toSubgroup) := by
  rw [ψ, dif_pos h]; rfl

variable (R) in
def groupRingPushQuotient (U : OpenSubgroup G) (i : StageIndex₂) : MonoidAlgebra (R i.1) (Qt G i.1) →+* MonoidAlgebra (R i.1) (G ⧸ U.toSubgroup) :=
  MonoidAlgebra.mapDomainRingHom (R i.1) (ψ U i)

variable (R) in
@[simp] theorem groupRingPushQuotient_single (U : OpenSubgroup G) (i : StageIndex₂) (q : Qt G i.1) (r : R i.1) :
    groupRingPushQuotient R U i (MonoidAlgebra.single q r) = MonoidAlgebra.single (ψ U i q) r := MonoidAlgebra.mapDomain_single

variable (R) in
def evalAlg (Q : Type) [CommGroup Q] : MonoidAlgebra (∀ i : StageIndex₂, R i.1) Q →+* ∀ i : StageIndex₂, MonoidAlgebra (R i.1) Q :=
  RingHom.pi fun i => MonoidAlgebra.mapRingHom Q (Pi.evalRingHom (fun i : StageIndex₂ => R i.1) i)

theorem coeff_evalAlg {Q : Type} [CommGroup Q] (b : MonoidAlgebra (∀ i : StageIndex₂, R i.1) Q) (i : StageIndex₂) (q : Q) :
    (evalAlg R Q b i).coeff q = b.coeff q i := by
  simp [evalAlg]

variable (R) in
def piMonoidAlgebraEquiv (Q : Type) [CommGroup Q] [Finite Q] : (∀ i : StageIndex₂, MonoidAlgebra (R i.1) Q) ≃+* MonoidAlgebra (∀ i : StageIndex₂, R i.1) Q :=
  (RingEquiv.ofBijective (evalAlg R Q) ⟨fun a b e => by
      ext q i; simpa [coeff_evalAlg] using congr(($e i).coeff q),
    fun a => ⟨MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun q i => (a i).coeff q), funext fun i => by
      ext q; simp [coeff_evalAlg]⟩⟩).symm

theorem evalAlg_piMonoidAlgebraEquiv {Q : Type} [CommGroup Q] [Finite Q] (a : ∀ i : StageIndex₂, MonoidAlgebra (R i.1) Q) :
    evalAlg R Q (piMonoidAlgebraEquiv R Q a) = a :=
  (piMonoidAlgebraEquiv R Q).symm_apply_apply a

theorem coeff_piMonoidAlgebraEquiv {Q : Type} [CommGroup Q] [Finite Q] (a : ∀ i : StageIndex₂, MonoidAlgebra (R i.1) Q) (q : Q) :
    (piMonoidAlgebraEquiv R Q a).coeff q = fun i => (a i).coeff q := by
  funext i
  have := coeff_evalAlg (piMonoidAlgebraEquiv R Q a) i q
  rw [evalAlg_piMonoidAlgebraEquiv] at this
  exact this.symm

section
variable [IsLocalRing Λ] {x : (∀ i : StageIndex₂, R i.1) →+* Λ} (h : IsLim StageUltrafilter₃ x)

variable (x) in
def levHom (U : OpenSubgroup G) : (∀ i : StageIndex₂, MonoidAlgebra (R i.1) (Qt G i.1)) →+* Level Λ U :=
  (MonoidAlgebra.mapRingHom _ x).comp ((piMonoidAlgebraEquiv R _).toRingHom.comp
    (RingHom.pi fun i : StageIndex₂ => (groupRingPushQuotient R U i).comp (Pi.evalRingHom _ i)))

theorem coeff_levHom (U : OpenSubgroup G) (a : ∀ i : StageIndex₂, MonoidAlgebra (R i.1) (Qt G i.1)) (q) :
    (levHom x U a).coeff q = x fun i => (groupRingPushQuotient R U i (a i)).coeff q := by
  simp [levHom, coeff_piMonoidAlgebraEquiv]

include h

theorem levHom_trans {U V : OpenSubgroup G} (le : U ≤ V) (a : ∀ i : StageIndex₂, MonoidAlgebra (R i.1) (Qt G i.1)) :
    ArtinSoluble.Iwasawa.transition Λ le (levHom x U a) = levHom x V a := by
  let φ : G ⧸ U.toSubgroup →* G ⧸ V.toSubgroup := QuotientGroup.map U.toSubgroup V.toSubgroup (MonoidHom.id G) le
  let b := piMonoidAlgebraEquiv R _ fun i : StageIndex₂ => groupRingPushQuotient R U i (a i)
  have e1 : ArtinSoluble.Iwasawa.transition Λ le (levHom x U a) = MonoidAlgebra.mapRingHom _ x (MonoidAlgebra.mapDomainRingHom _ φ b) := by
    change MonoidAlgebra.mapDomainRingHom Λ φ (MonoidAlgebra.mapRingHom _ x b) = _
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hx hy => simp only [map_add, hx, hy]
    | single q r => simp
  rw [e1]
  ext q
  rw [coeff_levHom, show (MonoidAlgebra.mapRingHom _ x (MonoidAlgebra.mapDomainRingHom _ φ b)).coeff q =
    x ((MonoidAlgebra.mapDomainRingHom _ φ b).coeff q) by simp]
  refine h.congr ((eventually_powerSubgroup_le U).mono fun i hi => ?_)
  rw [← coeff_evalAlg]
  congr 2
  have e2 : evalAlg R _ (MonoidAlgebra.mapDomainRingHom _ φ b) i = MonoidAlgebra.mapDomainRingHom _ φ (evalAlg R _ b i) := by
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hx hy => simp only [map_add, Pi.add_apply, hx, hy]
    | single q r => simp [evalAlg]
  rw [e2, evalAlg_piMonoidAlgebraEquiv]
  induction a i using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | single q r =>
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [groupRingPushQuotient_single, groupRingPushQuotient_single, ψ_mk hi, ψ_mk (hi.trans le)]
    simp only [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single, φ]
    rfl

def iwasawaLimitHom : (∀ i : StageIndex₂, MonoidAlgebra (R i.1) (Qt G i.1)) →+* Iwasawa Λ G :=
  ArtinSoluble.Iwasawa.limitHom (levHom x) fun a U V le => levHom_trans h le a

theorem coeff_iwasawaLimitHom (U : OpenSubgroup G) (a : ∀ i : StageIndex₂, MonoidAlgebra (R i.1) (Qt G i.1)) (q) :
    (ArtinSoluble.Iwasawa.proj U (iwasawaLimitHom h a)).coeff q = x fun i => (groupRingPushQuotient R U i (a i)).coeff q := coeff_levHom U a q

theorem iwasawaLimitHom_congr {a b : ∀ i : StageIndex₂, MonoidAlgebra (R i.1) (Qt G i.1)} (e : ∀ᶠ i in StageUltrafilter₃, a i = b i) : iwasawaLimitHom h a = iwasawaLimitHom h b :=
  ArtinSoluble.Iwasawa.ext fun U => by
    ext q
    rw [coeff_iwasawaLimitHom, coeff_iwasawaLimitHom]
    exact h.congr (e.mono fun i e => by rw [e])

theorem iwasawaLimitHom_algebraMap (a : ∀ i : StageIndex₂, R i.1) :
    iwasawaLimitHom h (fun i => algebraMap (R i.1) (MonoidAlgebra (R i.1) (Qt G i.1)) (a i)) = algebraMap Λ (Iwasawa Λ G) (x a) := by
  classical
  refine ArtinSoluble.Iwasawa.ext fun U => ?_
  ext q
  rw [coeff_iwasawaLimitHom, ArtinSoluble.Iwasawa.proj_algebraMap]
  have e : ∀ i : StageIndex₂, (groupRingPushQuotient R U i (algebraMap (R i.1) _ (a i))).coeff q = if ((1 : G) : G ⧸ U.toSubgroup) = q then a i else 0 :=
    fun i => by simp [MonoidAlgebra.coe_algebraMap, Finsupp.single_apply]
  simp only [e]
  by_cases hq : ((1 : G) : G ⧸ U.toSubgroup) = q
  · simp only [if_pos hq, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  · simp only [if_neg hq, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    exact map_zero x

theorem iwasawaLimitHom_of (g : G) :
    iwasawaLimitHom h (fun i => MonoidAlgebra.of (R i.1) (Qt G i.1) (g : Qt G i.1)) = ArtinSoluble.Iwasawa.of Λ g := by
  classical
  refine ArtinSoluble.Iwasawa.ext fun U => ?_
  ext q
  rw [coeff_iwasawaLimitHom, ArtinSoluble.Iwasawa.proj_of, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [h.congr (b := if (g : G ⧸ U.toSubgroup) = q then 1 else 0) ((eventually_powerSubgroup_le U).mono fun i hi => by
    simp only [MonoidAlgebra.of_apply, groupRingPushQuotient_single, ψ_mk hi, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> rfl)]
  split_ifs <;> simp

variable [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ]

theorem iwasawaLimitHom_surjective : Function.Surjective (iwasawaLimitHom (G := G) h) := fun y => by
  classical
  obtain ⟨Gd, mem⟩ := h.exists_mem_pow
  have : ∀ j, ∃ μ, ∀ l ≤ j, ArtinSoluble.Iwasawa.proj (pw G l) (iwasawaLimitHom h μ) = ArtinSoluble.Iwasawa.proj (pw G l) y := fun j => by
    obtain ⟨k, le⟩ := ((Set.finite_Iic j).eventually_all.2 fun l _ => eventually_powerSubgroup_le (pw G l)).exists
    have := Fintype.ofFinite (G ⧸ (pw G k.1).toSubgroup)
    choose c hc using fun q => h.surj ((ArtinSoluble.Iwasawa.proj (pw G k.1) y).coeff q)
    let μ : ∀ i : StageIndex₂, MonoidAlgebra (R i.1) (Qt G i.1) := fun i => ∑ q, MonoidAlgebra.single (q.out : Qt G i.1) (c q i)
    refine ⟨μ, fun l hl => ?_⟩
    rw [← ArtinSoluble.Iwasawa.transition_proj (le l hl), ← ArtinSoluble.Iwasawa.transition_proj (le l hl) y]
    congr 1
    ext q
    rw [coeff_iwasawaLimitHom, ← hc q]
    refine h.congr ((eventually_powerSubgroup_le (pw G k.1)).mono fun i hi => ?_)
    simp [μ, map_sum, ψ_mk hi, Finsupp.single_apply]
  choose μ hμ using this
  have ev : ∀ j, ∀ᶠ i in StageUltrafilter₃, ∀ l ≤ j, ∀ q, (groupRingPushQuotient R (pw G l) i (μ j i - μ l i)).coeff q ∈ Gd i ^ j := fun j =>
    (Set.finite_Iic j).eventually_all.2 fun l hl => eventually_all.2 fun q => by
      refine (mem j _).1 ?_
      have e := coeff_iwasawaLimitHom h (pw G l) (μ j - μ l) q
      simp only [Pi.sub_apply] at e
      rw [← e, map_sub, map_sub, hμ j l hl, hμ l l le_rfl, sub_self]
      simp
  obtain ⟨J, big, hJ⟩ := diagonal StageUltrafilter₃.free ev
  refine ⟨fun i => μ (J i) i, ArtinSoluble.Iwasawa.ext fun U => ?_⟩
  obtain ⟨k, le⟩ := (eventually_powerSubgroup_le U).exists
  rw [← ArtinSoluble.Iwasawa.transition_proj le, ← ArtinSoluble.Iwasawa.transition_proj le y, ← hμ _ _ le_rfl]
  congr 1
  ext q
  rw [coeff_iwasawaLimitHom, coeff_iwasawaLimitHom, ← sub_eq_zero, ← map_sub]
  refine IsHausdorff.haus' (I := maximalIdeal Λ) _ fun n => SModEq.zero.2 ?_
  rw [smul_eq_mul, Ideal.mul_top]
  refine (mem n _).2 ?_
  filter_upwards [ev 0, big.eventually_ge_atTop n, big.eventually_ge_atTop k.1] with i a b c
  refine Ideal.pow_le_pow_right b ?_
  simpa using hJ i a _ c q

omit h in
theorem exists_gens (G : Type) [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] :
    ∃ (d : ℕ) (γ : Fin d → G), ∀ j, Subgroup.closure (Set.range fun t => (γ t : Qt G j)) = ⊤ := by
  obtain ⟨s, hs⟩ := IsFiniteZpModule.fg (p := p) (G := G)
  refine ⟨s.card, fun t => (s.equivFin.symm t).1, fun j => eq_top_iff.2 fun q _ => ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨w, hw, hm⟩ := mem_closure_iff.1 (hs g) ((fun w => g⁻¹ * w) ⁻¹' (pw G j : Set G))
    ((pw G j).isOpen.preimage (continuous_const_mul _)) (by simp)
  have e : (g : Qt G j) = (w : Qt G j) := QuotientGroup.eq.2 hw
  rw [e]
  have : Set.range (fun t => ((s.equivFin.symm t).1 : Qt G j)) = QuotientGroup.mk' (pw G j).toSubgroup '' (s : Set G) := by
    ext z
    exact ⟨fun ⟨t, e⟩ => ⟨_, (s.equivFin.symm t).2, e⟩, fun ⟨a, ha, e⟩ => ⟨s.equivFin ⟨a, ha⟩, by simpa using e⟩⟩
  rw [this, ← MonoidHom.map_closure]
  exact ⟨w, hm, rfl⟩

omit h in
theorem of_sub_one_mem {S Q : Type} [CommRing S] [CommGroup Q] (I : Ideal S) (f : Q →* S) {d : ℕ} (s : Fin d → Q)
    (hs : Subgroup.closure (Set.range s) = ⊤) (h : ∀ t, f (s t) - 1 ∈ I) (q : Q) : f q - 1 ∈ I := by
  induction (hs.ge (Subgroup.mem_top q)) using Subgroup.closure_induction with
  | mem q hq => obtain ⟨t, rfl⟩ := hq; exact h t
  | one => simp
  | mul a b _ _ ha hb =>
    rw [map_mul, show f a * f b - 1 = f a * (f b - 1) + (f a - 1) by ring]
    exact add_mem (I.mul_mem_left _ hb) ha
  | inv a _ ha =>
    rw [show f a⁻¹ - 1 = -(f a⁻¹) * (f a - 1) by rw [neg_mul, mul_sub, ← map_mul, inv_mul_cancel, map_one]; ring]
    exact I.mul_mem_left _ ha

theorem iwasawaLimitHom_eq_zero_iff : ∃ (r : ℕ) (g : Fin r → ∀ i : StageIndex₂, MonoidAlgebra (R i.1) (Qt G i.1)),
    Ideal.span (Set.range (iwasawaLimitHom h ∘ g)) = maximalIdeal (Iwasawa Λ G) ∧
    ∀ a, iwasawaLimitHom h a = 0 ↔ ∀ n : ℕ, ∀ᶠ i in StageUltrafilter₃, a i ∈ Ideal.span (Set.range (g · i)) ^ n := by
  classical
  obtain ⟨r₀, g₀, hg₀, ker⟩ := h.ker
  obtain ⟨d, γ, hγ⟩ := exists_gens (p := p) G
  let gen : Fin r₀ ⊕ Fin d → ∀ i : StageIndex₂, MonoidAlgebra (R i.1) (Qt G i.1) := Sum.elim
    (fun k i => algebraMap (R i.1) _ (g₀ k i)) (fun t i => MonoidAlgebra.of (R i.1) _ (γ t : Qt G i.1) - 1)
  have Cfg : (Ideal.span (Set.range gen)).FG := Submodule.fg_span (Set.finite_range _)
  obtain ⟨r, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 Cfg
  change Ideal.span (Set.range g) = Ideal.span (Set.range gen) at hg
  have hI : ∀ i : StageIndex₂, Ideal.span (Set.range (g · i)) = Ideal.span (Set.range (gen · i)) := fun i => by
    rw [← map_eval_span, ← map_eval_span, hg]
  have hof : ∀ (i : StageIndex₂) q, MonoidAlgebra.of (R i.1) (Qt G i.1) q - 1 ∈ Ideal.span (Set.range (gen · i)) := fun i q =>
    of_sub_one_mem (Ideal.span (Set.range (gen · i))) _ _ (hγ i.1) (fun t => Ideal.subset_span (Set.mem_range_self (Sum.inr t))) q
  have hX1 : ∀ t, iwasawaLimitHom h (gen (.inr t)) = ArtinSoluble.Iwasawa.of Λ (γ t) - 1 := fun t => by
    rw [show gen (.inr t) = (fun i : StageIndex₂ => MonoidAlgebra.of (R i.1) (Qt G i.1) (γ t : Qt G i.1)) - (1 : ∀ i : StageIndex₂, MonoidAlgebra (R i.1) (Qt G i.1)) from rfl, map_sub, map_one, iwasawaLimitHom_of h]
  have hX0 : ∀ k, iwasawaLimitHom h (gen (.inl k)) = algebraMap Λ _ (x (g₀ k)) := fun k => iwasawaLimitHom_algebraMap h (g₀ k)
  have span : Ideal.span (Set.range (iwasawaLimitHom h ∘ g)) = (Ideal.span (Set.range gen)).map (iwasawaLimitHom h) := by
    rw [Set.range_comp, ← Ideal.map_span, hg]
  have hm : (Ideal.span (Set.range gen)).map (iwasawaLimitHom h) = maximalIdeal (Iwasawa Λ G) := by
    rw [ArtinSoluble.Iwasawa.maximalIdeal_eq]
    refine le_antisymm (Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 (Set.forall_mem_range.2 ?_))) (sup_le ?_ ?_)
    · rintro (k | t) <;> rw [SetLike.mem_coe, Ideal.mem_comap]
      · rw [hX0]
        exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (hg₀.le (Ideal.subset_span ⟨k, rfl⟩)))
      · rw [hX1]; exact ArtinSoluble.Iwasawa.of_sub_one_mem_adicIdeal _ _
    · rw [← hg₀, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      exact (hX0 k) ▸ Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, rfl⟩)
    · refine ArtinSoluble.Iwasawa.augIdeal_le.2 fun u _ => ?_
      rw [← iwasawaLimitHom_of h u, ← map_one (iwasawaLimitHom (G := G) h), ← map_sub]
      refine Ideal.mem_map_of_mem _ (mem_of_eval Cfg fun i => ?_)
      rw [map_eval_span]
      exact hof i _
  refine ⟨r, g, span.trans hm, fun a => ⟨fun e n => ?_, fun k => ?_⟩⟩
  · have hp : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, (p : R i.1) ∈ Ideal.span (Set.range (g₀ · i)) := by
      have m := PComplete.mem_maximalIdeal p Λ
      rw [← hg₀, Set.range_comp, ← Ideal.map_span, Ideal.mem_map_iff_of_surjective _ h.surj] at m
      obtain ⟨b, hb, eb⟩ := m
      filter_upwards [(ker ((p : ∀ i : StageIndex₂, R i.1) - b)).1 (by rw [map_sub, eb, map_natCast, sub_self]) 1] with i hi
      have := add_mem (pow_one (Ideal.span (Set.range (g₀ · i))) ▸ hi)
        ((map_eval_span g₀ i).le (Ideal.mem_map_of_mem (Pi.evalRingHom (fun i : StageIndex₂ => R i.1) i) hb))
      simpa using this
    have hc : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ q, (groupRingPushQuotient R (pw G n) i (a i)).coeff q ∈ Ideal.span (Set.range (g₀ · i)) ^ n :=
      eventually_all.2 fun q => (ker _).1 (by rw [← coeff_iwasawaLimitHom h, e]; simp) n
    filter_upwards [hp, hc, eventually_powerSubgroup_le (pw G n)] with i pI hi le
    rw [hI]
    have := Fintype.ofFinite (G ⧸ (pw G n).toSubgroup)
    let I := Ideal.span (Set.range (gen · i))
    have hJ : (Ideal.span (Set.range (g₀ · i))).map (algebraMap (R i.1) (MonoidAlgebra (R i.1) (Qt G i.1))) ≤ I := by
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      exact Ideal.subset_span ⟨.inl k, rfl⟩
    let s (z : MonoidAlgebra (R i.1) (G ⧸ (pw G n).toSubgroup)) : MonoidAlgebra (R i.1) (Qt G i.1) :=
      ∑ q, MonoidAlgebra.single (q.out : Qt G i.1) (z.coeff q)
    have sing : ∀ (q : Qt G i.1) c, MonoidAlgebra.single q c = algebraMap (R i.1) _ c * MonoidAlgebra.of _ _ q := fun q c => by
      simp [MonoidAlgebra.coe_algebraMap]
    have sI : s (groupRingPushQuotient R (pw G n) i (a i)) ∈ I ^ n := Ideal.sum_mem _ fun q _ => by
      rw [sing]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_right_mono hJ n (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ (hi q)))
    refine (Submodule.sub_mem_iff_left _ sI).1 ?_
    induction a i using MonoidAlgebra.induction_linear with
    | zero => simp [s]
    | add y z hy hz =>
      have : s (groupRingPushQuotient R (pw G n) i (y + z)) = s (groupRingPushQuotient R (pw G n) i y) + s (groupRingPushQuotient R (pw G n) i z) := by
        simp [s, Finset.sum_add_distrib]
      rw [this, add_sub_add_comm]; exact add_mem hy hz
    | single q c =>
      obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
      have hs : s (groupRingPushQuotient R (pw G n) i (MonoidAlgebra.single (u : Qt G i.1) c)) =
          MonoidAlgebra.single (((u : G ⧸ (pw G n).toSubgroup).out : G) : Qt G i.1) c := by
        simp only [s, groupRingPushQuotient_single, ψ_mk le]
        rw [Finset.sum_eq_single (u : G ⧸ (pw G n).toSubgroup)]
        · simp
        · intro q _ hq; simp [Ne.symm hq]
        · simp
      rw [hs, sing, sing, ← mul_sub]
      refine Ideal.mul_mem_left _ _ ?_
      generalize hv : ((u : G ⧸ (pw G n).toSubgroup).out : G) = v
      have hvu : v⁻¹ * u ∈ pw G n := QuotientGroup.eq.1 (by rw [← hv]; exact QuotientGroup.out_eq' _)
      obtain ⟨w, hw⟩ := hvu
      rw [powMonoidHom_apply] at hw
      rw [show (u : Qt G i.1) = (v : Qt G i.1) * ((w : Qt G i.1)) ^ p ^ (n + 1) by
        rw [← QuotientGroup.mk_pow, ← QuotientGroup.mk_mul, hw, mul_inv_cancel_left], map_mul, ← mul_sub_one, map_pow]
      refine Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (show n ≤ n + 1 + 1 by omega) ?_)
      have pI' : ((p : ℕ) : MonoidAlgebra (R i.1) (Qt G i.1)) ∈ I := by
        rw [← map_natCast (algebraMap (R i.1) (MonoidAlgebra (R i.1) (Qt G i.1)))]
        exact hJ (Ideal.mem_map_of_mem _ pI)
      have := SModEq.sub_mem.1 (SModEq.pow_pow_add_one pI' (SModEq.sub_mem.2 (hof i (w : Qt G i.1))) (n + 1))
      simpa using this
  · refine IsHausdorff.haus' (I := maximalIdeal (Iwasawa Λ G)) _ fun n => SModEq.zero.2 ?_
    rw [smul_eq_mul, Ideal.mul_top, ← hm, ← Ideal.map_pow]
    rw [iwasawaLimitHom_congr h (b := fun i => if a i ∈ Ideal.span (Set.range (gen · i)) ^ n then a i else 0)
      ((k n).mono fun i hi => (if_pos (hI i ▸ hi)).symm)]
    refine Ideal.mem_map_of_mem _ (mem_of_eval (Ideal.FG.pow Cfg) fun i => ?_)
    rw [Ideal.map_pow, map_eval_span]
    split_ifs with hi
    exacts [hi, zero_mem _]

end

theorem nonempty_iwasawa {W : Type} [CommRing W] [IsCoef p W] (𝔯 : ArtinAllFields.EF.BlockStep₂.Rings p W) : Nonempty (𝔯.IwasawaLimitData G) := by
  have := 𝔯.cnl
  have := 𝔯.pc
  refine ⟨{ st := fun j => ?_, x := iwasawaLimitHom 𝔯.lim, lim := ⟨iwasawaLimitHom_surjective 𝔯.lim, StageUltrafilter₃.free, iwasawaLimitHom_eq_zero_iff 𝔯.lim⟩,
            const := fun a => (iwasawaLimitHom_algebraMap 𝔯.lim a).symm, of := iwasawaLimitHom_of 𝔯.lim }⟩
  obtain ⟨_, _, nil⟩ := 𝔯.st j
  have : PComplete p (𝔯.R j) := .of_isNilpotent nil
  have : Nontrivial (𝔯.Grp G j) := inferInstanceAs (Nontrivial (MonoidAlgebra (𝔯.R j) (Qt G j)))
  refine ⟨?_, ?_, ?_⟩
  · exact IsLocalRing.of_surjective' (ArtinSoluble.Iwasawa.proj (A := 𝔯.R j) (pw G j)).toRingHom (ArtinSoluble.Iwasawa.proj_surjective (pw G j))
  · exact IsArtinianRing.of_finite (𝔯.R j) (MonoidAlgebra (𝔯.R j) (Qt G j))
  · exact map_natCast (algebraMap (𝔯.R j) (MonoidAlgebra (𝔯.R j) (Qt G j))) p ▸ nil.map _

end ArtinAllFieldsProofs.GroupRingStageLimit
