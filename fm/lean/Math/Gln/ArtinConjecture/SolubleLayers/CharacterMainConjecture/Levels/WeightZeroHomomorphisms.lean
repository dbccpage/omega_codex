import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Levels.WideLevels
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Presentation
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.SenTheorem
noncomputable section
namespace ArtinSoluble.C.Lev
open Lines Module
open PadicHodge (Qp Γ)

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K : LimitField p} {S T X : Set (Place p)} {R ι : Type} [NormedCommRing R]
  {h : K.toSubgroup → Qp p} {l : K.toSubgroup → ℚ_[p]} {q : Marked p} {Q : ι → Marked p} {B : Z.Base p} {t : Typ B}

variable (K S) in
def bar : Submodule (Qp p) (K.toSubgroup → Qp p) where
  carrier := {h | ∀ φ : Module.Dual ℚ_[p] (Qp p), IsHom S fun g => φ (h g)}
  zero_mem' φ := by simp only [Pi.zero_apply, map_zero]; exact (homs K _ S).zero_mem
  add_mem' a b φ := by simp only [Pi.add_apply, map_add]; exact (homs K _ S).add_mem (a φ) (b φ)
  smul_mem' r _ a φ := a (φ ∘ₗ LinearMap.mulLeft _ r)

abbrev rat (l : K.toSubgroup → ℚ_[p]) (g : K.toSubgroup) : Qp p := algebraMap _ _ (l g)

theorem IsHom.bar (a : IsHom S l) : rat l ∈ bar K S := fun φ => by
  simp only [rat, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul, mul_comm _ (φ 1)]
  exact (homs K _ S).smul_mem (φ 1) a

theorem bar_mono (e : S ⊆ T) : bar K S ≤ bar K T := fun _ a φ => (a φ).mono e

theorem bar_tau (a : h ∈ bar K S) (hq : q.IsDeep K) (e : q.w ∉ S) : h (inK K q.τ) = 0 :=
  (forall_dual_apply_eq_zero_iff ℚ_[p] _).1 fun φ => (a φ).tau_eq hq e

theorem bar_drop (a : h ∈ bar K (S ∪ primes K Q)) (hQ : ∀ i, (Q i).IsDeep K) (e : ∀ i, h (inK K (Q i).τ) = 0) : h ∈ bar K S :=
  fun φ => (a φ).drop hQ (by simp [e])

theorem bar_basis (hK : K ≤ E.E) (hS : IsPrimeSet K S) : ∃ b : Fin (finrank ℚ_[p] (homs K ℚ_[p] S)) → homs K ℚ_[p] S,
    bar K S ≤ .span _ (Set.range fun i => rat (b i).1) := by
  have := finite_homs hK hS
  have b := finBasis ℚ_[p] (homs K ℚ_[p] S)
  have ex (i) := Finsupp.mem_span_range_iff_exists_finsupp.1 (FiniteDimensional.mem_span_of_iInf_ker_le_ker
    (L := fun g => (LinearMap.proj g).domRestrict (homs K ℚ_[p] S)) (K := b.coord i) fun v hv => by
      simp [show v = 0 from Subtype.ext (funext ((Submodule.mem_iInf _).1 hv))])
  choose c hc using ex
  refine ⟨b, fun h a => (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => (c i).sum fun g r => r • h g,
    funext fun g => eval_apply_injective ℚ_[p] (LinearMap.ext fun φ => ?_)⟩⟩
  obtain ⟨v, hv⟩ : ∃ v : homs K ℚ_[p] S, ∀ g, φ (h g) = v.1 g := ⟨⟨_, a φ⟩, fun _ => rfl⟩
  have e (i) : φ ((c i).sum fun g r => r • h g) = b.repr v i := by simpa [Finsupp.sum, hv] using congr($(hc i) v)
  change φ _ = φ _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rat, Algebra.algebraMap_eq_smul_one,
    mul_smul_one, map_sum, map_smul, e, hv]
  simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm] using congr($(b.sum_repr v).1 g)

theorem bar_finite (hK : K ≤ E.E) (hS : IsPrimeSet K S) : FiniteDimensional (Qp p) (bar K S) ∧
    finrank (Qp p) (bar K S) ≤ finrank ℚ_[p] (homs K ℚ_[p] S) ∧ bar K S ≤ homs K (Qp p) S := by
  obtain ⟨b, le⟩ := bar_basis hK hS
  have := FiniteDimensional.span_of_finite (Qp p) (Set.finite_range fun i => rat (b i).1)
  exact ⟨Submodule.finiteDimensional_of_le le, (Submodule.finrank_mono le).trans ((finrank_range_le_card _).trans (by simp)),
    le.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ⟨by simp [rat, (b i).2.mul],
      (continuous_algebraMap _ _).comp (b i).2.cont, fun w hw g hg => by simp [rat, (b i).2.unr w hw g hg]⟩))⟩

variable (B) in
def decHom (g : 𝔾 p) : Γ p →* 𝔾 p := .mk' (decAt B g) fun a b => by simp [decAt, mul_assoc]

theorem decHom_apply (g s) : decHom B g s = g⁻¹ * B.dec 1 s * g := rfl

theorem decHom_cont (g) : Continuous (decHom B g) := (continuous_const.mul (B.dec 1).continuous).mul continuous_const

variable (B K) in
theorem decHom_open (g) : IsOpen (K.toSubgroup.comap (decHom B g) : Set (Γ p)) := K.isOpen.preimage (decHom_cont g)

variable (B) in
def atEmb (h : K.toSubgroup → R) (g : 𝔾 p) (s : Γ p) : R := h (inK K.toSubgroup (decHom B g s))

omit [NormedCommRing R] in
theorem atEmb_eq (h : K.toSubgroup → R) {g s} (x : K.toSubgroup) (e : decHom B g s = x) : atEmb B h g s = h x := by
  simp [atEmb, e, inK]

theorem IsHom.atEmb {h : K.toSubgroup → R} (a : IsHom S h) (g) : P.IsHom (K.toSubgroup.comap (decHom B g)) (atEmb B h g) :=
  ⟨fun x hx y hy => ((atEmb_eq h (⟨_, hx⟩ * ⟨_, hy⟩) (map_mul _ x y)).trans (a.mul ..)).trans
      (congrArg₂ _ (atEmb_eq h ⟨_, hx⟩ rfl).symm (atEmb_eq h ⟨_, hy⟩ rfl).symm),
    continuousOn_iff_continuous_restrict.2 ((a.cont.comp (((decHom_cont g).comp continuous_subtype_val).subtype_mk
      fun x => x.2)).congr fun _ => (atEmb_eq h _ rfl).symm)⟩

theorem IsHom.hasWt {h : K.toSubgroup → ℚ_[p]} (a : IsHom S h) (hS : ∀ w ∈ S, w ∉ pPlaces p) (g) : P.HasWt (Lev.atEmb B (rat h) g) 1 0 :=
  (a.atEmb g).isHom_algebraMap_comp.hasWt_unram (decHom_open K B g) fun s hs d => (map_eq_zero _).2 ((atEmb_eq h ⟨_, hs⟩ rfl).trans
    (a.unr (g⁻¹ • B.place 1) (hS _ · (Place.smul_mem_pPlaces.2 (B.place_mem 1))) _
      (Place.mem_I_smul.2 (by simpa [decHom_apply, mul_assoc] using (B.dec_mem_I 1 s).2 d))))

theorem bar_sen (hK : K ≤ E.E) (hS : IsPrimeSet K S) (a : h ∈ bar K S) (z : ∀ g, P.HasWt (atEmb B h g) 1 0) {w : Place p}
    (hw : w ∈ pPlaces p) : Zero h w.I := fun x hx => by_contra fun x0 => by
  obtain ⟨g, rfl⟩ : ∃ g : 𝔾 p, w = g • B.place 1 := by
    obtain ⟨g, a, -, e⟩ := B.exists_place hw
    exact ⟨a * (ofAbsGaloisRat p g)⁻¹, by rw [mul_smul, ← B.place_mul, one_mul, e]⟩
  obtain ⟨b, le⟩ := bar_basis hK hS
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (le (Submodule.smul_mem _ (h x)⁻¹ a))
  obtain ⟨F, _, _, hF⟩ : ∃ F : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] F ∧ IsGalois ℚ_[p] F ∧ Set.range c ⊆ F :=
    ⟨(FiniteGaloisIntermediateField.adjoin ℚ_[p] (Set.range c)).1, inferInstance, inferInstance, FiniteGaloisIntermediateField.subset_adjoin _ _⟩
  obtain ⟨l, hl⟩ : ∃ l : homs K ℚ_[p] S, ∀ y, rat l.1 y = ∑ σ : Gal(F/ℚ_[p]), σ.liftNormal (Qp p) (((h x)⁻¹ • h) y) := by
    obtain ⟨d, rfl⟩ : ∃ d : _ → F, c = fun i => algebraMap F _ (d i) := ⟨fun i => ⟨c i, hF ⟨i, rfl⟩⟩, rfl⟩
    refine ⟨∑ i, Algebra.trace ℚ_[p] F (d i) • b i, fun y => ?_⟩
    rw [← hc]
    simp only [rat, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
      AlgEquiv.commutes, AlgEquiv.liftNormal_commutes]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← map_sum, ← trace_eq_sum_automorphisms, ← IsScalarTower.algebraMap_apply]
  have wt (t : Γ p) : P.HasWt (fun s => t ((h x)⁻¹ * atEmb B h g⁻¹ s)) 1 0 := by
    simpa [atEmb, decHom_apply, mul_assoc] using (((z (B.dec 1 t⁻¹ * g⁻¹)).conj t).const_mul (h x)⁻¹).gal t
  obtain ⟨s, hs⟩ := B.exists_dec 1 (Place.I_le_D _ (Place.mem_I_smul.1 hx))
  have e : decHom B g⁻¹ s = x := by simp [decHom_apply, hs, mul_assoc]
  have s0 := P.HasWt.sum .univ fun σ : Gal(F/ℚ_[p]) => wt (σ.liftNormal _)
  rw [Finset.sum_const_zero] at s0
  have := (IsHom.atEmb l.2 g⁻¹).unram_of_hasWt (decHom_open K B _) (s0.congr (.of_forall fun _ => (hl _).symm))
    (Subgroup.mem_comap.2 (e ▸ x.2)) ((B.dec_mem_I 1 s).1 (hs ▸ Place.mem_I_smul.1 hx))
  rw [atEmb_eq _ x e] at this
  simpa [rat, this, x0] using (hl x).symm

variable (K t) in
def flat : Submodule (Qp p) (K.toSubgroup → Qp p) where
  carrier := {h | ∀ g, toAbsoluteGalois p g ∉ t.Φ → P.HasWt (atEmb B h g) 1 0}
  zero_mem' _ _ := .zero
  add_mem' a b g hg := add_zero (0 : Qp p) ▸ (a g hg).add (b g hg)
  smul_mem' r _ a g hg := mul_zero r ▸ (a g hg).const_mul r

theorem IsHom.hasWt_out (a : IsHom S h) {g : 𝔾 p} (z : P.HasWt (Lev.atEmb B h (g : 𝔾 p ⧸ K.toSubgroup).out) 1 0) :
    P.HasWt (Lev.atEmb B h g) 1 0 := by
  obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul K.toSubgroup g
  refine z.congr (Filter.eventually_of_mem ((decHom_open K B g).mem_nhds (one_mem _)) fun s (hs : decHom B g s ∈ K.toSubgroup) => ?_)
  rw [atEmb_eq h (k⁻¹ * ⟨_, hs⟩ * k) (by simp [e, decHom_apply, mul_assoc]), atEmb_eq h ⟨_, hs⟩ rfl, a.mul, a.mul, a.inv]; ring

theorem out_mem (ht : t.Good) (hk : ∀ g ∈ K, toAbsoluteGalois p g ∈ t.k) (g : 𝔾 p) :
    toAbsoluteGalois p (g : 𝔾 p ⧸ K.toSubgroup).out ∈ t.Φ ↔ toAbsoluteGalois p g ∈ t.Φ := by
  obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul K.toSubgroup g
  rw [e, map_mul, ht.mul_mem _ _ (hk k k.2)]

theorem flat_eq_zero (h2 : p ≠ 2) (ht : t.Good) (hS : IsLevel K S) (a : h ∈ bar K S ⊓ flat K t) (e : Zero h (epsKer p)) : h = 0 := by
  obtain ⟨g, hg⟩ : ∃ g, g ∉ t.Φ := by_contra fun e => by simpa [not_exists_not.1 e] using ht.conj_mem 1
  let ε : K.toSubgroup →* (Qp p)ˣ := .mk' (fun x => Units.map (algebraMap ℤ_[p] (Qp p)).toMonoidHom (eps p x)) (by simp)
  let χ : K.toSubgroup →ₜ* (Qp p)ˣ := ⟨ε, Continuous.of_coeHom_comp (f := ε)
    ((continuous_algebraMap ℚ_[p] _).comp (continuous_subtype_val.comp Aux.AuxiliaryPrimeExistence₃.continuous_eps))⟩
  let L (x : K.toSubgroup) := P.padicLogarithm ((eps p x : ℤ_[p]) : ℚ_[p])
  have eL (x) : algebraMap _ (Qp p) (L x) = P.padicLogarithm (χ x : Qp p) := (P.padicLog_algebraMap (PadicInt.norm_units _)).symm
  have L0 : Zero L (epsKer p) := fun x hx => (map_eq_zero _).1 ((eL x).trans (by change P.padicLogarithm (ε x).1 = 0; simp [ε, mem_epsKer.1 hx]))
  have hL : IsHom S L := ⟨fun x y => (algebraMap _ (Qp p)).injective (by simp only [map_add, eL, P.padicLog_char_mul]),
    (algebraMap_isometry ℚ_[p] (Qp p)).comp_continuous_iff.1 ((P.continuous_padicLog_char₂ χ).congr fun x => (eL x).symm),
    fun w hw x hx => L0 x (Place.eps_eq_one_of_mem_I (fun k => hw (hS.pPlaces_subset k)) hx)⟩
  obtain ⟨z, hz⟩ := exists_cyclotomic h2 K
  have key (h) (a : h ∈ bar K S) (e : Zero h (epsKer p)) (k : h z = 0) : h = 0 := funext fun x =>
    (forall_dual_apply_eq_zero_iff ℚ_[p] _).1 fun φ => congrFun (hz S _ (a φ) (fun x hx => by simp [e x hx]) (by simp [k])) x
  have := sub_eq_zero.1 (key (h z • rat L - rat L z • h) (sub_mem (Submodule.smul_mem _ _ hL.bar) (Submodule.smul_mem _ _ a.1))
    (fun x hx => by simp [rat, e x hx, L0 x hx]) (sub_eq_zero.2 (mul_comm _ _)))
  refine key h a.1 e ((mul_one _).symm.trans ((((P.HasWt.eps.const_mul (h z)).congr ?_).unique
    ((a.2 (ofAbsGaloisRat p g) (by simpa)).const_mul (rat L z))).trans (mul_zero _)))
  filter_upwards [(decHom_open K B (ofAbsGaloisRat p g)).mem_nhds (one_mem _)] with s (hs : decHom B _ s ∈ K.toSubgroup)
  rw [atEmb_eq h ⟨_, hs⟩ rfl, ← P.PadicPeriodWeights.logEps_eq]
  exact Eq.trans (by simp [rat, L, P.logEps, decHom_apply, B.eps_dec]) (congrFun this ⟨_, hs⟩)

theorem exists_bound_tame (hK : K ≤ E.E) : ∃ X, IsPrimeSet K X ∧ (∀ w ∈ X, Place.IsDeep K.toSubgroup w) ∧
    ∀ (ι : Type) [Fintype ι] (Q : ι → Marked p), IsNew K (pPlaces p) Q → X ⊆ primes K Q →
      finrank ℚ_[p] (homs K ℚ_[p] (primes K Q)) + K.toSubgroup.index / 2 ≤ Fintype.card ι + 1 := by
  have hp := isLevel_pPlaces K.toSubgroup
  have hc : TotallyComplex K.toSubgroup := E.complex.mono hK
  obtain ⟨X, hX, hd, h0⟩ := exists_detect hK hp
  refine ⟨X, hX, hd, fun ι _ Q hQ hXQ => ?_⟩
  have hS := Bundle.level hp Q
  obtain ⟨n, v, hv⟩ := hp.toIsPrimeSet.exists_reps
  have es : (pPlaces p ∪ primes K Q) \ pPlaces p = primes K Q :=
    Set.union_diff_cancel_left fun w k => (deep_of_mem hQ k.2).1.not_mem_pPlaces k.1
  have hu : IsReps K ((pPlaces p ∪ primes K Q) \ pPlaces p) fun i => (Q i).w := by rw [es]; exact Bundle.isReps_iUnion hQ.inj
  have count := Selmer.finrank_selmerCocyclesTrivialOn hc hS hp.stable (fun w => .inl) isRep_one hv hu
  have l1 (w : Place p) : finrank ℚ_[p] (localInv (one K).lin w) = 1 := by
    rw [show localInv (one K).lin w = ⊤ from top_unique fun x _ g _ => one_lin g x]; simp
  have l2 : ∑ i, finrank ℚ_[p] (localInv ((one K).tate ℤ_[p]).lin (Q i).w) ≤ Fintype.card ι :=
    (Finset.sum_le_sum fun _ _ => Submodule.finrank_le _).trans (by simp)
  have l3 : finrank ℚ_[p] (((one K).tate ℤ_[p]).selmerCocyclesTrivialOn ℤ_[p] (pPlaces p ∪ primes K Q) (primes K Q)) ≤ 1 := by
    refine (Submodule.finrank_mono (le_trans ?_ h0)).trans ((LinearMap.finrank_range_le _).trans (by simp))
    refine fun h hh => ⟨⟨hh.1.mul, hh.1.cont, fun g ⟨w, hw, hg⟩ => ?_⟩, fun w hw => hh.2 w (hXQ hw)⟩
    by_cases hq : w ∈ primes K Q
    · obtain ⟨x, hx⟩ := hh.2 w hq
      rw [hx g (w.I_le_D hg), tate_lin, Place.eps_eq_one_of_mem_I hw hg]; simp
    · exact hh.1.unr g ⟨w, not_or_intro hw hq, hg⟩
  rw [Selmer.sum_pDeg_level hp hv, es] at count
  simp only [l1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Fintype.card_unique] at count
  choose φ hφ using fun i => (v i).exists_isFrob K
  have := finite_homs hK (primeSet K Q)
  have := Selmer.finite_cocycles hc hS isRep_one
  let f : homs K ℚ_[p] (primes K Q) →ₗ[ℚ_[p]] Fin n → ℚ_[p] := ⟨⟨fun h i => h.1 ⟨_, (hφ i).mem⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have co (h : LinearMap.ker f) := (homsEquiv K (pPlaces p ∪ _) ⟨_, IsHom.mono h.1.2 Set.subset_union_right⟩).2
  let j : LinearMap.ker f →ₗ[ℚ_[p]] (one K).selmerCocyclesTrivialOn ℤ_[p] (pPlaces p ∪ primes K Q) (pPlaces p) :=
    ⟨⟨fun h => ⟨_, co h, Bundle.trivialOn_of_reps hv (co h) fun i => ⟨0, fun g hg => by
      rw [Matrix.mulVec_zero, sub_zero]
      exact funext fun _ => IsHom.frob h.1.2 (φ := ⟨_, (hφ i).mem⟩) (hφ i) (h.1.2.unr _ fun k => (es.ge k).2 (hv.mem i)) (congrFun h.2 i) g hg⟩⟩,
      fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have : FiniteDimensional ℚ_[p] ((one K).selmerCocyclesTrivialOn ℤ_[p] (pPlaces p ∪ primes K Q) (pPlaces p)) := Submodule.finiteDimensional_inf_left _ _
  have := j.finrank_le_finrank_of_injective fun a b e => by ext g; exact congr(($e).1 g ())
  have := f.finrank_range_add_finrank_ker
  have := (LinearMap.range f).finrank_le
  rw [finrank_fin_fun] at this; omega

theorem finrank_flat_le [Fintype ι] (hK : K ≤ E.E) (ht : t.Good) (hk : ∀ g ∈ K, toAbsoluteGalois p g ∈ t.k) :
    finrank (Qp p) ↥(bar K (pPlaces p ∪ primes K Q) ⊓ flat K t) ≤ finrank ℚ_[p] (homs K ℚ_[p] (primes K Q)) + K.toSubgroup.index / 2 := by
  have hS := (Bundle.level (isLevel_pPlaces K.toSubgroup) Q).toIsPrimeSet
  obtain ⟨_, -, hom⟩ := bar_finite hK hS
  obtain ⟨_, le, -⟩ := bar_finite hK (primeSet K Q)
  let I := {σ : 𝔾 p ⧸ K.toSubgroup | toAbsoluteGalois p σ.out ∈ t.Φ}
  have c1 : I.ncard ≤ Iᶜ.ncard := Set.ncard_le_ncard_of_injOn (ofAbsGaloisRat p Qb.conj • ·)
    (QuotientGroup.mk_surjective.forall.2 fun g => by simp [I, out_mem ht hk, ht.conj_mem]) (MulAction.injective _).injOn
  have c2 : _ = K.toSubgroup.index := I.ncard_add_ncard_compl
  have w (h : ↥(bar K (pPlaces p ∪ primes K Q) ⊓ flat K t)) (g) := (IsHom.atEmb (hom h.2.1) g).hasWt (decHom_open K B g) 1
  let f : ↥(bar K (pPlaces p ∪ primes K Q) ⊓ flat K t) →ₗ[Qp p] I → Qp p := ⟨⟨fun h σ => P.wtHom (atEmb B h.1 σ.1.out) 1,
    fun a b => funext fun σ => ((w a _).add (w b _)).wtHom_eq⟩, fun r a => funext fun σ => ((w a _).const_mul r).wtHom_eq⟩
  have k : (LinearMap.ker f).map (Submodule.subtype _) ≤ bar K (primes K Q) := by
    rintro _ ⟨h, h0, rfl⟩ φ
    refine (h.2.1 φ).shrink fun v a b x hx => (congrArg φ (bar_sen (B := B) hK hS h.2.1 (fun g => IsHom.hasWt_out (hom h.2.1) ?_)
      (a.resolve_right b) x hx)).trans φ.map_zero
    by_cases hg : ↑g ∈ I
    · exact (show P.wtHom _ 1 = 0 from congrFun h0 ⟨_, hg⟩) ▸ w h _
    · exact h.2.2 _ hg
  replace k := Submodule.finrank_mono k
  have := Fintype.ofFinite I
  have := f.finrank_range_add_finrank_ker
  have := (LinearMap.range f).finrank_le
  rw [Submodule.finrank_map_subtype_eq] at k
  rw [finrank_fintype_fun_eq_card, Fintype.card_eq_nat_card, Nat.card_coe_set_eq] at this; omega

end ArtinSoluble.C.Lev
