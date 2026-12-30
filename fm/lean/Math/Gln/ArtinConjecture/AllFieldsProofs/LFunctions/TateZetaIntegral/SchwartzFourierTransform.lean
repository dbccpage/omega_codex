import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaIntegral.SumOverClasses
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateLocalTheory.AdditiveCharacterOnIntegers
import Gln.ArtinConjecture.AllFieldsProofs.Adeles.IdeleCharacters.AdditiveCharacter
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.KatzMeasure.PartialFourierDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.FiniteOrderTateZeta
open ArtinAllFieldsProofs.Z ArtinSoluble.Z.K ArtinAllFieldsLemmas.SchwartzMeanExistence

variable {K : Type} [Field K] [NumberField K] {w : ArtinAllFieldsProofs.Z.FinitePlaceType K}

theorem single_alg (y : K) : idem {w} * algebraMap K (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K) y = single w (algebraMap K (w.adicCompletion K) y) := by
  refine Ad.ev_ext fun v => ?_
  rw [map_mul, Ad.ev_idem]
  rcases eq_or_ne v w with rfl | h
  · rw [if_pos (Set.mem_singleton _), ev_single_self, one_mul]; rfl
  · rw [if_neg (by simpa using h), ev_single_ne h, zero_mul]

theorem localAddChar_eq_psi_single (x : w.adicCompletion K) : localAdditiveCharacter w x = psi K (single w x) := by
  have : NeBot ((𝓝 x).comap (algebraMap K (w.adicCompletion K))) := comap_neBot fun t ht => by
    obtain ⟨y, hy⟩ := (w.denseRange_algebraMap K).mem_nhds ht
    exact ⟨y, hy⟩
  simp only [localAdditiveCharacter, single_alg]
  exact ((((Ad.continuous_psi (k := K)).comp (continuous_single w)).tendsto x).comp tendsto_comap).limUnder_eq

theorem localAddChar_add₂ (x y : w.adicCompletion K) : localAdditiveCharacter w (x + y) = localAdditiveCharacter w x * localAdditiveCharacter w y := by
  simp only [localAddChar_eq_psi_single, map_add, AddChar.map_add_eq_mul]

theorem localAddChar_eq_one_of_mem_localIntegers {x : w.adicCompletion K} (h : x ∈ OO w) : localAdditiveCharacter w x = 1 := ArtinAllFieldsProofs.Z.X.headPsiCheck_holds K w x h

theorem isLocallyConstant_localAddChar_mul (u : w.adicCompletion K) : IsLocallyConstant fun x => localAdditiveCharacter w (u * x) := by
  simp only [localAddChar_eq_psi_single]
  exact (Ad.psi_spec (k := K)).1.comp_continuous ((continuous_single w).comp (continuous_const.mul continuous_id))

theorem localSchwartz_mul_of_isLocallyConstant {h g : w.adicCompletion K → ℂ} (hs : ArtinAllFieldsProofs.Z.IsLocalSchwartz w h) (hg : IsLocallyConstant g) :
    ArtinAllFieldsProofs.Z.IsLocalSchwartz w fun x => h x * g x := ⟨hs.1.comp₂ hg (· * ·), hs.2.mul_right⟩

theorem mean_const_mul (a : ℂ) {h : w.adicCompletion K → ℂ} (hs : ArtinAllFieldsProofs.Z.IsLocalSchwartz w h) :
    mean w (fun x => a * h x) = a * mean w h := by
  obtain ⟨Λ, ho, hl, hp⟩ := exists_lat (exists_periods hs)
  rw [mean_eq (h := fun x => a * h x) ⟨hs.1.comp (a * ·), hs.2.mul_left⟩ ho hl fun x y hy => by rw [hp hy x],
    mean_eq hs ho hl fun x y hy => hp hy x, ← mul_finsum, mul_div_assoc]

theorem mean_add {f g : w.adicCompletion K → ℂ} (hf : ArtinAllFieldsProofs.Z.IsLocalSchwartz w f) (hg : ArtinAllFieldsProofs.Z.IsLocalSchwartz w g) :
    mean w (fun x => f x + g x) = mean w f + mean w g := by
  obtain ⟨Λ, ho, hl, hp⟩ := exists_lat ((exists_periods hf).and (exists_periods hg))
  have p1 : ∀ x, ∀ y ∈ Λ, f (x + y) = f x := fun x y hy => (hp hy).1 x
  have p2 : ∀ x, ∀ y ∈ Λ, g (x + y) = g x := fun x y hy => (hp hy).2 x
  rw [mean_eq (h := fun x => f x + g x) ⟨hf.1.comp₂ hg.1 (· + ·), hf.2.add hg.2⟩ ho hl
      fun x y hy => by rw [p1 x y hy, p2 x y hy], mean_eq hf ho hl p1, mean_eq hg ho hl p2, ← add_div]
  exact congrArg (· / _) (finsum_add_distrib (finite_support hf ho p1) (finite_support hg ho p2))

theorem localSchwartz_zero : ArtinAllFieldsProofs.Z.IsLocalSchwartz w fun _ => 0 := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩

theorem mean_sum {α : Type} (F : Finset α) (f : α → w.adicCompletion K → ℂ) (hf : ∀ a ∈ F, ArtinAllFieldsProofs.Z.IsLocalSchwartz w (f a)) :
    ArtinAllFieldsProofs.Z.IsLocalSchwartz w (fun x => ∑ a ∈ F, f a x) ∧ mean w (fun x => ∑ a ∈ F, f a x) = ∑ a ∈ F, mean w (f a) := by
  induction F using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨localSchwartz_zero, ?_⟩
    rw [mean_eq localSchwartz_zero (isOpen_localIntegers w) le_rfl fun _ _ _ => rfl]
    simp
  | insert a F ha ih =>
    obtain ⟨h1, h2⟩ := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have h0 := hf a (Finset.mem_insert_self a F)
    simp only [Finset.sum_insert ha]
    exact ⟨⟨h0.1.comp₂ h1.1 (· + ·), h0.2.add h1.2⟩, (mean_add h0 h1).trans (by rw [h2])⟩

theorem mean_translate {h : w.adicCompletion K → ℂ} (hs : ArtinAllFieldsProofs.Z.IsLocalSchwartz w h) (t : w.adicCompletion K) :
    mean w (fun x => h (x + t)) = mean w h := by
  obtain ⟨Λ, ho, hl, hp⟩ := exists_lat (exists_periods hs)
  have p1 : ∀ x, ∀ y ∈ Λ, h (x + y + t) = h (x + t) := fun x y hy => by rw [add_right_comm]; exact hp hy _
  rw [mean_eq (h := fun x => h (x + t)) ⟨hs.1.comp_continuous (continuous_id.add continuous_const),
      hs.2.comp_homeomorph (Homeomorph.addRight t)⟩ ho hl p1, mean_eq hs ho hl fun x y hy => hp hy x,
    ← finsum_comp_equiv (Equiv.addRight (QuotientAddGroup.mk t : w.adicCompletion K ⧸ Λ)) (f := fun q => h q.out)]
  refine congrArg (· / _) (finsum_congr fun q => ?_)
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [out_eq (h := fun x => h (x + t)) p1 g]
  exact (out_eq (fun x y hy => hp hy x) (g + t)).symm

theorem mean_neg {h : w.adicCompletion K → ℂ} (hs : ArtinAllFieldsProofs.Z.IsLocalSchwartz w h) : mean w (fun x => h (-x)) = mean w h := by
  have := mean_comp (-1 : (w.adicCompletion K)ˣ) hs
  rw [localAbs_eq_one_of_unit (x := -1) (by rw [Units.val_neg, Units.val_one, Valuation.map_neg, map_one]), Complex.ofReal_one, one_mul] at this
  simpa using this

variable {V : Subgroup (w.adicCompletion K)ˣ}

theorem isCompact_image (hVo : IsOpen (V : Set (w.adicCompletion K)ˣ)) (hV : ∀ u ∈ V, Valued.v (u : w.adicCompletion K) = 1) :
    IsCompact (Units.val '' (V : Set (w.adicCompletion K)ˣ)) := by
  have h0 : IsCompact (Units.val ⁻¹' shell w 0 : Set (w.adicCompletion K)ˣ) := by
    rw [Units.isOpenEmbedding_val.isEmbedding.isCompact_iff, Set.image_preimage_eq_of_subset fun x hx =>
      ⟨Units.mk0 x (shell_iff.1 hx).1, rfl⟩]
    exact isCompact_shell w 0
  exact (h0.of_isClosed_subset (V.isClosed_of_isOpen hVo) fun u hu =>
    shell_iff.2 ⟨u.ne_zero, by rw [Units.mk0_val, valuation_eq_one_iff_lv_eq_zero.1 (hV u hu), neg_zero]⟩).image Units.continuous_val

def fU (V : Subgroup (w.adicCompletion K)ˣ) (c : (w.adicCompletion K)ˣ →* ℂˣ) : w.adicCompletion K → ℂ :=
  fun x => ind V x * ArtinAllFieldsProofs.Z.X.quasiCharacterFun c x

theorem cfun_units_val (c : (w.adicCompletion K)ˣ →* ℂˣ) (x : (w.adicCompletion K)ˣ) :
    ArtinAllFieldsProofs.Z.X.quasiCharacterFun c (x : w.adicCompletion K) = (c x : ℂ) := by
  simp [ArtinAllFieldsProofs.Z.X.quasiCharacterFun, Units.mk0_val]

theorem restrictedChar_eq_zero_of_notMem (c : (w.adicCompletion K)ˣ →* ℂˣ) {x : w.adicCompletion K}
    (h : x ∉ Units.val '' (V : Set (w.adicCompletion K)ˣ)) : fU V c x = 0 := by
  rw [fU, ind, Set.indicator_of_notMem h, zero_mul]

theorem restrictedChar_of_mem (c : (w.adicCompletion K)ˣ →* ℂˣ) {u : (w.adicCompletion K)ˣ} (h : u ∈ V) :
    fU V c (u : w.adicCompletion K) = c u := by
  rw [fU, ind, Set.indicator_of_mem (Set.mem_image_of_mem _ h), Pi.one_apply, one_mul, cfun_units_val]

theorem schwartz_restrictedChar (hVo : IsOpen (V : Set (w.adicCompletion K)ˣ)) (hV : ∀ u ∈ V, Valued.v (u : w.adicCompletion K) = 1)
    {c : (w.adicCompletion K)ˣ →* ℂˣ} (hc : IsLocallyConstant c) : ArtinAllFieldsProofs.Z.IsLocalSchwartz w (fU V c) := by
  refine ⟨(IsLocallyConstant.iff_exists_open _).2 fun x => ?_, HasCompactSupport.intro (isCompact_image hVo hV) fun x hx => restrictedChar_eq_zero_of_notMem c hx⟩
  by_cases hx : x ∈ Units.val '' (V : Set (w.adicCompletion K)ˣ)
  · obtain ⟨u, hu, rfl⟩ := hx
    refine ⟨Units.val '' ((V : Set (w.adicCompletion K)ˣ) ∩ c ⁻¹' {c u}),
      Units.isOpenEmbedding_val.isOpenMap _ (hVo.inter (hc _)), ⟨u, ⟨hu, rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨z, ⟨hz, e⟩, rfl⟩
    rw [restrictedChar_of_mem c hz, restrictedChar_of_mem c hu, show c z = c u from e]
  · exact ⟨_, (isCompact_image hVo hV).isClosed.isOpen_compl, hx, fun z hz => by rw [restrictedChar_eq_zero_of_notMem c hz, restrictedChar_eq_zero_of_notMem c hx]⟩

theorem localSchwartz_indicator_unitSubgroup (hVo : IsOpen (V : Set (w.adicCompletion K)ˣ)) (hV : ∀ u ∈ V, Valued.v (u : w.adicCompletion K) = 1) :
    ArtinAllFieldsProofs.Z.IsLocalSchwartz w (ind V) := by
  have h := schwartz_restrictedChar hVo hV (c := 1) (IsLocallyConstant.const 1)
  convert h using 1
  funext x
  by_cases hx : x ∈ Units.val '' (V : Set (w.adicCompletion K)ˣ)
  · obtain ⟨u, hu, rfl⟩ := hx
    rw [restrictedChar_of_mem _ hu, ind, Set.indicator_of_mem (Set.mem_image_of_mem _ hu)]; rfl
  · rw [restrictedChar_eq_zero_of_notMem _ hx, ind, Set.indicator_of_notMem hx]

theorem mean_ind_ne_zero (hVo : IsOpen (V : Set (w.adicCompletion K)ˣ)) (hV : ∀ u ∈ V, Valued.v (u : w.adicCompletion K) = 1) :
    mean w (ind V) ≠ 0 := by
  have hs := localSchwartz_indicator_unitSubgroup hVo hV
  obtain ⟨Λ, ho, hl, hp⟩ := exists_lat (exists_periods hs)
  have hp' : ∀ x, ∀ y ∈ Λ, ind V (x + y) = ind V x := fun x y hy => hp hy x
  rw [mean_eq hs ho hl hp']
  refine div_ne_zero ?_ (Nat.cast_ne_zero.2 (index_ne_zero ho))
  have hf := finite_support hs ho hp'
  rw [finsum_eq_sum_of_support_subset _ (s := hf.toFinset) (by simp [Function.support]),
    Finset.sum_congr rfl (g := fun _ => (1 : ℂ)) fun q hq => by
      have := hf.mem_toFinset.1 hq
      exact Set.indicator_of_mem (by_contra fun h => this (Set.indicator_of_notMem h _)) _]
  rw [Finset.sum_const, nsmul_one, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
  refine ⟨QuotientAddGroup.mk 1, hf.mem_toFinset.2 ?_⟩
  show ind V (QuotientAddGroup.mk (1 : w.adicCompletion K) : w.adicCompletion K ⧸ Λ).out ≠ 0
  rw [out_eq hp', ind, Set.indicator_of_mem (show (1 : w.adicCompletion K) ∈ Units.val '' (V : Set (w.adicCompletion K)ˣ) from ⟨1, one_mem _, rfl⟩)]
  exact one_ne_zero

theorem characterOnSubgroup_mul (c : (w.adicCompletion K)ˣ →* ℂˣ) {v : (w.adicCompletion K)ˣ} (hv : v ∈ V) (x : w.adicCompletion K) :
    fU V c ((v : w.adicCompletion K) * x) = (c v : ℂ) * fU V c x := by
  by_cases hx : x ∈ Units.val '' (V : Set (w.adicCompletion K)ˣ)
  · obtain ⟨u, hu, rfl⟩ := hx
    rw [← Units.val_mul, restrictedChar_of_mem c (mul_mem hv hu), restrictedChar_of_mem c hu, map_mul, Units.val_mul]
  · rw [restrictedChar_eq_zero_of_notMem c hx, mul_zero, restrictedChar_eq_zero_of_notMem c]
    rintro ⟨z, hz, e⟩
    exact hx ⟨v⁻¹ * z, mul_mem (inv_mem hv) hz, by rw [Units.val_mul, e, Units.inv_mul_cancel_left]⟩

theorem fourier_mul (hVo : IsOpen (V : Set (w.adicCompletion K)ˣ)) (hV : ∀ u ∈ V, Valued.v (u : w.adicCompletion K) = 1)
    {c : (w.adicCompletion K)ˣ →* ℂˣ} (hc : IsLocallyConstant c) {v : (w.adicCompletion K)ˣ} (hv : v ∈ V)
    (u : w.adicCompletion K) : ArtinAllFieldsProofs.Z.fourier w (fU V c) (u * v) = (c v : ℂ)⁻¹ * ArtinAllFieldsProofs.Z.fourier w (fU V c) u := by
  have hs := schwartz_restrictedChar hVo hV hc
  unfold ArtinAllFieldsProofs.Z.fourier
  rw [← mul_assoc, mul_comm _ (ArtinSoluble.X.Katz.selfDual (K := K) {w} : ℂ), mul_assoc]
  congr 1
  have := mean_comp v (localSchwartz_mul_of_isLocallyConstant hs (isLocallyConstant_localAddChar_mul (u * (v : w.adicCompletion K))))
  rw [localAbs_eq_one_of_unit (hV v hv), Complex.ofReal_one, one_mul] at this
  rw [← this, ← mean_const_mul _ (localSchwartz_mul_of_isLocallyConstant hs (isLocallyConstant_localAddChar_mul u))]
  congr 1
  funext x
  rw [characterOnSubgroup_mul c (inv_mem hv), map_inv, Units.val_inv_eq_inv_val, mul_assoc u, Units.mul_inv_cancel_left, mul_assoc]

set_option maxHeartbeats 400000 in
theorem localSchwartz_fourier {f : w.adicCompletion K → ℂ} (hs : ArtinAllFieldsProofs.Z.IsLocalSchwartz w f) (hO : ∀ x, f x ≠ 0 → x ∈ OO w) :
    ArtinAllFieldsProofs.Z.IsLocalSchwartz w (ArtinAllFieldsProofs.Z.fourier w f) := by
  obtain ⟨Λ, ho, hl, hp⟩ := exists_lat (exists_periods hs)
  refine ⟨(IsLocallyConstant.iff_exists_open _).2 fun u => ⟨{z | z - u ∈ OO w}, (isOpen_localIntegers w).preimage (continuous_sub_right u),
    by simp, fun z hz => ?_⟩, ?_⟩
  · show ArtinAllFieldsProofs.Z.fourier w f z = ArtinAllFieldsProofs.Z.fourier w f u
    unfold ArtinAllFieldsProofs.Z.fourier
    refine congrArg (fun g => (ArtinSoluble.X.Katz.selfDual (K := K) {w} : ℂ) * mean w g) (funext fun x => ?_)
    by_cases hx : f x = 0
    · simp [hx]
    have hz1 : ‖z - u‖ ≤ 1 := mem_localIntegers_iff_norm_le_one₂.1 (show z - u ∈ OO w from hz)
    have hx1 : ‖x‖ ≤ 1 := mem_localIntegers_iff_norm_le_one₂.1 (hO x hx)
    congr 1
    rw [show z * x = u * x + (z - u) * x by ring, localAddChar_add₂,
      localAddChar_eq_one_of_mem_localIntegers (x := (z - u) * x) (mem_localIntegers_iff_norm_le_one₂.2 ((norm_mul (z - u) x).trans_le (mul_le_one₀ hz1 (norm_nonneg x) hx1))),
      mul_one]
  · have hU : (fun t : Unit → ArtinAllFieldsProofs.Z.FiniteAdeles₆ K => Ad.ev w (t ())) ⁻¹' (Λ : Set (w.adicCompletion K)) ∈ 𝓝 (0 : Unit → ArtinAllFieldsProofs.Z.FiniteAdeles₆ K) :=
      (ho.preimage ((Ad.continuous_ev w).comp (continuous_apply ()))).mem_nhds (by simp [Λ.zero_mem])
    obtain ⟨m, hm, hms⟩ := (ArtinSoluble.Z.K.hasBasis_box (0 : Unit → ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)).mem_iff.1 hU
    obtain ⟨hc, -, -⟩ := ArtinSoluble.Z.K.perp (Ad.boxGrp Unit Set.univ (m : K)) (ArtinSoluble.Z.K.isCompact_box _ _)
      (ArtinSoluble.Z.K.isClopen_box _ _ (Nat.cast_ne_zero.2 hm)).2
    refine HasCompactSupport.intro (hc.image ((Ad.continuous_ev w).comp (continuous_apply ()))) fun u hu => ?_
    obtain ⟨y, hy, hne⟩ : ∃ y ∈ Λ, localAdditiveCharacter w (u * y) ≠ 1 := by
      by_contra h
      push_neg at h
      refine hu ⟨fun _ => single w u, fun t ht => ?_, ev_single_self u⟩
      have e : (fun _ : Unit => single w u) ⬝ᵥ t = single w (u * Ad.ev w (t ())) := Ad.ev_ext fun v => by
        rcases eq_or_ne v w with rfl | hh
        · simp [dotProduct, ev_single_self]
        · simp [dotProduct, ev_single_ne hh]
      rw [e, ← localAddChar_eq_psi_single]
      exact h _ (hms ht)
    have h1 := mean_translate (localSchwartz_mul_of_isLocallyConstant hs (isLocallyConstant_localAddChar_mul u)) y
    have h2 : (fun x => f (x + y) * localAdditiveCharacter w (u * (x + y))) = fun x => localAdditiveCharacter w (u * y) * (f x * localAdditiveCharacter w (u * x)) :=
      funext fun x => by rw [hp hy x, mul_add, localAddChar_add₂]; ring
    rw [h2, mean_const_mul _ (localSchwartz_mul_of_isLocallyConstant hs (isLocallyConstant_localAddChar_mul u))] at h1
    have h3 : (localAdditiveCharacter w (u * y) - 1) * mean w (fun x => f x * localAdditiveCharacter w (u * x)) = 0 := by rw [sub_mul, h1, one_mul, sub_self]
    rw [ArtinAllFieldsProofs.Z.fourier, (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hne), mul_zero]

end ArtinAllFieldsLemmas.FiniteOrderTateZeta
