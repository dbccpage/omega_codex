import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Components
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.KatzMeasure.PartialNorms.Padic
noncomputable section
open scoped Classical
open NumberField Function Topology IsDedekindDomain
namespace ArtinAllFields.Cx.EpsilonCharacter
open Lc ArtinSoluble.Z.K.Ad
open ArtinSoluble.Z.K (padicEmb)
variable {p : ℕ} {K : Type} [Field K] [NumberField K] (T : Set (Pl K)) {v : Pl K}

theorem absNorm_ne (v : Pl K) : Ideal.absNorm v.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot
theorem val_ne (v : Pl K) (x : (Af K)ˣ) : val v x.val ≠ 0 := (x.isUnit.map (val v)).ne_zero

theorem finite_log (x : (Af K)ˣ) : (support fun v : Pl K => WithZero.log (val v x.val)).Finite :=
  (Filter.eventually_cofinite.1 (FiniteAdeleRing.isUnit_iff.1 x.isUnit).2).subset fun v h (e : val v x.val = 1) => h (by simp [e])

def ideleAbsoluteValue : (Af K)ˣ →* ℚ where
  toFun x := ∏ᶠ v : Pl K, (Ideal.absNorm v.asIdeal : ℚ) ^ WithZero.log (val v x.val)
  map_one' := by simp
  map_mul' x y := by
    rw [← finprod_mul_distrib]
    · exact finprod_congr fun v => by rw [Units.val_mul, map_mul, WithZero.log_mul (val_ne v x) (val_ne v y), zpow_add₀ (mod_cast absNorm_ne v)]
    · exact (finite_log x).subset fun v => mt fun e => by simp only [] at e; simp [e]
    · exact (finite_log y).subset fun v => mt fun e => by simp only [] at e; simp [e]

theorem cast_absv_eq_finprod_absNorm_zpow {F : Type} [Field F] [CharZero F] (x : (Af K)ˣ) :
    (ideleAbsoluteValue x : F) = ∏ᶠ v : Pl K, (Ideal.absNorm v.asIdeal : F) ^ WithZero.log (val v x.val) :=
  ((Rat.castHom F).toMonoidHom.map_finprod_of_injective Rat.cast_injective _).trans (by simp)

theorem cast_absv_real_eq_finprod_norm (x : (Af K)ˣ) : (ideleAbsoluteValue x : ℝ) = ∏ᶠ v : Pl K, ‖ev v x.val‖ := by
  refine (cast_absv_eq_finprod_absNorm_zpow x).trans (finprod_congr fun v => ?_)
  rw [FinitePlace.norm_def, ← val_eq, WithZeroMulInt.toNNReal_neg_apply _ (val_ne v x), WithZero.toAdd_unzero_eq_log]
  simp

theorem absv_princ_eq_inv_abs_norm (x : Kˣ) : ideleAbsoluteValue (princ x) = |Algebra.norm ℚ x.val|⁻¹ := Rat.cast_injective (α := ℝ) (by
  rw [cast_absv_real_eq_finprod_norm, ← FinitePlace.prod_eq_inv_abs_norm x.ne_zero, ← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  exact finprod_congr fun v => (FinitePlace.equivHeightOneSpectrum_symm_apply v x.val).symm)

theorem absv_eq_one_of_val_eq_one {x : (Af K)ˣ} (h : ∀ v, val v x.val = 1) : ideleAbsoluteValue x = 1 := by simp [ideleAbsoluteValue, h]

theorem absv_unif_eq_inv_absNorm (v : Pl K) : ideleAbsoluteValue (unif v) = (Ideal.absNorm v.asIdeal : ℚ)⁻¹ :=
  (finprod_eq_single _ v fun w h => by simp [valuation_unif, h]).trans (by simp [valuation_unif])

theorem isLocallyConstant_absv : IsLocallyConstant (ideleAbsoluteValue (K := K)) := (IsLocallyConstant.iff_exists_open _).2 fun x =>
  ⟨_, ((isOpen_integral_finiteAdeles₂.preimage Units.continuous_val).inter (isOpen_integral_finiteAdeles₂.preimage Units.continuous_coe_inv)).preimage (continuous_const_mul x⁻¹),
    by simp, fun y h => by
      rw [← mul_inv_cancel_left x y, map_mul, absv_eq_one_of_val_eq_one fun v => isSUnit_of_mem ∅ h.1 h.2 v id, mul_one]⟩

theorem norm_nonneg [IsTotallyComplex K] (x : K) : 0 ≤ Algebra.norm ℚ x := by
  open ComplexOrder in
  have : 0 ≤ algebraMap ℚ ℂ (Algebra.norm ℚ x) := by
    rw [Algebra.norm_eq_prod_embeddings, ← Fintype.prod_equiv (RingHom.equivRatAlgHom ..) (fun σ : K →+* ℂ => σ x) (fun σ : K →ₐ[ℚ] ℂ => σ x) fun _ => rfl,
      ← Finset.prod_fiberwise _ InfinitePlace.mk]
    refine Finset.prod_nonneg fun w _ => ?_
    obtain ⟨σ, rfl⟩ : ∃ σ, InfinitePlace.mk σ = w := ⟨_, w.mk_embedding⟩
    rw [Finset.prod_congr (s₂ := {σ, ComplexEmbedding.conjugate σ}) _ fun _ _ => rfl, Finset.prod_pair]
    · exact mul_star_self_nonneg _
    · exact fun h => IsTotallyComplex.complexEmbedding_not_isReal σ h.symm
    · ext τ; rw [Finset.mem_filter_univ, eq_comm, InfinitePlace.mk_eq_iff]; simp [eq_comm]
  simpa using this.1

theorem totallyComplex_of {n : ℕ} {ζ : K} (h : IsPrimitiveRoot ζ n) (hn : 2 < n) : IsTotallyComplex K :=
  nrRealPlaces_eq_zero_iff.1 (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hn h)

variable [hp : Fact p.Prime]

theorem absNorm_wild (h : v ∈ wild p K) : ∃ k, Ideal.absNorm v.asIdeal = p ^ k := by
  have := Ideal.absNorm_dvd_norm_of_mem h
  rw [← map_natCast (algebraMap ℤ (𝓞 K)), Algebra.norm_algebraMap] at this
  exact ((Nat.dvd_prime_pow hp.out).1 (show v.asIdeal.absNorm ∣ p ^ Module.finrank ℤ (𝓞 K) by exact_mod_cast this)).imp fun _ => And.right

theorem absNorm_tame (h : v ∉ wild p K) : ¬ p ∣ Ideal.absNorm v.asIdeal := fun d => h <| by
  have := (Ideal.absNorm_ne_zero_iff _).1 (absNorm_ne v)
  have := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  exact Ideal.Quotient.eq_zero_iff_mem.1 ((ringChar.spec (𝓞 K ⧸ v.asIdeal) p).2
    ((Nat.prime_dvd_prime_iff_eq hp.out (CharP.prime_ringChar (𝓞 K ⧸ v.asIdeal))).1
      ((prime_dvd_char_iff_dvd_card (R := 𝓞 K ⧸ v.asIdeal) p).2 (by rwa [← Nat.card_eq_fintype_card]))).symm.dvd)

variable (p) in
open Cardinal in
theorem nonempty_emb : Nonempty (ℂ →+* ℂ_[p]) := by
  have h : #ℚ_[p] ≤ 𝔠 := mk_quotient_le.trans ((mk_subtype_le (α := ℕ → ℚ) _).trans (by simp))
  have : #(PadicAlgCl p) = 𝔠 := ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans (max_le h aleph0_le_continuum)).antisymm
    ((continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans (mk_le_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective))
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := ℂ) (L := PadicAlgCl p) (mk_complex ▸ aleph0_lt_continuum)
    (Cardinal.eq.1 (mk_complex.trans this.symm))
  exact ⟨(algebraMap _ _).comp e.toRingHom⟩

theorem prod_padicEmb (ι : ℂ →+* ℂ_[p]) (a : K) : ∏ σ, padicEmb ι σ (algebraMap K (Af K) a) = (Algebra.norm ℚ a : ℚ) := by
  rw [← map_ratCast ι, ← eq_ratCast (algebraMap ℚ ℂ), Algebra.norm_eq_prod_embeddings, map_prod]
  refine Fintype.prod_equiv (RingHom.equivRatAlgHom ..) _ _ fun σ => ?_
  obtain ⟨w, h, -⟩ := existsUnique_induces ι σ
  obtain ⟨e, -, h1, -, h2⟩ := padicEmb_spec h
  exact (h2 _).trans (h1 a)

variable (p K) in
theorem exists_continuous_padicNorm_hom : ∃ f : Af K →* ℚ_[p], Continuous f ∧ (∀ a, f (algebraMap K _ a) = (Algebra.norm ℚ a : ℚ)) ∧
    ∀ x y, (∀ v ∈ wild p K, ev v x = ev v y) → f x = f y := by
  obtain ⟨ι⟩ := nonempty_emb p
  choose f hf using fun z : Af K => RingHom.mem_fieldRange.1 (ArtinSoluble.X.Katz.PadicPartialNorm.prod_mem (ι := ι) (Φ := .univ) (S := .univ) (T := .univ) (by simp) z)
  choose w hw using fun σ : K →+* ℂ => (existsUnique_induces ι σ).exists
  choose e _ _ _ he using fun σ => padicEmb_spec (hw σ)
  replace he : ∀ σ x, padicEmb ι σ x = e σ (ev (w σ) x) := he
  have inj := (algebraMap ℚ_[p] ℂ_[p]).injective
  refine ⟨⟨⟨f, inj (by simp [hf, he])⟩, fun x y => inj (by simp [hf, he, Finset.prod_mul_distrib])⟩, ?_, fun a => inj ?_, fun x y h => inj ?_⟩
  · exact (algebraMap_isometry ℚ_[p] ℂ_[p]).comp_continuous_iff.1
      ((continuous_finset_prod _ fun σ _ => continuous_padicEmb ι σ).congr fun x => (hf x).symm)
  · simp [hf, prod_padicEmb]
  · simp [hf, he, fun σ => h (w σ) ((exists_induces ι _).1 ⟨σ, hw σ⟩)]

variable (p) in
def nm : Af K →* ℚ_[p] := (exists_continuous_padicNorm_hom p K).choose

@[fun_prop] theorem continuous_adelicPadicNorm : Continuous (nm p (K := K)) := (exists_continuous_padicNorm_hom p K).choose_spec.1
theorem adelicPadicNorm_algebraMap (a : K) : nm p (algebraMap K (Af K) a) = (Algebra.norm ℚ a : ℚ) := (exists_continuous_padicNorm_hom p K).choose_spec.2.1 a
theorem adelicPadicNorm_congr {x y : Af K} (h : ∀ v ∈ wild p K, ev v x = ev v y) : nm p x = nm p y := (exists_continuous_padicNorm_hom p K).choose_spec.2.2 x y h

theorem eq_adelicPadicNorm {f : Af K → ℚ_[p]} (c : Continuous f) (h : ∀ a, f (algebraMap K _ a) = (Algebra.norm ℚ a : ℚ)) (x) : f x = nm p x :=
  ArtinSoluble.Z.K.Ad.denseRange_algebraMap.induction_on x (isClosed_eq c continuous_adelicPadicNorm) fun a => by rw [h, adelicPadicNorm_algebraMap]

theorem algebraMap_nm_eq_prod_padicEmb (ι : ℂ →+* ℂ_[p]) (x : Af K) : algebraMap ℚ_[p] ℂ_[p] (nm p x) = ∏ σ, padicEmb ι σ x :=
  ArtinSoluble.Z.K.Ad.denseRange_algebraMap.induction_on x (isClosed_eq (by fun_prop) (continuous_finset_prod _ fun σ _ => continuous_padicEmb ι σ))
    fun a => by rw [prod_padicEmb, adelicPadicNorm_algebraMap, map_ratCast]

theorem nm_eq_one_of_part_wild_eq_one {x : (Af K)ˣ} (h : part (wild p K) x = 1) : nm p x.val = 1 :=
  (adelicPadicNorm_congr (y := (part (wild p K) x).val) fun v m => by rw [ev_part, if_pos m]).trans (by simp [h])

variable (p K) in
theorem wild_nonempty : (wild p K).Nonempty :=
  let ⟨ι⟩ := nonempty_emb p
  (existsUnique_induces ι (Classical.arbitrary (K →+* ℂ))).exists.imp fun w h => (exists_induces ι w).1 ⟨_, h⟩

variable (p) in
theorem dense_induction {C : Set (Af K)ˣ} (c : IsClosed C) (h : ∀ a t, part (wild p K) t = 1 → princ a * t ∈ C) (x) : x ∈ C := by
  by_contra hx
  have hU : (x * ·) ⁻¹' Cᶜ ∈ 𝓝 1 := (c.isOpen_compl.preimage (continuous_const_mul x)).mem_nhds (by simpa using hx)
  rw [Units.isInducing_embedProduct.nhds_eq_comap] at hU
  obtain ⟨V, hV, sub⟩ := hU
  obtain ⟨m, m0, hm⟩ := (hasBasis_box (1 : Bool → Af K)).mem_iff.1
    (Continuous.tendsto (f := fun z : Bool → Af K => (z true, MulOpposite.op (z false))) (by fun_prop) 1 hV)
  obtain ⟨a, ha⟩ := ArtinSoluble.Z.K.Ad.denseRange_algebraMap.exists_mem_open
    ((isClopen_box .univ (1 : Unit → Af K) (m := m * p) (by simp [m0, hp.out.ne_zero])).2.preimage
      (f := fun (z : Af K) _ => x⁻¹.val * z) (by fun_prop)) ⟨x, by simp [mem_box]⟩
  have le (v : Pl K) : val v (x⁻¹.val * algebraMap K _ a - 1) ≤ v.valuation K m * v.valuation K p := by simpa using mem_box.1 ha () v trivial
  have one (v) (hv : v ∈ wild p K) : val v (x⁻¹.val * algebraMap K _ a) = 1 := by
    rw [← (val v).map_one_add_of_lt (((le v).trans (mul_le_of_le_one_left' (valuation_nat_le v m))).trans_lt (mem_wild.1 hv)), add_sub_cancel]
  obtain ⟨a, rfl⟩ : IsUnit a := Ne.isUnit fun e => by obtain ⟨v, hv⟩ := wild_nonempty p K; simpa [e] using one v hv
  obtain ⟨u, hu⟩ : ∃ u, x⁻¹ * princ a = u := ⟨_, rfl⟩
  rw [show x⁻¹.val * algebraMap K _ a = u from congrArg Units.val hu] at le one
  have key (u : (Af K)ˣ) (h : ∀ v ∈ wild p K, val v (u.val - 1) ≤ v.valuation K m * v.valuation K p) (v : Pl K) :
      val v ((part (wild p K) u).val - 1) ≤ v.valuation K m := by
    by_cases hv : v ∈ wild p K
    · simpa [val_eq, ev_part, hv] using (h v hv).trans (mul_le_of_le_one_right' (valuation_nat_le v p))
    · simp [val_eq, ev_part, hv]
  refine @sub (part (wild p K) u) (@hm (fun b => (part (wild p K) (bif b then u else u⁻¹)).val) (mem_box.2 fun b v _ => key _ (fun v hv => ?_) v)) ?_
  · cases b
    · rw [cond_false, ← mul_one (val v _), ← one v hv, ← map_mul, sub_one_mul, u.inv_mul, Valuation.map_sub_swap]; exact le v
    · exact le v
  · convert h a (u⁻¹ * part (wild p K) u) (by simp [part_part]) using 1
    simp only [← hu]; group

theorem eq_of_isEps {ε ε' : (Af K)ˣ →* ℤ_[p]ˣ} (h : IsEps p ε) (h' : IsEps p ε') : ε = ε' :=
  MonoidHom.ext <| dense_induction p (isClosed_eq h.cont h'.cont) fun a t e => by
    change ε _ = ε' _
    simpa [h.princ, h'.princ] using Units.ext (PadicInt.ext ((h.tame t e).trans (h'.tame t e).symm))

variable [IsTotallyComplex K]

theorem adelicPadicNorm_mul_ideleAbsoluteValue_princ (a : Kˣ) : nm p (princ a).val * ideleAbsoluteValue (princ a) = 1 := by
  rw [absv_princ_eq_inv_abs_norm, abs_of_nonneg (norm_nonneg _), show (princ a).val = algebraMap K _ a from rfl, adelicPadicNorm_algebraMap]; simp

variable (p K) in
theorem exists_eps : ∃ ε : (Af K)ˣ →* ℤ_[p]ˣ, IsEps p ε ∧ ∀ x, ((ε x : ℤ_[p]) : ℚ_[p]) = nm p x.val * ideleAbsoluteValue x := by
  obtain ⟨f, hf⟩ : ∃ f : (Af K)ˣ →* ℚ_[p], ∀ x, f x = nm p x.val * ideleAbsoluteValue x :=
    ⟨(nm p).comp (Units.coeHom _) * (Rat.castHom _).toMonoidHom.comp ideleAbsoluteValue, fun _ => rfl⟩
  have c : Continuous f := ((continuous_adelicPadicNorm.comp Units.continuous_val).mul (isLocallyConstant_absv.comp Rat.cast).continuous).congr fun x => (hf x).symm
  have pr (a) := (hf _).trans (adelicPadicNorm_mul_ideleAbsoluteValue_princ a)
  have tm (t) (e : part (wild p K) t = 1) := (show f t = ideleAbsoluteValue t by rw [hf, nm_eq_one_of_part_wild_eq_one e, one_mul]).trans (cast_absv_eq_finprod_absNorm_zpow t)
  have one : ∀ x, ‖f x‖ = 1 := dense_induction p (isClosed_eq c.norm continuous_const) fun a t e => by
    change ‖f _‖ = 1
    rw [map_mul, pr, one_mul, tm t e]
    refine finprod_induction (‖·‖ = 1) norm_one (by simp +contextual) fun v => ?_
    by_cases hv : v ∈ wild p K
    · simp [show val v t.val = 1 by simpa [e, hv] using (valuation_part (wild p K) v t).symm]
    · rw [norm_zpow, Padic.norm_natCast_eq_one_iff.2 (hp.out.coprime_iff_not_dvd.2 (absNorm_tame hv)), one_zpow]
  let g : (Af K)ˣ →* ℤ_[p] := ⟨⟨fun x => ⟨f x, (one x).le⟩, PadicInt.ext f.map_one⟩, fun x y => PadicInt.ext (f.map_mul x y)⟩
  exact ⟨g.toHomUnits, ⟨continuous_of_val (c.subtype_mk fun x => (one x).le), fun a => Units.ext (PadicInt.ext (pr a)), tm⟩, hf⟩

theorem isEps : IsEps p (Classical.epsilon (IsEps p (K := K))) := Classical.epsilon_spec ((exists_eps p K).imp fun _ => And.left)

theorem eps_eq (x : (Af K)ˣ) : ((eps p T ℤ_[p] x : ℤ_[p]) : ℚ_[p]) = nm p (part T x).val * ideleAbsoluteValue (part T x) := by
  obtain ⟨ε, h, e⟩ := exists_eps p K
  rw [← e, eq_of_isEps h isEps]; rfl

theorem continuous_eps : Continuous (eps p T ℤ_[p]) := isEps.cont.comp (continuous_part T)

end ArtinAllFields.Cx.EpsilonCharacter
