import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Patching.RepresentationDefs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.Axis
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.FrobeniusPolynomials
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Nonvanishing.GeneralPrimes
noncomputable section
namespace ArtinSoluble.L.Rep
open Lines Polynomial IsLocalRing
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ R ι : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing R]
  [Fintype ι] [DecidableEq ι] {S : Lev D.K}
variable {X : ArtinSoluble.R.Slice D.toR} [X.Principal]

open ArtinSoluble.R.Setting Matrix in
theorem GaloisFormIrreducibility.span_V (D : ArtinSoluble.R.Setting p) {κ : Type} [Field κ] {θ : D.W →* κˣ} (hθ : ∀ γ, (θ γ).1 ^ 2 = 1 → γ = 1) :
    Submodule.span κ (Set.range fun g : commutator D.GK => D.V θ g) = ⊤ := by
  rw [eq_top_iff, ← (Matrix.stdBasis κ (ZMod p) (ZMod p)).span_eq, Submodule.span_le]
  rintro _ ⟨⟨i, j⟩, rfl⟩
  have cm : ∀ a b : D.GK, ∃ c : commutator D.GK, c.1 * (b * a) = a * b := fun a b =>
    ⟨⟨a * b * a⁻¹ * b⁻¹, Subgroup.commutator_mem_commutator trivial trivial⟩, by simp [mul_assoc]⟩
  have rot : ∀ a, ∃ l : D.GK, ∀ j, D.act l j = a + j := fun a => by
    obtain ⟨l, hl, hr, -⟩ := (Layer.isAnticyclotomic_top (D := D)).abelian.exists_rot a
    exact ⟨⟨l, (D.mem_Kω.1 hl).1⟩, fun j => by simp [ArtinSoluble.R.Setting.act, hr, (D.mem_Kω.1 hl).2, add_comm]⟩
  have mul : ∀ (a b : D.GK) j, D.act (a * b).1 j = D.act a (D.act b j) := fun a b j => by_contra fun n => by
    have := congrFun₂ (map_mul (D.V θ) a b) (D.act (a * b).1 j) j
    generalize a * b = c at *
    simp [Matrix.mul_apply, D.V_apply, n] at this
  obtain ⟨m, hm⟩ : ∃ m : commutator D.GK, D.act m.1 j = i := by
    obtain ⟨s, sK, hs⟩ : ∃ s ∈ D.K, D.ω s = -1 := ⟨_, D.σK.2, by simp⟩
    have : NeZero (2 : ZMod p) := ⟨Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact D.p_ne_two)⟩
    obtain ⟨l, hl⟩ := rot ((i - j) / 2)
    obtain ⟨c, e⟩ := cm l ⟨s, sK⟩
    have := congrArg (fun g : D.GK => D.act g (D.rot s - j - (i - j) / 2)) e
    simp only [mul, hl] at this
    refine ⟨c, (congrArg _ ?_).trans (this.trans ?_)⟩ <;> simp [ArtinSoluble.R.Setting.act, hs] <;> linear_combination add_halves (i - j)
  obtain ⟨γ, hγ, h⟩ := ArtinSoluble.R.Nine.exists_ξ_eq_pow D
  have u2 : (θ γ).1 ^ 2 ≠ 1 := mt (hθ γ) hγ
  obtain ⟨d, hd⟩ : ∃ d : commutator D.GK, D.V θ d = diagonal fun a => (if a = j then (θ γ).1 else 1) / if a = 1 + j then (θ γ).1 else 1 := by
    obtain ⟨g, h1, -, h3⟩ := h (Pi.single j 1)
    obtain ⟨l, hl⟩ := rot 1
    obtain ⟨c, e⟩ := cm g l
    refine ⟨c, ((Group.isUnit (l * g)).map (D.V θ)).mul_right_cancel ?_⟩
    rw [← map_mul, e, map_mul, map_mul, D.V_K1 θ h1]
    ext a b
    simp only [diagonal_mul, mul_diagonal, h3, D.V_apply, hl]
    by_cases k : a = 1 + b
    · simp only [k, add_right_inj, Pi.single_apply, if_true]; split_ifs <;> simp <;> field_simp
    · simp [k]
  have ne : (θ (D.ξ j m.1)).1 * (((θ γ).1 - 1) * ((θ γ).1 ^ 2 - 1)) ≠ 0 :=
    mul_ne_zero (Units.ne_zero _) (mul_ne_zero (sub_ne_zero.2 fun e => u2 (by rw [e, one_pow])) (sub_ne_zero.2 u2))
  rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ ne, Matrix.stdBasis_eq_single]
  have mem := fun g => Submodule.subset_span (R := κ) (Set.mem_range_self (f := fun g : commutator D.GK => D.V θ g) g)
  convert sub_mem (Submodule.smul_mem _ (θ γ).1 (sub_mem (mem (m * d * d)) (mem (m * d)))) (sub_mem (mem (m * d)) (mem m)) using 1
  ext a b
  simp only [Subgroup.coe_mul, map_mul, hd, Matrix.sub_apply, Matrix.smul_apply, mul_diagonal, smul_eq_mul]
  by_cases k : b = j
  · by_cases l : a = i
    · simp [k, l, D.V_apply, hm]; ring
    · simp [k, l, D.V_apply, hm, Ne.symm l]
  · rw [single_apply_of_col_ne _ _ (Ne.symm k), if_neg k]; split_ifs <;> field_simp <;> ring

theorem GaloisFormIrreducibility.exists_gram (D : ArtinSoluble.R.Setting p) : ∃ g : ZMod p × ZMod p → commutator D.GK,
    (Matrix.of fun i k => (D.V₀ ((g i).1 * (g k).1)).trace).det ≠ 0 := by
  have : IsDomain (MvPowerSeries (Fin D.d) (ZMod p)) := NoZeroDivisors.to_isDomain _
  obtain ⟨κ, _, f, hf⟩ : ∃ (κ : Type) (_ : Field κ) (f : MvPowerSeries (Fin D.d) (ZMod p) →+* κ), Function.Injective f :=
    ⟨FractionRing (MvPowerSeries (Fin D.d) (ZMod p)), inferInstance, _, IsFractionRing.injective _ _⟩
  obtain ⟨g, hg⟩ := Gram.exists_det_ne_zero _ (span_V D (θ := (Units.map f.toMonoidHom).comp D.θ₀)
    fun γ e => D.θ₀_injective <| Units.ext <| by
      rw [map_one]
      refine (sq_eq_one_iff.1 (hf (by rw [map_pow, map_one]; exact e))).resolve_right fun n => ?_
      have : Fact (2 < p) := ⟨by have := D.seven_le; omega⟩
      have : MvPowerSeries.constantCoeff (D.θ₀ γ).1 = 1 := D.constantCoeff_θ₀ γ
      rw [n, map_neg, map_one] at this; exact ZMod.neg_one_ne_one this)
  refine ⟨g, fun h => hg ?_⟩
  rw [← f.map_zero, ← h, f.map_det, ← D.V_map]
  congr 1; ext i k
  simp [Gram.gram, AddMonoidHom.map_trace, Matrix.map_mul]

theorem GaloisFormIrreducibility.mem_closure_frob {g : D.GK} (hg : eps p g = 1) (hl : KatzDeterminantNonvanishing.el D g = 1) :
    g ∈ closure {φ : D.GK | KatzDeterminantNonvanishing.el D φ = 1 ∧ ∃ w ∉ D.pR, D.Good w ∧ w.IsDeep D.K ∧ w.IsFrob D.K φ} := by
  obtain ⟨x, xε, xl, xg⟩ : ∃ x : D.GK, eps p x = 1 ∧ KatzDeterminantNonvanishing.el D x = 1 ∧ D.toΓ x ≠ 1 := by
    by_contra! no
    obtain ⟨g, b, -, hb⟩ := D.local_rank D.E.v_mem (n := 2) (by have := D.seven_le; omega)
    choose y _ ye yg using fun i => D.exists_toΓ_eq (D.toΓ (g i))
    have := BaseAux.proportional (I := (epsKer p).subgroupOf D.K.toSubgroup)
      (isClosed_singleton.preimage ((eps p).continuous.comp continuous_subtype_val)).isCompact ((BaseAux.scale 1).comp ((b 0).comp D.toΓ))
      ⟨KatzDeterminantNonvanishing.el D, D.B.continuous_ell.comp continuous_subtype_val⟩ (fun x a b => by simp [no x a b]) (ye 0) (ye 1)
    simp [BaseAux.scale_apply, yg, (hb 0 1).2, hb] at this
    exact (hb 1 1).1 (by rw [← yg, no _ (ye 1) this, map_one]) rfl
  rw [mem_closure_iff]
  rintro _ ⟨O, hO, rfl⟩ hgO
  have nb : ∀ (O : Set (𝔾 p)) (g), IsOpen O → g ∈ O → ∃ U : LimitField p, ∀ x ∈ U, g * x ∈ O := fun O g hO hg => by
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hO.preimage (continuous_const_mul g)) (by simpa)
    exact ⟨U.toOpenSubgroup, fun x hx => hU hx⟩
  obtain ⟨U, hU⟩ := nb O g hO hgO
  obtain ⟨y, yO, yε, yl, yg⟩ : ∃ y : D.GK, y.1 ∈ O ∧ eps p y = 1 ∧ KatzDeterminantNonvanishing.el D y = 1 ∧ D.toΓ y ≠ 1 := by
    obtain ⟨n, n0, -, m⟩ := U.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero x.1
    by_cases e : D.toΓ g = 1
    exacts [⟨g * x ^ n, hU _ m, by simp [hg, hl, xε, xl, e, xg, n0.ne']⟩, ⟨g, hgO, hg, hl, e⟩]
  obtain ⟨V, hV⟩ := nb _ _ hO yO
  obtain ⟨q, hq, -, -, new, r, e, -, hM⟩ := chebotarev D.isGoodModulus_basePlaces.toIsPrimeSet y.2 (Set.countable_singleton V)
  have t := hq.moving.not_mem_pPlaces
  have c := KatzDeterminantNonvanishing.of_cl (y := ⟨_, hq.isFrob.1⟩) D.isGoodModulus_basePlaces.pPlaces_subset (KatzDeterminantNonvanishing.cl_ram r)
  exact ⟨⟨_, hq.isFrob.1⟩, by simpa using hV _ (hM V rfl).2, c.2 ▸ yl, q.w, by rw [← one_smul (𝔾 p) q.w]; exact new 1,
    ⟨t, _, hq.isFrob.mem_D, hq.isFrob.1, c.1 ▸ yg⟩, (hq.isFrob.isDeep_iff t).2 (e.trans yε), hq.isFrob⟩

theorem PreRep.exists_trace (M : PreRep X) (hY : HeckeLaws X) {g : D.GK} (hg : eps p g = 1) (hl : D.B.ell g = 0) :
    ∃ l : X.Λ, algebraMap X.Λ M.A l = (M.ρ g).trace ∧ Ideal.Quotient.mk X.𝔓 l = (X.V g).trace := by
  have := M.isLocalHom
  have nρ : ∀ n : ℕ, ∀ᶠ x in nhds g, (M.ρ g).trace - (M.ρ x).trace ∈ maximalIdeal M.A ^ n := fun n =>
    ((Continuous.tendsto' (f := fun x => x⁻¹ * g) (by fun_prop) g 1 (by simp)).eventually (M.isLift.cont n)).mono fun x h => by
      rw [← Matrix.trace_sub, show M.ρ g - M.ρ x = M.ρ x * (M.ρ (x⁻¹ * g) - 1) by rw [mul_sub, ← map_mul, mul_inv_cancel_left, mul_one]]
      exact Ideal.sum_mem _ fun i _ => Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (h j i)
  have near : ∀ {A : Type} [CommRing A] [IsLocalRing A] {r : MatRep D.GK (ZMod p) A}, r.Cont A → ∀ n : ℕ,
      ∀ᶠ x in nhds g, (r g).trace - (r x).trace ∈ maximalIdeal A ^ n := fun h n =>
    (isCont_self_iff.mp (IsCont.sum Finset.univ fun i _ => h i i) n g).mono fun _ h => sub_mem_comm_iff.mp h
  have loc : ∀ {A : Type} [CommRing A] [IsLocalRing A] (f : X.Λ →+* A) [IsLocalHom f] (n : ℕ),
      maximalIdeal X.Λ ^ n ≤ (maximalIdeal A ^ n).comap f := fun f _ n =>
    (Ideal.pow_right_mono (show _ ≤ Ideal.comap f _ from map_nonunit f) n).trans (Ideal.le_comap_pow _ n)
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk X.𝔓) Ideal.Quotient.mk_surjective
  obtain ⟨l, hl⟩ := CA.chevalley_closed ((algebraMap X.Λ M.A).prod (Ideal.Quotient.mk X.𝔓))
    (fun n : ℕ => Ideal.prod (maximalIdeal M.A ^ n) (maximalIdeal X.Λbar ^ n))
    (Antitone.directed_ge fun a b h => Ideal.prod_mono (Ideal.pow_le_pow_right h) (Ideal.pow_le_pow_right h))
    (eq_bot_iff.mpr fun x hx => by
      rw [Submodule.mem_iInf] at hx
      exact Prod.ext ((Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal M.A).ne_top).le ((Submodule.mem_iInf _).mpr fun n => (hx n).1))
        ((Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal X.Λbar).ne_top).le ((Submodule.mem_iInf _).mpr fun n => (hx n).2)))
    (fun n => ⟨n, fun x hx => ⟨loc (algebraMap X.Λ M.A) n hx, loc (Ideal.Quotient.mk X.𝔓) n hx⟩⟩) ((M.ρ g).trace, (X.V g).trace)
    (fun n => by
      obtain ⟨φ, ⟨h1, h2⟩, l, w, hw, hg, hd, hφ⟩ := (((nρ n).and (near (ArtinSoluble.R.Moduli.isRep_V X le_rfl).cont n)).and_frequently
        (mem_closure_iff_frequently.mp (GaloisFormIrreducibility.mem_closure_frob hg hl))).exists
      refine ⟨-(X.H w).coeff 1, ?_⟩
      rw [RingHom.prod_apply, map_neg, map_neg, ← coeff_map, ← coeff_map, ← M.frob w (mt .inr hw) hg hd φ hφ l, hY.H_axis w hw φ hφ]
      simp only [Matrix.coeff_charpolyRev_eq_neg_trace, neg_neg]
      exact ⟨h1, h2⟩)
  exact ⟨l, congrArg Prod.fst hl, congrArg Prod.snd hl⟩

theorem GaloisFormIrreducibility.of_commutator {g : D.GK} (h : g ∈ commutator D.GK) : eps p g = 1 ∧ D.B.ell g = 0 :=
  ⟨by simpa using Abelianization.commutator_subset_ker ((eps p).toMonoidHom.comp D.K.toSubgroup.subtype) h,
    ofAdd_eq_one.1 (MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker (KatzDeterminantNonvanishing.el D) h))⟩

theorem PreRep.exists_gram (M : PreRep X) (h : HeckeLaws X) :
    ∃ (g : ZMod p × ZMod p → D.GK) (G : Matrix _ _ X.Λ), G.det ∉ X.𝔓 ∧
      ∀ i k, (M.ρ (g i * g k)).trace = algebraMap _ _ (G i k) := by
  obtain ⟨g, hg⟩ := GaloisFormIrreducibility.exists_gram D.toR
  have c := fun i k => GaloisFormIrreducibility.of_commutator (mul_mem (g i).2 (g k).2)
  choose G h1 h2 using fun i k => M.exists_trace h (c i k).1 (c i k).2
  refine ⟨fun i => g i, .of G, fun m => hg ?_, fun i k => (h1 i k).symm⟩
  apply ArtinSoluble.R.Nine.axis₀_injective (Y := X)
  rw [map_zero, ← Ideal.Quotient.eq_zero_iff_mem.2 m, RingHom.map_det, RingHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun i k => ?_)
  exact (AddMonoidHom.map_trace X.axis₀ _).trans (h2 i k).symm

end ArtinSoluble.L.Rep
