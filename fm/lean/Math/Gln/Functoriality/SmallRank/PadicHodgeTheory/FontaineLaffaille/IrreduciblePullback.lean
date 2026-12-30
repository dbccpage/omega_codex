import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.FontaineLaffailleStatements
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.LocalGaloisGroupStructure
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.RegularFunctions
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.IrreducibleProducts
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.CompletedTensorFlatness
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing MvPowerSeries
open scoped TensorProduct

namespace TameTaylorWilesSystems.FontaineLaffailleLifts
variable {l : ℕ} [Fact l.Prime]

theorem pull_bar {E E' : Cf l} {R : CompleteNoetherianLocalAlgebra E} {S : CompleteNoetherianLocalAlgebra E'} (f : R.R →+* S.R) (c : Ql l ⊗[OE E] R.R) :
    ∃ c' : Ql l ⊗[OE E'] S.R, ∀ (z : PolarisedDeformation.Pt S) (y : PolarisedDeformation.Pt R), (∀ r, y r = z (f r)) →
      bar z c' = bar y c := by
  induction c using TensorProduct.induction_on with
  | zero => exact ⟨0, fun _ _ _ => by simp⟩
  | tmul a r => exact ⟨a ⊗ₜ f r, fun z y h => by simp [bar, h]⟩
  | add a b ha hb =>
    obtain ⟨a', ha⟩ := ha
    obtain ⟨b', hb⟩ := hb
    exact ⟨a' + b', fun z y h => by rw [map_add, map_add, ha z y h, hb z y h]⟩

theorem gIrrPull : T.GIrrPull := by
  intro l _ E E' le R S f Z hf hS h1 h2
  obtain ⟨z0, -⟩ := hS.1
  obtain ⟨y0, hy0, -⟩ := h1 z0
  refine ⟨⟨y0, hy0⟩, fun c d hcd => ?_⟩
  obtain ⟨c', hc⟩ := pull_bar (S := S) f c
  obtain ⟨d', hd⟩ := pull_bar (S := S) f d
  have key := hS.2 c' d' fun z _ => by
    obtain ⟨y, hy, e⟩ := h1 z
    rw [hc z y e, hd z y e]
    exact hcd y hy
  refine key.imp (fun k y hy => ?_) fun k y hy => ?_
  · obtain ⟨z, e⟩ := h2 y hy
    rw [← hc z y e]
    exact k z trivial
  · obtain ⟨z, e⟩ := h2 y hy
    rw [← hd z y e]
    exact k z trivial

theorem ps_map {E E' : Cf l} (le : E ≤ E') (fd' : FiniteDimensional ℚ_[l] E') {σ : Type} [Finite σ]
    (a : σ → OE E') (ha : ∀ i, ‖(a i : Ql l)‖ < 1) :
    ∃ w : MvPowerSeries σ (OE E) →+* OE E', (∀ i, w (X i) = a i) ∧
      ∀ o : OE E, ((w (algebraMap (OE E) (MvPowerSeries σ (OE E)) o) : OE E') : Ql l) = o := by
  have le' : OE E ≤ OE E' := fun x hx => mem_coefficientRing_iff.2 ⟨le (mem_coefficientRing_iff.1 hx).1, (mem_coefficientRing_iff.1 hx).2⟩
  let _ : Algebra (OE E) (OE E') := (Subring.inclusion le').toAlgebra
  have := complO' fd'
  obtain ⟨f, hf⟩ := TameTaylorWilesSystems.TameRingComponents.ps_ex (O := OE E) (maximalIdeal (OE E')) a fun i => mem_lam.2 (ha i)
  exact ⟨f, hf, fun o => congrArg Subtype.val (f.commutes o)⟩

noncomputable def integersComparisonHom (E : Cf l) : OE E →+* PadicHodge.OE E where
  toFun o := ⟨o.1, (mem_coefficientRing_iff.1 o.2).1, (mem_coefficientRing_iff.1 o.2).2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem psPt : T.PsPt := by
  intro l _ E fd σ _
  refine ⟨fun z => ?_, fun E' a le fd' ha => ?_⟩
  · let E' : Cf l := E ⊔ IntermediateField.adjoin ℚ_[l] (Set.range fun i => z (X i))
    have : FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] (Set.range fun i => z (X i))) :=
      IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
    have fd' : FiniteDimensional ℚ_[l] E' := IntermediateField.finiteDimensional_sup _ _
    have le : E ≤ E' := le_sup_left
    let a : σ → OE E' := fun i => ⟨z (X i), mem_coefficientRing_iff.2
      ⟨(le_sup_right : _ ≤ E') (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩), pt_le _ z _⟩⟩
    obtain ⟨w, h1, h2⟩ := ps_map le fd' a fun i => pt_lt z (TameTaylorWilesSystems.TameRingComponents.X_max fd i)
    let y : MvPowerSeries σ (OE E) →ₐ[OE E] Ql l :=
      { (OE E').subtype.comp w with commutes' := h2 }
    have e : y = z := TameTaylorWilesSystems.TameRingComponents.mvPowerSeries_point_ext fd fun i => congrArg Subtype.val (h1 i)
    exact ⟨E', (integersComparisonHom E').comp w, le, fd', fun s => (congrArg (fun F => F s) e :)⟩
  · obtain ⟨w, h1, h2⟩ := ps_map (E' := E') le fd'
      (fun i => ⟨(a i : Ql l), mem_coefficientRing_iff.2 ⟨(a i).2.1, (a i).2.2⟩⟩) ha
    exact ⟨(integersComparisonHom E').comp w, fun i => Subtype.ext (congrArg Subtype.val (h1 i)), h2⟩
end TameTaylorWilesSystems.FontaineLaffailleLifts
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing MvPowerSeries

namespace TameTaylorWilesSystems.TameLiftingRingPresentation
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

lemma pow_exp {A : Type} [CommRing A] (b : ℕ) (a : A) :
    ∃ r, (1 + a) ^ l ^ b = 1 + a ^ l ^ b + l * a * r := by
  obtain ⟨r, h⟩ := exists_add_pow_prime_pow_eq (Fact.out : l.Prime) (1 : A) a b
  exact ⟨r, by simpa using h⟩

noncomputable def gg (E : Cf l) (b : ℕ) : MvPowerSeries Unit (OE E) := (1 + X ()) ^ l ^ b - 1

lemma X_dvd_gg (b : ℕ) : (X () : MvPowerSeries Unit (OE E)) ∣ gg E b := by
  have := sub_dvd_pow_sub_pow (1 + X () : MvPowerSeries Unit (OE E)) 1 (l ^ b)
  simpa [gg] using this

lemma residueMap_prime_eq_zero : rs E (l : OE E) = 0 := residue_eq_zero_iff_norm_lt_one₃.2 norm_natCast_coefficientRing_lt_one

lemma map_residueMap_eq_X_pow (b : ℕ) : MvPowerSeries.map (rs E) (gg E b) = X () ^ l ^ b := by
  obtain ⟨r, hr⟩ := pow_exp (l := l) b (X () : MvPowerSeries Unit (OE E))
  have h1 : ((l : ℕ) : kl l) = 0 := (map_natCast (rs E) l).symm.trans residueMap_prime_eq_zero
  have h0 : MvPowerSeries.map (rs E) ((l : MvPowerSeries Unit (OE E))) = 0 := by
    rw [map_natCast, ← map_natCast (C (σ := Unit) (R := kl l)) l, h1, map_zero]
  have e : gg E b = X () ^ l ^ b + (l : MvPowerSeries Unit (OE E)) * X () * r := by rw [gg, hr]; ring
  rw [e, map_add, map_mul, map_mul, h0, map_pow]
  simp

lemma dvd_of_unif (b : ℕ) {ϖ : OE E} (h0 : (ϖ : Ql l) ≠ 0)
    (hu : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → ϖ ∣ o) {s w : MvPowerSeries Unit (OE E)}
    (h1 : ‖(ϖ : Ql l)‖ < 1) (h : C ϖ * s = gg E b * w) : gg E b ∣ s := by
  have : IsDomain (MvPowerSeries Unit (OE E)) := NoZeroDivisors.to_isDomain _
  have : IsDomain (MvPowerSeries Unit (kl l)) := NoZeroDivisors.to_isDomain _
  have e0 : MvPowerSeries.map (rs E) (C ϖ : MvPowerSeries Unit (OE E)) = 0 := by
    refine MvPowerSeries.ext fun d => ?_
    rw [coeff_map, coeff_C]; split_ifs <;> simp [residue_eq_zero_iff_norm_lt_one₃.2 h1]
  have e1 := congrArg (MvPowerSeries.map (rs E)) h
  rw [map_mul, map_mul, e0, zero_mul, map_residueMap_eq_X_pow] at e1
  have e2 : MvPowerSeries.map (rs E) w = 0 :=
    (mul_eq_zero.1 e1.symm).resolve_left (pow_ne_zero _ (PowerSeries.X_ne_zero : (PowerSeries.X : PowerSeries (kl l)) ≠ 0))
  have e3 : ∀ d, ∃ c, coeff d w = ϖ * c := fun d => hu _ (residue_eq_zero_iff_norm_lt_one₃.1 (by
    have := congrArg (coeff d) e2
    simpa using this))
  choose c hc using e3
  let c' : MvPowerSeries Unit (OE E) := c
  have e4 : w = C ϖ * c' := MvPowerSeries.ext fun d => by
    rw [coeff_C_mul, hc]; rfl
  rw [e4, mul_left_comm] at h
  have c0 : (C ϖ : MvPowerSeries Unit (OE E)) ≠ 0 := fun e => h0 (by
    have := congrArg (coeff 0) e
    simpa using congrArg Subtype.val this)
  exact ⟨c', mul_left_cancel₀ c0 h⟩

lemma kd_le_zero_of_prime_eq_maximalIdeal (A : CompleteNoetherianLocalAlgebra E) (I : Ideal A.R)
    (h : ∀ P : Ideal A.R, P.IsPrime → I ≤ P → P = maximalIdeal A.R) : PolarisedDeformation.quotientKrullDim A I ≤ (0 : ℕ) := by
  have : Ring.KrullDimLE 0 (A.R ⧸ I) := Ring.krullDimLE_zero_iff.2 fun Q hQ => by
    obtain ⟨M, hM, hQM⟩ := Ideal.exists_le_maximal Q hQ.ne_top
    have le : ∀ K : Ideal (A.R ⧸ I), I ≤ K.comap (Ideal.Quotient.mk I) := fun K r hr => by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hr]; exact zero_mem _
    have e := (h _ (Ideal.comap_isPrime _ Q) (le Q)).trans (h _ (Ideal.comap_isPrime _ M) (le M)).symm
    rw [Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective e]
    exact hM
  exact Ring.krullDimLE_iff.1 this

lemma one_le_dim_ker_point (A : CompleteNoetherianLocalAlgebra E) (x : PolarisedDeformation.Pt A) : (1 : ℕ) ≤ PolarisedDeformation.quotientKrullDim A (RingHom.ker x) := by
  let B := quotientCompleteLocal A (RingHom.ker x) (le_maximalIdeal (RingHom.ker_ne_top _))
  have pr : (RingHom.ker x).IsPrime := RingHom.ker_isPrime _
  have : IsDomain B.R := Ideal.Quotient.isDomain _
  have hb : (⊥ : Ideal B.R).IsPrime := Ideal.isPrime_bot
  have lt : (⊥ : Ideal B.R) < maximalIdeal B.R := by
    refine bot_lt_iff_ne_bot.2 fun c => ?_
    have h1 := l_mem B
    rw [c, Ideal.mem_bot] at h1
    have h2 : ((l : A.R)) ∈ RingHom.ker x := Ideal.Quotient.eq_zero_iff_mem.1 ((map_natCast (Ideal.Quotient.mk _) l).trans h1)
    rw [RingHom.mem_ker, map_natCast] at h2
    exact l_ne h2
  have h3 := Ideal.height_add_one_le_of_lt_of_isPrime lt
  change _ ≤ ringKrullDim B.R
  rw [← maximalIdeal_height_eq_ringKrullDim]
  have h4 : (1 : ℕ∞) ≤ (maximalIdeal B.R).height := (le_add_self).trans h3
  exact_mod_cast h4

lemma gIrr_singleton (A : CompleteNoetherianLocalAlgebra E) (x : PolarisedDeformation.Pt A) : PolarisedDeformation.IsGeometricallyIrreducibleSet A {x} :=
  ⟨⟨x, rfl⟩, fun c d h => by
    rcases mul_eq_zero.1 (h x rfl) with e | e
    · exact .inl fun y hy => hy ▸ e
    · exact .inr fun y hy => hy ▸ e⟩

lemma van_pt (A : CompleteNoetherianLocalAlgebra E) (x : PolarisedDeformation.Pt A) : PolarisedDeformation.van A {x} = RingHom.ker x := by simp [PolarisedDeformation.van]

lemma lift_surj {A B C O : Type} [CommRing O] [CommRing A] [CommRing B] [CommRing C] [Algebra O A] [Algebra O B]
    [Algebra O C] (π : A →ₐ[O] B) (hs : Function.Surjective π) (F : A →ₐ[O] C)
    (h : RingHom.ker π ≤ RingHom.ker F) : ∃ f : B →ₐ[O] C, ∀ s, f (π s) = F s := by
  let e := Ideal.quotientKerAlgEquivOfSurjective hs
  let f := Ideal.Quotient.liftₐ (RingHom.ker π) F fun a ha => h ha
  refine ⟨f.comp e.symm.toAlgHom, fun s => ?_⟩
  have : e.symm (π s) = Ideal.Quotient.mk _ s := e.symm_apply_eq.2 rfl
  change f (e.symm (π s)) = _
  rw [this]
  exact Ideal.Quotient.liftₐ_apply _ _ _ _

section
variable (fd : FiniteDimensional ℚ_[l] E) (b : ℕ) (T : CompleteNoetherianLocalAlgebra E)
  (π : MvPowerSeries Unit (OE E) →ₐ[OE E] T.R) (hs : Function.Surjective π)
  (hk : RingHom.ker π = Ideal.span {gg E b})
include fd hs hk

lemma isT_of : IsRootOfUnityRing b T (π (X ())) := by
  have hg : π (gg E b) = 0 := by
    have : gg E b ∈ RingHom.ker π := hk ▸ Ideal.mem_span_singleton_self _
    exact this
  have hmem : π (X ()) ∈ maximalIdeal T.R := map_max (R := mvPowerSeriesCompleteLocal fd Unit) π (TameTaylorWilesSystems.TameRingComponents.X_max fd ())
  have hrel : (1 + π (X ())) ^ l ^ b = 1 := by
    have : π ((1 + X ()) ^ l ^ b) = 1 := by
      have h := sub_eq_zero.1 (hg ▸ (map_sub π _ _).symm : π ((1 + X ()) ^ l ^ b) - π 1 = 0)
      simpa using h
    simpa using this
  obtain ⟨ϖ, w0, w1, wu⟩ := unif fd
  have step : ∀ r : T.R, algebraMap _ T.R ϖ * r = 0 → r = 0 := fun r h => by
    obtain ⟨s, rfl⟩ := hs r
    have h1 : C ϖ * s ∈ RingHom.ker π := by
      rw [RingHom.mem_ker, map_mul, ← h]
      congr 1
      exact π.commutes ϖ
    rw [hk, Ideal.mem_span_singleton] at h1
    obtain ⟨w, hw⟩ := h1
    have h2 := dvd_of_unif b w0 wu w1 hw
    have h3 : s ∈ RingHom.ker π := hk ▸ Ideal.mem_span_singleton.2 h2
    exact h3
  refine ⟨hmem, hrel, ?_, ?_, ?_, ?_⟩
  · intro A ζ h1 h2
    obtain ⟨F, hF⟩ := TameTaylorWilesSystems.TameRingComponents.exists_mvPowerSeries_algHom_X_eq Unit A (fun _ => ζ - 1) fun _ => h1
    have hFg : F (gg E b) = 0 := by simp [gg, hF, h2]
    obtain ⟨f, hf⟩ := lift_surj π hs F (hk.le.trans (Ideal.span_le.2 (Set.singleton_subset_iff.2 hFg)))
    refine ⟨f, (hf _).trans (hF ()), fun f' h' => ?_⟩
    have : f'.comp π = f.comp π := TameTaylorWilesSystems.TameRingComponents.mvPowerSeries_algHom_ext_completeLocal fd A fun i => by
      change f' (π (X i)) = f (π (X i))
      rw [h', hf, hF]
    exact AlgHom.ext fun r => by
      obtain ⟨s, rfl⟩ := hs r
      exact congrArg (fun G : _ →ₐ[OE E] A.R => G s) this
  · intro r h
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (l_ne (l := l))) w1
    obtain ⟨c, hc⟩ := dvd_of_norm (a := (l : OE E)) (b := ϖ ^ N) (by simpa using l_ne)
      (by simpa using hN.le)
    have h1 : algebraMap _ T.R ϖ ^ N * r = 0 := by
      rw [← map_pow, hc, map_mul, map_natCast, mul_right_comm, Ideal.mem_bot.1 h, zero_mul]
    have h2 : ∀ (N : ℕ) (r : T.R), algebraMap _ T.R ϖ ^ N * r = 0 → r = 0 := fun N => by
      induction N with
      | zero => simp
      | succ N ih => exact fun r h => ih r (step _ (by rw [← mul_assoc, ← pow_succ']; exact h))
    exact h2 N r h1
  · refine kd_le_zero_of_prime_eq_maximalIdeal T _ fun P hP h => ?_
    have hl : (l : T.R) ∈ P := h (Ideal.subset_span ⟨l, norm_natCast_coefficientRing_lt_one, by simp⟩)
    obtain ⟨r, hr⟩ := pow_exp (l := l) b (π (X ()))
    rw [hrel] at hr
    have hy : π (X ()) ∈ P := by
      have e : π (X ()) ^ l ^ b = -(l * π (X ()) * r) := by linear_combination -hr
      exact hP.mem_of_pow_mem _ (e ▸ neg_mem (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hl)))
    refine le_antisymm (le_maximalIdeal hP.ne_top) fun t ht => ?_
    obtain ⟨s, rfl⟩ := hs t
    have h2 : s - C (constantCoeff s) ∈ P.comap π :=
      (TameTaylorWilesSystems.TameRingComponents.xx_le_iff_X_mem (I := P.comap π)).2 (fun _ => hy) (sub_constantCoeff_mem_variableIdeal s)
    have e : π (C (constantCoeff s)) = algebraMap _ T.R (constantCoeff s) := π.commutes _
    have h3 : algebraMap _ T.R (constantCoeff s) ∈ maximalIdeal T.R := by
      have := sub_mem ht (le_maximalIdeal hP.ne_top h2)
      rw [map_sub, sub_sub_cancel, e] at this
      exact this
    have h4 : ‖((constantCoeff s : OE E) : Ql l)‖ < 1 := by
      by_contra c
      exact h3 ((unit_iff.2 c).map _)
    have h5 : algebraMap _ T.R (constantCoeff s) ∈ P := h (Ideal.subset_span ⟨_, h4, rfl⟩)
    have h6 := add_mem (Ideal.mem_comap.1 h2) h5
    rwa [map_sub, e, sub_add_cancel] at h6
  · exact fun x => ⟨gIrr_singleton T x, by rw [van_pt]; exact one_le_dim_ker_point T x⟩
end

theorem tEx' (fd : FiniteDimensional ℚ_[l] E) (b : ℕ) : ∃ (T : CompleteNoetherianLocalAlgebra E)
    (π : MvPowerSeries Unit (OE E) →ₐ[OE E] T.R), Function.Surjective π ∧
      RingHom.ker π = Ideal.span {gg E b} := by
  have hJ : Ideal.span {gg E b} ≤ maximalIdeal (mvPowerSeriesCompleteLocal fd Unit).R := Ideal.span_le.2
    (Set.singleton_subset_iff.2 (by
      obtain ⟨c, hc⟩ := X_dvd_gg (E := E) b
      have h := Ideal.mul_mem_left (maximalIdeal (mvPowerSeriesCompleteLocal fd Unit).R) (c : MvPowerSeries Unit (OE E))
        (TameTaylorWilesSystems.TameRingComponents.X_max fd ())
      have e : gg E b = c * X () := by rw [hc, mul_comm]
      rw [e]; exact h))
  exact ⟨quotientCompleteLocal (mvPowerSeriesCompleteLocal fd Unit) _ hJ, Ideal.Quotient.mkₐ (OE E) _,
    Ideal.Quotient.mkₐ_surjective (OE E) _, Ideal.Quotient.mkₐ_ker (OE E) _⟩

theorem tEx : TEx := fun l _ E b fd => by
  obtain ⟨T, π, hs, hk⟩ := tEx' fd b
  exact ⟨T, π (X ()), isT_of fd b T π hs hk⟩
end TameTaylorWilesSystems.TameLiftingRingPresentation
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B

namespace TameTaylorWilesSystems.Kw
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

noncomputable def toE (E' : Cf l) : OE E' →+* E' where
  toFun x := ⟨x, x.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma coefficientEmbedding_injective (E' : Cf l) : Function.Injective (toE E') := fun x y h =>
  Subtype.ext (congrArg (fun z : E' => (z : Ql l)) h)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem bases_ex (E' : Cf l) (σE : G → Matrix (Fin n) (Fin n) (OE E')) (I : Set G) :
    ∃ (dC dW : ℕ) (zC : Fin dC → Matrix (Fin n) (Fin n) (OE E'))
      (wW : Fin dW → Matrix (Fin n) (Fin n) (OE E')) (F : Finset G),
      dC + dW = n ^ 2 ∧ (∀ g ∈ F, g ∈ I) ∧ (∀ j, ∀ g ∈ I, zC j * σE g = σE g * zC j) ∧
      LinearIndependent E' (fun (j : Fin dW) (m : F × Fin n × Fin n) =>
        (⟨(((wW j * σE m.1 - σE m.1 * wW j) m.2.1 m.2.2 : OE E') : Ql l),
          ((wW j * σE m.1 - σE m.1 * wW j) m.2.1 m.2.2).2.1⟩ : E')) ∧
      LinearIndependent E' (fun (j : Fin dC) (m : Fin n × Fin n) =>
        (⟨((zC j m.1 m.2 : OE E') : Ql l), (zC j m.1 m.2).2.1⟩ : E')) := by
  classical
  set σK : G → Matrix (Fin n) (Fin n) E' := fun g => (σE g).map (toE E')
  let Cs : Submodule E' (Matrix (Fin n) (Fin n) E') :=
    { carrier := {M | ∀ g ∈ I, M * σK g = σK g * M}
      add_mem' := fun ha hb g hg => by rw [add_mul, mul_add, ha g hg, hb g hg]
      zero_mem' := fun g _ => by simp
      smul_mem' := fun c z hz g hg => by rw [smul_mul_assoc, mul_smul_comm, hz g hg] }
  obtain ⟨F, hF, hFc⟩ := exists_finite_subfamily_centralizer σK I
  obtain ⟨Wc, hW⟩ := Submodule.exists_isCompl Cs
  set bC := Module.finBasis E' Cs
  set bW := Module.finBasis E' Wc
  set dC := Module.finrank E' Cs
  set dW := Module.finrank E' Wc
  let MC : Fin dC → Matrix (Fin n) (Fin n) E' := fun j => (bC j : Matrix (Fin n) (Fin n) E')
  let MW : Fin dW → Matrix (Fin n) (Fin n) E' := fun j => (bW j : Matrix (Fin n) (Fin n) E')
  obtain ⟨N, hN⟩ := exists_pow_mul_mem_integers₃ (E := E') (fun p : (Fin dC ⊕ Fin dW) × Fin n × Fin n =>
    ((Sum.elim MC MW p.1 p.2.1 p.2.2 : E') : Ql l)) fun p => (Sum.elim MC MW p.1 p.2.1 p.2.2).2
  let c : E' := (l : E') ^ N
  have c0 : c ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  let zC : Fin dC → Matrix (Fin n) (Fin n) (OE E') := fun j a b => ⟨_, hN (Sum.inl j, a, b)⟩
  let wW : Fin dW → Matrix (Fin n) (Fin n) (OE E') := fun j a b => ⟨_, hN (Sum.inr j, a, b)⟩
  have ez : ∀ j, (zC j).map (toE E') = c • MC j := fun j => by
    refine Matrix.ext fun a b => Subtype.ext ?_
    change (l : Ql l) ^ N * ((MC j a b : E') : Ql l) = ((c * MC j a b : E') : Ql l)
    simp [c]
  have ew : ∀ j, (wW j).map (toE E') = c • MW j := fun j => by
    refine Matrix.ext fun a b => Subtype.ext ?_
    change (l : Ql l) ^ N * ((MW j a b : E') : Ql l) = ((c * MW j a b : E') : Ql l)
    simp [c]
  have inj : Function.Injective (fun M : Matrix (Fin n) (Fin n) (OE E') => M.map (toE E')) :=
    Matrix.map_injective (coefficientEmbedding_injective E')
  refine ⟨dC, dW, zC, wW, F, ?_, hF, fun j g hg => inj ?_, ?_, ?_⟩
  · rw [Submodule.finrank_add_eq_of_isCompl hW, Module.finrank_matrix]; simp [sq]
  · simp only [Matrix.map_mul, ez, smul_mul_assoc, mul_smul_comm]
    exact congrArg (c • ·) ((bC j).2 g hg)
  · refine Fintype.linearIndependent_iff.2 fun v hv j => ?_
    let M : Matrix (Fin n) (Fin n) E' := ∑ j, (v j * c) • MW j
    have hM : ∀ g ∈ F, M * σK g = σK g * M := fun g hg => by
      rw [← sub_eq_zero]
      refine Matrix.ext fun a b => ?_
      have := congrFun hv (⟨g, hg⟩, a, b)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [Matrix.zero_apply, ← this]
      simp only [M, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Matrix.sub_apply,
        Matrix.sum_apply, Matrix.zero_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      change _ = v j * toE E' ((wW j * σE g - σE g * wW j) a b)
      rw [show toE E' ((wW j * σE g - σE g * wW j) a b) = ((wW j * σE g - σE g * wW j).map (toE E')) a b
        from rfl, Matrix.map_sub _ (map_sub (toE E')), Matrix.map_mul, Matrix.map_mul, ew]
      simp only [Matrix.sub_apply, smul_mul_assoc, mul_smul_comm, Matrix.smul_apply, smul_eq_mul]
      ring
    have mC : M ∈ Cs := hFc M hM
    have mW : M ∈ Wc := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (bW j).2
    have M0 : M = 0 := (Submodule.disjoint_def.1 hW.disjoint) M mC mW
    have : ∑ j, (v j * c) • bW j = 0 := Subtype.ext (by simpa [M, MW] using M0)
    have := Fintype.linearIndependent_iff.1 bW.linearIndependent _ this j
    exact (mul_eq_zero.1 this).resolve_right c0
  · refine Fintype.linearIndependent_iff.2 fun v hv j => ?_
    have M0 : ∑ j, (v j * c) • MC j = 0 := by
      refine Matrix.ext fun a b => ?_
      have := congrFun hv (a, b)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [Matrix.zero_apply, ← this]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := congrFun (congrFun (ez j) a) b
      rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this
      change _ = v j * toE E' (zC j a b)
      rw [this]; ring
    have : ∑ j, (v j * c) • bC j = 0 := Subtype.ext (by simpa [MC] using M0)
    have := Fintype.linearIndependent_iff.1 bC.linearIndependent _ this j
    exact (mul_eq_zero.1 this).resolve_right c0
end TameTaylorWilesSystems.Kw
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B IsLocalRing MvPowerSeries Matrix.GeneralLinearGroup

namespace TameTaylorWilesSystems.Kw
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

omit [Fact l.Prime] in
lemma unit_max {A : Type} [CommRing A] [IsLocalRing A] (M : Matrix (Fin n) (Fin n) A)
    (h : ∀ i j, (M - 1) i j ∈ maximalIdeal A) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have e : (residue A).mapMatrix M = 1 := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    have := (residue_eq_zero_iff _).2 (h i j)
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
    rw [this]; by_cases e : i = j <;> simp [e, Matrix.one_apply]
  have : residue A M.det = 1 := by rw [RingHom.map_det, e, Matrix.det_one]
  exact (residue_ne_zero_iff_isUnit _).1 (by rw [this]; exact one_ne_zero)

omit [Fact l.Prime] in
lemma ent_mul {A : Type} [CommRing A] (J : Ideal A) {M : Matrix (Fin n) (Fin n) A}
    (h : ∀ i j, M i j ∈ J) (U V : Matrix (Fin n) (Fin n) A) : ∀ i j, (U * M * V) i j ∈ J :=
  fun i j => by
    simp only [Matrix.mul_apply]
    exact Ideal.sum_mem _ fun a _ => Ideal.mul_mem_right _ _ (Ideal.sum_mem _ fun b _ =>
      Ideal.mul_mem_left _ _ (h b a))

variable {E E' : Cf l}

noncomputable abbrev xv (fd' : FiniteDimensional ℚ_[l] E') {ι : Type} [Finite ι] (j : ι) :
    (mvPowerSeriesCompleteLocal fd' ι).R := MvPowerSeries.X j

lemma gm_max (fd' : FiniteDimensional ℚ_[l] E') {ι : Type} [Fintype ι]
    (t : ι → Matrix (Fin n) (Fin n) (OE E')) :
    ∀ i j, ((∑ j, xv fd' j • (t j).map (algebraMap (OE E') (mvPowerSeriesCompleteLocal fd' ι).R)) i j) ∈
      maximalIdeal (mvPowerSeriesCompleteLocal fd' ι).R := fun a b => by
  rw [Matrix.sum_apply]
  exact Ideal.sum_mem _ fun j _ => by
    rw [Matrix.smul_apply, smul_eq_mul]; exact Ideal.mul_mem_right _ _ (TameRingComponents.X_max fd' j)

noncomputable def gm (fd' : FiniteDimensional ℚ_[l] E') {ι : Type} [Fintype ι]
    (t : ι → Matrix (Fin n) (Fin n) (OE E')) : GL (Fin n) (mvPowerSeriesCompleteLocal fd' ι).R :=
  (unit_max (1 + ∑ j, xv fd' j • (t j).map (algebraMap (OE E') (mvPowerSeriesCompleteLocal fd' ι).R))
    fun i j => by rw [add_sub_cancel_left]; exact gm_max fd' t i j).unit

lemma gm_val (fd' : FiniteDimensional ℚ_[l] E') {ι : Type} [Fintype ι]
    (t : ι → Matrix (Fin n) (Fin n) (OE E')) : (gm fd' t).val =
      1 + ∑ j, xv fd' j • (t j).map (algebraMap (OE E') (mvPowerSeriesCompleteLocal fd' ι).R) :=
  IsUnit.unit_spec _

lemma map_genericMatrix_eq_one (fd' : FiniteDimensional ℚ_[l] E') {ι : Type} [Fintype ι]
    (t : ι → Matrix (Fin n) (Fin n) (OE E')) : map (rr (mvPowerSeriesCompleteLocal fd' ι)) (gm fd' t) = 1 :=
  TameRingComponents.map_residue_eq_one_iff.2 fun i j => by rw [gm_val, add_sub_cancel_left]; exact gm_max fd' t i j

lemma residueMap_eq_of_sub_mem_maximalIdeal (fd' : FiniteDimensional ℚ_[l] E') {x o : OE E'}
    (hx : x - o ∈ maximalIdeal (alg.self E' fd').R) : rs E' x = rs E' o := by
  have := coefficientResidue_eq_zero_iff.2 ((alg.self_mem fd' _).1 hx)
  rwa [map_sub, sub_eq_zero] at this

variable {k : Fld} {P : Ideal Zb} {φ : G} {ρb : Rep n (kl l)}

theorem fam_lift (fd' : FiniteDimensional ℚ_[l] E') (K : Away l k P) (hφ : IsFrob k P φ)
    (o : Over E' (loc k P) ρb) {ι : Type} [Fintype ι] {σE : Rep n (OE E')}
    (hs : IsLift E' (loc k P) ρb (maximalIdeal (alg.self E' fd').R) σE)
    (w z : ι → Matrix (Fin n) (Fin n) (OE E'))
    (hz : ∀ j, ∀ g ∈ Ine P ⊓ Gal k, z j * (σE g).val = (σE g).val * z j) :
    ∃ ρt : Rep n (mvPowerSeriesCompleteLocal fd' ι).R, IsLift E' (loc k P) ρb (maximalIdeal (mvPowerSeriesCompleteLocal fd' ι).R) ρt ∧
      ρt φ = gm fd' w * push (algebraMap _ _) σE φ * gm fd' z * (gm fd' w)⁻¹ ∧
      ∀ g ∈ Ine P ⊓ Gal k, ρt g = gm fd' w * push (algebraMap _ _) σE g * (gm fd' w)⁻¹ := by
  set A := mvPowerSeriesCompleteLocal fd' ι
  set C := algebraMap (OE E') A.R
  set Xg := gm fd' w
  set Zg := gm fd' z
  have hom : IsHom (loc k P) (push C σE) := IsHom.isHom_push₂ C hs.hom
  have cS : Cont (loc k P) (maximalIdeal A.R) (push C σE) :=
    Cont.push C (fun a ha => A.lam a ((alg.self_mem fd' a).1 ha)) hs.cont
  have red : ∀ g ∈ loc k P, map (rr A) (push C σE g) = ρb g := fun g hg => by
    ext i j
    obtain ⟨o, ho, ho'⟩ := hs.red g hg i j
    change rr A (C ((σE g).val i j)) = _
    rw [residueMap_algebraMap₃, ← ho']
    exact residueMap_eq_of_sub_mem_maximalIdeal fd' ho
  have comm : ∀ g ∈ Ine P ⊓ Gal k, Zg * push C σE g = push C σE g * Zg := fun g hg => by
    ext1
    rw [Units.val_mul, Units.val_mul, show Zg.val = _ from gm_val fd' z, add_mul, mul_add, one_mul,
      mul_one, Finset.sum_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    change (z j).map C * (σE g).val.map C = (σE g).val.map C * (z j).map C
    rw [← Matrix.map_mul, ← Matrix.map_mul, hz j g hg]
  obtain ⟨ρt, h1, h2, h3⟩ := TameRingComponents.ext_lift (φ := φ) K hφ o A (α := fun g => Xg * push C σE g * Xg⁻¹)
    (Φ := Xg * push C σE φ * Zg * Xg⁻¹)
    (fun a ha b hb => by
      simp only [hom a (TameRingComponents.ile ha) b (TameRingComponents.ile hb)]; group)
    (fun N => by
      obtain ⟨U, hU, hh⟩ := cS N
      refine ⟨U, hU, fun g hg hgI i j => ?_⟩
      have e : (Xg * push C σE g * Xg⁻¹).val - 1 = Xg.val * ((push C σE g).val - 1) * (Xg⁻¹).val := by
        rw [mul_sub, sub_mul, mul_one, Units.mul_inv, Units.val_mul, Units.val_mul]
      rw [e]
      exact ent_mul _ (hh g hg (TameRingComponents.ile hgI)) _ _ i j)
    (fun s hs' => by
      have f1 := frob_loc K.1 K.2.1 hφ
      rw [hom _ ((loc k P).mul_mem f1 (TameRingComponents.ile hs')) _ ((loc k P).inv_mem f1), hom _ f1 _ (TameRingComponents.ile hs'),
        hom.inv f1]
      have c := comm s hs'
      calc Xg * (push C σE φ * push C σE s * (push C σE φ)⁻¹) * Xg⁻¹
          = Xg * push C σE φ * (Zg * push C σE s) * Zg⁻¹ * (push C σE φ)⁻¹ * Xg⁻¹ := by
            rw [c]; group
        _ = _ := by group)
    (fun s hs' => by rw [map_mul, map_mul, map_inv, map_genericMatrix_eq_one, red s (TameRingComponents.ile hs')]; group)
    (by rw [map_mul, map_mul, map_mul, map_inv, map_genericMatrix_eq_one, map_genericMatrix_eq_one, red φ (frob_loc K.1 K.2.1 hφ)]; group)
  exact ⟨ρt, h1, h2, h3⟩
end TameTaylorWilesSystems.Kw
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B IsLocalRing MvPowerSeries Matrix.GeneralLinearGroup

namespace TameTaylorWilesSystems.Kw
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {E E' : Cf l} {k : Fld} {P : Ideal Zb} {φ : G}
  {ρb : Rep n (kl l)}

@[reducible] noncomputable def algS (h : E ≤ E') (fd' : FiniteDimensional ℚ_[l] E') (ι : Type) [Finite ι] :
    Algebra (OE E) (mvPowerSeriesCompleteLocal fd' ι).R := ((algebraMap (OE E') (mvPowerSeriesCompleteLocal fd' ι).R).comp (inc h)).toAlgebra

lemma over_up (h : E ≤ E') {H : Subgroup G} (o : Over E H ρb) : Over E' H ρb :=
  ⟨o.1, o.2.1, fun g hg i j => let ⟨x, hx⟩ := o.2.2 g hg i j; ⟨inc h x, (rs_inc_eq_rs h x).trans hx⟩⟩

lemma lift_toE (h : E ≤ E') (fd' : FiniteDimensional ℚ_[l] E') {ι : Type} [Fintype ι]
    (oE : Over E (loc k P) ρb) {ρt : Rep n (mvPowerSeriesCompleteLocal fd' ι).R}
    (hl : IsLift E' (loc k P) ρb (maximalIdeal (mvPowerSeriesCompleteLocal fd' ι).R) ρt) :
    letI := algS h fd' ι; IsLift E (loc k P) ρb (maximalIdeal (mvPowerSeriesCompleteLocal fd' ι).R) ρt := by
  let _ := algS h fd' ι
  refine ⟨hl.hom, hl.cont, fun g hg i j => ?_⟩
  obtain ⟨o', ho', e'⟩ := hl.red g hg i j
  obtain ⟨o, ho⟩ := oE.2.2 g hg i j
  refine ⟨o, ?_, ho⟩
  have m : algebraMap (OE E') (mvPowerSeriesCompleteLocal fd' ι).R (o' - inc h o) ∈ maximalIdeal (mvPowerSeriesCompleteLocal fd' ι).R :=
    (mvPowerSeriesCompleteLocal fd' ι).lam _ (coefficientResidue_eq_zero_iff.1 (by rw [map_sub, rs_inc_eq_rs, e', ho, sub_self]))
  change (ρt g).val i j - algebraMap (OE E') _ (inc h o) ∈ _
  have := add_mem ho' m
  rwa [map_sub, sub_add_sub_cancel] at this

theorem f_ex (h : E ≤ E') (fd : FiniteDimensional ℚ_[l] E) (fd' : FiniteDimensional ℚ_[l] E')
    {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R} (U : IsUniv E (loc k P) ρb R ρ) {ι : Type} [Fintype ι]
    {ρt : Rep n (mvPowerSeriesCompleteLocal fd' ι).R} (hl : IsLift E' (loc k P) ρb (maximalIdeal (mvPowerSeriesCompleteLocal fd' ι).R) ρt) :
    ∃ f : R.R →+* (mvPowerSeriesCompleteLocal fd' ι).R, (∀ o, f (algebraMap (OE E) R.R o) = algebraMap (OE E') _ (inc h o)) ∧
      (∀ r ∈ maximalIdeal R.R, f r ∈ maximalIdeal (mvPowerSeriesCompleteLocal fd' ι).R) ∧ ∀ g ∈ loc k P, push f ρ g = ρt g := by
  let _ := algS h fd' ι
  obtain ⟨f, h1, h2⟩ := (alg.extendedUniversalProperty₂ l n E (loc k P) ρb R ρ fd (closed_loc k P) U).2 (mvPowerSeriesCompleteLocal fd' ι).R
    (maximalIdeal _) ρt (mvPowerSeriesCompleteLocal fd' ι).complete (fun o ho => (mvPowerSeriesCompleteLocal fd' ι).lam (inc h o) ho)
    (lift_toE h fd' (TameRingComponents.over_of U.1) hl)
  exact ⟨f, f.commutes, h1, h2⟩

noncomputable abbrev cc (fd' : FiniteDimensional ℚ_[l] E') (ι : Type) [Finite ι] :
    (mvPowerSeriesCompleteLocal fd' ι).R →+* OE E' := MvPowerSeries.constantCoeff

lemma cc_gm (fd' : FiniteDimensional ℚ_[l] E') {ι : Type} [Fintype ι]
    (t : ι → Matrix (Fin n) (Fin n) (OE E')) : map (cc fd' ι) (gm fd' t) = 1 := by
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  change cc fd' ι ((gm fd' t).val i j) = (1 : Matrix (Fin n) (Fin n) (OE E')) i j
  rw [gm_val, Matrix.add_apply, map_add, Matrix.sum_apply, map_sum]
  have : ∑ x, cc fd' ι ((xv fd' x • (t x).map (algebraMap (OE E') (mvPowerSeriesCompleteLocal fd' ι).R)) i j) = 0 :=
    Finset.sum_eq_zero fun x _ => by
      change cc fd' ι (xv fd' x * _) = 0
      rw [map_mul, show cc fd' ι (xv fd' x) = 0 from MvPowerSeries.constantCoeff_X x, zero_mul]
  rw [this, add_zero]
  by_cases e : i = j <;> simp [e, Matrix.one_apply]

lemma cc_C (fd' : FiniteDimensional ℚ_[l] E') (ι : Type) [Finite ι] (x : OE E') :
    cc fd' ι (algebraMap (OE E') (mvPowerSeriesCompleteLocal fd' ι).R x) = x := by
  change MvPowerSeries.constantCoeff (MvPowerSeries.C x : MvPowerSeries ι (OE E')) = x
  simp

theorem cc_fam (fd' : FiniteDimensional ℚ_[l] E') (K : Away l k P) (hφ : IsFrob k P φ)
    {ι : Type} [Fintype ι] {σE : Rep n (OE E')}
    (hs : IsLift E' (loc k P) ρb (maximalIdeal (alg.self E' fd').R) σE)
    (w z : ι → Matrix (Fin n) (Fin n) (OE E')) {ρt : Rep n (mvPowerSeriesCompleteLocal fd' ι).R}
    (hl : IsLift E' (loc k P) ρb (maximalIdeal (mvPowerSeriesCompleteLocal fd' ι).R) ρt)
    (h2 : ρt φ = gm fd' w * push (algebraMap _ _) σE φ * gm fd' z * (gm fd' w)⁻¹)
    (h3 : ∀ g ∈ Ine P ⊓ Gal k, ρt g = gm fd' w * push (algebraMap _ _) σE g * (gm fd' w)⁻¹) :
    ∀ g ∈ loc k P, push (cc fd' ι) ρt g = σE g := by
  have pc : ∀ g, map (cc fd' ι) (map (algebraMap (OE E') (mvPowerSeriesCompleteLocal fd' ι).R) (σE g)) = σE g := fun g =>
    Matrix.GeneralLinearGroup.ext fun i j => cc_C fd' ι _
  refine TameRingComponents.eq_of_eq_frobenius_of_eq_on_inertia (A := alg.self E' fd') K hφ (IsHom.isHom_push₂ _ hl.hom) hs.hom
    (Cont.push _ (fun r hr => (alg.self_mem fd' _).2 (by
      have := pt_lt ((⟨(OE E').subtype.comp (cc fd' ι), fun o => by simp [cc_C]; rfl⟩ :
        (mvPowerSeriesCompleteLocal fd' ι).R →ₐ[OE E'] Ql l)) hr
      exact this)) hl.cont) hs.cont ?_ ?_
  · rw [push, h2]; simp only [push, map_mul, map_inv, cc_gm, pc, one_mul, mul_one, inv_one]; rfl
  · intro g hg; rw [push, h3 g hg]; simp only [push, map_mul, map_inv, cc_gm, pc, one_mul, mul_one, inv_one]; rfl
end TameTaylorWilesSystems.Kw
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B IsLocalRing MvPowerSeries Polynomial

namespace TameTaylorWilesSystems.Kw
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l}

lemma card_add_one_le_krullDim_of_extension (fd' : FiniteDimensional ℚ_[l] E') (R : CompleteNoetherianLocalAlgebra E) {σ : Type} [Finite σ]
    (f : R.R →+* MvPowerSeries σ (OE E')) {I : Ideal R.R} (hI : I ≤ RingHom.ker f)
    (h : ∀ Q : Ideal (MvPowerSeries σ (OE E')), Q.IsPrime →
      Q ≤ xx σ _ → (∀ r, f r ∈ xx σ _ → f r ∈ Q) → xx σ _ ≤ Q) :
    (Nat.card σ + 1 : ℕ) ≤ PolarisedDeformation.quotientKrullDim R I := by
  have := noethO fd'
  let A := quotientCompleteLocal R I (hI.trans (le_maximalIdeal (RingHom.ker_ne_top _)))
  let F : A.R →+* MvPowerSeries σ (OE E') := Ideal.Quotient.lift I f fun a ha => hI ha
  let _ : Algebra A.R (MvPowerSeries σ (OE E')) := F.toAlgebra
  have e : xx σ (OE E') = RingHom.ker (MvPowerSeries.constantCoeff (σ := σ) (R := OE E')) := by
    ext g; exact TameRingComponents.mem_variablesIdeal_iff_constantCoeff
  have : (xx σ (OE E')).IsPrime := e ▸ RingHom.ker_isPrime _
  let p := (xx σ (OE E')).under A.R
  have h1 := Ideal.height_le_height_add_of_liesOver p (xx σ (OE E'))
  have le : p.map (algebraMap A.R (MvPowerSeries σ (OE E'))) ≤ xx σ _ := Ideal.map_le_iff_le_comap.2 le_rfl
  have pr' := Ideal.map_isPrime_of_surjective (f := Ideal.Quotient.mk (p.map (algebraMap A.R _)))
    (I := xx σ (OE E')) Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact le)
  have h2 : ((xx σ (OE E')).map (Ideal.Quotient.mk (p.map (algebraMap A.R _)))).height = 0 := by
    refine Ideal.height_eq_zero_iff.2 ⟨⟨pr', bot_le⟩, fun Q ⟨hQ, _⟩ c => Ideal.map_le_iff_le_comap.2 ?_⟩
    refine h _ (Ideal.comap_isPrime _ _) ((Ideal.comap_mono c).trans ?_) fun r hr => ?_
    · rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
      exact sup_le le_rfl (by rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]; exact le)
    · rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2]
      · exact zero_mem _
      · exact Ideal.mem_map_of_mem (algebraMap A.R _) (x := Ideal.Quotient.mk I r) hr
  rw [h2, add_zero] at h1
  have lt : p < maximalIdeal A.R := lt_of_le_of_ne (le_maximalIdeal Ideal.IsPrime.ne_top') fun c => by
    have : (l : A.R) ∈ p := c ▸ l_mem A
    rw [Ideal.mem_under, map_natCast, TameRingComponents.mem_variablesIdeal_iff_constantCoeff, map_natCast] at this
    exact (Fact.out : l.Prime).ne_zero (Nat.cast_eq_zero.1 this)
  have h3 := (add_le_add_left ((TameRingComponents.card_le_height_variablesIdeal fd').trans h1) 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime lt)
  change _ ≤ ringKrullDim A.R
  rw [← maximalIdeal_height_eq_ringKrullDim]
  exact_mod_cast h3

theorem step_i (h : E ≤ E') {R : CompleteNoetherianLocalAlgebra E} {ι : Type} [Fintype ι]
    (f : R.R →+* MvPowerSeries ι (OE E'))
    (hf : ∀ o, f (algebraMap (OE E) R.R o) = algebraMap (OE E') (MvPowerSeries ι (OE E')) (inc h o))
    (x : R.R) (s : OE E') (hs : MvPowerSeries.constantCoeff (f x) = s) {Q : Ideal (MvPowerSeries ι (OE E'))}
    (hQ : Q.IsPrime) (hQx : Q ≤ xx ι (OE E')) (hQf : ∀ r, f r ∈ xx ι _ → f r ∈ Q) :
    f x - algebraMap (OE E') (MvPowerSeries ι (OE E')) s ∈ Q := by
  obtain ⟨p, hp0, hp1⟩ := sep_poly (E := E) (s : Ql l)
  set C := algebraMap (OE E') (MvPowerSeries ι (OE E'))
  have cC : ∀ y, MvPowerSeries.constantCoeff (C y) = y := fun y => by
    change MvPowerSeries.constantCoeff (MvPowerSeries.C y : MvPowerSeries ι (OE E')) = y; simp
  set δ := f x - C s with hδ'
  have hδ : δ ∈ xx ι (OE E') := TameRingComponents.mem_variablesIdeal_iff_constantCoeff.2 (by
    rw [map_sub, hs, cC, sub_self])
  have sub : (OE E').subtype.comp (inc h) = (OE E).subtype := RingHom.ext fun _ => rfl
  have ev : ∀ q : Polynomial (OE E), ((eval₂ (inc h) s q : OE E') : Ql l) = (q.map (OE E).subtype).eval (s : Ql l) :=
    fun q => by
      rw [eval_map, ← sub]
      exact hom_eval₂ q (inc h) (OE E').subtype s
  have e0 : eval₂ (inc h) s p = 0 := Subtype.ext (by rw [ev, hp0]; rfl)
  have c1 : eval₂ (inc h) s (derivative p) ≠ 0 := fun e => hp1 (by rw [← ev, e]; rfl)
  have hψ : f.comp (algebraMap (OE E) R.R) = C.comp (inc h) := RingHom.ext hf
  obtain ⟨k, hk⟩ := binomExpansion (p.map (C.comp (inc h))) (C s) δ
  have key : f (aeval x p) = δ * (C (eval₂ (inc h) s (derivative p)) + k * δ) := by
    rw [aeval_def, hom_eval₂, hψ, ← eval_map, show f x = C s + δ by rw [hδ']; ring, hk,
      derivative_map, eval_map, eval_map, ← hom_eval₂, ← hom_eval₂, e0, map_zero]
    ring
  have m : f (aeval x p) ∈ Q := hQf _ (by rw [key]; exact Ideal.mul_mem_right _ _ hδ)
  rw [key] at m
  refine (hQ.mem_or_mem m).resolve_right fun m2 => c1 ?_
  have m3 : C (eval₂ (inc h) s (derivative p)) ∈ xx ι (OE E') := by
    have := sub_mem (hQx m2) (Ideal.mul_mem_left _ k hδ)
    rwa [add_sub_cancel_right] at this
  have := TameRingComponents.mem_variablesIdeal_iff_constantCoeff.1 m3
  rwa [cC] at this
end TameTaylorWilesSystems.Kw
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B IsLocalRing MvPowerSeries

namespace TameTaylorWilesSystems.Kw
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {E E' : Cf l} {k : Fld} {P : Ideal Zb} {φ : G}
  {ρb : Rep n (kl l)}

omit [Fact l.Prime] in
lemma comm_ent {D : Type} [CommRing D] {d : ℕ} (σD : Matrix (Fin n) (Fin n) D)
    (W : Fin d → Matrix (Fin n) (Fin n) D) (u : Fin d → D)
    (h : σD * (1 + ∑ j, u j • W j) = (1 + ∑ j, u j • W j) * σD) :
    ∀ a b, ∑ j, (W j * σD - σD * W j) a b * u j = 0 := fun a b => by
  rw [mul_add, add_mul, mul_one, one_mul] at h
  have h' := add_left_cancel h
  have : ∑ j, u j • (W j * σD - σD * W j) = (∑ j, u j • W j) * σD - σD * ∑ j, u j • W j := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_sub, Matrix.smul_mul, Matrix.mul_smul]
  rw [h', sub_self] at this
  have := congrFun (congrFun this a) b
  simpa [Matrix.sum_apply, mul_comm] using this

omit [Fact l.Prime] in
lemma one_ent {D : Type} [CommRing D] {d : ℕ} (W : Fin d → Matrix (Fin n) (Fin n) D) (u : Fin d → D)
    (h : 1 + ∑ j, u j • W j = 1) : ∀ a b, ∑ j, W j a b * u j = 0 := fun a b => by
  have := congrFun (congrFun (add_eq_left.1 h) a) b
  simpa [Matrix.sum_apply, mul_comm] using this

variable {dC dW : ℕ}

lemma map_gm (fd' : FiniteDimensional ℚ_[l] E') {D : Type} [CommRing D]
    (π : (mvPowerSeriesCompleteLocal fd' (Fin dC ⊕ Fin dW)).R →+* D)
    (t : Fin dC ⊕ Fin dW → Matrix (Fin n) (Fin n) (OE E')) :
    (gm fd' t).val.map π = 1 + ∑ j, π (xv fd' j) • (t j).map (π.comp (algebraMap (OE E') _)) := by
  ext a b
  rw [Matrix.map_apply, gm_val]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    map_add, map_sum, Matrix.one_apply, apply_ite π, map_one, map_zero, RingHom.comp_apply]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  change π (xv fd' x * _) = _
  rw [map_mul]

lemma genericMatrix_map_inr (fd' : FiniteDimensional ℚ_[l] E') {D : Type} [CommRing D]
    (π : (mvPowerSeriesCompleteLocal fd' (Fin dC ⊕ Fin dW)).R →+* D) (wW : Fin dW → Matrix (Fin n) (Fin n) (OE E')) :
    (gm fd' (Sum.elim 0 wW)).val.map π =
      1 + ∑ j, π (xv fd' (Sum.inr j)) • (wW j).map (π.comp (algebraMap (OE E') _)) := by
  rw [map_gm, Fintype.sum_sum_type]
  simp

lemma genericMatrix_map_inl (fd' : FiniteDimensional ℚ_[l] E') {D : Type} [CommRing D]
    (π : (mvPowerSeriesCompleteLocal fd' (Fin dC ⊕ Fin dW)).R →+* D) (zC : Fin dC → Matrix (Fin n) (Fin n) (OE E')) :
    (gm fd' (Sum.elim zC 0)).val.map π =
      1 + ∑ j, π (xv fd' (Sum.inl j)) • (zC j).map (π.comp (algebraMap (OE E') _)) := by
  rw [map_gm, Fintype.sum_sum_type]
  simp
end TameTaylorWilesSystems.Kw
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B IsLocalRing MvPowerSeries

namespace TameTaylorWilesSystems.Kw
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {E E' : Cf l} {k : Fld} {P : Ideal Zb} {φ : G}
  {ρb : Rep n (kl l)} {dC dW : ℕ}

theorem dim_fam (h : E ≤ E') (fd' : FiniteDimensional ℚ_[l] E') {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R}
    {σE : Rep n (OE E')} (zC : Fin dC → Matrix (Fin n) (Fin n) (OE E'))
    (wW : Fin dW → Matrix (Fin n) (Fin n) (OE E')) (F : Finset G) (hF : ∀ g ∈ F, g ∈ Ine P ⊓ Gal k)
    (liW : LinearIndependent E' (fun (j : Fin dW) (m : F × Fin n × Fin n) =>
      (⟨(((wW j * (σE m.1).val - (σE m.1).val * wW j) m.2.1 m.2.2 : OE E') : Ql l),
        ((wW j * (σE m.1).val - (σE m.1).val * wW j) m.2.1 m.2.2).2.1⟩ : E')))
    (liZ : LinearIndependent E' (fun (j : Fin dC) (m : Fin n × Fin n) =>
      (⟨((zC j m.1 m.2 : OE E') : Ql l), (zC j m.1 m.2).2.1⟩ : E')))
    (f : R.R →+* MvPowerSeries (Fin dC ⊕ Fin dW) (OE E'))
    (hf : ∀ o, f (algebraMap (OE E) R.R o) = algebraMap (OE E') _ (inc h o))
    {ρt : Rep n (mvPowerSeriesCompleteLocal fd' (Fin dC ⊕ Fin dW)).R}
    (hfρ : ∀ g ∈ loc k P, ∀ a b, f ((ρ g).val a b) = (ρt g).val a b)
    (hcc : ∀ g ∈ loc k P, push (cc fd' _) ρt g = σE g)
    (h2 : ρt φ = gm fd' (Sum.elim 0 wW) * push (algebraMap _ _) σE φ * gm fd' (Sum.elim zC 0) *
      (gm fd' (Sum.elim 0 wW))⁻¹)
    (h3 : ∀ g ∈ Ine P ⊓ Gal k, ρt g = gm fd' (Sum.elim 0 wW) * push (algebraMap _ _) σE g *
      (gm fd' (Sum.elim 0 wW))⁻¹)
    (hφl : φ ∈ loc k P) {I : Ideal R.R} (hI : I ≤ RingHom.ker f) :
    (dC + dW + 1 : ℕ) ≤ PolarisedDeformation.quotientKrullDim R I := by
  have key := card_add_one_le_krullDim_of_extension fd' R (σ := Fin dC ⊕ Fin dW) f hI fun Q hQ hQx hQf => by
    set D := MvPowerSeries (Fin dC ⊕ Fin dW) (OE E') ⧸ Q
    let π : (mvPowerSeriesCompleteLocal fd' (Fin dC ⊕ Fin dW)).R →+* D := Ideal.Quotient.mk Q
    let πC : OE E' →+* D := π.comp (algebraMap (OE E') _)
    have aD : ∀ x, algebraMap (OE E') D x = πC x := fun x => rfl
    have tf : ∀ d : D, (l : D) * d = 0 → d = 0 := fun d hd => by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective d
      rw [← map_natCast (Ideal.Quotient.mk Q) l, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hd
      rcases hQ.mem_or_mem hd with e | e
      · exfalso
        have := TameRingComponents.mem_variablesIdeal_iff_constantCoeff.1 (hQx e)
        rw [map_natCast] at this
        exact (Fact.out : l.Prime).ne_zero (Nat.cast_eq_zero.1 this)
      · exact Ideal.Quotient.eq_zero_iff_mem.2 e
    have step1 : ∀ g ∈ loc k P, (ρt g).val.map π = (σE g).val.map πC := fun g hg => by
      ext a b
      have e2 : MvPowerSeries.constantCoeff (f ((ρ g).val a b)) = (σE g).val a b := by
        rw [hfρ g hg a b]; exact congrArg (fun u => u.val a b) (hcc g hg)
      have := step_i h f hf _ _ e2 hQ hQx hQf
      rw [Matrix.map_apply, Matrix.map_apply, ← hfρ g hg a b]
      change Ideal.Quotient.mk Q (f ((ρ g).val a b)) =
        Ideal.Quotient.mk Q (algebraMap (OE E') (MvPowerSeries (Fin dC ⊕ Fin dW) (OE E')) ((σE g).val a b))
      exact Ideal.Quotient.eq.2 this
    have sS : ∀ g, (push (algebraMap (OE E') (mvPowerSeriesCompleteLocal fd' (Fin dC ⊕ Fin dW)).R) σE g).val.map π =
        (σE g).val.map πC := fun g => by
      ext a b; rfl
    set Xg := gm fd' (Sum.elim (0 : Fin dC → Matrix (Fin n) (Fin n) (OE E')) wW)
    have hX : ∀ j : Fin dW, π (xv fd' (Sum.inr j)) = 0 := by
      refine eq_zero_of_linearIndependent_sum_eq_zero (E := E') tf (fun j (m : F × Fin n × Fin n) =>
        (wW j * (σE m.1).val - (σE m.1).val * wW j) m.2.1 m.2.2) liW _ fun ⟨⟨g, hg⟩, a, b⟩ => ?_
      have gI := hF g hg
      have e1 : ρt g * Xg = Xg * push (algebraMap _ _) σE g := by rw [h3 g gI, inv_mul_cancel_right]
      have e2 := congrArg (fun u : GL (Fin n) _ => u.val.map π) e1
      simp only [Units.val_mul, Matrix.map_mul, step1 g (TameRingComponents.ile gI), sS] at e2
      rw [genericMatrix_map_inr (dC := dC) fd' π] at e2
      have := comm_ent _ _ _ e2 a b
      simp only [aD]
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply, map_sub, map_sum, map_mul]; rfl
    have hXg : Xg.val.map π = 1 := by
      rw [genericMatrix_map_inr (dC := dC) fd' π]; rw [add_eq_left]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [hX x]; ext a b; simp
    have hZ : ∀ j : Fin dC, π (xv fd' (Sum.inl j)) = 0 := by
      refine eq_zero_of_linearIndependent_sum_eq_zero (E := E') tf (fun j (m : Fin n × Fin n) => zC j m.1 m.2) liZ _ fun ⟨a, b⟩ => ?_
      have e1 : ρt φ * Xg = Xg * push (algebraMap _ _) σE φ * gm fd' (Sum.elim zC 0) := by
        rw [h2, inv_mul_cancel_right]
      have e2 := congrArg (fun u : GL (Fin n) _ => u.val.map π) e1
      simp only [Units.val_mul, Matrix.map_mul, step1 φ hφl, sS, hXg, one_mul, mul_one] at e2
      have e3 : (gm fd' (Sum.elim zC 0)).val.map π = 1 := by
        have := congrArg (fun M => ((σE φ)⁻¹).val.map πC * M) e2
        simp only [← mul_assoc, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero πC) (map_one πC),
          one_mul] at this
        exact this.symm
      rw [genericMatrix_map_inl (dW := dW) fd' π] at e3
      have := one_ent _ _ e3 a b
      simp only [aD]
      rw [← this]; rfl
    refine TameRingComponents.xx_le_iff_X_mem.2 fun i => ?_
    rcases i with j | j
    · exact Ideal.Quotient.eq_zero_iff_mem.1 (hZ j)
    · exact Ideal.Quotient.eq_zero_iff_mem.1 (hX j)
  simpa [Nat.card_sum, add_assoc] using key
end TameTaylorWilesSystems.Kw
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B IsLocalRing MvPowerSeries Filter
open scoped TensorProduct

namespace TameTaylorWilesSystems.Kw
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l}

noncomputable def famPts (h : E ≤ E') (fd' : FiniteDimensional ℚ_[l] E') {R : CompleteNoetherianLocalAlgebra E} {ι : Type} [Finite ι]
    (f : R.R →+* (mvPowerSeriesCompleteLocal fd' ι).R) (hf : ∀ o, f (algebraMap (OE E) R.R o) = algebraMap (OE E') _ (inc h o)) :
    Set (PolarisedDeformation.Pt R) := Set.range fun x : (mvPowerSeriesCompleteLocal fd' ι).R →ₐ[OE E'] Ql l => resPt h f hf x

theorem gIrr_famPts (h : E ≤ E') (fd' : FiniteDimensional ℚ_[l] E') {R : CompleteNoetherianLocalAlgebra E} {ι : Type} [Fintype ι]
    (f : R.R →+* (mvPowerSeriesCompleteLocal fd' ι).R) (hf : ∀ o, f (algebraMap (OE E) R.R o) = algebraMap (OE E') _ (inc h o)) :
    PolarisedDeformation.IsGeometricallyIrreducibleSet R (famPts h fd' f hf) := by
  classical
  obtain ⟨x0, -⟩ := TameRingComponents.pt_ex fd' (σ := ι) (fun _ => 0) fun _ => by simp
  refine ⟨⟨_, x0, rfl⟩, fun c d hcd => ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨⟨_, ⟨x1, rfl⟩, h1⟩, ⟨_, ⟨x2, rfl⟩, h2⟩⟩ := hne
  set a : ι → Ql l := fun i => x1 (X i)
  set b : ι → Ql l := fun i => x2 (X i)
  have ha : ∀ i, ‖a i‖ < 1 := fun i => pt_lt x1 (TameRingComponents.X_max fd' i)
  have hb : ∀ i, ‖b i‖ < 1 := fun i => pt_lt x2 (TameRingComponents.X_max fd' i)
  obtain ⟨cb, c0, c1, hc⟩ : ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ i, ‖a i‖ ≤ c ∧ ‖b i‖ ≤ c := by
    rcases isEmpty_or_nonempty ι with e | e
    · exact ⟨0, le_rfl, one_pos, fun i => e.elim i⟩
    · obtain ⟨i₀, -, hi⟩ := Finset.univ.exists_max_image (fun i => max ‖a i‖ ‖b i‖) Finset.univ_nonempty
      exact ⟨_, le_max_of_le_left (norm_nonneg _), max_lt (ha i₀) (hb i₀), fun i =>
        ⟨(le_max_left _ _).trans (hi i (Finset.mem_univ _)), (le_max_right _ _).trans (hi i (Finset.mem_univ _))⟩⟩
  let γ : Ol l → ι → Ql l := fun s i => a i + (s : Ql l) * (b i - a i)
  have hγ : ∀ s i, ‖γ s i‖ ≤ cb := fun s i => by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hc i).1 ?_)
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (mem_padicClosureIntegers_iff_norm_le_one₂.1 s.2)).trans ?_
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hc i).2 ?_)
    rw [norm_neg]; exact (hc i).1
  choose θ hθ using fun s => TameRingComponents.pt_ex fd' (σ := ι) (γ s) fun i => lt_of_le_of_lt (hγ s i) c1
  let x : Ol l → PolarisedDeformation.Pt R := fun s => resPt h f hf (θ s)
  have an : ∀ e, IsUniformLimitOfPolynomials fun s => ((bar (x s) e : Ql l) : ℂ_[l]) := TameRingComponents.analytic_baseChange_point x fun r =>
    TameRingComponents.analytic_mvPowerSeries_of_analytic_X fd' θ c0 c1 (fun s i => by rw [hθ]; exact hγ s i) (fun i => by
      have e : (fun s : Ol l => ((θ s (X i) : Ql l) : ℂ_[l])) = fun s : Ol l =>
          (((Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i - a i)).eval (s : Ql l) : Ql l) : ℂ_[l]) :=
        funext fun s => by
          rw [hθ]
          simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, γ]
      rw [e]; exact IsUniformLimitOfPolynomials₂.poly _) (f r)
  have e0 : θ 0 = x1 := TameRingComponents.mvPowerSeries_point_ext fd' fun i => by rw [hθ]; simp [γ, a] <;> rfl
  have e1 : θ 1 = x2 := TameRingComponents.mvPowerSeries_point_ext fd' fun i => by rw [hθ]; simp [γ, b] <;> rfl
  have n1 := eventually_ne_zero_at_prime_pow_of_an (an c) (y := 0) (by simpa [x, e0] using h1)
  have n2 := eventually_ne_zero_at_prime_pow_of_an (an d) (y := 1) (by simpa [x, e1] using h2)
  obtain ⟨k, hk1, hk2⟩ := (n1.and n2).exists
  exact mul_ne_zero hk1 hk2 (hcd _ ⟨θ _, rfl⟩)
end TameTaylorWilesSystems.Kw
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing MvPowerSeries
open scoped TensorProduct

namespace TameTaylorWilesSystems.TameLiftingRingPresentation
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {b n : ℕ} {T : CompleteNoetherianLocalAlgebra E} {y : T.R} {R : CompleteNoetherianLocalAlgebra E}
  {f : ∀ _ : Unit, T.R →ₐ[OE E] R.R} {x : Fin (n ^ 2) → R.R}

lemma one_add_mem {A : CompleteNoetherianLocalAlgebra E} {a : A.R} (h : a ∈ maximalIdeal A.R) : (1 + a) - 1 ∈ maximalIdeal A.R := by
  simpa using h

lemma surj (fd : FiniteDimensional ℚ_[l] E) (h : IsRootOfUnityRing b T y) :
    ∃ π : MvPowerSeries Unit (OE E) →ₐ[OE E] T.R, Function.Surjective π ∧ π (X ()) = y := by
  obtain ⟨T0, π0, hs, hk⟩ := tEx' fd b
  have h0 := isT_of fd b T0 π0 hs hk
  obtain ⟨F, hF⟩ := TameTaylorWilesSystems.TameRingComponents.exists_mvPowerSeries_algHom_X_eq Unit T (fun _ => y) fun _ => h.mem
  have hF' : F (X ()) = y := hF ()
  have hg : F (gg E b) = 0 := by simp [gg, hF', h.rel]
  obtain ⟨G, hG⟩ := lift_surj π0 hs F (hk.le.trans (Ideal.span_le.2 (Set.singleton_subset_iff.2 hg)))
  obtain ⟨u, hu, -⟩ := h.up T0 (1 + π0 (X ())) (one_add_mem h0.mem) h0.rel
  have e : G.comp u = AlgHom.id _ _ := (h.up T (1 + y) (one_add_mem h.mem) h.rel).unique
    (by
      have : u y = π0 (X ()) := by simpa using hu
      change G (u y) = _
      rw [this, hG, hF']; simp)
    (by simp)
  refine ⟨F, fun t => ?_, hF'⟩
  obtain ⟨s, hs'⟩ := hs (u t)
  exact ⟨s, by rw [← hG, hs']; exact congrArg (fun K : _ →ₐ[OE E] T.R => K t) e⟩

lemma pt_y (fd : FiniteDimensional ℚ_[l] E) (h : IsRootOfUnityRing b T y) {p q : PolarisedDeformation.Pt T} (e : p y = q y) : p = q := by
  obtain ⟨π, hs, hy⟩ := surj fd h
  have : p.comp π = q.comp π := TameTaylorWilesSystems.TameRingComponents.mvPowerSeries_point_ext fd fun i => by
    change p (π (X ())) = q (π (X ()))
    rw [hy, e]
  exact AlgHom.ext fun r => by
    obtain ⟨s, rfl⟩ := hs r
    exact congrArg (fun K : _ →ₐ[OE E] Ql l => K s) this

lemma bar_tmul {A : Type} [CommRing A] [Algebra (OE E) A] (p : A →ₐ[OE E] Ql l) (a : Ql l) (r : A) :
    bar p (a ⊗ₜ[OE E] r) = a * p r := by simp [bar]

lemma apply_eq_of_gIrr_of_one_add_pow_eq_one {L : ℕ} (L0 : L ≠ 0) {a : R.R} (ha : (1 + a) ^ L = 1) {Z : Set (PolarisedDeformation.Pt R)} (hZ : PolarisedDeformation.IsGeometricallyIrreducibleSet R Z)
    {z z' : PolarisedDeformation.Pt R} (hz : z ∈ Z) (hz' : z' ∈ Z) : z' a = z a := by
  set β : Ql l := 1 + z a with hβ
  have hβL : β ^ L = 1 := by
    have := congrArg z ha
    simpa [hβ] using this
  have β0 : β ≠ 0 := fun e => by
    rw [e, zero_pow L0] at hβL
    exact zero_ne_one hβL
  let τ : Ql l ⊗[OE E] R.R := 1 ⊗ₜ[OE E] (1 + a)
  let B : Ql l ⊗[OE E] R.R := β ⊗ₜ[OE E] 1
  have bτ : ∀ p : PolarisedDeformation.Pt R, bar p τ = 1 + p a := fun p => by simp [τ, bar_tmul]
  have bB : ∀ p : PolarisedDeformation.Pt R, bar p B = β := fun p => by simp [B, bar_tmul]
  have e0 : (∑ i ∈ Finset.range L, τ ^ i * B ^ (L - 1 - i)) * (τ - B) = 0 := by
    rw [geom_sum₂_mul, sub_eq_zero]
    simp only [τ, B, Algebra.TensorProduct.tmul_pow, one_pow, ha, hβL]
  rcases hZ.2 (τ - B) (∑ i ∈ Finset.range L, τ ^ i * B ^ (L - 1 - i)) (fun p _ => by
    rw [← map_mul, mul_comm, e0, map_zero]) with h | h
  · have := h z' hz'
    rw [map_sub, bτ, bB, sub_eq_zero, hβ] at this
    exact add_left_cancel this
  · exfalso
    have := h z hz
    rw [map_sum] at this
    have e1 : ∀ i ∈ Finset.range L, bar z (τ ^ i * B ^ (L - 1 - i)) = β ^ (L - 1) := fun i hi => by
      rw [map_mul, map_pow, map_pow, bτ, bB, ← hβ, ← pow_add]
      congr 1
      have := Finset.mem_range.1 hi
      omega
    rw [Finset.sum_congr rfl e1, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    rcases mul_eq_zero.1 this with h1 | h1
    · exact L0 (by exact_mod_cast h1)
    · exact pow_ne_zero _ β0 h1

lemma one_add_pow_prime_pow_eq_one (hT : IsRootOfUnityRing b T y) : (1 + f () y) ^ l ^ b = 1 := by
  have := congrArg (f ()) hT.rel
  simpa using this

lemma lo_bot : PolarisedDeformation.loI f (fun _ => (⊥ : Ideal T.R)) = ⊥ := by simp [PolarisedDeformation.loI]

section
variable (fd : FiniteDimensional ℚ_[l] E) (hT : IsRootOfUnityRing b T y) (hc : PolarisedDeformation.IsCop (fun _ : Unit => T) (n ^ 2) R f x)
include fd hT hc

lemma comp_eq (z : PolarisedDeformation.Pt R) : PolarisedDeformation.Comp R ⊥ z = {z' | ∀ v, z'.comp (f v) ∈ ({z.comp (f ())} : Set (PolarisedDeformation.Pt T))} := by
  have irr := (PolarisedDeformation.C.copIrr l E Unit (fun _ => T) (n ^ 2) R f x (fun _ => {z.comp (f ())}) fd hc
    fun _ => gIrr_singleton T _).1
  refine Set.Subset.antisymm ?_ fun z' hz' => ?_
  · rintro z' ⟨Z, -, hZ, h1, h2⟩ ⟨⟩
    exact pt_y fd hT (apply_eq_of_gIrr_of_one_add_pow_eq_one (pow_ne_zero b (Fact.out : l.Prime).ne_zero) (one_add_pow_prime_pow_eq_one hT) hZ h1 h2)
  · exact ⟨_, fun p _ => show (⊥ : Ideal R.R) ≤ _ from bot_le, irr, fun _ => rfl, hz'⟩

lemma comp_clause (z : PolarisedDeformation.Pt R) :
    PolarisedDeformation.IsGeometricallyIrreducibleSet R (PolarisedDeformation.Comp R ⊥ z) ∧ (n ^ 2 + 1 : ℕ) ≤ PolarisedDeformation.quotientKrullDim R (PolarisedDeformation.van R (PolarisedDeformation.Comp R ⊥ z)) := by
  rw [comp_eq fd hT hc]
  have h := PolarisedDeformation.C.copIrr l E Unit (fun _ => T) (n ^ 2) R f x (fun _ => {z.comp (f ())}) fd hc
    fun _ => gIrr_singleton T _
  refine ⟨h.1, ?_⟩
  have := h.2 (fun _ => 0) fun _ => (hT.pts _).2
  simpa using this

lemma last_clause (z z' : PolarisedDeformation.Pt R) (h : z (f () y) = 0) (h' : z' (f () y) = 0) : z' ∈ PolarisedDeformation.Comp R ⊥ z := by
  rw [comp_eq fd hT hc]
  rintro ⟨⟩
  exact pt_y fd hT (h'.trans h.symm)

lemma kd_lam_le_sq₂ : PolarisedDeformation.quotientKrullDim R (PolarisedDeformation.lam R) ≤ (n ^ 2 : ℕ) := by
  have := (PolarisedDeformation.C.copDim l E Unit (fun _ => T) (n ^ 2) R f x (fun _ => ⊥) (fun _ => 0) fd hc fun _ => by
    simpa using hT.kd0).1
  simpa [lo_bot] using this

lemma tf_bot : PolarisedDeformation.QuotientEllTorsionFree R ⊥ := by
  have := PolarisedDeformation.C.copFlat l E Unit (fun _ => T) (n ^ 2) R f x (fun _ => ⊥) fd hc fun _ => hT.tf
  rwa [lo_bot] at this

lemma ps_clause (hb : b = 0) : IsPowerSeriesRing E R.R (n ^ 2) := by
  subst hb
  have y0 : y = 0 := by simpa using hT.rel
  have uq : ∀ (A : CompleteNoetherianLocalAlgebra E) (p q : T.R →ₐ[OE E] A.R), p = q := fun A p q => by
    refine (hT.up A 1 (by simp) (by simp)).unique ?_ ?_ <;> simp [y0]
  let P := mvPowerSeriesCompleteLocal fd (Fin (n ^ 2))
  obtain ⟨u, hu⟩ := TameTaylorWilesSystems.TameRingComponents.exists_mvPowerSeries_algHom_X_eq (Fin (n ^ 2)) R x hc.mem
  obtain ⟨t, -⟩ := hT.up P 1 (by simp) (by simp)
  obtain ⟨v, ⟨-, hv⟩, -⟩ := hc.up P (fun _ => t) X (TameTaylorWilesSystems.TameRingComponents.X_max fd)
  have e1 : v.comp u = AlgHom.id _ _ := TameTaylorWilesSystems.TameRingComponents.mvPowerSeries_algHom_ext_completeLocal fd P fun i => by
    change v (u (X i)) = X i
    rw [hu, hv]
  have e2 : u.comp v = AlgHom.id _ _ := (hc.up R f x hc.mem).unique
    ⟨fun _ => uq R _ _, fun i => by
      change u (v (x i)) = x i
      rw [hv, hu]⟩ ⟨fun _ => rfl, fun _ => rfl⟩
  exact ⟨AlgEquiv.ofAlgHom v u e1 e2⟩
end
end TameTaylorWilesSystems.TameLiftingRingPresentation
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing MvPowerSeries

namespace TameTaylorWilesSystems.TameLiftingRingPresentation
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {b n : ℕ} {T : CompleteNoetherianLocalAlgebra E} {y : T.R} {R : CompleteNoetherianLocalAlgebra E}
  {f : ∀ _ : Unit, T.R →ₐ[OE E] R.R} {x : Fin (n ^ 2) → R.R}

noncomputable def oe (E : Cf l) : OE E →+* E where
  toFun o := ⟨o, o.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma lift_ps (fd : FiniteDimensional ℚ_[l] E) {σ : Type} [Finite σ] {B D : Type} [CommRing B] [CommRing D]
    [Algebra (OE E) B] [Algebra (OE E) D] (φ : B →ₐ[OE E] D) (G : MvPowerSeries σ (OE E) →ₐ[OE E] D)
    (a : σ → OE E) (ha : ∀ s, ‖(a s : Ql l)‖ < 1) (I : Ideal B) (N : ℕ) (hN : I ^ N = ⊥) (ν : σ → B)
    (hν : ∀ s, ν s ∈ I) (h : ∀ s, φ (ν s) = G (X s) - algebraMap _ D (a s)) :
    ∃ h' : MvPowerSeries σ (OE E) →ₐ[OE E] B, (∀ s, h' (X s) = ν s + algebraMap _ B (a s)) ∧
      ∀ r, φ (h' r) = G r := by
  let P := mvPowerSeriesCompleteLocal fd σ
  have mC : ∀ s, (C (a s) : MvPowerSeries σ (OE E)) ∈ maximalIdeal P.R := fun s => P.lam (a s) (ha s)
  obtain ⟨τ, hτ⟩ : ∃ τ : MvPowerSeries σ (OE E) →ₐ[OE E] MvPowerSeries σ (OE E),
      ∀ s, τ (X s) = X s + C (a s) :=
    TameTaylorWilesSystems.TameRingComponents.exists_mvPowerSeries_algHom_X_eq σ P (fun s => X s + C (a s)) fun s => Ideal.add_mem _ (TameTaylorWilesSystems.TameRingComponents.X_max fd s) (mC s)
  obtain ⟨τ', hτ'⟩ : ∃ τ : MvPowerSeries σ (OE E) →ₐ[OE E] MvPowerSeries σ (OE E),
      ∀ s, τ (X s) = X s - C (a s) :=
    TameTaylorWilesSystems.TameRingComponents.exists_mvPowerSeries_algHom_X_eq σ P (fun s => X s - C (a s)) fun s => Ideal.sub_mem _ (TameTaylorWilesSystems.TameRingComponents.X_max fd s) (mC s)
  have cm : ∀ c : OE E, τ' (C c) = C c := fun c => τ'.commutes c
  have e : τ'.comp τ = AlgHom.id _ _ := TameTaylorWilesSystems.TameRingComponents.mvPowerSeries_algHom_ext_completeLocal fd P fun s => by
    change τ' (τ (X s)) = X s
    rw [hτ, map_add, hτ', cm, sub_add_cancel]
  have := compl_nil hN
  obtain ⟨θ, hθ⟩ := TameTaylorWilesSystems.TameRingComponents.ps_ex (O := OE E) I ν hν
  have hN' : (I.map φ) ^ N = ⊥ := by rw [← Ideal.map_pow, hN, Ideal.map_bot]
  have := compl_nil hN'
  have e2 : φ.comp θ = G.comp τ' := TameTaylorWilesSystems.TameRingComponents.ps_ext (I.map φ)
    (fun s => by
      change φ (θ (X s)) ∈ _
      rw [hθ]; exact Ideal.mem_map_of_mem φ (hν s))
    fun s => by
      change φ (θ (X s)) = G (τ' (X s))
      rw [hθ, h, hτ', map_sub]
      congr 1
      exact (G.commutes (a s)).symm
  refine ⟨θ.comp τ, fun s => ?_, fun r => ?_⟩
  · change θ (τ (X s)) = _
    rw [hτ, map_add, hθ]
    congr 1
    exact θ.commutes (a s)
  · change φ (θ (τ r)) = _
    have h1 := congrArg (fun K : _ →ₐ[OE E] D => K (τ r)) e2
    have h2 := congrArg (fun K : _ →ₐ[OE E] _ => G (K r)) e
    exact h1.trans h2

noncomputable def gs (E : Cf l) (b g : ℕ) : MvPowerSeries (Fin g ⊕ Unit) (OE E) :=
  (1 + X (Sum.inr ())) ^ l ^ b - 1

lemma pres (fd : FiniteDimensional ℚ_[l] E) (hT : IsRootOfUnityRing b T y)
    (hc : PolarisedDeformation.IsCop (fun _ : Unit => T) (n ^ 2) R f x) :
    ∃ Ψ : MvPowerSeries (Fin (n ^ 2) ⊕ Unit) (OE E) →ₐ[OE E] R.R, Function.Surjective Ψ ∧
      RingHom.ker Ψ = Ideal.span {gs E b (n ^ 2)} ∧ (∀ i, Ψ (X (Sum.inl i)) = x i) ∧
      Ψ (X (Sum.inr ())) = f () y := by
  let P := mvPowerSeriesCompleteLocal fd (Fin (n ^ 2) ⊕ Unit)
  have hfy : f () y ∈ maximalIdeal R.R := map_max (f ()) hT.mem
  obtain ⟨Ψ, hΨ⟩ := TameTaylorWilesSystems.TameRingComponents.exists_mvPowerSeries_algHom_X_eq (Fin (n ^ 2) ⊕ Unit) R (Sum.elim x fun _ => f () y)
    (by rintro (i | i); exacts [hc.mem i, hfy])
  have h1 : ∀ i, Ψ (X (Sum.inl i)) = x i := fun i => hΨ _
  have h2 : Ψ (X (Sum.inr ())) = f () y := hΨ _
  have hg : Ψ (gs E b (n ^ 2)) = 0 := by simp [gs, h2, one_add_pow_prime_pow_eq_one hT]
  have hJ : Ideal.span {gs E b (n ^ 2)} ≤ maximalIdeal P.R := Ideal.span_le.2
    (Set.singleton_subset_iff.2 (by
      obtain ⟨c, hc'⟩ := sub_dvd_pow_sub_pow
        (1 + X (Sum.inr ()) : MvPowerSeries (Fin (n ^ 2) ⊕ Unit) (OE E)) 1 (l ^ b)
      have h := Ideal.mul_mem_left (maximalIdeal P.R) (c : MvPowerSeries (Fin (n ^ 2) ⊕ Unit) (OE E))
        (TameTaylorWilesSystems.TameRingComponents.X_max fd (Sum.inr ()))
      have e : gs E b (n ^ 2) = c * X (Sum.inr ()) := by
        rw [gs, mul_comm, ← add_sub_cancel_left 1 (X (Sum.inr ()) : MvPowerSeries (Fin (n ^ 2) ⊕ Unit) (OE E))]
        simpa using hc'
      rw [e]; exact h))
  let R' := quotientCompleteLocal P _ hJ
  let π' : MvPowerSeries (Fin (n ^ 2) ⊕ Unit) (OE E) →ₐ[OE E] R'.R := Ideal.Quotient.mkₐ (OE E) _
  have ps : Function.Surjective π' := Ideal.Quotient.mkₐ_surjective (OE E) _
  have pk : RingHom.ker π' = Ideal.span {gs E b (n ^ 2)} := Ideal.Quotient.mkₐ_ker (OE E) _
  have pm : ∀ s, π' (X s) ∈ maximalIdeal R'.R := fun s => map_max (R := P) π' (TameTaylorWilesSystems.TameRingComponents.X_max fd s)
  have pg : π' (gs E b (n ^ 2)) = 0 := by
    have : gs E b (n ^ 2) ∈ RingHom.ker π' := pk ▸ Ideal.mem_span_singleton_self _
    exact this
  obtain ⟨t, ht, -⟩ := hT.up R' (1 + π' (X (Sum.inr ()))) (one_add_mem (pm _)) (by
    have := sub_eq_zero.1 (pg ▸ (map_sub π' _ _).symm :
      π' ((1 + X (Sum.inr ())) ^ l ^ b) - π' 1 = 0)
    simpa using this)
  have ht' : t y = π' (X (Sum.inr ())) := by simpa using ht
  obtain ⟨v, ⟨hv1, hv2⟩, -⟩ := hc.up R' (fun _ => t) (fun i => π' (X (Sum.inl i))) fun i => pm _
  have hvf : ∀ r, v (f () r) = t r := fun r => congrArg (fun K : _ →ₐ[OE E] R'.R => K r) (hv1 ())
  have e1 : v.comp Ψ = π' := TameTaylorWilesSystems.TameRingComponents.mvPowerSeries_algHom_ext_completeLocal fd R' fun s => by
    change v (Ψ (X s)) = _
    rcases s with i | i
    · rw [h1, hv2]
    · rw [h2, hvf, ht']
  obtain ⟨Q, hQ⟩ := lift_surj π' ps Ψ (pk.le.trans (Ideal.span_le.2 (Set.singleton_subset_iff.2 hg)))
  have e2 : Q.comp v = AlgHom.id _ _ := (hc.up R f x hc.mem).unique
    ⟨fun _ => (hT.up R (1 + f () y) (one_add_mem hfy) (one_add_pow_prime_pow_eq_one hT)).unique
      (by
        change Q (v (f () y)) = _
        rw [hvf, ht', hQ, h2]; simp)
      (by simp),
     fun i => by
      change Q (v (x i)) = x i
      rw [hv2, hQ, h1]⟩ ⟨fun _ => rfl, fun _ => rfl⟩
  refine ⟨Ψ, fun r => ?_, le_antisymm (fun s hs => ?_) ?_, h1, h2⟩
  · obtain ⟨s, hs⟩ := ps (v r)
    exact ⟨s, by rw [← hQ, hs]; exact congrArg (fun K : _ →ₐ[OE E] R.R => K r) e2⟩
  · rw [← pk, RingHom.mem_ker]
    have := congrArg (fun K : _ →ₐ[OE E] R'.R => K s) e1
    change v (Ψ s) = _ at this
    rw [← this, RingHom.mem_ker.1 hs, map_zero]
  · exact Ideal.span_le.2 (Set.singleton_subset_iff.2 hg)
end TameTaylorWilesSystems.TameLiftingRingPresentation
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing MvPowerSeries

namespace TameTaylorWilesSystems.TameLiftingRingPresentation
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {b n : ℕ} {T : CompleteNoetherianLocalAlgebra E} {y : T.R} {R : CompleteNoetherianLocalAlgebra E}
  {f : ∀ _ : Unit, T.R →ₐ[OE E] R.R} {x : Fin (n ^ 2) → R.R}

lemma artinian_exists_maximalIdeal_pow_eq_bot₃ {B : Type} [CommRing B] [Algebra E B] (a : LiftingRingComputation.IsArtinLocalAlgebra E B) [IsLocalRing B] :
    ∃ N, maximalIdeal B ^ N = ⊥ := by
  have := a.1
  have := IsArtinianRing.of_finite E B
  obtain ⟨N, hN⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal B).1 this
  exact ⟨N, hN⟩

lemma root_const {D : Type} [CommRing D] [Algebra E D] [IsLocalRing D] (π : D →ₐ[E] E) {L : ℕ} (L0 : L ≠ 0)
    {ζ : D} (h : ζ ^ L = 1) : ζ = algebraMap E D (π ζ) := by
  have : CharZero E := (algebraMap E (Ql l)).charZero
  set ζ0 := algebraMap E D (π ζ) with h0
  have hz : π ζ ^ L = 1 := by rw [← map_pow, h, map_one]
  have hz0 : ζ0 ^ L = 1 := by rw [h0, ← map_pow, hz, map_one]
  have e0 : (∑ i ∈ Finset.range L, ζ ^ i * ζ0 ^ (L - 1 - i)) * (ζ - ζ0) = 0 := by
    rw [geom_sum₂_mul, h, hz0, sub_self]
  have e1 : π ζ0 = π ζ := π.commutes _
  have e2 : π (∑ i ∈ Finset.range L, ζ ^ i * ζ0 ^ (L - 1 - i)) = L * π ζ ^ (L - 1) := by
    rw [map_sum, Finset.sum_congr rfl (g := fun _ => π ζ ^ (L - 1)) fun i hi => by
      rw [map_mul, map_pow, map_pow, e1, ← pow_add]
      congr 1
      have := Finset.mem_range.1 hi
      omega]
    simp
  have m := eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective π fun a => ⟨_, π.commutes a⟩)
  have u : IsUnit (∑ i ∈ Finset.range L, ζ ^ i * ζ0 ^ (L - 1 - i)) := by_contra fun c => by
    have h3 : π (∑ i ∈ Finset.range L, ζ ^ i * ζ0 ^ (L - 1 - i)) = 0 := m.ge c
    rw [e2] at h3
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact L0 (by exact_mod_cast h4)
    · have h5 : π ζ = 0 := eq_zero_of_pow_eq_zero h4
      rw [h5, zero_pow L0] at hz
      exact zero_ne_one hz
  exact sub_eq_zero.1 (u.mul_right_eq_zero.1 e0)

theorem formallySmooth_of_isCoproduct (fd : FiniteDimensional ℚ_[l] E) (hT : IsRootOfUnityRing b T y)
    (hc : PolarisedDeformation.IsCop (fun _ : Unit => T) (n ^ 2) R f x) : FSmooth E R.R := by
  intro B D _ _ _ _ aB aD φ hφ F hF
  obtain ⟨-, lB, -⟩ := id aB
  obtain ⟨-, lD, ⟨πD⟩⟩ := id aD
  obtain ⟨N, hN⟩ := artinian_exists_maximalIdeal_pow_eq_bot₃ aB
  obtain ⟨Ψ, hs, hk, hx, hy⟩ := pres fd hT hc
  let aOB : Algebra (OE E) B := ((algebraMap E B).comp (oe E)).toAlgebra
  let aOD : Algebra (OE E) D := ((algebraMap E D).comp (oe E)).toAlgebra
  let φ' : B →ₐ[OE E] D := { (φ : B →+* D) with commutes' := fun o => φ.commutes _ }
  let G : MvPowerSeries (Fin (n ^ 2) ⊕ Unit) (OE E) →ₐ[OE E] D :=
    { F.comp (Ψ : _ →+* R.R) with
      commutes' := fun o => by
        change F (Ψ (algebraMap _ _ o)) = _
        rw [Ψ.commutes]; exact hF o }
  let p : PolarisedDeformation.Pt R := ⟨E.val.toRingHom.comp (πD.toRingHom.comp F), fun o =>
    congrArg Subtype.val ((congrArg πD (hF o)).trans (πD.commutes _))⟩
  let e : Fin (n ^ 2) ⊕ Unit → R.R := fun s => Ψ (X s)
  have em : ∀ s, e s ∈ maximalIdeal R.R := fun s => map_max (R := mvPowerSeriesCompleteLocal fd _) Ψ (TameTaylorWilesSystems.TameRingComponents.X_max fd s)
  have pn : ∀ s, ‖p (e s)‖ < 1 := fun s => pt_lt p (em s)
  let a : Fin (n ^ 2) ⊕ Unit → OE E := fun s => ⟨p (e s), mem_coefficientRing_iff.2 ⟨(πD (F (e s))).2, (pn s).le⟩⟩
  let m : Fin (n ^ 2) ⊕ Unit → D := fun s => F (e s) - algebraMap E D (πD (F (e s)))
  have mk0 : ∀ s, πD (m s) = 0 := fun s => by simp [m]
  have hl : ∀ s, ∃ β ∈ maximalIdeal B, φ β = m s := fun s => by
    obtain ⟨β, hβ⟩ := hφ (m s)
    refine ⟨β, by_contra fun c => ?_, hβ⟩
    have := ((notMem_maximalIdeal.1 c).map φ).map πD
    rw [hβ, mk0] at this
    exact not_isUnit_zero this
  choose ν1 hν1 hν2 using hl
  have hey : e (Sum.inr ()) = f () y := hy
  have hm : m (Sum.inr ()) = 0 := by
    have h1 : (F (1 + e (Sum.inr ()))) ^ l ^ b = 1 := by
      rw [hey, ← map_pow, one_add_pow_prime_pow_eq_one hT, map_one]
    have h2 := root_const πD (pow_ne_zero b (Fact.out : l.Prime).ne_zero) h1
    simp only [m]
    rw [map_add, map_one, map_add, map_one, map_add, map_one] at h2
    exact sub_eq_zero.2 (add_left_cancel h2)
  let ν : Fin (n ^ 2) ⊕ Unit → B := Sum.elim (fun i => ν1 (Sum.inl i)) fun _ => 0
  obtain ⟨h', h1, h2⟩ := lift_ps fd φ' G a (fun s => pn s) (maximalIdeal B) N hN ν
    (by rintro (i | i); exacts [hν1 _, zero_mem _])
    (by
      rintro (i | i)
      · exact hν2 _
      · exact (map_zero φ).trans hm.symm)
  have aL : (1 + a (Sum.inr ())) ^ l ^ b = 1 := Subtype.ext (by
    have := congrArg p (one_add_pow_prime_pow_eq_one (f := f) hT)
    rw [map_pow, map_add, map_one, ← hey] at this
    push_cast
    exact this)
  have hg : h' (gs E b (n ^ 2)) = 0 := by
    have e3 : h' (X (Sum.inr ())) = algebraMap _ B (a (Sum.inr ())) := by
      rw [h1]; exact zero_add _
    rw [gs, map_sub, map_pow, map_add, e3, map_one, sub_eq_zero, ← map_one (algebraMap (OE E) B),
      ← map_add, ← map_pow, aL]
  obtain ⟨f', hf'⟩ := lift_surj Ψ hs h' (hk.le.trans (Ideal.span_le.2 (Set.singleton_subset_iff.2 hg)))
  refine ⟨(f' : R.R →+* B), fun o => f'.commutes o, RingHom.ext fun r => ?_⟩
  obtain ⟨s, rfl⟩ := hs r
  change φ (f' (Ψ s)) = F (Ψ s)
  rw [hf']
  exact h2 s

theorem clauses : Clauses := fun _ _ _ _ _ _ _ _ _ _ fd hT hc =>
  ⟨formallySmooth_of_isCoproduct fd hT hc, kd_lam_le_sq₂ fd hT hc, tf_bot fd hT hc, comp_clause fd hT hc,
    ps_clause fd hT hc, last_clause fd hT hc⟩
end TameTaylorWilesSystems.TameLiftingRingPresentation
end
