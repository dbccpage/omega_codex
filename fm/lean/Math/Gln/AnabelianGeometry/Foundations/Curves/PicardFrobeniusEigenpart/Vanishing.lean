import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobeniusEigenpart.PointsOnComponent
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem aeval_mul_sub_one_sq_apply_eq_sum {G : Type} [AddCommGroup G] (Z T : Module.End ℤ G) (e : Polynomial ℤ) (x : G) :
    Polynomial.aeval Z e (((T - 1) ^ 2 : Module.End ℤ G) x) =
      ∑ t ∈ Finset.range (e.natDegree + 1) ×ˢ Finset.range 3,
        (e.coeff t.1 * (if t.2 = 1 then -2 else 1)) • (Z ^ t.1 * T ^ t.2) x := by
  rw [Finset.sum_product, Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, LinearMap.smul_apply]
  simp only [sq, pow_one, pow_zero, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub,
    mul_one, if_neg (show (0 : ℕ) ≠ 1 by omega), if_neg (show (2 : ℕ) ≠ 1 by omega), if_true, ↓reduceIte]
  simp only [mul_smul, mul_one]
  module

section H
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}
  {S : Sv P r} {E : El P b a ε}

theorem Ct_sum_zsmul {T : Type} (T' : Finset T) (c : T → ℤ) (A : T → CoverHom E S)
    (h : ∀ t, S.C.toCe.IsRadiusContinuous E.C.toCe (A t).toAddMonoidHom) :
    S.C.toCe.IsRadiusContinuous E.C.toCe (∑ t ∈ T', c t • A t).toAddMonoidHom := by
  induction T' using Finset.induction_on with
  | empty =>
    have e : ((∑ t ∈ (∅ : Finset T), c t • A t) : CoverHom E S).toAddMonoidHom = 0 := AddMonoidHom.ext fun _ => by simp
    rw [e]; exact pointsOnComponent_isRadiusContinuous S.C.toCe E.C.toCe
  | insert t T' ht ih =>
    have e : ((∑ t ∈ insert t T', c t • A t) : CoverHom E S).toAddMonoidHom =
        c t • (A t).toAddMonoidHom + (∑ t ∈ T', c t • A t).toAddMonoidHom :=
      AddMonoidHom.ext fun w => by rw [Finset.sum_insert ht]; rfl
    rw [e]
    exact Ct_add₃ _ _ (Ct_zsmul _ _ (h t) _) ih
end H

theorem sum_coeff_smul_iterate_apply_eq_zero {l : ℕ} [Fact l.Prime] {Z W Pt : Type} [AddCommGroup Z] [Module ℚ_[l] Z] [AddCommGroup W]
    [Module ℚ_[l] W] (Jm : Pt → (Z →ₗ[ℚ_[l]] W)) (trG trZ : Pt → Pt) (s s' z z' : Module.End ℚ_[l] Z)
    (gE : (Module.End ℚ_[l] W)ˣ) (e : Polynomial ℤ) (Tz : Z → Prop) (hS : ∀ y, Tz y → s y = s' y ∧ Tz (s y))
    (hZ : ∀ y, Tz y → z y = z' y ∧ Tz (z y)) (iG : ∀ (k : ℕ) q, Jm q ∘ₗ (s' ^ k) = ((gE.1 ^ k : Module.End ℚ_[l] W)) ∘ₗ Jm (trG^[k] q))
    (iZ : ∀ (k : ℕ) q, Jm q ∘ₗ (z' ^ k) = ((1 : Module.End ℚ_[l] W) ^ k) ∘ₗ Jm (trZ^[k] q)) (p0 : Pt)
    (hform : ∀ w, Tz w → Jm p0 (Polynomial.aeval z e (s (s w))) - 2 • gE.1 (Jm p0 (Polynomial.aeval z e (s w))) +
      gE.1 (gE.1 (Jm p0 (Polynomial.aeval z e w))) = 0) :
    ∀ w, Tz w → (∑ t ∈ Finset.range (e.natDegree + 1) ×ˢ Finset.range 3,
      (e.coeff t.1 * (if t.2 = 1 then -2 else 1)) • Jm (trG^[t.2] (trZ^[t.1] p0))) w = 0 := by
  intro w hw
  have hzpow : ∀ (m : ℕ) y, Tz y → (z ^ m) y = (z' ^ m) y ∧ Tz ((z ^ m) y) := by
    intro m
    induction m with
    | zero => intro y hy; exact ⟨rfl, by simpa using hy⟩
    | succ m ih =>
      intro y hy
      obtain ⟨h1, h2⟩ := ih y hy
      obtain ⟨h3, h4⟩ := hZ _ h2
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, h3, h1]
      refine ⟨rfl, ?_⟩
      rw [← h1, ← h3]; exact h4
  have haev : ∀ y, Tz y → Polynomial.aeval z e y = Polynomial.aeval z' e y := by
    intro y hy
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply, (hzpow m y hy).1]
  have hA : ∀ y, Jm p0 (Polynomial.aeval z' e y) = ∑ m ∈ Finset.range (e.natDegree + 1), e.coeff m • Jm (trZ^[m] p0) y := by
    intro y
    rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [LinearMap.smul_apply, map_zsmul]
    congr 1
    have := congrArg (fun L => L y) (iZ m p0)
    simp only [LinearMap.comp_apply, one_pow, Module.End.one_apply] at this
    exact this
  have hB : ∀ (k' : ℕ) q y, Jm q ((s' ^ k') y) = ((gE.1 ^ k' : Module.End ℚ_[l] W)) (Jm (trG^[k'] q) y) := fun k' q y => by
    have := congrArg (fun L => L y) (iG k' q)
    simp only [LinearMap.comp_apply] at this
    exact this
  have h1 := hS w hw
  have h2 := hS (s w) h1.2
  have hf := hform w hw
  rw [haev _ h2.2, haev _ h1.2, haev _ hw, h2.1, h1.1] at hf
  have e2 : s' (s' w) = (s' ^ 2) w := by rw [sq, Module.End.mul_apply]
  have e1 : s' w = (s' ^ 1) w := by rw [pow_one]
  rw [e2, e1, hA, hA, hA] at hf
  simp only [hB, map_sum, map_zsmul] at hf
  have hinj : Function.Injective ((gE.1 ^ 2 : Module.End ℚ_[l] W)) := by
    have hu : IsUnit (gE.1 ^ 2) := gE.isUnit.pow 2
    exact ((Module.End.isUnit_iff _).1 hu).1
  apply hinj
  rw [map_zero, LinearMap.sum_apply, map_sum, Finset.sum_product, ← hf]
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, LinearMap.smul_apply, map_zsmul,
    Function.iterate_zero, id, Function.iterate_one, pow_zero, pow_one, sq, Module.End.mul_apply, Module.End.one_apply,
    if_neg (show (0 : ℕ) ≠ 1 by omega), if_neg (show (2 : ℕ) ≠ 1 by omega), if_true, ↓reduceIte, mul_one]
  module

theorem picardFrobeniusEigenpartVanishing_of (hU5 : U5) (hG3 : G3) (hY0 : Y0) (hU0 : U0) (hE2 : E2) (hD2 : D2) (hK1 : K1) (hU4 : U4)
    (hN1 : N1) (hU2 : U2) (hX2 : X2) (hT0 : T0) (hT1 : T1) (hIz : H.PointMapFibreStatement) (hG4 : G4) : PicardFrobeniusEigenpartVanishing := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X k₀ γ ζ e gE s z n u u' N
    hA0 hk0 hIn hWm hSr hBl hζ1 hζt hγt hcomm hLf hInz hform φ hφ x hx hxP i0 u₀
  have hRa : M.IsRationalAction k τ := X.pl.1
  have hA := hRa.1
  have : IsAlgClosed κ := b.ok.1.2.1
  have hok : IsLegendreParameter a := E.ok.2.1.1
  have hγ0 : IsIsometryFixingField k₀ γ := hIn.1
  obtain ⟨gγ, hgγ, hgγj⟩ := exists_ringEquiv_onK_galois b.j k₀ τ hA0 γ hγ0
  have heG : PreservesIntegralConstants b M.t (τ γ).σ := preservesIntegralConstants_of_kAut b M.t (τ γ) (galois_preserves_integral_constants b k₀ τ hA0 γ hγ0) hγt
  have hκG : ∀ c c' : b.O, (τ γ).σ (algebraMap Ω F c.1) = algebraMap Ω F c'.1 → b.r c = b.r c' := by
    intro c c' hc
    have h1 : c'.1 = gγ c.1 := (algebraMap Ω F).injective (by rw [← hc, hgγ])
    have h2 : ‖b.j (c' - c : b.O)‖ < 1 := by
      have := hWm.2.2 (b.j c.1) ((b.ok.2.2.1 c.1).1 c.2)
      simp only [pow_zero, pow_one] at this
      push_cast; rw [map_sub, h1, hgγj]; exact this
    have := residue_eq_zero_of_norm_lt_one₄ b (c' - c) h2
    rw [map_sub, sub_eq_zero] at this
    exact this.symm
  have heZ : PreservesIntegralConstants b M.t ζ.σ := preservesIntegralConstants_of_kAut b M.t ζ (fun c => ⟨c, by simpa using hζ1 c, Iff.rfl⟩) hζt
  have hκZ : ∀ c c' : b.O, ζ.σ (algebraMap Ω F c.1) = algebraMap Ω F c'.1 → b.r c = b.r c' := by
    intro c c' hc
    have h1 : c'.1 = c.1 := (algebraMap Ω F).injective (hc.symm.trans (hζ1 c.1))
    rw [show c' = c from Subtype.ext h1]
  have hLf' : E.C.LiftsCoefficientMap E.C (fun c => γ c ^ l ^ 0) ρ gE.1.toAddMonoidHom := by simpa using hLf
  obtain ⟨s', hs'In, hs'J⟩ := isInducedByPoint_transport_comp_comm hU5 hG3 hY0 hU0 hE2 E Y X (τ γ) gγ γ gE hgγ hgγj hWm hγt hLf' heG hκG
  obtain ⟨z', hz'In, hz'J⟩ := isInducedByPoint_transport_comp_comm hU5 hG3 hY0 hU0 hE2 E Y X ζ 1 1 1 hζ1 (fun c => rfl) (Wm_one_zero k) hζt
    (Lf_one₂ hN1 E) heZ hκZ
  obtain ⟨Jm, hJm⟩ : ∃ Jm : (Σ i, PtL a (M.Fb i)) → CoverHom E S, Jm = CoverHomOfPoint hG3 hY0 hU0 X E := ⟨_, rfl⟩
  have hJs : ∀ p, IsInducedByPoint X E p.1 p.2 (Jm p) := fun p => hJm ▸ isInducedByPoint_coverHomOfPoint hG3 hY0 hU0 X E p
  obtain ⟨trG, htrG⟩ : ∃ t : (Σ i, PtL a (M.Fb i)) → (Σ i, PtL a (M.Fb i)), t = ComponentPointTransport M a (τ γ) heG hκG := ⟨_, rfl⟩
  obtain ⟨trZ, htrZ⟩ : ∃ t : (Σ i, PtL a (M.Fb i)) → (Σ i, PtL a (M.Fb i)), t = ComponentPointTransport M a ζ heZ hκZ := ⟨_, rfl⟩
  have hG' : ∀ p, gE.1 ∘ₗ Jm (trG p) = Jm p ∘ₗ s' := fun p => by
    subst htrG; exact hs'J p _ _ (hJs p) (hJs _)
  have hZ' : ∀ p, (1 : Module.End ℚ_[l] E.toSv.Z) ∘ₗ Jm (trZ p) = Jm p ∘ₗ z' := fun p => by
    subst htrZ; exact hz'J p _ _ (hJs p) (hJs _)
  have iG := comp_pow_eq_pow_comp_iterate Jm trG s' gE.1 hG'
  have iZ := comp_pow_eq_pow_comp_iterate Jm trZ z' 1 hZ'
  obtain ⟨p0, hp0⟩ : ∃ p0 : Σ i, PtL a (M.Fb i), p0 = ⟨i0, u₀⟩ := ⟨_, rfl⟩
  obtain ⟨Tf, hTf⟩ : ∃ Tf : Finset (ℕ × ℕ), Tf = Finset.range (e.natDegree + 1) ×ˢ Finset.range 3 := ⟨_, rfl⟩
  obtain ⟨pt, hpt⟩ : ∃ pt : ℕ × ℕ → Σ i, PtL a (M.Fb i), pt = fun t => trG^[t.2] (trZ^[t.1] p0) := ⟨_, rfl⟩
  obtain ⟨cf, hcf⟩ : ∃ cf : ℕ × ℕ → ℤ, cf = fun t => e.coeff t.1 * (if t.2 = 1 then -2 else 1) := ⟨_, rfl⟩
  have hJmLa : ∀ p, Jm p ∈ InducedHomLattice X E := fun p => AddSubgroup.subset_closure ⟨p.1, p.2, hJs p⟩
  have hJcLa : (∑ t ∈ Tf, cf t • Jm (pt t)) ∈ InducedHomLattice X E := sum_mem fun t _ => zsmul_mem (hJmLa _) _
  obtain ⟨U⟩ := hY0 l f r k ρ R Ω κ F B P b a ε E Y M τ S X
  have hCt : ∀ p, S.C.toCe.IsRadiusContinuous E.C.toCe (Jm p).toAddMonoidHom := fun p =>
    ((hU0 l f r k ρ R Ω κ F B P b a ε E Y M τ S X U p.1 p.2).2.2 _ (hJs p)).1
  have hJcCt := Ct_sum_zsmul Tf cf (fun t => Jm (pt t)) (fun t => hCt _)
  obtain ⟨_x4, _y4, _e4, _J4, _J4', hU4c⟩ := hU4 l f r k ρ R Ω κ F B P b a ε E Y M τ S X n u u' N hBl
  have hLa := hU4c.2.2.2
  have hsIn : ∀ y x, X.PicardSequenceMapsTo y x → X.PicardSequenceMapsTo (Pic.push (τ γ) ∘ y) (s x) := fun y x h => (hInz y x h).1
  have hzIn : ∀ y x, X.PicardSequenceMapsTo y x → X.PicardSequenceMapsTo (Pic.push ζ ∘ y) (z x) := fun y x h => (hInz y x h).2
  have idS : ∀ y, S.at y 0 = 0 → s y = s' y ∧ S.at (s y) 0 = 0 := fun y hy =>
    pushLift_unique_of_level_zero hD2 hK1 E Y X hSr (τ γ) (galois_preserves_integral_constants b k₀ τ hA0 γ hγ0) hγt s s' hsIn hs'In y hy
  have idZ : ∀ y, S.at y 0 = 0 → z y = z' y ∧ S.at (z y) 0 = 0 := fun y hy =>
    pushLift_unique_of_level_zero hD2 hK1 E Y X hSr ζ (fun c => ⟨c, by simpa using hζ1 c, Iff.rfl⟩) hζt z z' hzIn hz'In y hy
  have hTz : ∀ w, S.at w 0 = 0 → (∑ t ∈ Tf, cf t • Jm (pt t)) w = 0 := by
    rw [hTf, hcf, hpt]
    exact sum_coeff_smul_iterate_apply_eq_zero Jm trG trZ s s' z z' gE e (fun y => S.at y 0 = 0) idS idZ iG iZ p0
      (fun w hw => hform (Jm p0) (hJmLa p0) w hw _ rfl)
  have hJc0 : (∑ t ∈ Tf, cf t • Jm (pt t)) = 0 :=
    (hK1 l f r k ρ R Ω κ F B P b a ε E Y M τ S X hSr).2.2 _ hJcCt (hLa _ hJcLa).2.2.1 hTz
  have hv := fun i => pu_eq_zero_of_sum_inducedByPoint_eq_zero hY0 hU0 hU2 hX2 hT0 hT1 hE2 hIz hG4 X E Y hBl (ComponentPointSum Tf pt cf)
    (fun i => ∑ t ∈ Tf, if (pt t).1 = i then cf t • Jm (pt t) else 0)
    (isInducedByPoint_componentPointSum hG3 hY0 hU0 hE2 X E Tf pt cf (fun t => Jm (pt t)) (fun t => hJs _))
    (by rw [sum_sum_ite_zsmul_eq_sum]; exact hJc0) i
  have hterm : ∀ t : ℕ × ℕ, ((((Pic.push ζ).toIntLinearMap : Module.End ℤ (Pic Ω F)) ^ t.1) *
      (((Pic.push (τ γ)).toIntLinearMap : Module.End ℤ (Pic Ω F)) ^ t.2)) x ∈ M.SameComponentClasses := fun t => by
    rw [Module.End.mul_apply]
    exact push_pow_mem_Pm M ζ heZ t.1 _ (push_pow_mem_Pm M (τ γ) heG t.2 x hxP)
  have hexp := aeval_mul_sub_one_sq_apply_eq_sum ((Pic.push ζ).toIntLinearMap : Module.End ℤ (Pic Ω F))
    ((Pic.push (τ γ)).toIntLinearMap : Module.End ℤ (Pic Ω F)) e x
  rw [← hTf] at hexp
  have hsub : (⟨_, hx⟩ : M.SameComponentClasses) = ∑ t ∈ Tf, cf t • (⟨_, hterm t⟩ : M.SameComponentClasses) := by
    apply Subtype.ext
    change Polynomial.aeval ((Pic.push ζ).toIntLinearMap : Module.End ℤ (Pic Ω F)) e _ = _
    rw [hexp, AddSubgroup.val_finset_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [AddSubgroup.coe_zsmul, hcf]
  rw [hsub, map_sum, Finset.sum_apply, map_sum]
  have hone : ∀ t : ℕ × ℕ, pu a u₀ ((cf t • φ ⟨_, hterm t⟩) i0) =
      cf t • pu a (pt t).2 (φ ⟨x, hxP⟩ (pt t).1) := by
    intro t
    rw [Pi.smul_apply, map_zsmul]
    congr 1
    have hG1 := push_pow_mem_Pm M (τ γ) heG t.2 x hxP
    have e1 : (⟨_, hterm t⟩ : M.SameComponentClasses) = ⟨(((Pic.push ζ).toIntLinearMap : Module.End ℤ (Pic Ω F)) ^ t.1)
        ((((Pic.push (τ γ)).toIntLinearMap : Module.End ℤ (Pic Ω F)) ^ t.2) x), by rw [← Module.End.mul_apply]; exact hterm t⟩ :=
      Subtype.ext (Module.End.mul_apply _ _ _)
    have h1 := pu_push_pow_eq_pu_iterate_tr M hE2 a hok ζ heZ hκZ φ hφ t.1 p0 _ hG1 (by rw [← Module.End.mul_apply]; exact hterm t)
    have h2 := pu_push_pow_eq_pu_iterate_tr M hE2 a hok (τ γ) heG hκG φ hφ t.2 ((ComponentPointTransport M a ζ heZ hκZ)^[t.1] p0) x hxP hG1
    rw [e1]
    subst hp0 hpt htrG htrZ
    exact h1.trans h2
  have hone' : ∀ t : ℕ × ℕ, pu a u₀ (φ (cf t • (⟨_, hterm t⟩ : M.SameComponentClasses)) i0) =
      cf t • pu a (pt t).2 (φ ⟨x, hxP⟩ (pt t).1) := fun t => by rw [map_zsmul]; exact hone t
  rw [Finset.sum_congr rfl (fun t _ => hone' t)]
  rw [sum_zsmul_pu_eq_sum_pu_vg hE2 hok Tf pt cf (fun i => φ ⟨x, hxP⟩ i)]
  exact Finset.sum_eq_zero fun i _ => hv i _ (reductionMap_mem_degreeZero M φ hφ i _)
end PadicSections.G.LocalCurveModels
