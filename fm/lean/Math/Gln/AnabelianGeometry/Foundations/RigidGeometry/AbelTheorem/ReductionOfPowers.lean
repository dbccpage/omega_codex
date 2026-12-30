import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.EffectiveProductStatement
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.IntegralPolynomials
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section AfA
variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F B : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  [NormedField B] [Algebra κ B] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {Y : TiltedEllipticCover E B} {M : GaussModel b F}
  {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C}

theorem residue_mk_eq_zero_of_norm_lt_one {z : Ω} (hz : ‖b.j z‖ < 1) : b.r ⟨z, (b.ok.2.2.1 z).2 hz.le⟩ = 0 := by
  have : IsLocalHom b.r := b.ok.1.2.2
  by_contra h
  have hu : IsUnit (⟨z, (b.ok.2.2.1 z).2 hz.le⟩ : b.O) := (isUnit_map_iff b.r _).1 (isUnit_iff_ne_zero.2 h)
  obtain ⟨u, hu⟩ := hu
  have hm : ((u⁻¹ : b.Oˣ) : b.O).1 * z = 1 := by
    have := congrArg Subtype.val (u.inv_mul)
    rw [hu] at this; simpa using this
  have hn : ‖b.j (((u⁻¹ : b.Oˣ) : b.O).1)‖ ≤ 1 := (b.ok.2.2.1 _).1 (((u⁻¹ : b.Oˣ) : b.O).2)
  have := congrArg (fun x => ‖b.j x‖) hm
  simp only [map_mul, norm_mul, map_one, norm_one] at this
  nlinarith [norm_nonneg (b.j z), norm_nonneg (b.j (((u⁻¹ : b.Oˣ) : b.O).1))]

theorem residue_eq_zero_of_norm_j_lt_one (c : b.O) (hz : ‖b.j c‖ < 1) : b.r c = 0 := residue_mk_eq_zero_of_norm_lt_one hz

theorem norm_lt_one_of_hasSum {s : ℂ_[l]} {ι : Type} (g : ι → ℂ_[l]) (hg : HasSum g s) (h : ∀ i, ‖g i‖ < 1) : ‖s‖ < 1 := by
  let H := IsUltrametricDist.ball_openAddSubgroup (S := ℂ_[l]) (r := 1) one_pos
  have hc : IsClosed (H : Set ℂ_[l]) := H.isClosed
  have hmem : ∀ T : Finset ι, ∑ i ∈ T, g i ∈ (H : Set ℂ_[l]) := fun T =>
    (H.toAddSubgroup).sum_mem (fun i _ => by simpa [H, IsUltrametricDist.ball_openAddSubgroup] using h i)
  have := hc.mem_of_tendsto hg (Eventually.of_forall hmem)
  have h2 : s ∈ Metric.ball (0 : ℂ_[l]) 1 := this
  simpa using h2

theorem hasSum_algebraMap_residue {ι : Type} (f : ι → b.O) (s : b.O) (hf : HasSum (fun i => b.j (f i)) (b.j s))
    (hfin : {i | ¬ ‖b.j (f i)‖ < 1}.Finite) : HasSum (fun i => algebraMap κ B (b.r (f i))) (algebraMap κ B (b.r s)) := by
  set T := hfin.toFinset with hT
  have hz : ∀ i ∉ T, ‖b.j (f i)‖ < 1 := by
    intro i hi; simpa [T] using hi
  have h1 : HasSum (fun i => algebraMap κ B (b.r (f i))) (∑ i ∈ T, algebraMap κ B (b.r (f i))) :=
    hasSum_sum_of_ne_finset_zero (fun i hi => by rw [residue_eq_zero_of_norm_j_lt_one _ (hz i hi), map_zero])
  suffices h : b.r s = ∑ i ∈ T, b.r (f i) by rwa [h, map_sum]
  have h2 : HasSum (fun i => if i ∈ T then b.j (f i) else 0) (∑ i ∈ T, b.j (f i)) := by
    have e : ∑ i ∈ T, (if i ∈ T then b.j (f i) else 0) = ∑ i ∈ T, b.j (f i) := Finset.sum_congr rfl (fun i hi => if_pos hi)
    rw [← e]; exact hasSum_sum_of_ne_finset_zero (fun i hi => if_neg hi)
  have h3 := hf.sub h2
  have key : ‖b.j ((s - ∑ i ∈ T, f i : b.O) : Ω)‖ < 1 := by
    have e : b.j ((s - ∑ i ∈ T, f i : b.O) : Ω) = b.j s - ∑ i ∈ T, b.j (f i) := by
      push_cast; rw [map_sub, map_sum]
    rw [e]
    refine norm_lt_one_of_hasSum _ h3 (fun i => ?_)
    by_cases hi : i ∈ T
    · simp [hi]
    · simpa [hi] using hz i hi
  have := residue_eq_zero_of_norm_j_lt_one _ key
  rw [map_sub, map_sum, sub_eq_zero] at this
  exact this

theorem expansion_mem_A_of_mem_integralOverChart (hM2 : M2) (X : ModelInDiscsAtInfinity M τ S.C) {a : F} (ha : a ∈ IntegralOverChart b M.t) : X.ex a ∈ S.C.A := by
  refine ((X.xp.2.2 a).1).2 fun P haP => ?_
  have htP : M.t ∉ P.1 := fun ht => haP ((regular_of_mem_integralOverChart M ha).2 P ht)
  obtain ⟨w, hw⟩ := (hM2 l Ω κ F b M).2.1 P
  have hwt : M.red w.1 M.t ∉ w.2.1 := by
    intro hred
    have hch : M.ch w = M.t := by unfold GaussModel.ch; rw [if_pos hred]
    have htI : M.t ∈ IntegralOverChart b (M.ch w) := by
      rw [hch]
      exact isIntegral_algebraMap (x := (⟨M.t, Subring.subset_closure (Set.mem_insert _ _)⟩ :
        Subring.closure (insert M.t (algebraMap Ω F '' (b.O : Set Ω)))))
    obtain ⟨c, hc, -⟩ := hw M.t htI
    exact htP ((P.1.valuation_le_one_iff _).1 (ResidueValueDivisor.valuation_le_one_of_isVal hc))
  obtain ⟨j, hj⟩ := (X.pl.2.2.2.1 w).1 hwt
  exact ⟨j, hj ▸ hw⟩

theorem exists_norm_coeff_lt_one_of_lt_neg {K : Type} [NormedCommRing K] (Lr' : Lr r ℂ_[l] K) (x : K) (j : Fin (r + 1)) :
    ∃ N : ℕ, ∀ m : ℤ, m < -(N : ℤ) → ‖Lr'.co x j m‖ < 1 := by
  have ht := (((Lr'.rg (Lr'.co x)).1 ⟨x, rfl⟩).2 j)
  have hev : ∀ᶠ m in atBot, ‖Lr'.co x j m‖ < 1 := by
    have := ht.norm
    simpa using this.eventually (gt_mem_nhds (show ‖(0 : ℂ_[l])‖ < 1 by simp))
  obtain ⟨M0, hM0⟩ := eventually_atBot.1 hev
  refine ⟨M0.natAbs, fun m hm => hM0 m ?_⟩
  have : -(M0.natAbs : ℤ) ≤ M0 := by omega
  omega

theorem coeff_parameter_pow_mul {K : Type} [NormedCommRing K] (Lr' : Lr r ℂ_[l] K) (y : K) (j : Fin (r + 1))
    (hy : Lr'.co y j = Pi.single 1 1) : ∀ (N : ℕ) (x : K) (n : ℤ), Lr'.co (y ^ N * x) j n = Lr'.co x j (n - N) := by
  intro N
  induction N with
  | zero => intro x n; simp
  | succ N ih =>
    intro x n
    have hm := Lr'.mu y (y ^ N * x) j n
    have h2 : HasSum (fun i : ℤ => Lr'.co y j i * Lr'.co (y ^ N * x) j (n - i)) (Lr'.co (y ^ N * x) j (n - 1)) := by
      have e : (fun i : ℤ => Lr'.co y j i * Lr'.co (y ^ N * x) j (n - i)) =
          fun i => if i = 1 then Lr'.co (y ^ N * x) j (n - 1) else 0 := by
        funext i; rw [hy]; by_cases hi : i = 1
        · subst hi; simp
        · simp [hi]
      rw [e]; exact hasSum_ite_eq 1 _
    rw [pow_succ, mul_comm (y ^ N) y, mul_assoc, hm.unique h2, ih]
    push_cast; ring_nf

theorem exists_j_eq_of_mem_of_norm_le_one {z : ℂ_[l]} (k' : FinitePadicSubfield l) (hz : z ∈ k'.1) (hn : ‖z‖ ≤ 1) : ∃ c : b.O, b.j c = z := by
  have := k'.2
  have h1 : IsAlgebraic ℚ_[l] (⟨z, hz⟩ : k'.1) := Algebra.IsAlgebraic.isAlgebraic _
  have h2 : IsAlgebraic ℚ_[l] z := IntermediateField.isAlgebraic_iff.1 h1
  obtain ⟨c, hc⟩ := (b.ok.2.2.2 z).2 h2
  refine ⟨⟨c, (b.ok.2.2.1 c).2 (hc ▸ hn)⟩, hc⟩

theorem exists_j_eq_coeff_of_norm_le_one (X : ModelInDiscsAtInfinity M τ S.C) (a : F) : ∀ j n, ‖S.C.co (X.ex a) j n‖ ≤ 1 → ∃ c : b.O, b.j c = S.C.co (X.ex a) j n := by
  obtain ⟨k', hk'⟩ := (X.xp.2.2 a).2.1
  exact fun j n hn => exists_j_eq_of_mem_of_norm_le_one k' (hk' j n) hn

theorem exists_j_eq_polar_coeff (p : PolarIndex r) (j : Fin (r + 1)) (n : ℤ) : ∃ d : b.O, b.j d = ((S.D.a p j n : IntegerSubring₃ k) : ℂ_[l]) := by
  have hk : ((S.D.a p j n : IntegerSubring₃ k) : ℂ_[l]) ∈ k.1 := by
    have hle : IntegerSubring₃ k ≤ k.1.toSubring := Subring.closure_le.2 (fun c hc => hc.1)
    exact hle (S.D.a p j n).2
  exact exists_j_eq_of_mem_of_norm_le_one k hk ((S.D.ec p).2.2.2 j n)

theorem red_mul_of_mem₅ {i : Fin M.n} {x y : F} (hx : x ∈ M.V i) (hy : y ∈ M.V i) :
    M.red i (x * y) = M.red i x * M.red i y := by
  unfold GaussModel.red
  rw [dif_pos ((M.V i).mul_mem _ _ hx hy), dif_pos hx, dif_pos hy, ← map_mul]; rfl

theorem red_pow_of_mem₃ {i : Fin M.n} {x : F} (hx : x ∈ M.V i) (N : ℕ) : M.red i (x ^ N) = M.red i x ^ N := by
  induction N with
  | zero =>
    simp only [pow_zero]; unfold GaussModel.red; rw [dif_pos (M.V i).one_mem, ← map_one (M.R i)]; rfl
  | succ N ih => rw [pow_succ, red_mul_of_mem₅ ((M.V i).pow_mem hx N) hx, ih, pow_succ]

theorem parameter_mem_valuationSubring (X : ModelInDiscsAtInfinity M τ S.C) (j : Fin (r + 1)) : X.ta j ∈ M.V (X.w j).1 := by
  refine (((X.xp.2.2 (X.ta j)).2.2.2 j).1).2 fun n => ?_
  rw [(X.pl.2.2.2.2 j).2.2.2]
  by_cases hn : n = 1
  · subst hn; simp
  · simp [hn]
end AfA
end PadicSections.G.LocalCurveModels
