import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Shears
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.FixedUniformiser
open Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.ZetaIntegralNonvanishing₂
open SymplecticTransfer SymplecticTransfer.E5 UnitaryLift
variable {R : Type} [NormedCommRing R] [CompleteSpace R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R]
  [StarRing R] [ContinuousStar R] [Invertible (2 : R)] {n : ℕ}
theorem root (p : Fin n) (t : Fin n → R) : ∃ d : GG n R, ∀ h : GL (Fin n) R, Blk (p + 1) h.val →
    ∃ ν ∈ OddUnitaryBorelRadical n R, UnitaryLift.whittakerArgument ν = h.val p ⬝ᵥ t ∧ mG h * d = ν * mG h := by
  by_cases hp : p.1 + 1 < n
  · refine ⟨mG (columnElementaryGL (trunc p t) ⟨p + 1, hp⟩), fun h hh => ?_⟩
    obtain ⟨u, hu, su, e⟩ := exists_unitriangular_conj_elementary (q := ⟨p + 1, hp⟩) rfl hh t
    exact ⟨mG u, oddLevi_mem_NG_iff.2 hu, by rw [whittakerArg_oddLevi, su], by rw [← oddLevi_mul, e, oddLevi_mul]⟩
  · refine ⟨uX (-star t), fun h _ => ⟨_, vectorUnipotent_mem_NG _, ?_, oddLevi_mul_vectorUnipotent _ _⟩⟩
    rw [whittakerArg_radicalSection, eA_eq_single_last (z := p) (by have := p.2; omega)]
    simp [vecMul, dotProduct, Pi.single_apply, mul_comm]
theorem read_row' {ν : EvenUnitaryGroup n R} (hν : ν ∈ EvenUnitaryBorelRadical n R) {h : GL (Fin n) R} {p : Fin n} (hh : Blk (p + 1) h.val) :
    trunc p (fun j => mat (ν * UnitaryLift.mH h) (.inl p) (.inl j)) = h.val p := by
  obtain ⟨u, b, hu, rfl⟩ := mem_NH'.1 hν
  have e : ∀ j, mat (UnitaryLift.nH b * UnitaryLift.mH u * UnitaryLift.mH h) (.inl p) (.inl j) = (u.val * h.val) p j := fun j => by
    rw [mul_assoc, ← map_mul, evenUnipotent_mul_evenLevi, mat_siegelLevi_mul_siegelUnipotent]; rfl
  funext j
  by_cases hj : j ≤ p
  · have hj' : (j : ℕ) ≤ p := hj
    simp only [trunc, if_pos hj, e]
    rw [Matrix.mul_apply, Finset.sum_eq_single p]
    · rw [hu p p le_rfl]; simp
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with l | l
      · rw [hu p k l.le, Matrix.one_apply_ne hki.symm, zero_mul]
      · have : (p : ℕ) < k := l
        rw [hh k j (Or.inl this), Matrix.one_apply_ne (fun e => by rw [e] at this; omega), mul_zero]
    · simp
  · have : (p : ℕ) < j := not_le.1 hj
    rw [hh p j (Or.inr this), Matrix.one_apply_ne (fun e => by rw [e] at this; omega)]; simp [trunc, hj]
theorem inv_meas : Measurable (Ring.inverse : R → R) := by
  classical
  have := ContinuousOn.measurable_piecewise (s := {x : R | IsUnit x}) (f := Ring.inverse) (g := fun _ => 0)
    (fun x hx => by obtain ⟨u, rfl⟩ := hx; exact (NormedRing.inverse_continuousAt u).continuousWithinAt)
    continuousOn_const Units.isOpen.measurableSet
  convert this using 1; funext x
  by_cases h : IsUnit x <;> simp [Set.piecewise, h]
def sk (M : Fin n × Fin n → R) : Skew n R := ⟨of fun i j => ⅟2 * (M (i, j) - star (M (j, i))), by
  have e : star (⅟(2 : R)) = ⅟2 := by
    have := congrArg star (invOf_mul_self (2 : R))
    rw [star_mul', star_one, star_ofNat] at this
    exact (invOf_eq_left_inv this).symm
  ext i j; simp [e, star_mul']; ring⟩
theorem sk_cont : Continuous (sk : (Fin n × Fin n → R) → _) :=
  Continuous.subtype_mk (continuous_matrix fun i j => by simp only [of_apply]; fun_prop) _
theorem sk_eq (β : Skew n R) : sk (fun p => β.1 p.1 p.2) = β := Subtype.ext (by
  ext i j
  have : star (β.1 j i) = -β.1 i j := congrFun (congrFun (skew_star β) i) j
  simp only [sk, of_apply, this]
  linear_combination β.1 i j * invOf_mul_self (2 : R))
variable {Y G : Type} [TopologicalSpace Y] [mY : MeasurableSpace Y] [BorelSpace Y] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure Y} [SFinite μ] {l : Measure G} [SigmaFinite l] [l.IsMulLeftInvariant]
structure FlagInductionData (ψ : Chr R) (n : ℕ) (μ : Measure Y) (l : Measure G) where
  ι : Y → EvenUnitaryGroup n R
  ιc : Continuous ι
  y0 : Y
  ι0 : ι y0 = wH n R
  j : GG n R →* G
  jc : Continuous j
  W : G → ℂ
  Wc : Continuous W
  WhittakerUnipotentEquivariant : ∀ ν ∈ OddUnitaryBorelRadical n R, ∀ g, W (j ν * g) = (ψ.f (UnitaryLift.whittakerArgument ν))⁻¹ * W g
  a : Y → ℂ
  ρ : G → ℝ
  ρm : Measurable ρ
  ρ0 : ∀ x, 0 < ρ x
  int : Integrable (fun z : Y × G => (ρ z.2 : ℂ) * (a z.1 * W (j (emb (ι z.1)) * z.2))) (μ.prod l)
variable {ψ : Chr R} (D : FlagInductionData ψ n μ l)
def FlagInductionData.Inv (k : ℕ) : Prop := ∃ (𝒜 : SubSigmaAlgebra Y) (O : Set Y) (s : Y → EvenUnitaryGroup n R), MeasurableSet O ∧ O ∈ 𝓝 D.y0 ∧
  Measurable[𝒜.m] s ∧ ContinuousAt s D.y0 ∧ s D.y0 = wH n R ∧
  VanishesOnProductOver μ l 𝒜 O (fun z => (D.ρ z.2 : ℂ) * (D.a z.1 * D.W (D.j (emb (D.ι z.1)) * z.2))) ∧
  ∀ y ∈ O, ∃ ν ∈ EvenUnitaryBorelRadical n R, ∃ h : GL (Fin n) R, Blk k h.val ∧ D.ι y = ν * UnitaryLift.mH h * s y
theorem sec_meas' {X : Type} [MeasurableSpace X] {θ : X → Fin n → R} {s : X → EvenUnitaryGroup n R} (p : Fin n)
    (hθ : Measurable θ) (hs : Measurable s) : Measurable fun x => UnitaryLift.mH (gam p (θ x)) * s x :=
  (UnitaryLift.continuous_siegelLevi₄.measurable.comp ((toGL_meas (gam_mat_cont p)).comp hθ)).mul hs
theorem FlagInductionData.conj (d : GG n R) : Continuous fun s : EvenUnitaryGroup n R => D.j ((emb s)⁻¹ * d * emb s) :=
  D.jc.comp ((UnitaryLift.emb_cont.inv.mul continuous_const).mul UnitaryLift.emb_cont)
theorem FlagInductionData.step (p : Fin n) (H : D.Inv (p + 1)) : D.Inv p := by
  obtain ⟨𝒜, O, s, hO, hOw, hs, cs, sw, hV, hd⟩ := H
  let T : EvenUnitaryGroup n R → Fin n → R := fun g => trunc p fun j => mat g (.inl p) (.inl j)
  have hT : Continuous T := continuous_pi fun j => by
    by_cases e : j ≤ p
    · simp only [T, trunc, if_pos e]; exact UnitaryLift.mat_entry_cont _ _
    · simp only [T, trunc, if_neg e]; exact continuous_const
  obtain ⟨θ, hθ, cθ, θw, rd⟩ : ∃ θ : Y → Fin n → R, Measurable θ ∧ ContinuousAt θ D.y0 ∧ θ D.y0 = Pi.single p 1 ∧
      ∀ y, ∀ ν ∈ EvenUnitaryBorelRadical n R, ∀ h : GL (Fin n) R, Blk (p + 1) h.val → D.ι y = ν * UnitaryLift.mH h * s y → θ y = h.val p := by
    have hs' : Measurable s := hs.mono 𝒜.le le_rfl
    refine ⟨fun y => T (D.ι y * (s y)⁻¹), hT.measurable.comp (D.ιc.measurable.mul hs'.inv),
      hT.continuousAt.comp (D.ιc.continuousAt.mul cs.inv), ?_, fun y ν hν h hh e => ?_⟩
    · simp only [sw, D.ι0, mul_inv_cancel]
      have := read_row' (one_mem (EvenUnitaryBorelRadical n R)) (h := 1) (p := p) fun _ _ _ => rfl
      rw [map_one, mul_one] at this
      refine this.trans (funext fun j => ?_)
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    · rw [← read_row' hν hh, eq_mul_inv_iff_mul_eq.2 e.symm]
  have mO : MeasurableSet[(𝒜.adj hθ).m] {x | IsUnit (θ x p)} :=
    (SubSigmaAlgebra.comp _ (measurable_pi_apply p) (𝒜.adj_new hθ)) Units.isOpen.measurableSet
  choose d hd' using root (R := R) p
  refine ⟨𝒜.adj hθ, {x | IsUnit (θ x p)} ∩ O, fun x => UnitaryLift.mH (gam p (θ x)) * s x, (SubSigmaAlgebra.le _ _ mO).inter hO,
    inter_mem ?_ hOw, @sec_meas' R _ _ _ _ _ _ _ _ n Y (𝒜.adj hθ).m _ _ p (𝒜.adj_new hθ) (𝒜.measurable_adj_of_measurable hθ hs),
    (UnitaryLift.continuous_siegelLevi₄.continuousAt.comp (ContinuousAt.comp (f := θ) (gam_contAt (by simp [θw])) cθ)).mul cs, ?_, ?_, ?_⟩
  · exact unit_nhds ((continuous_apply p).continuousAt.comp cθ) (by simp [θw])
  · simp only [θw, gam_one, sw, map_one, one_mul]
  · refine VanishesOnProductOver.shrink (VanishesOnProductOver.step ψ hO D.ρm D.ρ0 (b := fun z => D.a z.1 * D.W (D.j (emb (D.ι z.1)) * z.2)) D.int hV hθ
      (fun t y => D.j ((emb (s y))⁻¹ * d t * emb (s y))) (fun t => 𝒜.comp (f := fun s : EvenUnitaryGroup n R => D.j ((emb s)⁻¹ * d t * emb s)) (D.conj (d t)).measurable hs)
      fun t y hy x => ?_) mO
    obtain ⟨ν, hν, h, hh, e⟩ := hd y hy
    obtain ⟨ν', hν', s', e'⟩ := hd' t h hh
    have : D.j (emb (D.ι y)) * (D.j ((emb (s y))⁻¹ * d t * emb (s y)) * x) =
        D.j (emb ν) * (D.j ν' * (D.j (mG h * emb (s y)) * x)) := by
      have k : emb (D.ι y) * ((emb (s y))⁻¹ * d t * emb (s y)) = emb ν * (ν' * (mG h * emb (s y))) := by
        rw [← mul_assoc ν', ← e', e, map_mul emb, map_mul emb]; group
      rw [← mul_assoc, ← map_mul, k, map_mul D.j, map_mul D.j, mul_assoc, mul_assoc]
    have e2 : D.j (emb (D.ι y)) * x = D.j (emb ν) * (D.j (mG h * emb (s y)) * x) := by
      rw [e]; simp only [map_mul, mul_assoc]
    simp only [this, e2, D.WhittakerUnipotentEquivariant _ (emb_mem_oddUnitaryBorelRadical_iff.2 hν), D.WhittakerUnipotentEquivariant _ hν', s', rd y ν hν h hh e]; ring
  · rintro y ⟨hy', hy⟩
    obtain ⟨ν, hν, h, hh, e⟩ := hd y hy
    have r := rd y ν hν h hh e
    obtain ⟨u, h', hu, hh', e'⟩ := dec hh (by rw [← r]; exact hy')
    refine ⟨ν * UnitaryLift.mH u, mul_mem hν (evenLevi_mem_NH_iff.2 hu), h', hh', e.trans ?_⟩
    simp only [r]; conv_lhs => rw [e']
    simp only [map_mul, mul_assoc]
theorem FlagInductionData.zero (H : D.Inv n) : D.Inv 0 := by
  have : ∀ k, k ≤ n → D.Inv (n - k) := fun k => by
    induction k with
    | zero => exact fun _ => H
    | succ k ih =>
      intro hk
      refine D.step ⟨n - (k + 1), by omega⟩ ?_
      have := ih (by omega)
      rwa [show n - k = n - (k + 1) + 1 by omega] at this
  simpa using this n le_rfl
theorem FlagInductionData.top (𝒜 : SubSigmaAlgebra Y) {c : Y → R} (cc : Continuous c) (cu : ∀ y, IsUnit (mat (D.ι y)).toBlocks₂₁.det → IsUnit (c y))
    (m1 : Measurable[𝒜.m] fun y => c y * (mat (D.ι y)).toBlocks₂₁.det)
    (m2 : Measurable[𝒜.m] fun y (p : Fin n × Fin n) =>
      c y * ((mat (D.ι y)).toBlocks₂₁.adjugate * (mat (D.ι y)).toBlocks₂₂) p.1 p.2)
    (hV : VanishesOnProductOver μ l 𝒜 univ fun z => (D.ρ z.2 : ℂ) * (D.a z.1 * D.W (D.j (emb (D.ι z.1)) * z.2))) : D.Inv n := by
  have c1 : Continuous fun y => (mat (D.ι y)).toBlocks₂₁ := continuous_matrix fun i j => (UnitaryLift.mat_entry_cont _ _).comp D.ιc
  have c2 : Continuous fun y => (mat (D.ι y)).toBlocks₂₂ := continuous_matrix fun i j => (UnitaryLift.mat_entry_cont _ _).comp D.ιc
  set t1 := fun y => c y * (mat (D.ι y)).toBlocks₂₁.det with ht1
  set t2 := fun y (p : Fin n × Fin n) =>
    c y * ((mat (D.ι y)).toBlocks₂₁.adjugate * (mat (D.ι y)).toBlocks₂₂) p.1 p.2 with ht2
  have ct1 : Continuous t1 := cc.mul c1.matrix_det
  have ct2 : Continuous t2 := continuous_pi fun p => cc.mul ((c1.matrix_adjugate.matrix_mul c2).matrix_elem _ _)
  have mO : MeasurableSet[𝒜.m] {y | IsUnit (t1 y)} := m1 Units.isOpen.measurableSet
  have b1 : (mat (D.ι D.y0)).toBlocks₂₁ = 1 := by rw [D.ι0, mat_blockSwap]; rfl
  have b2 : (mat (D.ι D.y0)).toBlocks₂₂ = 0 := by rw [D.ι0, mat_blockSwap]; rfl
  have u0 : IsUnit (t1 D.y0) := (cu _ (by simp [b1])).mul (by simp [b1])
  let f : R × (Fin n × Fin n → R) → EvenUnitaryGroup n R := fun q => wH n R * UnitaryLift.nH (sk fun p => Ring.inverse q.1 * q.2 p)
  have fm : Measurable f := (continuous_const.mul (UnitaryLift.continuous_siegelUnipotent₃.comp sk_cont)).measurable.comp
    (CompatibilityTheory.measurable_pi_lambda _ fun p => (inv_meas.comp measurable_fst).mul ((measurable_pi_apply p).comp measurable_snd))
  refine ⟨𝒜, {y | IsUnit (t1 y)} ∩ univ, fun y => f (t1 y, t2 y), (𝒜.le _ mO).inter .univ,
    inter_mem (unit_nhds ct1.continuousAt u0) univ_mem, 𝒜.comp fm (m1.prodMk m2), ?_, ?_, hV.shrink mO, ?_⟩
  · obtain ⟨u, hu⟩ := u0
    refine continuousAt_const.mul ((UnitaryLift.continuous_siegelUnipotent₃.comp sk_cont).continuousAt.comp (continuousAt_pi.2 fun p => ?_))
    exact (ContinuousAt.comp (f := t1) (hu ▸ NormedRing.inverse_continuousAt u) ct1.continuousAt).mul
      ((continuous_apply p).comp ct2).continuousAt
  · have := sk_eq (0 : Skew n R)
    simp only [f, ht2, b2, Matrix.zero_apply, mul_zero]
    erw [this]; simp
  · rintro y ⟨hy, -⟩
    have hy : IsUnit (c y * (mat (D.ι y)).toBlocks₂₁.det) := hy
    obtain ⟨hc, hd⟩ := IsUnit.mul_iff.1 hy
    obtain ⟨a, b, β, hβ, e⟩ := UnitaryLift.exists_bigcell ((Matrix.isUnit_iff_isUnit_det _).2 hd)
    refine ⟨UnitaryLift.nH (skC a.val b), evenUnipotent_mem_NH _, a, fun i j h => by have := i.2; have := j.2; omega, ?_⟩
    rw [← evenLevi_mul_evenUnipotent, ← sk_eq β] at *
    refine e.trans ?_
    simp only [f, mul_assoc]
    congr 5; funext p
    rw [sk_eq] at hβ
    rw [hβ, Matrix.inv_def, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, ht1, ht2]
    simp only [Ring.mul_inverse_rev]
    rw [mul_assoc, ← mul_assoc (Ring.inverse (c y)), Ring.inverse_mul_cancel _ hc, one_mul]
theorem FlagInductionData.fin [SecondCountableTopology Y] [μ.IsOpenPosMeasure] [l.IsOpenPosMeasure] (H : D.Inv 0) {β : Y → ℝ}
    (βc : Continuous β) (β0 : ∀ y, 0 ≤ β y) {Φ : EvenUnitaryGroup n R → ℂ} (Φc : Continuous Φ)
    (ΦN : ∀ ν ∈ EvenUnitaryBorelRadical n R, ∀ h, Φ (ν * h) = ψ.f (UnitaryLift.whittakerArgument (emb ν)) * Φ h) (ha : ∀ y, D.a y = β y * Φ (D.ι y))
    (hβ : β D.y0 ≠ 0) (hΦ : Φ (wH n R) ≠ 0) (x : G) : D.W x = 0 := by
  obtain ⟨𝒜, O, s, hO, hOw, hs, -, -, hV, hd⟩ := H
  let M : EvenUnitaryGroup n R × G → ℂ := fun q => Φ q.1 * D.W (D.j (emb q.1) * q.2)
  have Mc : Continuous M := (Φc.comp continuous_fst).mul
    (D.Wc.comp ((D.jc.comp (UnitaryLift.emb_cont.comp continuous_fst)).mul continuous_snd))
  have e : (fun z : Y × G => (D.ρ z.2 : ℂ) * (D.a z.1 * D.W (D.j (emb (D.ι z.1)) * z.2))) =
      fun z => ((D.ρ z.2 * β z.1 : ℝ) : ℂ) * M (D.ι z.1, z.2) := funext fun z => by simp only [M, ha]; push_cast; ring
  have hi := D.int
  rw [e] at hi hV
  have := final (pr 𝒜) (fun z => mul_nonneg (D.ρ0 _).le (β0 _)) hi.restrict hV (M' := fun z => M (s z.1, z.2))
    (SubSigmaAlgebra.comp _ Mc.measurable ((measurable_prodSigmaAlgebra_comp_fst 𝒜 hs).prodMk (measurable_prodSigmaAlgebra_snd 𝒜))) (by
      filter_upwards [ae_restrict_mem (measurable_fst hO)] with z hz
      obtain ⟨ν, hν, h, hh, e⟩ := hd z.1 hz
      obtain rfl : h = 1 := Units.ext (Matrix.ext fun i j => hh i j (Or.inl (Nat.zero_le _)))
      simp only [M, e, map_one, mul_one, map_mul, mul_assoc, ΦN _ hν, D.WhittakerUnipotentEquivariant _ (emb_mem_oddUnitaryBorelRadical_iff.2 hν)]
      field_simp [ψ.ne])
  by_contra hne
  let z0 : Y × G := (D.y0, (D.j (emb (wH n R)))⁻¹ * x)
  have cw : Continuous fun z : Y × G => (β z.1 : ℂ) * M (D.ι z.1, z.2) :=
    (Complex.continuous_ofReal.comp (βc.comp continuous_fst)).mul (Mc.comp ((D.ιc.comp continuous_fst).prodMk continuous_snd))
  have h1 := (cw.continuousAt (x := z0)).eventually_ne (y := 0) (by simp [M, z0, D.ι0, hβ, hΦ, hne])
  rw [ae_restrict_iff' (measurable_fst hO), ae_iff] at this
  refine (Measure.measure_pos_of_mem_nhds (μ.prod l)
    (inter_mem (continuous_fst.continuousAt.preimage_mem_nhds (x := z0) hOw) h1)).ne' (measure_mono_null (fun z hz => ?_) this)
  intro h
  have := h hz.1
  rw [Complex.ofReal_mul, mul_assoc] at this
  exact hz.2 ((mul_eq_zero.1 this).resolve_left (Complex.ofReal_ne_zero.2 (D.ρ0 _).ne'))
end UnitaryWhittaker.ZetaIntegralNonvanishing₂
