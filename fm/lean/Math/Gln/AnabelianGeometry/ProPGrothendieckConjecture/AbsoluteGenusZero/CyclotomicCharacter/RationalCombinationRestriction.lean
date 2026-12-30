import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Steps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Lemmas

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels Pf Matrix Classical
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis)
theorem exists_multiple_mem_of_mem_rational_span {l : ℕ} [Fact l.Prime] {H : Type} [AddCommGroup H] [Module ℚ_[l] H] (A : AddSubgroup H) {j : H}
    (o : j ∈ Submodule.span (RationalSubfieldOfPadics l) (A : Set H)) : PadicSections.G.LocalCurveModels.IsInSaturation A j := by
  induction o using Submodule.span_induction with
  | mem j o => exact ⟨1, one_ne_zero, by rwa [one_smul]⟩
  | zero => exact ⟨1, one_ne_zero, by rw [smul_zero]; exact zero_mem A⟩
  | add x y _ _ a b =>
    obtain ⟨m, m0, hm⟩ := a
    obtain ⟨n, n0, hn⟩ := b
    refine ⟨m * n, mul_ne_zero m0 n0, ?_⟩
    rw [smul_add]
    exact add_mem (by rw [mul_comm, mul_smul]; exact zsmul_mem hm n) (by rw [mul_smul]; exact zsmul_mem hn m)
  | smul c x _ a =>
    obtain ⟨m, m0, hm⟩ := a
    obtain ⟨c, hc⟩ := c
    have hc' := hc
    rw [show (RationalSubfieldOfPadics l) = _ from Subfield.bot_eq_of_charZero] at hc'
    obtain ⟨q, rfl⟩ := hc'
    refine ⟨q.den * m, mul_ne_zero (by exact_mod_cast q.den_nz) m0, ?_⟩
    have e : ((q.den : ℤ) * m) • ((⟨algebraMap ℚ ℚ_[l] q, hc⟩ : RationalSubfieldOfPadics l) • x) = q.num • m • x := by
      show ((q.den : ℤ) * m) • ((algebraMap ℚ ℚ_[l] q) • x) = _
      rw [← Int.cast_smul_eq_zsmul ℚ_[l], ← Int.cast_smul_eq_zsmul ℚ_[l], ← Int.cast_smul_eq_zsmul ℚ_[l], smul_smul, smul_smul]
      congr 1
      have h : ((q.num : ℚ) : ℚ_[l]) = ((q * q.den : ℚ) : ℚ_[l]) := by rw [Rat.mul_den_eq_num]
      simp only [eq_ratCast]
      push_cast at h ⊢
      rw [h]; ring
    rw [e]
    exact zsmul_mem hm _
section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ F F' : Type} [NormedCommRing R] [Field Ω] [Field κ]
  [Field F] [Field F'] [Algebra Ω F] [Algebra Ω F'] {P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {M' : GaussModel b F'}
  {τ : Au l → ConstantPreservingAut₃ Ω F} {τ' : Au l → ConstantPreservingAut₃ Ω F'} {S : Sv P r} {S' : Sv P r'}
theorem comp_basis_eq_smul_on_push_sub_one (X : ModelInDiscsAtInfinity M τ S.C) (X' : ModelInDiscsAtInfinity M' τ' S'.C) (T : PicardTorsionBasis l Ω F) (T' : PicardTorsionBasis l Ω F')
    {V : Submodule ℚ_[l] (Fin T.w → ℚ_[l])} {W : Submodule ℚ_[l] (Fin T'.w → ℚ_[l])}
    (io : V →ₗ[ℚ_[l]] S.Z) (io' : W →ₗ[ℚ_[l]] S'.Z) (ps : V →ₗ[ℚ_[l]] W)
    (ζ' : ConstantPreservingAut₃ Ω F) (s' : Module.End ℚ_[l] S.Z) (F1 : S.Z →ₗ[ℚ_[l]] S'.Z) (φc : Pic Ω F →+ Pic Ω F') (Kφ K1 : ℤ)
    (hIc : CoverInclusionCondition X T io) (hIc' : CoverInclusionCondition X' T' io') (hs' : ∀ y z, X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (Pic.push ζ' ∘ y) (s' z))
    (hVst : ∀ x ∈ V, mq T (Pic.push ζ') x ∈ V) (hF1 : ∀ d, F1 (io d) = io' (K1 • ps d))
    (hOPr : ∀ y z, X.PicardSequenceMapsTo y z → y 0 = 0 → X'.PicardSequenceMapsTo (φc ∘ y) (Kφ • F1 (s' z - z))) :
    ∀ v v' : V, v'.1 = (mq T (Pic.push ζ') - 1) v → φc (T.b v) = T'.b ((Kφ * K1) • (ps v').1) := by
  have key : ∀ (Z Z' : Type) [AddCommGroup Z] [Module ℚ_[l] Z] [AddCommGroup Z'] [Module ℚ_[l] Z']
      (io : V →ₗ[ℚ_[l]] Z) (io' : W →ₗ[ℚ_[l]] Z') (F1 : Z →ₗ[ℚ_[l]] Z') (c : ℚ_[l]) (a a' d : V) (t : Z),
      (∀ d, F1 (io d) = io' (K1 • ps d)) → t = io a' → a' - a = c • d → Kφ • F1 (t - io a) = io' ((Kφ * K1) • c • ps d) := by
    intro Z Z' _ _ _ _ io io' F1 c a a' d t hF1 hs1 hd
    rw [hs1, ← map_sub, hd, hF1, ← map_zsmul io' Kφ, smul_smul, LinearMap.map_smul ps]
  rintro ⟨x, hx⟩ ⟨x', hx'⟩ hh
  have hsub : ∀ v ∈ V, (mq T (Pic.push ζ') - 1) v ∈ V := fun v hv => by
    rw [LinearMap.sub_apply, Module.End.one_apply]; exact V.sub_mem (hVst v hv) hv
  change x' = (mq T (Pic.push ζ') - 1) x at hh
  subst hh
  show φc (T.b x) = T'.b ((Kφ * K1) • (ps ⟨_, hsub x hx⟩).1)
  obtain ⟨m, hm⟩ := exists_pow_smul_norm_le_one₂ x
  set c : ℚ_[l] := (l : ℚ_[l]) ^ m with hc
  have hl0 : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have hcinv : (((l : ℚ_[l]) ^ m)⁻¹) * c = 1 := inv_mul_cancel₀ (pow_ne_zero _ hl0)
  have hx0 : c • x ∈ V := V.smul_mem c hx
  let x0 : V := ⟨c • x, hx0⟩
  let y : ℕ → Pic Ω F := fun n => T.b (((l : ℚ_[l]) ^ n)⁻¹ • (c • x))
  have hy : X.PicardSequenceMapsTo y (io x0) := hIc x0
  have hy0 : y 0 = 0 := by
    show T.b (((l : ℚ_[l]) ^ 0)⁻¹ • (c • x)) = 0
    rw [pow_zero, inv_one, one_smul]; exact (T.ker _).2 hm
  have hmx0 : mq T (Pic.push ζ') (c • x) ∈ V := hVst _ hx0
  have hpy : Pic.push ζ' ∘ y = fun n => T.b (((l : ℚ_[l]) ^ n)⁻¹ • mq T (Pic.push ζ') (c • x)) := by
    funext n
    simp only [Function.comp_apply, y]
    rw [map_torsion_basis_eq_matrix_apply tm_holds₂ T (Pic.push ζ'), map_smul]
  have hs1 : s' (io x0) = io ⟨_, hmx0⟩ := by
    have h1 := hs' y _ hy
    rw [hpy] at h1
    exact system_representative_unique X h1 (hIc ⟨_, hmx0⟩)
  have hd : (⟨_, hmx0⟩ : V) - x0 = c • (⟨_, hsub x hx⟩ : V) := by
    apply Subtype.ext
    simp only [Submodule.coe_sub, Submodule.coe_smul, LinearMap.sub_apply, Module.End.one_apply, map_smul, smul_sub, x0]
  have hW : Kφ • F1 (s' (io x0) - io x0) = io' ((Kφ * K1) • c • ps ⟨_, hsub x hx⟩) :=
    @key S.Z S'.Z _ S.md _ S'.md io io' F1 c x0 _ _ _ hF1 hs1 hd
  have h2 := (congrArg (X'.PicardSequenceMapsTo (φc ∘ y)) hW).mp (hOPr y (io x0) hy hy0)
  have h3 := hIc' ((Kφ * K1) • c • ps ⟨_, hsub x hx⟩)
  refine Exists.elim (h2 m) fun ha ea => ?_
  refine Exists.elim (h3 m) fun hb eb => ?_
  have e := X'.cls.1 (ea.symm.trans eb)
  have e' : φc (y m) = T'.b (((l : ℚ_[l]) ^ m)⁻¹ • ((Kφ * K1) • c • ps ⟨_, hsub x hx⟩ : W).1) :=
    congrArg Subtype.val e
  have hym : y m = T.b x := by
    show T.b (((l : ℚ_[l]) ^ m)⁻¹ • (c • x)) = T.b x
    rw [smul_smul, hcinv, one_smul]
  rw [← hym, e']
  congr 1
  rw [smul_comm (Kφ * K1) c, Submodule.coe_smul, smul_smul, hcinv, one_smul, Submodule.coe_smul_of_tower]
theorem span_sub_eq_range_inclusion (X : ModelInDiscsAtInfinity M τ S.C) (T : PicardTorsionBasis l Ω F) {V : Submodule ℚ_[l] (Fin T.w → ℚ_[l])} (io : V →ₗ[ℚ_[l]] S.Z) (hIc : CoverInclusionCondition X T io)
    (ζ' : ConstantPreservingAut₃ Ω F) (hl1 : ζ'.σ ^ l = 1) (s' : Module.End ℚ_[l] S.Z) (hVp : V = LinearMap.range (mq T (Pic.push ζ') - 1))
    (hIn : ∀ y z, X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (Pic.push ζ' ∘ y) (s' z)) :
    Submodule.span ℚ_[l] {x | ∃ z, S.at z 0 = 0 ∧ x = s' z - z} = LinearMap.range io := by
  have key : ∀ (Y : Type) [AddCommMonoid Y] [Module ℚ_[l] Y] (io : V →ₗ[ℚ_[l]] Y) (Q : Y → Prop) (t : Y → Y),
      (∀ z, Q z → ∃ d, t z = io d) → (∀ x : V, ∃ (z : Y) (d : V) (c : ℚ_[l]), Q z ∧ t z = io d ∧ x = c • d) →
      Submodule.span ℚ_[l] {x | ∃ z, Q z ∧ x = t z} = LinearMap.range io := by
    intro Y _ _ io Q t h1 h2
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro x ⟨z, hz0, rfl⟩
      obtain ⟨d, he⟩ := h1 z hz0
      exact ⟨_, he.symm⟩
    · rintro _ ⟨x, rfl⟩
      obtain ⟨z, d, c, hz0, he, rfl⟩ := h2 x
      rw [map_smul, ← he]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hz0, rfl⟩)
  set Z := epsilon fun M0 : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => ∀ v, Pic.push ζ' (T.b v) = T.b (M0 *ᵥ v) with hZ
  have hmq : ∀ v, mq T (Pic.push ζ') v = Z *ᵥ v := fun v => Matrix.toLin'_apply _ _
  have hZl := push_matrix_pow_eq_one tm_holds₂ T ζ' hl1
  have hVp' : V = LinearMap.range (Matrix.toLin' Z - 1) := hVp
  have hsurj := exists_sub_one_mulVec_eq_of_mem_range Z hZl _ hVp'
  have hkey : ∀ (u : Fin T.w → ℚ_[l]) (z : S.Z), X.PicardSequenceMapsTo (fun n : ℕ => T.b (((l : ℚ_[l]) ^ n)⁻¹ • u)) z →
      ∃ h : (Z - 1) *ᵥ u ∈ V, s' z - z = io ⟨(Z - 1) *ᵥ u, h⟩ := by
    intro u z hu
    have hd : (Z - 1) *ᵥ u ∈ V := by
      rw [hVp']; exact ⟨u, by rw [LinearMap.sub_apply, Matrix.toLin'_apply, Module.End.one_apply, Matrix.sub_mulVec, Matrix.one_mulVec]⟩
    refine ⟨hd, ?_⟩
    have h1 := hIn _ z hu
    rw [comp_division_sequence tm_holds₂ T (Pic.push ζ') u] at h1
    have h2 := In_sub₂ X h1 hu
    have h3 := hIc ⟨_, hd⟩
    apply system_representative_unique X h2
    convert h3 using 1
    funext n
    simp only [Pi.sub_apply]
    rw [← map_sub, ← smul_sub, hmq, Matrix.sub_mulVec, Matrix.one_mulVec]
  refine @key S.Z _ S.md io (fun z => S.at z 0 = 0) (fun z => s' z - z) (fun z hz0 => ?_) (fun x => ?_)
  · exact (exists_torsionBasis_of_level_zero hD2 X T z hz0).elim fun u hu => (hkey u z hu).elim fun h he => ⟨_, he⟩
  · refine Exists.elim (hsurj x.1 x.2) fun y hy' => ?_
    have hy := hy'.1
    have hyx := hy'.2
    refine Exists.elim (exists_pow_smul_norm_le_one₂ y) fun c hc => ?_
    have hl0 : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
    have hcy : ((l : ℚ_[l]) ^ c) • y ∈ V := V.smul_mem _ hy
    have hz0 : S.at (io ⟨_, hcy⟩) 0 = 0 := by
      obtain ⟨h0, e0⟩ := hIc ⟨_, hcy⟩ 0
      rw [e0]
      have hb : T.b (((l : ℚ_[l]) ^ 0)⁻¹ • ((l : ℚ_[l]) ^ c • y)) = 0 := by
        rw [pow_zero, inv_one, one_smul]; exact (T.ker _).2 hc
      have : (⟨T.b (((l : ℚ_[l]) ^ 0)⁻¹ • ((l : ℚ_[l]) ^ c • y)), h0⟩ : M.SameDiscClasses) = 0 := Subtype.ext hb
      rw [this, map_zero]
    refine Exists.elim (hkey _ _ (hIc ⟨_, hcy⟩)) fun h he => ?_
    refine ⟨_, _, ((l : ℚ_[l]) ^ c)⁻¹, hz0, he, ?_⟩
    apply Subtype.ext
    show x.1 = ((l : ℚ_[l]) ^ c)⁻¹ • ((Z - 1) *ᵥ ((l : ℚ_[l]) ^ c • y))
    rw [Matrix.mulVec_smul, hyx, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hl0), one_smul]
theorem galois_apply_inclusion_eq {a : κ} {ε : ℤˣ} {B : Type} [NormedField B] [Algebra κ B] (E : El P b a ε) (Y : TiltedEllipticCover E B) (X : ModelInDiscsAtInfinity M τ S.C) (T : PicardTorsionBasis l Ω F)
    {V : Submodule ℚ_[l] (Fin T.w → ℚ_[l])} (io : V →ₗ[ℚ_[l]] S.Z) (hIc : CoverInclusionCondition X T io) (hSr : M.ActsWithinComponentClasses k τ) {σ : Au l} (hσ : IsIsometryFixingField k σ) (v v' : V)
    (hg : v'.1 = mq T (Pic.push (τ σ)) v) : S.V.g σ (io v) = io v' := by
  have hK := (hK1 l f r k ρ R Ω κ F B P b a ε E Y M τ S X hSr).1 σ _ _ hσ (hIc v)
  rw [comp_division_sequence tm_holds₂ T (Pic.push (τ σ)) v.1] at hK
  apply system_representative_unique X hK
  have h5 := hIc v'
  rw [hg] at h5
  exact h5
theorem q6_L (X : ModelInDiscsAtInfinity M τ S.C) (T : PicardTorsionBasis l Ω F) {V : Submodule ℚ_[l] (Fin T.w → ℚ_[l])} (io : V →ₗ[ℚ_[l]] S.Z) (hIc : CoverInclusionCondition X T io) (w : V) :
    S.V.L (S.at (io w) 0) = 0 := by
  obtain ⟨m, hm⟩ := exists_pow_smul_norm_le_one₂ w.1
  apply log_eq_zero_of_prime_pow_torsion hN1 hN3 S.C.toCe (bundledCover_splitting_padic_condition hL3 S) S.V.L S.V.md.2.2.1 _ ((io w).1 0).2 m
  obtain ⟨h0, e0⟩ := hIc w 0
  show (l ^ m) • S.at (io w) 0 = 0
  rw [e0, ← map_nsmul]
  have : (l ^ m) • (⟨T.b (((l : ℚ_[l]) ^ 0)⁻¹ • w.1), h0⟩ : M.SameDiscClasses) = 0 := by
    apply Subtype.ext
    show (l ^ m) • T.b (((l : ℚ_[l]) ^ 0)⁻¹ • w.1) = 0
    rw [← map_nsmul, pow_zero, inv_one, one_smul, ← Nat.cast_smul_eq_nsmul ℚ_[l], Nat.cast_pow]
    exact (T.ker _).2 hm
  rw [this, map_zero]
theorem compatible_comp_inclusion (X : ModelInDiscsAtInfinity M τ S.C) (T : PicardTorsionBasis l Ω F) {V U : Submodule ℚ_[l] (Fin T.w → ℚ_[l])} (h : V ≤ U) (io : U →ₗ[ℚ_[l]] S.Z) (hIc : CoverInclusionCondition X T io) :
    CoverInclusionCondition X T (io ∘ₗ Submodule.inclusion h) := fun v => hIc ⟨v.1, h v.2⟩
theorem exists_multiple_restrict_mem {a : κ} {ε : ℤˣ} (X : ModelInDiscsAtInfinity M τ S.C) (E : El P b a ε) {U V : Type} [AddCommGroup U] [Module ℚ_[l] U] [AddCommGroup V] [Module ℚ_[l] V]
    (ι : U →ₗ[ℚ_[l]] S.Z) (i : V →ₗ[ℚ_[l]] U) {j : U →ₗ[ℚ_[l]] E.toSv.Z} (o : j ∈ Submodule.span (RationalSubfieldOfPadics l) (MapSubgroupAlongEmbedding X E ι : Set (U →ₗ[ℚ_[l]] E.toSv.Z))) :
    PadicSections.G.LocalCurveModels.IsInSaturation (MapSubgroupAlongEmbedding X E (ι ∘ₗ i)) (j ∘ₗ i) := by
  obtain ⟨N, n, h⟩ := exists_multiple_mem_of_mem_rational_span _ o
  obtain ⟨j', m, e⟩ := exists_La_comp_of_mem_Lv X E ι h
  refine ⟨N, n, AddSubgroup.subset_closure ⟨j', m, ?_⟩⟩
  exact LinearMap.ext fun v => LinearMap.congr_fun e (i v)
theorem exists_points_linearIndependent_sum_comp {a : κ} {ε : ℤˣ} (X : ModelInDiscsAtInfinity M τ S.C) (E : El P b a ε) {V : Type} [AddCommGroup V] [Module ℚ_[l] V]
    (ι : V →ₗ[ℚ_[l]] S.Z) {m : ℕ} (y : Fin m → V →ₗ[ℚ_[l]] E.toSv.Z) (hy : ∀ q, PadicSections.G.LocalCurveModels.IsInSaturation (MapSubgroupAlongEmbedding X E ι) (y q)) (li : LinearIndependent ℚ_[l] y) :
    ∃ w : Fin m → ∀ i, PtL a (M.Fb i), ∀ Jw : Fin m → Fin M.n → CoverHom E S, (∀ q i, IsInducedByPoint X E i (w q i) (Jw q i)) →
      LinearIndependent ℚ_[l] fun q => (∑ i, Jw q i) ∘ₗ ι := by
  have key : ∀ (W : Type) [AddCommGroup W] [Module ℚ_[l] W] (A : AddSubgroup (V →ₗ[ℚ_[l]] W)) (y : Fin m → V →ₗ[ℚ_[l]] W)
      (I : Type) (Q : I → (V →ₗ[ℚ_[l]] W) → Prop), (∀ q, PadicSections.G.LocalCurveModels.IsInSaturation A (y q)) → LinearIndependent ℚ_[l] y → (∀ j ∈ A, ∃ w, Q w j) →
      ∃ w : Fin m → I, ∀ g : Fin m → V →ₗ[ℚ_[l]] W, (∀ q j, Q (w q) j → j = g q) → LinearIndependent ℚ_[l] g := by
    intro W _ _ A y I Q hy li hA
    choose N n hx using hy
    have hli := li.units_smul (fun q => Units.mk0 ((N q : ℚ_[l])) (Int.cast_ne_zero.mpr (n q)))
    choose w hw using fun q => hA _ (hx q)
    refine ⟨w, fun g hg => ?_⟩
    convert hli using 1
    funext q
    show _ = (N q : ℚ_[l]) • y q
    rw [Int.cast_smul_eq_zsmul]
    exact (hg q _ (hw q)).symm
  refine Exists.elim (@key E.toSv.Z _ E.toSv.md (MapSubgroupAlongEmbedding X E ι) y (∀ i, PtL a (M.Fb i))
    (fun wq j => ∃ Jw : Fin M.n → CoverHom E S, (∀ i, IsInducedByPoint X E i (wq i) (Jw i)) ∧ j = (∑ i, Jw i) ∘ₗ ι) hy li fun j hj => ?_)
    fun w hw => ⟨w, fun Jw' hJw' => hw _ fun q j hj => ?_⟩
  · exact (exists_La_comp_of_mem_Lv X E ι hj).elim fun j' h1 => (exists_sum_Uc_of_mem_La hG3 hY0 hU0 hE2 X E h1.1).elim fun wq h2 => h2.elim fun Jw h3 =>
      ⟨wq, Jw, h3.1, h1.2.trans (congrArg (fun J : CoverHom E S => J ∘ₗ ι) h3.2)⟩
  · exact hj.elim fun Jw h => h.2.trans (congrArg (fun J : Fin M.n → CoverHom E S => (∑ i, J i) ∘ₗ ι)
      (funext fun i => Uc_unique hG3 hY0 hU0 X E i (h.1 i) (hJw' q i)))
theorem exists_finite_valuesAtInfinityMem {a : κ} (X' : ModelInDiscsAtInfinity M' τ' S'.C) {n : Fin M'.n → ℕ} (u : ∀ i, Fin (n i) → PtL a (M'.Fb i)) : ∃ Xs : Set κ, Xs.Finite ∧ ValuesAtInfinityMem M' u Xs := by
  let T0 : Set M'.SpecialFibrePlace := {p | M'.red p.1 M'.t ∉ p.2.1}
  have hT0 : T0.Finite := (Set.finite_range X'.w).subset fun p hp => (X'.pl.2.2.2.1 p).mp hp
  have := hT0.to_subtype
  let G : (Σ p : T0, Fin (n p.1.1)) → κ := fun q =>
    if h : ∃ c : κ × κ, PadicSections.G.LocalCurveModels.HasAffineCoordinates₂ (vp a (u q.1.1.1 q.2) q.1.1.2) c.1 c.2 then h.choose.1 else 0
  refine ⟨insert 0 (Set.range G), (Set.finite_range G).insert 0, Set.mem_insert _ _, fun s W c y' hred hCo => ?_⟩
  exact Set.mem_insert_of_mem _ ⟨⟨⟨⟨s.1, W⟩, hred⟩, s.2⟩, choose_fst_eq_of_Co hCo⟩
end
end ProPGrothendieck.AbsoluteGenusZero.N
