import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobeniusEigenpart.ResidueMap
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CorrespondenceLevels.IntegerMultiples
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreCurve.PlacesPointsBijection
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DivisorPushforward.LegendreEquation
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem addMonoidHom_eq_zero_of_finite_range₂ {l : ℕ} [Fact l.Prime] {G H : Type} [AddCommGroup G] [Module ℚ_[l] G] [AddCommGroup H]
    (f : G →+ H) (hf : (Set.range f).Finite) : f = 0 := by
  ext z
  have : Finite f.range := by
    have : (f.range : Set H) = Set.range f := AddMonoidHom.coe_range f
    exact (this ▸ hf).to_subtype
  set c := Nat.card f.range
  have hc : 0 < c := Nat.card_pos
  have h1 : z = c • ((c : ℚ_[l])⁻¹ • z) := by
    rw [← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul, mul_inv_cancel₀ (by exact_mod_cast hc.ne'), one_smul]
  have h2 : c • (⟨f ((c : ℚ_[l])⁻¹ • z), ⟨_, rfl⟩⟩ : f.range) = 0 := card_nsmul_eq_zero'
  have h3 := congrArg Subtype.val h2
  simp only [AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero] at h3
  rw [h1, map_nsmul, h3]; rfl

theorem exists_term_range_infinite_of_injective {l : ℕ} [Fact l.Prime] {G H : Type} [AddCommGroup G] [Module ℚ_[l] G] [AddCommGroup H]
    (β : G →+ ℕ → H) (hβ : Function.Injective β) (z0 : G) (hz0 : z0 ≠ 0) :
    ∃ n, (Set.range fun z => β z n).Infinite := by
  by_contra h
  push_neg at h
  have : ∀ n, (Pi.evalAddMonoidHom (fun _ => H) n).comp β = 0 := fun n => addMonoidHom_eq_zero_of_finite_range₂ (l := l) _ (h n)
  apply hz0
  apply hβ
  funext n
  have := congrArg (fun f => f z0) (this n)
  simpa using this

theorem exists_nsmul_ne_zero_of_range_infinite {l : ℕ} [Fact l.Prime] {G H : Type} [AddCommGroup G] [Module ℚ_[l] G] [AddCommGroup H]
    (β : G →+ ℕ → H) (n : ℕ) (hinf : (Set.range fun z => β z n).Infinite) (K0 : ℕ) (hK0 : 0 < K0) :
    ∃ P : H, K0 • P ≠ 0 := by
  by_contra h
  push_neg at h
  apply hinf
  refine (Set.finite_singleton (0 : H)).subset ?_
  rintro _ ⟨z, rfl⟩
  have h1 : z = K0 • ((K0 : ℚ_[l])⁻¹ • z) := by
    rw [← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul, mul_inv_cancel₀ (by exact_mod_cast hK0.ne'), one_smul]
  rw [Set.mem_singleton_iff]
  show β z n = 0
  rw [h1, map_nsmul, Pi.smul_apply]
  exact h _

theorem exists_const_of_algebraMap_eq_algebraMap {l : ℕ} {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K]
    [Algebra K L] [Algebra F L] (hX : IsConstantFieldExtension₄ l κ F K L) (x : F) (y : K) (h : algebraMap F L x = algebraMap K L y) :
    ∃ c : κ, x = algebraMap κ F c ∧ y = algebraMap κ K c := by
  by_cases hx : ∃ c : κ, algebraMap κ F c = x
  · obtain ⟨c, rfl⟩ := hx
    refine ⟨c, rfl, (algebraMap K L).injective ?_⟩
    rw [← h, hX.2.2.2.2.2.2.2.2 c]
  · exfalso
    push_neg at hx
    have hx1 : x ≠ 1 := fun h1 => hx 1 (by rw [h1, map_one])
    have hli : LinearIndepOn κ id ({1, x} : Set F) :=
      linearIndepOn_id_pair one_ne_zero (fun c hc => hx c (by rw [← hc, Algebra.algebraMap_eq_smul_one]))
    have hli' : LinearIndependent κ (fun z : ({1, x} : Finset F) => (z : F)) := by
      have e : (({1, x} : Finset F) : Set F) = ({1, x} : Set F) := by simp
      have := hli
      unfold LinearIndepOn at this
      rw [← e] at this
      exact this
    have hL := hX.2.2.2.2.2.2.2.1.2 {1, x} hli'
    rw [Fintype.linearIndependent_iff] at hL
    let g : ({1, x} : Finset F) → K := fun z => if (z : F) = 1 then y else -1
    have hsum : ∑ z, g z • algebraMap F L (z : F) = 0 := by
      rw [Finset.sum_coe_sort ({1, x} : Finset F) (fun z => (if z = 1 then y else -1) • algebraMap F L z),
        Finset.sum_pair hx1.symm]
      simp [hx1, h, Algebra.smul_def]
    have := hL g hsum ⟨x, by simp⟩
    simp [g, hx1] at this

theorem exists_eq_ct_of_im_eq_ct {l : ℕ} {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K]
    [Algebra K L] [Algebra F L] (hX : IsConstantFieldExtension₄ l κ F K L) (a : κ) (ha : IsLegendreParameter a) (v : PtL a F) (c : Pt (algebraMap κ K a))
    (h : im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') v = ct (algebraMap κ K a) c) :
    ∃ P : Pt a, v = ct a P := by
  have hfa : algebraMap F L (algebraMap κ F a) = algebraMap K L (algebraMap κ K a) := hX.2.2.2.2.2.2.2.2 a
  cases v with
  | zero => exact ⟨0, (ct_zero₂ (L := F) (a := a)).symm⟩
  | some x y hxy =>
    obtain ⟨h1, e1⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap F L) hfa hxy
    rw [e1] at h
    cases c with
    | zero =>
      change _ = ct (algebraMap κ K a) (0 : Pt (algebraMap κ K a)) at h
      rw [ct_zero₂] at h
      cases h
    | some x0 y0 h0 =>
      obtain ⟨h2, e2⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap K L) (a := algebraMap κ K a) rfl h0
      have e2' : ct (algebraMap κ K a) (WeierstrassCurve.Affine.Point.some x0 y0 h0) =
          (WeierstrassCurve.Affine.Point.some (algebraMap K L x0) (algebraMap K L y0) h2 : PtL (algebraMap κ K a) L) := e2
      rw [e2'] at h
      injection h with hx hy
      obtain ⟨c1, rfl, -⟩ := exists_const_of_algebraMap_eq_algebraMap hX x x0 hx
      obtain ⟨c2, rfl, -⟩ := exists_const_of_algebraMap_eq_algebraMap hX y y0 hy
      have heq := LtL_E2_E.legendre_equation_of_nonsingular₂ hxy
      have heq' : c2 ^ 2 = c1 * (c1 - 1) * (c1 - a) := by
        apply (algebraMap κ F).injective
        simpa using heq
      have hns := LtL_E2_E.legendre_nonsingular_of_equation₃ ha heq'
      refine ⟨WeierstrassCurve.Affine.Point.some c1 c2 hns, ?_⟩
      obtain ⟨h3, e3⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap κ F) (a := a) rfl hns
      change _ = im _ (fun x x' => algebraMap κ F x = x') _
      rw [e3]

theorem isRationalEndomorphism_nsmul_one (hT0 : T0) {K : Type} [Field K] [IsAlgClosed K] (a : K) (ha : IsLegendreParameter a) (S : Subfield K) (haS : a ∈ S) :
    ∀ n : ℕ, IsRationalEndomorphism a S (n • (1 : AddMonoid.End (Pt a))) := by
  obtain ⟨h1, hc⟩ := hT0 K a S ha haS
  have h0 : IsRationalEndomorphism a S 0 := by have := (hc 1 1 h1 h1).1; rwa [sub_self] at this
  have hm1 : IsRationalEndomorphism a S (-1) := by have := (hc 0 1 h0 h1).1; rwa [zero_sub] at this
  intro n; induction n with
  | zero => rw [zero_smul]; exact h0
  | succ n ih => have := (hc _ _ ih hm1).1; rwa [sub_neg_eq_add, ← succ_nsmul] at this

theorem exists_eq_ct_of_nsmul_vp_sub_eq_zero (hT0 : T0) (hIz : H.PointMapFibreStatement) {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L]
    (hF : IsFunField K L) (a : K) (ha : IsLegendreParameter a) (w : PtL a L) (K0 : ℕ) (hP : ∃ P : Pt a, K0 • P ≠ 0)
    (hw : ∀ Q Q' : HPlace K L, K0 • (vp a w Q - vp a w Q') = 0) : ∃ c : Pt a, w = ct a c := by
  have hRe := isRationalEndomorphism_nsmul_one hT0 a ha ⊤ (Subfield.mem_top a) K0
  have hne : K0 • (1 : AddMonoid.End (Pt a)) ≠ 0 := by
    obtain ⟨P, hP⟩ := hP
    intro h; apply hP
    have := congrArg (fun δ : AddMonoid.End (Pt a) => δ P) h
    simpa using this
  have hfin := ((hT0 K a ⊤ ha (Subfield.mem_top a)).2 _ _ hRe hRe).2.2 hne |>.2
  have hinf : Infinite (HPlace K L) := (PadicSections.V.CBaseT_base K L hF).2.2.2.2.1
  obtain ⟨Q0⟩ : Nonempty (HPlace K L) := inferInstance
  have : Finite {P : Pt a | (K0 • (1 : AddMonoid.End (Pt a))) P = 0} := hfin.to_subtype
  let g : HPlace K L → {P : Pt a | (K0 • (1 : AddMonoid.End (Pt a))) P = 0} := fun Q =>
    ⟨vp a w Q - vp a w Q0, by simpa using hw Q Q0⟩
  obtain ⟨d, hd⟩ := Finite.exists_infinite_fiber g
  set c := d.1 + vp a w Q0
  refine ⟨c, ?_⟩
  have hz : {Q | vp a (w - ct a c) Q = 0}.Infinite := by
    have hsub : g ⁻¹' {d} ⊆ {Q | vp a (w - ct a c) Q = 0} := by
      intro Q hQ
      have hQ' : g Q = d := hQ
      have : vp a w Q - vp a w Q0 = d.1 := congrArg Subtype.val hQ'
      change vp a (w - ct a c) Q = 0
      rw [LegendreFunctionField.valueAtPlace_sub_const hF ha Q w c]
      change vp a w Q - (d.1 + vp a w Q0) = 0
      rw [← this]; abel
    exact Set.Infinite.mono hsub (Set.infinite_coe_iff.1 hd)
  have := (hIz K L a hF ha (w - ct a c)).1 hz
  exact sub_eq_zero.1 this

theorem hasCoordsIn_range_algebraMap_im {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K]
    [Algebra K L] [Algebra F L] (a : κ) (ha : algebraMap F L (algebraMap κ F a) = algebraMap K L (algebraMap κ K a))
    (v : PtL a F) :
    HasCoordsIn₂ (Set.range (algebraMap F L)) (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') v) := by
  intro x y hxy
  cases v with
  | zero =>
    change HasAffineCoordinates₂ (im _ (fun x x' => algebraMap F L x = x') (0 : PtL a F)) x y at hxy
    rw [LtL_existsEquivariantCorrespondence_im_zero] at hxy
    obtain ⟨h, he⟩ := hxy
    cases he
  | some x0 y0 h0 =>
    obtain ⟨h1, e1⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap F L) ha h0
    rw [e1] at hxy
    obtain ⟨h, he⟩ := hxy
    injection he with e2 e3
    exact ⟨⟨x0, e2⟩, ⟨y0, e3⟩⟩

section D
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {a : κ} {ε : ℤˣ}

theorem pu_eq_zero_of_sum_inducedByPoint_eq_zero (hY0 : Y0) (hU0 : U0) (hU2 : U2) (hX2 : X2) (hT0 : T0) (hT1 : T1) (hE2 : E2) (hIz : H.PointMapFibreStatement)
    (hG4 : G4) {B : Type} [NormedField B] [Algebra κ B] (X : ModelInDiscsAtInfinity M τ S.C) (E : El P b a ε) (Y : TiltedEllipticCover E B)
    {n : Fin M.n → ℕ} {u u' : ∀ i, Fin (n i) → PtL a (M.Fb i)} {N : ℕ} (hBl : IsRationalDualBasisFamily M k τ a u u' N)
    (v : ∀ i, PtL a (M.Fb i)) (Jv : Fin M.n → CoverHom E S) (hJ : ∀ i, IsInducedByPoint X E i (v i) (Jv i)) (h0 : ∑ i, Jv i = 0)
    (i : Fin M.n) : ∀ x ∈ P0 κ (M.Fb i), pu a (v i) x = 0 := by
  obtain ⟨U⟩ := hY0 l f r k ρ R Ω κ F B P b a ε E Y M τ S X
  have hx := U.xt.1 i
  have : IsAlgClosed B := hx.2.2.2.2.1
  have : IsAlgClosed κ := hx.2.2.1
  have hok : IsLegendreParameter a := E.ok.2.1.1
  have hyp457 : IsLegendreParameter (algebraMap κ B a) := by
    refine ⟨?_, (map_ne_zero _).mpr hok.2.1, ?_⟩
    · intro h2; apply hok.1; apply (algebraMap κ B).injective; rw [map_ofNat, map_zero]; exact h2
    · intro h1; apply hok.2.2; apply (algebraMap κ B).injective; simpa using h1
  have hS : IsSupersingularParameter l ε a := E.ok.2.1
  obtain ⟨hDb, hxs⟩ := hBl i
  have key : ∀ s z m, pu _ (U.up i (v i)) (pl _ (U.up i (u i s)) (Y.β z m)) = 0 := by
    intro s z m
    obtain ⟨xq, hx0, hx1, hfixq, hco, -, jumpPattern_of_ne⟩ := hxs s
    obtain ⟨-, -, -, J', -, -, -, -, hJ'⟩ := hU2 l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i (u i s) (xq 0) (xq 1)
      hx0 hx1 (fun σ hσ => ⟨hfixq σ hσ 0, hfixq σ hσ 1⟩) hco (hDb.2.1 s).2.2.1 jumpPattern_of_ne
    have hsum : Y.β ((∑ i', Jv i') (J' z)) m = 0 := by rw [h0]; simp
    rw [LinearMap.sum_apply, map_sum, Finset.sum_apply] at hsum
    rw [Finset.sum_eq_single i] at hsum
    · rw [((hU0 l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i (v i)).2.2 (Jv i) (hJ i)).2, (hJ' z).2 m,
        Pi.single_eq_same] at hsum
      exact hsum
    · intro i' _ hi'
      rw [((hU0 l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i' (v i')).2.2 (Jv i') (hJ i')).2, (hJ' z).2 m,
        Pi.single_eq_of_ne hi', map_zero]
    · simp
  have hZ : ∃ z0 : E.toSv.Z, z0 ≠ 0 := by
    by_contra h
    push_neg at h
    have hli := (hG4 l f r k ρ R Ω κ F B P b a ε E Y).2.1
    have h1 : (1 : Module.End ℚ_[l] E.toSv.Z) = 0 := LinearMap.ext fun z => by rw [h z]; simp
    exact hli.ne_zero (0 : Fin 4) (by rw [Matrix.cons_val_zero]; exact h1)
  obtain ⟨z0, hz0⟩ := hZ
  obtain ⟨n0, hinf⟩ := exists_term_range_infinite_of_injective (l := l) Y.β Y.be.1 z0 hz0
  have hDbB := hX2 l κ (M.Fb i) B (U.L i) a ε (n i) N (u i) (u' i) (U.up i) hx hS (fun _ => rfl) hDb
  have hRtv : HasCoordsIn₂ (Set.range (algebraMap (M.Fb i) (U.L i))) (U.up i (v i)) :=
    hasCoordsIn_range_algebraMap_im a (hx.2.2.2.2.2.2.2.2 a) (v i)
  have hr : ∀ s, ∃ r : ℕ, (l ^ r • (pu _ (U.up i (v i))).comp (pl _ (U.up i (u i s))) : AddMonoid.End _) = 0 := by
    intro s
    obtain ⟨r, hre⟩ := (hT1 l κ (M.Fb i) B (U.L i) hx a ε hS (U.up i (v i)) hRtv).1 (U.up i (u i s))
      (hDbB.2.1 s).1 (hDbB.2.1 s).2.2.1
    refine ⟨r, ?_⟩
    by_contra hne
    have hRe : IsRationalEndomorphism _ ((algebraMap κ B).fieldRange : Set B) (l ^ r • (pu _ (U.up i (v i))).comp (pl _ (U.up i (u i s)))) := by
      rw [RingHom.coe_fieldRange]; exact hre
    have hfin := (((hT0 B _ (algebraMap κ B).fieldRange hyp457 ⟨a, rfl⟩).2 _ _ hRe hRe).2.2 hne).2
    apply hinf
    refine hfin.subset ?_
    rintro _ ⟨z, rfl⟩
    change (l ^ r • (pu _ (U.up i (v i))).comp (pl _ (U.up i (u i s)))) (Y.β z n0) = 0
    rw [AddMonoidHom.smul_apply, AddMonoidHom.comp_apply, key s z n0, smul_zero]
  choose rs hrs using hr
  set R0 := ∑ s, rs s with hR0
  have hPuB : IsPointPushforward _ (U.up i (v i)) (pu _ (U.up i (v i))) := (hE2 B (U.L i) _ hx.2.2.2.2.2.2.1 hyp457 (U.up i (v i))).1
  have hw0 : ∀ x ∈ P0 B (U.L i), (l ^ R0 * N) • pu _ (U.up i (v i)) x = 0 := by
    intro x hx0
    have h3 := hDbB.2.2 (U.up i (v i)) hRtv x hx0
    rw [map_sub, map_sum, sub_eq_zero, map_nsmul] at h3
    rw [mul_smul, h3, Finset.smul_sum]
    refine Finset.sum_eq_zero fun s _ => ?_
    have hle : rs s ≤ R0 := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
    have e : l ^ R0 = l ^ (R0 - rs s) * l ^ rs s := by rw [← pow_add, Nat.sub_add_cancel hle]
    have : l ^ rs s • pu _ (U.up i (v i)) (pl _ (U.up i (u i s)) (pu _ (U.up i (u' i s)) x)) = 0 := by
      have h := congrArg (fun δ : AddMonoid.End _ => δ (pu _ (U.up i (u' i s)) x)) (hrs s)
      exact h
    change l ^ R0 • pu _ (U.up i (v i)) (pl _ (U.up i (u i s)) (pu _ (U.up i (u' i s)) x)) = 0
    rw [e, mul_smul, this, smul_zero]
  have hK0 : 0 < l ^ R0 * N := Nat.mul_pos (pow_pos (Fact.out : l.Prime).pos _) hDb.1
  have hw : ∀ Q Q' : HPlace B (U.L i), (l ^ R0 * N) • (vp _ (U.up i (v i)) Q - vp _ (U.up i (v i)) Q') = 0 := by
    intro Q Q'
    rw [← pu_df_eq_vp_sub _ _ hPuB Q Q']
    exact hw0 _ (AddSubgroup.subset_closure ⟨Q, Q', rfl⟩)
  obtain ⟨c, hc⟩ := exists_eq_ct_of_nsmul_vp_sub_eq_zero hT0 hIz hx.2.2.2.2.2.2.1 _ hyp457 (U.up i (v i)) (l ^ R0 * N)
    (exists_nsmul_ne_zero_of_range_infinite (l := l) Y.β n0 hinf _ hK0) hw
  obtain ⟨P', hP'⟩ := exists_eq_ct_of_im_eq_ct hx a hok (v i) c hc
  exact (hE2 κ (M.Fb i) a (M.rd i).1 hok (v i)).2.2.1 (fun h => h ⟨P', hP'.symm⟩)
end D
end PadicSections.G.LocalCurveModels
