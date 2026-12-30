import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TateModuleLift.Main
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantMapCount.Part02
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DoubleDifferences.LiftUniqueness
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltedCover.ComparisonBijective
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeSpan.VanishingAtLevelZero
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeSpan.TorsionBasis
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem comp_io0_eq_zero_iff (hU4 : U4) (hU5 : U5) (hN1 : N1) (hK1 : K1) (hY0 : Y0) (hU0 : U0) (hD2 : D2) :
    ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (k₀ : FinitePadicSubfield l) (T : PicardTorsionBasis l Ω F) φ θ ζ ζ' g, GoodChartCondition M k₀ k τ a → IsSourceData T M k₀ k τ φ θ ζ ζ' → IsActionFamily T k₀ τ φ θ g →
  ∀ (V0 : Submodule ℚ_[l] (Fin T.w → ℚ_[l])), (∀ v, v ∈ V0 ↔ v ∈ Vp T φ θ ∧ ∀ n : ℕ, T.b (((l : ℚ_[l]) ^ n)⁻¹ • v) ∈ M.SameDiscClasses) →
  ∀ (io0 : V0 →ₗ[ℚ_[l]] S.Z), CoverInclusionCondition X T io0 → ∃ s' : Module.End ℚ_[l] S.Z, (∀ y z, X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (Pic.push ζ' ∘ y) (s' z)) ∧
    (∀ j ∈ InducedHomLattice X E, j ∘ₗ s' ∈ InducedHomLattice X E) ∧ ∀ j ∈ Submodule.span ℚ_[l] (InducedHomLattice X E : Set (S.Z →ₗ[ℚ_[l]] E.toSv.Z)),
      (j ∘ₗ io0 = 0 ↔ j ∘ₗ (s' - 1) = 0) := by
  have key : ∀ (K U V W : Type) [Field K] [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [Module K U] [Module K V] [Module K W]
      (G : Set (V →ₗ[K] W)) (L : AddSubgroup (V →ₗ[K] W)) (s : Module.End K V) (io : U →ₗ[K] V) (Bm : U → U) (Q : V → Prop) (c : ℤ),
      L = AddSubgroup.closure G → (∀ x ∈ G, ∃ j' ∈ G, (1 : Module.End K W) ∘ₗ j' = c ^ 0 • (x ∘ₗ s)) →
      Function.Surjective Bm → (∀ v, io (Bm v) = (s - 1) (io v)) →
      (∀ j ∈ Submodule.span K (L : Set (V →ₗ[K] W)), (∀ z, Q z → j z = 0) → j = 0) → (∀ z, Q z → ∃ w, (s - 1) z = io w) →
      (∀ j ∈ L, j ∘ₗ s ∈ L) ∧ ∀ j ∈ Submodule.span K (L : Set (V →ₗ[K] W)), (j ∘ₗ io = 0 ↔ j ∘ₗ (s - 1) = 0) := by
    intro K U V W _ _ _ _ _ _ _ G L s io Bm Q c hL hU hBsurj hio hKl hQ
    have hLs : ∀ j ∈ L, j ∘ₗ s ∈ L := by
      subst hL
      intro j hj
      induction hj using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨j', hj', e⟩ := hU x hx
        rw [pow_zero, one_smul] at e
        have e' : j' = x ∘ₗ s := (LinearMap.id_comp j').symm.trans e
        rw [← e']; exact AddSubgroup.subset_closure hj'
      | zero => rw [LinearMap.zero_comp]; exact zero_mem _
      | add x y _ _ hx hy => rw [LinearMap.add_comp]; exact add_mem hx hy
      | neg x _ hx => rw [LinearMap.neg_comp]; exact neg_mem hx
    have hLe : ∀ j ∈ L, j ∘ₗ (s - 1) ∈ L := fun j hj => by
      simp only [LinearMap.comp_sub, Module.End.one_eq_id, LinearMap.comp_id]
      exact sub_mem (hLs j hj) hj
    have hspan_e : ∀ j ∈ Submodule.span K (L : Set (V →ₗ[K] W)), j ∘ₗ (s - 1) ∈ Submodule.span K (L : Set (V →ₗ[K] W)) := by
      intro j hj
      induction hj using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span (hLe x hx)
      | zero => simp
      | add x y _ _ hx hy => rw [LinearMap.add_comp]; exact add_mem hx hy
      | smul c x _ hx => rw [LinearMap.smul_comp]; exact Submodule.smul_mem _ c hx
    refine ⟨hLs, fun j hj => ⟨fun h0 => ?_, fun h0 => ?_⟩⟩
    · refine hKl _ (hspan_e j hj) fun z hz => ?_
      obtain ⟨w, e1⟩ := hQ z hz
      rw [LinearMap.comp_apply, e1, ← LinearMap.comp_apply, h0, LinearMap.zero_apply]
    · refine LinearMap.ext fun v => ?_
      obtain ⟨v', rfl⟩ := hBsurj v
      rw [LinearMap.comp_apply, hio, ← LinearMap.comp_apply, h0, LinearMap.zero_apply, LinearMap.zero_apply]
  have key2 : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (s : Module.End K V) (z : V), (s - 1) z = s z - z :=
    fun _ _ _ _ _ _ _ => rfl
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR V0 hV0 io0 hio0
  have hKl := @eq_zero_of_mem_span_of_level_zero hU4 hK1 hY0 hU0
  have hTz := @exists_torsionBasis_of_level_zero hD2
  have hRa := thetaPart_eq_range_holds l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR
  have hζ'1 := hS.2.2.1
  have hζt := hS.2.2.2.1
  refine hS.2.2.2.2.2.2.elim fun m hm0 => hm0.elim fun q hq0 => ?_
  have hz' := hq0.1
  have hzl := hq0.2.1
  have hζ't : ζ'.σ M.t = M.t := by
    have h : ∀ n : ℕ, (ζ.σ ^ n) M.t = M.t := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ]; exact (congrArg (ζ.σ ^ n) hζt).trans ih
    rw [hz']; exact h _
  have hρ0 : 0 ≤ ρ := le_trans (inv_nonneg.2 (Nat.cast_nonneg l)) P.ul.2.2.1
  have hLf : E.C.LiftsCoefficientMap E.C (fun c => (1 : Au l) c ^ l ^ 0) ρ (1 : Module.End ℚ_[l] E.toSv.Z).toAddMonoidHom := by
    have h := lifts_id_id hN1 E.C (l := l) hρ0 P.ul.2.2.2.1
    convert h using 1
    all_goals first | (funext c; simp) | rfl | (ext; simp)
  have hWm : IsInverseFrobeniusPowerLift k (1 : Au l) 0 := ⟨fun z => rfl, fun c => Iff.rfl, fun c _ => by simp⟩
  refine (hU5 l f r k ρ R Ω κ F B P b a ε E Y M τ S X ζ' 1 1 0 1 hζ'1 (fun c => rfl) hWm hζ't hLf).elim fun s' hs' => ?_
  have hIn := hs'.1
  have hU := hs'.2.2
  have hbA : ∀ (u : Fin T.w → ℚ_[l]) (n : ℕ), T.b (((l : ℚ_[l]) ^ n)⁻¹ • (mq T (Pic.push ζ') - 1) u) =
      Pic.push ζ' (T.b (((l : ℚ_[l]) ^ n)⁻¹ • u)) - T.b (((l : ℚ_[l]) ^ n)⁻¹ • u) := by
    intro u n
    rw [← map_smul, LinearMap.sub_apply, Module.End.one_apply, map_sub, PadicSections.G.EquivariantMatrixRingMap.spec T (Pic.push ζ')]
  have hIe : ∀ u z, X.PicardSequenceMapsTo (fun n => T.b (((l : ℚ_[l]) ^ n)⁻¹ • u)) z →
      X.PicardSequenceMapsTo (fun n => T.b (((l : ℚ_[l]) ^ n)⁻¹ • (mq T (Pic.push ζ') - 1) u)) ((s' - 1) z) := by
    intro u z h
    have h2 := sequence_lift_sub X (hIn _ _ h) h
    have e : (fun n => T.b (((l : ℚ_[l]) ^ n)⁻¹ • (mq T (Pic.push ζ') - 1) u)) =
        fun n => (Pic.push ζ' ∘ fun n => T.b (((l : ℚ_[l]) ^ n)⁻¹ • u)) n - T.b (((l : ℚ_[l]) ^ n)⁻¹ • u) :=
      funext fun n => hbA u n
    exact (congrArg₂ X.PicardSequenceMapsTo e (key2 ℚ_[l] S.Z s' z)).mpr h2
  have hPf : ∀ x ∈ M.SameDiscClasses, Pic.push ζ' x ∈ M.SameDiscClasses :=
    semilinearAutPreservesPicSubgroup_holds l Ω κ F b M ζ' (fun c => ⟨c, by rw [hζ'1 c]; rfl, Iff.rfl⟩) hζ't
  have hV0A : ∀ u z, X.PicardSequenceMapsTo (fun n => T.b (((l : ℚ_[l]) ^ n)⁻¹ • u)) z → (mq T (Pic.push ζ') - 1) u ∈ V0 := by
    intro u z h
    refine (hV0 _).2 ⟨?_, fun n => ?_⟩
    · rw [hRa]; exact ⟨u, rfl⟩
    · rw [hbA]; obtain ⟨h1, -⟩ := h n; exact M.SameDiscClasses.sub_mem (hPf _ h1) h1
  have hmaps : ∀ v ∈ V0, (mq T (Pic.push ζ') - 1) v ∈ V0 := fun v hv => hV0A v (io0 ⟨v, hv⟩) (hio0 ⟨v, hv⟩)
  let Bm : V0 →ₗ[ℚ_[l]] V0 := (mq T (Pic.push ζ') - 1).restrict hmaps
  have hAl : mq T (Pic.push ζ') ^ l = 1 := by
    obtain ⟨u, hu, hm⟩ := PadicSections.G.EquivariantMatrixRingMap.pow_ex T ζ' l
    rw [← hm, PadicSections.G.EquivariantMatrixRingMap.push_eq PadicSections.G.EquivariantMatrixRingMap.identityAut u (by rw [hu, hzl]; rfl),
      PadicSections.G.ArtinSchreierPicard.pic_push_of_eq_one PadicSections.G.EquivariantMatrixRingMap.identityAut rfl, PadicSections.G.EquivariantMatrixRingMap.one]
  have hkey0 : ∀ A : Module.End ℚ_[l] (Fin T.w → ℚ_[l]), A ^ l = 1 → ∀ u, (A - 1) ((A - 1) u) = 0 → (A - 1) u = 0 := by
    intro A hAl u h
    have hw : A ((A - 1) u) = (A - 1) u := by
      rw [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at h; exact h
    have hp : ∀ i : ℕ, (A ^ i) ((A - 1) u) = (A - 1) u := by
      intro i
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ, Module.End.mul_apply, hw, ih]
    have hg := congrArg (fun G : Module.End ℚ_[l] (Fin T.w → ℚ_[l]) => G u) (geom_sum_mul A l)
    simp only [hAl, sub_self, LinearMap.zero_apply, Module.End.mul_apply] at hg
    rw [LinearMap.sum_apply] at hg
    simp only [hp, Finset.sum_const, Finset.card_range] at hg
    have hl0 : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
    rw [← Nat.cast_smul_eq_nsmul ℚ_[l]] at hg
    exact (smul_eq_zero.1 hg).resolve_left hl0
  have hkey := hkey0 _ hAl
  have hBinj : Function.Injective Bm := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hv' : (mq T (Pic.push ζ') - 1) v.1 = 0 := congrArg Subtype.val hv
    have hvr : v.1 ∈ LinearMap.range (mq T (Pic.push ζ') - 1) := by rw [← hRa]; exact ((hV0 _).1 v.2).1
    obtain ⟨u, hu⟩ := hvr
    apply Subtype.ext
    show v.1 = 0
    rw [← hu] at hv' ⊢
    exact hkey u hv'
  have hBsurj : Function.Surjective Bm := LinearMap.injective_iff_surjective.1 hBinj
  have hio : ∀ v : V0, io0 (Bm v) = (s' - 1) (io0 v) := fun v =>
    eq_of_sequence_lift X (hio0 (Bm v)) (hIe v.1 (io0 v) (hio0 v))
  exact ⟨s', hIn, key ℚ_[l] V0 S.Z E.toSv.Z {J | ∃ i u, IsInducedByPoint X E i u J} (InducedHomLattice X E) s' io0 Bm (fun z => S.at z 0 = 0) ((ε : ℤ) * l) rfl
    (fun x hx => hx.elim fun i hi => hi.elim fun u hu => (hU i u x hu).elim fun i' h1 => h1.elim fun u' h2 => h2.elim fun j' h3 =>
      ⟨j', ⟨i', u', h3.1⟩, h3.2.1⟩) hBsurj hio (fun j hj hz => hKl E Y X hG j hj hz)
    (fun z hz => (hTz X T z hz).elim fun u hu => ⟨⟨_, hV0A u z hu⟩, eq_of_sequence_lift X (hIe u z hu) (hio0 ⟨_, hV0A u z hu⟩)⟩)⟩

end PadicSections.G.LocalCurveModels
