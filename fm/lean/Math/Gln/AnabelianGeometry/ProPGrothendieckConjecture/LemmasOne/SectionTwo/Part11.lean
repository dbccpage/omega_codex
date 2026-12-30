import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionTwo.Part10
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.UniqueMultiplication
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.SaturatedLattice
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.LinearFunctional
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.GaloisCommutation
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LineDataEvaluation.ClassOfProduct
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.DivisionSequences
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.CommonExtension

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis)
open scoped Classical
theorem sectionTwo_lemma17 {l : ℕ} [Fact l.Prime] {H : Type} [AddCommGroup H] [Module ℚ_[l] H] {m : ℕ} {x : Fin m → H} (li : LinearIndependent ℤ x) : LinearIndependent (RationalSubfieldOfPadics l) x := by
  rw [Fintype.linearIndependent_iff] at li ⊢
  intro c hc i
  have hq : ∀ i, ∃ q : ℚ, algebraMap ℚ ℚ_[l] q = (c i).1 := fun i =>
    RingHom.mem_fieldRange.1 (show (c i).1 ∈ (algebraMap ℚ ℚ_[l]).fieldRange from Subfield.bot_eq_of_charZero (K := ℚ_[l]) ▸ (c i).2)
  choose q hq using hq
  obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
  choose Mz hM using hD
  have key : ∀ i, ((Mz i : ℤ) : ℚ_[l]) = ((D : ℤ) : ℚ_[l]) * (c i).1 := fun i => by
    have := congrArg (algebraMap ℚ ℚ_[l]) (hM i)
    rw [← hq i]
    simpa [zsmul_eq_mul, Algebra.smul_def] using this
  have s0 : ∑ i, Mz i • x i = 0 := by
    have : ∑ i, Mz i • x i = (D : ℤ) • ∑ i, c i • x i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Int.cast_smul_eq_zsmul ℚ_[l], key, mul_smul, Int.cast_smul_eq_zsmul]
      rfl
    rw [this, hc, smul_zero]
  have h0 := key i
  rw [li Mz s0 i, Int.cast_zero] at h0
  exact Subtype.ext ((mul_eq_zero.1 h0.symm).resolve_left (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero D.2)))
section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {k : FinitePadicSubfield l}
  {τ : Au l → ConstantPreservingAut₃ Ω F} {T : PicardTorsionBasis l Ω F} {Λ : AbsoluteGenusZero.N.Lw b a ε k} {M : GaussModel b F}
theorem sectionTwo_lemma16 {z : ConstantPreservingAut₃ Ω F} (hl1 : z.σ ^ l = 1) (x : Fin T.w → ℚ_[l]) (hx : x ∈ (ms T z - 1).range) : ∃ y ∈ (ms T z - 1).range, (ms T z - 1) y = x := by
  obtain ⟨y, hy, e⟩ := exists_sub_one_mulVec_eq_of_mem_range _ (push_matrix_pow_eq_one tm_holds₂ T z hl1) (ms T z - 1).range rfl x hx
  refine ⟨y, hy, ?_⟩
  rw [← e, Matrix.sub_mulVec, Matrix.one_mulVec]
  rfl
theorem sectionTwo_lemma13 (k : FinitePadicSubfield l) : FieldPairCondition k k := ⟨le_rfl, fun σ hσ x => ⟨fun h => by
  have e := σ.injective (hσ.2 _ h)
  rwa [e] at h, fun h => by rw [hσ.2 x h]; exact h⟩⟩
variable (c : AbsoluteGenusZero.N.Lc τ T Λ M) (z : ConstantPreservingAut₃ Ω F)
set_option maxHeartbeats 1600000 in
theorem sectionTwo_lemma18 (hOn : OnK z 1) (hl1 : z.σ ^ l = 1) (ht : z.σ M.t = M.t) (h' : (ms T z - 1).range ≤ c.U) (g : Au l → End ℚ_[l] (ms T z - 1).range) (n : ℕ)
    (hd : finrank ℚ_[l] (ms T z - 1).range = 2 * n) (hb : ∀ σ, IsIsometryFixingField k σ → Bijective (g σ)) (he : ∀ σ, IsIsometryFixingField k σ → (c.ι ∘ₗ Submodule.inclusion h') ∘ₗ g σ = c.S.V.g σ ∘ₗ c.ι ∘ₗ Submodule.inclusion h') :
    ∀ j : Fin (4 * n + 1) → InducedHomLattice c.X Λ.E, ¬ LinearIndependent ℤ fun q => (j q).1 ∘ₗ c.ι ∘ₗ Submodule.inclusion h' := by
  intro j li
  obtain ⟨C, hC⟩ := q2_holds l Ω κ F b a ε k τ T Λ.E.ok.1 Λ.E.ok.2.1 c.X.pl.1.1 k k Λ (sectionTwo_lemma13 k)
  obtain ⟨idp, -, -, l4⟩ := q3_holds l Ω κ F b a ε k τ T Λ.E.ok.1 Λ.E.ok.2.1 c.X.pl.1.1 k k Λ C M c hC
  obtain ⟨gz, hgz, hL⟩ := l4 1 C.I.one_mem z ⟨1, hOn, fun _ => rfl⟩ ht
  let e0 : c.U →ₗ[ℚ_[l]] (ms T z - 1).range := LinearMap.codRestrict _ (c.U.subtype ∘ₗ (gz - 1)) fun u => ⟨u.1, by
    change ms T z u.1 - u.1 = (gz u).1 - u.1
    rw [hgz]⟩
  have sj : Surjective e0 := fun v => by
    obtain ⟨y, hy, e⟩ := sectionTwo_lemma16 hl1 v.1 v.2
    refine ⟨⟨y, h' hy⟩, Subtype.ext (Eq.trans ?_ e)⟩
    change (gz ⟨y, h' hy⟩).1 - y = ms T z y - y
    rw [hgz]
  have i2 := s5_holds l 1 Λ.E.toSv.Z c.U (ms T z - 1).range c.lat (fun _ => Submodule.inclusion h') (fun _ => e0) idp
    (by rw [iSup_const]; exact LinearMap.range_eq_top.2 sj) fun x hx _ _ => by
      have e : x ∘ₗ Submodule.inclusion h' ∘ₗ e0 = x ∘ₗ gz - x := LinearMap.ext fun u => by
        have : Submodule.inclusion h' (e0 u) = gz u - u := Subtype.ext rfl
        simp [this]
      have m := hL x hx
      rw [inv_one, C.mul.1, Module.End.one_eq_id, LinearMap.id_comp] at m
      rw [e]
      exact sub_mem m hx
  have li' := i2 _ _ (fun q => Submodule.subset_span ⟨(j q).1 ∘ₗ c.ι, Submodule.subset_span (AddSubgroup.subset_closure ⟨_, (j q).2, rfl⟩), 0, rfl⟩) (sectionTwo_lemma17 li)
  have := C.rb _ g _ _ (fun σ hσ => ⟨hb σ ((hC.2.2 σ).1.1 hσ), fun q => LinearMap.ext fun v => by
    have gk := (hC.2.2 σ).1.1 hσ
    have e1 := LinearMap.congr_fun (he σ gk) v
    have e2 := LinearMap.congr_fun (((q3_u4 c).2 _ (j q).2).2 σ gk) (c.ι (Submodule.inclusion h' v))
    rw [(hC.2.2 σ).2.2.1 hσ]
    exact (congrArg (j q).1 e1).trans e2⟩) li'
  omega
variable {c z} {ζ : c.S.K ≃+* c.S.K} {s : Module.End ℚ_[l] c.S.Z}
set_option maxHeartbeats 1600000 in
theorem sectionTwo_lemma14 (hZt : AutomorphismActsOnCover c.S ζ s) (hIn : ∀ y x, c.X.PicardSequenceMapsTo y x → c.X.PicardSequenceMapsTo (Pic.push z ∘ y) (s x)) (h' : (ms T z - 1).range ≤ c.U) (x : c.S.Z) (Y : ℕ → Pic Ω F) (hY : c.X.PicardSequenceMapsTo Y x)
    (lam : ℂ_[l]) (hlam : IsAlgebraic ℚ_[l] lam) (e : c.S.K) (he : c.S.CoverSeriesCondition e) (hx : lg0 c.S x = c.S.C.c lam * e) :
    ∃ k₃ : FinitePadicSubfield l, k.1 ≤ k₃.1 ∧ ∀ σ', IsIsometryFixingField k₃ σ' → c.S.V.g σ' (s x - x) - (s x - x) ∈ (c.ι ∘ₗ Submodule.inclusion h').range := by
  have key : ∀ (A V : Type) [AddCommGroup A] [Module ℚ_[l] A] [AddCommGroup V] [Module ℚ_[l] V] (U : Submodule ℚ_[l] A) (m : End ℚ_[l] A) (h' : (m - 1).range ≤ U)
      (ι : U →ₗ[ℚ_[l]] V) (s g : V →ₗ[ℚ_[l]] V) (x : V), (∃ u, ι u = g x - x) → (∃ gz : End ℚ_[l] U, (∀ v, (gz v).1 = m v) ∧ ι ∘ₗ gz = s ∘ₗ ι) → s (g x) = g (s x) →
      g (s x - x) - (s x - x) ∈ (ι ∘ₗ Submodule.inclusion h').range := by
    rintro A V _ _ _ _ U m h' ι s g x ⟨u, hu⟩ ⟨gz, hgz, hc⟩ cm
    refine ⟨⟨(m - 1) u.1, ⟨u.1, rfl⟩⟩, ?_⟩
    have e1 : Submodule.inclusion h' ⟨(m - 1) u.1, ⟨u.1, rfl⟩⟩ = gz u - u := Subtype.ext (by
      change m u.1 - u.1 = (gz u).1 - u.1
      rw [hgz])
    rw [LinearMap.comp_apply, e1, map_sub, show ι (gz u) = s (ι u) from LinearMap.congr_fun hc u, hu, map_sub, map_sub, cm]
    abel
  refine Exists.elim (PadicSections.G.LocalCurveModels.Q.exists_finiteExtension_mem_of_isAlgebraic₂ k hlam) fun k₃ hh => ⟨k₃, hh.1, fun σ' h3 => ?_⟩
  have le := hh.1
  have mem := hh.2
  have hk : IsIsometryFixingField k σ' := ⟨h3.1, fun a ha => h3.2 a (le ha)⟩
  have hq : ∀ p, σ' (po (c.S.C.co (lg0 c.S x)) p) = po (c.S.C.co (lg0 c.S x)) p := fun p => by
    rw [hx, coeff_const_mul_eq_smul]
    change σ' (lam * c.S.C.co e p.1 _) = lam * c.S.C.co e p.1 _
    rw [map_mul, h3.2 _ mem, hk.2 _ (he.2 _ _)]
  have hw : ∀ p, Λ.P.θ (c.S.V.lg p (c.S.V.g σ' x - x)) = 0 := fun p => by
    have e1 := ((c.S.V.pe p).1 x).2.2 σ' hk
    have e3 : Λ.P.θ (c.S.V.lg p x) = po (c.S.C.co (lg0 c.S x)) p := ((c.S.V.pe p).2 x).2.1
    have e2 := (congrArg (fun w => Λ.P.θ w) e1).trans ((Λ.P.ga σ' hk).2.2.2.2 _).1
    have e4 := e2.trans ((congrArg (fun w => σ' w) e3).trans ((hq p).trans e3.symm))
    have e5 := map_sub (c.S.V.lg p) (c.S.V.g σ' x) x
    exact (congrArg (fun w => Λ.P.θ w) e5).trans ((map_sub Λ.P.θ _ _).trans (sub_eq_zero.2 e4))
  have hu := mem_range_of_log_eq_zero c _ hw
  have hg := q3_res c (Pic.push z) s hIn
  have cm := commutes_galois_action_on_system hN1 hN2 c.S c.X ζ s hZt σ' hk Y (fun n => (hY n).choose) x hY
  exact @key _ c.S.Z _ _ _ c.S.md c.U (ms T z) h' c.ι s (c.S.V.g σ') x hu hg cm
set_option maxHeartbeats 1600000 in
theorem sectionTwo_lemma15 (hZt : AutomorphismActsOnCover c.S ζ s) (hIn : ∀ y x, c.X.PicardSequenceMapsTo y x → c.X.PicardSequenceMapsTo (Pic.push z ∘ y) (s x)) (h' : (ms T z - 1).range ≤ c.U) (n : ℕ) (p : Fin n → PolarIndex c.r)
    (hd : ∀ y : Fin n → k.1, ∃ d : c.S.D.Γ → k.1, ∀ t, ∑ γ, (d γ : ℂ_[l]) * hSubOneCoordinate c.S ζ (p t) (DiscMonomial₂ c.S γ.1.1 (-(γ.1.2 + 1 : ℤ))) = y t)
    (hLO : HoldsOnOpenSubgroup₂ fun σ => PadicSections.G.LocalCurveModels.IsInertiaElement₄ k σ → ∀ c₀, IsAlgebraic ℚ_[l] c₀ → ∀ y, c.S.CoverSeriesCondition y → c.S.C.h y = y → ∃ (x : c.S.Z) (Y : _) (N : ℕ), c.X.PicardSequenceMapsTo Y x ∧ lg0 c.S x = c.S.C.c (l ^ N * (2 * c₀ - σ c₀ - σ.symm c₀)) * y) :
    HoldsOnOpenSubgroup₂ fun σ => PadicSections.G.LocalCurveModels.IsInertiaElement₄ k σ → ∀ c₀, IsAlgebraic ℚ_[l] c₀ → ∀ y : Fin n → k.1, ∃ x, (HoldsOnOpenSubgroup₂ fun σ' => c.S.V.g σ' x - x ∈ (c.ι ∘ₗ Submodule.inclusion h').range ∧ c.S.V.π (c.S.V.g σ' x) = c.S.V.g σ' (c.S.V.π x)) ∧
      ∀ t, Λ.P.θ (c.S.V.lg (p t) x) = (2 * c₀ - σ c₀ - σ.symm c₀) * y t := by
  have l0 : (l : ℂ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have key : ∀ (V ι : Type) [AddCommGroup V] [Module ℚ_[l] V] [Fintype ι] (v : ι → V) (N : ι → ℕ), ∃ x : V,
      (∀ (g : V →ₗ[ℚ_[l]] V) (C : Submodule ℚ_[l] V), (∀ γ, g (v γ) - v γ ∈ C) → g x - x ∈ C) ∧
      ∀ (f : V →ₗ[ℚ_[l]] ℂ_[l]) (A B : ℂ_[l]) (w : ι → ℂ_[l]), (∀ γ, f (v γ) = (l : ℂ_[l]) ^ N γ * (A * w γ)) → ∑ γ, w γ = B → f x = A * B := by
    intro V ι _ _ _ v N
    refine ⟨∑ γ, ((l : ℚ_[l]) ^ N γ)⁻¹ • v γ, fun g C h => ?_, fun f A B w h e => ?_⟩
    · rw [map_sum, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun γ _ => ?_
      rw [map_smul, ← smul_sub]
      exact Submodule.smul_mem _ _ (h γ)
    · rw [map_sum, ← e, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [map_smul, h, Algebra.smul_def, map_inv₀, map_pow, map_natCast, inv_mul_cancel_left₀ (pow_ne_zero _ l0)]
  refine Exists.elim hLO fun k₂ hk₂ => ⟨k₂, fun σ hσ hI c₀ hc₀ y => Exists.elim (hd y) fun d hdd => ?_⟩
  have := k.2
  have fx : ∀ r, σ (algebraMap ℚ_[l] ℂ_[l] r) = algebraMap ℚ_[l] ℂ_[l] r := fun r => hI.1.2 _ (k.1.algebraMap_mem r)
  have a1 : ∀ w, IsAlgebraic ℚ_[l] w → IsAlgebraic ℚ_[l] (σ w) := fun w h => h.algHom (AlgEquiv.ofRingEquiv (f := σ) fx).toAlgHom
  have a2 : ∀ w, IsAlgebraic ℚ_[l] w → IsAlgebraic ℚ_[l] (σ.symm w) := fun w h => h.algHom (AlgEquiv.ofRingEquiv (f := σ) fx).symm.toAlgHom
  have hw : ∀ γ, IsAlgebraic ℚ_[l] (c₀ * (d γ : ℂ_[l])) := fun γ => hc₀.mul ((Algebra.IsAlgebraic.isAlgebraic (d γ)).algHom k.1.val)
  have h0 := fun γ : c.S.D.Γ => hk₂ σ hσ hI (c₀ * d γ) (hw γ) _ (discMonomial_rational c.S γ.1.1 (-(γ.1.2 + 1 : ℤ))) (projection_discMonomial c.S γ.1 γ.2)
  refine Exists.elim (Classical.axiomOfChoice h0) fun zz h1 => ?_
  refine Exists.elim (Classical.axiomOfChoice h1) fun Y h2 => ?_
  refine Exists.elim (Classical.axiomOfChoice h2) fun N h3 => ?_
  have hY := fun γ => (h3 γ).1
  have hlg := fun γ => (h3 γ).2
  have hlam : ∀ γ, IsAlgebraic ℚ_[l] ((l : ℂ_[l]) ^ N γ * (2 * (c₀ * d γ) - σ (c₀ * d γ) - σ.symm (c₀ * d γ))) := fun γ => by
    have n1 : ∀ m : ℕ, IsAlgebraic ℚ_[l] (m : ℂ_[l]) := fun m => by simpa using isAlgebraic_algebraMap (R := ℚ_[l]) (A := ℂ_[l]) (m : ℚ_[l])
    have h2 : IsAlgebraic ℚ_[l] (2 : ℂ_[l]) := by simpa using n1 2
    exact ((n1 l).pow _).mul (((h2.mul (hw γ)).sub (a1 _ (hw γ))).sub (a2 _ (hw γ)))
  have h5 := fun γ => sectionTwo_lemma14 hZt hIn h' (zz γ) (Y γ) (hY γ) _ (hlam γ) _ (discMonomial_rational c.S γ.1.1 (-(γ.1.2 + 1 : ℤ))) (hlg γ)
  refine Exists.elim (Classical.axiomOfChoice h5) fun k₃ hk₃ => ?_
  refine Exists.elim (exists_common_extension_field k fun i => k₃ ((Fintype.equivFin c.S.D.Γ).symm i)) fun k₄ hh => ?_
  have hnl := hh.1
  have hk₄ := hh.2
  refine Exists.elim (@key c.S.Z c.S.D.Γ _ c.S.md _ (fun γ => s (zz γ) - zz γ) N) fun x hx => ?_
  refine ⟨x, ⟨k₄, fun σ' h4 => ⟨?_, frobenius_commute_galois_action c.X ⟨h4.1, fun a ha => h4.2 a (hnl.1 ha)⟩ _⟩⟩, fun t => ?_⟩
  · refine hx.1 (c.S.V.g σ') _ fun γ => (hk₃ γ).2 σ' ⟨h4.1, fun a ha => h4.2 a ?_⟩
    have := hk₄ (Fintype.equivFin c.S.D.Γ γ)
    simp only [Equiv.symm_apply_apply] at this
    exact this ha
  · have e : ∀ γ, periodLinearForm c.S (p t) (s (zz γ) - zz γ) = (l : ℂ_[l]) ^ N γ * ((2 * c₀ - σ c₀ - σ.symm c₀) * ((d γ : ℂ_[l]) * hSubOneCoordinate c.S ζ (p t) (DiscMonomial₂ c.S γ.1.1 (-(γ.1.2 + 1 : ℤ))))) := fun γ => by
      have d1 : σ (d γ : ℂ_[l]) = d γ := hI.1.2 _ (d γ).2
      have d2 : σ.symm (d γ : ℂ_[l]) = d γ := σ.symm_apply_eq.2 d1.symm
      rw [periodLinearForm_sub_self hZt, hlg, hSubOneCoordinate_const_mul hZt, map_mul σ, map_mul σ.symm, d1, d2]
      ring
    exact hx.2 (periodLinearForm c.S (p t)) _ _ _ e (hdd t)
end
end ProPGrothendieck.ProPGrothendieckLemmas
