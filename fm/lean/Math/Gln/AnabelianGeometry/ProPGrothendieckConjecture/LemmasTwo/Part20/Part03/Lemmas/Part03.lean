import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part03.StatementPart02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart15.Part05

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.Z
section
open IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.SurfaceActionLimitTower Multiplicative AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurveSurfaceGroup
open ProPGrothendieck.MeasureValuedCocycles (Pf)
variable {p : ℕ} [hp : Fact p.Prime] {K κ Q E : Type} [Field K] [Field κ] [Algebra K κ] [IsAlgClosure K κ] [Group Q] [TopologicalSpace Q] [Pf Q] [Group E]
theorem z_lo (p2 : p ≠ 2) {𝓘} {j : Q →* E} {π : E →* (κ ≃ₐ[K] κ)} (ps : Function.Surjective π) (pk : π.ker = j.range) (L : Type) [Field L] [Algebra ℚ_[p] L] [Algebra L (PadicAlgCl p)] [IsScalarTower ℚ_[p] L (PadicAlgCl p)] [FiniteDimensional ℚ_[p] L] (ι₀ : κ →+* PadicAlgCl p)
    (hK : ∀ a : K, ι₀ (algebraMap K κ a) ∈ (algebraMap L _).range) (v : SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p {p} 𝓘 fun (σ : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) c => ∃ e, (∀ y, ι₀ (π e y) = σ (ι₀ y)) ∧ ∀ x, j (c x) = e * j x * e⁻¹) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra (PadicAlgCl p) Ω) (_ : IsAlgClosed Ω) (M : IntermediateField (PadicAlgCl p) Ω) (C : _) (h : Ge M →* Q), IsHyperbolicCurveProGroup p {p} 𝓘 M C h ∧ Lo ι₀ h j π := by
  classical
  obtain ⟨W, _, _, _, M, C, θ, h, mc, cm⟩ := v
  let A := PadicAlgCl p
  have : IsAlgClosure L A := ⟨inferInstance, .tower_top (K := ℚ_[p]) L⟩
  let _ : Algebra A W := θ.toRingHom.toAlgebra
  have : IsScalarTower L A W := .of_algebraMap_eq fun x => (θ.commutes x).symm
  let l : L →ₐ[ℚ_[p]] PadicAlgCl p := IsScalarTower.toAlgHom _ _ _
  let ι : A →ₐ[L] PadicAlgCl p := .id _ _
  obtain ⟨t, ht⟩ := mc.1.1
  have : CharZero L := l.toRingHom.charZero
  obtain ⟨C₁, ρ, mc₁, hρ⟩ := AbsoluteGenusZero.change_of_constants_adjoin (k' := A) mc ht
  obtain ⟨F, _, _, _, J, hJ, cv, -⟩ := AbsoluteGenusZero.exists_constant_extension_trdeg_one (K := W) ι.toRingHom
  have e₁ := (AbsoluteGenusZero.adjoin_image_adjoin ι.toRingHom J hJ (t : Set W)).symm
  have cv₁ : Cv (adjoin (PadicAlgCl p) (J '' t)) ∅ := e₁ ▸ cv _ ⟨mc₁.1.1, mc₁.1.2.1, mc₁.1.2.2.1, mc₁.1.2.2.2.1, Set.finite_empty⟩
  have : CharZero A := ι.toRingHom.charZero
  obtain ⟨n, C', hn, mc'⟩ := AbsoluteGenusZero.markedGroupConstantExtension_holds p A W F Q ι.toRingHom J _ _ C₁ _ _ p2 hJ mc₁ cv₁ e₁
  obtain ⟨β, hβ⟩ := fg_top ℚ_[p] L
  have := mc.1.2.2.2.1
  have : IsAlgClosure M W := ⟨‹_›, ‹_›⟩
  refine ⟨F, _, _, ‹_›, _, C', _, mc', (t ∪ β.image (algebraMap L W)).image J, fun γ f c => ?_⟩
  obtain ⟨σ, hσ⟩ := AbsoluteGenusZero.f0_res (K := ℚ_[p]) (algebraMap (PadicAlgCl p) F) γ c
  have f1 : ∀ z ∈ t, γ (J z) = J z := fun z hz => f _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hz))
  have jc : ∀ c : ℚ_[p], J (algebraMap L W (algebraMap _ _ c)) = algebraMap _ F (algebraMap _ (PadicAlgCl p) c) := fun c =>
    (congrArg J (θ.commutes _).symm).trans ((hJ _).trans (congrArg _ ((ι.commutes _).trans (l.commutes c))))
  obtain ⟨s, hs⟩ := AbsoluteGenusZero.f0_res (K := M) J γ fun x => em_eq (k := L) (γ.toRingHom.comp J) J (fun d =>
    em_eq (k := ℚ_[p]) ((γ.toRingHom.comp J).comp (algebraMap L W)) (J.comp (algebraMap L W)) (fun a => (congrArg γ (jc a)).trans ((c a).trans (jc a).symm))
      (fun z hz => f _ (Finset.mem_image_of_mem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)))) (hβ.ge trivial : d ∈ _)) f1 (ht.ge x.2)
  obtain ⟨τ, hτ⟩ := AbsoluteGenusZero.f0_res (K := L) θ.toRingHom s.toRingEquiv fun x => (congrArg s (θ.commutes x)).trans ((s.commutes (algebraMap L M x)).trans (θ.commutes x).symm)
  obtain ⟨g, hg⟩ := AbsoluteGenusZero.f0_res (K := K) ι₀ τ.toRingEquiv fun x => by obtain ⟨y, o⟩ := hK x; exact o ▸ τ.commutes y
  obtain ⟨e, rfl⟩ := ps g
  choose r hr using fun x => pk.le (π.normal_ker.conj_mem _ (pk.ge ⟨x, rfl⟩) e)
  obtain ⟨q, hq⟩ := cm s τ r hτ ⟨e, hg, hr⟩
  refine ⟨j q * e, ⟨σ.toRingEquiv, fun c => (hσ c).symm, fun y => (algebraMap _ F).injective ?_⟩, fun u => ?_⟩
  · rw [map_mul, show π (j q) = 1 from pk.ge ⟨q, rfl⟩, one_mul]
    exact (hJ _).symm.trans ((congrArg J ((congrArg θ (hg y)).trans (hτ _))).trans ((hs _).trans ((congrArg γ (hJ _)).trans (hσ _).symm)))
  obtain ⟨v, w⟩ := exists_galois_conj_adjoin γ σ.toRingEquiv (fun c => (hσ c).symm) (Set.forall_mem_image.2 f1) u
  refine ⟨v, w, ?_⟩
  show j (h _) = _ * j (h _) * _
  rw [hq (ρ (n u)) _ (eq_mul_inv_of_mul_eq (AlgEquiv.ext fun z => J.injective ?_)), map_mul, map_mul, map_inv, hr]
  · group
  simp only [AlgEquiv.mul_apply, hρ, hn, hs]
  exact w _
end
open IntermediateField in
open ProPGrothendieck.CuspidalExtension AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal in
theorem lo_holds : CurveOverClosure := by
  rintro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 - ι ⟨N, κ, -, sub, op, ker, cj, k, fd, cm⟩ z
  let H : Subgroup (padicAbsGaloisGroup p) := N.map (MonoidHom.snd E (padicAbsGaloisGroup p))
  have hH : ∀ s, s ∈ H ↔ ∃ e, (e, s) ∈ N := fun s =>
    ⟨fun ⟨z, m, h⟩ => ⟨z.1, by rw [← h]; exact m⟩, fun ⟨e, m⟩ => ⟨_, m, rfl⟩⟩
  have oH : IsOpen (H : Set (padicAbsGaloisGroup p)) := op
  let Hc : ClosedSubgroup (padicAbsGaloisGroup p) := ⟨H, H.isClosed_of_isOpen oH⟩
  have fx : (fixedField H).fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField Hc
  have f0 : FiniteDimensional ℚ_[p] (fixedField H) := (InfiniteGalois.isOpen_iff_finite _).1 (by rw [fx]; exact oH)
  let L : IntermediateField ℚ_[p] (PadicAlgCl p) := k ⊔ fixedField H
  have fL : FiniteDimensional ℚ_[p] L := finiteDimensional_sup _ _
  refine (z_lo p2 X.surj (Subgroup.ext X.ex) L ι (fun a => ⟨⟨_, ?_⟩, rfl⟩) ?_).elim fun F ⟨_, _, _, M, C, h, a, b⟩ => z F M C h a b
  · refine (le_sup_right : fixedField H ≤ L) ((mem_fixedField_iff _ _).2 fun s m => ?_)
    obtain ⟨e, m⟩ := (hH s).1 m
    exact ((sub m (algebraMap K Ω a)).symm.trans (congrArg ι ((X.π e).commutes a)))
  · have : IsAlgClosure k (PadicAlgCl p) := ⟨inferInstance, inferInstance⟩
    refine NodalFibres.nodalFibres_cb_holds p {p} P k (PadicAlgCl p) L (PadicAlgCl p) (CuspGroups₄ X.S) (inclusion (le_sup_left : k ≤ L)).toRingHom (RingEquiv.refl _) _ _ (fun a => rfl) (fun σ σ' c h ⟨e, a, b⟩ => ?_) cm
    have m : (σ'.restrictScalars ℚ_[p]) ∈ H := by
      rw [← fx]
      exact fun x => σ'.commutes ⟨x.1, (le_sup_right : fixedField H ≤ L) x.2⟩
    obtain ⟨e', m⟩ := (hH _).1 m
    have e₂ : X.π (e * e'⁻¹) = 1 := by
      rw [map_mul, map_inv, mul_inv_eq_one]
      exact AlgEquiv.ext fun y => ι.injective ((a y).trans (sub m y).symm)
    obtain ⟨q, hq⟩ := (X.ex _).1 e₂
    have m₂ : (e, σ'.restrictScalars ℚ_[p]) ∈ N := by
      have := N.mul_mem ((ker (X.j q, 1)).2 ⟨q, rfl⟩).1 m
      rwa [Prod.mk_mul_mk, one_mul, hq, inv_mul_cancel_right] at this
    exact ⟨⟨_, m₂⟩, trivial, funext fun y => h y, funext fun x => X.inj ((b x).trans (cj ⟨_, m₂⟩ x).symm)⟩
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.Z
