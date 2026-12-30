import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HilbertEigenformVarieties.Part02

noncomputable section
open NumberField Matrix
open scoped PadicComplex
namespace ProPGrothendieck.GrothendieckReductions.S
open HilbertEigenformVarieties (Qb ComplexAutomorphismsOver Fix AutomorphismCondition₂ IsInDecompositionGroup)
def EqualOnOpenOfEqualAtPlace : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Subfield (PadicAlgCl p)) [NumberField K] r r', p ≠ 2 → Tq (K := K) r True → Tq (K := K) r' False →
  (∀ σ, (r σ).det = algebraMap ℚ_[p] _ (cyclotomicCharacter _ p σ.toRingEquiv : ℤ_[p]) ∧ (r' σ).det = (r σ).det) →
  (∀ c : Finset (PadicAlgCl p), HilbertEigenformVarieties.NoLineStableUnder r (fun σ => ∀ y ∈ c, σ y = y) ∧ HilbertEigenformVarieties.NoLineStableUnder r' fun σ => ∀ y ∈ c, σ y = y) → (∀ σ, (∀ y, ‖σ y‖ = ‖y‖) → r' σ = r σ) →
  ∃ c : Finset (PadicAlgCl p), ∀ σ, (∀ y ∈ c, σ y = y) → r' σ = r σ
def LocalGlobalComparisonTwo : Prop := ∀ (p : ℕ) [Fact p.Prime] [Fact (¬ IsUnit (p : 𝓞_ℂ_[p]))] (K : Subfield (PadicAlgCl p)) [NumberField K] [NumberField.IsTotallyReal K] r r', p ≠ 2 → Odd (Module.finrank ℚ K) → 1 < Module.finrank ℚ K →
  (∀ g : PadicAlgCl p ≃+* PadicAlgCl p, ∀ y ∈ K, ‖g y‖ = ‖y‖) → Rq (K := K) r → Rq (K := K) r' → (∀ σ, (∀ y, ‖σ y‖ = ‖y‖) → r' σ = r σ) → Pc r → Ht r →
  ∃ c : Finset (PadicAlgCl p), ∀ σ, (∀ y ∈ c, σ y = y) → r' σ = r σ
theorem equalOnOpenOfEqualAtPlace_of (tl : HilbertEigenformVarieties.PlaneDeterminedByOnePlaceTwo) (pk : PK) (kf : KF) (xa : XA) (is : IS) : EqualOnOpenOfEqualAtPlace := by
  classical
  intro p _ K _ r r' p2 t t' dt nl lo
  obtain ⟨κ⟩ : Nonempty (ℂ ≃+* PadicAlgCl p) := (padicAlgCl_ringEquiv_complex_nonempty p).map .symm
  obtain ⟨F, _, -, s, m, su, h⟩ := kf p K κ
  let e : Qb →+* ℂ_[p] := (algebraMap _ _).comp (κ.toRingHom.comp (algebraMap Qb ℂ))
  obtain ⟨E, g, A, ι, j, a1, a2, a3, a4, a5⟩ := t κ F s e h (fun _ => rfl) m
  obtain ⟨E', g', A', ι', j', b1, b2, b3, b4, -⟩ := t' κ F s e h (fun _ => rfl) m
  obtain ⟨-, c1, c2, -⟩ := pk F g A E ι p a2 j _ a3
  obtain ⟨-, d1, d2, -⟩ := pk F g' A' E' ι' p b2 j' _ b3
  have fx : ∀ (S : Finset Qb) σ, (∀ y ∈ S.image fun x : Qb => κ x, s σ y = y) → Fix S σ.toRingEquiv := fun S σ o x a =>
    κ.injective ((h σ x).symm.trans (o _ (Finset.mem_image_of_mem _ a)))
  have n : ∀ {ρ : _ → M2 ℂ_[p]} (S : Finset Qb), HilbertEigenformVarieties.NoLineStableUnder ρ (fun σ => ∀ y ∈ S.image fun x : Qb => κ x, σ y = y) → HilbertEigenformVarieties.NoLineStableUnder (ρ ∘ s) (Fix S ·.toRingEquiv) := fun S o v a => by
    obtain ⟨σ, b, c⟩ := o v a
    obtain ⟨σ, rfl⟩ := s.surjective σ
    exact ⟨σ, fx S σ b, c⟩
  obtain ⟨S, hX⟩ := tl p e F g g' A A' E E' ι ι' j j' _ _ p2 a1 b1 a2 b2 a3 b3 (fun σ o => by
    obtain ⟨γ, g1, g2⟩ := exists_local_aut_inducing xa is κ (e := e) (fun _ => rfl) m su σ fun x y w l => (o x y w).trans_le l
    obtain ⟨τ, w⟩ := s.surjective (.ofRingEquiv (f := γ.toRingEquiv) fun y => g2 y y.2)
    have k : ∀ x : Qb, τ x = σ x := fun x => κ.injective (by rw [← h, w]; exact g1 x)
    rw [m_one c2 c1 k, m_one d2 d1 k]
    exact (lo _ fun y => w ▸ (spectralNorm_eq_of_equiv γ y).symm).symm)
    (fun σ => ⟨by rw [← cyclotomicCharacter_eq_of_compatible p κ.toRingHom σ.toRingEquiv (s σ).toRingEquiv fun y => (h σ y).symm]; exact (dt _).1, (dt _).2⟩)
    (fun S => ⟨n S (nl _).1, n S (nl _).2⟩) a4 b4 (a5 trivial)
  exact ⟨S.image fun x : Qb => κ x, s.surjective.forall.2 fun σ o => hX σ (fx S σ o)⟩
theorem localGlobalComparisonTwo_of_equalOnOpen (lc : EqualOnOpenOfEqualAtPlace) (ma : VarietyOfPlaneOverNumberField) (tr : TR) : LocalGlobalComparisonTwo := by
  intro p _ _ K _ _ r r' p2 od lt hK q q' lo pc ht
  have l : ∀ (g : Gp p) σ, (∀ y, σ y = g y) → r' σ = r σ := fun g σ o => lo σ fun y => o y ▸ (spectralNorm_eq_of_equiv g y).symm
  have pc' : Pc r' := by
    obtain ⟨R, _, _, P, W, a, I, h1, h2, h3, h4, h5⟩ := pc
    obtain ⟨⟨c, h6⟩, h7⟩ := h5 _ rfl
    refine ⟨R, _, _, P, W, a, I, h1, h2, h3, h4, ?_⟩
    rintro _ rfl
    exact ⟨⟨c, fun g σ b o => by beta_reduce; rw [l g σ o]; exact h6 g σ b o⟩, fun g σ b o => by beta_reduce; rw [l g σ o]; exact h7 g σ b o⟩
  have ht' : Ht r' := fun k => by
    obtain ⟨A, u, c, h⟩ := ht k
    exact ⟨A, u, c, fun g σ b o => by beta_reduce; rw [l g σ o]; exact h g σ b o⟩
  have t : ∀ ρ (T : Prop), Rq (K := K) ρ → Pc ρ → Ht ρ → Tq (fun σ => (ρ σ).map (algebraMap _ ℂ_[p])) T := fun ρ T a b c κ F _ s e hs he m => by
    obtain ⟨E, g, A, ι, j, a1, a2, a3, a4, a5⟩ := ma p K ρ κ F s e p2 od lt hK a b c hs he fun g o x y => o _ ((m x).1 y)
    exact ⟨E, g, A, ι, j, a1, a2, a3, a4, fun _ => a5⟩
  have d : ∀ ρ, Rq (K := K) ρ → ∀ σ, ((ρ σ).map (algebraMap _ ℂ_[p])).det = algebraMap ℚ_[p] _ (cyclotomicCharacter _ p σ.toRingEquiv : ℤ_[p]) := fun ρ a σ =>
    ((algebraMap _ ℂ_[p]).map_det (ρ σ)).symm.trans (by rw [a.2.2.1]; rfl)
  have n : ∀ ρ, Rq (K := K) ρ → ∀ c : Finset (PadicAlgCl p), HilbertEigenformVarieties.NoLineStableUnder (fun σ => (ρ σ).map (algebraMap _ ℂ_[p])) fun σ => ∀ y ∈ c, σ y = y := fun ρ a c =>
    tr _ _ _ (algebraMap _ ℂ_[p]) ρ ((algebraMap _ ℂ_[p]).mapMatrix.toMonoidHom.comp ρ) _ (fun _ _ => rfl) (fun σ τ b d y o => by rw [AlgEquiv.mul_apply, d y o, b y o]) (a.2.2.2 c)
      fun σ _ => (AddMonoidHom.map_trace (algebraMap _ ℂ_[p]) (ρ σ)).symm
  refine Exists.imp (fun c o σ a => Matrix.map_injective (algebraMap _ ℂ_[p]).injective (o σ a)) <| lc p K _ _ p2 (t r _ q pc ht) (t r' _ q' pc' ht') (fun σ => ⟨d r q σ, (d r' q' σ).trans (d r q σ).symm⟩) (fun c => ⟨n r q c, n r' q' c⟩) fun σ o => by rw [lo σ o]
theorem localGlobalComparisonTwo_of_parallelWeightTwoVariety (sy : SY1) (va : HilbertEigenformVarieties.ParallelWeightTwoVarietyOddDegree) (tl : HilbertEigenformVarieties.PlaneDeterminedByOnePlaceTwo) : LocalGlobalComparisonTwo := localGlobalComparisonTwo_of_equalOnOpen (equalOnOpenOfEqualAtPlace_of tl pk_holds₂ kf_holds xa_holds is_holds) (ma0_of_sy1_parallelWeightTwo sy va) tr_holds₂
end ProPGrothendieck.GrothendieckReductions.S
