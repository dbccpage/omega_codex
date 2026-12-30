import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.FreeProPActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.SenOperator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.Main

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions
theorem exists_frame_with_inertia_section (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (r : ℕ) (hr : 2 ≤ r) : ∃ X : Fr p, Fintype.card X.I = r ∧ (∃ i, IsFibreMap X i) ∧ ∃ (s : (⊤ : Subgroup (padicInertiaSubgroup p)) →* X.E) (Θ : _), IsInertiaSectionWithSenOperators₂ s Θ := by
  obtain ⟨K, Ω, Q, _, _, _, _, _, L, -, C, -, _, _, _, _, a, h, -, -, cv, fe, h1, h2, h3, -⟩ := ProSigmaFreeGroups.freeQuotientExamplesNumberField_holds {p} r hr
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨⟨_, _, pr⟩, -⟩ := ProSigmaSurfaceGroups.res_main K Ω L C cv {p} Q h h1 h2 h3
  have := Fin.nontrivial_iff_two_le.2 hr
  have : TotallyDisconnectedSpace ℤ_[p]ˣ := ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn Units.val_injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  have u : ∀ k : ℕ, IsUnit ((1 + p * k : ℕ) : ℤ_[p]) := fun k => PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (by simp))
  obtain ⟨Θ, t1, t2⟩ := se_holds₂ p ⊤ hp isOpen_univ
  let s : (⊤ : Subgroup (padicInertiaSubgroup p)) →* Q × ℤ_[p]ˣ := (MonoidHom.inr _ _).comp ((inertiaCyclotomicChar p).comp (Subgroup.subtype _))
  have cc : Continuous (padicCyclotomicChar : padicAbsGaloisGroup p → ℤ_[p]ˣ) := Units.continuous_iff.2 ⟨padicCyclotomicChar_cont, by simp only [← map_inv]; exact padicCyclotomicChar_cont.comp continuous_inv⟩
  have cs : Continuous s := continuous_const.prodMk ((cc.comp continuous_subtype_val).comp continuous_subtype_val)
  refine ⟨{ Q := Q, E := Q × ℤ_[p]ˣ, J := Q, I := Fin r, z := a, j := .inl _ _, κ := MulAut.conj.comp (.fst _ _), G := (MonoidHom.snd _ _).ker, χ := .snd _ _, odd := hp
            pro := fun N a b => ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (have := N.quotient_finite_of_isOpen a; Subgroup.index_ne_zero_of_finite) (pr ⟨⟨N, a⟩, b⟩ _)⟩
            fr := fun G _ _ g => fe.2 G fun q u v => let ⟨_, e⟩ := g.exists_card_eq; (Nat.prime_dvd_prime_iff_eq u Fact.out).1 (u.dvd_of_dvd_pow (e ▸ v))
            con := ⟨continuous_id.prodMk continuous_const, continuous_snd, show Continuous fun x : (Q × ℤ_[p]ˣ) × Q => x.1.1 * x.2 * x.1.1⁻¹ by fun_prop⟩
            inn := ⟨⟨by rintro _ ⟨q, rfl⟩ e; exact ⟨e.1 * q * e.1⁻¹, Prod.ext rfl (by simp)⟩⟩, by rintro _ ⟨q, rfl⟩; rfl⟩
            geo := ⟨inferInstance, isClosed_singleton.preimage continuous_snd, le_rfl, .of_injective (fun n : ℕ => ⟨(u n).unit, (1, _), rfl⟩) fun n m e =>
              Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos (add_left_cancel (Nat.cast_injective (R := ℤ_[p]) (congrArg (·.1.1) e)))⟩
            sm := fun e l _ q => by simp }, Fintype.card_fin r, ⟨.id _, continuous_id, fun q => ⟨q, rfl⟩, fun e q => ⟨Prod.ext rfl (by simp), rfl⟩⟩,
    s, fun ι _ _ ρ => Θ ι (ρ.comp s), isOpen_univ, cs, fun _ => rfl, ⟨fun ρ h => t1.1 _ fun e => h _, fun ι κ _ _ _ _ ρ ρ' c c' => ?_⟩, fun ι _ _ ρ c => ((t2 ι _ (c.comp cs)).1 _).2 rfl⟩
  have := t1.2 ι κ (ρ.comp s) (ρ'.comp s) (c.comp cs) (c'.comp cs)
  exact ⟨fun A h => this.1 A ((cs.tendsto' 1 1 (map_one s)).eventually h), fun r h => this.2 _ fun e => h _⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K
