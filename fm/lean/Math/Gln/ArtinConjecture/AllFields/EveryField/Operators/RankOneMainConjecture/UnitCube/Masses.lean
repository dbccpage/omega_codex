import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.RankOneMass
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.R1Cube
open _root_.ArtinAllFields.Cx Ch ArtinAllFields.EF.Op
open ArtinAllFields.Zeta (latOne mass)
open ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation.RankOneTheta (ms operatorMass_eq_mass_act act_zop_eq_coeff_one)
variable {p : ℕ} [Fact p.Prime] {K A R : Type} [Field K] [NumberField K] [CommRing A] [CommRing R] [Algebra ℤ_[p] A] [Algebra ℤ_[p] R]
  {X : Side p K} {S : Set (Pl K)} {ω : Kˣ →* A} {c : Ker 1 1 K A} {la : (Af K)ˣ → A}

theorem ms_zop_eq_latOne_indicator (h : EF.Op.IsZeta X S ω c la) (ℓ : A →+ R) : ms (MC.Th.stageThetaOperator X S S c la ℓ) = ℓ (X.zetaCo S (cong p K 1) (cong p K 1) stdTest c la
    (fun s (f : GA K 1 → A) => if s.length = 1 then ∑ᶠ x : GA K 1 ⧸ latOne p S, f x.out else 0) [default] fun a => if a ∈ latOne p S then 1 else 0) := by
  have k := (Pat.RankOne₂.isOrd (R := R) X le_rfl h.lev 1).toPair'
  have k' := (Pat.RankOne₂.isOrd (R := A) X le_rfl h.lev 1).toPair'
  have m (R : Type) [CommRing R] [Algebra ℤ_[p] R] : (fun a => if a ∈ latOne p S then 1 else 0) ∈ (X.one S (1 : (Af K)ˣ →* Rˣ)).sub [default] := by
    have := ArtinAllFields.Zeta.Lat.ind_mem (X := X) (R := R) (S := S) 1
    simp only [inv_one, one_mul] at this; exact this
  have ma (R : Type) [CommRing R] [Algebra ℤ_[p] R] (t g) (m : g ∈ (X.one S (1 : (Af K)ˣ →* Rˣ)).sub t) :
    (mass R X S).toAddMonoidHom (Ch.Sys.of _ t g) = if t.length = 1 then ∑ᶠ x : GA K 1 ⧸ latOne p S, g x.out else 0 := ArtinAllFields.Zeta.Lat.isCo_mass.desc_of m
  have e : ArtinAllFields.Zeta.RankOneChains.delta X S (1 : _ →* Rˣ) 1 = fun a => if a ∈ latOne p S then 1 else 0 := funext fun a => by simp [ArtinAllFields.Zeta.RankOneChains.delta]
  rw [operatorMass_eq_mass_act, act_zop_eq_coeff_one h le_rfl, ArtinAllFields.Zeta.RankOneChains.gen, e, ZetaCoefficients.coeff_eq, ZetaCoefficients.coeffGen_of (h := h.toZ') (k := k) (m := m R), ← ZetaCoefficients.map_zetaGen h.toZ' k' (m A) _ (ma A)]
  refine (ZetaCoefficients.map_coeffCo h.toZ' k (m R) ℓ _ (ma R)).trans ((ZetaCoefficients.zetaCo_congr h.toZ' id h.toZ' (ZetaCoefficients.tens_mem A k (m R)) (k'.mem (m A)).choose_spec (fun _ => contract ℓ) ℓ
    (fun s (f : GA K 1 → R) => if s.length = 1 then ∑ᶠ x : GA K 1 ⧸ latOne p S, f x.out else 0) _ fun _ _ x _ => ?_).trans
      (ZetaCoefficients.map_zetaGen h.toZ' k' (m A) (ℓ.comp (mass A X S).toAddMonoidHom) fun t g m => ?_).symm)
  · by_cases i : x ∈ latOne p S <;> simp [TensorProduct.smul_tmul', i]
  · obtain ⟨T, hT⟩ := ArtinAllFields.Zeta.Lat.finite (show g ∈ X.ps A S fun _ : Fin 1 => (1 : (Af K)ˣ →* Aˣ) from m)
    rw [AddMonoidHom.comp_apply, ma A t g m, apply_ite ℓ, map_zero]
    refine if_congr .rfl (ℓ.map_finsum (f := fun x : GA K 1 ⧸ ArtinAllFields.Zeta.lat p 1 S => g x.out) (T.finite_toSet.subset fun x k => by simpa using hT _ k)) rfl

end ArtinAllFields.EF.R1Cube
