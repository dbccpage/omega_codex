import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.TaylorWilesTransport

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

namespace PolarisedDeformation
namespace df2

theorem push_push {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {n : ℕ} (f : A →+* B)
    (g : B →+* C) (ρ : Rep n A) : push g (push f ρ) = push (g.comp f) ρ := by
  funext x; ext i j; simp [push, Matrix.GeneralLinearGroup.map_apply]

theorem one_inv {A : Type} [CommRing A] [IsLocalRing A] {a : ℕ} (β : GL (Fin a) A)
    (h : (residue A).mapMatrix β.val = 1) : (residue A).mapMatrix (β⁻¹).val = 1 := by
  have := congrArg (residue A).mapMatrix β.inv_mul
  rw [map_mul, h, mul_one, map_one] at this; exact this

end df2

theorem df2.frm_of (hS : D.Schur) (hW : D.TWb) : D.Frm := by
  intro a T h₀ ha hh
  obtain ⟨P₀, Γ, ι, hΓn, hΓs, hι⟩ := df2.exGam a T h₀ ha hh
  refine ⟨Γ, ?_⟩
  intro l _ E F L ρb q N Q R r C j X hRes hQ hU hC
  let M : T → Matrix (Fin a) (Fin a) C.R :=
    fun P => 1 + Matrix.of fun i i' => ((Γ P i i').map X).getD 0
  have hM : ∀ P, (residue C.R).mapMatrix (M P) = 1 := by
    intro P; rw [← df2.mapOne]; intro i i'
    simp only [M, add_sub_cancel_left, Matrix.of_apply]
    cases h : Γ P i i' with
    | none => simp
    | some k => simpa using hC.mem k
  have hirr : Irr (Gal L) ρb := fun V hV => hRes.irr V fun h hh v hv => hV h hh.1 v hv
  have f1 : ∀ (A : CompleteNoetherianLocalAlgebra E) (f' : C.R →ₐ[OE E] A.R) (i i' : Fin a),
      f' ((1 : Matrix (Fin a) (Fin a) C.R) i i') = (1 : Matrix (Fin a) (Fin a) A.R) i i' := by
    intro A f' i i'; simp only [Matrix.one_apply]; split_ifs <;> simp
  refine ⟨fun P => df2.mkU (M P) (hM P), fun P i i' => by simp [M, df2.mkU_val], ?_⟩
  unfold IsFrm
  refine ⟨((hW l a E F L T ρb q N Q R r hRes hQ).1 hU.1).2.1 C j 1 (push j r)
    (fun i i' => by simp) (fun g _ => by simp [cj]),
    fun P => (df2.mapOne _).2 (by rw [df2.mkU_val]; exact hM P), ?_⟩
  intro A σ γ' hσ hγ'
  have hγ'' : ∀ P, (residue A.R).mapMatrix (γ' P).val = 1 := fun P => (df2.mapOne _).1 (hγ' P)
  obtain ⟨f₀, ⟨β₀, hβ₀, hf₀⟩, hu₀⟩ := hU.2 A σ hσ
  have hβ₀' : (residue A.R).mapMatrix β₀.val = 1 := (df2.mapOne _).1 hβ₀
  obtain ⟨u, hu_def⟩ : ∃ u, u = (γ' P₀ * β₀⁻¹).val ⟨0, ha⟩ ⟨0, ha⟩ := ⟨_, rfl⟩
  have hu : residue A.R u = 1 := by
    have h1 : (residue A.R).mapMatrix (γ' P₀ * β₀⁻¹).val = 1 := by
      rw [Units.val_mul, map_mul, hγ'' P₀, df2.one_inv β₀ hβ₀', one_mul]
    have := congrFun (congrFun h1 ⟨0, ha⟩) ⟨0, ha⟩
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply_eq] at this
    rw [hu_def]; exact this
  have hsc : (residue A.R).mapMatrix (Matrix.scalar (Fin a) u) = 1 := by
    ext i i'; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, Matrix.one_apply]; split_ifs <;> simp [hu]
  obtain ⟨s, hsv⟩ : ∃ s : GL (Fin a) A.R, s.val = Matrix.scalar (Fin a) u :=
    ⟨df2.mkU _ hsc, df2.mkU_val _ _⟩
  have hsc' : ∀ x : GL (Fin a) A.R, s * x = x * s := fun x => Units.ext (by
    rw [Units.val_mul, Units.val_mul, hsv]
    exact (Matrix.scalar_commute u (fun _ => Commute.all _ _) _).eq)
  obtain ⟨β, hβ_def⟩ : ∃ β, β = s * β₀ := ⟨_, rfl⟩
  have hβ' : (residue A.R).mapMatrix β.val = 1 := by
    rw [hβ_def, Units.val_mul, map_mul, hsv, hsc, hβ₀', one_mul]
  have hcj : ∀ g, cj β σ g = cj β₀ σ g := by
    intro g; simp only [cj, hβ_def, mul_inv_rev]
    calc s * β₀ * σ g * (β₀⁻¹ * s⁻¹) = s * (β₀ * σ g * β₀⁻¹) * s⁻¹ := by group
      _ = (β₀ * σ g * β₀⁻¹) * s * s⁻¹ := by rw [hsc']
      _ = β₀ * σ g * β₀⁻¹ := by group
  let b : Fin h₀ → A.R := fun k => ((γ' (ι k).1 * β⁻¹).val - 1) (ι k).2.1 (ι k).2.2
  have hb : ∀ k, b k ∈ maximalIdeal A.R := fun k => (df2.mapOne _).2 (by
    rw [Units.val_mul, map_mul, hγ'', df2.one_inv β hβ', one_mul]) _ _
  have hoo : (γ' P₀ * β⁻¹).val ⟨0, ha⟩ ⟨0, ha⟩ = 1 := by
    have h1 : (γ' P₀ * β⁻¹).val * s.val = (γ' P₀ * β₀⁻¹).val := by
      rw [← Units.val_mul]; congr 1; rw [hβ_def, mul_inv_rev]; group
    have h2 := congrFun (congrFun h1 ⟨0, ha⟩) ⟨0, ha⟩
    rw [hsv, Matrix.scalar_apply, Matrix.mul_diagonal, ← hu_def] at h2
    have hu' : IsUnit u := (residue_ne_zero_iff_isUnit u).1 (by rw [hu]; exact one_ne_zero)
    exact hu'.mul_right_cancel (h2.trans (one_mul u).symm)
  have hfr : ∀ (f' : C.R →ₐ[OE E] A.R) (β' : GL (Fin a) A.R),
      (∀ k, f' (X k) = ((γ' (ι k).1 * β'⁻¹).val - 1) (ι k).2.1 (ι k).2.2) →
      (γ' P₀ * β'⁻¹).val ⟨0, ha⟩ ⟨0, ha⟩ = 1 → ∀ P,
      Matrix.GeneralLinearGroup.map (f' : C.R →+* A.R) (df2.mkU (M P) (hM P)) = γ' P * β'⁻¹ := by
    intro f' β' hk hoo' P
    refine Matrix.GeneralLinearGroup.ext fun i i' => ?_
    rw [Matrix.GeneralLinearGroup.map_apply, df2.mkU_val]
    simp only [M, Matrix.add_apply, Matrix.of_apply, map_add, RingHom.coe_coe, f1]
    cases h : Γ P i i' with
    | none =>
      obtain ⟨rfl, rfl, rfl⟩ := (hΓn P i i').1 h
      simp [hoo']
    | some k =>
      have := hΓs P i i' k h
      simp only [Option.map_some, Option.getD_some, hk k, this, Matrix.sub_apply]
      ring
  obtain ⟨f, ⟨hf1, hf2⟩, hfu⟩ := hC.up A (fun _ => f₀) b hb
  have hfj : ((f : C.R →+* A.R).comp (j : R.R →+* C.R)) = (f₀ : R.R →+* A.R) :=
    RingHom.ext fun x => AlgHom.ext_iff.1 (hf1 ()) x
  refine ⟨f, ⟨β, (df2.mapOne _).2 hβ', fun g hg => ?_, hfr f β hf2 hoo⟩, ?_⟩
  · rw [df2.push_push, hfj, hcj, hf₀ g hg]
  rintro f' ⟨β', hβ'1, hp', hfr'⟩
  have hf'j : f'.comp j = f₀ := hu₀ _ ⟨β', hβ'1,
    fun g hg => by rw [← hp' g hg, df2.push_push, AlgHom.comp_toRingHom]⟩
  have hcomm : ∀ g ∈ Gal L, (β₀⁻¹ * β').val * (σ g).val = (σ g).val * (β₀⁻¹ * β').val := by
    intro g hg
    have e1 : cj β' σ g = cj β₀ σ g := by
      rw [← hp' g hg, ← hf₀ g hg, df2.push_push, ← hf'j, AlgHom.comp_toRingHom]
    simp only [cj] at e1
    rw [← Units.val_mul, ← Units.val_mul]; congr 1
    calc β₀⁻¹ * β' * σ g = β₀⁻¹ * (β' * σ g * β'⁻¹) * β' := by group
      _ = β₀⁻¹ * (β₀ * σ g * β₀⁻¹) * β' := by rw [e1]
      _ = σ g * (β₀⁻¹ * β') := by group
  obtain ⟨c, hc⟩ := (hS l a E (Gal L) ρb A σ hRes.fd ha hirr hσ.lift).1 _ hcomm
  have hβ'v : β'.val = β₀.val * Matrix.scalar (Fin a) c := by
    rw [← hc, ← Units.val_mul, mul_inv_cancel_left]
  have hoo' : (γ' P₀ * β'⁻¹).val ⟨0, ha⟩ ⟨0, ha⟩ = 1 := by
    have := congrArg (fun g : GL (Fin a) A.R => (g : Matrix (Fin a) (Fin a) A.R) ⟨0, ha⟩ ⟨0, ha⟩)
      (hfr' P₀)
    simp only at this
    rw [Matrix.GeneralLinearGroup.map_apply, df2.mkU_val] at this
    simp only [M, Matrix.add_apply, Matrix.of_apply, (hΓn P₀ _ _).2 ⟨rfl, rfl, rfl⟩, Option.map_none,
      Option.getD_none, add_zero, Matrix.one_apply_eq, map_one] at this
    exact this.symm
  have huc : u = c := by
    have h1 : (γ' P₀ * β₀⁻¹).val = (γ' P₀ * β'⁻¹).val * Matrix.scalar (Fin a) c := by
      have : (β' * β₀⁻¹).val = Matrix.scalar (Fin a) c := by
        rw [Units.val_mul, hβ'v, ← (Matrix.scalar_commute c (fun _ => Commute.all _ _) β₀.val).eq,
          Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
      rw [← this, ← Units.val_mul]; congr 1; group
    rw [hu_def, h1, Matrix.scalar_apply, Matrix.mul_diagonal, hoo', one_mul]
  have hββ : β' = β := Units.ext (by
    rw [hβ'v, hβ_def, Units.val_mul, hsv, huc,
      ← (Matrix.scalar_commute c (fun _ => Commute.all _ _) β₀.val).eq])
  subst hββ
  refine hfu f' ⟨fun _ => hf'j, fun k => ?_⟩
  have := congrArg (fun g : GL (Fin a) A.R => (g : Matrix (Fin a) (Fin a) A.R) (ι k).2.1 (ι k).2.2)
    (hfr' (ι k).1)
  simp only at this
  rw [Matrix.GeneralLinearGroup.map_apply, df2.mkU_val] at this
  simp only [M, Matrix.add_apply, Matrix.of_apply, hι k, Option.map_some, Option.getD_some, map_add,
    RingHom.coe_coe, f1] at this
  simp only [b, Matrix.sub_apply]; rw [← this]; ring
theorem D.frm : D.Frm := df2.frm_of D.schur D.tWb
end PolarisedDeformation
