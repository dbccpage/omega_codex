import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.SmithTheory.LevelDecomposition
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SmithTheoryCounting
open CategoryTheory Limits Opposite Simplicial

variable {κ : Type} [Field κ]

theorem decomp_fix {p : ℕ} [Fact p.Prime] [CharP κ p] {X : ArtinAllFields.Tr.Space κˣ} (g : Aut X) (hg : g ^ p = 1) :
    Decomp p ((ArtinAllFields.Tr.linearize (Units.coeHom κ)).obj X) ((ArtinAllFields.Tr.linearize (Units.coeHom κ)).map g.hom)
      ((chainsP κ).obj (ArtinAllFields.Tr.fix g)) ((chainsP κ).map (ArtinAllFields.Tr.fixι g)) := by
  classical
  have hpowE : ∀ m : ℕ, End.of ((ArtinAllFields.Tr.linearize (Units.coeHom κ)).map g.hom) ^ m =
      (ArtinAllFields.Tr.linearize (Units.coeHom κ)).map (g ^ m).hom := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, pow_zero]
      exact ((ArtinAllFields.Tr.linearize (Units.coeHom κ)).map_id X).symm
    | succ m ih =>
      rw [pow_succ, pow_succ, ih, End.mul_def]
      exact ((ArtinAllFields.Tr.linearize (Units.coeHom κ)).map_comp g.hom (g ^ m).hom).symm
  have hiter : ∀ (n : ℕ) (m : ℕ) (x : X.V.obj (op ⦋n⦌)),
      (g ^ m).hom.hom.app (op ⦋n⦌) x = (fun y => g.hom.hom.app (op ⦋n⦌) y)^[m] x := by
    intro n m
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [pow_succ, Aut.Aut_mul_def, Function.iterate_succ_apply]
      exact ih _
  have key : ∀ n : ℕ, _ := fun n =>
    tw_decomp (κ := κ) (p := p) (S := X.V.obj (op ⦋n⦌)) (T := (ArtinAllFields.Tr.fix g).V.obj (op ⦋n⦌))
      (fun y => g.hom.hom.app (op ⦋n⦌) y) (fun a y => ArtinAllFields.Tr.hom_smul g.hom a y)
      (by
        funext x
        have h := hiter n p x
        rw [hg] at h
        exact h.symm)
      (fun t => t.1) (fun _ _ => rfl) Subtype.val_injective
      (fun s => ⟨fun h => ⟨⟨s, h⟩, rfl⟩, fun ⟨t, ht⟩ => ht ▸ t.2⟩)
  have hS : ∀ n : ℕ, (((K κ).map (sig ((ArtinAllFields.Tr.linearize (Units.coeHom κ)).map g.hom))).f n).hom =
      (LinearMap.id - ArtinAllFields.Tr.TwistedCoefficientModule.map (Units.coeHom κ) (fun y => g.hom.hom.app (op ⦋n⦌) y)
        (fun a y => ArtinAllFields.Tr.hom_smul g.hom a y) : TwP κ (X.V.obj (op ⦋n⦌)) →ₗ[κ] TwP κ (X.V.obj (op ⦋n⦌))) := by
    intro n
    rw [AlgebraicTopology.alternatingFaceMapComplex_map_f]
    simp only [sig, NatTrans.app_sub, ModuleCat.hom_sub, NatTrans.id_app]
    rfl
  have hPow : ∀ (n i : ℕ), (((End.of ((ArtinAllFields.Tr.linearize (Units.coeHom κ)).map g.hom) ^ i : End _)).app (op ⦋n⦌)).hom =
      (ArtinAllFields.Tr.TwistedCoefficientModule.map (Units.coeHom κ) (fun y => g.hom.hom.app (op ⦋n⦌) y)
        (fun a y => ArtinAllFields.Tr.hom_smul g.hom a y) : TwP κ (X.V.obj (op ⦋n⦌)) →ₗ[κ] TwP κ (X.V.obj (op ⦋n⦌))) ^ i := by
    intro n i
    induction i with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ i ih =>
      rw [pow_succ, pow_succ, End.mul_def, NatTrans.comp_app, ModuleCat.hom_comp, ih, Module.End.mul_eq_comp]
      rfl
  have hT : ∀ n : ℕ, (((K κ).map (tau p ((ArtinAllFields.Tr.linearize (Units.coeHom κ)).map g.hom))).f n).hom =
      ∑ i ∈ Finset.range p, (ArtinAllFields.Tr.TwistedCoefficientModule.map (Units.coeHom κ) (fun y => g.hom.hom.app (op ⦋n⦌) y)
        (fun a y => ArtinAllFields.Tr.hom_smul g.hom a y) : TwP κ (X.V.obj (op ⦋n⦌)) →ₗ[κ] TwP κ (X.V.obj (op ⦋n⦌))) ^ i := by
    intro n
    rw [AlgebraicTopology.alternatingFaceMapComplex_map_f]
    simp only [tau, NatTrans.app_sum, ModuleCat.hom_sum]
    exact Finset.sum_congr rfl fun i _ => hPow n i
  have hI : ∀ n : ℕ, (((chainsP κ).map (ArtinAllFields.Tr.fixι g)).f n).hom =
      ArtinAllFields.Tr.TwistedCoefficientModule.map (Units.coeHom κ) (fun t : (ArtinAllFields.Tr.fix g).V.obj (op ⦋n⦌) => t.1) (fun _ _ => rfl) := fun n => rfl
  refine
    { pow := ?_
      mono := fun n => (key n).1
      fixed := ?_
      ker_sig := fun n x hx => by
        rw [hS n] at hx
        obtain ⟨y, z, h⟩ := (key n).2.2.2.1 x hx
        exact ⟨y, z, by rw [hT n]; exact h⟩
      ker_tau := fun n x hx => by
        rw [hT n] at hx
        obtain ⟨y, z, h⟩ := (key n).2.2.2.2 x hx
        exact ⟨y, z, by rw [hS n]; exact h⟩
      sig_inf := fun n y z h => by
        rw [hS n] at h
        exact (key n).2.1 y z h
      tau_inf := fun n y z h => by
        rw [hT n] at h
        exact (key n).2.2.1 y z h }
  · rw [hpowE, hg]
    exact (ArtinAllFields.Tr.linearize (Units.coeHom κ)).map_id X
  · refine HomologicalComplex.hom_ext _ _ fun n => ?_
    refine ModuleCat.hom_ext (ArtinAllFields.Tr.TwistedCoefficientModule.hom_ext (Units.coeHom κ) fun t => ?_)
    show ArtinAllFields.Tr.TwistedCoefficientModule.map (Units.coeHom κ) (fun y => g.hom.hom.app (op ⦋n⦌) y) (fun a y => ArtinAllFields.Tr.hom_smul g.hom a y)
      (ArtinAllFields.Tr.TwistedCoefficientModule.map (Units.coeHom κ) (fun t : (ArtinAllFields.Tr.fix g).V.obj (op ⦋n⦌) => t.1) (fun _ _ => rfl)
        (ArtinAllFields.Tr.TwistedCoefficientModule.of (Units.coeHom κ) t)) =
      ArtinAllFields.Tr.TwistedCoefficientModule.map (Units.coeHom κ) (fun t : (ArtinAllFields.Tr.fix g).V.obj (op ⦋n⦌) => t.1) (fun _ _ => rfl)
        (ArtinAllFields.Tr.TwistedCoefficientModule.of (Units.coeHom κ) t)
    have e1 := ArtinAllFields.Tr.TwistedCoefficientModule.map_of (Units.coeHom κ) (fun t : (ArtinAllFields.Tr.fix g).V.obj (op ⦋n⦌) => t.1) (fun _ _ => rfl) t
    have e2 := ArtinAllFields.Tr.TwistedCoefficientModule.map_of (Units.coeHom κ) (fun y => g.hom.hom.app (op ⦋n⦌) y)
      (fun a y => ArtinAllFields.Tr.hom_smul g.hom a y) t.1
    exact (congrArg (ArtinAllFields.Tr.TwistedCoefficientModule.map (Units.coeHom κ) (fun y => g.hom.hom.app (op ⦋n⦌) y)
      (fun a y => ArtinAllFields.Tr.hom_smul g.hom a y)) e1).trans
        (e2.trans ((congrArg (ArtinAllFields.Tr.TwistedCoefficientModule.of (Units.coeHom κ)) t.2).trans e1.symm))

end ArtinAllFieldsProofs.SmithTheoryCounting
