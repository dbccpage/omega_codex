import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.LocalTateDuality.CocycleLifting
set_option autoImplicit false
open ArtinSoluble.P PadicHodge
namespace ArtinGaloisProofs.TateDualityFromEuler
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem count {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (S : Submodule K V) [FiniteDimensional K S] (P : V →ₗ[K] W) (A : Submodule K W) (hA : A ≤ S.map P)
    (B : Submodule K V) (hB : B ≤ S) (hBP : B ≤ LinearMap.ker P) :
    Module.finrank K A + Module.finrank K B ≤ Module.finrank K S := by
  have a3 := LinearMap.finrank_range_add_finrank_ker (P.domRestrict S)
  rw [LinearMap.range_domRestrict] at a3
  have a1 := Submodule.finrank_mono hA
  have hle : B.comap S.subtype ≤ LinearMap.ker (P.domRestrict S) := fun x hx => hBP hx
  have a2 := Submodule.finrank_mono hle
  rw [(Submodule.comapSubtypeEquivOfLe hB).finrank_eq] at a2
  omega

theorem tateDualityNondegenerate_of (hE : @ArtinGalois.IwasawaControlTateDuality.TateEuler p _) : @ArtinGalois.IwasawaControlTateDuality.TateDualityNondegenerate p _ := by
  intro H U _ _ _ ρ hO hR c hc cupProductCompat
  by_contra hn
  rcases Nat.eq_zero_or_pos (Module.finrank (Qp p) U) with h0 | hd
  · have : Subsingleton U := Module.finrank_zero_iff.1 h0
    exact hn ⟨0, fun g _ => Subsingleton.elim _ _⟩
  have rE := ArtinGaloisProofs.TateDualityInput.isRep_dual (isRep_ext hR hc)
  have rU := ArtinGaloisProofs.TateDualityInput.isRep_dual hR
  have rT := ArtinGaloisProofs.TateDualityInput.isRep_dual (isRep_one (p := p) H)
  have dE : Module.finrank (Qp p) (Module.Dual (Qp p) (U × Qp p)) = Module.finrank (Qp p) U + 1 := by
    rw [Subspace.dual_finrank_eq, Module.finrank_prod, Module.finrank_self]
  have dU : Module.finrank (Qp p) (Module.Dual (Qp p) U) = Module.finrank (Qp p) U := Subspace.dual_finrank_eq
  have dT : Module.finrank (Qp p) (Module.Dual (Qp p) (Qp p)) = 1 := by
    rw [Subspace.dual_finrank_eq, Module.finrank_self]
  obtain ⟨fE, eE⟩ := finrank_restrictedCocycles_euler hE hO rE (by omega)
  obtain ⟨fU, eU⟩ := finrank_restrictedCocycles_euler hE hO rU (by omega)
  obtain ⟨fT, eT⟩ := finrank_restrictedCocycles_euler hE hO rT (by omega)
  rw [finrank_invariants_doubleTateDual, dE] at eE
  rw [finrank_invariants_doubleTateDual, dU] at eU
  rw [finrank_invariants_doubleTateDual, finrank_invariants_trivial, dT] at eT
  have hi := inv_ext_le hn
  let S := RestrictedCocycles H (ArtinGalois.TateSenFontaineInputs.tateDualRep (ext ρ c))
  let T := RestrictedCocycles H (ArtinGalois.TateSenFontaineInputs.tateDualRep (fun _ : Γ p => (1 : Module.End (Qp p) (Qp p))))
  have hQ : RestrictedCocycles H (ArtinGalois.TateSenFontaineInputs.tateDualRep ρ) ≤ S.map (LinearMap.compLeft (LinearMap.inl (Qp p) U (Qp p)).dualMap H) :=
    lift hR hc cupProductCompat
  let Jm := LinearMap.compLeft (LinearMap.snd (Qp p) U (Qp p)).dualMap H
  have Jinj : Function.Injective Jm := by
    intro t1 t2 h
    funext g
    exact LinearMap.dualMap_injective_of_surjective LinearMap.snd_surjective (congrFun h g)
  have hB : T.map Jm ≤ S := restrictedCocycles_map_le _ (fun g _ t => snd_equiv ρ c g t)
  have hBP : T.map Jm ≤ LinearMap.ker (LinearMap.compLeft (LinearMap.inl (Qp p) U (Qp p)).dualMap H) := by
    rintro _ ⟨t, _, rfl⟩
    rw [LinearMap.mem_ker]
    funext g
    refine LinearMap.ext fun u => ?_
    show t g ((LinearMap.snd (Qp p) U (Qp p)) ((LinearMap.inl (Qp p) U (Qp p)) u)) = 0
    simp
  have : FiniteDimensional (Qp p) S := fE
  have a := count S _ _ hQ _ hB hBP
  rw [(Submodule.equivMapOfInjective Jm Jinj T).symm.finrank_eq] at a
  have eS : Module.finrank (Qp p) S = H.index * (Module.finrank (Qp p) U + 1) +
      Module.finrank (Qp p) (ArtinGalois.TateSenFontaineInputs.galoisInvariantsSpan₂ H (ext ρ c)) + (Module.finrank (Qp p) U + 1) := eE
  have eT' : Module.finrank (Qp p) T = H.index * 1 + 1 + 1 := eT
  rw [Nat.mul_add_one] at eS
  rw [mul_one] at eT'
  generalize H.index * Module.finrank (Qp p) U = m at eS eU
  omega

theorem tateDualityNondegenerateAllPrimes_of_euler : ArtinGalois.PadicHodgeTateDualityStatements.TateEulerC → ArtinGalois.PadicHodgeTateDualityStatements.TateDualityNondegenerateAllPrimes := by
  unfold ArtinGalois.PadicHodgeTateDualityStatements.TateEulerC ArtinGalois.PadicHodgeTateDualityStatements.TateDualityNondegenerateAllPrimes
  intro hE q _
  exact tateDualityNondegenerate_of (hE q)

end
end ArtinGaloisProofs.TateDualityFromEuler
