import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.FiniteOrder
set_option autoImplicit false
open NumberField IsDedekindDomain ArtinGalois.Fam ArtinGaloisProofs.GaloisActionFiniteOrder

theorem ArtinGalois.Fam.galStab_holds : ArtinGalois.Fam.GalStab := by
  unfold ArtinGalois.Fam.GalStab
  intro B D n cc γ hγ a ha hU u
  refine ⟨hU u, fun hu => ?_⟩
  obtain ⟨k, hk, hak⟩ := ad_finOrder D γ hγ a ha
  have hid : ((⇑(gA D a γ))^[2])^[k] u = u := by
    refine Units.ext (Matrix.ext fun i j => ?_)
    rw [gA_iterate_two_iterate_val_apply, ← Function.iterate_mul, mul_comm, Function.iterate_mul, hak, Function.iterate_id]
    rfl
  have mem : ∀ m : ℕ, ∀ x, x ∈ LevelSubgroup D n cc → (⇑(gA D a γ))^[m] x ∈ LevelSubgroup D n cc := by
    intro m
    induction m with
    | zero => exact fun x hx => hx
    | succ m ih =>
      intro x hx
      rw [Function.iterate_succ_apply']
      exact hU _ (ih x hx)
  rw [← Function.iterate_mul] at hid
  obtain ⟨m, hm⟩ : ∃ m, 2 * k = m + 1 := ⟨2 * k - 1, by omega⟩
  rw [hm, Function.iterate_succ_apply] at hid
  rw [← hid]
  exact mem m _ hu
