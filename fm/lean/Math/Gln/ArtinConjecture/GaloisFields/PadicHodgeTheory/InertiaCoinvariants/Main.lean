import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.InertiaCoinvariants.MinorsVanish
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.InertiaCoinvariants.DimensionBound
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data Matrix Module ArtinGaloisProofs.ArtinianInertiaCoinvariants

theorem ArtinGalois.AutomorphyLiftingGlobalData.coinvariantsFreeOfSlopesAdditive_holds : ArtinGalois.AutomorphyLiftingGlobalData.CoinvariantsFreeOfSlopesAdditive := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.CoinvariantsFreeOfSlopesAdditive
  intro hB14 hSU hWD hSE
  intro p m r _ E A _ _ _ _ π H W _ hcrys hwt hr g row col hg
  obtain ⟨ℓ, b, σ, hcσ, hreal⟩ := hcrys
  have hσ := real_of b H W σ hreal
  obtain ⟨k, s, hs, hk, hrest⟩ := reduce π b H W σ hσ hcσ
  letI : Algebra k A := s.toAlgebra
  obtain ⟨ℓk, bk, σk, hσk, hck⟩ := hrest
  let ψ : A →ₐ[k] k :=
    { toFun := fun a => ⟨π a, hk a⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun a a' => Subtype.ext (map_mul π a a')
      map_zero' := Subtype.ext (map_zero π)
      map_add' := fun a a' => Subtype.ext (map_add π a a')
      commutes' := fun c => Subtype.ext (hs c) }
  set fib : LocalGaloisMatrixFunction p m := fun g => Matrix.GeneralLinearGroup.map (π : A →+* PadicAlgClosure p) (W g) with hfibdef
  have exists_place_above₆ : fibreRepresentation k ψ W = fib := by
    funext g
    ext i j
    rfl
  obtain ⟨hcf, hsl, hht⟩ := crystalline_slopes_weights_of_length hSU hWD hSE H k ℓk A ψ bk W σk hσk hck
  rw [exists_place_above₆] at hcf hsl hht
  obtain ⟨rf, hrf⟩ := hWD p m H H fib hcf.1 le_rfl hcf
  obtain ⟨sf, hsf⟩ := (hSU p m H fib).2.1 rf 0 hrf
  obtain ⟨rk, hrk⟩ := hWD p (m * ℓk) H H σk hck.1 le_rfl hck
  obtain ⟨sk, hsk⟩ := (hSU p (m * ℓk) H σk).2.1 rk 0 hrk
  have hsk' : sk = ℓk • sf := (hSU p _ H σk).2.2.1 _ _ hsk (hsl sf hsf)
  have hHTk : ∀ γ M, HasHodgeTateWeightMultiset H σk γ M → ∀ x ∈ M, x ≤ 0 := by
    intro γ M hM x hx
    obtain ⟨Mf, -, hMf⟩ := ((PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham m H fib ((PadicHodge.local_admissibility_laws p).cris_dR m H fib hcf)).2 γ
    have h2 := hht γ Mf hMf
    have e : M = ℓk • Mf := Multiset.ext' fun i => by rw [hM i, h2 i]
    rw [e] at hx
    exact hwt γ Mf hMf x (Multiset.mem_of_mem_nsmul hx)
  have h14k := hB14 p (m * ℓk) H σk hck hHTk ⟨sk, hsk⟩ sk hsk
  have h14f := hB14 p m H fib hcf hwt ⟨sf, hsf⟩ sf hsf
  have hU : UnrQuot H σk = ℓk * (m - r) := by
    rw [← h14k.2, hsk', Multiset.count_nsmul, h14f.2]
    congr 1
    omega
  have hub := unr_bound bk H W σk hσk
  have hWmul := W_mul k bk H W σk hσk hck
  have hN1 := fib_bound H (π : A →+* PadicAlgClosure p) W hWmul hr
  have hπu : ∀ a, (π : A →+* PadicAlgClosure p) a ≠ 0 → IsUnit a := fun a h => unit_of E (π : A →+* PadicAlgClosure p) h
  have h2 : finrank k A * (m - r) ≤ finrank k ((Fin m → A) ⧸ Submodule.span A (gens H W)) := by
    rw [finrank_eq_card_basis bk, Fintype.card_fin, ← hU]
    exact hub
  have : FiniteDimensional k A := Module.Finite.of_basis bk
  obtain ⟨P, hP⟩ := span_r (E := k) (π : A →+* PadicAlgClosure p) hπu (Submodule.span A (gens H W)) hN1 h2
  refine minors_zero _ P hP (fun t i => ((W (g t)).val - 1) i (col t)) (fun t => ?_) row
  apply Submodule.subset_span
  refine ⟨g t, (hg t).1, (hg t).2, Pi.single (col t) 1, ?_⟩
  ext i
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.sub_apply, Matrix.one_apply]
