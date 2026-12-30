import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CompletionSplitting.CongruenceKernel
import Gln.ArtinConjecture.GaloisFields.Algebra.AdicCompletion.CoefficientRing
set_option autoImplicit false
open ArtinSoluble.P PadicHodge ArtinGalois.AinfAnnulus Module
open scoped TensorProduct

theorem ArtinGalois.PadicHodgeTateDualityStatements.splitC_holds : ArtinGalois.PadicHodgeTateDualityStatements.SplitC := by
  unfold ArtinGalois.PadicHodgeTateDualityStatements.SplitC
  intro q _
  unfold ArtinGalois.CircleBaseChangeModule.Split
  intro _ has
  obtain ⟨z, hz⟩ := ArtinGaloisProofs.qfacts.exists_isZeta (p := q)
  obtain ⟨Φ, hs, hk, hXΦ, hg⟩ := has.1 z hz
  have h : ArtinGaloisProofs.CircleQuotientSplitting.IsEquivariantCircleMap z Φ := ⟨hs, hk, hXΦ, hg⟩
  refine ⟨z, hz, ?_⟩
  intro n R _ _ _ hnt hn
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · refine ⟨PEmpty, fun _ => 0, fun _ _ i => i.elim, fun _ => ⟨0, fun i => i.elim⟩, ?_, fun _ i => i.elim,
      fun _ _ i => i.elim⟩
    intro m hm y
    have hm0 : m = 0 := Nat.le_zero.1 hm
    subst hm0
    exact ⟨fun _ => ⟨0, by rw [pow_zero, Ideal.one_eq_top]; trivial⟩, fun _ i => i.elim⟩
  · have hX : ArtinGalois.AinfAnnulus.PolynomialVariableImage q R ∣ (q : R) := (dvd_pow_self _ hn0.ne').trans hn
    refine ⟨ArtinGaloisProofs.CircleQuotientSplitting.Idx q R, ArtinGaloisProofs.CircleQuotientSplitting.LiftedCircleCoordinates hn hnt hX h, ArtinGaloisProofs.CircleQuotientSplitting.cl_add hn hnt hX h,
      ArtinGaloisProofs.CircleQuotientSplitting.cl_surj hn hnt hX h hn0, ?_, ArtinGaloisProofs.CircleQuotientSplitting.cl_X hn hnt hX h, ArtinGaloisProofs.CircleQuotientSplitting.cl_act hn hnt hX h⟩
    intro m hm y
    exact ⟨fun hy => ArtinGaloisProofs.CircleQuotientSplitting.cl_ker_mp hn hnt hX h hm hn0 y hy,
      fun ⟨r, hr⟩ i => ArtinGaloisProofs.CircleQuotientSplitting.cl_ker_mpr hn hnt hX h hm y r hr i⟩
