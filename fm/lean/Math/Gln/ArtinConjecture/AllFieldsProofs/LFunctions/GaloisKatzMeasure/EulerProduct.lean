import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.EulerProductConvergence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open scoped Classical
open ArtinSoluble ArtinSoluble.Z

theorem ArtinAllFieldsProofs.Z.G.eulerFactorsAgreeAllPrimes_holds : ArtinAllFieldsProofs.Z.G.EulerFactorsAgreeAllPrimes := by
  unfold ArtinAllFieldsProofs.Z.G.EulerFactorsAgreeAllPrimes ArtinAllFieldsProofs.Z.G.EulerFactorsAgree
  intro p _ B π π' S χ' rec χ h
  have av := ArtinAllFieldsLemmas.PartialEulerProduct.isPadicAvatar_twist_of_trivial h.triv h.char h.twist
  obtain ⟨η, k, hη, iav⟩ := av.exists_hecke
  have cS : IsChar π'.G S χ' := h.twist.field.symm ▸ h.char
  rw [ArtinAllFieldsLemmas.PartialEulerProduct.image_pl_eq_levelOf π' S]
  have key : ∀ w, w ∉ ArtinAllFieldsProofs.Z.G.levelOf π'.K S → ∃ z : ℂ, π'.euler w = 1 - C z * X ∧
      ArtinAllFieldsProofs.Z.inv B.ι (ArtinAllFieldsProofs.Z.frob (ArtinAllFieldsProofs.Z.G.levelOf π'.K S) χ w) = z ∧
      ‖z‖ = ((ArtinAllFieldsProofs.Z.nrm π'.K w : ℝ)⁻¹) ^ π'.x := by
    intro w hw
    obtain ⟨v, rfl⟩ := ArtinSoluble.C.Zeta.place_surjective_of_field π'.K w
    have hv : v ∉ S := fun m => hw ⟨v, m, rfl⟩
    have ne := ArtinAllFieldsLemmas.PartialEulerProduct.char_ne h.modulus hv
    have u : η.Unr (ArtinSoluble.C.Zeta.pl π'.K v) := (iav.unr_iff ne).2 (cS.unr v hv)
    obtain ⟨φ, hφ⟩ := PartialLFunctionIdentity.exists_frob π' v
    obtain ⟨m, n⟩ := PadicHeckeCharacter.frob_recip hφ
    refine ⟨_, hη.euler_unr u n, ?_, ArtinAllFieldsLemmas.PartialEulerProduct.norm_loc hη n⟩
    obtain ⟨y, hy⟩ := ArtinAllFieldsLemmas.KatzNormEulerProduct.exists_unif (ArtinSoluble.C.Zeta.pl π'.K v)
    rw [ArtinAllFieldsLemmas.KatzNormEulerProduct.frob_eq χ hw hy, h.read,
      ArtinAllFieldsLemmas.PartialEulerProduct.pull_eq cS (h.isRec.2.2 _ hw y hy v φ hφ rfl), iav.frob ne u hφ n]
    exact ArtinAllFieldsLemmas.PartialEulerProduct.inv_ι _ _
  choose z he hf hn using key
  refine (eventually_gt_atTop (1 - π'.x)).comap Complex.re |>.mono fun s hs => ?_
  have M := ArtinAllFieldsLemmas.PartialEulerProduct.multipliable (ArtinAllFieldsProofs.Z.G.levelOf π'.K S) (fun w => z w.1 w.2)
    (fun w => (hn w.1 w.2).le) (s := s) (by linarith)
  unfold ArtinAllFieldsProofs.Z.PartialLFunction₂
  convert M.hasProd using 1
  · funext w
    rw [he w.1 w.2]
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
    rfl
  · exact tprod_congr fun w => by rw [hf w.1 w.2]
