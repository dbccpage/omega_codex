import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.Twist

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical Topology Pointwise
noncomputable section
namespace ArtinGaloisProofs.F8B_tw
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal IsFrob)
open LocalCorrespondence (lf)
open ArtinGalois.Fam (Tw IsAlmostSphericalCuspForm Lies)

variable {K : Fld} [NumberField K] {η : Gal K →* ℂˣ} {n : ℕ} {φ φ' : RamanujanSelberg.G K n → ℂ}

theorem isOpen_ker_localIdeleCharacter (hη : IsOpen (η.ker : Set (Gal K))) (w : RamanujanSelberg.Pl K) :
    IsOpen {x : (w.adicCompletion K)ˣ | idv η w x = 1} := by
  obtain ⟨m, hm, hp⟩ := exists_ideleCharacterOfGalois_pow_eq_one hη
  have hfin : ({z : ℂ | z ^ m = 1} \ {1}).Finite :=
    (Set.Finite.subset (Polynomial.nthRoots m (1 : ℂ)).toFinset.finite_toSet fun z hz => by
      simpa [Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hm)] using hz.1)
  convert hfin.isClosed.isOpen_compl.preimage (continuous_coe_localIdeleCharacter hη w) using 1
  ext x
  constructor
  · intro h h'
    exact h'.2 (by simp [show idv η w x = 1 from h])
  · intro h
    by_contra h'
    refine h ⟨?_, fun e => h' (Units.ext e)⟩
    show (idv η w x : ℂ) ^ m = 1
    rw [← Units.val_pow_eq_pow_val]
    exact congrArg Units.val (hp _)

theorem continuous_localIdeleCharacter (hη : IsOpen (η.ker : Set (Gal K))) (w : RamanujanSelberg.Pl K) : Continuous (idv η w) :=
  Units.isEmbedding_val₀.continuous_iff.2 (continuous_coe_localIdeleCharacter hη w)

theorem isOpen_ker_localIdeleCharacter_artin (hη : IsOpen (η.ker : Set (Gal K))) {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) (w : RamanujanSelberg.Pl K) :
    IsOpen {u : (lf w).W | idv η w (a (lf w) u) = 1} := by
  obtain ⟨P, hm, ho⟩ := ex_lies w
  let pt : WeilDeligneTheory.Pt := ⟨K, inferInstance, w, P, hm, ho⟩
  obtain ⟨ι, hι⟩ := LocalCorrespondence.dw4.1 (lf w) pt (RingEquiv.refl _) ⟨fun _ => rfl, rfl⟩
  obtain ⟨res, h1, h2, -⟩ := LocalCorrespondence.Fin0.dw1 (lf w) pt _ ι hι
  let g : (lf w).W → Gal K := fun u => ⟨res u.1.1, (res u.1.1).2.2⟩
  have hg : Continuous g := (continuous_subtype_val.comp (h2.comp (continuous_fst.comp continuous_subtype_val))).subtype_mk _
  convert hη.preimage hg using 1
  ext u
  show idv η w (a (lf w) u) = 1 ↔ η (g u) = 1
  rw [localIdeleCharacter_artin hη ha w ι (fun x => hι.alg x) u (g u) fun z => h1 _ z]

theorem swap_inv {A B : LocalCorrespondence.Mat n} (Y : GL (Fin n) ℂ) (h : A * Y.val = Y.val * B) :
    B * (Y⁻¹).val = (Y⁻¹).val * A := by
  rw [Units.eq_inv_mul_iff_mul_eq, ← mul_assoc, ← h, Units.mul_inv_cancel_right]

theorem tw_loc (hη : IsOpen (η.ker : Set (Gal K))) (h : IsAlmostSphericalCuspForm φ) (h' : IsAlmostSphericalCuspForm φ') (t : Tw η φ φ')
    {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hr : LocalCorrespondence.IsLocalLanglandsData a ε r) (w : RamanujanSelberg.Pl K) (V : LocalCorrespondence.WD (lf w) n)
    (hV : ArtinGalois.Aut.HasFiniteLocalParameter r w φ V) : ∃ V', ArtinGalois.Aut.HasFiniteLocalParameter r w φ' V' ∧ V'.N = V.N ∧
      ∀ (i : Qb →+* (lf w).Kb) u (g : Gal K), RegularReciprocity.St.Over w i → RegularReciprocity.St.IsWeilGroupImage i u g → V'.ρ u = (η g : ℂ) • V.ρ u := by
  obtain ⟨σ, hσ, X, hX1, hX2⟩ := hV
  have hc : IsOpen {g : (lf w).G n | idv η w (GeneralLinearGroup.det g) = 1} :=
    (isOpen_ker_localIdeleCharacter hη w).preimage det_cont
  let σ' := twIrr σ (idv η w) hc
  obtain ⟨Y, hY1, hY2⟩ := hr.2.2.tw (lf w) n σ σ' (idv η w) (continuous_localIdeleCharacter hη w)
    ⟨LinearEquiv.refl ℂ σ.V, fun g y => rfl⟩
  obtain ⟨V', hN, hρ⟩ := tw_wd V ((idv η w).comp (a (lf w))) (isOpen_ker_localIdeleCharacter_artin hη hr.1 w)
  refine ⟨V', ⟨σ', (good_tw hη).loc h.2 (rel_of_tw hη t) h'.1.ne (MonoidHom.id _) (fun _ => rfl)
    (LinearEquiv.refl ℂ σ.V) (fun g y => ?_) hσ, X * Y⁻¹, ?_, fun u => ?_⟩, hN, fun i u g hi hu => ?_⟩
  · exact congrArg (fun z : ℂˣ => (z : ℂ) • σ.π g y) (ideleCharacterOfGalois_det_localEmbedding w g).symm
  · have e := swap_inv Y hY1
    rw [Units.val_mul, hN, ← mul_assoc, hX1, mul_assoc, e, mul_assoc]
  · have e := swap_inv Y (A := (r (lf w) n σ').ρ u) (B := (idv η w (a (lf w) u) : ℂ) • (r (lf w) n σ).ρ u)
      (by rw [hY2, mul_smul_comm])
    rw [Units.val_mul, hρ, MonoidHom.comp_apply, smul_mul_assoc, ← mul_assoc, hX2, mul_assoc, ← mul_smul_comm,
      ← smul_mul_assoc, e, mul_assoc]
  · rw [hρ, MonoidHom.comp_apply, localIdeleCharacter_artin hη hr.1 w i hi u g hu]

end ArtinGaloisProofs.F8B_tw
