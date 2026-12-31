import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.SelmerVanishing.DualCocyclesFinite
set_option autoImplicit false
open scoped Matrix Classical Pointwise
noncomputable section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.BImp ArtinGalois.Sel
namespace ArtinGaloisProofs.AdjointSelmerVanishing
variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem dec_fix {X : Type} [AddCommGroup X] {F : Fld} (hF : FiniteDimensional ℚ F) {P : Ideal Zb} (hP : P.IsMaximal)
    (hpP : (p : Zb) ∉ P) {φ : G} (hfrob : DworkFamily.St.IsFrob F P φ⁻¹) (a : G → X →+ X) (ha1 : ∀ x, a 1 x = x)
    (hmul : ∀ g ∈ Gal F, ∀ h ∈ Gal F, ∀ x, a (g * h) x = a g (a h x)) (hac : C1S F (fun P => (p : Zb) ∈ P) a)
    {x : X} (hx : a φ x = x) : ∀ g ∈ loc F P, a g x = x := by
  obtain ⟨N, ⟨hNf, -, hNu⟩, hNfac⟩ := hac
  have triv : ∀ u ∈ Gal N ⊓ Gal F, ∀ x, a u x = x := fun u hu x => by
    have := hNfac 1 (one_mem _) u (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hu).2, (Subgroup.mem_inf.1 hu).1⟩)
    rw [one_mul] at this
    rw [this, ha1]
  exact ArtinGaloisProofs.AdjointCocycleLevel.loc_fix hF hP hfrob ha1 hmul N hNf triv
    (fun u hu x => triv u (Subgroup.mem_inf.2 ⟨hNu P hP hpP hu, (Subgroup.mem_inf.1 hu).2⟩) x) hx

theorem am_proj (E : Cf p) (δ : Qb) (r₀ : Rep p (OE E)) (m : ℕ) {φ : G} (hφ : φ δ = δ) {e : Mx E m}
    (he : IsProj (push (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ m})) r₀ φ) e) (t : IntegersModPrimePow₃ E m) :
    am E δ r₀ m φ (t • e) = t • e := by
  rw [am_smul]
  congr 1
  have := ArtinGaloisProofs.AdjointCocycleLevel.adjointAction_tensor_of_commute (M := IntegersModPrimePow₃ E m) hφ he.2.1 (1 : IntegersModPrimePow₃ E m)
  have e1 : tn e (1 : IntegersModPrimePow₃ E m) = e := by ext i j; simp [tn]
  rw [e1] at this
  exact this

theorem selmerDifferential_sub (hRQ : AuxiliaryPlaceReciprocity) (hPF : ProjFacts) {ι : Type} (E : Cf p) (δ s : Qb) (F : Fld) (r₀ : Rep p (OE E))
    (V : Finset (Ideal Zb)) (m : ℕ) (hm : 1 ≤ m) (fd : FiniteDimensional ℚ_[p] E) (hOm : Finite (IntegersModPrimePow₃ E m))
    (p7 : 7 ≤ p) (ok : Ok δ s F) (hl : IsLift δ s F r₀) (hu : UnrOff δ F (fun P => (p : Zb) ∈ P) r₀)
    (hV : ArtinGalois.Sel.Reps p F V) (Q : FrobeniusTameData ι) (n : ℕ) (hmn : m ≤ n) (hQ : Q.Ok p n F)
    (hφ : ∀ i, Q.φ i δ = δ ∧ Q.φ i s ≠ s) (d : Ideal Zb → ℕ)
    (w : ∀ P, Fin (d P) → G → Matrix (Fin p) (Fin p) (OE E))
    (hCB : ∀ P ∈ V, ∀ z, IsContinuousIntegralCocycle E δ r₀ (loc F P) z → IsCrystallineCocycle E r₀ F P z →
      cut (loc F P) z ∈ Submodule.span (OE E) (Set.range (w P)))
    (c : ℕ) (cc : ι → ℕ) (hcc : ∀ i, cc i ≤ c) (z₀ : ι → G → Matrix (Fin p) (Fin p) (OE E))
    (hz₀ : ∀ i, ∀ P ∈ V, IsContinuousIntegralCocycle E δ r₀ (loc F P) (z₀ i) ∧ IsCrystallineCocycle E r₀ F P (z₀ i))
    (zz : ι → G → Mx E m) (ee : ι → Mx E m)
    (hzz : ∀ i, Z1 (Gal F) (fun g => am E δ r₀ m g) (zz i) ∧
      C1S F (fun P => (p : Zb) ∈ P ∨ Same F P (Q.P i)) (zz i) ∧
      IsProj (push (Ideal.Quotient.mk _) r₀ (Q.φ i)) (ee i) ∧
      zz i (Q.τ i) = (p : IntegersModPrimePow₃ E m) ^ (cc i) • ee i ∧ ∀ P ∈ V, ∀ g ∈ loc F P, zz i g = red E m (z₀ i) g)
    (y : G → Mx E m →+ ZMod (p ^ m)) (hy : y ∈ TorsionDualSelmerCocycles p m F (fun g => am E δ r₀ m g) V (fun P => ReducedSpan E m (w P)))
    (i : ι) (e : Mx E m) (he : IsProj (push (Ideal.Quotient.mk _) r₀ (Q.φ i)) e) (x : IntegersModPrimePow₃ E m) :
    y (Q.φ i) (((p : IntegersModPrimePow₃ E m) ^ c * x) • e) = 0 := by
  have hp2 : p ≠ 2 := by omega
  have hF : FiniteDimensional ℚ F := ok.tr.1
  have hM := modAm E δ s F r₀ m hm fd hOm hp2 ok hl hu
  have ⟨_, _, _, _, ha1, hmul, hac⟩ := hM
  have := nontrivial_Om E m hm
  have hc : IsCompleteNoetherianLocal₅ p (IntegersModPrimePow₃ E m) := ArtinGaloisProofs.LiftingIteration.completeLocal_of_surjective (ArtinGaloisProofs.LiftOfSeedRepresentation.isComplete_integers_of_finiteDimensional fd) _ Ideal.Quotient.mk_surjective
  have hl' : IsLift δ s F (push (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ m})) r₀) :=
    ArtinGaloisProofs.LiftingIteration.lift_push hl _ Ideal.Quotient.mk_surjective
  have hfr := hQ.frob i
  have hφF : Q.φ i ∈ Gal F := by simpa using (Gal F).inv_mem hfr.1
  have hφk : Q.φ i ∈ Gal (kF δ F) := mem_gal_kF_of_apply_eq hφF (hφ i).1
  obtain ⟨e₀, -, -, huniq⟩ := (hPF p δ s F (IntegersModPrimePow₃ E m) _ p7 ok hc hl').1 (Q.φ i) hφk (hφ i).2
  have hee : ee i = e := (huniq _ (hzz i).2.2.1).trans (huniq _ he).symm
  let Q' : FrobeniusTameData Unit := ⟨fun _ => Q.P i, fun _ => Q.φ i, fun _ => Q.τ i⟩
  have hQ' : Q'.Ok p m F := ⟨fun _ => hQ.max i, fun _ _ _ => rfl, fun _ => hQ.frob i, fun _ => hQ.tame i,
    fun _ => (hQ.norm i).of_dvd (pow_dvd_pow p hmn)⟩
  let E' : AddSubgroup (Mx E m) := (Submodule.span (IntegersModPrimePow₃ E m) {(p : IntegersModPrimePow₃ E m) ^ c • e}).toAddSubgroup
  have hE' : ∀ x' ∈ E', ∃ t : IntegersModPrimePow₃ E m, x' = (t * (p : IntegersModPrimePow₃ E m) ^ c) • e := by
    intro x' hx'
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx'
    exact ⟨t, by rw [mul_smul]⟩
  refine hRQ p m F (Mx E m) (fun g => am E δ r₀ m g) V Q' E' y hM hV hQ' ?_ hy.1 hy.2.1 ?_ _ ?_
  · intro x' hx' g hg
    obtain ⟨t, rfl⟩ := hE' x' hx'
    exact dec_fix hF (hQ.max i).1 (hQ.max i).2 hfr (fun g => am E δ r₀ m g) ha1 hmul hac
      (am_proj E δ r₀ m (hφ i).1 he _) g hg
  · intro x' hx'
    obtain ⟨t, rfl⟩ := hE' x' hx'
    let k : IntegersModPrimePow₃ E m := t * (p : IntegersModPrimePow₃ E m) ^ (c - cc i)
    refine ⟨k • zz i, fun g hg h hh => ?_, ?_, ?_, fun P hP => ?_⟩
    · simp only [Pi.smul_apply, (hzz i).1 g hg h hh, smul_add, am_smul]
    · refine continuousUnramifiedOutside_mono (fun P hP => ?_) (continuousUnramifiedOutside_map (fun v => k • v) (hzz i).2.1)
      rcases hP with hP | hP
      · exact Or.inl hP
      · exact Or.inr ⟨(), same_symm hP⟩
    · show k • zz i (Q.τ i) = _
      rw [(hzz i).2.2.2.1, hee, smul_smul]
      congr 1
      simp only [k, mul_assoc, ← pow_add, Nat.sub_add_cancel (hcc i)]
    · have hmem : k • cut (loc F P) (red E m (z₀ i)) ∈ ReducedSpan E m (w P) := by
        refine Submodule.smul_mem _ k ?_
        rw [← red_cut]
        exact red_span E m (w P) (hCB P hP _ (hz₀ i P hP).1 (hz₀ i P hP).2)
      refine orth_congr m (fun g => am E δ r₀ m g) (loc F P) y (fun g hg => ?_) (hy.2.2.2 P hP _ hmem)
      simp only [Pi.smul_apply, cut, if_pos hg, (hzz i).2.2.2.2 P hP g hg]
  · exact (Submodule.mem_toAddSubgroup _).2 (by
      rw [mul_comm, mul_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))

end ArtinGaloisProofs.AdjointSelmerVanishing
