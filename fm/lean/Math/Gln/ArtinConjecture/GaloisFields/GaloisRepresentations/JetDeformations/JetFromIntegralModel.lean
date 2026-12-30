import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.JetDeformations.FiniteQuotient
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.BImp Filter IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.JetCocycleConstruction

variable {p : ℕ} [Fact p.Prime] {E : Cf p}

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
theorem core (δ s : Qb) (F : Fld) (r₀ : AutomorphyLiftingStatement.Rep p (OE E)) (ι : Type) [Finite ι] (Q : ℕ → FrobeniusTameData ι) (i : ι)
    (V : Finset (Ideal Zb)) (ρ : (ℕ → G) → GL (Fin p) (DualNumber E))
    (hok : Ok δ s F) (hF : FiniteDimensional ℚ F) (hE : FiniteDimensional ℚ_[p] E)
    (hlift : ArtinGalois.Lift.IsLift δ s F r₀) (hunr : UnrOff δ F (fun P => (p : Zb) ∈ P) r₀) (hV : PlP p F V)
    (hVk : ∀ P ∈ V, AutomorphyLiftingStatement.loc F P ≤ Gal (kF δ F)) (hQ : ∀ n, (Q n).Ok p n F)
    (A₀ : CompleteNoetherianLocalAlgebra E) (f : A₀.R →+* DualNumber E) (ρ₀ : (ℕ → G) → GL (Fin p) A₀.R)
    (hfo : ∀ o : OE E, f (algebraMap (OE E) A₀.R o) = algebraMap E (DualNumber E) (toE E o))
    (hL : LimLift p δ s F Q ρ₀) (hρ : ∀ g ∈ EventuallyGaloisSequences F, ρ g = Matrix.GeneralLinearGroup.map f (ρ₀ g))
    (hτ : ∀ j, ∃ e₀, IsProj (ρ₀ fun n => (Q n).φ j) e₀ ∧
      (ρ fun n => (Q n).τ j).val = 1 + ((if j = i then 1 + DualNumber.eps else 1 : DualNumber E) - 1) • e₀.map f)
    (hred : ∀ g ∈ EventuallyGaloisSequences F, ∀ j : ℕ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ a b, ∃ o : OE E,
      o - (r₀ (g n)).val a b ∈ Ideal.span {(p : OE E) ^ j} ∧
      (ρ g).val a b - algebraMap E (DualNumber E) ⟨o, o.2.1⟩ ∈ IsLocalRing.maximalIdeal (DualNumber E))
    (hcrys : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → CrysAAt E (DualNumber E) F P fun g => ρ fun _ => g) :
    ∃ (c : ℕ) (z₀ : G → Matrix (Fin p) (Fin p) (OE E)),
      (∀ P ∈ V, ArtinGalois.Sel.IsContinuousIntegralCocycle E δ r₀ (AutomorphyLiftingStatement.loc F P) z₀ ∧ ArtinGalois.Sel.IsCrystallineCocycle E r₀ F P z₀) ∧
      ∀ m, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∃ z e, Z1 (Gal F) (fun g => ArtinGalois.Sel.am E δ r₀ m g) z ∧
        C1S F (fun P => (p : Zb) ∈ P ∨ Same F P ((Q n).P i)) z ∧
        IsProj (push (Ideal.Quotient.mk _) r₀ ((Q n).φ i)) e ∧
        z ((Q n).τ i) = (p : ArtinGalois.Sel.IntegersModPrimePow₃ E m) ^ c • e ∧ ∀ P ∈ V, ∀ g ∈ AutomorphyLiftingStatement.loc F P, z g = ArtinGalois.Sel.red E m z₀ g := by
  obtain ⟨c, ψ, hψ⟩ := psi_ex A₀ f hfo
  have hpE : ((p : E) ^ c) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hent : ∀ g ∈ EventuallyGaloisSequences F, ∀ a b, dmap (toE E) ((Matrix.GeneralLinearGroup.map ψ (ρ₀ g)).val a b) =
      scale₃ ((p : E) ^ c) ((ρ g).val a b) :=
    fun g hg a b => by rw [hρ g hg]; exact hψ _
  have hK1 : ∀ g ∈ EventuallyGaloisSequences F, ∀ j, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ a b,
      ((Matrix.GeneralLinearGroup.map ψ (ρ₀ g)).val a b).fst - (r₀ (g n)).val a b ∈ Ideal.span {(p : OE E) ^ j} :=
    fun g hg j => (hred g hg j).mono fun n hn a b => by
      obtain ⟨o, h1, h2⟩ := hn a b
      rw [fst_psi h2 (hent g hg a b)]
      exact h1
  have hconst : ∀ g ∈ Gal F, (fun _ : ℕ => g) ∈ EventuallyGaloisSequences F := fun g hg => Filter.Eventually.of_forall fun _ => hg
  let Wc : G → GL (Fin p) (DualNumber (OE E)) := fun g => Matrix.GeneralLinearGroup.map ψ (ρ₀ fun _ => g)
  have hK2 : ∀ g ∈ Gal F, mf (Wc g).val = (r₀ g).val := fun g hg => Matrix.ext fun a b => by
    refine sub_eq_zero.1 (ArtinGaloisProofs.PolarizedExtensionReduction.haus_O fun j => ?_)
    obtain ⟨n, hn⟩ := (hK1 _ (hconst g hg) j).exists
    exact hn a b
  have hchi : ∀ g : G, ultralimitQuadraticCharacter δ (fun _ => g) = chi δ g := fun g => by
    obtain ⟨n, hn⟩ := (ArtinGaloisProofs.UltralimitLink.eventually_ultralimitChi_eq_chi δ (fun _ : ℕ => g)).exists
    exact hn
  have hWc : IsTwistedGroupHom (chi δ) (Gal F) Wc := fun a ha b hb => by
    show Matrix.GeneralLinearGroup.map ψ (ρ₀ ((fun _ => a) * (fun _ => b))) = _
    rw [hL.hom _ (hconst a ha) _ (hconst b hb), hchi, map_mul, ArtinGaloisProofs.UltralimitLink.map_th]
  let z₀ : G → Matrix (Fin p) (Fin p) (OE E) := fun g => ms (Wc g).val * (r₀ g)⁻¹.val
  have hz0 : Z1 (Gal F) (fun g => adM δ r₀ g) z₀ := z1_of δ (Gal F) Wc r₀ hWc hK2
  have hτU : ∀ j, (fun n => (Q n).τ j) ∈ EventuallyGaloisSequences F := fun j => Filter.Eventually.of_forall fun n => ((hQ n).tame j).1.2
  have hφU : ∀ j, (fun n => (Q n).φ j) ∈ EventuallyGaloisSequences F := fun j => Filter.Eventually.of_forall fun n => by
    simpa using inv_mem ((hQ n).frob j).1
  have hΨτ : ∀ j, j ≠ i → Matrix.GeneralLinearGroup.map ψ (ρ₀ fun n => (Q n).τ j) = 1 := fun j hj => by
    obtain ⟨e₀, -, he⟩ := hτ j
    rw [if_neg hj, sub_self, zero_smul, add_zero] at he
    refine Units.ext (Matrix.ext fun a b => dualNumberMap_injective (toE E) integersToField_injective₃ ?_)
    rw [hent _ (hτU j) a b, he]
    by_cases hab : a = b <;> ext <;> simp [Matrix.one_apply, hab]
  obtain ⟨e₀, he₀, heτ⟩ := hτ i
  rw [if_pos rfl, add_sub_cancel_left] at heτ
  let F0 : A₀.R →+* OE E := (TrivSqZeroExt.fstHom (OE E) (OE E) (OE E)).toRingHom.comp ψ
  have hF0 : ∀ a, toE E (F0 a) = (f a).fst := fun a => psi_fst hψ a
  have hF0s : Function.Surjective F0 := fun o => ⟨algebraMap (OE E) A₀.R o, integersToField_injective₃ (by
    rw [hF0, hfo]; simp [TrivSqZeroExt.algebraMap_eq_inl])⟩
  have hρτ : ∀ a b, f ((ρ₀ fun n => (Q n).τ i).val a b) =
      ((1 : Matrix (Fin p) (Fin p) (DualNumber E)) + (DualNumber.eps : DualNumber E) • e₀.map f) a b := fun a b => by
    rw [← heτ, hρ _ (hτU i)]; rfl
  have hτf : mf (Matrix.GeneralLinearGroup.map ψ (ρ₀ fun n => (Q n).τ i)).val = 1 := Matrix.ext fun a b => integersToField_injective₃ (by
    show toE E ((ψ ((ρ₀ fun n => (Q n).τ i).val a b)).fst) = toE E ((1 : Matrix (Fin p) (Fin p) (OE E)) a b)
    rw [psi_fst hψ, hρτ, one_eps_fst]
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab])
  have hτs : ms (Matrix.GeneralLinearGroup.map ψ (ρ₀ fun n => (Q n).τ i)).val = ((p : OE E) ^ c) • e₀.map F0 :=
    Matrix.ext fun a b => integersToField_injective₃ (by
      show toE E ((ψ ((ρ₀ fun n => (Q n).τ i).val a b)).snd) = toE E (((p : OE E) ^ c) * F0 (e₀ a b))
      rw [psi_snd hψ, hρτ, one_eps_snd, map_mul, map_pow, map_natCast, hF0]
      rfl)
  have hlev : ∀ m, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∃ z e, Z1 (Gal F) (fun g => ArtinGalois.Sel.am E δ r₀ m g) z ∧
      C1S F (fun P => (p : Zb) ∈ P ∨ Same F P ((Q n).P i)) z ∧
      IsProj (push (Ideal.Quotient.mk _) r₀ ((Q n).φ i)) e ∧
      z ((Q n).τ i) = (p : ArtinGalois.Sel.IntegersModPrimePow₃ E m) ^ c • e ∧ ∀ P ∈ V, ∀ g ∈ AutomorphyLiftingStatement.loc F P, z g = ArtinGalois.Sel.red E m z₀ g := by
    intro m
    haveI : Finite (ArtinGalois.Sel.IntegersModPrimePow₃ E m) := finite_integers_quotient_prime_pow₂ hE m
    have hpm : ((p ^ m : ℕ) : ArtinGalois.Sel.IntegersModPrimePow₃ E m) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ m})), Ideal.Quotient.eq_zero_iff_mem,
        Nat.cast_pow]
      exact Ideal.mem_span_singleton_self _
    exact lev_generic δ s F r₀ ι Q i V hok hF hlift hunr hV hVk hQ A₀ ρ₀ hL ψ c e₀ he₀ F0 hF0s
      (fun g => by ext a b; rfl) hτU hφU hΨτ hτf hτs (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ m}))
      Ideal.Quotient.mk_surjective hpm
      (fun g hg => (hK1 g hg m).mono fun n hn => Matrix.ext fun a b => Ideal.Quotient.eq.2 (hn a b))
  refine ⟨c, z₀, fun P hP => ⟨⟨fun g hg h hh => hz0 g (Subgroup.mem_inf.1 hg).2 h (Subgroup.mem_inf.1 hh).2,
    fun m => ?_⟩, ?_⟩, hlev⟩
  · obtain ⟨n, z, e, -, ⟨N, hN, hFac⟩, -, -, hz⟩ := (hlev m).exists
    refine ⟨N, hN.1, fun g hg u hu => ?_⟩
    have hu' := Subgroup.mem_inf.1 hu
    rw [← hz P hP g hg, ← hz P hP (g * u) (mul_mem hg hu'.1)]
    exact hFac g (Subgroup.mem_inf.1 hg).2 u (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hu'.1).2, hu'.2⟩)
  · have hPm := hV.1 P hP
    refine ⟨_, crys_map (dualNumberScalingEquiv ((p : E) ^ c) hpE) (hcrys P hPm.1 hPm.2), fun g hg => ?_⟩
    have hgF : g ∈ Gal F := (Subgroup.mem_inf.1 hg).2
    have e1 : (Matrix.GeneralLinearGroup.map ((dualNumberScalingEquiv ((p : E) ^ c) hpE : DualNumber E ≃ₐ[E] DualNumber E) :
        DualNumber E →+* DualNumber E) (ρ fun _ => g)).val = (Wc g).val.map (dmap (toE E)) :=
      Matrix.ext fun a b => (hent _ (hconst g hgF) a b).symm
    rw [e1]
    have hms : ms (Wc g).val = z₀ g * (r₀ g).val := by
      simp only [z₀, mul_assoc, Units.inv_mul, mul_one]
    apply mat_ext
    · rw [mf_map_dmap, hK2 g hgF, mf_map_mul, mf_one_add_map_inr, mf_map_algebraMap, one_mul]
    · rw [ms_map_dmap, hms, matrix_dualNumber_snd_mul, mf_one_add_map_inr, ms_map_algebraMap_eq_zero, ms_one_add_map_inr, mf_map_algebraMap, mul_zero, zero_add, Matrix.map_mul]

end ArtinGaloisProofs.JetCocycleConstruction
