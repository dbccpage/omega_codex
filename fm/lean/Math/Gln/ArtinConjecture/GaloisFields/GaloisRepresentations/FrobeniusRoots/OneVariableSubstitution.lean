import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.CompletionDefs
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open IsLocalRing MvPowerSeries
noncomputable section
namespace ArtinGaloisProofs.ReflectProductPolynomial

section pchar
variable (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [ArtinGalois.ReciprocityTheoremAssembly.IsO p O]

theorem p_mem_max : (p : O) ∈ maximalIdeal O := by
  have hmax := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := ℤ_[p]) (maximalIdeal O)
  have he : (maximalIdeal O).comap (algebraMap ℤ_[p] O) = maximalIdeal ℤ_[p] := IsLocalRing.eq_maximalIdeal hmax
  have hp : (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _
  rw [← he] at hp
  simpa using hp

theorem residue_p : (p : ResidueField O) = 0 := by
  rw [← map_natCast (residue O), residue_eq_zero_iff]; exact p_mem_max p O

end pchar

section subst
variable {O : Type} [CommRing O] {d m : ℕ}

def sub0 (i0 : Fin d) (i : Fin m) : Fin d → MvPowerSeries (Fin m) O := fun j => if j = i0 then X i else 0

theorem sub0_cc (i0 : Fin d) (i : Fin m) (j : Fin d) : constantCoeff (sub0 (O := O) i0 i j) = 0 := by
  unfold sub0; split_ifs <;> simp

theorem hasSubst_sub0 (i0 : Fin d) (i : Fin m) : HasSubst (sub0 (O := O) i0 i) :=
  hasSubst_of_constantCoeff_zero (sub0_cc i0 i)

def sig (i0 : Fin d) (i : Fin m) : MvPowerSeries (Fin d) O →+* MvPowerSeries (Fin m) O :=
  (substAlgHom (hasSubst_sub0 (O := O) i0 i)).toRingHom

theorem sig_X (i0 : Fin d) (i : Fin m) : sig (O := O) i0 i (X i0) = X i := by
  simp [sig, subst_X (hasSubst_sub0 i0 i), sub0]

theorem sig_C (i0 : Fin d) (i : Fin m) (r : O) : sig i0 i (C r) = C r := by
  have := (substAlgHom (hasSubst_sub0 (O := O) i0 i)).commutes r
  rw [← c_eq_algebraMap] at this
  simp [sig, c_eq_algebraMap] at this ⊢

theorem sig_cc (i0 : Fin d) (i : Fin m) (f : MvPowerSeries (Fin d) O) :
    constantCoeff (sig i0 i f) = constantCoeff f := by
  have h := constantCoeff_subst_eq_zero (hasSubst_sub0 (O := O) i0 i) (sub0_cc i0 i)
    (f := f - C (constantCoeff f)) (by simp)
  have e : subst (sub0 i0 i) (f - C (constantCoeff f)) = sig i0 i f - C (constantCoeff f) := by
    rw [← sig_C i0 i, ← map_sub]
    show _ = substAlgHom (hasSubst_sub0 (O := O) i0 i) _
    rw [coe_substAlgHom]
  rw [e, map_sub, sub_eq_zero, constantCoeff_C] at h
  exact h

variable [IsLocalRing O]

theorem sig_jac (i0 : Fin d) (i : Fin m) (n : ℕ) (y : MvPowerSeries (Fin d) O)
    (hy : y ∈ Ring.jacobson (MvPowerSeries (Fin d) O) ^ n) :
    sig i0 i y ∈ Ring.jacobson (MvPowerSeries (Fin m) O) ^ n := by
  rw [ringJacobson_eq_maximalIdeal] at hy ⊢
  have h1 : Ideal.map (sig (O := O) i0 i) (maximalIdeal _) ≤ maximalIdeal _ := by
    rw [Ideal.map_le_iff_le_comap]
    intro f hf
    simp only [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff] at hf ⊢
    intro hu
    apply hf
    rw [isUnit_iff_constantCoeff] at hu ⊢
    rwa [sig_cc] at hu
  have h2 := Ideal.mem_map_of_mem (sig (O := O) i0 i) hy
  rw [Ideal.map_pow] at h2
  exact Ideal.pow_right_mono h1 n h2

end subst

section theta
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] {d m : ℕ}

def emb (i0 : Fin d) (i : Fin m) : Multiplicative (Fin m → ℤ_[p]) →* Multiplicative (Fin d → ℤ_[p]) :=
  AddMonoidHom.toMultiplicative ((AddMonoidHom.single (fun _ : Fin d => ℤ_[p]) i0).comp
    (Pi.evalAddMonoidHom (fun _ : Fin m => ℤ_[p]) i))

def thS (θ : Multiplicative (Fin d → ℤ_[p]) →* (MvPowerSeries (Fin d) O)ˣ) (i0 : Fin d) :
    Multiplicative (Fin m → ℤ_[p]) →* (MvPowerSeries (Fin m) O)ˣ :=
  ∏ i : Fin m, (Units.map (sig (O := O) i0 i).toMonoidHom).comp (θ.comp (emb i0 i))

theorem thetaSubst_apply (θ : Multiplicative (Fin d → ℤ_[p]) →* (MvPowerSeries (Fin d) O)ˣ) (i0 : Fin d)
    (x : Multiplicative (Fin m → ℤ_[p])) :
    ((thS θ i0 x : (MvPowerSeries (Fin m) O)ˣ) : MvPowerSeries (Fin m) O) = ∏ i, sig i0 i (θ (emb i0 i x)) := by
  simp [thS, Units.coe_prod]

theorem prod_sub_one_mem {R ι : Type*} [CommRing R] (I : Ideal R) (s : Finset ι) (u : ι → R)
    (h : ∀ i ∈ s, u i - 1 ∈ I) : ∏ i ∈ s, u i - 1 ∈ I := by
  rw [← Ideal.Quotient.eq, map_prod, map_one]
  exact Finset.prod_eq_one fun i hi => by rw [Ideal.Quotient.eq.2 (h i hi), map_one]

theorem isUniv_thetaSubst [IsLocalRing O] (θ : Multiplicative (Fin d → ℤ_[p]) →* (MvPowerSeries (Fin d) O)ˣ)
    (hθ : ArtinGalois.ReciprocityTheoremAssembly.IsUniv (p := p) θ) (i0 : Fin d) : ArtinGalois.ReciprocityTheoremAssembly.IsUniv (p := p) (thS (m := m) θ i0) := by
  refine ⟨fun i => ?_, fun x n => ⟨_, rfl, ?_⟩⟩
  · rw [thetaSubst_apply, Finset.prod_eq_single i]
    · have : emb (p := p) i0 i (Multiplicative.ofAdd (Pi.single i 1)) = Multiplicative.ofAdd (Pi.single i0 1) := by
        simp [emb]
      rw [this, hθ.1 i0, map_add, map_one, sig_X]
    · intro j _ hj
      have : emb i0 j (Multiplicative.ofAdd (Pi.single i (1 : ℤ_[p]))) = 1 := by simp [emb, hj]
      rw [this, map_one, Units.val_one, map_one]
    · simp
  · rw [thetaSubst_apply]
    refine prod_sub_one_mem _ _ _ fun i _ => ?_
    obtain ⟨y, hy, hm⟩ := hθ.2 (emb i0 i x) n
    rw [map_pow (emb i0 i), show (1 : MvPowerSeries (Fin m) O) = sig i0 i 1 from (map_one _).symm, ← map_sub, hy]
    exact sig_jac i0 i n y hm

end theta

end ArtinGaloisProofs.ReflectProductPolynomial
