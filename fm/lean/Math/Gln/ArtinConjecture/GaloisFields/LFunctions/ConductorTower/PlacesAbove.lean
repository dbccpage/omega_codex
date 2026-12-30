import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.StepLemmas
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.condJ
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par

section tower
variable {K F F' : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Field F'] [NumberField F']
  [Algebra K F] [Algebra F F'] [Algebra K F'] [IsScalarTower K F F']

theorem under_under (w : RamanujanSelberg.Pl F') :
    HeightOneSpectrum.under (𝓞 K) (HeightOneSpectrum.under (𝓞 F) w) = HeightOneSpectrum.under (𝓞 K) w := by
  apply HeightOneSpectrum.ext
  exact Ideal.under_under (A := 𝓞 K) (B := 𝓞 F) w.asIdeal

theorem ram_tower (w : RamanujanSelberg.Pl F') :
    w.asIdeal.ramificationIdx (𝓞 K) =
      (HeightOneSpectrum.under (𝓞 F) w).asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.ramificationIdx (𝓞 F) := by
  have : w.asIdeal.LiesOver (HeightOneSpectrum.under (𝓞 F) w).asIdeal := ⟨rfl⟩
  exact Ideal.ramificationIdx_tower _ _

theorem inert_tower (w : RamanujanSelberg.Pl F') :
    w.asIdeal.inertiaDeg (𝓞 K) =
      (HeightOneSpectrum.under (𝓞 F) w).asIdeal.inertiaDeg (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 F) := by
  have : w.asIdeal.LiesOver (HeightOneSpectrum.under (𝓞 F) w).asIdeal := ⟨rfl⟩
  exact Ideal.inertiaDeg_tower _ _
end tower

section one
variable {F F' : Type} [Field F] [NumberField F] [Field F'] [NumberField F'] [Algebra F F']

theorem ram_pos (w : RamanujanSelberg.Pl F') : 0 < w.asIdeal.ramificationIdx (𝓞 F) := by
  have := w.isPrime
  exact Ideal.ramificationIdx_pos (q := w.asIdeal) (R := 𝓞 F)

theorem inert_pos (w : RamanujanSelberg.Pl F') : 0 < w.asIdeal.inertiaDeg (𝓞 F) := by
  have := w.isMaximal
  have : w.asIdeal.LiesOver (HeightOneSpectrum.under (𝓞 F) w).asIdeal := ⟨rfl⟩
  have := (HeightOneSpectrum.under (𝓞 F) w).isMaximal
  exact Ideal.inertiaDeg_pos (q := w.asIdeal) (R := 𝓞 F)

theorem fib_fin (v : RamanujanSelberg.Pl F) : {w : RamanujanSelberg.Pl F' | HeightOneSpectrum.under (𝓞 F) w = v}.Finite := by
  have := v.isMaximal
  have hf := IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 F')
  exact (hf.preimage (f := fun w : RamanujanSelberg.Pl F' => w.asIdeal) fun a _ b _ h => HeightOneSpectrum.ext h).subset
    fun w hw => show w.asIdeal ∈ v.asIdeal.primesOver (𝓞 F') from
      ⟨w.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal hw).symm⟩⟩

theorem tendsto_under : Tendsto (HeightOneSpectrum.under (𝓞 F) : RamanujanSelberg.Pl F' → RamanujanSelberg.Pl F) cofinite cofinite :=
  Filter.Tendsto.cofinite_of_finite_preimage_singleton fun v => fib_fin v

theorem over_fin (Q : Set (RamanujanSelberg.Pl F)) (hQ : Q.Finite) :
    {w : RamanujanSelberg.Pl F' | HeightOneSpectrum.under (𝓞 F) w ∈ Q}.Finite := by
  have e : {w : RamanujanSelberg.Pl F' | HeightOneSpectrum.under (𝓞 F) w ∈ Q} =
      ⋃ v ∈ Q, {w : RamanujanSelberg.Pl F' | HeightOneSpectrum.under (𝓞 F) w = v} := by
    ext w; simp
  rw [e]
  exact hQ.biUnion fun v _ => fib_fin v

theorem exists_over (u : RamanujanSelberg.Pl F) : ∃ w : RamanujanSelberg.Pl F', HeightOneSpectrum.under (𝓞 F) w = u := by
  have := u.isPrime
  obtain ⟨⟨Q, hQp, hQl⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 F') u.asIdeal
  have hQ : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot u.ne_bot Q
  refine ⟨⟨Q, hQp, hQ⟩, HeightOneSpectrum.ext ?_⟩
  exact hQl.over.symm
end one
end ArtinGaloisProofs.condJ
