import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.LocalNorm
import Gln.ArtinConjecture.GaloisFields.LocalFields.LocalNorm.NormRelation
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.LocalNormPrimesOver
open ArtinGalois.Fam

theorem p_mem {B : Base} (D : Datum B) (v : RamanujanSelberg.Pl D.F) (hv : v ∈ D.P) :
    ((B.p : ℕ) : 𝓞 D.F) ∈ v.asIdeal := by
  unfold Datum.P at hv
  split_ifs at hv with h
  · obtain ⟨w', ⟨Q, _, hQw, hQv⟩, _, ⟨P, _, hPw, hPv⟩⟩ := hv
    have h1 : ((B.p : ℕ) : DworkFamily.St.Zb) ∈ P := by
      have := D.hvv
      rw [← hPv] at this
      simpa [Ideal.under, Ideal.mem_comap, map_natCast] using this
    have h2 : ((B.p : ℕ) : 𝓞 D.kF) ∈ w'.asIdeal := by
      rw [← hPw]
      simpa [Ideal.under, Ideal.mem_comap, map_natCast] using h1
    have h3 : ((B.p : ℕ) : DworkFamily.St.Zb) ∈ Q := by
      rw [← hQw] at h2
      simpa [Ideal.under, Ideal.mem_comap, map_natCast] using h2
    rw [← hQv]
    simpa [Ideal.under, Ideal.mem_comap, map_natCast] using h3
  · exact absurd hv (Set.notMem_empty v)

theorem liesOver {B : Base} (D : Datum B) (v : RamanujanSelberg.Pl D.F) (w : RamanujanSelberg.Pl D.K) (h : PlaceLiesAbove w v) :
    w.asIdeal.LiesOver v.asIdeal := by
  obtain ⟨P, _, hPw, hPv⟩ := h
  constructor
  rw [← hPv, ← hPw]
  ext a
  simp only [Ideal.under, Ideal.mem_comap]
  rfl

end ArtinGaloisProofs.LocalNormPrimesOver

theorem ArtinGalois.Fam.locNorm_holds : ArtinGalois.Fam.LocNorm := by
  unfold ArtinGalois.Fam.LocNorm
  intro B D v w hvP hOv
  haveI := ArtinGaloisProofs.LocalNormPrimesOver.liesOver D v w hOv
  have hv := ArtinGaloisProofs.LocalNormPrimesOver.p_mem D v hvP
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨τ, hτ⟩ := ArtinGaloisProofs.LocalNormPrimesOver.exists_emb B.p v hv
    exact ⟨⟨τ, hτ⟩⟩
  · intro x
    obtain ⟨y, hy⟩ := ArtinGaloisProofs.LocalNormPrimesOver.part2 v w B.p hv x
    exact ⟨y, hy⟩
  · intro k
    obtain ⟨m, hm⟩ := ArtinGaloisProofs.LocalNormPrimesOver.part3 v w B.p hv k
    exact ⟨m, fun x y h1 h2 => hm x y h1 h2⟩
