import Gln.ArtinConjecture.GaloisFields.LFunctions.EulerComparison.Reduction
set_option autoImplicit false
open NumberField Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a4q
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AsaiFamilyMasses ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.PW ArtinGalois.Aut ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.EulerProductComparison

variable {k : Fld} [NumberField k] [IsCMField k]

theorem delta_eq (π π' : Form k) : δ π.out.1 π'.out.1 = if π = π' then 1 else 0 := by
  have key0 : π.out ≈ π'.out ↔ π = π' := Quotient.out_equiv_out
  have key : ArtinGalois.Pair.Near π.out.1 π'.out.1 ↔ π = π' := key0
  unfold δ
  by_cases h : π = π'
  · rw [if_pos (key.2 h), if_pos h]
  · rw [if_neg ((not_congr key).2 h), if_neg h]

theorem regroup (e : (places k).P ≃ RamanujanSelberg.Pl k × ℕ+)
    (he1 : ∀ p, (e p).1 = wOf p ∧ ((e p).2 : ℕ) = deg p) (hbb : ∀ p : (places k).P, bar (bar p) = p)
    (hpl : ∀ p p' : (places k).P, wOf p = wOf p' → pl p = pl p')
    (hnm : ∀ p : (places k).P, nm p = Ideal.absNorm (wOf p).asIdeal ^ deg p)
    (S : Finset (places k).V) (f g : RamanujanSelberg.Form k) (z : ℂ) (hs : Summable (tm f g z)) :
    HasSum (fun w : RamanujanSelberg.Pl k => if pl (e.symm (w, 1)) ∈ S then 0 else ls f g w z)
      (pr (sh (off S (normalizedPowerSumDatum f)) z) (st (off S (normalizedPowerSumDatum g)))) := by
  set Kset : Set (RamanujanSelberg.Pl k) := {w | pl (e.symm (w, 1)) ∈ S}
  set F : RamanujanSelberg.Pl k × ℕ+ → ℂ := fun x => if x.1 ∈ Kset then 0 else tm f g z x with hF
  have hFs : Summable F := by
    have : F = Set.indicator {x | x.1 ∉ Kset} (tm f g z) := by
      funext x; simp only [hF, Set.indicator, Set.mem_ofPred_eq]; split_ifs <;> simp_all
    rw [this]; exact hs.indicator _
  have hpk : ∀ p : (places k).P, pl p ∈ S ↔ (e p).1 ∈ Kset := by
    intro p
    have : pl (e.symm ((e p).1, 1)) = pl p := by
      apply hpl
      have h1 := (he1 (e.symm ((e p).1, 1))).1
      rw [Equiv.apply_symm_apply] at h1
      rw [← h1, (he1 p).1]
    simp only [Kset, Set.mem_ofPred_eq, this]
  have hG : (fun p => sh (off S (normalizedPowerSumDatum f)) z p * st (off S (normalizedPowerSumDatum g)) (bar p)) = F ∘ e := by
    funext p
    simp only [Function.comp, hF, sh, st, off, hbb]
    by_cases hp : pl p ∈ S
    · have hk : (e p).1 ∈ Kset := (hpk p).1 hp
      simp [hp, hk]
    · have hk : (e p).1 ∉ Kset := fun h => hp ((hpk p).2 h)
      simp only [hp, hk, if_false]
      have hw := (he1 p).1
      have hm := (he1 p).2
      simp only [ArtinGalois.EulerProductComparison.tm, ArtinGalois.EulerProductComparison.dl, normalizedPowerSumDatum, hw, hm, hnm p]
      push_cast
      ring
  have hc : (fun w : RamanujanSelberg.Pl k => if pl (e.symm (w, 1)) ∈ S then 0 else ls f g w z) = fun w => ∑' m, F (w, m) := by
    funext w
    by_cases hw : w ∈ Kset
    · have : pl (e.symm (w, 1)) ∈ S := hw
      simp [hF, hw, this]
    · have : pl (e.symm (w, 1)) ∉ S := hw
      simp only [this, if_false, hF, hw, ls]
  rw [hc]
  have hsum : Summable fun w => ∑' m, F (w, m) := hFs.prod
  convert hsum.hasSum using 1
  unfold pr
  rw [hG]
  exact (Equiv.tsum_eq e F).trans (hFs.tsum_prod' (fun w => hFs.prod_factor w))

end ArtinGaloisProofs.a4q
