import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralAutomorphy.ConjugationStablePlaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralAutomorphy.IrreducibleParameter
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data ArtinGalois.BMid
open scoped NumberField
noncomputable section
namespace ArtinGaloisProofs.DihedralAutomorphy

theorem cast_prop {p m : ℕ} [Fact p.Prime] (h : m = p) (Q : ∀ n, Rep p n → Prop) (r : Rep p p)
    (hq : Q p r) : Q m (castRepDimension h r) := by
  subst h; exact hq

theorem gen_tr {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (κ b : ℕ) (r : Rep p p) {K L : Fld} (e : K = L)
    [NumberField L] [NumberField.IsCMField L]
    (H : ∀ [NumberField K] [NumberField.IsCMField K], IsRep K r → IsConjugateSelfDual₃ K r → HasStepHodgeTateWeights K b κ r →
      ∃ (f : RamanujanSelberg.Form K) (h : f.n = p), ArtinGalois.Aut.Polarised f ∧ ArtinGalois.Aut.Step (κ : ℤ) f ∧ ArtinGalois.Aut.Belongs ι f (castRepDimension h r))
    (h1 : IsRep L r) (h2 : IsConjugateSelfDual₃ L r) (h3 : HasStepHodgeTateWeights L b κ r) :
    ∃ (f : RamanujanSelberg.Form L) (h : f.n = p), ArtinGalois.Aut.Polarised f ∧ ArtinGalois.Aut.Step (κ : ℤ) f ∧ ArtinGalois.Aut.Belongs ι f (castRepDimension h r) := by
  subst e; exact H h1 h2 h3

theorem iso_refl' {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) : LocalCorrespondence.WD.Iso V V :=
  ⟨1, by simp, fun w => by simp⟩

end ArtinGaloisProofs.DihedralAutomorphy

open ArtinGaloisProofs.DihedralAutomorphy in
theorem ArtinGalois.AutomorphyLiftingGlobalData.dihedralAutomorphyOfInduced_holds : ArtinGalois.AutomorphyLiftingGlobalData.DihedralAutomorphyOfInduced := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.DihedralAutomorphyOfInduced
  intro hCl hA hR hBA h31 hT p _ d1 d2 d3 κ _ hκ hdiv
  obtain ⟨r, B, τ⟩ := hT p d1 d2 d3 κ hκ hdiv
  obtain ⟨Mf, ψ, s, hcyc, hcos, hψ, hdr, hiso⟩ := τ.ind
  have hle := ArtinGaloisProofs.DihedralCharacterConstruction.kPlus_le_k_cocycle d2
  have e : d2.k ⊔ d2.kp = d2.k := sup_eq_left.2 hle
  obtain ⟨f, hfn, polarization_condition, hstep, hbel⟩ := gen_tr d3.ι κ d3.b r e
    (fun a b c => h31 p d1 d2 d3 κ d2.kp Mf r ψ s hκ le_rfl (totallyReal_kp d2) a b c hcyc hcos hψ hdr hiso)
    τ.rep τ.conjSelfDual₂ τ.step
  have hBm : ∀ P ∈ B, P.IsMaximal := fun P h => (τ.pl P h).1
  have hfinS := sfS_finite (k := d2.k) (kp := d2.kp) hBm
  obtain ⟨-, -, ⟨a, ε, rc, hL⟩, -⟩ := hA.1
  have hLoc := hA.2.1
  set ρ := castRepDimension hfn r with hρdef
  have hn : 0 < f.n := hfn ▸ (Fact.out : p.Prime).pos
  have comp : ∀ w : RamanujanSelberg.Pl d2.k, ∃ (Q : Ideal Zb) (i : Qb →+* (LocalCorrespondence.lf w).Kb) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n)
      (θ : (LocalCorrespondence.lf w).W ≃* WeilDeligneTheory.WW d2.k Q), Q.IsMaximal ∧ Q.under (𝓞 d2.k) = w.asIdeal ∧ RegularReciprocity.St.Over w i ∧
      (∀ z : Zb, z ∈ Q ↔ ArtinGaloisProofs.F10_two.sp (i z) < 1) ∧ (∀ w', RegularReciprocity.St.IsWeilGroupImage i w' (θ w').1) ∧
      ArtinGalois.Aut.Loc w f.φ σ := by
    intro w
    obtain ⟨Q, hQm, hQ⟩ := AutomorphyLifting.SplitPrimesAndLiftingRestatement.ex_over w
    obtain ⟨i, θ, hi, himg, -, hiQ⟩ := ArtinGaloisProofs.UnipotentCharpolySatake.model d2.k w Q hQm hQ
    obtain ⟨σ, hσ⟩ := hLoc d2.k f.n f.φ w f.cusp polarization_condition.1
    exact ⟨Q, i, σ, θ, hQm, hQ, hi, hiQ, himg, hσ⟩
  have rl := fun w => (hR d2.k f.n f.φ w hn f.cusp polarization_condition.1).2 a ε rc hL
  refine ⟨hfinS.toFinset, f, ρ, ?_⟩
  exact {
    ne := (Set.Finite.toFinset_nonempty _).2 (sfS_nonempty hBm τ.ne)
    conj := fun w hw w' hc => (Set.Finite.mem_toFinset _).2 (conjugatePlace_mem_sfS ((Set.Finite.mem_toFinset _).1 hw) w' hc)
    off := fun w hw => natCast_not_mem_of_mem_sfS (fun P h => (τ.pl P h).2.1) ((Set.Finite.mem_toFinset _).1 hw)
    split := fun w hw P hP hPw => decomposition_inf_gal_le_of_mem_sfS hle (normal_kPrime d2) (fun P₀ h => ⟨(τ.pl P₀ h).1, (τ.pl P₀ h).2.2⟩)
      ((Set.Finite.mem_toFinset _).1 hw) P hP hPw
    pol := polarization_condition
    rank := hfn
    step := hstep
    bel := hbel
    red := cast_prop hfn (fun n ρ => RedIs d2.k ρ d3.residualCharpoly) r τ.red
    sc := fun w hw => by
      have hw' := (Set.Finite.mem_toFinset _).1 hw
      obtain ⟨Q, i, σ, θ, hQm, hQ, hi, hiQ, himg, hσ⟩ := comp w
      have hoff := natCast_not_mem_of_mem_sfS (fun P h => (τ.pl P h).2.1) hw'
      have hW := (hbel.2.2.2 a ε rc hL w σ i hσ hi).1 hoff
      obtain ⟨P₀, hP₀, hs⟩ := exists_samePl_of_mem_sfS hle hw' hQ
      have hir := cast_prop hfn (fun n ρ => AutomorphyLiftingStatement.Irr (AutomorphyLiftingStatement.loc d2.k Q) ρ ∧
        (ρ '' (Ine Q ⊓ Gal d2.k : Subgroup AbsGaloisRat)).Finite) r (τ.irr Q hQm ⟨P₀, hP₀, hs⟩)
      have hV := irr_of d3.ι ρ hbel.2.1 hQm θ himg hir.1 hn _ hW
      exact ((rl w) _ ⟨σ, hσ, iso_refl' _⟩).2.1 hV
    unr := fun w hw => by
      have hw' : w ∉ SfS d2.k d2.kp B := fun h => hw ((Set.Finite.mem_toFinset _).2 h)
      obtain ⟨Q, i, σ, θ, hQm, hQ, hi, hiQ, -, hσ⟩ := comp w
      have hB2 := hbel.2.2.2 a ε rc hL w σ i hσ hi
      refine ((rl w) _ ⟨σ, hσ, iso_refl' _⟩).1 ?_
      by_cases hp : (p : 𝓞 d2.k) ∈ w.asIdeal
      · exact unr_at_p d3.ι ρ hi hp (cast_prop hfn (fun n ρ => ∀ P, ArtinGalois.Data.Over p P → ∀ j : Qb →+* Ql p,
          Ind j P → IsCrystallineRep (localGaloisSubgroup j d2.k P) (pullbackToLocalGalois j ρ)) r τ.crys) _ (hB2.2 hp)
      · have hpQ : (p : Zb) ∉ Q := by
          rw [← nat_mem_under (F := d2.k), hQ]; exact hp
        have hu := cast_prop hfn (fun n ρ => RegularReciprocity.St.UnrAt d2.k Q ρ) r
          (τ.unr Q hQm hpQ (not_samePl_of_not_mem_sfS hw' hQm hQ))
        exact unr_off d3.ι ρ hi hQm hiQ hu _ (hB2.1 hp)
    baseBreakIffEqOne := cast_prop hfn (fun n ρ => ∀ j : Qb →+* Ql p, Ind j d3.v0 → ∀ i,
      Break (localGaloisSubgroup j d2.k d3.v0) (pullbackToLocalGalois j ρ) κ i ↔ i = 1) r τ.breakIffEqOne }
