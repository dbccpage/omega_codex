import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PrimeDegreeWeilDeligne.Limit
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem exists_inertia_mem_ker_weilDeligne {C : Const p} {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {w : ℕ} (hk : IsGround C k) (hp : p < C.N)
    (V : PadicHodge.LRep p C.N) (g : 𝔾 p) (hg : g ∈ C.B.LimitFieldOfE) (hm : C.Moves g) (hv : LocalEligibilityConditions C k w V g) (hd : DetUnr C k V g) :
    ∃ rW, PadicHodge.IsWeilDeligneRepOf (localGaloisGroupAt C k g) V rW 0 ∧ ∃ s ∈ localGaloisGroupAt C k g, PadicHodge.Deg s 0 0 ∧ PadicHodge.σF s (PadicHodge.pb p) = PadicHodge.pb p ∧
      ¬ (p : ℤ_[p]) ^ 2 ∣ epsL s - 1 ∧ rW s = 1 := by
  obtain ⟨r, hr, hirr⟩ := hv.wd
  obtain ⟨r', hr', hdet⟩ := hd
  have h2 : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le C.B.odd.symm
  have hH : ∀ δ : PadicHodge.Γ p, PadicHodge.Deg δ 0 0 → (∀ z : PadicHodge.Qp p, z ^ p = 1 → δ z = z) → δ ∈ localGaloisGroupAt C k g := by
    intro δ hδ hz x
    refine x.2 ⟨δ, ?_⟩
    refine (hk.loc g δ).2 ⟨?_, ?_⟩
    · have q : ∀ z : PadicAlgCl p, z ^ p ^ 2 = z → δ z = z := fun z hz2 =>
        ArtinAllFieldsProofs.PrimeDegreeInertia.fix_q hδ (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos) (by
          refine ((Fact.out : p.Prime).coprime_iff_not_dvd.2 fun h => ?_).symm
          have h' : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
          have := Nat.dvd_sub h' h
          rw [Nat.sub_sub_self (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)] at this
          exact (Fact.out : p.Prime).not_dvd_one this) hz2
      have h1 := (C.B.dec_mem_E₀ (g := (1 : 𝔾 p)) (s := δ)).2 q
      rw [Base.dec_apply, inv_one, one_mul, mul_one] at h1
      exact C.B.dec₀_mem_E₀.1 h1
    · rw [← pow_one (p : ℤ_[p])]
      exact (ArtinAllFieldsProofs.PrimeDegreeInertia.eps_iff δ 1).2 (by simpa using hz)
  obtain ⟨s, a, b, c, d, e⟩ := ArtinAllFieldsProofs.PrimeDegreeInertia.wd_limit C.prime h2 hp hr hr' hirr hdet hH
  exact ⟨r, hr, s, a, b, c, d, e⟩

end ArtinAllFieldsProofs.EligibleFormCount
