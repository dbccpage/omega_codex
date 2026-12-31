import Gln.ArtinConjecture.AllFields.Selmer.Statements
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SolutionDefs
import Gln.ArtinConjecture.AllFields.BaseChange.Units.LocalReciprocity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KummerTorsionPairing
open ArtinAllFields ArtinAllFields.Gal ArtinSoluble DiscreteCohomology Dual

variable {p : ℕ} [Fact p.Prime]

theorem pair_kummer_tors {E : ImagQuad p} {F : Fld E} {M₁ M₁' Q : Type} [AddCommGroup M₁] [AddCommGroup M₁'] [AddCommGroup Q]
    {ρ₁ : Representation ℤ F.G M₁} {ρ₁' : Representation ℤ F.G M₁'} {B₁ : M₁ →+ M₁' →+ Q} (hB₁ : IsDual ρ₁ ρ₁' B₁)
    (w : F.Prime) (χ : F.G → M₁) (hχ : ∀ a b : Dec w, χ (a * b) = χ a + χ b)
    (hχs : SmoothOn w.place.D χ) (hχt : ∀ g : Dec w, ↑g ∈ Tors w → χ g = 0) (e : M₁') :
    pair w.place B₁ χ (fun g => pmul (F.dε g) e) = 0 := by
  classical
  obtain ⟨n, hn⟩ := hB₁.tors
  have : IsAddCyclic Q := hB₁.cyclic
  have hNd : Nat.card Q ∣ p ^ n :=
    IsAddCyclic.exponent_eq_card (α := Q) ▸ AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero hn
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 hNd
  have : ArtinAllFields.BaseChange₃.UnitsAndCharacters.PP p (Nat.card Q) := ⟨Fact.out, k, hk⟩
  let ι : ZMod (Nat.card Q) ≃+ Q := zmodAddCyclicAddEquiv hB₁.cyclic
  have tZ : IsTorsionKilledByPow p (ZMod (Nat.card Q)) := ⟨k, fun a => by rw [← hk, nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩
  have tM' : IsTorsionKilledByPow p M₁' := hB₁.right.torsion
  have tQ : IsTorsionKilledByPow p Q := hB₁.tors
  let x : F.G → ZMod (Nat.card Q) := fun a => ι.symm (B₁ (χ a) e)
  let h : F.G → ZMod (Nat.card Q) := fun g => ArtinAllFields.BaseChange₃.UnitsAndCharacters.rd (Nat.card Q) (F.dε g)
  have hD (a : F.G) (ha : (a : 𝔾 p) ∈ w.place.D) : a ∈ Dec w := Subgroup.mem_subgroupOf.2 ha
  have hx : x ∈ Z1 (ArtinAllFields.BaseChange₃.UnitsAndCharacters.tr F (Nat.card Q)) w.place.D := by
    refine ⟨?_, fun a b ha hb => ?_⟩
    · obtain ⟨U, hU⟩ := hχs
      exact ⟨U, fun a u ha hu hU' => by simp only [x, hU a u ha hu hU']⟩
    · have := hχ ⟨a, hD a ha⟩ ⟨b, hD b hb⟩
      simp only [x, ArtinAllFields.BaseChange₃.UnitsAndCharacters.tr_apply]
      rw [show χ (a * b) = χ a + χ b from this, map_add, AddMonoidHom.add_apply, map_add]
  have hh : h ∈ Z1 (ArtinAllFields.BaseChange₃.UnitsAndCharacters.mu F (Nat.card Q)) w.place.D := ArtinAllFields.BaseChange₃.UnitsAndCharacters.dε_mem
  have key : pair w.place B₁ χ (fun g => pmul (F.dε g) e) = ι.toAddMonoidHom (ArtinAllFields.BaseChange₃.UnitsAndCharacters.pr w.place x h) := by
    refine pair_map (ArtinAllFields.BaseChange₃.UnitsAndCharacters.isDual (F := F) (N := Nat.card Q)).1 hx hh tQ ι.toAddMonoidHom B₁ χ _ fun a b _ _ => ?_
    rw [AddMonoidHom.mul_apply, mul_comm, ← ArtinAllFields.BaseChange₃.UnitsAndCharacters.pmul_eq_rd_mul]
    have hm := map_pmul tZ tQ ι.toAddMonoidHom (F.dε b) (x a)
    simp only [AddEquiv.coe_toAddMonoidHom] at hm
    rw [AddEquiv.coe_toAddMonoidHom, hm]
    simp only [x, AddEquiv.apply_symm_apply]
    exact map_pmul tM' tQ (B₁ (χ a)) _ _
  obtain ⟨χ', hχ', hxχ⟩ := (ArtinAllFields.BaseChange₃.UnitsAndCharacters.chosenPlaceAbove₃ w).exists_additiveCharacter_comp_lc hx
  have hrec := (ArtinAllFields.BaseChange₃.UnitsAndCharacters.reciprocity_rt (Nat.card Q) w).eq χ' hχ'
  obtain ⟨g, hg, hlc⟩ := (ArtinAllFields.BaseChange₃.UnitsAndCharacters.chosenPlaceAbove₃ w).lc_surj (ArtinAllFields.BaseChange₃.UnitsAndCharacters.rt w)
  have hgD : (g : 𝔾 p) ∈ w.D := ⟨hg, g.2⟩
  have hcl : cl w.D Set.univ (g : 𝔾 p) = ArtinAllFields.BaseChange₃.UnitsAndCharacters.rt w := by
    rw [cl_of_mem hgD, ← hlc]
    exact (ArtinAllFields.BaseChange₃.UnitsAndCharacters.lc_ov_eq_toCl (⟨(g : 𝔾 p), hgD⟩ : w.D)).symm
  have hT : ((⟨g, hD g hg⟩ : Dec w) : F.G) ∈ Tors w := ⟨hD g hg, hcl ▸ ArtinAllFields.BaseChange₃.UnitsAndCharacters.isOfFinOrder_rt w⟩
  have h0 : χ g = 0 := hχt ⟨g, hD g hg⟩ hT
  have hx0 : x g = 0 := by simp only [x, h0, map_zero, AddMonoidHom.zero_apply]
  have hrt : χ' (ArtinAllFields.BaseChange₃.UnitsAndCharacters.rt w) = 0 := by
    rw [← hlc, ← Function.comp_apply (f := χ'), ← hxχ g hg, hx0]
  have hpr : ArtinAllFields.BaseChange₃.UnitsAndCharacters.pr w.place x h = 0 := by
    rw [ArtinAllFields.BaseChange₃.UnitsAndCharacters.localPairing_congr hxχ h]
    exact neg_eq_zero.1 (hrec.symm.trans hrt)
  rw [key, hpr, map_zero]

end ArtinAllFieldsProofs.KummerTorsionPairing
