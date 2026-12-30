import Gln.ArtinConjecture.GaloisFields.Families.SplitWeightSpace.NormInvariance
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.DegreeOnePlaces
import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.ConjugatePrimes
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.SplitPlaceTorsor
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt)

theorem gal_le {F E : Fld} (h : F ≤ E) : Gal E ≤ Gal F :=
  fun _ hg => CharactersWithLocalConditions.mem_Gal.2 fun x hx => CharactersWithLocalConditions.mem_Gal.1 hg x (h hx)

theorem under_fix {L : Fld} [NumberField L] {σ : AbsGaloisRat} (h : σ ∈ Gal L) (P : Ideal Zb) :
    (σ • P).under (𝓞 L) = P.under (𝓞 L) := by
  rw [ArtinGaloisProofs.rk_cyc.under_smul σ L (RingEquiv.refl _) (fun x => (CharactersWithLocalConditions.mem_Gal.1 h _ (x : L).2).symm)]
  exact Ideal.map_id _

theorem emb_card {F E : Fld} [NumberField F] [NumberField E] (h : F ≤ E) (f : ℕ)
    (hd : Module.finrank ℚ E = f * Module.finrank ℚ F) :
    ∃ (S : Type) (_ : Fintype S) (r : Gal F → S), Fintype.card S = f ∧ Function.Surjective r ∧
      ∀ a b, r a = r b ↔ ∀ x ∈ E, a.1 x = b.1 x := by
  letI : Algebra F E := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
  haveI : IsScalarTower F E Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  let r : Gal F → (E →ₐ[F] Qb) := fun a =>
    { (a.1 : Qb →+* Qb).comp (algebraMap E Qb) with
      commutes' := fun t => CharactersWithLocalConditions.mem_Gal.1 a.2 (t : Qb) t.2 }
  refine ⟨E →ₐ[F] Qb, inferInstance, r, ?_, ?_, ?_⟩
  · rw [AlgHom.card]
    have := Module.finrank_mul_finrank ℚ F E
    rw [hd, mul_comm f] at this
    exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos this
  · intro φ
    let ψ : Qb →ₐ[ℚ] Qb := AlgHom.liftNormal (φ.restrictScalars ℚ) Qb
    let σ : AbsGaloisRat := AlgEquiv.ofBijective ψ (Algebra.IsAlgebraic.algHom_bijective ψ)
    have hσ : ∀ y : E, σ (y : Qb) = φ y := fun y => AlgHom.liftNormal_commutes (φ.restrictScalars ℚ) Qb y
    have hF : σ ∈ Gal F := CharactersWithLocalConditions.mem_Gal.2 fun y hy => (hσ ⟨y, h hy⟩).trans (φ.commutes ⟨y, hy⟩)
    exact ⟨⟨σ, hF⟩, AlgHom.ext hσ⟩
  · intro a b
    exact ⟨fun e x hx => congrArg (fun φ : E →ₐ[F] Qb => φ ⟨x, hx⟩) e, fun e => AlgHom.ext fun y => e y.1 y.2⟩

theorem inv_mul_mem {E : Fld} {a b : AbsGaloisRat} : a⁻¹ * b ∈ Gal E ↔ ∀ x ∈ E, b x = a x := by
  refine CharactersWithLocalConditions.mem_Gal.trans ?_
  refine forall₂_congr fun x _ => ⟨fun h => ?_, fun h => ?_⟩
  · have := congrArg a h
    rwa [AlgEquiv.mul_apply, ArtinGaloisProofs.rk_cyc.app_inv] at this
  · rw [AlgEquiv.mul_apply, h, ArtinGaloisProofs.rk_cyc.inv_app]

theorem gen_order {K K' : Fld} [NumberField K] [NumberField K'] {f : ℕ} [NeZero f] (hc : ArtinGalois.Data.CycExt f K K')
    {γ : AbsGaloisRat} (hγ : γ ∈ Gal K ∧ ∀ g ∈ Gal K, ∃ m : ℕ, (γ ^ m)⁻¹ * g ∈ Gal K') :
    γ ^ f ∈ Gal K' ∧ ∀ m : ℕ, γ ^ m ∈ Gal K' → f ∣ m := by
  obtain ⟨hle, -, hd, -⟩ := hc
  obtain ⟨S, _, r, hS, hsur, hr⟩ := emb_card hle f hd
  let ρ : ℕ → S := fun k => r ⟨γ ^ k, pow_mem hγ.1 k⟩
  have low : ∀ m, 0 < m → γ ^ m ∈ Gal K' → f ≤ m := by
    intro m hm hmem
    have : Function.Surjective fun k : Fin m => ρ k.1 := fun s => by
      obtain ⟨a, rfl⟩ := hsur s
      obtain ⟨j, hj⟩ := hγ.2 a.1 a.2
      refine ⟨⟨j % m, Nat.mod_lt _ hm⟩, (hr _ _).2 fun x hx => ?_⟩
      rw [inv_mul_mem.1 hj x hx]
      show (γ ^ (j % m)) x = (γ ^ j) x
      conv_rhs => rw [← Nat.mod_add_div j m, pow_add, pow_mul]
      rw [AlgEquiv.mul_apply, CharactersWithLocalConditions.mem_Gal.1 (pow_mem hmem _) x hx]
    simpa [hS] using Fintype.card_le_of_surjective _ this
  obtain ⟨i, j, hij, e⟩ : ∃ i j : Fin (f + 1), i < j ∧ ρ i = ρ j := by
    obtain ⟨i, j, hne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (f + 1) => ρ k.1) (by simp [hS])
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i, j, h, e⟩
    · exact ⟨j, i, h, e.symm⟩
  have hm : γ ^ (j.1 - i.1) ∈ Gal K' := by
    have h' : (γ ^ i.1)⁻¹ * γ ^ j.1 ∈ Gal K' := inv_mul_mem.2 fun x hx => ((hr _ _).1 e x hx).symm
    rwa [pow_sub γ (le_of_lt hij), ← (((Commute.refl γ).pow_pow i.1 j.1).inv_left).eq]
  have hij' : i.1 < j.1 := hij
  have hf := low _ (by omega) hm
  have hjf : j.1 - i.1 = f := by have := j.2; omega
  rw [hjf] at hm
  refine ⟨hm, fun m hmem => ?_⟩
  by_contra hd
  have h0 : m % f ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
  have : γ ^ (m % f) ∈ Gal K' := by
    have e2 := hmem
    rw [← Nat.mod_add_div m f, pow_add, pow_mul, Subgroup.mul_mem_cancel_right _ (pow_mem hm _)] at e2
    exact e2
  exact absurd (low _ (Nat.pos_of_ne_zero h0) this) (Nat.not_le.2 (Nat.mod_lt _ (NeZero.pos f)))

end ArtinGaloisProofs.SplitPlaceTorsor

theorem ArtinGalois.Fam.WeightGaloisAction.pTorsor_holds : ArtinGalois.Fam.WeightGaloisAction.PTorsor := by
  unfold ArtinGalois.Fam.WeightGaloisAction.PTorsor
  intro _ B D D' A A' f Y _ v hdec v0 hov
  obtain ⟨hle, -, hd, hnorm, -⟩ := Y.cF
  have hγF : Y.γ ∈ DworkFamily.St.Gal D.F := ArtinGaloisProofs.SplitPlaceTorsor.gal_le D.hFK Y.hγ.1
  obtain ⟨hfK, hord⟩ := ArtinGaloisProofs.SplitPlaceTorsor.gen_order Y.cK Y.hγ
  have hfF : Y.γ ^ f ∈ DworkFamily.St.Gal D'.F := ArtinGaloisProofs.SplitPlaceTorsor.gal_le D'.hFK hfK
  have hdvd : ∀ m : ℕ, Y.γ ^ m ∈ DworkFamily.St.Gal D'.F → f ∣ m := fun m hm => hord m (by
    rw [Y.hK, DworkFamily.St.Gal, IntermediateField.fixingSubgroup_sup]
    exact ⟨pow_mem Y.hγ.1 m, hm⟩)
  obtain ⟨P, hP, hP', hPv⟩ := hov
  let Q : ℕ → Ideal DworkFamily.St.Zb := fun k => (Y.γ ^ k) • P
  have hQmax : ∀ k, (Q k).IsMaximal := fun k => ArtinGaloisProofs.rk_cyc.smul_max _ P hP
  have hQF : ∀ k, (Q k).under (𝓞 D.F) = v.asIdeal := fun k =>
    (ArtinGaloisProofs.SplitPlaceTorsor.under_fix (pow_mem hγF k) P).trans hPv
  have hcong : ∀ k, (Q k).under (𝓞 D'.F) = (Q (k % f)).under (𝓞 D'.F) := fun k => by
    show ((Y.γ ^ k) • P).under _ = _
    conv_lhs => rw [← Nat.mod_add_div k f, add_comm, pow_add, pow_mul, mul_smul]
    exact ArtinGaloisProofs.SplitPlaceTorsor.under_fix (pow_mem hfF _) _
  let t : ZMod f → RamanujanSelberg.Pl D'.F := fun g => TotallyRealModularity.pl D'.F (Q g.val) (hQmax _)
  have ht : ∀ g, (t g).asIdeal = (Q g.val).under (𝓞 D'.F) := fun _ => rfl
  have ht0 : t 0 = v0 := HeightOneSpectrum.ext (by rw [ht, ZMod.val_zero]; simpa [Q] using hP')
  have hinj : ∀ a b : ZMod f, a.val ≤ b.val → t a = t b → a = b := by
    intro a b hab e
    obtain ⟨d, hd'⟩ := Nat.exists_eq_add_of_le hab
    have hb : Q b.val = (Y.γ ^ d) • Q a.val := by
      show (Y.γ ^ b.val) • P = _
      rw [hd', add_comm, pow_add, mul_smul]
    obtain ⟨h, hh, hhe⟩ := ArtinGaloisProofs.b1_omega.trans_primes (F' := D'.F) (Q := Q b.val) (R := Q a.val)
      (hQmax _).isPrime (hQmax _).isPrime (congrArg HeightOneSpectrum.asIdeal e).symm
    have hD : h⁻¹ * Y.γ ^ d ∈ DworkFamily.St.DecompositionGroupAt (Q a.val) := by
      show (h⁻¹ * Y.γ ^ d) • Q a.val = Q a.val
      rw [mul_smul, ← hb, hhe, inv_smul_smul]
    have h1 := hdec (Q a.val) ⟨hQmax _, hQF _⟩ ⟨hD, (DworkFamily.St.Gal D.F).mul_mem ((DworkFamily.St.Gal D.F).inv_mem (ArtinGaloisProofs.SplitPlaceTorsor.gal_le hle hh)) (pow_mem hγF d)⟩
    have h2 : Y.γ ^ d ∈ DworkFamily.St.Gal D'.F := by simpa using mul_mem hh h1
    have h3 : d = 0 := Nat.eq_zero_of_dvd_of_lt (hdvd d h2) (by have := b.val_lt; omega)
    exact ZMod.val_injective f (by omega)
  refine ⟨t, ht0, fun a b e => (le_total a.val b.val).elim (fun h => hinj a b h e) (fun h => (hinj b a h e.symm).symm),
    fun v' => ⟨?_, ?_⟩, fun g => ⟨Q g.val, ⟨hQmax _, rfl⟩, ArtinGaloisProofs.rk_cyc.smul_max _ _ (hQmax _), ?_⟩⟩
  · rintro ⟨R, hR, hR', hRv⟩
    obtain ⟨g, hg, hgR⟩ := ArtinGaloisProofs.b1_omega.trans_primes (F' := D.F) (Q := R) (R := P) hP.isPrime hR.isPrime
      (hRv.trans hPv.symm)
    obtain ⟨S, _, r, hS, -, hr⟩ := ArtinGaloisProofs.SplitPlaceTorsor.emb_card hle f hd
    have hb : Function.Bijective fun k : Fin f => r ⟨Y.γ ^ k.1, pow_mem hγF _⟩ := by
      refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp [hS]⟩
      have key : ∀ i j : Fin f, i.1 ≤ j.1 → (∀ x ∈ D'.F, (Y.γ ^ i.1) x = (Y.γ ^ j.1) x) → i = j := by
        intro i j hij h
        have h' : (Y.γ ^ i.1)⁻¹ * Y.γ ^ j.1 ∈ DworkFamily.St.Gal D'.F := ArtinGaloisProofs.SplitPlaceTorsor.inv_mul_mem.2 fun x hx => (h x hx).symm
        rw [((Commute.refl Y.γ).pow_pow i.1 j.1).inv_left.eq, ← pow_sub _ hij] at h'
        have := Nat.eq_zero_of_dvd_of_lt (hdvd _ h') (by have := j.2; omega)
        exact Fin.ext (by omega)
      intro i j e
      rcases le_total i.1 j.1 with h | h
      · exact key i j h ((hr _ _).1 e)
      · exact (key j i h ((hr _ _).1 e.symm)).symm
    obtain ⟨k, hk⟩ := hb.2 (r ⟨g, hg⟩)
    have hgk : g * (Y.γ ^ k.1)⁻¹ ∈ DworkFamily.St.Gal D'.F := CharactersWithLocalConditions.mem_Gal.2 fun x hx => by
      have hy := hnorm _ (inv_mem (pow_mem hγF k.1)) x hx
      show g ((Y.γ ^ k.1)⁻¹ x) = x
      exact ((hr _ _).1 hk _ hy).symm.trans (ArtinGaloisProofs.rk_cyc.app_inv _ x)
    refine ⟨(k.1 : ZMod f), HeightOneSpectrum.ext ?_⟩
    rw [ht, ZMod.val_natCast, Nat.mod_eq_of_lt k.2, ← hR', hgR]
    show ((Y.γ ^ k.1) • P).under _ = (g • P).under _
    conv_rhs => rw [← inv_mul_cancel_right g (Y.γ ^ k.1), mul_smul]
    exact (ArtinGaloisProofs.SplitPlaceTorsor.under_fix hgk _).symm
  · rintro ⟨g, rfl⟩
    exact ⟨Q g.val, hQmax _, rfl, hQF _⟩
  · rw [ht, hcong, ← mul_smul, ← pow_succ']
    show (Q (g.val + 1)).under _ = _
    rw [hcong, ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod, Nat.mod_mod]
