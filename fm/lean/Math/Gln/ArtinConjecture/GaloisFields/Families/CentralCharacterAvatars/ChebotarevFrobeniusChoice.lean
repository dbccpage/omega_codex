import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacterAvatars.FiniteOrderStatements
import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacterAvatars.PadicRootsOfUnity
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
noncomputable section
namespace ArtinGaloisProofs.AvatarFiniteOrderLimit
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Rep IsFrob)

section rep
variable {p : ℕ} [Fact p.Prime] {K : Fld} [NumberField K] {ρ : Rep p 1}

omit [NumberField K] in
theorem rep_one (h : DworkFamily.St.IsRep K ρ) : ρ 1 = 1 := by
  have e := h.1 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at e
  exact mul_left_cancel (e.symm.trans (mul_one _).symm)

omit [NumberField K] in
theorem rep_inv (h : DworkFamily.St.IsRep K ρ) {g : AbsGaloisRat} (hg : g ∈ Gal K) : ρ g⁻¹ = (ρ g)⁻¹ := by
  have e := h.1 g⁻¹ (inv_mem hg) g hg
  rw [inv_mul_cancel, rep_one h] at e
  exact eq_inv_of_mul_eq_one_left e.symm

theorem gal_open : IsOpen (Gal K : Set AbsGaloisRat) := IntermediateField.fixingSubgroup_isOpen K

theorem ker_open (h : DworkFamily.St.IsRep K ρ) {m : ℕ} (hm : 0 < m) (hpow : ∀ g ∈ Gal K, ρ g ^ m = 1) :
    IsOpen {g : AbsGaloisRat | g ∈ Gal K ∧ ρ g = 1} := by
  have hc : ContinuousOn (fun g => (ρ g).val 0 0) (Gal K : Set AbsGaloisRat) :=
    (continuous_id.matrix_elem 0 0).comp_continuousOn h.2
  have ho := hc.isOpen_inter_preimage gal_open (Metric.isOpen_ball (x := (1 : Ql p)) (ε := (p : ℝ)⁻¹))
  convert ho using 1
  ext g
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Metric.mem_ball, dist_eq_norm,
    SetLike.mem_coe]
  constructor
  · rintro ⟨hg, h1⟩
    refine ⟨hg, ?_⟩
    rw [h1, glOne_val_one, sub_self, norm_zero]
    exact inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)
  · rintro ⟨hg, hn⟩
    refine ⟨hg, glOne_eq_one_iff.2 (root_eq_one hm ?_ hn)⟩
    rw [← glOne_val_pow, hpow g hg, glOne_val_one]

end rep

section cheb
variable {B : Base} (D : Datum B)

theorem chebotarevFiniteOrderChar_holds : ArtinGalois.Fam.AvatarFiniteOrderLimit.ChebotarevFiniteOrderChar := by
  intro B D ρ N hNo hNK hNn hρ hfin Z hZ g hg
  obtain ⟨m, hm, hpow⟩ := hfin
  let H : Subgroup AbsGaloisRat :=
    { carrier := {h | h ∈ N ∧ ρ h = 1}
      mul_mem' := fun {a b} ha hb => ⟨N.mul_mem ha.1 hb.1, by
        rw [hρ.1 a (hNK ha.1) b (hNK hb.1), ha.2, hb.2, mul_one]⟩
      one_mem' := ⟨N.one_mem, rep_one hρ⟩
      inv_mem' := fun {a} ha => ⟨N.inv_mem ha.1, by rw [rep_inv hρ (hNK ha.1), ha.2, inv_one]⟩ }
  have hHo : IsOpen (H : Set AbsGaloisRat) := by
    have e : (H : Set AbsGaloisRat) = (N : Set AbsGaloisRat) ∩ {h | h ∈ Gal D.K ∧ ρ h = 1} := by
      ext h
      exact ⟨fun hh => ⟨hh.1, hNK hh.1, hh.2⟩, fun hh => ⟨hh.1, hh.2.2⟩⟩
    rw [e]; exact hNo.inter (ker_open hρ hm hpow)
  let L : Fld := IntermediateField.fixedField H
  have hLH : L.fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, Subgroup.isClosed_of_isOpen H hHo⟩
  have hfd : FiniteDimensional ℚ L := (InfiniteGalois.isOpen_iff_finite L).1 (by
    show IsOpen (L.fixingSubgroup : Set AbsGaloisRat)
    rw [hLH]; exact hHo)
  have hKL : D.K ≤ L := by
    intro x hx
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    exact (hNK hσ.1 : σ ∈ D.K.fixingSubgroup) ⟨x, hx⟩
  have hGL : ∀ h, h ∈ CharactersWithLocalConditions.Gal L ↔ h ∈ H := fun h => by
    show h ∈ L.fixingSubgroup ↔ _; rw [hLH]
  have nm : ∀ a ∈ CharactersWithLocalConditions.Gal D.K, ∀ h ∈ CharactersWithLocalConditions.Gal L, a * h * a⁻¹ ∈ CharactersWithLocalConditions.Gal L := by
    intro a ha h hh
    rw [hGL] at hh ⊢
    have haK : a ∈ Gal D.K := ha
    refine ⟨hNn a haK h hh.1, ?_⟩
    have hhK := hNK hh.1
    rw [hρ.1 _ (mul_mem haK hhK) _ (inv_mem haK), hρ.1 _ haK _ hhK, hh.2, mul_one, ← hρ.1 _ haK _ (inv_mem haK),
      mul_inv_cancel, rep_one hρ]
  let Bs : Finset ℕ := hZ.toFinset.biUnion fun v => (Ideal.absNorm v.asIdeal).primeFactors
  have hBs : ∀ l ∈ Bs, l.Prime := fun l hl => by
    obtain ⟨v, -, hv⟩ := Finset.mem_biUnion.1 hl
    exact Nat.prime_of_mem_primeFactors hv
  obtain ⟨P, hPm, hoff, -, φ, hφ, hφg⟩ := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ D.K L hfd ⟨hKL, nm⟩ g (hNK hg) Bs hBs
  have := hPm
  have hφH : φ⁻¹ * g ∈ H := (hGL _).1 hφg
  let w : RamanujanSelberg.Pl D.K := ⟨P.under (𝓞 D.K), Ideal.IsPrime.under _ _, CharactersWithLocalConditions.under_ne_bot D.K P⟩
  have hfN : φ ∈ N := by
    have := N.mul_mem hg (N.inv_mem hφH.1)
    rwa [mul_inv_rev, inv_inv, mul_inv_cancel_left] at this
  refine ⟨w, P, φ, ?_, ⟨hPm, rfl⟩, hφ, hfN, ?_⟩
  · rintro ⟨v, hvZ, P', hP'm, hP'K, hP'F⟩
    obtain ⟨n, hn⟩ : ∃ n, n = Ideal.absNorm v.asIdeal := ⟨_, rfl⟩
    have hn0 : n ≠ 0 := by
      rw [hn, Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
    have h1 : ((n : ℕ) : 𝓞 D.F) ∈ v.asIdeal := hn ▸ Ideal.absNorm_mem _
    rw [← hP'F, Ideal.under_def, Ideal.mem_comap, map_natCast] at h1
    have h2 : ((n : ℕ) : 𝓞 D.K) ∈ w.asIdeal := by
      rw [← hP'K, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact h1
    have h3 : ((n : ℕ) : Zb) ∈ P := by
      have := h2
      simp only [w] at this
      rwa [Ideal.under_def, Ideal.mem_comap, map_natCast] at this
    rw [← Nat.prod_factorization_pow_eq_self hn0, Finsupp.prod, Nat.cast_prod] at h3
    obtain ⟨q, hq, hq'⟩ := Ideal.IsPrime.prod_mem_iff.1 h3
    rw [Nat.cast_pow] at hq'
    rw [Nat.support_factorization] at hq
    exact hoff q (Finset.mem_biUnion.2 ⟨v, hZ.mem_toFinset.2 hvZ, hn ▸ hq⟩) (hPm.isPrime.mem_of_pow_mem _ hq')
  · have e := hρ.1 φ (hNK hfN) (φ⁻¹ * g) (hNK hφH.1)
    rw [mul_inv_cancel_left, hφH.2, mul_one] at e
    exact e.symm

end cheb

theorem open_normal {H : Subgroup AbsGaloisRat} (hH : IsOpen (H : Set AbsGaloisRat)) :
    ∃ N : Subgroup AbsGaloisRat, N.Normal ∧ IsOpen (N : Set AbsGaloisRat) ∧ N ≤ H := by
  obtain ⟨E, hfd, hn, hE⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ Qb (H : Set AbsGaloisRat)).1
    (hH.mem_nhds H.one_mem)
  have i1 : Normal ℚ E := hn
  have i2 : FiniteDimensional ℚ E := hfd
  have hG : IsGalois ℚ E := ⟨⟩
  exact ⟨E.fixingSubgroup, (InfiniteGalois.normal_iff_isGalois E).2 hG,
    IntermediateField.fixingSubgroup_isOpen E, hE⟩

end ArtinGaloisProofs.AvatarFiniteOrderLimit
