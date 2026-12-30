import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacterAvatars.Finiteness
import Gln.ArtinConjecture.GaloisFields.Families.TwistedEulerProduct.UniquenessAndUnramified
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology IsUltrametricDist
noncomputable section
namespace ArtinGaloisProofs.AvatarFiniteOrderLimit
open ArtinGalois.Fam ArtinGalois.Fam.F8_cen
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Rep IsFrob)

def galoisCharacterKernel {p : ℕ} [Fact p.Prime] (K : Fld) (ρ : Rep p 1) (h : DworkFamily.St.IsRep K ρ) : Subgroup AbsGaloisRat where
  carrier := {g | g ∈ Gal K ∧ ρ g = 1}
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by rw [h.1 a ha.1 b hb.1, ha.2, hb.2, mul_one]⟩
  one_mem' := ⟨one_mem _, rep_one h⟩
  inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by rw [rep_inv h ha.1, ha.2, inv_one]⟩

theorem n_cong : ArtinGalois.Fam.AvatarFiniteOrderLimit.N_cong := by
  intro hA
  unfold ArtinGalois.Fam.F8c_lim.AvatarsCongruentOne
  intro _ hUp hIns hO hS hF hFr
  unfold AllF
  intro B D c 𝔊 φ0 𝓕 χ x Fs ρ hAp hCen
  obtain ⟨H, C, rfl, h0, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨-, hfam⟩ := hF B D c H C 𝓕.can h0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hnorm, -, -, -⟩ := hfam φ0 𝓕
  obtain ⟨x0, hAp0, -⟩ := ArtinGalois.Fam.TwistedEulerPolynomials₂.anchorIsClassical_holds B D c C.loci φ0 𝓕 hUp hIns hO hS hF
  obtain ⟨ρ0s, hρ0s⟩ := (hFr B D c C.loci φ0 𝓕 𝓕.χ0 x0 (fun _ => φ0) hAp0).1
  obtain ⟨n0, hn0⟩ := hρ0s.exists
  have hc0 : ∀ᶠ n in NatHyperfilter₂, IsCentralCharacterAvatar B ((fun _ => φ0) n) ((fun _ => ρ0s n0) n) := Eventually.of_forall fun _ => hn0
  obtain ⟨n1, m0, hm0, hpow0⟩ :=
    (hA hUp hIns hO hS hF B D c C.loci φ0 𝓕 𝓕.χ0 x0 (fun _ => φ0) (fun _ => ρ0s n0) hAp0 hc0).exists
  have hrep0 : DworkFamily.St.IsRep D.K (ρ0s n0) := by obtain ⟨_, _, _, hb⟩ := hn0; exact hb.2.1
  have hH0 : IsOpen ((galoisCharacterKernel D.K (ρ0s n0) hrep0 : Subgroup AbsGaloisRat) : Set AbsGaloisRat) := ker_open hrep0 hm0 hpow0
  obtain ⟨N, hNn, hNo, hNH⟩ := open_normal hH0
  have hNK : N ≤ Gal D.K := fun g hg => (hNH hg).1
  have hNn' : ∀ a ∈ Gal D.K, ∀ h ∈ N, a * h * a⁻¹ ∈ N := fun a _ h hh => hNn.conj_mem h hh a
  refine ⟨N, hNn, hNo, hNK, ?_⟩
  by_contra hcon
  have hbad : ∀ᶠ n in NatHyperfilter₂, ∃ g ∈ N, 1 ≤ ‖(ρ n g).val 0 0 - 1‖ := by
    have := (Ultrafilter.eventually_not (f := hyperfilter ℕ)).2 hcon
    exact this.mono fun n hn => by push Not at hn; exact hn
  have hfin := hA hUp hIns hO hS hF B D c C.loci φ0 𝓕 χ x Fs ρ hAp hCen
  have hrep : ∀ᶠ n in NatHyperfilter₂, DworkFamily.St.IsRep D.K (ρ n) := hCen.mono fun n hn => by
    obtain ⟨_, _, _, hb⟩ := hn; exact hb.2.1
  let G : Set ℕ := {n | (DworkFamily.St.IsRep D.K (ρ n) ∧ ∃ m, 0 < m ∧ ∀ g ∈ Gal D.K, ρ n g ^ m = 1) ∧
    ∃ g ∈ N, 1 ≤ ‖(ρ n g).val 0 0 - 1‖}
  have hG : ∀ᶠ n in NatHyperfilter₂, n ∈ G := (hrep.and hfin).and hbad
  have hgb : ∀ n, ∃ g : AbsGaloisRat, g ∈ N ∧ (n ∈ G → 1 ≤ ‖(ρ n g).val 0 0 - 1‖) := by
    intro n
    by_cases hn : n ∈ G
    · obtain ⟨g, hg, hb⟩ := hn.2
      exact ⟨g, hg, fun _ => hb⟩
    · exact ⟨1, N.one_mem, fun h => absurd h hn⟩
  choose g hgN hgb using hgb
  obtain ⟨w, P, f, hOff, hLF, hfN, hfg⟩ := frob_choice D ρ N hNo hNK hNn' G (fun n hn => hn.1) g
    (fun n _ => hgN n)
  have hT := (hFr B D c C.loci φ0 𝓕 χ x Fs hAp).2 ρ hCen w P f hOff hLF
  have hT0 := (hFr B D c C.loci φ0 𝓕 𝓕.χ0 x0 (fun _ => φ0) hAp0).2 (fun _ => ρ0s n0) hc0 w P f hOff hLF
  set a := (-1) ^ D.N * (𝓕.FamilyHeckePolynomial w).coeff D.N
  have h1 : (fun n => (ρ0s n0 (f n)⁻¹).val 0 0) = fun _ => (1 : Ql B.p) := by
    funext n
    rw [(hNH (N.inv_mem (hfN n))).2, glOne_val_one]
  rw [h1] at hT0
  have hx0 : x0 a = 1 := tendsto_nhds_unique hT0 tendsto_const_nhds
  have hx0' : ‖x0 (a - 1)‖ < 1 := by
    rw [map_sub, hx0, map_one, sub_self, norm_zero]; exact zero_lt_one
  have hsm : 𝓕.IsInMaximalIdeal (a - 1) := (hnorm 𝓕.χ0 x0 (a - 1) hAp0.1).2.2 hx0'
  have hxa : ‖x a - 1‖ < 1 := by
    have := (hnorm χ x (a - 1) hAp.1).2.1 hsm
    rwa [map_sub, map_one] at this
  have hclose : ∀ᶠ n in NatHyperfilter₂, ‖(ρ n (f n)⁻¹).val 0 0 - x a‖ < 1 :=
    (Metric.tendsto_nhds.1 hT 1 zero_lt_one).mono fun n hn => by rwa [dist_eq_norm] at hn
  obtain ⟨n, hnG, hn⟩ := (hG.and hclose).exists
  have hnG' := hnG
  obtain ⟨⟨hr, m, hm, hp⟩, -⟩ := hnG'
  have hu : ((ρ n (f n)⁻¹).val 0 0) * (ρ n (g n)).val 0 0 = 1 := by
    rw [rep_inv hr (hNK (hfN n)), hfg n hnG]; exact glOne_inv_entry_mul _
  set u := (ρ n (g n)).val 0 0 with hudef
  have hum : u ^ m = 1 := by rw [hudef, ← glOne_val_pow, hp _ (hNK (hgN n)), glOne_val_one]
  have hun : ‖u‖ = 1 := norm_eq_one_of_pow hm hum
  have hu0 : u ≠ 0 := fun e => by rw [e, norm_zero] at hun; exact zero_ne_one hun
  have hzu : (ρ n (f n)⁻¹).val 0 0 = u⁻¹ := eq_inv_of_mul_eq_one_left hu
  have hlt : ‖u⁻¹ - 1‖ < 1 := by
    rw [← hzu]
    have e : (ρ n (f n)⁻¹).val 0 0 - 1 = ((ρ n (f n)⁻¹).val 0 0 - x a) + (x a - 1) := by ring
    rw [e]; exact (norm_add_le_max _ _).trans_lt (max_lt hn hxa)
  have e : u⁻¹ - 1 = -(u - 1) * u⁻¹ := by field_simp; ring
  rw [e, norm_mul, norm_neg, norm_inv, hun, inv_one, mul_one] at hlt
  exact absurd (hgb n hnG) (not_le.2 hlt)

end ArtinGaloisProofs.AvatarFiniteOrderLimit
