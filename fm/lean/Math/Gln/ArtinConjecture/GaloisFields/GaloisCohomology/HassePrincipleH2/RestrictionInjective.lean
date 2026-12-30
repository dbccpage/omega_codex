import Mathlib
set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.RestrictionInjectiveH2
open Matrix

variable {G : Type} [Group G] {l d : ℕ}

def dd (ρ : G → Matrix (Fin d) (Fin d) (ZMod l)) (w : G → Fin d → ZMod l) (a b : G) : Fin d → ZMod l :=
  ρ a *ᵥ w b - w (a * b) + w a

def IsCoc (ρ : G → Matrix (Fin d) (Fin d) (ZMod l)) (H : Subgroup G) (z : G → G → Fin d → ZMod l) : Prop :=
  ∀ a ∈ H, ∀ b ∈ H, ∀ e ∈ H, ρ a *ᵥ z b e - z (a * b) e + z a (b * e) - z a b = 0

section
variable (ρ : G → Matrix (Fin d) (Fin d) (ZMod l)) (H : Subgroup G)

theorem coboundary_add₂ (w w' : G → Fin d → ZMod l) (a b : G) : dd ρ (w + w') a b = dd ρ w a b + dd ρ w' a b := by
  simp only [dd, Pi.add_apply, mulVec_add]; abel

theorem coboundary_sub₂ (w w' : G → Fin d → ZMod l) (a b : G) : dd ρ (w - w') a b = dd ρ w a b - dd ρ w' a b := by
  simp only [dd, Pi.sub_apply, mulVec_sub]; abel

theorem coboundary_smul₂ (c : ZMod l) (w : G → Fin d → ZMod l) (a b : G) : dd ρ (c • w) a b = c • dd ρ w a b := by
  simp only [dd, Pi.smul_apply, mulVec_smul, smul_add, smul_sub]

theorem dd_map_nsmul (n : ℕ) (w : G → Fin d → ZMod l) (a b : G) : dd ρ (n • w) a b = n • dd ρ w a b := by
  simp only [dd, Pi.smul_apply, mulVec_smul, smul_add, smul_sub]

theorem isCoc_dd_of_map_mul (hρ : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b) (w : G → Fin d → ZMod l) :
    IsCoc ρ H (dd ρ w) := by
  intro a ha b hb e he
  simp only [dd, mulVec_add, mulVec_sub, mulVec_mulVec, hρ a ha b hb, mul_assoc]
  abel

theorem isCoc_add {z z' : G → G → Fin d → ZMod l} (hz : IsCoc ρ H z) (hz' : IsCoc ρ H z') : IsCoc ρ H (z + z') := by
  intro a ha b hb e he
  have := hz a ha b hb e he
  have := hz' a ha b hb e he
  simp only [Pi.add_apply, mulVec_add]
  rw [show ρ a *ᵥ z b e + ρ a *ᵥ z' b e - (z (a * b) e + z' (a * b) e) + (z a (b * e) + z' a (b * e)) -
    (z a b + z' a b) = (ρ a *ᵥ z b e - z (a * b) e + z a (b * e) - z a b) +
    (ρ a *ᵥ z' b e - z' (a * b) e + z' a (b * e) - z' a b) by abel]
  simp [*]

theorem isCoc_sub {z z' : G → G → Fin d → ZMod l} (hz : IsCoc ρ H z) (hz' : IsCoc ρ H z') : IsCoc ρ H (z - z') := by
  intro a ha b hb e he
  have := hz a ha b hb e he
  have := hz' a ha b hb e he
  simp only [Pi.sub_apply, mulVec_sub]
  rw [show ρ a *ᵥ z b e - ρ a *ᵥ z' b e - (z (a * b) e - z' (a * b) e) + (z a (b * e) - z' a (b * e)) -
    (z a b - z' a b) = (ρ a *ᵥ z b e - z (a * b) e + z a (b * e) - z a b) -
    (ρ a *ᵥ z' b e - z' (a * b) e + z' a (b * e) - z' a b) by abel]
  simp [*]

theorem coboundary_mul_invariant (N : Subgroup G) [N.Normal] (hρ : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b) (hρN : ∀ h ∈ N, ρ h = 1)
    (hNH : N ≤ H) {w : G → Fin d → ZMod l} (hw : ∀ a ∈ H, ∀ h ∈ N, w (a * h) = w a) :
    ∀ a ∈ H, ∀ b ∈ H, ∀ h ∈ N, ∀ h' ∈ N, dd ρ w (a * h) (b * h') = dd ρ w a b := by
  intro a ha b hb h hh h' hh'
  have hc : b⁻¹ * h * b ∈ N := by simpa using (inferInstance : N.Normal).conj_mem h hh b⁻¹
  have e : a * h * (b * h') = a * b * ((b⁻¹ * h * b) * h') := by group
  simp only [dd, hρ a ha h (hNH hh), hρN h hh, mul_one, hw b hb h' hh', hw a ha h hh, e]
  rw [hw (a * b) (H.mul_mem ha hb) _ (N.mul_mem hc hh')]
end

section avg
variable (ρ : G → Matrix (Fin d) (Fin d) (ZMod l)) (H U : Subgroup G)

open Classical in
def rep (x : G) : G := if hx : x ∈ H then ((QuotientGroup.mk ⟨x, hx⟩ : H ⧸ U.subgroupOf H).out : G) else x

variable {H U}

theorem rep_mem {x : G} (hx : x ∈ H) : rep H U x ∈ H := by
  simp only [rep, dif_pos hx]; exact Subtype.property _

theorem rep_inv_mul {x : G} (hx : x ∈ H) : (rep H U x)⁻¹ * x ∈ U := by
  simp only [rep, dif_pos hx]
  have := QuotientGroup.mk_out_eq_mul (U.subgroupOf H) (⟨x, hx⟩ : H)
  obtain ⟨u, hu⟩ := this
  have e : ((QuotientGroup.mk ⟨x, hx⟩ : H ⧸ U.subgroupOf H).out : G) = x * (u : H) := by
    rw [hu]; rfl
  rw [e, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  exact U.inv_mem (Subgroup.mem_subgroupOf.1 u.2)

theorem rep_eq {x y : G} (hx : x ∈ H) (hy : y ∈ H) (h : x⁻¹ * y ∈ U) : rep H U x = rep H U y := by
  simp only [rep, dif_pos hx, dif_pos hy]
  congr 2
  exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (by simpa using h))

theorem sum_shift [Fintype (H ⧸ U.subgroupOf H)] (g : G → Fin d → ZMod l)
    (hg : ∀ x ∈ H, ∀ u ∈ U, g (x * u) = g x) {b : G} (hb : b ∈ H) :
    ∑ q : H ⧸ U.subgroupOf H, g (b * (q.out : G)) = ∑ q : H ⧸ U.subgroupOf H, g (q.out : G) := by
  have key : ∀ q : H ⧸ U.subgroupOf H, g (b * (q.out : G)) = g (((⟨b, hb⟩ : H) • q).out : G) := by
    intro q
    have e : (QuotientGroup.mk (⟨b, hb⟩ * q.out) : H ⧸ U.subgroupOf H) = QuotientGroup.mk ((⟨b, hb⟩ : H) • q).out := by
      rw [QuotientGroup.out_eq']
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      rfl
    have h2 := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 e)
    have h3 : ((⟨b, hb⟩ : H) • q).out.1 = (b * q.out.1) * ((b * q.out.1)⁻¹ * ((⟨b, hb⟩ : H) • q).out.1) := by group
    rw [h3, hg _ (H.mul_mem hb q.out.2) _ (by simpa using h2)]
  simp_rw [key]
  exact Equiv.sum_comp (MulAction.toPerm (⟨b, hb⟩ : H)) (fun q : H ⧸ U.subgroupOf H => g (q.out : G))

theorem avg [Fintype (H ⧸ U.subgroupOf H)] {z : G → G → Fin d → ZMod l} (hz : IsCoc ρ H z)
    (hzU : ∀ a ∈ H, ∀ b ∈ H, ∀ u ∈ U, z a (b * u) = z a b) :
    ∀ a ∈ H, ∀ b ∈ H, (Fintype.card (H ⧸ U.subgroupOf H)) • z a b =
      dd ρ (fun x => ∑ q : H ⧸ U.subgroupOf H, z x (q.out : G)) a b := by
  intro a ha b hb
  have e1 : ∀ q : H ⧸ U.subgroupOf H, z a b = ρ a *ᵥ z b q.out - z (a * b) q.out + z a (b * q.out) := by
    intro q; have := hz a ha b hb _ q.out.2; rw [sub_eq_zero] at this; exact this.symm
  have e2 := sum_shift (fun s => z a s) (fun x hx u hu => hzU a ha x hx u hu) hb
  simp only [dd, mulVec_sum]
  rw [← Finset.card_univ, ← Finset.sum_const, Finset.sum_congr rfl (fun q _ => e1 q), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, e2]
end avg

section cores
variable (ρ : G → Matrix (Fin d) (Fin d) (ZMod l))

theorem cores (H U N : Subgroup G) [N.Normal] (hUH : U ≤ H) (hNU : N ≤ U) [Finite (H ⧸ U.subgroupOf H)]
    (hn : IsUnit ((Nat.card (H ⧸ U.subgroupOf H) : ℕ) : ZMod l))
    (hρ : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b) (hρN : ∀ h ∈ N, ρ h = 1)
    (z : G → G → Fin d → ZMod l) (hz : IsCoc ρ H z)
    (hzN : ∀ a ∈ H, ∀ b ∈ H, ∀ h ∈ N, ∀ h' ∈ N, z (a * h) (b * h') = z a b)
    (y : G → Fin d → ZMod l) (hyN : ∀ a ∈ H, ∀ h ∈ N, y (a * h) = y a)
    (hy : ∀ a ∈ U, ∀ b ∈ U, z a b = dd ρ y a b) :
    ∃ w : G → Fin d → ZMod l, (∀ a ∈ H, ∀ h ∈ N, w (a * h) = w a) ∧ ∀ a ∈ H, ∀ b ∈ H, z a b = dd ρ w a b := by
  classical
  letI := Fintype.ofFinite (H ⧸ U.subgroupOf H)
  have hNH : N ≤ H := hNU.trans hUH
  obtain ⟨c, hc⟩ : ∃ c : ZMod l, c * (Fintype.card (H ⧸ U.subgroupOf H) : ZMod l) = 1 := by
    rw [← Nat.card_eq_fintype_card]
    obtain ⟨u, hu⟩ := hn
    exact ⟨(u⁻¹ : (ZMod l)ˣ), by rw [← hu, Units.inv_mul]⟩
  set n := Fintype.card (H ⧸ U.subgroupOf H)
  set z1 : G → G → Fin d → ZMod l := z - dd ρ y with hz1d
  have hz1 : IsCoc ρ H z1 := isCoc_sub ρ H hz (isCoc_dd_of_map_mul ρ H hρ y)
  have z1U : ∀ a ∈ U, ∀ b ∈ U, z1 a b = 0 := fun a ha b hb => by
    simp only [hz1d, Pi.sub_apply, hy a ha b hb, sub_self]
  have hdy := coboundary_mul_invariant ρ H N hρ hρN hNH hyN
  have z1N : ∀ a ∈ H, ∀ b ∈ H, ∀ h ∈ N, ∀ h' ∈ N, z1 (a * h) (b * h') = z1 a b := fun a ha b hb h hh h' hh' => by
    simp only [hz1d, Pi.sub_apply, hzN a ha b hb h hh h' hh', hdy a ha b hb h hh h' hh']
  set f : G → Fin d → ZMod l := fun x => if x ∈ H then z1 (rep H U x) ((rep H U x)⁻¹ * x) else 0 with hfd
  have hf : ∀ x ∈ H, ∀ u ∈ U, z1 x u = f (x * u) - f x := fun x hx u hu => by
    have hxu : x * u ∈ H := H.mul_mem hx (hUH hu)
    have er : rep H U (x * u) = rep H U x := (rep_eq hx hxu (by simpa using hu)).symm
    have hv := rep_inv_mul (U := U) hx
    have cc := hz1 _ (rep_mem (U := U) hx) _ (hUH hv) _ (hUH hu)
    rw [z1U _ hv _ hu, mulVec_zero, zero_sub, ← mul_assoc, mul_inv_cancel, one_mul] at cc
    simp only [hfd, if_pos hx, if_pos hxu, er]
    simp only [mul_assoc] at cc ⊢
    rw [← sub_eq_zero, ← neg_eq_zero, ← cc]; abel
  have f0 : ∀ u ∈ U, f u = 0 := fun u hu => by
    have hu' := hUH hu
    have hv := rep_inv_mul (U := U) hu'
    have hr : rep H U u ∈ U := by
      have := U.mul_mem hu (U.inv_mem hv); simpa using this
    simp only [hfd, if_pos hu', z1U _ hr _ hv]
  have hfN : ∀ x ∈ H, ∀ h ∈ N, f (x * h) = f x := fun x hx h hh => by
    have hxh : x * h ∈ H := H.mul_mem hx (hNH hh)
    have er : rep H U (x * h) = rep H U x := (rep_eq hx hxh (by simpa using hNU hh)).symm
    have := z1N _ (rep_mem (U := U) hx) _ (H.mul_mem (H.inv_mem (rep_mem (U := U) hx)) hx) 1 (N.one_mem) h hh
    simp only [mul_one] at this
    simp only [hfd, if_pos hx, if_pos hxh, er]
    rw [← mul_assoc]; exact this
  set z2 : G → G → Fin d → ZMod l := z1 + dd ρ f with hz2d
  have hz2 : IsCoc ρ H z2 := isCoc_add ρ H hz1 (isCoc_dd_of_map_mul ρ H hρ f)
  have z2U : ∀ a ∈ H, ∀ u ∈ U, z2 a u = 0 := fun a ha u hu => by
    simp only [hz2d, Pi.add_apply, dd, f0 u hu, mulVec_zero, zero_sub, hf a ha u hu]; abel
  have z2R : ∀ a ∈ H, ∀ b ∈ H, ∀ u ∈ U, z2 a (b * u) = z2 a b := fun a ha b hb u hu => by
    have cc := hz2 a ha b hb u (hUH hu)
    rw [z2U b hb u hu, z2U _ (H.mul_mem ha hb) u hu, mulVec_zero] at cc
    simpa [sub_eq_zero] using cc
  have hdf := coboundary_mul_invariant ρ H N hρ hρN hNH hfN
  have z2N : ∀ a ∈ H, ∀ b ∈ H, ∀ h ∈ N, z2 (a * h) b = z2 a b := fun a ha b hb h hh => by
    have e1 := hdf a ha b hb h hh 1 N.one_mem
    have e2 := z1N a ha b hb h hh 1 N.one_mem
    rw [mul_one] at e1 e2
    simp only [hz2d, Pi.add_apply, e1, e2]
  have hav := avg ρ hz2 z2R
  set Φ : G → Fin d → ZMod l := fun x => ∑ q : H ⧸ U.subgroupOf H, z2 x (q.out : G) with hΦd
  have hΦN : ∀ x ∈ H, ∀ h ∈ N, Φ (x * h) = Φ x := fun x hx h hh => by
    simp only [hΦd, z2N x hx _ (Subtype.property _) h hh]
  refine ⟨c • (Φ - n • f + n • y), fun a ha h hh => ?_, fun a ha b hb => ?_⟩
  · simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, hΦN a ha h hh, hfN a ha h hh, hyN a ha h hh]
  · rw [coboundary_smul₂, coboundary_add₂, coboundary_sub₂, dd_map_nsmul, dd_map_nsmul, ← hav a ha b hb]
    have e : z a b = z2 a b - dd ρ f a b + dd ρ y a b := by
      simp only [hz2d, hz1d, Pi.add_apply, Pi.sub_apply]; abel
    rw [e, ← smul_sub, ← smul_add, ← Nat.cast_smul_eq_nsmul (ZMod l), smul_smul, hc, one_smul]
end cores

end ArtinGaloisProofs.RestrictionInjectiveH2
