import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.CyclicExtension
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R ArtinGalois.ReciprocityTheoremAssembly
noncomputable section
namespace ArtinGaloisProofs.r15_1a
variable {p : ℕ} [Fact p.Prime]

theorem mem_K_extension_iff {D D' : Setting p} (hE : Ext D D') {x : 𝔾 p} : x ∈ D'.K ↔ x ∈ D.K ∧ x ∈ D'.F := by
  rw [hE.K]; exact Iff.rfl

theorem K'le {D D' : Setting p} (hE : Ext D D') : D'.K ≤ D.K := fun _ h => ((mem_K_extension_iff hE).1 h).1

theorem mem_F_iff_of_cuts {D D' : Setting p} {f : ℕ} {C : Cyc D.F f} (hC : C.Cuts D'.F) {x : 𝔾 p} (hx : x ∈ D.F) :
    x ∈ D'.F ↔ C.π ⟨x, hx⟩ = 1 := hC.2 ⟨x, hx⟩

theorem unram {D D' : Setting p} (hE : Ext D D') {f : ℕ} {C : Cyc D.F f} (hC : C.Cuts D'.F) {w : Place p}
    (hu : C.Unr w) : w.Unram D.K D'.K := by
  intro x hx
  have hF : x ∈ D.F := D.K_le_F hx.2
  exact (mem_K_extension_iff hE).2 ⟨hx.2, (mem_F_iff_of_cuts hC hF).2 (hu ⟨x, hF⟩ hx.1)⟩

theorem mem_K_of_split {D : Setting p} {w : Place p} (hw : Spl D w) {x : 𝔾 p} (hD : x ∈ w.D) (hF : x ∈ D.F) : x ∈ D.K :=
  D.K1_le_K (hw.2 ⟨hD, hF⟩)


theorem frob {D D' : Setting p} (hE : Ext D D') {n : ℕ} {C : Cyc D.F (p ^ n)} (hC : C.Cuts D'.F) {w : Place p}
    (hw : Spl D w) (hin : C.Inert w) {g : 𝔾 p} (hg : w.IsFrob D.K g) :
    w.IsFrob D'.K (g ^ p ^ n) ∧ w.resDeg D'.K = p ^ n * w.resDeg D.K := by
  have hgF : g ∈ D.F := D.K_le_F hg.1
  set a := C.π ⟨g, hgF⟩
  let H : Subgroup (𝔾 p) := ((Subgroup.zpowers a).comap C.π).map D.F.toSubgroup.subtype
  have hHo : IsOpen (H : Set (𝔾 p)) := by
    have h1 : IsOpen ((C.π.ker.map D.F.toSubgroup.subtype : Subgroup (𝔾 p)) : Set (𝔾 p)) := by
      rw [Subgroup.coe_map]
      exact D.F.isOpen.isOpenMap_subtype_val _ C.opn
    refine Subgroup.isOpen_mono ?_ h1
    exact Subgroup.map_mono (fun x hx => by
      simp only [Subgroup.mem_comap, MonoidHom.mem_ker.1 hx]; exact one_mem _)
  have hHc : IsClosed (H : Set (𝔾 p)) := Subgroup.isClosed_of_isOpen _ hHo
  have memH : ∀ x (hx : x ∈ D.F), C.π ⟨x, hx⟩ ∈ Subgroup.zpowers a → x ∈ H :=
    fun x hx h => ⟨⟨x, hx⟩, h, rfl⟩
  have hDle : w.D ⊓ D.K ≤ H := by
    refine hg.D_le hHc (fun x hx => ?_) (memH g hgF (Subgroup.mem_zpowers a))
    have hF : x ∈ D.F := D.K_le_F hx.2
    refine memH x hF ?_
    rw [hin.1 ⟨x, hF⟩ hx.1]; exact one_mem _
  have htop : ∀ b, b ∈ Subgroup.zpowers a := by
    intro b
    obtain ⟨x, hxD, hx⟩ := hin.2 b
    obtain ⟨y, hy, e⟩ := hDle ⟨hxD, mem_K_of_split hw hxD x.2⟩
    have : y = x := Subtype.ext e
    subst this
    rw [← hx]; exact hy
  have hord : orderOf a = p ^ n := by
    rw [orderOf_eq_card_of_forall_mem_zpowers htop, Nat.card_eq_fintype_card]
    have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    simp [ZMod.card]
  have hL : D'.K ≤ D.K := K'le hE
  have hu := unram hE hC hin.1
  have hpm : ∀ m : ℕ, g ^ m ∈ D'.K ↔ p ^ n ∣ m := by
    intro m
    have hm : g ^ m ∈ D.F := pow_mem hgF m
    rw [mem_K_extension_iff hE, mem_F_iff_of_cuts hC hm]
    have : C.π ⟨g ^ m, hm⟩ = a ^ m := by
      rw [← map_pow]; rfl
    rw [this, ← orderOf_dvd_iff_pow_eq_one, hord]
    exact ⟨fun h => h.2, fun h => ⟨pow_mem hg.1 m, h⟩⟩
  have hri : D'.K.toSubgroup.relIndex (w.D ⊓ D.K) = p ^ n :=
    Nat.dvd_antisymm (((hg.pow_mem_iff hL hu) _).1 ((hpm _).2 dvd_rfl))
      ((hpm _).1 (((hg.pow_mem_iff hL hu) _).2 dvd_rfl))
  have h1 := hg.pow hL hu
  rw [hri] at h1
  refine ⟨h1, ?_⟩
  rw [Place.Aux.resDeg_eq hg hL hu (hg.pow_mem_iff hL hu), hri, mul_comm]

theorem pow_dvd_norm_sub_one {D D' : Setting p} {n : ℕ} {w : Place p} (hw : Spl D w) {g : 𝔾 p} (hg : g ∈ D.K)
    (hg' : w.IsFrob D'.K (g ^ p ^ n)) : (p : ℤ_[p]) ^ n ∣ w.norm D'.K - 1 := by
  have h1 := Place.IsFrob.eps_mul_norm hw.1.2 hg'
  have h2 : PadicInt.toZMod (eps p g : ℤ_[p]) = 1 := D.eps_K g hg
  have h3 : (p : ℤ_[p]) ∣ (eps p g : ℤ_[p]) - 1 := by
    have : (eps p g : ℤ_[p]) - 1 ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, h2, map_one, sub_self]
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at this
    exact this
  have h4 := dvd_sub_pow_of_dvd_sub h3 n
  rw [one_pow] at h4
  rw [map_pow, Units.val_pow_eq_pow_val] at h1
  have e : w.norm D'.K - 1 = -(w.norm D'.K) * (((eps p g : ℤ_[p])) ^ p ^ n - 1) := by
    linear_combination h1
  rw [e]
  exact Dvd.dvd.mul_left ((pow_dvd_pow _ (Nat.le_succ n)).trans h4) _

theorem exists_smul_eq_of_inert {D D' : Setting p} (hE : Ext D D') {f : ℕ} {C : Cyc D.F f} (hC : C.Cuts D'.F) {w : Place p}
    (hw : Spl D w) (hin : C.Inert w) {τ : 𝔾 p} (hτ : τ ∈ D.K) : ∃ h ∈ D'.K, τ • w = h • w := by
  have hτF : τ ∈ D.F := D.K_le_F hτ
  obtain ⟨x, hxD, hx⟩ := hin.2 (C.π ⟨τ, hτF⟩)
  have hxK : (x : 𝔾 p) ∈ D.K := mem_K_of_split hw hxD x.2
  refine ⟨τ * (x : 𝔾 p)⁻¹, (mem_K_extension_iff hE).2 ⟨mul_mem hτ (inv_mem hxK), ?_⟩, ?_⟩
  · have hm : τ * (x : 𝔾 p)⁻¹ ∈ D.F := mul_mem hτF (inv_mem x.2)
    rw [mem_F_iff_of_cuts hC hm]
    have : (⟨τ * (x : 𝔾 p)⁻¹, hm⟩ : D.F.toSubgroup) = ⟨τ, hτF⟩ * x⁻¹ := rfl
    rw [this, map_mul, map_inv, hx, mul_inv_cancel]
  · rw [mul_smul, (Place.mem_D).1 (inv_mem hxD)]

theorem resDeg_eq {D D' : Setting p} (hE : Ext D D') {w : Place p}
    (hle : w.D ⊓ D.K.toSubgroup ≤ (w.D ⊓ D'.K.toSubgroup) ⊔ w.I) :
    w.resDeg D'.K = 1 * w.resDeg D.K := by
  rw [one_mul]
  have hKK : D'.K.toSubgroup ≤ D.K.toSubgroup := fun x hx => K'le hE hx
  have h : w.D ⊓ D'.K.toSubgroup ⊔ w.I = w.D ⊓ D.K.toSubgroup ⊔ w.I :=
    le_antisymm (sup_le_sup_right (inf_le_inf_left _ hKK) _) (sup_le hle le_sup_right)
  unfold Place.resDeg
  rw [h]

theorem resDeg_split {D D' : Setting p} (hE : Ext D D') {f : ℕ} {C : Cyc D.F f} (hC : C.Cuts D'.F) {v : Place p}
    (hv : C.Split v) : v.resDeg D'.K = 1 * v.resDeg D.K := by
  refine resDeg_eq hE fun x hx => Subgroup.mem_sup_left ⟨hx.1, (mem_K_extension_iff hE).2 ⟨hx.2, ?_⟩⟩
  have hF : x ∈ D.F := D.K_le_F hx.2
  exact (mem_F_iff_of_cuts hC hF).2 (hv ⟨x, hF⟩ hx.1)

theorem resDeg_tot {D D' : Setting p} (hE : Ext D D') {f : ℕ} {C : Cyc D.F f} (hC : C.Cuts D'.F) {z : Place p}
    (hz : Spl D z) (ht : C.TotRam z) : z.resDeg D'.K = 1 * z.resDeg D.K := by
  refine resDeg_eq hE fun x hx => ?_
  have hF : x ∈ D.F := D.K_le_F hx.2
  obtain ⟨ι, hιI, hι⟩ := ht (C.π ⟨x, hF⟩)
  have hιK : (ι : 𝔾 p) ∈ D.K := mem_K_of_split hz (Place.I_le_D z hιI) ι.2
  have hm : x * (ι : 𝔾 p)⁻¹ ∈ D.F := mul_mem hF (inv_mem ι.2)
  have e : x = (x * (ι : 𝔾 p)⁻¹) * ι := by group
  rw [e]
  refine Subgroup.mul_mem_sup (Subgroup.mem_inf.2 ⟨z.D.mul_mem hx.1 (z.D.inv_mem (Place.I_le_D z hιI)),
    (mem_K_extension_iff hE).2 ⟨D.K.mul_mem hx.2 (D.K.inv_mem hιK), ?_⟩⟩) hιI
  rw [mem_F_iff_of_cuts hC hm]
  have : (⟨x * (ι : 𝔾 p)⁻¹, hm⟩ : D.F.toSubgroup) = ⟨x, hF⟩ * ι⁻¹ := rfl
  rw [this, map_mul, map_inv, hι, mul_inv_cancel]

theorem not_mem_R_of_split {D : Setting p} {w : Place p} (hw : Spl D w) : w ∉ D.R := by
  intro hR
  obtain ⟨φ, hφ⟩ := Place.exists_isFrob D.K w
  have h1 := D.R_ω w hR φ hφ
  have h2 : φ ∈ D.K1 := hw.2 ⟨hφ.mem_D, D.K_le_F hφ.1⟩
  have h3 := (D.mem_Kω.1 (D.K1_le_Kω h2)).2
  rw [h3] at h1
  exact absurd h1 (by decide)

theorem not_mem_badPlaces_of_split {D D' : Setting p} (hE : Ext D D') {w : Place p} (hw : Spl D w) : w ∉ D'.pR := by
  rintro (h | h)
  · exact hw.1.2 h
  · rw [hE.R] at h; exact not_mem_R_of_split hw h

theorem conj_mem_K_extension_iff {D D' : Setting p} (hE : Ext D D') {f : ℕ} {C : Cyc D.F f} (hC : C.Cuts D'.F) {τ : 𝔾 p}
    (hτ : τ ∈ D.K) (x : 𝔾 p) : τ * x * τ⁻¹ ∈ D'.K ↔ x ∈ D'.K := by
  have hτF : τ ∈ D.F := D.K_le_F hτ
  rw [mem_K_extension_iff hE, mem_K_extension_iff hE]
  have hK : τ * x * τ⁻¹ ∈ D.K ↔ x ∈ D.K := Place.Aux.conj_iff (K := D.K.toSubgroup) hτ x
  rw [hK]
  refine and_congr_right fun hx => ?_
  have hxF : x ∈ D.F := D.K_le_F hx
  have hm : τ * x * τ⁻¹ ∈ D.F := mul_mem (mul_mem hτF hxF) (inv_mem hτF)
  rw [mem_F_iff_of_cuts hC hm, mem_F_iff_of_cuts hC hxF]
  have : (⟨τ * x * τ⁻¹, hm⟩ : D.F.toSubgroup) = ⟨τ, hτF⟩ * ⟨x, hxF⟩ * ⟨τ, hτF⟩⁻¹ := rfl
  rw [this, map_mul, map_mul, map_inv, mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]

theorem conjFrob {D D' : Setting p} (hE : Ext D D') {f : ℕ} {C : Cyc D.F f} (hC : C.Cuts D'.F) {w : Place p}
    (hw : Spl D w) (hin : C.Inert w) {τ : 𝔾 p} (hτ : τ ∈ D.K) {g' : 𝔾 p} (hg' : w.IsFrob D'.K g') :
    ∃ h ∈ D'.K, ∃ ι ∈ (h • w).I ⊓ D'.K.toSubgroup, τ * g' * τ⁻¹ = (h * g' * h⁻¹) * ι ∧ h • w ∉ D'.pR := by
  obtain ⟨h, hh, e⟩ := exists_smul_eq_of_inert hE hC hw hin hτ
  have hc := hg'.conj (conj_mem_K_extension_iff hE hC hτ)
  rw [e] at hc
  have hs := hg'.smul hh
  refine ⟨h, hh, _, (hs.isFrob_iff).1 hc, by group, ?_⟩
  rintro (h1 | h1)
  · exact hw.1.2 (by simpa [pPlaces] using h1)
  · have h2 := D'.R_primeSet.stable h⁻¹ (D'.F.inv_mem ((mem_K_extension_iff hE).1 hh).2) _ h1
    rw [smul_smul, inv_mul_cancel, one_smul] at h2
    exact not_mem_badPlaces_of_split hE hw (Or.inr h2)

theorem mem_levelKer (D : Setting p) {S : Set (Place p)} {w : Place p} (hw : w ∉ S) {x : 𝔾 p}
    (hx : x ∈ w.I ⊓ D.K.toSubgroup) : x ∈ D.levelKer S :=
  Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right (Subgroup.le_topologicalClosure _
    (Subgroup.subset_closure ⟨w, hw, 1, one_mem _, x, hx, by simp⟩)))

end ArtinGaloisProofs.r15_1a
