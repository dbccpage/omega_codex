import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Axioms
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.GroupDatum
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedGroups.TransferTransport

namespace PadicSections
namespace G
namespace UnramifiedCharacterTransfer

open Subgroup

def ur {G : Type} [Group G] {l r : ℕ} (c : Fin r → G) (H : Subgroup G)
    (ch : H →* Multiplicative (ZMod l)) : Prop :=
  ∀ (i : Fin r) (w : G), sdEval H ch (placeElement₂ H (c i) w) = 0

section
variable {G : Type} [Group G]

theorem sInf_pow_mem_subgroup_dvd (K : Subgroup G) (y : G) (m : ℕ) (hm : y ^ m ∈ K) (hm1 : 1 ≤ m) :
    sInf {e : ℕ | 1 ≤ e ∧ y ^ e ∈ K} ∈ {e : ℕ | 1 ≤ e ∧ y ^ e ∈ K} ∧
      sInf {e : ℕ | 1 ≤ e ∧ y ^ e ∈ K} ∣ m := by
  have hne : ({e : ℕ | 1 ≤ e ∧ y ^ e ∈ K} : Set ℕ).Nonempty := ⟨m, hm1, hm⟩
  have hmem := Nat.sInf_mem hne
  refine ⟨hmem, ?_⟩
  set e0 := sInf {e : ℕ | 1 ≤ e ∧ y ^ e ∈ K}
  obtain ⟨he1, he⟩ := hmem
  have hsplit : y ^ m = (y ^ e0) ^ (m / e0) * y ^ (m % e0) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have hr : y ^ (m % e0) ∈ K := by
    have : y ^ (m % e0) = ((y ^ e0) ^ (m / e0))⁻¹ * y ^ m := by
      rw [hsplit, inv_mul_cancel_left]
    rw [this]
    exact K.mul_mem (K.inv_mem (K.pow_mem he _)) hm
  by_contra hnd
  have hpos : 1 ≤ m % e0 := by
    rcases Nat.eq_zero_or_pos (m % e0) with h | h
    · exact absurd (Nat.dvd_of_mod_eq_zero h) hnd
    · exact h
  have := Nat.sInf_le (show m % e0 ∈ {e : ℕ | 1 ≤ e ∧ y ^ e ∈ K} from ⟨hpos, hr⟩)
  have := Nat.mod_lt m (show 0 < e0 by omega)
  omega

theorem conj_eq (t w c : G) (e n : ℕ) :
    t⁻¹ * (w * c ^ e * w⁻¹) ^ n * t = (t⁻¹ * w * c * (t⁻¹ * w)⁻¹) ^ (e * n) := by
  rw [conj_pow, conj_pow, ← pow_mul]
  simp only [mul_inv_rev, inv_inv, mul_assoc]

end

theorem transfer_one_of {X : Type} [Group X] {M : Type} [CommGroup M] (K : Subgroup X) [K.FiniteIndex] (ϕ : K →* M) (g : X)
    (h : ∀ (t : X) (n : ℕ) (hm : t⁻¹ * g ^ n * t ∈ K), ϕ ⟨_, hm⟩ = 1) :
    MonoidHom.transfer ϕ g = 1 := by
  classical
  let _ := fintypeOfIndexNeZero (FiniteIndex.index_ne_zero (H := K))
  rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot]
  exact Finset.prod_eq_one fun q _ => h _ _ _

theorem transfer_open {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    {M : Type} [CommGroup M] [Finite M] (K : Subgroup X) [K.FiniteIndex] (hK : IsOpen (K : Set X)) (ϕ : K →* M)
    (hϕ : IsOpen (ϕ.ker : Set K)) : IsOpen ((MonoidHom.transfer ϕ).ker : Set X) := by
  classical
  set N : Subgroup X := ϕ.ker.map K.subtype
  have hNo : IsOpen (N : Set X) := by
    have : (N : Set X) = Subtype.val '' (ϕ.ker : Set K) := by
      ext x; simp [N]
    rw [this]; exact hK.isOpenMap_subtype_val _ hϕ
  have : ϕ.ker.FiniteIndex := inferInstance
  have hNi : N.FiniteIndex := by
    constructor
    rw [← relIndex_mul_index (show N ≤ K from map_subtype_le _)]
    have : N.relIndex K = ϕ.ker.index := by
      rw [relIndex]
      congr 1
      ext y
      simp only [Subgroup.mem_subgroupOf, N, Subgroup.mem_map, MonoidHom.mem_ker]
      constructor
      · rintro ⟨z, hz, hzy⟩
        have : z = y := Subtype.ext hzy
        rw [← this]; exact hz
      · intro h; exact ⟨y, h, rfl⟩
    rw [this]
    exact mul_ne_zero FiniteIndex.index_ne_zero FiniteIndex.index_ne_zero
  have hCo : IsOpen (N.normalCore : Set X) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _
      (N.normalCore_isClosed (Subgroup.isClosed_of_isOpen N hNo))
  refine Subgroup.isOpen_mono (H₁ := N.normalCore) ?_ hCo
  intro x hx
  rw [MonoidHom.mem_ker]
  refine transfer_one_of K ϕ x fun t n hm => ?_
  have h1 : t⁻¹ * x ^ n * t ∈ N := by
    have := (N.normalCore.pow_mem hx n)
    have := N.normalCore_le ((Subgroup.normalCore_normal N).conj_mem _ this t⁻¹)
    simpa using this
  obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.1 h1
  have he : (⟨_, hm⟩ : K) = y := Subtype.ext (by simpa using hyx.symm)
  rw [he]; exact hy

section
variable {G : Type} [Group G] {M : Type} [CommGroup M]

noncomputable def cor {K H : Subgroup G} (hle : K ≤ H) [(K.subgroupOf H).FiniteIndex] (ch : K →* M) :
    H →* M :=
  MonoidHom.transfer (ch.comp (subgroupOfEquivOfLe hle).toMonoidHom)

theorem cor_trans {K H₁ H : Subgroup G} (h1 : K ≤ H₁) (h2 : H₁ ≤ H) (h12 : K ≤ H)
    [(K.subgroupOf H).FiniteIndex] [(H₁.subgroupOf H).FiniteIndex] [(K.subgroupOf H₁).FiniteIndex]
    (ch : K →* M) : cor h12 ch = cor h2 (cor h1 ch) := by
  set f : H₁.subgroupOf H ≃* H₁ := subgroupOfEquivOfLe h2
  have hle' : K.subgroupOf H ≤ H₁.subgroupOf H := fun x hx => h1 hx
  have hK : ∀ x : H₁.subgroupOf H, f x ∈ K.subgroupOf H₁ ↔ x ∈ (K.subgroupOf H).subgroupOf (H₁.subgroupOf H) := by
    intro x; simp [Subgroup.mem_subgroupOf, f]
  have : ((K.subgroupOf H).subgroupOf (H₁.subgroupOf H)).FiniteIndex :=
    TransferUnderIsomorphism.finiteIndex_of f.symm (K.subgroupOf H₁) _ (fun x => by
      rw [← hK, MulEquiv.apply_symm_apply])
  ext g
  unfold cor
  rw [TransferViaSection.transfer_trans hle']
  refine congrArg (fun φ => MonoidHom.transfer φ g) ?_
  ext y
  simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom]
  symm
  refine TransferUnderIsomorphism.transfer_eq f _ _ hK _ _ (fun x => ?_) y
  rfl

theorem unramified_transfer {G : Type} [Group G] {l r : ℕ} (c : Fin r → G) {K H : Subgroup G} (hle : K ≤ H)
    [(K.subgroupOf H).FiniteIndex] (χ : K →* Multiplicative (ZMod l)) (hχ : ur c K χ) :
    ur c H (cor hle χ) := by
  unfold cor
  intro i w
  unfold sdEval
  split_ifs with hx
  swap; · rfl
  rw [transfer_one_of]
  · rfl
  intro t n hm
  set u : G := (t : G)⁻¹ * w
  set y : G := u * c i * u⁻¹
  set e := sInf {e : ℕ | 1 ≤ e ∧ w * c i ^ e * w⁻¹ ∈ H}
  have hel : (((t⁻¹ * (⟨placeElement₂ H (c i) w, hx⟩ : H) ^ n * t : H)) : G) = y ^ (e * n) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow]
    exact conj_eq _ _ _ _ _
  have hmK : y ^ (e * n) ∈ K := by rw [← hel]; exact hm
  show χ ⟨_, _⟩ = 1
  have hsub : (⟨((t⁻¹ * (⟨placeElement₂ H (c i) w, hx⟩ : H) ^ n * t : H) : G), hm⟩ : K) = ⟨y ^ (e * n), hmK⟩ :=
    Subtype.ext hel
  rw [hsub]
  rcases Nat.eq_zero_or_pos (e * n) with h0 | hpos
  · have : (⟨y ^ (e * n), hmK⟩ : K) = 1 := Subtype.ext (by simp [h0])
    rw [this, map_one]
  obtain ⟨⟨he1, he0⟩, hd⟩ := sInf_pow_mem_subgroup_dvd K y (e * n) hmK hpos
  set e0 := sInf {e : ℕ | 1 ≤ e ∧ y ^ e ∈ K}
  obtain ⟨q, hq⟩ := hd
  have hχ0 := hχ i u
  have hset : {e : ℕ | 1 ≤ e ∧ u * c i ^ e * u⁻¹ ∈ K} = {e : ℕ | 1 ≤ e ∧ y ^ e ∈ K} := by
    ext m; simp only [Set.mem_ofPred_eq, y, conj_pow]
  have hpl : placeElement₂ K (c i) u = y ^ e0 := by
    unfold placeElement₂; rw [hset, conj_pow]
  unfold sdEval at hχ0
  rw [dif_pos (hpl ▸ he0)] at hχ0
  have h1 : χ ⟨y ^ e0, he0⟩ = 1 := by
    have : χ ⟨placeElement₂ K (c i) u, hpl ▸ he0⟩ = 1 := by
      rw [← ofAdd_toAdd (χ _), hχ0]; rfl
    rw [← this]; congr 1; exact Subtype.ext hpl.symm
  have : (⟨y ^ (e * n), hmK⟩ : K) = (⟨y ^ e0, he0⟩ : K) ^ q := Subtype.ext (by
    simp only [Subgroup.coe_pow]; rw [hq, pow_mul])
  rw [this, map_pow, h1, one_pow]


end

end UnramifiedCharacterTransfer
end G
end PadicSections
