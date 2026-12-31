import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AuxiliaryFields.Defs
open ArtinSoluble ArtinAllFields.Gal Filter
open scoped Classical
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.AuxiliaryFields.GrunwaldWang₂
open ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

structure Pre (D : Setting p) (X : Finset ℕ) (M : ℕ) (χ : 𝔾 p → ZMod (p ^ M)) : Prop where
  add : ∀ g ∈ (D.F : Subgroup (𝔾 p)) ⊓ D.E.E, ∀ h ∈ (D.F : Subgroup (𝔾 p)) ⊓ D.E.E, χ (g * h) = χ g + χ h
  cont : IsLocallyConstant fun g : ((D.F : Subgroup (𝔾 p)) ⊓ D.E.E : Subgroup (𝔾 p)) => χ g
  anti : ∀ g ∈ (D.F : Subgroup (𝔾 p)) ⊓ D.E.E, χ (complexConjugation p * g * (complexConjugation p)⁻¹) = -χ g
  unrX : ∀ w ∈ above p X, ∀ g ∈ (D.F : Subgroup (𝔾 p)) ⊓ D.E.E, g ∈ w.I → χ g = 0
  triv : ∀ w ∈ pPlaces p, ∀ g ∈ w.D ⊓ (D.F : Subgroup (𝔾 p)), χ g = 0
  eqZeroOfMemKernel : ∀ g, toAbsoluteGalois p g = 1 → χ g = 0

namespace Pre
variable {D : Setting p} {X : Finset ℕ} {M : ℕ} {χ : 𝔾 p → ZMod (p ^ M)}

theorem map_one (P : Pre D X M χ) : χ 1 = 0 := by
  have h := P.add 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at h
  linear_combination -h

theorem map_inv (P : Pre D X M χ) {g : 𝔾 p} (hg : g ∈ (D.F : Subgroup (𝔾 p)) ⊓ D.E.E) : χ g⁻¹ = -χ g := by
  have h := P.add g hg g⁻¹ (inv_mem hg)
  rw [mul_inv_cancel, P.map_one] at h
  linear_combination -h

theorem map_pow (P : Pre D X M χ) {g : 𝔾 p} (hg : g ∈ (D.F : Subgroup (𝔾 p)) ⊓ D.E.E) (n : ℕ) :
    χ (g ^ n) = n * χ g := by
  induction n with
  | zero => simp [P.map_one]
  | succ n ih =>
    rw [pow_succ, P.add _ (pow_mem hg n) _ hg, ih]
    push_cast
    ring

theorem mem_k {D : Setting p} {x : 𝔾 p} (hx : x ∈ D.L₀) : x ∈ (D.F : Subgroup (𝔾 p)) ⊓ D.E.E :=
  ⟨D.galois.le hx, D.L₀_le_E hx⟩

theorem exists_Γ (P : Pre D X M χ) {x : 𝔾 p} (hx : x ∈ D.L₀) (h1 : χ x = 1) : ∃ y ∈ D.Γ, χ y = 1 := by
  have cx : complexConjugation p * x * (complexConjugation p)⁻¹ ∈ D.L₀ := D.galois.conj_mem _ D.c_mem x hx
  set y₀ := x * (complexConjugation p * x * (complexConjugation p)⁻¹)⁻¹ with hy₀
  have m₀ : y₀ ∈ D.L₀ := mul_mem hx (inv_mem cx)
  have e₀ : eps p y₀ = 1 := by
    rw [hy₀, _root_.map_mul, _root_.map_inv, _root_.map_mul, _root_.map_mul, _root_.map_inv, mul_comm (eps p (complexConjugation p)), mul_assoc,
      mul_inv_cancel, mul_one, mul_inv_cancel]
  have v₀ : χ y₀ = 2 := by
    rw [hy₀, P.add _ (mem_k hx) _ (inv_mem (mem_k cx)), P.map_inv (mem_k cx), P.anti _ (mem_k hx), h1]
    ring
  have odd : Odd (p ^ M) := (Nat.Prime.odd_of_ne_two (Fact.out) (by have := D.B.seven_le; omega)).pow
  obtain ⟨k, hk⟩ := odd
  refine ⟨y₀ ^ (k + 1), D.mem_Γ.2 ⟨pow_mem m₀ _, by rw [_root_.map_pow, e₀, one_pow]⟩, ?_⟩
  rw [P.map_pow (mem_k m₀), v₀]
  have : ((2 * k + 1 : ℕ) : ZMod (p ^ M)) = 0 := by rw [← hk]; exact ZMod.natCast_self _
  push_cast at this ⊢
  linear_combination this

end Pre

def kerField {D : Setting p} {X : Finset ℕ} {M : ℕ} {χ : 𝔾 p → ZMod (p ^ M)} (P : Pre D X M χ) : LimitField p where
  toSubgroup :=
    { carrier := {g | g ∈ (D.F : Subgroup (𝔾 p)) ⊓ D.E.E ∧ χ g = 0}
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by rw [P.add _ ha.1 _ hb.1, ha.2, hb.2, add_zero]⟩
      one_mem' := ⟨one_mem _, P.map_one⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by rw [P.map_inv ha.1, ha.2, neg_zero]⟩ }
  isOpen' := by
    have ho : IsOpen ((((D.F : Subgroup (𝔾 p)) ⊓ D.E.E : Subgroup (𝔾 p))) : Set (𝔾 p)) := D.k.isOpen
    have h := ho.isOpenMap_subtype_val _ (P.cont.isOpen_fiber 0)
    convert h using 1
    ext g
    constructor
    · rintro ⟨hg, h0⟩
      exact ⟨⟨g, hg⟩, h0, rfl⟩
    · rintro ⟨⟨g, hg⟩, h0, rfl⟩
      exact ⟨hg, h0⟩

theorem absorb {D : Setting p} {X X' : Finset ℕ} (G : Guards D X X') {M : ℕ} {χ : 𝔾 p → ZMod (p ^ M)}
    (P : Pre D X M χ) {y : 𝔾 p} (hy : y ∈ D.Γ) (h1 : χ y = 1) :
    ∃ D₁ : Setting p, Further D X X' D₁ ∧ Unr D₁ D₁.F M χ ∧ ∃ φ ∈ D₁.Γ, χ φ = 1 := by
  have fx : IsFixedField (kerField P).toSubgroup := fun g h =>
    ⟨Pre.mem_k (D.mem_Γ.1 (D.fixed_Γ g h)).1, P.eqZeroOfMemKernel g h⟩
  obtain ⟨D', hF, hI, hΓ⟩ := exists_further G fx
  have hF' := hF
  obtain ⟨F', h, -, rfl⟩ := hF'
  have le : ∀ {g}, g ∈ ((D.extend h).F : Subgroup (𝔾 p)) ⊓ (D.extend h).E.E →
      g ∈ (D.F : Subgroup (𝔾 p)) ⊓ D.E.E := fun hg => ⟨h.le hg.1, hg.2⟩
  refine ⟨D.extend h, hF, ⟨fun g hg k hk => P.add g (le hg) k (le hk), ?_, fun g hg => P.anti g (le hg), ?_, ?_⟩, ?_⟩
  · exact P.cont.comp_continuous (continuous_subtype_val.subtype_mk fun g => le g.2)
  · intro w g hg hw
    by_cases hp : w ∈ pPlaces p
    · exact P.triv w hp g ⟨w.I_le_D hw, h.le hg.1⟩
    by_cases hX : w ∈ above p X
    · exact P.unrX w hX g (le hg) hw
    · exact (hI w (by simp [hp, hX]) ⟨hw, hg.1⟩).2
  · exact fun w hw g hg => P.triv w hw g ⟨hg.1, h.le hg.2⟩
  · obtain ⟨x, hx, hxy⟩ := hΓ y hy
    refine ⟨x, hx, ?_⟩
    have xk := Pre.mem_k (D := D) hx.1.1
    have e := P.add x xk (x⁻¹ * y) hxy.1
    rw [mul_inv_cancel_left, h1, hxy.2, add_zero] at e
    exact e.symm

theorem onto_pre_of_char {D : Setting p} {X : Finset ℕ} {M : ℕ}
    (ψ : ((D.F : Subgroup (𝔾 p)) ⊓ D.E.E : Subgroup (𝔾 p)) →ₜ* Multiplicative (ZMod (p ^ M)))
    (hP : ∀ w ∈ pPlaces p, ∀ g (hg : g ∈ (D.F : Subgroup (𝔾 p)) ⊓ D.E.E), g ∈ w.D → ψ ⟨g, hg⟩ = 1)
    (hX : ∀ w ∈ above p X, ∀ g (hg : g ∈ (D.F : Subgroup (𝔾 p)) ⊓ D.E.E), g ∈ w.I → ψ ⟨g, hg⟩ = 1)
    (hQ : ∀ g (hg : g ∈ (D.F : Subgroup (𝔾 p)) ⊓ D.E.E), toAbsoluteGalois p g = 1 → ψ ⟨g, hg⟩ = 1)
    {x : 𝔾 p} (hx : x ∈ (D.F : Subgroup (𝔾 p)) ⊓ D.E.E) (hc : complexConjugation p * x * (complexConjugation p)⁻¹ ∈ (D.F : Subgroup (𝔾 p)) ⊓ D.E.E)
    (h1 : ψ ⟨x, hx⟩ = Multiplicative.ofAdd 1) (h0 : ψ ⟨_, hc⟩ = 1) :
    ∃ χ : 𝔾 p → ZMod (p ^ M), Pre D X M χ ∧ ∃ x ∈ (D.F : Subgroup (𝔾 p)) ⊓ D.E.E, χ x = 1 := by
  have ck : ∀ {g}, g ∈ (D.F : Subgroup (𝔾 p)) ⊓ D.E.E → complexConjugation p * g * (complexConjugation p)⁻¹ ∈ (D.F : Subgroup (𝔾 p)) ⊓ D.E.E :=
    fun hg => D.galois_k.conj_mem _ D.c_mem _ hg
  have cc : ∀ g : 𝔾 p, complexConjugation p * (complexConjugation p * g * (complexConjugation p)⁻¹) * (complexConjugation p)⁻¹ = g := fun g => by
    have sq := complexConjugation_sq₂ (p := p)
    rw [inv_eq_of_mul_eq_one_left sq]
    simp only [← mul_assoc, sq, one_mul]
    rw [mul_assoc, sq, mul_one]
  have nk : ∀ {g}, g ∉ (D.F : Subgroup (𝔾 p)) ⊓ D.E.E → complexConjugation p * g * (complexConjugation p)⁻¹ ∉ (D.F : Subgroup (𝔾 p)) ⊓ D.E.E :=
    fun {g} hg h => hg (cc g ▸ ck h)
  let ψ' : 𝔾 p → ZMod (p ^ M) := fun g => if h : g ∈ (D.F : Subgroup (𝔾 p)) ⊓ D.E.E then (ψ ⟨g, h⟩).toAdd else 0
  have ψe : ∀ {g} (h : g ∈ (D.F : Subgroup (𝔾 p)) ⊓ D.E.E), ψ' g = (ψ ⟨g, h⟩).toAdd := fun h => dif_pos h
  have ψn : ∀ {g}, g ∉ (D.F : Subgroup (𝔾 p)) ⊓ D.E.E → ψ' g = 0 := fun h => dif_neg h
  have ψadd : ∀ {g h}, g ∈ (D.F : Subgroup (𝔾 p)) ⊓ D.E.E → h ∈ (D.F : Subgroup (𝔾 p)) ⊓ D.E.E → ψ' (g * h) = ψ' g + ψ' h := fun hg hh => by
    rw [ψe (mul_mem hg hh), ψe hg, ψe hh, ← toAdd_mul, ← map_mul]
    rfl
  let χ : 𝔾 p → ZMod (p ^ M) := fun g => ψ' g - ψ' (complexConjugation p * g * (complexConjugation p)⁻¹)
  have χz : ∀ {g}, ψ' g = 0 → ψ' (complexConjugation p * g * (complexConjugation p)⁻¹) = 0 → χ g = 0 := fun a b => by
    simp only [χ, a, b, sub_zero]
  refine ⟨χ, ⟨fun g hg h hh => ?_, ?_, fun g hg => ?_, fun w hw g hg hI => ?_, fun w hw g hg => ?_, fun g hg => ?_⟩, x, hx, ?_⟩
  · show ψ' _ - ψ' _ = (ψ' _ - ψ' _) + (ψ' _ - ψ' _)
    rw [show complexConjugation p * (g * h) * (complexConjugation p)⁻¹ = (complexConjugation p * g * (complexConjugation p)⁻¹) * (complexConjugation p * h * (complexConjugation p)⁻¹) by group,
      ψadd hg hh, ψadd (ck hg) (ck hh)]
    ring
  · have e : (fun g : ((D.F : Subgroup (𝔾 p)) ⊓ D.E.E : Subgroup (𝔾 p)) => χ g) = fun g => (ψ g).toAdd - (ψ ⟨_, ck g.2⟩).toAdd := by
      funext g
      simp only [χ, ψe g.2, ψe (ck g.2)]
    rw [e, IsLocallyConstant.iff_continuous]
    refine (continuous_toAdd.comp ψ.continuous).sub (continuous_toAdd.comp (ψ.continuous.comp ?_))
    exact ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  · show ψ' _ - ψ' _ = -(ψ' _ - ψ' _)
    rw [cc]
    ring
  · have hw' : complexConjugation p • w ∈ above p X := by
      obtain ⟨l, hl, e⟩ := hw
      exact ⟨l, hl, by rw [Place.char_smul, e]⟩
    refine χz ?_ ?_
    · rw [ψe hg, hX w hw g hg hI, toAdd_one]
    · rw [ψe (ck hg), hX _ hw' _ (ck hg) (Place.conj_mem_I_smul.2 hI), toAdd_one]
  · have hw' : complexConjugation p • w ∈ pPlaces p := Place.smul_mem_pPlaces.2 hw
    by_cases hk : g ∈ (D.F : Subgroup (𝔾 p)) ⊓ D.E.E
    · refine χz ?_ ?_
      · rw [ψe hk, hP w hw g hk hg.1, toAdd_one]
      · rw [ψe (ck hk), hP _ hw' _ (ck hk) (Place.conj_mem_D_smul.2 hg.1), toAdd_one]
    · exact χz (ψn hk) (ψn (nk hk))
  · have mk : ∀ {g}, toAbsoluteGalois p g = 1 → g ∈ (D.F : Subgroup (𝔾 p)) ⊓ D.E.E := fun h =>
      Pre.mem_k (D.mem_Γ.1 (D.fixed_Γ _ h)).1
    have hg' : toAbsoluteGalois p (complexConjugation p * g * (complexConjugation p)⁻¹) = 1 := by
      rw [map_mul, map_mul, map_inv, hg, mul_one, mul_inv_cancel]
    refine χz ?_ ?_
    · rw [ψe (mk hg), hQ g (mk hg) hg, toAdd_one]
    · rw [ψe (mk hg'), hQ _ (mk hg') hg', toAdd_one]
  · show ψ' _ - ψ' _ = 1
    rw [ψe hx, ψe hc, h1, h0, toAdd_ofAdd, toAdd_one, sub_zero]

theorem Pre.exists_L₀ {D : Setting p} {X : Finset ℕ} {M : ℕ} {χ : 𝔾 p → ZMod (p ^ M)} (P : Pre D X M χ) {x : 𝔾 p}
    (hx : x ∈ (D.F : Subgroup (𝔾 p)) ⊓ D.E.E) (h1 : χ x = 1) : ∃ y ∈ D.L₀, χ y = 1 := by
  have : (D.L₀.toSubgroup.subgroupOf D.F).Normal := ⟨fun x h g => D.galois.conj_mem g g.2 x h⟩
  have xn : x ^ (D.L₀.toSubgroup.relIndex D.F) ∈ D.L₀ := by
    have := Subgroup.pow_index_mem (D.L₀.toSubgroup.subgroupOf D.F) (⟨x, hx.1⟩ : (D.F : Subgroup (𝔾 p)))
    rw [Subgroup.mem_subgroupOf, SubgroupClass.coe_pow] at this
    exact this
  have hcop := D.coprime
  generalize D.L₀.toSubgroup.relIndex D.F = n at xn hcop
  have cop : Nat.Coprime n (p ^ M) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hcop)))
  have : NeZero (p ^ M) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  set u := ZMod.unitOfCoprime n cop
  refine ⟨(x ^ n) ^ (u⁻¹ : (ZMod (p ^ M))ˣ).val.val, pow_mem xn _, ?_⟩
  rw [← pow_mul, P.map_pow hx, h1, mul_one]
  push_cast
  rw [ZMod.natCast_zmod_val]
  have : ((n : ZMod (p ^ M))) = (u : ZMod (p ^ M)) := rfl
  rw [this, Units.mul_inv]


end ArtinAllFields.EF.LocalAtP.AuxiliaryFields.GrunwaldWang₂
