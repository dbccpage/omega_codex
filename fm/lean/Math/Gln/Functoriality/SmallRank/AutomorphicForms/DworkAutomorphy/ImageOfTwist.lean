import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.GrothendieckQuasiUnipotence
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.ChoiceOfPrime
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Teichmuller
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace DworkFamily.CharacterTwistImage
open PolarisedDeformation

section grp
variable {Γ : Type} [Group Γ]

def homImageSubgroup (H : Subgroup G) (f : G → Γ) (hf : IsHom H f) : Subgroup Γ where
  carrier := f '' (H : Set G)
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, H.mul_mem ha hb, hf a ha b hb⟩
  one_mem' := ⟨1, H.one_mem, by
    have := hf 1 H.one_mem 1 H.one_mem
    rw [mul_one] at this
    exact left_eq_mul.1 this⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨a⁻¹, H.inv_mem ha, ?_⟩
    have e1 : f 1 = 1 := by
      have := hf 1 H.one_mem 1 H.one_mem
      rw [mul_one] at this
      exact left_eq_mul.1 this
    have := hf a ha a⁻¹ (H.inv_mem ha)
    rw [mul_inv_cancel, e1] at this
    exact eq_inv_of_mul_eq_one_right this.symm

lemma mem_homImageSubgroup {H : Subgroup G} {f : G → Γ} {hf : IsHom H f} {x : Γ} :
    x ∈ homImageSubgroup H f hf ↔ ∃ a ∈ H, f a = x := Iff.rfl

lemma relIndex_sup_dvd (H Z : Subgroup Γ) (hZ : Z ≤ Subgroup.center Γ) :
    H.relIndex (H ⊔ Z) ∣ Nat.card Z := by
  have : Z.Normal := ⟨fun z hz g => by
    have := (Subgroup.mem_center_iff.1 (hZ hz)) g
    rw [this, mul_inv_cancel_right]; exact hz⟩
  set T := H ⊔ Z with hT
  have nA : (H.subgroupOf T).Normal := ⟨fun a ha t => by
    have ht : (t : Γ) ∈ ((H ⊔ Z : Subgroup Γ) : Set Γ) := t.2
    rw [Subgroup.mul_normal] at ht
    obtain ⟨h, hh, z, hz, e⟩ := ht
    rw [Subgroup.mem_subgroupOf] at ha ⊢
    have e2 : ((t * a * t⁻¹ : T) : Γ) = h * (a : Γ) * h⁻¹ := by
      have c := Subgroup.mem_center_iff.1 (hZ hz)
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      rw [← e, mul_inv_rev]
      have c1 : z * (a : Γ) = a * z := (c a).symm
      calc h * z * a * (z⁻¹ * h⁻¹) = h * (z * a) * z⁻¹ * h⁻¹ := by group
        _ = h * (a * z) * z⁻¹ * h⁻¹ := by rw [c1]
        _ = _ := by group
    rw [e2]
    exact H.mul_mem (H.mul_mem hh ha) (H.inv_mem hh)⟩
  let f : Z →* T ⧸ H.subgroupOf T := (QuotientGroup.mk' _).comp (Subgroup.inclusion le_sup_right)
  have sf : Function.Surjective f := by
    intro q
    obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective _ q
    have ht : (t : Γ) ∈ ((H ⊔ Z : Subgroup Γ) : Set Γ) := t.2
    rw [Subgroup.mul_normal] at ht
    obtain ⟨h, hh, z, hz, e⟩ := ht
    refine ⟨⟨z, hz⟩, ?_⟩
    refine (QuotientGroup.eq_iff_div_mem (N := H.subgroupOf T)).2 ?_
    rw [Subgroup.mem_subgroupOf]
    have c := Subgroup.mem_center_iff.1 (hZ hz)
    have : ((((Subgroup.inclusion le_sup_right ⟨z, hz⟩ : T) / t : T)) : Γ) = h⁻¹ := by
      simp only [div_eq_mul_inv, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inclusion]
      rw [← e]; group
    rw [show ((((Subgroup.inclusion (le_sup_right : Z ≤ T) ⟨z, hz⟩ : T) / t : T)) : Γ) = h⁻¹ from this]
    exact H.inv_mem hh
  exact Subgroup.card_dvd_of_surjective f sf

lemma core_tw {l : ℕ} (hl : l.Prime) (H₁ H₂ Z N : Subgroup Γ) (hZ : Z ≤ Subgroup.center Γ) [Finite Z]
    (nl : ¬ l ∣ Nat.card Z) (h12 : ∀ x ∈ H₁, ∃ z ∈ Z, z * x ∈ H₂) (h21 : ∀ x ∈ H₂, ∃ z ∈ Z, z * x ∈ H₁)
    (hN : N ≤ H₁) (perf : ⁅N, N⁆ = N) (ix : ¬ l ∣ N.relIndex H₁) : N ≤ H₂ ∧ ¬ l ∣ N.relIndex H₂ := by
  have cen : ∀ z ∈ Z, ∀ x : Γ, z * x = x * z := fun z hz x => ((Subgroup.mem_center_iff.1 (hZ hz)) x).symm
  have hN2 : N ≤ H₂ := by
    rw [← perf, Subgroup.commutator_le]
    intro a ha b hb
    obtain ⟨z, hz, za⟩ := h12 a (hN ha)
    obtain ⟨w, hw, wb⟩ := h12 b (hN hb)
    have e : a * b * a⁻¹ * b⁻¹ = (z * a) * (w * b) * (z * a)⁻¹ * (w * b)⁻¹ := by
      have c1 := cen z hz
      have c2 := cen w hw
      symm
      calc (z * a) * (w * b) * (z * a)⁻¹ * (w * b)⁻¹ = z * (a * (w * b) * a⁻¹) * z⁻¹ * (b⁻¹ * w⁻¹) := by group
        _ = (a * (w * b) * a⁻¹) * z * z⁻¹ * (b⁻¹ * w⁻¹) := by rw [c1]
        _ = a * (w * (b * a⁻¹ * b⁻¹)) * w⁻¹ := by group
        _ = a * ((b * a⁻¹ * b⁻¹) * w) * w⁻¹ := by rw [c2]
        _ = _ := by group
    show a * b * a⁻¹ * b⁻¹ ∈ H₂
    rw [e]
    exact H₂.mul_mem (H₂.mul_mem (H₂.mul_mem za wb) (H₂.inv_mem za)) (H₂.inv_mem wb)
  refine ⟨hN2, fun d => ?_⟩
  have le2 : H₂ ≤ H₁ ⊔ Z := fun x hx => by
    obtain ⟨z, hz, e⟩ := h21 x hx
    have : x = z⁻¹ * (z * x) := by group
    rw [this, sup_comm]
    exact Subgroup.mul_mem_sup (Z.inv_mem hz) e
  have e1 := Subgroup.relIndex_mul_relIndex N H₁ (H₁ ⊔ Z) hN le_sup_left
  have e2 := Subgroup.relIndex_mul_relIndex N H₂ (H₁ ⊔ Z) hN2 le2
  have d1 : l ∣ N.relIndex H₁ * H₁.relIndex (H₁ ⊔ Z) := by
    rw [e1, ← e2]; exact Dvd.dvd.mul_right d _
  rcases (Nat.Prime.dvd_mul hl).1 d1 with h | h
  · exact ix h
  · exact nl (h.trans (relIndex_sup_dvd H₁ Z hZ))
end grp

section tw
variable {l n : ℕ} [Fact l.Prime]

def residueUnit₃ (l : ℕ) [Fact l.Prime] : (Ol l)ˣ →* (kl l)ˣ := Units.map (IsLocalRing.residue (Ol l)).toMonoidHom

lemma diagonalRep_const_eq_smul_one {A : Type} [CommRing A] (ζ : G → Aˣ) (g : G) :
    (TensorProductLifting.dg (fun _ : Fin n => ζ) g).val = ((ζ g : Aˣ) : A) • (1 : Matrix (Fin n) (Fin n) A) := by
  rw [TensorProductLifting.diagonalCharacters_val₂, Matrix.smul_one_eq_diagonal]

lemma tw_val {A : Type} [CommRing A] (r : Rep n A) (θ : G → Aˣ) (g : G) :
    (TensorProductLifting.tw r θ g).val = ((θ g : Aˣ) : A) • (r g).val := by
  show (TensorProductLifting.dg (fun _ : Fin n => θ) g * r g).val = _
  rw [Units.val_mul, diagonalRep_const_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]

lemma dg_const_mem_center {A : Type} [CommRing A] (ζ : G → Aˣ) (g : G) :
    TensorProductLifting.dg (fun _ : Fin n => ζ) g ∈ Subgroup.center (GL (Fin n) A) := by
  refine Subgroup.mem_center_iff.2 fun x => Units.ext ?_
  rw [Units.val_mul, Units.val_mul, diagonalRep_const_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

lemma tw_tw {A : Type} [CommRing A] (r : Rep n A) (a b : G → Aˣ) :
    TensorProductLifting.tw (TensorProductLifting.tw r a) b = TensorProductLifting.tw r fun g => a g * b g := by
  funext g
  refine Units.ext ?_
  rw [tw_val, tw_val, tw_val, smul_smul, Units.val_mul, mul_comm]

lemma tw_congr {A : Type} [CommRing A] {H : Subgroup G} (r : Rep n A) {a b : G → Aˣ} (h : ∀ g ∈ H, a g = b g) :
    ∀ g ∈ H, TensorProductLifting.tw r a g = TensorProductLifting.tw r b g := fun g hg => Units.ext (by rw [tw_val, tw_val, h g hg])

lemma iso_tw {A : Type} [CommRing A] {H : Subgroup G} {r r' : Rep n A} (a : G → Aˣ) (h : Iso H r r') :
    Iso H (TensorProductLifting.tw r a) (TensorProductLifting.tw r' a) := by
  obtain ⟨X, hX⟩ := h
  refine ⟨X, fun g hg => ?_⟩
  show TensorProductLifting.dg (fun _ : Fin n => a) g * r' g = X * (TensorProductLifting.dg (fun _ : Fin n => a) g * r g) * X⁻¹
  have c := Subgroup.mem_center_iff.1 (dg_const_mem_center a g) X
  rw [hX g hg]
  calc TensorProductLifting.dg (fun _ : Fin n => a) g * (X * r g * X⁻¹) = (TensorProductLifting.dg (fun _ : Fin n => a) g * X) * r g * X⁻¹ := by
        simp only [mul_assoc]
    _ = X * TensorProductLifting.dg (fun _ : Fin n => a) g * r g * X⁻¹ := by rw [c]
    _ = _ := by simp only [mul_assoc]

lemma irr_tw {A : Type} [Field A] {H : Subgroup G} {r : Rep n A} (a : G → Aˣ) (h : Irr H r) :
    Irr H (TensorProductLifting.tw r a) := fun V hV => h V fun g hg v hv => by
  have := V.smul_mem (((a g)⁻¹ : Aˣ) : A) (hV g hg v hv)
  rw [tw_val, Matrix.smul_mulVec, smul_smul] at this
  simpa using this

lemma red_tw (R : Rep n (Ol l)) (θ : G → (Ol l)ˣ) : red (TensorProductLifting.tw R θ) = TensorProductLifting.tw (red R) fun g => residueUnit₃ l (θ g) := by
  funext g
  refine Units.ext ?_
  rw [tw_val]
  ext i j
  simp [red, tw_val, residueUnit₃]

lemma fin_img {K : Fld} (fK : FiniteDimensional ℚ K) {Q : Type} [Group Q] {ζ : G → Q} (hz : IsHom (Gal K) ζ)
    (s : Sm (Gal K) ζ) : (ζ '' (Gal K : Set G)).Finite := by
  obtain ⟨N, fN, hN⟩ := s
  let M : Fld := K ⊔ N
  have fM : FiniteDimensional ℚ M := inferInstance
  have le : Gal M ≤ Gal K := Gal_anti le_sup_left
  have : (Gal M).FiniteIndex := ⟨by
    rw [show (Gal M).index = _ from (IntermediateField.finrank_eq_fixingSubgroup_index Qb M).symm]
    exact Module.finrank_pos.ne'⟩
  let φ : (Gal K ⧸ (Gal M).subgroupOf (Gal K)) → Q := fun q => ζ (q.out : G)
  refine (Set.finite_range φ).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  refine ⟨QuotientGroup.mk ⟨g, hg⟩, ?_⟩
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul ((Gal M).subgroupOf (Gal K)) (⟨g, hg⟩ : Gal K)
  have hm : ((h : Gal K) : G) ∈ Gal M := Subgroup.mem_subgroupOf.1 h.2
  show ζ (Quotient.out _ : Gal K).1 = _
  have e' : ((QuotientGroup.mk (⟨g, hg⟩ : Gal K) : Gal K ⧸ (Gal M).subgroupOf (Gal K)).out : G) = g * ((h : Gal K) : G) := by
    rw [e]; rfl
  have := hz g hg _ (le hm)
  rw [hN _ (le hm) (Gal_anti le_sup_right hm), mul_one] at this
  rw [← this, ← e']

lemma isCh_of_isHom_of_sm {M : Fld} {a : G → (Ol l)ˣ} (hom : IsHom (Gal M) a) (s : Sm (Gal M) a) : TensorProductLifting.IsCh (Gal M) a := by
  obtain ⟨N, fN, hN⟩ := s
  refine ⟨hom, fun g₀ h₀ => ?_⟩
  have n : {g : G | g₀⁻¹ * g ∈ Gal N} ∈ nhds g₀ :=
    ((isOpen_Gal N).preimage (by fun_prop : Continuous fun g : G => g₀⁻¹ * g)).mem_nhds (by simp)
  refine (continuousWithinAt_const (b := ((a g₀ : Ol l) : Ql l))).congr_of_eventuallyEq ?_ (rfl)
  filter_upwards [mem_nhdsWithin_of_mem_nhds n, self_mem_nhdsWithin] with g hg hm
  have hm' : g₀⁻¹ * g ∈ Gal M := (Gal M).mul_mem ((Gal M).inv_mem h₀) hm
  have := hom g₀ h₀ _ hm'
  rw [mul_inv_cancel_left, hN _ hm' hg, mul_one] at this
  rw [this]

lemma not_dvd_scalars {H : Subgroup G} {ζ : G → (kl l)ˣ} (hc : IsHom H (TensorProductLifting.dg (fun _ : Fin n => ζ)))
    [Finite (homImageSubgroup H _ hc)] : ¬ l ∣ Nat.card (homImageSubgroup H _ hc) := by
  intro d
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' l d
  obtain ⟨g, hg, e⟩ := x.2
  have lp : l.Prime := Fact.out
  have x1 : x ^ l = 1 := orderOf_dvd_iff_pow_eq_one.1 (dvd_of_eq hx)
  have x2 : (x : GL (Fin n) (kl l)) ^ l = 1 := by
    have := congrArg Subtype.val x1
    simpa using this
  by_cases n0 : n = 0
  · subst n0
    have : x = 1 := Subtype.ext (Units.ext (Subsingleton.elim _ _))
    rw [this, orderOf_one] at hx
    exact lp.one_lt.ne hx
  have i0 : Fin n := ⟨0, Nat.pos_of_ne_zero n0⟩
  have z1 : ζ g ^ l = 1 := by
    have := congrArg (fun y : GL (Fin n) (kl l) => y.val i0 i0) x2
    simp only [← e, Units.val_pow_eq_pow_val, TensorProductLifting.diagonalCharacters_val₂, Matrix.diagonal_pow, Matrix.diagonal_apply_eq,
      Units.val_one, Matrix.one_apply_eq] at this
    exact Units.ext (by simpa using this)
  have z2 : ζ g = 1 := Units.ext (frobenius_inj (kl l) l (by
    simpa [frobenius_def] using congrArg Units.val z1))
  have : x = 1 := Subtype.ext (by
    show (x : GL (Fin n) (kl l)) = 1
    rw [← e]
    refine Units.ext ?_
    rw [diagonalRep_const_eq_smul_one, z2]
    simp)
  rw [this, orderOf_one] at hx
  exact lp.one_lt.ne hx
end tw
end DworkFamily.CharacterTwistImage
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace DworkFamily.CharacterTwistImage
open PolarisedDeformation
variable {l n : ℕ} [Fact l.Prime]

lemma isHom_dg_const {H : Subgroup G} {ζ : G → (kl l)ˣ} (hζ : IsHom H ζ) : IsHom H (TensorProductLifting.dg fun _ : Fin n => ζ) :=
  fun a ha b hb => Units.ext (by
    rw [Units.val_mul, diagonalRep_const_eq_smul_one, diagonalRep_const_eq_smul_one, diagonalRep_const_eq_smul_one, hζ a ha b hb, Units.val_mul]
    simp [smul_smul, mul_comm])

lemma tw_hom {H : Subgroup G} {ρ : Rep n (kl l)} {ζ : G → (kl l)ˣ} (hρ : IsHom H ρ) (hζ : IsHom H ζ) :
    IsHom H (TensorProductLifting.tw ρ ζ) := fun a ha b hb => by
  have c := Subgroup.mem_center_iff.1 (dg_const_mem_center (n := n) ζ b) (ρ a)
  show TensorProductLifting.dg (fun _ : Fin n => ζ) (a * b) * ρ (a * b) =
    TensorProductLifting.dg (fun _ : Fin n => ζ) a * ρ a * (TensorProductLifting.dg (fun _ : Fin n => ζ) b * ρ b)
  rw [isHom_dg_const hζ a ha b hb, hρ a ha b hb]
  calc _ = TensorProductLifting.dg (fun _ : Fin n => ζ) a * (TensorProductLifting.dg (fun _ : Fin n => ζ) b * ρ a) * ρ b := by simp only [mul_assoc]
    _ = _ := by rw [← c]; simp only [mul_assoc]

theorem im0_tw {K : Fld} {ρ : Rep n (kl l)} {ζ : G → (kl l)ˣ} (hρ : IsHom (Gal K) ρ) (hζ : IsHom (Gal K) ζ)
    (fin : (ζ '' (Gal K : Set G)).Finite) (h : ImageBigOrPrimeToEll K ρ) : ImageBigOrPrimeToEll K (TensorProductLifting.tw ρ ζ) := by
  have lp : l.Prime := Fact.out
  set c : G → GL (Fin n) (kl l) := TensorProductLifting.dg (fun _ : Fin n => ζ) with hcdef
  have hc : IsHom (Gal K) c := isHom_dg_const hζ
  set Z := homImageSubgroup (Gal K) c hc with hZdef
  have finZ : Finite Z := by
    have : ((Z : Subgroup _) : Set (GL (Fin n) (kl l))).Finite := by
      refine (fin.image fun x : (kl l)ˣ => TensorProductLifting.dg (fun _ : Fin n => fun _ : G => x) (1 : G)).subset ?_
      rintro _ ⟨g, hg, rfl⟩
      refine ⟨ζ g, ⟨g, hg, rfl⟩, Units.ext ?_⟩
      rw [diagonalRep_const_eq_smul_one, hcdef, diagonalRep_const_eq_smul_one]
    exact this.to_subtype
  have nl : ¬ l ∣ Nat.card Z := not_dvd_scalars hc
  have cen : Z ≤ Subgroup.center (GL (Fin n) (kl l)) := by
    rintro _ ⟨g, hg, rfl⟩
    exact dg_const_mem_center ζ g
  have hZn : Z.Normal := ⟨fun z hz g => by
    have := (Subgroup.mem_center_iff.1 (cen hz)) g
    rw [this, mul_inv_cancel_right]; exact hz⟩
  rcases h with big | ⟨U, fU, nU, hU⟩
  · left
    obtain ⟨f, F', N₀, H, H₁, X, a, b, c', d, e, fH, g, h, i, j, k⟩ := big
    have hH₀ : (Gal K ⊓ Gal (cyc l) : Subgroup G) ≤ Gal K := inf_le_left
    have hom' : IsHom (Gal K ⊓ Gal (cyc l) : Subgroup G) (TensorProductLifting.tw ρ ζ) :=
      fun a ha b hb => tw_hom hρ hζ a (hH₀ ha) b (hH₀ hb)
    set H' := homImageSubgroup (Gal K ⊓ Gal (cyc l) : Subgroup G) (TensorProductLifting.tw ρ ζ) hom' with hH'
    set H₂ := H'.map (MulAut.conj X).toMonoidHom with hH₂
    have memH : ∀ x, x ∈ H ↔ ∃ g ∈ (Gal K ⊓ Gal (cyc l) : Subgroup G), ρ g = x := fun x => by
      have : x ∈ (H : Set _) ↔ x ∈ ρ '' ((Gal K ⊓ Gal (cyc l) : Subgroup G) : Set G) := by rw [d]
      simpa using this
    have cj : ∀ y, (MulAut.conj X).toMonoidHom y = X * y * X⁻¹ := fun y => rfl
    have twv : ∀ g, TensorProductLifting.tw ρ ζ g = c g * ρ g := fun g => rfl
    have comm : ∀ g y, X * (c g * y) * X⁻¹ = c g * (X * y * X⁻¹) := fun g y => by
      have := Subgroup.mem_center_iff.1 (dg_const_mem_center (n := n) ζ g) X
      calc _ = (X * c g) * y * X⁻¹ := by simp only [mul_assoc]
        _ = (c g * X) * y * X⁻¹ := by rw [show X * c g = c g * X from this]
        _ = _ := by simp only [mul_assoc]
    have h12 : ∀ x ∈ H₁, ∃ z ∈ Z, z * x ∈ H₂ := by
      intro x hx
      rw [e] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨g, hg, rfl⟩ := (memH y).1 hy
      refine ⟨c g, ⟨g, hH₀ hg, rfl⟩, TensorProductLifting.tw ρ ζ g, ⟨g, hg, rfl⟩, ?_⟩
      rw [cj, cj, twv, comm]
    have h21 : ∀ x ∈ H₂, ∃ z ∈ Z, z * x ∈ H₁ := by
      rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      refine ⟨(c g)⁻¹, Z.inv_mem ⟨g, hH₀ hg, rfl⟩, ?_⟩
      rw [e]
      refine ⟨ρ g, (memH _).2 ⟨g, hg, rfl⟩, ?_⟩
      rw [cj, cj, twv, comm, inv_mul_cancel_left]
    obtain ⟨n2, i2⟩ := core_tw lp H₁ H₂ Z N₀ cen nl h12 h21 g j i
    have fH' : Finite H' := by
      have h3 : ((Z : Set (GL (Fin n) (kl l))) * (H : Set (GL (Fin n) (kl l)))).Finite :=
        Set.Finite.mul (Set.toFinite _) (Set.toFinite _)
      refine (h3.subset ?_).to_subtype
      rintro _ ⟨g, hg, rfl⟩
      exact Set.mul_mem_mul ⟨g, hH₀ hg, rfl⟩ ((memH _).2 ⟨g, hg, rfl⟩)
    refine ⟨f, F', N₀, H', H₂, X, a, b, c', rfl, rfl, fH', n2, fun x hx => ?_, i2, j, k⟩
    obtain ⟨z, hz, m⟩ := h21 x hx
    have : x = z⁻¹ * (z * x) := by group
    rw [this]
    exact Subgroup.mul_mem _ ((le_sup_right : _ ≤ LarsenPink.fix F' ⊔ Subgroup.center _) (cen (Z.inv_mem hz))) (h m)
  · right
    have le : U ≤ U ⊔ Z := le_sup_left
    have fT : Finite (U ⊔ Z : Subgroup (GL (Fin n) (kl l))) := by
      have h3 : ((U : Set (GL (Fin n) (kl l))) * (Z : Set (GL (Fin n) (kl l)))).Finite :=
        Set.Finite.mul (Set.toFinite _) (Set.toFinite _)
      rw [← Subgroup.mul_normal] at h3
      exact h3.to_subtype
    refine ⟨U ⊔ Z, fT, fun d => ?_, fun g hg => ?_⟩
    · have e1 := Subgroup.card_mul_index (U.subgroupOf (U ⊔ Z))
      have e2 : Nat.card (U.subgroupOf (U ⊔ Z)) = Nat.card U :=
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe le).toEquiv
      rw [e2] at e1
      rw [← e1] at d
      rcases (Nat.Prime.dvd_mul lp).1 d with h | h
      · exact nU h
      · exact nl (h.trans (relIndex_sup_dvd U Z cen))
    · have : TensorProductLifting.tw ρ ζ g = c g * ρ g := rfl
      rw [this, sup_comm]
      exact Subgroup.mul_mem_sup ⟨g, hg, rfl⟩ (hU g hg)
end DworkFamily.CharacterTwistImage
end
end
