import Gln.ArtinConjecture.GaloisFields.Families.DatumExistence.AxisStatement
set_option autoImplicit false
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal cyc)

namespace ArtinGaloisProofs.F0J_mu

lemma mem_gal {k : Fld} {g : AbsGaloisRat} : g ∈ Gal k ↔ ∀ x ∈ k, g x = x :=
  IntermediateField.mem_fixingSubgroup_iff k g

lemma gal_sup (A B : Fld) : Gal (A ⊔ B) = Gal A ⊓ Gal B :=
  IntermediateField.fixingSubgroup_sup

lemma le_of_gal_le {A B : Fld} (h : Gal B ≤ Gal A) : A ≤ B := by
  have h1 := InfiniteGalois.fixedField_fixingSubgroup (k := ℚ) (K := Qb) B
  rw [← h1]
  intro x hx g
  exact mem_gal.1 (h g.2) x hx

lemma cyc_fd (e : ℕ) (he : e ≠ 0) : FiniteDimensional ℚ (cyc e) := by
  have hf : {z : Qb | z ^ e = 1}.Finite := by
    refine (Polynomial.nthRootsFinset e (1 : Qb)).finite_toSet.subset ?_
    intro z hz
    exact (Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero he) (1 : Qb)).2 hz
  have : Finite {z : Qb | z ^ e = 1} := hf.to_subtype
  exact IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)

lemma cyc_mono {a b : ℕ} (h : a ∣ b) : cyc a ≤ cyc b := by
  refine IntermediateField.adjoin.mono ℚ _ _ ?_
  intro z (hz : z ^ a = 1)
  obtain ⟨c, rfl⟩ := h
  show z ^ (a * c) = 1
  rw [pow_mul, hz, one_pow]

lemma fix_cyc {e : ℕ} [NeZero e] {ζ : Qb} (hζ : IsPrimitiveRoot ζ e) {g : AbsGaloisRat} (hg : g ζ = ζ) :
    g ∈ Gal (cyc e) := by
  have : cyc e ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    intro z (hz : z ^ e = 1)
    obtain ⟨i, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    rintro ⟨f, hf⟩
    have hs : Subgroup.zpowers g ≤ MulAction.stabilizer AbsGaloisRat (ζ ^ i) := by
      rw [Subgroup.zpowers_le, MulAction.mem_stabilizer_iff]
      show g (ζ ^ i) = ζ ^ i
      rw [map_pow, hg]
    exact hs hf
  exact mem_gal.2 fun x hx => this hx ⟨g, Subgroup.mem_zpowers g⟩

lemma mem_cyc {e : ℕ} {z : Qb} (h : z ^ e = 1) : z ∈ cyc e :=
  IntermediateField.subset_adjoin ℚ _ h

section
variable {p : ℕ} [hp : Fact p.Prime]

lemma pow_sub_one_fix (g : AbsGaloisRat) : g ^ (p - 1) ∈ Gal (cyc p) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb p
  refine fix_cyc hζ ?_
  rw [← hζ.autToPow_spec ℚ (g ^ (p - 1)), map_pow, ZMod.units_pow_card_sub_one_eq_one, Units.val_one]
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  rw [ZMod.val_one, pow_one]

lemma pow_p_fix {n : ℕ} {ζ : Qb} (hζ : IsPrimitiveRoot ζ (p ^ (n + 2))) {h : AbsGaloisRat}
    (h1 : h ∈ Gal (cyc (p ^ (n + 1)))) : (h ^ p) ζ = ζ := by
  have h0 : ζ ≠ 0 := hζ.ne_zero (pow_ne_zero _ hp.out.ne_zero)
  have hq : h (ζ ^ p) = ζ ^ p := by
    refine mem_gal.1 h1 _ (mem_cyc ?_)
    rw [← pow_mul, ← pow_succ']
    exact hζ.pow_eq_one
  have he : h (h ζ / ζ) = h ζ / ζ := by
    refine mem_gal.1 h1 _ (cyc_mono (dvd_pow_self p (Nat.succ_ne_zero n)) (mem_cyc ?_))
    rw [div_pow, ← map_pow, hq, div_self (pow_ne_zero _ h0)]
  have key : ∀ i : ℕ, (h ^ i) ζ = (h ζ / ζ) ^ i * ζ := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, he, pow_succ, mul_assoc,
        div_mul_cancel₀ _ h0]
  rw [key, div_pow, ← map_pow, hq, div_self (pow_ne_zero _ h0), one_mul]

lemma eq_zpowers {k : ℕ} (h2 : p ≠ 2) {y x : (ZMod (p ^ k))ˣ} (hy : y ≠ 1) (hyp : y ^ p = 1)
    (hx : x ^ p = 1) : x ∈ Subgroup.zpowers y := by
  classical
  have := ZMod.isCyclic_units_of_prime_pow p hp.out h2 k
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hc : Nat.card (Subgroup.zpowers y) = p := by
    rw [Nat.card_zpowers, orderOf_eq_prime hyp hy]
  have hs : (Finset.univ.filter fun z => z ∈ Subgroup.zpowers y) ⊆
      Finset.univ.filter fun z : (ZMod (p ^ k))ˣ => z ^ p = 1 := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hyp, one_zpow]
  have he := Finset.eq_of_subset_of_card_le hs (by
    refine le_trans (IsCyclic.card_pow_eq_one_le hp.out.pos) ?_
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact hc.ge)
  have hm : x ∈ Finset.univ.filter fun z : (ZMod (p ^ k))ˣ => z ^ p = 1 := by simp [hx]
  rw [← he] at hm
  simpa using hm

lemma step (h2 : p ≠ 2) (n : ℕ) (L : Fld) (hL : FiniteDimensional ℚ L)
    (hc : cyc (p ^ (n + 1)) ≤ cyc p ⊔ L) :
    ∃ F2 : Fld, (F2 = L ∨ ArtinGalois.Data.CycExt p L F2) ∧ cyc (p ^ (n + 2)) ≤ cyc p ⊔ F2 := by
  have : NeZero (p ^ (n + 2)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (p ^ (n + 2))
  let φ : AbsGaloisRat →* (ZMod (p ^ (n + 2)))ˣ := hζ.autToPow ℚ
  have hφ : ∀ g : AbsGaloisRat, g ζ = ζ → φ g = 1 := by
    intro g hg
    apply Units.ext
    apply ZMod.val_injective
    refine hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_
    show ζ ^ (hζ.autToPow ℚ g : ZMod (p ^ (n + 2))).val = _
    rw [hζ.autToPow_spec ℚ g, hg, Units.val_one]
    have : Fact (1 < p ^ (n + 2)) := ⟨Nat.one_lt_pow (by omega) hp.out.one_lt⟩
    rw [ZMod.val_one, pow_one]
  have hφ' : ∀ g : AbsGaloisRat, φ g = 1 → g ∈ Gal (cyc (p ^ (n + 2))) := by
    intro g hg
    refine fix_cyc hζ ?_
    rw [← hζ.autToPow_spec ℚ g]
    show ζ ^ (φ g : ZMod (p ^ (n + 2))).val = ζ
    rw [hg, Units.val_one]
    have : Fact (1 < p ^ (n + 2)) := ⟨Nat.one_lt_pow (by omega) hp.out.one_lt⟩
    rw [ZMod.val_one, pow_one]
  let θ : AbsGaloisRat →* (ZMod (p ^ (n + 2)))ˣ := (powMonoidHom (p - 1)).comp φ
  have hθ : ∀ g, θ g = φ g ^ (p - 1) := fun g => rfl
  have hθp : ∀ g ∈ Gal L, θ g ^ p = 1 := by
    intro g hg
    rw [hθ, ← map_pow, ← map_pow]
    refine hφ _ (pow_p_fix hζ ?_)
    have : g ^ (p - 1) ∈ Gal (cyc p ⊔ L) := by
      rw [gal_sup]
      exact ⟨pow_sub_one_fix g, pow_mem hg _⟩
    exact IntermediateField.fixingSubgroup_le hc this
  let N : Subgroup AbsGaloisRat := θ.ker ⊓ Gal L
  have hCfix : ∀ g ∈ N, g ∈ Gal (cyc p) → g ∈ Gal (cyc (p ^ (n + 2))) := by
    intro g hg hgc
    refine hφ' g ?_
    have hh : g ∈ Gal (cyc (p ^ (n + 1))) := by
      refine IntermediateField.fixingSubgroup_le hc ?_
      show g ∈ Gal (cyc p ⊔ L)
      rw [gal_sup]
      exact ⟨hgc, hg.2⟩
    have e1 : φ g ^ p = 1 := by
      rw [← map_pow]
      exact hφ _ (pow_p_fix hζ hh)
    have e2 : φ g ^ (p - 1) = 1 := hg.1
    rw [← pow_sub_one_mul hp.out.ne_zero, e2, one_mul] at e1
    exact e1
  by_cases htriv : Gal L ≤ θ.ker
  · refine ⟨L, Or.inl rfl, le_of_gal_le ?_⟩
    rw [gal_sup]
    intro g hg
    exact hCfix g ⟨htriv hg.2, hg.2⟩ hg.1
  obtain ⟨σ, hσ, hσ1⟩ := SetLike.not_le_iff_exists.1 htriv
  have hσ1' : θ σ ≠ 1 := hσ1
  have := hL
  have := cyc_fd (p ^ (n + 2)) (pow_ne_zero _ hp.out.ne_zero)
  let M : Fld := L ⊔ cyc (p ^ (n + 2))
  have hMN : Gal M ≤ N := by
    intro g hg
    rw [gal_sup] at hg
    refine ⟨?_, hg.1⟩
    show θ g = 1
    rw [hθ, hφ g (mem_gal.1 hg.2 ζ (mem_cyc hζ.pow_eq_one)), one_pow]
  have hopen : IsOpen (N : Set AbsGaloisRat) :=
    Subgroup.isOpen_mono hMN (IntermediateField.fixingSubgroup_isOpen M)
  have hclosed : IsClosed (N : Set AbsGaloisRat) := Subgroup.isClosed_of_isOpen N hopen
  let F2 : Fld := IntermediateField.fixedField N
  have hGF2 : Gal F2 = N := InfiniteGalois.fixingSubgroup_fixedField ⟨N, hclosed⟩
  have hF2M : F2 ≤ M := le_of_gal_le (hGF2.symm ▸ hMN)
  refine ⟨F2, Or.inr ⟨?_, ?_, ?_, ?_, σ, hσ, ?_⟩, le_of_gal_le ?_⟩
  · exact le_of_gal_le (hGF2.symm ▸ inf_le_right)
  · exact FiniteDimensional.of_injective (IntermediateField.inclusion hF2M).toLinearMap
      (IntermediateField.inclusion hF2M).toRingHom.injective
  · rw [IntermediateField.finrank_eq_fixingSubgroup_index,
      IntermediateField.finrank_eq_fixingSubgroup_index]
    show (Gal F2).index = p * (Gal L).index
    rw [hGF2, ← Subgroup.relIndex_mul_index (inf_le_right : N ≤ Gal L)]
    congr 1
    rw [Subgroup.inf_relIndex_right, Subgroup.relIndex_ker]
    have : Subgroup.map θ (Gal L) = Subgroup.zpowers (θ σ) := by
      refine le_antisymm ?_ (Subgroup.zpowers_le.2 (Subgroup.mem_map_of_mem θ hσ))
      rintro _ ⟨g, hg, rfl⟩
      exact eq_zpowers h2 hσ1' (hθp σ hσ) (hθp g hg)
    rw [this, Nat.card_zpowers, orderOf_eq_prime (hθp σ hσ) hσ1']
  · intro g hg x hx f
    have hf : g⁻¹ * (f : AbsGaloisRat) * g ∈ N := by
      refine ⟨?_, (Gal L).mul_mem ((Gal L).mul_mem ((Gal L).inv_mem hg) f.2.2) hg⟩
      show θ (g⁻¹ * (f : AbsGaloisRat) * g) = 1
      have : θ (f : AbsGaloisRat) = 1 := f.2.1
      rw [map_mul, map_mul, this, mul_one, map_inv, inv_mul_cancel]
    have h3 : (g⁻¹ * (f : AbsGaloisRat) * g) x = x := hx ⟨_, hf⟩
    have h4 := congrArg g h3
    rw [← AlgEquiv.mul_apply, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul,
      AlgEquiv.mul_apply] at h4
    exact h4
  · intro g hg
    obtain ⟨m, hm⟩ : ∃ m : ℕ, θ σ ^ m = θ g :=
      Submonoid.mem_powers_iff (θ g) (θ σ) |>.1
        (mem_powers_iff_mem_zpowers.2 (eq_zpowers h2 hσ1' (hθp σ hσ) (hθp g hg)))
    refine ⟨m, fun x hx => ?_⟩
    have hf : (σ ^ m)⁻¹ * g ∈ N := by
      refine ⟨?_, (Gal L).mul_mem ((Gal L).inv_mem ((Gal L).pow_mem hσ _)) hg⟩
      show θ ((σ ^ m)⁻¹ * g) = 1
      rw [map_mul, map_inv, map_pow, hm, inv_mul_cancel]
    have h4 := congrArg (σ ^ m) (hx ⟨_, hf⟩)
    change (σ ^ m) (((σ ^ m)⁻¹ * g) x) = _ at h4
    rw [← AlgEquiv.mul_apply, mul_inv_cancel_left] at h4
    exact h4
  · rw [gal_sup, hGF2]
    intro g hg
    exact hCfix g hg.2 hg.1

end

end ArtinGaloisProofs.F0J_mu

open ArtinGaloisProofs.F0J_mu in
theorem ArtinGalois.Fam.muInf_holds : ArtinGalois.Fam.MuInf := by
  unfold ArtinGalois.Fam.MuInf
  intro p _ F' K Ω hp hF hFΩ hK h n
  have key : ∀ n : ℕ, ∃ L : Fld, F' ≤ L ∧ L ≤ Ω ∧ FiniteDimensional ℚ L ∧
      cyc (p ^ (n + 1)) ≤ cyc p ⊔ L := by
    intro n
    induction n with
    | zero => exact ⟨F', le_rfl, hFΩ, hF, by rw [zero_add, pow_one]; exact le_sup_left⟩
    | succ n ih =>
      obtain ⟨L, h1, h2, h3, h4⟩ := ih
      obtain ⟨F2, hor, hcl⟩ := step (p := p) (by omega) n L h3 h4
      rcases hor with rfl | hce
      · exact ⟨F2, h1, h2, h3, hcl⟩
      · exact ⟨F2, h1.trans hce.1, h L h1 h2 h3 F2 hce, hce.2.1, hcl⟩
  obtain ⟨L, -, hLΩ, -, hL⟩ := key n
  exact le_trans (cyc_mono (pow_dvd_pow p n.le_succ)) (le_trans hL (sup_le_sup hK hLΩ))
