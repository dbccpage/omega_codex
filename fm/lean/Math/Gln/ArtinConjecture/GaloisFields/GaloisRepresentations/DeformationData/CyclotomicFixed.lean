import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DeformationData.ProjectorsAlongTower
import Gln.ArtinConjecture.GaloisFields.NumberFields.AuxiliaryData.InertiaOnSquareRoots

set_option autoImplicit false

open scoped Matrix Classical Pointwise
open NumberField DworkFamily.St ArtinGalois.Data ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton IntermediateField

namespace ArtinGaloisProofs.B3setup
open ArtinGaloisProofs.EvenDegree (gmem mem_gal_sup_iff_and mem_gal_of_le_of_mem_gal fd_of_le)

def Stable (H : Subgroup AbsGaloisRat) (A : Fld) : Prop := ∀ g ∈ H, ∀ x ∈ A, g x ∈ A

theorem Stable.sup {H : Subgroup AbsGaloisRat} {A B : Fld} (hA : Stable H A) (hB : Stable H B) : Stable H (A ⊔ B) := by
  intro g hg x hx
  have h : (A ⊔ B).map (g : Qb →ₐ[ℚ] Qb) ≤ A ⊔ B := by
    rw [IntermediateField.map_sup]
    refine sup_le_sup ?_ ?_ <;> rintro _ ⟨y, hy, rfl⟩
    exacts [hA g hg y hy, hB g hg y hy]
  exact h ⟨x, hx, rfl⟩

theorem stable_sqrtField (H : Subgroup AbsGaloisRat) (a : ℚ) : Stable H (sqrtF a) := by
  intro g _ x hx
  have h : (sqrtF a).map (g : Qb →ₐ[ℚ] Qb) ≤ sqrtF a := by
    unfold sqrtF
    rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.adjoin_simple_le_iff]
    rcases ArtinGaloisProofs.InertPrimePairs.g_sq g a with e | e <;> rw [show (g : Qb →ₐ[ℚ] Qb) (ArtinGalois.Data.sq a) = g (ArtinGalois.Data.sq a) from rfl, e]
    exacts [sq_mem a, neg_mem (sq_mem a)]
  exact h ⟨x, hx, rfl⟩

theorem galOver_of {F W : Fld} (h : F ≤ W) (hs : Stable (Gal F) W) : CharactersWithLocalConditions.GalOver F W := by
  refine ⟨h, fun g hg k hk => gmem.2 fun x hx => ?_⟩
  show g (k (g⁻¹ x)) = x
  rw [gmem.1 hk _ (hs _ (inv_mem hg) x hx)]
  exact g.apply_symm_apply x

theorem agree {F K Ω : Fld} [FiniteDimensional ℚ K] (hFK : F ≤ K) (hFΩ : F ≤ Ω) (hst : Stable (Gal F) Ω)
    (hint : Ω ⊓ K = F) {σ : AbsGaloisRat} (hσ : σ ∈ Gal F) : ∃ a ∈ Gal Ω, ∀ x ∈ K, a x = σ x := by
  have hconj : ∀ b ∈ Gal F, ∀ a ∈ Gal Ω, b * a * b⁻¹ ∈ Gal Ω := (galOver_of hFΩ hst).2
  let S : Subgroup AbsGaloisRat :=
    { carrier := {g | ∃ a ∈ Gal Ω, ∃ b ∈ Gal K, g = a * b}
      one_mem' := ⟨1, one_mem _, 1, one_mem _, (one_mul _).symm⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
        exact ⟨a * (b * a' * b⁻¹), mul_mem ha (hconj b (mem_gal_of_le_of_mem_gal hFK hb) a' ha'), b * b', mul_mem hb hb', by group⟩
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact ⟨b⁻¹ * a⁻¹ * b⁻¹⁻¹, hconj _ (inv_mem (mem_gal_of_le_of_mem_gal hFK hb)) _ (inv_mem ha), b⁻¹, inv_mem hb, by group⟩ }
  have hK : Gal K ≤ S := fun g hg => ⟨1, one_mem _, g, hg, (one_mul _).symm⟩
  have hΩ : Gal Ω ≤ S := fun g hg => ⟨g, hg, 1, one_mem _, (mul_one _).symm⟩
  have ho : IsOpen (S : Set AbsGaloisRat) := Subgroup.isOpen_mono hK (IntermediateField.fixingSubgroup_isOpen K)
  have hfix : IntermediateField.fixedField S ≤ F := by
    rw [← hint]
    refine le_inf (le_of_gal ?_) (le_of_gal ?_)
    · exact fun g hg => gmem.2 fun x hx => (IntermediateField.mem_fixedField_iff _ _).1 hx g (hΩ hg)
    · exact fun g hg => gmem.2 fun x hx => (IntermediateField.mem_fixedField_iff _ _).1 hx g (hK hg)
  have hmem : σ ∈ S := by
    have h1 : σ ∈ Gal (IntermediateField.fixedField S) := mem_gal_of_le_of_mem_gal hfix hσ
    have h2 := InfiniteGalois.fixingSubgroup_fixedField (⟨S, S.isClosed_of_isOpen ho⟩ : ClosedSubgroup AbsGaloisRat)
    exact (SetLike.ext_iff.1 h2 σ).1 h1
  obtain ⟨a, ha, b, hb, rfl⟩ := hmem
  refine ⟨a, ha, fun x hx => ?_⟩
  show a x = a (b x)
  rw [gmem.1 hb x hx]

theorem sq_one {R : Type} [CommRing R] {e : R} (h : e * e = 0) (k : ℕ) : (1 + e) ^ k = 1 + k * e := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination (k : R) * h

theorem pow_p {p m : ℕ} [Fact p.Prime] (u : (ZMod (p ^ (m + 1)))ˣ)
    (h : (p : ZMod (p ^ (m + 1))) * ((u : ZMod (p ^ (m + 1))) - 1) = 0) (hm : 1 ≤ m) : u ^ p = 1 := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  set e := (u : ZMod (p ^ (m + 1))) - 1 with he
  have h1 : p ^ m ∣ e.val := by
    have h2 : ((p * e.val : ℕ) : ZMod (p ^ (m + 1))) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]; exact h
    rw [ZMod.natCast_eq_zero_iff] at h2
    exact Nat.dvd_of_mul_dvd_mul_left (Fact.out : p.Prime).pos ((pow_succ' p m).symm.dvd.trans h2)
  obtain ⟨c, hc⟩ := (dvd_pow_self p (by omega : m ≠ 0)).trans h1
  have h3 : e * e = 0 := by
    have h4 : e = ((p : ZMod (p ^ (m + 1))) * (c : ZMod (p ^ (m + 1)))) := by
      rw [← Nat.cast_mul, ← hc, ZMod.natCast_zmod_val]
    calc e * e = ((p : ZMod (p ^ (m + 1))) * (c : ZMod (p ^ (m + 1)))) * e := by rw [← h4]
      _ = (c : ZMod (p ^ (m + 1))) * ((p : ZMod (p ^ (m + 1))) * e) := by ring
      _ = 0 := by rw [h, mul_zero]
  refine Units.ext ?_
  rw [Units.val_pow_eq_pow_val, show (u : ZMod (p ^ (m + 1))) = 1 + e by rw [he]; ring, sq_one h3, h]
  simp

theorem mem_zpowers_of {G : Type} [CommGroup G] [Finite G] [IsCyclic G] {p : ℕ} [Fact p.Prime] {a b : G}
    (ha : a ^ p = 1) (hne : a ≠ 1) (hb : b ^ p = 1) : b ∈ Subgroup.zpowers a := by
  have hle : Subgroup.zpowers a ≤ (powMonoidHom p : G →* G).ker := Subgroup.zpowers_le.2 ha
  have hcard : Nat.card (powMonoidHom p : G →* G).ker ≤ Nat.card (Subgroup.zpowers a) := by
    rw [IsCyclic.card_powMonoidHom_ker, Nat.card_zpowers, orderOf_eq_prime ha hne]
    exact Nat.gcd_le_right _ (Fact.out : p.Prime).pos
  rw [Subgroup.eq_of_le_of_card_ge hle hcard]
  exact hb

theorem fd_cyc (n : ℕ) [NeZero n] : FiniteDimensional ℚ (DworkFamily.St.cyc n) := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb n
  have : FiniteDimensional ℚ (adjoin ℚ {ζ} : Fld) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) ζ)
  refine fd_of_le (F := adjoin ℚ {ζ}) (IntermediateField.adjoin_le_iff.2 fun z hz => ?_)
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  exact pow_mem (mem_adjoin_simple_self ℚ ζ) i

theorem mem_cyc {n : ℕ} {z : Qb} (h : z ^ n = 1) : z ∈ DworkFamily.St.cyc n := IntermediateField.subset_adjoin ℚ _ h

theorem cyc_omega {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) {F Ω : Fld} (hfd : FiniteDimensional ℚ F) (hle : F ≤ Ω)
    (hΩ : ∀ F' : Fld, F ≤ F' → F' ≤ Ω → FiniteDimensional ℚ F' → ∀ F'' : Fld, CycExt p F' F'' → F'' ≤ Ω)
    (m : ℕ) : ∃ F' : Fld, F ≤ F' ∧ F' ≤ Ω ∧ FiniteDimensional ℚ F' ∧
      ∀ h ∈ Gal F', h ^ (p - 1) ∈ Gal (DworkFamily.St.cyc (p ^ m)) := by
  have hp' : p.Prime := Fact.out
  induction m with
  | zero =>
    refine ⟨F, le_rfl, hle, hfd, fun h _ => gmem.2 (fix_adjoin fun z hz => ?_)⟩
    have : z = 1 := by simpa using hz
    rw [this, map_one]
  | succ m ih =>
    obtain ⟨F', h1, h2, h3, h4⟩ := ih
    have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ hp'.ne_zero⟩
    have := fd_cyc (p ^ (m + 1))
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (p ^ (m + 1))
    let χ : AbsGaloisRat →* (ZMod (p ^ (m + 1)))ˣ := hζ.autToPow ℚ
    let ψ : AbsGaloisRat →* (ZMod (p ^ (m + 1)))ˣ := (powMonoidHom (p - 1)).comp χ
    have hψ : ∀ h, ψ h = χ (h ^ (p - 1)) := fun h => by simp [ψ, map_pow]
    have hker : ∀ h, χ h = 1 ↔ h ∈ Gal (DworkFamily.St.cyc (p ^ (m + 1))) := by
      intro h
      constructor
      · intro e
        refine gmem.2 (fix_adjoin fun z hz => ?_)
        obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
        rw [map_pow, show h ζ = ζ by
          rw [← hζ.autToPow_spec ℚ h, show hζ.autToPow ℚ h = χ h from rfl, e, Units.val_one,
            ZMod.val_one'' (Nat.one_lt_pow (by omega) hp'.one_lt).ne', pow_one]]
      · intro e
        refine Units.ext ?_
        have h5 : ζ ^ (χ h : ZMod (p ^ (m + 1))).val = ζ ^ 1 := by
          rw [pow_one, hζ.autToPow_spec ℚ h]
          exact gmem.1 e _ (mem_cyc hζ.pow_eq_one)
        have h6 := hζ.pow_inj (ZMod.val_lt _) (Nat.one_lt_pow (by omega) hp'.one_lt) h5
        rw [Units.val_one, ← ZMod.natCast_zmod_val (χ h : ZMod (p ^ (m + 1))), h6, Nat.cast_one]
    have hord : ∀ h ∈ Gal F', ψ h ^ p = 1 := by
      intro h hh
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have : Fact (p ^ (0 + 1)).Prime := ⟨by rw [zero_add, pow_one]; exact hp'⟩
        have hf := ZMod.units_pow_card_sub_one_eq_one (p ^ (0 + 1)) (χ h)
        simp only [zero_add, pow_one] at hf
        rw [hψ, map_pow, hf, one_pow]
      · refine pow_p _ ?_ hm
        rw [hψ]
        set g := h ^ (p - 1)
        have hfix : g (ζ ^ p) = ζ ^ p := gmem.1 (h4 h hh) _ (mem_cyc (by rw [← pow_mul, ← pow_succ']; exact hζ.pow_eq_one))
        rw [map_pow, ← hζ.autToPow_spec ℚ g, ← pow_mul] at hfix
        have h5 : ((χ g : ZMod (p ^ (m + 1))).val * p : ℕ) ≡ p [MOD p ^ (m + 1)] := by
          have h7 := (hζ.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq.1 hfix
          rwa [← hζ.eq_orderOf] at h7
        have h6 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h5
        rw [Nat.cast_mul, ZMod.natCast_zmod_val] at h6
        linear_combination h6
    let K0 : Subgroup AbsGaloisRat := Gal F' ⊓ ψ.ker
    have hsub : Gal (F' ⊔ DworkFamily.St.cyc (p ^ (m + 1))) ≤ K0 := fun g hg => by
      obtain ⟨a, b⟩ := mem_gal_sup_iff_and.1 hg
      exact Subgroup.mem_inf.2 ⟨a, MonoidHom.mem_ker.2 (by rw [hψ, map_pow, (hker g).2 b, one_pow])⟩
    have ho : IsOpen (K0 : Set AbsGaloisRat) := Subgroup.isOpen_mono hsub (IntermediateField.fixingSubgroup_isOpen _)
    let F'' : Fld := IntermediateField.fixedField K0
    have hG : Gal F'' = K0 :=
      InfiniteGalois.fixingSubgroup_fixedField (⟨K0, K0.isClosed_of_isOpen ho⟩ : ClosedSubgroup AbsGaloisRat)
    have hF'' : F' ≤ F'' := le_of_gal (hG ▸ inf_le_left)
    have hfd'' : FiniteDimensional ℚ F'' := fd_of_le (F := F' ⊔ DworkFamily.St.cyc (p ^ (m + 1))) (le_of_gal (hG ▸ hsub))
    refine ⟨F'', h1.trans hF'', ?_, hfd'', fun h hh => ?_⟩
    · by_cases htriv : ∀ h ∈ Gal F', ψ h = 1
      · exact (le_of_gal (F := F') (E := F'') (hG ▸ fun g hg => ⟨hg, htriv g hg⟩)).trans h2
      · push Not at htriv
        obtain ⟨σ, hσ, hne⟩ := htriv
        refine hΩ F' h1 h2 h3 F'' ⟨hF'', hfd'', ?_, fun g hg x hx => ?_, σ, hσ, fun g hg => ?_⟩
        rotate_left
        · refine (IntermediateField.mem_fixedField_iff _ _).2 fun k hk => ?_
          obtain ⟨hk1, hk2⟩ := Subgroup.mem_inf.1 hk
          have hk' : g⁻¹ * k * g ∈ K0 := Subgroup.mem_inf.2 ⟨mul_mem (mul_mem (inv_mem hg) hk1) hg, MonoidHom.mem_ker.2 (by
            rw [map_mul, map_mul, MonoidHom.mem_ker.1 hk2, mul_one, map_inv, inv_mul_cancel])⟩
          have h5 := congrArg g ((IntermediateField.mem_fixedField_iff _ _).1 hx _ hk')
          refine Eq.trans ?_ h5
          show k (g x) = g (g⁻¹ (k (g x)))
          exact (g.apply_symm_apply _).symm
        · have := ZMod.isCyclic_units_of_prime_pow p hp' (by omega) (m + 1)
          have hordσ : orderOf (ψ σ) = p := orderOf_eq_prime (hord σ hσ) hne
          have hin : ψ g ∈ Subgroup.zpowers (ψ σ) := mem_zpowers_of (hord σ hσ) hne (hord g hg)
          obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers.2 hin)
          refine ⟨k, fun x hx => ?_⟩
          have hk' : (σ ^ k)⁻¹ * g ∈ K0 := Subgroup.mem_inf.2 ⟨mul_mem (inv_mem (pow_mem hσ k)) hg, MonoidHom.mem_ker.2 (by
            rw [map_mul, map_inv, map_pow]; exact inv_mul_eq_one.2 hk)⟩
          have h5 := congrArg (σ ^ k) ((IntermediateField.mem_fixedField_iff _ _).1 hx _ hk')
          refine Eq.trans ?_ h5
          exact ((σ ^ k).apply_symm_apply _).symm
        · have e : ∀ L : Fld, (Gal L).index = Module.finrank ℚ L :=
            fun L => (IntermediateField.finrank_eq_fixingSubgroup_index (E' := Qb) L).symm
          rw [← e, ← e, hG, ← Subgroup.relIndex_mul_index (inf_le_left : K0 ≤ Gal F'),
            Subgroup.inf_relIndex_left, Subgroup.relIndex_ker]
          congr 1
          have hle' : Subgroup.map ψ (Gal F') = Subgroup.zpowers (ψ σ) := by
            refine le_antisymm ?_ (Subgroup.zpowers_le.2 ⟨σ, hσ, rfl⟩)
            rintro _ ⟨g, hg, rfl⟩
            have := ZMod.isCyclic_units_of_prime_pow p hp' (by omega) (m + 1)
            exact mem_zpowers_of (hord σ hσ) hne (hord g hg)
          rw [hle', Nat.card_zpowers, orderOf_eq_prime (hord σ hσ) hne]
    · rw [hG] at hh
      exact (hker _).1 (by rw [← hψ]; exact hh.2)

theorem cyc_fix {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) {F Ω : Fld} (hfd : FiniteDimensional ℚ F) (hle : F ≤ Ω)
    (hΩ : ∀ F' : Fld, F ≤ F' → F' ≤ Ω → FiniteDimensional ℚ F' → ∀ F'' : Fld, CycExt p F' F'' → F'' ≤ Ω)
    {g : AbsGaloisRat} (hg : g ∈ Gal Ω) (hμ : g ∈ Gal (DworkFamily.St.cyc p)) (m : ℕ) : g ∈ Gal (DworkFamily.St.cyc (p ^ m)) := by
  have hp' : p.Prime := Fact.out
  induction m with
  | zero => exact gmem.2 (fix_adjoin fun z hz => by rw [show z = 1 by simpa using hz, map_one])
  | succ m ih =>
    refine gmem.2 (fix_adjoin fun z hz => ?_)
    obtain ⟨F', -, h2, -, h4⟩ := cyc_omega hp hfd hle hΩ (m + 1)
    have hA : (g ^ (p - 1)) z = z := gmem.1 (h4 g (mem_gal_of_le_of_mem_gal h2 hg)) z (mem_cyc hz)
    have hz' : (z ^ p) ^ (p ^ m) = 1 := by rw [← pow_mul, ← pow_succ']; exact hz
    have hzp : g z ^ p = z ^ p := by rw [← map_pow]; exact gmem.1 ih _ (mem_cyc hz')
    have hz0 : z ≠ 0 := fun e => by rw [e, Set.mem_ofPred_eq, zero_pow (pow_ne_zero _ hp'.ne_zero)] at hz; exact zero_ne_one hz
    set w := g z / z with hw
    have hw1 : w ^ p = 1 := by rw [hw, div_pow, hzp, div_self (pow_ne_zero _ hz0)]
    have hgw : g w = w := gmem.1 hμ _ (mem_cyc hw1)
    have hgz : g z = w * z := by rw [hw, div_mul_cancel₀ _ hz0]
    have hpow : ∀ k : ℕ, (g ^ k) z = w ^ k * z := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ', AlgEquiv.mul_apply, ihk, map_mul, map_pow, hgw, hgz]; ring
    have hw2 : w ^ (p - 1) = 1 := by
      rw [hpow] at hA
      exact mul_right_cancel₀ hz0 (hA.trans (one_mul z).symm)
    have hw3 : w = 1 := by
      rw [show p = p - 1 + 1 by omega, pow_succ, hw2, one_mul] at hw1
      exact hw1
    rw [hgz, hw3, one_mul]

end ArtinGaloisProofs.B3setup
