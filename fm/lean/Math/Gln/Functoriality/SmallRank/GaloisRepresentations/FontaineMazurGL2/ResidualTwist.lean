import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.PotentialModularity
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.Adequacy
open scoped Matrix Pointwise Classical commutatorElement
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
noncomputable section
namespace TotallyRealModularity.ResidualTwistData
open TotallyRealModularity.G
variable {l : ℕ} [Fact l.Prime]

theorem lift_gl {K L : Type} [Field K] [Field L] (f : K →+* L) (X : GL (Fin 2) L)
    (h : ∀ i j, X.val i j ∈ f.range) : ∃ x : GL (Fin 2) K, Matrix.GeneralLinearGroup.map f x = X := by
  choose A hA using h
  let M : Matrix (Fin 2) (Fin 2) K := A
  have e : M.map f = X.val := by ext i j; exact hA i j
  have d : M.det ≠ 0 := fun h0 => by
    have := RingHom.map_det f M
    have e2 : (f.mapMatrix M).det = X.val.det := by
      rw [show f.mapMatrix M = X.val from e]
    rw [h0, map_zero, e2] at this
    exact (Matrix.GeneralLinearGroup.det X).ne_zero (by simpa using this.symm)
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M d, Units.ext ?_⟩
  exact e

open EllipticTateModule.BigImagePersistence (zmodCastToCharField f_eq)

theorem bot_range {x : kl l} (h : x ∈ (⊥ : Subfield (kl l))) : x ∈ (zmodCastToCharField l).range :=
  (bot_le : (⊥ : Subfield (kl l)) ≤ (zmodCastToCharField l).fieldRange) h

theorem jz_mem_bot (z : ZMod l) : zmodCastToCharField l z ∈ (⊥ : Subfield (kl l)) := by
  rw [← ZMod.natCast_zmod_val z, map_natCast]
  exact natCast_mem _ _

theorem sl_lift (hl : 5 ≤ l) {H : Subgroup G} {ρ : G → GL (Fin 2) (kl l)} (hρ : IsHom H ρ) {t : G → (kl l)ˣ}
    (ht : IsHom H t) (Y : GL (Fin 2) (kl l))
    (hs : ∀ s : GL (Fin 2) (kl l), s.val.det = 1 → (∀ i j, s.val i j ∈ (⊥ : Subfield (kl l))) →
      ∃ g ∈ H, Y⁻¹ * ρ g * Y = s) (s : GL (Fin 2) (kl l)) (h1 : s.val.det = 1)
    (h2 : ∀ i j, s.val i j ∈ (⊥ : Subfield (kl l))) : ∃ g ∈ H, t g = 1 ∧ Y⁻¹ * ρ g * Y = s := by
  let f : H →* GL (Fin 2) (kl l) × (kl l)ˣ := MonoidHom.mk' (fun x => (Y⁻¹ * ρ x * Y, t x)) fun a b => by
    refine Prod.ext ?_ (ht _ a.2 _ b.2)
    show Y⁻¹ * ρ (a * b) * Y = _
    rw [show ρ ((a : G) * b) = ρ a * ρ b from hρ _ a.2 _ b.2]
    simp only [Prod.fst_mul]
    group
  let j := Matrix.GeneralLinearGroup.map (n := Fin 2) (zmodCastToCharField l)
  have jdet : ∀ x : GL (Fin 2) (ZMod l), (j x).val.det = zmodCastToCharField l x.val.det := fun x =>
    (RingHom.map_det (zmodCastToCharField l) x.val).symm
  have base : ∀ a ∈ SLTwoPerfect.Sg l, ∃ z, (j a, z) ∈ f.range := fun a ha => by
    obtain ⟨g, hg, e⟩ := hs (j a) (by rw [jdet, SLTwoPerfect.mem_SL2Subgroup.1 ha, map_one]) fun i k => jz_mem_bot _
    exact ⟨t g, ⟨g, hg⟩, Prod.ext e rfl⟩
  let T : Subgroup (GL (Fin 2) (ZMod l)) := f.range.comap (j.prod 1)
  have key : SLTwoPerfect.Sg l ≤ T := (SLTwoPerfect.perf hl).trans (Subgroup.commutator_le.2 fun a ha b hb => by
    obtain ⟨x, hx⟩ := base a ha
    obtain ⟨y, hy⟩ := base b hb
    have e : (j ⁅a, b⁆, (1 : (kl l)ˣ)) = (j a, x) * (j b, y) * (j a, x)⁻¹ * (j b, y)⁻¹ :=
      Prod.ext (by simp [commutatorElement_def]) (by simp [mul_comm x y, mul_assoc])
    show (j ⁅a, b⁆, (1 : (kl l)ˣ)) ∈ f.range
    rw [e]
    exact mul_mem (mul_mem (mul_mem hx hy) (inv_mem hx)) (inv_mem hy))
  obtain ⟨s₀, rfl⟩ := lift_gl (zmodCastToCharField l) s fun i k => bot_range (h2 i k)
  have d : s₀ ∈ SLTwoPerfect.Sg l := SLTwoPerfect.mem_SL2Subgroup.2 ((zmodCastToCharField l).injective (by rw [← jdet, map_one]; exact h1))
  obtain ⟨⟨g, hg⟩, e⟩ := key d
  exact ⟨g, hg, congrArg Prod.snd e, congrArg Prod.fst e⟩

def th (l : ℕ) [Fact l.Prime] (c : ℤ) (g : G) : (Ol l)ˣ := WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ c
def tb (l : ℕ) [Fact l.Prime] (c : ℤ) (g : G) : (kl l)ˣ := Units.map (residue (Ol l)).toMonoidHom (th l c g)

theorem isHom_tb (c : ℤ) (H : Subgroup G) : IsHom H (tb l c) := fun a _ b _ => by
  simp only [tb, th, map_mul, mul_zpow]

theorem coe_tb_mem_bot (c : ℤ) (g : G) : ((tb l c g : (kl l)ˣ) : kl l) ∈ (⊥ : Subfield (kl l)) := by
  have e : residue (Ol l) (WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g : Ol l) = zmodCastToCharField l (PadicInt.toZMod ((EllipticTateModule.ez l g : ℤ_[l]ˣ) : ℤ_[l])) := by
    rw [← f_eq]
    congr 1
    exact Subtype.ext (WeilDeligneTheory.A.coe_integralCyclotomicCharacter g)
  have e2 : ((tb l c g : (kl l)ˣ) : kl l) = residue (Ol l) (WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g : Ol l) ^ c := by
    simp only [tb, th, map_zpow, Units.val_zpow_eq_zpow_val]
    rfl
  rw [e2, e]
  exact zpow_mem (jz_mem_bot _) c

theorem map_tw {A : Type} [CommRing A] (f : Ol l →+* A) (r : Rep 2 (Ol l)) (θ : G → (Ol l)ˣ) (g : G) :
    (Matrix.GeneralLinearGroup.map f (TensorProductLifting.tw r θ g)).val = f (θ g : Ol l) • (Matrix.GeneralLinearGroup.map f (r g)).val := by
  show (Matrix.GeneralLinearGroup.map f (TensorProductLifting.dg (fun _ => θ) g * r g)).val = _
  rw [map_mul, Units.val_mul]
  have e : (Matrix.GeneralLinearGroup.map f (TensorProductLifting.dg (fun _ : Fin 2 => θ) g)).val =
      Matrix.diagonal fun _ => f (θ g : Ol l) := by
    ext i j
    simp [TensorProductLifting.dg, Matrix.diagonal_apply, apply_ite f]
  rw [e]
  ext i j
  simp [Matrix.diagonal_mul]

theorem red_tw (r : Rep 2 (Ol l)) (c : ℤ) (g : G) :
    (red (TensorProductLifting.tw r (th l c)) g).val = ((tb l c g : (kl l)ˣ) : kl l) • (red r g).val :=
  map_tw _ r _ g

theorem auxiliaryCharacterExistence_twist_bot (hl : 5 ≤ l) {F : Fld} {r : Rep 2 (Ol l)} (hr : IsRep (Gal F) r) (c : ℤ) {Y : GL (Fin 2) (kl l)}
    (hc : IsRep (Gal F) (TensorProductLifting.tw r (th l c)))
    (h1 : ∀ g ∈ Gal F, ∀ i j, (Y⁻¹ * red r g * Y).val i j ∈ (⊥ : Subfield (kl l)))
    (h2 : ∀ s : GL (Fin 2) (kl l), s.val.det = 1 → (∀ i j, s.val i j ∈ (⊥ : Subfield (kl l))) →
      ∃ g ∈ Gal F, Y⁻¹ * red r g * Y = s) : LargeResidualData entriesInPrimeField F (red (TensorProductLifting.tw r (th l c))) ⊥ Y := by
  have conj : ∀ g, (Y⁻¹ * red (TensorProductLifting.tw r (th l c)) g * Y).val =
      ((tb l c g : (kl l)ˣ) : kl l) • (Y⁻¹ * red r g * Y).val := fun g => by
    simp only [Units.val_mul, red_tw, Matrix.mul_smul, Matrix.smul_mul]
  have fin : Finite (⊥ : Subfield (kl l)) := by
    exact Set.Finite.to_subtype ((Set.finite_range (zmodCastToCharField l)).subset fun x hx => bot_range hx)
  refine ⟨⟨hc.1.red, ?_⟩, ⟨fin, fun s hs => ?_, fun g hg => ?_⟩, fun g _ i j => ?_⟩
  · obtain ⟨N, fN, near⟩ := Pg.near_of hc
    refine ⟨N, fN, fun g hg => Units.ext ?_⟩
    ext i j
    have e0 : ((((TensorProductLifting.tw r (th l c) g).val i j - (1 : Matrix (Fin 2) (Fin 2) (Ol l)) i j : Ol l)) : Ql l) =
        ((gen (TensorProductLifting.tw r (th l c)) g).val - 1) i j := by
      by_cases h : i = j
      · subst h; simp [gen]
      · simp [gen, h]
    have := res_zero (x := (TensorProductLifting.tw r (th l c) g).val i j - (1 : Matrix (Fin 2) (Fin 2) (Ol l)) i j)
      (by rw [e0]; exact (near g hg i j).trans_lt norm_natCast_lt_one_and_ne_zero.1)
    rw [map_sub, sub_eq_zero] at this
    refine this.trans ?_
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  · let s' := Matrix.GeneralLinearGroup.map (⊥ : Subfield (kl l)).subtype s
    obtain ⟨g, hg, e1, e2⟩ := sl_lift hl hr.1.red (isHom_tb c _) Y h2 s'
      (by rw [show s'.val.det = _ from (RingHom.map_det _ s.val).symm, hs, map_one]) fun i j => (s.val i j).2
    refine ⟨g, hg, Units.ext ?_⟩
    rw [red_tw, e1, Units.val_one, one_smul]
    change (red r g).val = (Y * s' * Y⁻¹).val
    rw [← e2]
    simp [mul_assoc]
  · obtain ⟨s, hs⟩ := lift_gl (⊥ : Subfield (kl l)).subtype (Y⁻¹ * red r g * Y) fun i j => by simpa using h1 g hg i j
    refine ⟨((tb l c g : (kl l)ˣ) : kl l), s, ?_⟩
    rw [red_tw, G.em, hs]
    simp [mul_assoc]
  · show (Y⁻¹ * red (TensorProductLifting.tw r (th l c)) g * Y).val i j ∈ _
    rw [conj]
    exact mul_mem (coe_tb_mem_bot c g) (h1 g ‹_› i j)
end TotallyRealModularity.ResidualTwistData
