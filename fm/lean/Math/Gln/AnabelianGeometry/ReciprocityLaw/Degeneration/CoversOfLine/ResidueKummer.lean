import Gln.AnabelianGeometry.Foundations.Curves.KummerGroupCount.Main
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.ResidueInertia

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line.Residue
open PadicSections.B PadicSections.V PadicSections.G MulAction Pointwise

variable {κ K F Γ : Type} [Field κ] [IsAlgClosed κ] [Field K] [Field F] [Algebra κ K] [Algebra κ F]
  [Algebra K F] [IsScalarTower κ K F] [Group Γ] [TopologicalSpace Γ]

structure IsHom {A : Type} [Add A] [TopologicalSpace A] (f : Γ → A) : Prop where
  continuous : Continuous f
  map_mul : ∀ a b, f (a * b) = f a + f b

namespace IsHom
variable {A : Type} [CommRing A] [TopologicalSpace A] {f f' : Γ → A}

theorem map_one (hf : IsHom f) : f 1 = 0 := by simpa using hf.map_mul 1 1

theorem sub [IsTopologicalRing A] (hf : IsHom f) (hf' : IsHom f') : IsHom fun g => f g - f' g :=
  ⟨hf.1.sub hf'.1, fun a b => by rw [hf.2, hf'.2, add_sub_add_comm]⟩

theorem const_mul [IsTopologicalRing A] (hf : IsHom f) (c : A) : IsHom fun g => c * f g :=
  ⟨continuous_const.mul hf.1, fun a b => by rw [hf.2, mul_add]⟩

def toMonoidHom (hf : IsHom f) : Γ →* Multiplicative A := .mk' (fun g => .ofAdd (f g)) hf.2

end IsHom

variable (κ) in
theorem exists_constant_of_pow_eq {y z : F} {m : ℕ} (hm : m ≠ 0) (hz : z ≠ 0) (e : y ^ m = z ^ m) :
    ∃ c : κ, y = algebraMap κ F c * z := by
  have : IsIntegral κ (y / z) := .of_pow (Nat.pos_of_ne_zero hm) <| by
    rw [div_pow, e, div_self (pow_ne_zero m hz)]; exact isIntegral_one
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one κ _
    (IsAlgClosed.degree_eq_one_of_irreducible κ (minpoly.irreducible this))
  exact ⟨c, by rw [hc, div_mul_cancel₀ _ hz]⟩

namespace IsCover
variable [IsTopologicalGroup Γ] [CompactSpace Γ] [MulSemiringAction Γ F] [IsGaloisGroup Γ K F]
  (h : IsCover κ K F Γ)
include h

omit [IsAlgClosed κ] in
theorem exists_eigenvector (χ : Γ →* κ) (hχ : IsOpen (χ.ker : Set Γ)) :
    ∃ y : F, y ≠ 0 ∧ ∀ g : Γ, g • y = algebraMap κ F (χ g) * y := by
  have := χ.ker.quotient_finite_of_isOpen hχ
  have := Fintype.ofFinite (Γ ⧸ χ.ker)
  let σ (c : Γ ⧸ χ.ker) : level K F χ.ker →* F :=
    { toFun z := c.out • z.1, map_one' := smul_one _, map_mul' a b := smul_mul' _ a.1 b.1 }
  have inj : σ.Injective := fun c d e => by
    rw [← c.out_eq, ← d.out_eq]
    refine QuotientGroup.eq.2 (mem_of_fixes K h.smooth hχ fun z hz => ?_)
    rw [mul_smul, inv_smul_eq_iff]
    exact (DFunLike.congr_fun e ⟨z, hz⟩).symm
  have χ0 (g : Γ) : algebraMap κ F (χ g) ≠ 0 := (((Group.isUnit g).map χ).map _).ne_zero
  obtain ⟨z, hz⟩ : ∃ z : level K F χ.ker,
      ∑ c : Γ ⧸ χ.ker, (algebraMap κ F (χ c.out))⁻¹ * c.out • z.1 ≠ 0 := by
    by_contra! H
    exact inv_ne_zero (χ0 _) (Fintype.linearIndependent_iff.1
      ((linearIndependent_monoidHom _ F).comp σ inj) (fun c => (algebraMap κ F (χ c.out))⁻¹)
      (funext fun z => (Finset.sum_apply _ _ _).trans (H z)) 1)
  refine ⟨_, hz, fun g => ?_⟩
  rw [Finset.smul_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (toPerm g) _ _ fun c => ?_
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul χ.ker (g * c.out)
  rw [toPerm_apply, ← Quotient.mk_smul_out, smul_eq_mul, hk]
  simp only [mul_smul, show k.1 • z.1 = z.1 from z.2 k, map_mul, χ.mem_ker.1 k.2, mul_one, smul_mul',
    smul_inv'', smul_constant K]
  field_simp [χ0]

variable {q : ℕ} [CharP κ q] (hq : q.Prime)
include hq

theorem kummer (n : ℕ) [NeZero n] : ∃ (m : ℕ) (ψ : AddChar (ZMod n) κ), m ≠ 0 ∧ (m : κ) ≠ 0 ∧ m ≤ n ∧
    (∀ f : Γ → ZMod n, IsHom f → ∀ g, ψ (f g) = 1 → f g = 0) ∧
    ∀ f : Γ → ZMod n, IsHom f → ∃ (y : F) (a : K), y ≠ 0 ∧ a ≠ 0 ∧ algebraMap K F a = y ^ m ∧
      ∀ g : Γ, g • y = algebraMap κ F (ψ (f g)) * y := by
  obtain ⟨k, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (NeZero.ne n) q hq.ne_one
  have dvd : m ∣ n := Dvd.intro_left _ e.symm
  have : NeZero (m : κ) := ⟨mt (CharP.cast_eq_zero_iff κ q m).1 hm⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot κ m
  let ψ := AddChar.zmodChar n ((hζ.pow_eq_one_iff_dvd n).2 dvd)
  refine ⟨m, ψ, by rintro rfl; simp at hm, this.1, Nat.le_of_dvd (NeZero.pos n) dvd,
    fun f hf g hg => ?_, fun f hf => ?_⟩
  · set N := hf.toMonoidHom.ker
    have hN := mt (CharP.cast_eq_zero_iff κ q _).2 (h.tame N ((isOpen_discrete {0}).preimage hf.1))
    have h₁ : N.index • f g = 0 := (map_pow hf.toMonoidHom g _).symm.trans (N.pow_index_mem g)
    have h₂ : q ^ k • f g = 0 := by
      rw [nsmul_eq_mul, ← (f g).natCast_zmod_val, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      exact e.dvd.trans (mul_dvd_mul_left _ (hζ.dvd_of_pow_eq_one _ hg))
    exact (nsmul_eq_zero_iff_of_coprime (hq.coprime_pow_of_not_dvd hN)).1 ⟨h₁, h₂⟩
  · obtain ⟨y, y0, hy : ∀ g : Γ, g • y = algebraMap κ F (ψ (f g)) * y⟩ :=
      h.exists_eigenvector (ψ.toMonoidHom.comp hf.toMonoidHom)
        ((isOpen_discrete {c | ψ c = 1}).preimage hf.1)
    obtain ⟨a, ha⟩ := exists_algebraMap K (z := y ^ m) fun g : Γ => by
      rw [smul_pow', hy, mul_pow, ← map_pow, AddChar.zmodChar_apply, pow_right_comm, hζ.pow_eq_one]
      simp
    exact ⟨y, a, y0, (map_ne_zero (algebraMap K F)).1 (ha ▸ pow_ne_zero m y0), ha, hy⟩

variable [IsGalois K F] {n : ℕ} [NeZero n]

theorem residue {f : Γ → ZMod n} (hf : IsHom f) (W : HPlace κ F)
    (H : ∀ W' : HPlace κ F, (∀ g : Γ, g • W.1 ≠ W'.1) → ∀ g : Γ, g • W'.1 = W'.1 → f g = 0)
    {g : Γ} (hg : g • W.1 = W.1) : f g = 0 := by
  obtain ⟨m, ψ, m0, -, -, inj, root⟩ := h.kummer hq n
  obtain ⟨y, a, y0, a0, ha, hy⟩ := root f hf
  refine inj f hf g ((h.dvd_ord_below_iff W y0 m0 ha hy).1
    (dvd_ord_of_forall_ne h.isFunField a0 fun V ne => ?_) g hg)
  obtain ⟨W', rfl⟩ := exists_above F V
  refine (h.dvd_ord_below_iff W' y0 m0 ha hy).2 fun g hg => ?_
  rw [H W' (fun k hk => ne (h.below_eq_below.2 ⟨k, hk⟩).symm) g hg, ψ.map_zero_eq_one]

theorem card_unramified_le (hκ : ∀ c : κ, IsIntegral ℤ c) {γ : ℕ} (hγ : IsGenus κ K γ) {X : Type}
    {f : X → Γ → ZMod n} (distinct : f.Injective) (hf : ∀ i, IsHom (f i))
    (H : ∀ i (W : HPlace κ F) (g : Γ), g • W.1 = W.1 → f i g = 0) :
    Finite X ∧ Nat.card X ≤ n ^ (2 * γ) := by
  obtain ⟨m, ψ, m0, hm, le, inj, root⟩ := h.kummer hq n
  choose y a y0 a0 ha hy using fun i => root _ (hf i)
  have mem (i : X) : Units.mk0 _ (a0 i) ∈ twU κ K ∅ m := by
    obtain ⟨E, hE⟩ := exists_isDivOf h.isFunField _ (a0 i)
    refine ⟨E, hE, fun V _ => ?_⟩
    obtain ⟨W, rfl⟩ := exists_above F V
    rw [← ord_eq h.isFunField hE, h.dvd_ord_below_iff W (y0 i) m0 (ha i) (hy i)]
    exact fun g hg => by rw [H i W g hg, ψ.map_zero_eq_one]
  obtain ⟨_, card⟩ := twS2Count κ K ∅ γ m ⟨‹_›, h.isFunField, hγ, Nat.pos_of_ne_zero m0, hm⟩ hκ
  have emb : Function.Injective fun i =>
      (QuotientGroup.mk ⟨_, mem i⟩ : twU κ K ∅ m ⧸ (twPow K m).subgroupOf (twU κ K ∅ m)) := by
    intro i j e
    obtain ⟨b, hb⟩ := QuotientGroup.eq.1 e
    replace hb : b.1 ^ m = (a i)⁻¹ * a j := congrArg Units.val hb
    obtain ⟨c, hc⟩ := exists_constant_of_pow_eq κ (y := y j) (z := y i * algebraMap K F b) m0
      (by simp [y0]) (by rw [mul_pow, ← ha, ← ha, ← map_pow, hb, ← map_mul, mul_inv_cancel_left₀ (a0 i)])
    refine distinct (funext fun g => sub_eq_zero.1 (inj _ ((hf i).sub (hf j)) g ?_))
    have : ψ (f i g) = ψ (f j g) := (algebraMap κ F).injective <| mul_right_cancel₀ (y0 j) <| by
      rw [← hy j, hc, smul_mul', smul_mul', hy i, smul_constant K, smul_algebraMap]
      ring
    rw [ψ.map_sub_eq_div, this, div_self (ψ.val_isUnit _).ne_zero]
  exact ⟨.of_injective _ emb,
    ((Nat.card_le_card_of_injective _ emb).trans card.le).trans (Nat.pow_le_pow_left le _)⟩

end IsCover
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line.Residue
