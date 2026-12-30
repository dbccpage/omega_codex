import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ResidueFormula.UnitCharacters
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneChains.Units
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.Zeta.ResidueFormula
open ArtinAllFields.Cx
variable {p q r : ℕ} [hp : Fact p.Prime] [NeZero q] {K R : Type} [Field K] [NumberField K] [CommRing R] (X : Side p K) {S : Set (Pl K)}
  (lev : IsLev p S) {u : Fin (r + 1) → Kˣ} {σ : Fin (r + 1)} {τ : Fin (r + 1) → Chr q K} {ψ : Fin (r + 1) → Chr p K} (hτ : IsBasis S u σ τ ψ)

variable (S τ) in
def tau (a : Fin (r + 1)) : Additive (S.unit K) →+ ZMod q := .mk' (fun g => (RankOneChains.onK S (τ a) g.toMul.1).toAdd) (by simp)

def bas (a : Fin (r + 1)) : S.unit K := ⟨u a, fun v hv => (ArtinSoluble.Z.K.Ad.val_alg _).symm.trans (hτ.unit a v hv)⟩

theorem tau_bas (a b) : tau S τ a (.ofMul (bas hτ b)) = if a = b then 1 else 0 := congrArg Multiplicative.toAdd (hτ.dual a b)

include hτ in
theorem exists_frame : ∃ fr : Kˣ → Additive (S.unit K), (∀ (g : S.unit K) x, fr (g * x) = .ofMul g + fr x) ∧
    ∀ a x, tau S τ a (fr x) = (RankOneChains.onK S (τ a) x).toAdd := by
  obtain ⟨ν, hν⟩ : ∃ ν : Kˣ → Additive (S.unit K), ∀ (g : S.unit K) x, ν (g * x) = .ofMul g + ν x := by
    obtain ⟨ν, h⟩ := exists_coord (S.unit K).subtype.toAdditive Subtype.val_injective
    exact ⟨fun x => ν (.ofMul x), fun g x => by rw [mul_comm, add_comm]; exact h (.ofMul x) (.ofMul g)⟩
  refine ⟨fun x => ν x + ∑ a, ((RankOneChains.onK S (τ a) x).toAdd - tau S τ a (ν x)).val • .ofMul (bas hτ a), fun g x => ?_, fun a x => by simp [tau_bas]⟩
  have this a : (RankOneChains.onK S (τ a) g).toAdd = tau S τ a (.ofMul g) := rfl
  simp only [hν, map_mul, toAdd_mul, this, map_add, add_sub_add_left_eq_sub, add_assoc]

include X lev

theorem isUnits : IsUnits p (fun a => Additive.ofMul (bas hτ a)) σ (tau S τ) := by
  have re : IsRetr p S (τ σ) := ⟨hτ.pow, hτ.smooth σ, u σ, hτ.root, by simp [hτ.dual]⟩
  refine ⟨hτ.pow, ?_, (RankOneChains.dirichlet lev.finite).1, Additive.toMul.injective (Subtype.ext hτ.root), tau_bas hτ,
    fun g e h => Additive.toMul.injective (Subtype.ext (RankOneChains.eq_one_of_pow re h (congrArg (·.toMul.1) e))), fun g h => ?_⟩
  · obtain ⟨k, hk⟩ := X.even_deg
    have : 0 < deg K := Fintype.card_pos
    have := hτ.card
    unfold rk at this; omega
  obtain rfl := hτ.card
  have dv : p ∣ q := by obtain ⟨e, h⟩ := hτ.pow; simp [h]
  have du a b : RankOneChains.onK S (τ a) (u b) = _ := hτ.dual a b
  have D := RankOneChains.isDual lev.finite re (u := fun a => u (σ.succAbove a))
    (t := fun a => (ZMod.castHom dv (ZMod p)).toAddMonoidHom.toMultiplicative.comp (RankOneChains.onK S (τ (σ.succAbove a))))
    (fun a => ⟨(bas hτ _).2, by simp [du]⟩) (fun a b => by simp [du, -ZMod.castHom_apply])
  obtain ⟨k, hk⟩ := Subgroup.mem_closure_range_iff_of_fintype.1
    ((Subgroup.closure (.range fun a => u (σ.succAbove a))).pow_relIndex_mem (K := S.unit K ⊓ (RankOneChains.onK S (τ σ)).ker) (g := g.toMul.1) ⟨g.toMul.2, h σ⟩)
  have hN := mt (ZMod.natCast_eq_zero_iff _ _).2 D.index
  generalize Subgroup.relIndex (G := Kˣ) _ _ = N at hk hN
  have e : N • g = ∑ a, k a • Additive.ofMul (bas hτ (σ.succAbove a)) := Additive.toMul.injective (Subtype.ext (by simpa [bas] using hk))
  have dk a : (p : ℤ) ∣ k a := (Int.natCast_dvd_natCast.2 dv).trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by
    simpa [h, tau_bas] using (congrArg (tau S τ (σ.succAbove a)) e).symm))
  choose l hl using dk
  simp only [hl, mul_smul, ← Finset.smul_sum, natCast_zsmul] at e
  obtain ⟨x, y, b⟩ := Nat.isCoprime_iff_coprime.2 (hp.1.coprime_iff_not_dvd.2 hN)
  refine ⟨x • g + y • ∑ a, l a • Additive.ofMul (bas hτ (σ.succAbove a)), ?_⟩
  rw [smul_add, smul_comm p y, ← e, smul_comm p x, ← natCast_zsmul, ← natCast_zsmul, ← mul_smul, ← mul_smul, ← add_smul, b, one_smul]

omit X lev in
theorem root_tame {v : Pl K} {ζ : K} (h : IsPrimitiveRoot ζ p) (l : v.valuation K (ζ - 1) < 1) : v ∈ wild p K := by
  have m : h.toInteger - 1 ∈ v.asIdeal := (v.valuation_lt_one_iff_mem (K := K) _).1 l
  have := congrArg (Ideal.Quotient.mk v.asIdeal) (h.toInteger_isPrimitiveRoot.geom_sum_eq_zero hp.1.one_lt)
  simp only [map_sum, map_pow, Ideal.Quotient.eq.2 m] at this
  exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using this)

include hτ in
theorem kummer (ρ : ZMod q →+* R) (ch : (p : R) = 0) : ∃ c : Rˣ, ∀ v ∉ S, ∀ (Y : Type) [CommGroup Y] [Fintype Y] [IsCyclic Y] (f : S.unit K →* Y),
    Fintype.card Y = Ideal.absNorm v.asIdeal - 1 → (∀ x y, f x = f y ↔ v.valuation K (x.1.val - y.1.val) < 1) →
    ∀ A Z, Residue (R := R) (tau S τ σ) f.toAdditive A Z → ∀ η, CyclicPatchedModules.deg η = r → A (fun _ => word ρ σ (tau S τ) η) =
      c * Z (fun _ => word ρ σ (tau S τ) (.ofFn (some ∘ σ.succAbove))) * ∑ i, (CyclicPatchedModules.alt (some i :: η) : R) * (ψ i (unif v)).toAdd.val := by
  obtain ⟨e, hq⟩ := hτ.pow
  obtain ⟨ζ, hζ, km⟩ := hτ.kummer
  obtain ⟨z, hz⟩ : ∃ z, z = bas hτ σ ^ p ^ e := ⟨_, rfl⟩
  have root : bas hτ σ ^ q = 1 := Subtype.ext hτ.root
  have zp : z ^ p = 1 := by rw [hz, ← pow_mul, ← pow_succ, ← hq, root]
  have z1 : z ≠ 1 := fun k => by
    have := congrArg (fun x => tau S τ σ (.ofMul x)) k
    simp only [hz, ofMul_pow, map_nsmul, tau_bas, if_true, nsmul_one, ofMul_one, map_zero, ZMod.natCast_eq_zero_iff] at this
    rw [hq, Nat.pow_dvd_pow_iff_le_right hp.1.one_lt] at this; omega
  have pz : IsPrimitiveRoot z.1.val p := (orderOf_eq_prime zp z1 ▸ IsPrimitiveRoot.orderOf z : IsPrimitiveRoot z p).map_of_injective
    (f := (Units.coeHom K).comp (S.unit K).subtype) (Units.val_injective.comp Subtype.val_injective)
  obtain ⟨c, -, cop, rfl⟩ := pz.isPrimitiveRoot_iff.1 hζ
  have uc : IsUnit (c : R) := by simpa [ch, isCoprime_zero_right] using cop.cast (R := R)
  refine ⟨(-1) ^ σ.1 * uc.unit, fun v hv Y _ _ _ f card hf A Z res η hη => ?_⟩
  have fz : f z ≠ 1 := fun k => hv (lev.wild (root_tame pz ((hf z 1).1 (by rw [k, map_one]))))
  have o : addOrderOf (Additive.ofMul (f (bas hτ σ))) = q :=
    (orderOf_eq_prime_pow (x := f (bas hτ σ)) (p := p) (n := e) (by rwa [← map_pow, ← hz]) (by rw [← hq, ← map_pow, root, map_one])).trans hq.symm
  obtain ⟨ι, inj, hι⟩ : ∃ ι : ZMod q →+ Additive Y, Function.Injective ι ∧ ι 1 = .ofMul (f (bas hτ σ)) := by
    have k (m : ℤ) : m • Additive.ofMul (f (bas hτ σ)) = 0 ↔ (q : ℤ) ∣ m := by rw [← addOrderOf_dvd_iff_zsmul_eq_zero, o]
    refine ⟨ZMod.lift q ⟨zmultiplesHom _ (.ofMul (f (bas hτ σ))), (k _).2 dvd_rfl⟩,
      (ZMod.lift_injective q).2 fun m h => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ((k m).1 h), ?_⟩
    rw [← Int.cast_one (R := ZMod q), ZMod.lift_coe]; simp
  obtain ⟨k, t, hk, ht, main⟩ := (isUnits X lev hτ).gauss (κ := f.toAdditive) inj hι ρ ch X.odd res
  have key i : ρ (t (.ofMul (bas hτ i))) = c * (ψ i (unif v)).toAdd.val := by
    obtain ⟨m, hm⟩ := ZMod.natCast_zmod_surjective (t (.ofMul (bas hτ i)))
    have h1 := ht (.ofMul (bas hτ i))
    rw [← hm, ← nsmul_one m, map_nsmul, hι] at h1
    replace h1 : f (bas hτ σ) ^ m = f (bas hτ i) ^ k := h1
    have h2 := (hf (bas hτ i ^ ((Ideal.absNorm v.asIdeal - 1) / p)) ((z ^ c) ^ (ψ i (unif v)).toAdd.val)).2 (km i v hv)
    have h3 : (Ideal.absNorm v.asIdeal - 1) / p = k * p ^ e :=
      Nat.div_eq_of_eq_mul_left hp.1.pos (by rw [← card, ← Fintype.card_additive, hk, hq]; ring)
    rw [h3, map_pow, pow_mul, ← h1, pow_right_comm, ← map_pow, ← hz, ← pow_mul, map_pow, pow_eq_pow_iff_modEq,
      orderOf_eq_prime (p := p) (by rw [← map_pow, zp, map_one]) fz] at h2
    obtain ⟨j, hj⟩ := h2.dvd
    have := congrArg (Int.cast (R := R)) hj
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ch, zero_mul] at this
    rw [← hm, map_natCast, sub_eq_zero.1 this]
  simp only [main η hη, key, Finset.mul_sum, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, IsUnit.unit_spec]
  exact Finset.sum_congr rfl fun _ _ => by ring

end ArtinAllFields.Zeta.ResidueFormula
