import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ParabolicAmalgam.BlockLattices
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon.Norm
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.ResidueFormula
open Matrix ArtinAllFields.Cx Lc ParabolicAmalgam NumberField Function
open ArtinSoluble.Z.K.Ad (val)
attribute [-simp] coe_units_inv
variable {n : ℕ} {K : Type} [Field K] [NumberField K] {S : Set (Pl K)} {v : Pl K}

theorem exists_res (hv : v ∉ S) : ∃ (F : Type) (_ : Field F) (_ : Fintype F) (res : adelesIntegralOffS S →+* F),
    Fintype.card F = Ideal.absNorm v.asIdeal ∧ Surjective res ∧ ∀ x, res x = 0 ↔ val v x.1 < 1 := by
  let m : Ideal (adelesIntegralOffS S) := ⟨⟨⟨{x | val v x.1 < 1}, fun a b => (val v).map_add_lt a b⟩, by simp⟩, fun c x (h : val v x.1 < 1) =>
    ((val v).map_mul c x).trans_lt (mul_lt_one_of_nonneg_of_lt_one_right (mem_adelesIntegralOffS.1 c.2 v hv) (by simp) h)⟩
  have hm x : Ideal.Quotient.mk m x = 0 ↔ val v x.1 < 1 := Ideal.Quotient.eq_zero_iff_mem
  let j : 𝓞 K →+* adelesIntegralOffS S := ((algebraMap K (Af K)).comp (algebraMap (𝓞 K) K)).codRestrict _ fun a => mem_adelesIntegralOffS.2 fun w _ => ArtinSoluble.Z.K.Ad.alg_mem a w
  have hj a : val v (j a).1 < 1 ↔ a ∈ v.asIdeal := by
    rw [show val v (j a).1 = _ from ArtinSoluble.Z.K.Ad.val_alg _]; exact v.valuation_lt_one_iff_mem a
  have su : Surjective ((Ideal.Quotient.mk m).comp j) := fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨π, h1, h2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    obtain ⟨a, ha⟩ := ArtinSoluble.Z.K.Ad.approx_box (fun _ : Unit => idem Sᶜ * x.1) (m := (π : K)) (by simpa)
    replace ha w : val w (algebraMap K _ (a ()) - idem Sᶜ * x.1) ≤ w.valuation K π := ArtinSoluble.Z.K.Ad.mem_box.1 ha () w trivial
    obtain ⟨b, hb⟩ := ArtinSoluble.Z.K.Ad.of_alg_mem (x := a ()) (by
      simpa using (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K).add_mem (fun w => (ha w).trans (w.valuation_le_one π)) (idem_mem.2 x.2))
    refine ⟨b, Ideal.Quotient.eq.2 (?_ : val v (algebraMap K _ (b : K) - x.1) < 1)⟩
    simpa [hb, ArtinSoluble.Z.K.Ad.val_eq, ArtinSoluble.Z.K.Ad.ev_idem, hv] using (ha v).trans_lt ((v.valuation_lt_one_iff_mem π).2 h1)
  let e : 𝓞 K ⧸ v.asIdeal ≃+* adelesIntegralOffS S ⧸ m :=
    (Ideal.quotEquivOfEq (Ideal.ext fun a => ((hm _).trans (hj a)).symm)).trans (RingHom.quotientKerEquivOfSurjective su)
  have : Finite (𝓞 K ⧸ v.asIdeal) := (Ideal.absNorm_ne_zero_iff _).1 (EpsilonCharacter.absNorm_ne v)
  let _ := Ideal.Quotient.field v.asIdeal
  let _ := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  exact ⟨𝓞 K ⧸ v.asIdeal, inferInstance, inferInstance, e.symm.toRingHom.comp (Ideal.Quotient.mk m), Nat.card_eq_fintype_card.symm,
    e.symm.surjective.comp Ideal.Quotient.mk_surjective, fun x => e.symm.map_eq_zero_iff.trans (hm x)⟩

theorem div_mem (hv : v ∉ S) (x : Af K) : x * (unif v)⁻¹.val ∈ adelesIntegralOffS S ↔ x ∈ adelesIntegralOffS S ∧ val v x < 1 := by
  have k (a : WithZero (Multiplicative ℤ)) : a * (WithZero.exp (-1))⁻¹ ≤ 1 ↔ a < 1 := by
    induction a using WithZero.expRecOn with
    | zero => simp
    | exp a => rw [← WithZero.exp_neg, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp, WithZero.exp_lt_exp]; omega
  simp only [mem_adelesIntegralOffS, _root_.map_mul, map_units_inv, valuation_unif]
  refine ⟨fun h => ?_, fun h w hw => ?_⟩
  · have := (k _).1 (by simpa only [if_true] using h v hv)
    exact ⟨fun w hw => if e : w = v then e ▸ this.le else by simpa [e] using h w hw, this⟩
  · split_ifs with e
    exacts [(k _).2 (e ▸ h.2), by simpa using h.1 w hw]

variable (S) in
def IsSIntegralVector (w : Fin n → Af K) : Prop := ∀ j, w j ∈ adelesIntegralOffS S

theorem exists_step (hv : v ∉ S) (b : Mat K n n) (hb : ∀ i, IsSIntegralVector S (b i)) (lt : val v b.det < 1) : ∃ (E : GA K n) (e : Fin n → Af K),
    E.det = (unif v)⁻¹ ∧ (∀ i, IsSIntegralVector S ((b * E.val) i)) ∧ (∀ x : adelesIntegralOffS S, IsSIntegralVector S ((x.1 • e) ᵥ* E.val) ↔ val v x.1 < 1) ∧
      ∀ w, IsSIntegralVector S w ↔ ∃ x : adelesIntegralOffS S, IsSIntegralVector S ((w - x.1 • e) ᵥ* E.val) := by
  obtain ⟨z, i, hz, hi, hk⟩ : ∃ z i, IsSIntegralVector S z ∧ z i = 1 ∧ ∀ k, val v (b k ⬝ᵥ z) < 1 := by
    obtain ⟨F, _, _, res, -, su, ker⟩ := exists_res hv
    obtain ⟨b, rfl⟩ : ∃ b' : Matrix _ _ (adelesIntegralOffS S), (adelesIntegralOffS S).subtype.mapMatrix b' = b := ⟨of fun i j => ⟨_, hb i j⟩, rfl⟩
    rw [← RingHom.map_det] at lt
    obtain ⟨z, hz, e⟩ := exists_mulVec_eq_zero_iff.2 ((res.map_det b).symm.trans ((ker _).2 lt))
    obtain ⟨i, hi : z i ≠ 0⟩ := ne_iff.1 hz
    have this j : ∃ x, res x = z j / z i ∧ (j = i → x = 1) := if e : j = i then ⟨1, by simp [e, hi]⟩ else (su _).imp fun _ h => ⟨h, (absurd · e)⟩
    choose x h1 h2 using this
    refine ⟨fun j => x j, i, fun j => (x j).2, by simp [h2], fun k => ?_⟩
    have e : ∑ j, res (b k j) * z j = 0 := congrFun e k
    simpa [dotProduct] using (ker (∑ j, b k j * x j)).1 (by simp [h1, ← mul_div_assoc, ← Finset.sum_div, e])
  let E := updateCol (1 : Mat K n n) i fun j => z j * (unif v)⁻¹.val
  have hd : E.det = (unif v)⁻¹.val := by rw [← cramer_apply, cramer_one]; simp [hi]
  have dot {w} (h : IsSIntegralVector S w) : w ⬝ᵥ z ∈ adelesIntegralOffS S := sum_mem fun j _ => mul_mem (h j) (hz j)
  have key w : IsSIntegralVector S (w ᵥ* E) ↔ IsSIntegralVector S w ∧ val v (w ⬝ᵥ z) < 1 := by
    have this j : (w ᵥ* E) j = if j = i then (w ⬝ᵥ z) * (unif v)⁻¹.val else w j := by
      split_ifs with e <;> simp [E, vecMul, dotProduct, e, Finset.sum_mul, mul_assoc, one_apply]
    refine ⟨fun h => ?_, fun h j => ?_⟩
    · have h1 := (div_mem hv (w ⬝ᵥ z)).1 (by simpa [this] using h i)
      have h2 j (e : j ≠ i) : w j ∈ adelesIntegralOffS S := by simpa [this, e] using h j
      refine ⟨fun j => if e : j = i then ?_ else h2 j e, h1.2⟩
      simpa [dotProduct, hi, e] using sub_mem h1.1 (sum_mem (t := Finset.univ.erase i) fun j k => mul_mem (h2 j (by simpa using k)) (hz j))
    · rw [this]; split_ifs
      exacts [(div_mem hv _).2 ⟨dot h.1, h.2⟩, h.1 j]
  have one (x : adelesIntegralOffS S) : IsSIntegralVector S (x.1 • Pi.single i (1 : Af K)) := fun j => by by_cases e : j = i <;> simp [e]
  refine ⟨((isUnit_iff_isUnit_det E).2 (hd ▸ Units.isUnit _)).unit, Pi.single i 1, Units.ext hd, fun k => (key (b k)).2 ⟨hb k, hk k⟩,
    fun x => (key _).trans (by simp [one x, hi]), fun w => ⟨fun h => ?_, fun ⟨x, h⟩ j => ?_⟩⟩
  · exact ⟨⟨_, dot h⟩, (key _).2 ⟨fun j => sub_mem (h j) (one _ j), by simp [hi]⟩⟩
  · simpa using add_mem (((key _).1 h).1 j) (one x j)

theorem idele_induction {P : (Af K)ˣ → Prop} (h : ∀ x : (Af K)ˣ, (∀ v, val v x.val < 1 → P (x * (unif v)⁻¹)) → P x) (x) : P x := by
  let D (x : (Af K)ˣ) : Pl K →₀ ℕ := .ofSupportFinite (fun v => (-WithZero.log (val v x.val)).toNat)
    ((EpsilonCharacter.finite_log x).subset fun v => by simp only [mem_support]; omega)
  induction e : D x using WellFoundedLT.induction generalizing x with | _ m ih
  refine h x fun v lt => ih _ ?_ _ rfl
  have l : WithZero.log (val v x.val) < 0 := (WithZero.log_lt_iff_lt_exp (EpsilonCharacter.val_ne v x)).2 lt
  have k w : D (x * (unif v)⁻¹) w = (-(WithZero.log (val w x.val) + if w = v then 1 else 0)).toNat := by
    simp only [D, Finsupp.ofSupportFinite_coe]
    rw [Units.val_mul, _root_.map_mul, WithZero.log_mul (EpsilonCharacter.val_ne _ _) (EpsilonCharacter.val_ne _ _), map_units_inv, valuation_unif]
    split_ifs <;> simp
  have k' w : D x w = (-WithZero.log (val w x.val)).toNat := rfl
  rw [← e]
  exact Finsupp.lt_def.2 ⟨fun w => by rw [k, k']; split_ifs <;> omega, v, by rw [k, k', if_pos rfl]; omega⟩

theorem inv_int (b : GA K n) (hb : ∀ i, IsSIntegralVector S (b.val i)) (h : ∀ v ∉ S, ¬val v b.det.val < 1) : IsSUnit S b.det ∧ ∀ i, IsSIntegralVector S (b⁻¹.val i) := by
  obtain ⟨c, hc⟩ : ∃ b' : Matrix _ _ (adelesIntegralOffS S), (adelesIntegralOffS S).subtype.mapMatrix b' = b.val := ⟨of fun i j => ⟨_, hb i j⟩, rfl⟩
  have un : IsSUnit S b.det := fun v hv => le_antisymm (mem_adelesIntegralOffS.1 (by
    rw [GeneralLinearGroup.val_det_apply, ← hc, ← RingHom.map_det]; exact c.det.2) v hv) (not_lt.1 (h v hv))
  refine ⟨un, fun i j => ?_⟩
  rw [coe_units_inv, inv_def, ← GeneralLinearGroup.val_det_apply, Ring.inverse_unit, ← hc, ← RingHom.map_adjugate]
  exact mul_mem (mem_adelesIntegralOffS.2 fun v hv => by rw [map_units_inv, un v hv, inv_one]) (c.adjugate i j).2

end ArtinAllFields.Zeta.ResidueFormula
