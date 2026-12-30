import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part18
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part19

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.OrbifoldSurfaceGroup ProPGrothendieck.CurveTowers.T.B
open ProPGrothendieck.CurveTowers.A.P (Su padicInt_isUnit_of_not_prime_dvd)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {γ r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p (γ + 2) (r + 1) Y.Q}
theorem conj_cusp_mem_Kf_empty (W : Subgroup Y.Q) {d : Y.Q} (m : d ∈ W) (j q y) (e : d = q * S.c j y * q⁻¹) : d ∈ Kf S W ∅ 0 :=
  Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨m, j, q, y, fun o => by obtain ⟨-, z, h, -⟩ := o; simp at h, by split_ifs <;> simp [e]⟩)
theorem Kf_empty_le_ker {t : Y.Q →* Y.Q} (ct : Continuous t) (tc : ∀ i q, t (cu S i q) = 1) (W : Subgroup Y.Q) : Kf S W ∅ 0 ≤ t.ker :=
  Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun d ⟨_, i, q, x, _, e⟩ => show t d = 1 by rw [e, map_pow, map_conj_cusp_eq_one ct tc, one_pow]) (isClosed_singleton.preimage ct)
omit hp in
theorem nodalCurveReduction_holds₃ : UnramifiedClassesPairing := by
  rintro p hp Y γ r S t ⟨g2, ⟨ct, tt, -⟩, tc, cd⟩ U τ kU ⟨⟨kf, cτ, τk⟩, -⟩ ⟨d, td, ud⟩
  obtain ⟨γ, rfl⟩ := Nat.exists_eq_add_of_le' g2
  have : Pf Y.Q := {}
  have := profinite_of_isOpen_subgroup_torsion U.toSubgroup U.isOpen
  have := (padicPowersInProPGroups_holds p).1
  obtain ⟨g, k, T, i, q, e, u, v, cs, -, num, -, key⟩ := gr_cs S U 1
  have kk := index_mul_le_card_cusps_of_ker_le ct tc U kU cs
  have cusp : ∀ b x, ∃ q' j y, (T.c b (ofAdd x)).1 = q' * S.c j y * q'⁻¹ := fun b x => ⟨(v b).1⁻¹ * q b, i b, ofAdd (p ^ e b * ((u b)⁻¹.1 * x)), by
    have := key b ((u b)⁻¹.1 * x)
    rw [Units.mul_inv_cancel_left] at this
    rw [mul_inv_rev, inv_inv, mul_assoc, mul_assoc, ← mul_assoc (q b), ← mul_assoc (q b * _), this]
    simp⟩
  have mT : ∀ b x, (T.c b (ofAdd x)).1 ∈ Kf S U.toSubgroup ∅ 0 := fun b x => let ⟨q', j, y, o⟩ := cusp b x; conj_cusp_mem_Kf_empty _ (T.c b (ofAdd x)).2 j q' y o
  have kt := Kf_empty_le_ker ct tc (S := S)
  have mU : ∀ x : U.toSubgroup, t x ∈ U.toSubgroup := fun x => by
    have : x.1⁻¹ * t x ∈ U.toSubgroup := kU (by simp [tt])
    simpa using mul_mem x.2 this
  let t' : U.toSubgroup →* U.toSubgroup := (t.comp U.toSubgroup.subtype).codRestrict _ mU
  have ht : ∀ x, (t' x).1 = t x := fun _ => rfl
  have ct' : Continuous t' := (ct.comp continuous_subtype_val).subtype_mk _
  have t2 : ∀ x, t' (t' x) = t' x := fun x => Subtype.ext (tt x)
  obtain ⟨χ, cχ, χk, ne⟩ := exists_pairing_ne_zero_through_retraction (S := S) ct tt cd U kU T num kk (fun b => kt _ (mT b 1)) t' ht τ cτ (fun b => τk _ (mT b 1)) d td ud
  have χt : ∀ x, χ (t' x) = χ x := fun x => by
    have := χk ((t' x)⁻¹ * x) (by simp [ht, tt])
    rwa [map_mul, map_inv, inv_mul_eq_one] at this
  let m : Multiplicative ℤ_[p] →* Multiplicative (ZMod p) := PadicInt.toZMod.toAddMonoidHom.toMultiplicative
  have km : ∀ x : ℤ_[p], (p : ℤ_[p]) ∣ x ↔ PadicInt.toZMod x = 0 := fun x => by rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  let σ₀ : Fin (k + 2 * g + 2 + 2) ≃ Fin k ⊕ Fin (g + 2) ⊕ Fin (g + 2) := Fintype.equivOfCardEq (by simp; omega)
  have fe := Fe_cusps_succ_and_surface_generators T σ₀
  obtain ⟨s₀, h0⟩ := exists_continuous_hom_map_basis fe (padicPowersInProPGroups_holds p).2.1 fun i => ofAdd (((χ ((Sum.elim (fun i => T.c i.succ (ofAdd 1)) (Sum.elim T.a T.b) ∘ σ₀) i)).toAdd.val : ℕ) : ℤ_[p])
  have ms : m.comp s₀.toMonoidHom = χ := (fe.2 _ (.of_card (n := 1) (by simp)) (χ ∘ _)).unique
    ⟨let ⟨_, a, b⟩ := exists_locallyConstant_character_toZMod s₀.toMonoidHom s₀.continuous; (MonoidHom.ext b : _ = m.comp s₀.toMonoidHom) ▸ a, funext fun i => toAdd.injective (show PadicInt.toZMod (s₀ _).toAdd = _ by rw [h0]; simp)⟩
    ⟨(IsLocallyConstant.iff_continuous _).2 cχ, rfl⟩
  have m1 : ∀ x, PadicInt.toZMod (s₀ (t' x)).toAdd = (χ x).toAdd := fun x => (congrArg toAdd (DFunLike.congr_fun ms (t' x))).trans (congrArg toAdd (χt x))
  obtain ⟨x₀, hx⟩ : ∃ x₀, (χ x₀).toAdd ≠ 0 := by
    by_contra! o
    exact ne (by simp [o])
  obtain ⟨c, hc⟩ := (padicInt_isUnit_of_not_prime_dvd (x := (s₀ (t' x₀)).toAdd) fun o => hx ((m1 x₀).symm.trans ((km _).1 o))).exists_left_inv
  let s : U.toSubgroup →* Multiplicative ℤ_[p] := ((AddMonoidHom.mulLeft c).toMultiplicative.comp s₀.toMonoidHom).comp t'
  have hs : ∀ x, (s x).toAdd = c * (s₀ (t' x)).toAdd := fun _ => rfl
  have cm : Continuous fun x : ℤ_[p] => c * x := continuous_mul_left c
  have cs' : Continuous s := (continuous_ofAdd.comp (cm.comp continuous_toAdd)).comp (s₀.continuous.comp ct')
  have sk : ∀ x : U.toSubgroup, t x = 1 → s x = 1 := fun x o => toAdd.injective (by rw [hs, show t' x = 1 from Subtype.ext o]; simp)
  have sσ : s (t' x₀) = ofAdd 1 := toAdd.injective (by rw [hs, t2, hc]; rfl)
  have sm : ∀ x, PadicInt.toZMod (s x).toAdd = PadicInt.toZMod c * (χ x).toAdd := fun x => by rw [hs, map_mul, m1]
  have c0 : PadicInt.toZMod c ≠ 0 := fun o => by simpa [o] using congrArg PadicInt.toZMod hc
  have n2 : (2 : ZMod p) ≠ 0 := fun o => Y.odd ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast o)))
  have lk : ∀ x : U.toSubgroup, x.1 ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ s 1 ↔ (p : ℤ_[p]) ∣ (s x).toAdd := fun x => (mem_Lk_iff s 1 x.1).trans ⟨fun ⟨_, o⟩ => by simpa using o, fun o => ⟨x.2, by simpa using o⟩⟩
  have no : ¬ ∃ a, CurveTowers.T.B.IsClassKillingSubgroup (Kf S U.toSubgroup ∅ 0) (CurveTowers.T.B.CharacterLevelSubgroup₂ s 1) a ∧ ∀ d : U.toSubgroup, d.1 ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ s 1 → (p : ℤ_[p]) ∣ a ((t' x₀).1⁻¹ * d * (t' x₀)) - a d - (τ d).toAdd := by
    rintro ⟨a, ⟨-, ⟨-, ad⟩, ak⟩, rel⟩
    obtain ⟨u', v', e', hu, hv, he, hz⟩ := exists_cochain_bounding_product_of_layer s τ (t' x₀) sσ (fun x => a x.1) (fun x y a b => ad x.1 ((lk x).2 a) y.1 ((lk y).2 b)) fun d o => rel d ((lk d).2 o)
    have sc : ∀ b, s (T.c b (ofAdd 1)) = 1 := fun b => sk _ (kt _ (mT b 1))
    have := two_mul_symplecticSum_add_sum_cusps_eq_zero u' v' e' he T.a T.b (fun b => T.c b (ofAdd 1)) T.one fun b => toAdd.injective (by simp [hv, sc, τk _ (mT b 1)])
    rw [Finset.sum_eq_zero (fun b _ => hz _ (sc b) (ak _ (mT b 1))), add_zero, show ∑ k, ((u' (T.a k)).toAdd * (v' (T.b k)).toAdd - (u' (T.b k)).toAdd * (v' (T.a k)).toAdd) =
      -PadicInt.toZMod c * ∑ k, (PadicInt.toZMod (τ (T.a k)).toAdd * (χ (T.b k)).toAdd - PadicInt.toZMod (τ (T.b k)).toAdd * (χ (T.a k)).toAdd) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [hu, hu, hv, hv, sm, sm]; ring] at this
    exact ne (by simpa [n2, c0] using this)
  have rz : ∀ (W : Subgroup Y.Q) (h : W ≤ U.toSubgroup), Kf S W ∅ 0 ≤ W → HasUnitResiduesAt S ∅ (s.comp (Subgroup.inclusion h)) := fun W h l =>
    ⟨⟨l, cs'.comp (continuous_subtype_val.subtype_mk _), fun x o => sk _ (kt W o)⟩, by simp⟩
  refine ⟨s, t' x₀, ⟨kU, cs', fun x o => sk x o⟩, ⟨x₀, rfl⟩, ⟨⟨⟨kf, cτ, τk⟩, by simp⟩, rz _ le_rfl kf, sσ, no⟩, fun B h τ' σ' eσ r' nm => ⟨r', rz _ h r'.1.1, (congrArg s eσ).trans sσ, ?_⟩⟩
  rintro ⟨a', gl, rel⟩
  obtain ⟨a, g1, g2⟩ := exists_prime_dvd_conj_sub_sub S U B h τ s cs' (fun x o => sk x (kt _ o)) τ' σ' ((congrArg s eσ).trans sσ) nm a' gl rel
  exact no ⟨a, g1, by rw [← eσ]; exact g2⟩
end ProPGrothendieck.CurveTowers.W
