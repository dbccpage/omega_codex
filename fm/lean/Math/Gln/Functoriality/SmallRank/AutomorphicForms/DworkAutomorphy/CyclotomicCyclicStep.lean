import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.MonomialRepresentation
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Hypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.TrivialCharacter
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharactersOnTheLine

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace CyclotomicCyclicStep
variable {N n u : ℕ} {K : Fld}

lemma actsOnRootsOfUnityByPow_mul₂ {g h : G} {a b : ZMod N} (hN : 0 < N) (hg : ActsOnRootsOfUnityByPow N g a) (hh : ActsOnRootsOfUnityByPow N h b) : ActsOnRootsOfUnityByPow N (g * h) (a * b) := by
  intro z hz
  have : NeZero N := ⟨hN.ne'⟩
  rw [AlgEquiv.mul_apply, hh z hz, map_pow, hg z hz, ← pow_mul, ZMod.val_mul]
  exact pow_eq_pow_mod _ hz

lemma actsOnRootsOfUnityByPow_unique_of_prime (hN : N.Prime) {g : G} {a b : ZMod N} (ha : ActsOnRootsOfUnityByPow N g a) (hb : ActsOnRootsOfUnityByPow N g b) : a = b := by
  have : Fact N.Prime := ⟨hN⟩
  obtain ⟨ζ, hζ⟩ := SolubleExtensionTower.ex_prim hN
  have h : ζ ^ a.val = ζ ^ b.val := by rw [← ha ζ hζ.pow_eq_one, hb ζ hζ.pow_eq_one]
  exact ZMod.val_injective N (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h)

lemma actsByPow_one_of_mem_gal_cyclotomic_prime (hN : N.Prime) {g : G} (h : g ∈ Gal (cyc N)) : ActsOnRootsOfUnityByPow N g 1 := fun z hz => by
  have : Fact (1 < N) := ⟨hN.one_lt⟩
  rw [mem_Gal_cyc.1 h z hz, ZMod.val_one, pow_one]

lemma mem_gal_cyclotomic_of_actsByPow_one_prime (hN : N.Prime) {g : G} (h : ActsOnRootsOfUnityByPow N g 1) : g ∈ Gal (cyc N) := mem_Gal_cyc.2 fun z hz => by
  have : Fact (1 < N) := ⟨hN.one_lt⟩
  rw [h z hz, ZMod.val_one, pow_one]

lemma ex_i (par : Par N n u) (hN : N.Prime) (hK0 : K0 N n u ≤ K) {g : G} (hg : g ∈ Gal K) :
    ∃ i : Fin n, ActsOnRootsOfUnityByPow N g ((u : ZMod N) ^ i.val) := by
  obtain ⟨a, ha⟩ := SolubleExtensionTower.exists_actsOnRootsOfUnityByPow_of_prime hN g
  obtain ⟨j, hj, e⟩ := SolubleExtensionTower.memPowersMod_of_mem_gal_K0 par hN (Gal_anti hK0 hg) ha
  exact ⟨⟨j, hj⟩, e ▸ ha⟩

lemma cos_M (par : Par N n u) (hN : N.Prime) (hK0 : K0 N n u ≤ K) {σ : Fin n → G}
    (hσ : ∀ i, σ i ∈ Gal K ∧ ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val)) :
    ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal (K ⊔ cyc N) := by
  intro g hg
  have hc : ∀ j, (σ j)⁻¹ * g ∈ Gal (K ⊔ cyc N) → (σ j)⁻¹ * g ∈ Gal (cyc N) := fun j h => Gal_sup_le_right h
  obtain ⟨i, hi⟩ := ex_i par hN hK0 hg
  refine ⟨i, ?_, fun j hj => ?_⟩
  · refine mem_Gal_sup.2 ⟨mul_mem (inv_mem (hσ i).1) hg, mem_Gal_cyc.2 fun z hz => ?_⟩
    rw [AlgEquiv.mul_apply, hi z hz, ← (hσ i).2 z hz, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  · have h1 : (σ i)⁻¹ * g ∈ Gal (cyc N) := mem_Gal_cyc.2 fun z hz => by
      rw [AlgEquiv.mul_apply, hi z hz, ← (hσ i).2 z hz, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    have h2 := mul_mem h1 (inv_mem (hc j hj))
    have : (σ i)⁻¹ * σ j ∈ Gal (cyc N) := by simpa [mul_assoc] using h2
    exact (FrobeniusMonomialShape.sig_inj hN par.ord (fun i => (hσ i).2) this).symm

lemma key_fd (par : Par N n u) (hN : N.Prime) (hK0 : K0 N n u ≤ K) {g : G}
    (hg : g ∈ Gal (kp (K ⊔ cyc N))) (hgK : g ∈ Gal K) : g ∈ Gal (K ⊔ cyc N) := by
  have : Fact N.Prime := ⟨hN⟩
  obtain ⟨ζ, hζ⟩ := SolubleExtensionTower.ex_prim hN
  have ζ0 : ζ ≠ 0 := hζ.ne_zero hN.ne_zero
  have hζM : ζ ∈ (K ⊔ cyc N : Fld) :=
    (le_sup_right : cyc N ≤ K ⊔ cyc N) (IntermediateField.subset_adjoin _ _ hζ.pow_eq_one)
  have hy : ζ + ζ⁻¹ ∈ kp (K ⊔ cyc N) := hf.mem_maximalRealSubfield_iff₂.2 ⟨add_mem hζM (inv_mem hζM), fun c hc => by
    rw [map_add, map_inv₀, SolubleExtensionTower.conj_root hc hN.pos hζ.pow_eq_one, inv_inv, add_comm]⟩
  have fix := mem_Gal.1 hg _ hy
  rw [map_add, map_inv₀] at fix
  set w := g ζ with hw
  have w0 : w ≠ 0 := by simpa [hw] using ζ0
  have e : (w - ζ) * (w - ζ⁻¹) = 0 := by
    field_simp at fix ⊢
    linear_combination fix
  obtain ⟨i, hi⟩ := ex_i par hN hK0 hgK
  have hiζ := hi ζ hζ.pow_eq_one
  set a : ZMod N := (u : ZMod N) ^ i.val with ha
  have h3 : 3 ≤ N := par.three
  rcases mul_eq_zero.1 e with h | h
  · have h1 : ζ ^ a.val = ζ ^ 1 := by rw [← hiζ, pow_one, ← hw]; exact sub_eq_zero.1 h
    have h2 : a.val = 1 := hζ.pow_inj (ZMod.val_lt _) (by omega) h1
    refine mem_Gal_sup.2 ⟨hgK, mem_Gal_cyc.2 fun z hz => ?_⟩
    rw [hi z hz, h2, pow_one]
  · exfalso
    have h1 : ζ ^ (a.val + 1) = 1 := by
      rw [pow_succ, ← hiζ, ← hw, sub_eq_zero.1 h, inv_mul_cancel₀ ζ0]
    have h2 : ((a.val + 1 : ℕ) : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (hζ.dvd_of_pow_eq_one _ h1)
    have h3' : a = -1 := by
      have : a + 1 = 0 := by simpa using h2
      exact eq_neg_of_add_eq_zero_left this
    have un : a ^ n = 1 := by
      have h5 : (u : ZMod N) ^ n = 1 := par.ord ▸ pow_orderOf_eq_one _
      rw [ha, ← pow_mul, mul_comm, pow_mul, h5, one_pow]
    have odd : Odd n := par.np.odd_of_ne_two par.n2
    rw [h3', odd.neg_one_pow] at un
    have h4 : ((2 : ℕ) : ZMod N) = 0 := by
      have : (2 : ZMod N) = 0 := by linear_combination -un
      exact_mod_cast this
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff _ _).1 h4)
    omega

theorem fd_M (par : Par N n u) (hN : N.Prime) (hK : Fd K) (hK0 : K0 N n u ≤ K) : Fd (K ⊔ cyc N) := by
  have fK := hK.1.fd
  have fC : FiniteDimensional ℚ (cyc N) := M.MonodromyTraceIdentity.fd_cyc hN.pos
  have kL : Gal (kp (K ⊔ cyc N)) ≤ Gal (kp K) := Gal_anti (hu.totally_real_subfield_mono le_sup_left)
  have key := fun g hg hgK => key_fd (g := g) par hN hK0 hg hgK
  refine ⟨⟨hf.totallyReal_maximalRealSubfield₂ _, inf_le_left, inferInstance, fun g hg h hh gn hn => ?_, fun c hc m => ?_,
    fun P _ g hg => ?_⟩, ?_, ?_⟩
  · exact key _ (mul_mem hg hh) (hK.1.two g (kL hg) h (kL hh) (fun z => gn (key g hg z))
      (fun z => hn (key h hh z)))
  · exact hK.1.cx c hc (Gal_anti le_sup_left m)
  · exact key g hg.2 (hK.1.unr P ‹_› ⟨hg.1, kL hg.2⟩)
  · obtain ⟨E, a, b, c⟩ := hK.2.1
    exact ⟨E, a, b.trans le_sup_left, c⟩
  · obtain ⟨m, x, a, b, c⟩ := hK.2.2
    exact ⟨m, x, a, (le_sup_left : K ≤ K ⊔ cyc N) b, c⟩

theorem step_M (par : Par N n u) (hN : N.Prime) (hK : Fd K) (hK0 : K0 N n u ≤ K) {σ : Fin n → G}
    (hσ : ∀ i, σ i ∈ Gal K ∧ ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val))
    (hram : ∀ P : Ideal Zb, P.IsMaximal → Spl K P ∨ Ine P ⊓ Gal K ≤ Gal (K ⊔ cyc N)) :
    Step n K (K ⊔ cyc N) := by
  have ex : ∀ g ∈ Gal K, ∃ i : ℕ, ActsOnRootsOfUnityByPow N g ((u : ZMod N) ^ i) := fun g hg => by
    obtain ⟨i, hi⟩ := ex_i par hN hK0 hg
    exact ⟨i.val, hi⟩
  let e : G → ℕ := fun g => if h : g ∈ Gal K then (ex g h).choose else 0
  have he : ∀ g (h : g ∈ Gal K), ActsOnRootsOfUnityByPow N g ((u : ZMod N) ^ e g) := fun g h => by
    simp only [e, dif_pos h]
    exact (ex g h).choose_spec
  have mod : ∀ a b : ℕ, (u : ZMod N) ^ a = (u : ZMod N) ^ b → (a : ZMod n) = b := fun a b h => by
    have h5 : (u : ZMod N) ^ n = 1 := par.ord ▸ pow_orderOf_eq_one _
    obtain ⟨v, hv⟩ : IsUnit (u : ZMod N) := (isUnit_pow_iff par.np.ne_zero).1 (h5 ▸ isUnit_one)
    have h6 : v ^ a = v ^ b := Units.ext (by simpa [hv] using h)
    rw [pow_eq_pow_iff_modEq, ← orderOf_units, hv, par.ord] at h6
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h6
  have mod' : ∀ a : ℕ, (a : ZMod n) = 0 → (u : ZMod N) ^ a = 1 := fun a h => by
    rw [← orderOf_dvd_iff_pow_eq_one, par.ord]
    exact (ZMod.natCast_eq_zero_iff _ _).1 h
  refine ⟨hK, fd_M par hN hK hK0, par.np, le_sup_left,
    ⟨fun g => Multiplicative.ofAdd ((e g : ℕ) : ZMod n), fun a ha b hb => ?_, fun g hg => ?_, ?_⟩, ?_⟩
  · have h1 := actsOnRootsOfUnityByPow_mul₂ hN.pos (he a ha) (he b hb)
    rw [← pow_add] at h1
    have h2 := actsOnRootsOfUnityByPow_unique_of_prime hN (he _ (mul_mem ha hb)) h1
    beta_reduce
    rw [← ofAdd_add, mod _ _ h2]
    push_cast
    rfl
  · constructor
    · intro h
      have h0 : ((e g : ℕ) : ZMod n) = 0 := Multiplicative.ofAdd.injective h
      have h1 := he g hg
      rw [mod' _ h0] at h1
      exact mem_Gal_sup.2 ⟨hg, mem_gal_cyclotomic_of_actsByPow_one_prime hN h1⟩
    · intro h
      have h1 := actsOnRootsOfUnityByPow_unique_of_prime hN (he g hg) (actsByPow_one_of_mem_gal_cyclotomic_prime hN (Gal_sup_le_right h))
      have h2 := mod (e g) 0 (by simpa using h1)
      simp only [Nat.cast_zero] at h2
      beta_reduce
      rw [h2]
      rfl
  · have h1 : 1 < n := par.np.one_lt
    refine ⟨σ ⟨1, h1⟩, (hσ _).1, ?_⟩
    have h2 := actsOnRootsOfUnityByPow_unique_of_prime hN (he _ (hσ ⟨1, h1⟩).1) (hσ ⟨1, h1⟩).2
    have h3 := mod _ _ h2
    beta_reduce
    rw [h3]
    simp
  · exact hram

end CyclotomicCyclicStep
end DworkFamily
