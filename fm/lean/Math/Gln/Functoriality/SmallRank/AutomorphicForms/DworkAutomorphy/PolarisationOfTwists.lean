import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.CharactersOverTowers
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Hypotheses
import Gln.Functoriality.SmallRank.Parts.Part03
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.InducedImage

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
variable {N n u q : ℕ} [Fact q.Prime] {j : Qb →+* Ql q} {J : Jac q j}

lemma iso_gen {m : ℕ} {H : Subgroup G} {r r' : Rep m (Ol q)} (h : Iso H r r') : Iso H (gen r) (gen r') := by
  obtain ⟨X, hX⟩ := h
  exact ⟨Matrix.GeneralLinearGroup.map (algebraMap (Ol q) (Ql q)) X, fun g hg => by simp [gen, hX g hg, map_mul, map_inv]⟩

lemma iso_symm {A : Type} [CommRing A] {m : ℕ} {H : Subgroup G} {r r' : Rep m A} (h : Iso H r r') : Iso H r' r := by
  obtain ⟨X, hX⟩ := h
  exact ⟨X⁻¹, fun g hg => by rw [hX g hg]; group⟩

lemma iso_mono {A : Type} [CommRing A] {m : ℕ} {H H' : Subgroup G} {r r' : Rep m A} (le : H' ≤ H) (h : Iso H r r') :
    Iso H' r r' := by
  obtain ⟨X, hX⟩ := h
  exact ⟨X, fun g hg => hX g (le hg)⟩

lemma tr_iso {m : ℕ} {H : Subgroup G} {r r' : Rep m (Ol q)} (h : Iso H r r') {g : G} (hg : g ∈ H) :
    (gen r' g).val.trace = (gen r g).val.trace := by
  obtain ⟨X, hX⟩ := iso_gen h
  rw [hX g hg, Units.val_mul, Units.val_mul]
  exact Matrix.trace_units_conj _ _

lemma gen_tw_tr {m : ℕ} (R : Rep m (Ol q)) (θ : G → (Ol q)ˣ) (g : G) :
    (gen (TensorProductLifting.tw R θ) g).val.trace = ((θ g : Ol q) : Ql q) * (gen R g).val.trace := by
  have : (gen (TensorProductLifting.tw R θ) g).val = ((θ g : Ol q) : Ql q) • (gen R g).val := by
    show (TensorProductLifting.tw R θ g).val.map _ = _
    rw [CharacterTwistImage.tw_val]
    ext a b
    simp [gen]
  rw [this, Matrix.trace_smul, smul_eq_mul]

lemma n_lt (par : Par N n u) (hN : N.Prime) : n + 1 ≤ N := by
  have : Fact N.Prime := ⟨hN⟩
  have hu : (u : ZMod N) ≠ 0 := fun e => by
    have := pow_orderOf_eq_one (u : ZMod N)
    rw [par.ord, e, zero_pow par.np.ne_zero] at this
    exact zero_ne_one this
  have d : n ∣ N - 1 := par.ord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hu)
  have := Nat.le_of_dvd (by have := hN.two_le; omega) d
  have := hN.two_le
  omega

variable (F : Fam N n u q j J) {k : Fld} {c τ : Qb} {m : ℕ} {c₁ τ₁ : Zb}

lemma iso_sc (fk : FiniteDimensional ℚ k) (k0 : K0 N n u ≤ k) (ck : c ∈ k) (τk : τ ∈ k) (m0 : 0 < m)
    (hc : (c₁ : Qb) = c * (m : Qb) ^ N) (hτ : (τ₁ : Qb) = τ * m) : Iso (Gal k) (F.R c τ) (F.R c₁ τ₁) := by
  rw [hc, hτ]
  exact F.scale₃ k c τ m fk k0 ck τk (natCast_mem _ _) (by exact_mod_cast m0.ne')

lemma mem_c (ck : c ∈ k) (hc : (c₁ : Qb) = c * (m : Qb) ^ N) : (c₁ : Qb) ∈ k := by
  rw [hc]; exact mul_mem ck (pow_mem (natCast_mem _ _) _)
lemma mem_t (τk : τ ∈ k) (hτ : (τ₁ : Qb) = τ * m) : (τ₁ : Qb) ∈ k := by
  rw [hτ]; exact mul_mem τk (natCast_mem _ _)

lemma unr_sc (fk : FiniteDimensional ℚ k) (k0 : K0 N n u ≤ k) (ck : c ∈ k) (τk : τ ∈ k) (m0 : 0 < m)
    (hc : (c₁ : Qb) = c * (m : Qb) ^ N) (hτ : (τ₁ : Qb) = τ * m) {P : Ideal Zb} (hP : P.IsMaximal)
    (hq : (q : Zb) ∉ P) (hN : (N : Zb) ∉ P) (h0 : c₁ ∉ P) (h1 : τ₁ ^ N - c₁ ∉ P) : Unram k P (F.R c τ) := fun g hg => by
  obtain ⟨X, hX⟩ := iso_sc F fk k0 ck τk m0 hc hτ
  have e := F.unr k c₁ τ₁ P _ _ fk k0 (mem_c ck hc) (mem_t τk hτ) hP hq hN (good_mk h0 h1) g hg
  rw [hX g hg.2] at e
  have : F.R c τ g = X⁻¹ * (X * F.R c τ g * X⁻¹) * X := by group
  rw [this, e]; group

lemma tr_sc (fk : FiniteDimensional ℚ k) (k0 : K0 N n u ≤ k) (ck : c ∈ k) (τk : τ ∈ k) (m0 : 0 < m)
    (hc : (c₁ : Qb) = c * (m : Qb) ^ N) (hτ : (τ₁ : Qb) = τ * m) {P : Ideal Zb} (hP : P.IsMaximal)
    (hq : (q : Zb) ∉ P) (hN : (N : Zb) ∉ P) (h0 : c₁ ∉ P) (h1 : τ₁ ^ N - c₁ ∉ P) {φ : G} {r : ℕ}
    (hφ : IsFrob k P φ) (r0 : 0 < r) (hr : GaloisComparison.qq k P ^ r ≡ 1 [MOD N]) :
    (gen (F.R c τ) (φ⁻¹ ^ r)).val.trace = (-1) ^ (N - 2) *
      j (cnt N n u P (Ideal.Quotient.mk P c₁) (Ideal.Quotient.mk P τ₁) (GaloisComparison.qq k P ^ r)) := by
  rw [← F.frob k c₁ τ₁ P _ _ φ r fk k0 (mem_c ck hc) (mem_t τk hτ) hP hq hN (good_mk h0 h1) hφ r0 hr]
  exact (tr_iso (iso_sc F fk k0 ck τk m0 hc hτ) (pow_mem (inv_mem hφ.1) r)).symm

lemma box_sc (hLw : LocalLiftingRing.Laws PadicHodge.D) (fk : FiniteDimensional ℚ k) (k0 : K0 N n u ≤ k) (ck : c ∈ k) (τk : τ ∈ k) (m0 : 0 < m)
    (hc : (c₁ : Qb) = c * (m : Qb) ^ N) (hτ : (τ₁ : Qb) = τ * m) {P : Ideal Zb} (hP : P.IsMaximal)
    (hq : (q : Zb) ∈ P) (hN : (N : Zb) ∉ P) (h0 : c₁ ∉ P) (h1 : τ₁ ^ N - c₁ ∉ P)
    (r : IsRep (Gal k) (F.R c τ)) (r₁ : IsRep (Gal k) (F.R c₁ τ₁)) : TameTaylorWilesSystems.Box n (N - 2) k P (F.R c τ) := by
  obtain ⟨a, M, b, d⟩ := F.cris k c₁ τ₁ P _ _ fk k0 (mem_c ck hc) (mem_t τk hτ) hP hq hN (good_mk h0 h1)
  have t : LocalLiftingRing.At q k P := ⟨fk, hP, hq⟩
  have h := hLw.res n q k k P _ _ t t le_rfl (r₁.mono loc_le) (r.mono loc_le)
    (iso_mono loc_le (iso_gen (iso_symm (iso_sc F fk k0 ck τk m0 hc hτ))))
  exact ⟨h.1 a, M, h.2 M b, d⟩

lemma pol_psi (par : Par N n u) (hN : N.Prime) {K : Fld} (fK : Fd K) (k0 : K0 N n u ≤ K) (cK : c ∈ kp K)
    (τK : τ ∈ kp K) (c0 : c ≠ 0) (τN : τ ^ N ≠ c) {ψ : G → (Ol q)ˣ} (hψ : IsHom (Gal K) ψ)
    (cd : ∀ s ∈ Gal (kp K), s ∉ Gal K → ∀ g ∈ Gal K,
      eps q g ^ (N - n - 1) * (((ψ g : Ol q) : Ql q) * ((ψ (s * g * s⁻¹) : Ol q) : Ql q)) = 1) :
    Pol (kp K) K (eps q) (gen (TensorProductLifting.tw (F.R c τ) fun g => (ψ g)⁻¹)) := by
  intro s hs sn g hg
  have Pl := F.pol K c τ fK.1.fd k0 fK.1 cK τK c0 τN
    (fun s hs sn => SolubleExtensionTower.omNeg_aux K N n u fK par hN k0 s hs sn) s hs sn g hg
  have H := cd s hs sn g hg
  have hnN := n_lt par hN
  have n0 := par.np.pos
  have e : N - 2 = (n - 1) + (N - n - 1) := by omega
  rw [e, pow_add] at Pl
  rw [gen_tw_tr, gen_tw_tr]
  rw [CharacterTwistImage.hom_inv hψ hg, inv_inv]
  have hb : ((ψ (s * g * s⁻¹) : Ol q) : Ql q) * ((((ψ (s * g * s⁻¹))⁻¹ : (Ol q)ˣ) : Ol q) : Ql q) = 1 := by
    have h := congrArg (algebraMap (Ol q) (Ql q)) (Units.mul_inv (ψ (s * g * s⁻¹)))
    rw [map_mul, map_one] at h
    exact h
  generalize (gen (F.R c τ) (s * g * s⁻¹)).val.trace = T at Pl ⊢
  generalize (gen (F.R c τ) g⁻¹).val.trace = T' at Pl ⊢
  generalize ((ψ g : Ol q) : Ql q) = a at H ⊢
  generalize ((ψ (s * g * s⁻¹) : Ol q) : Ql q) = b at H hb
  generalize ((((ψ (s * g * s⁻¹))⁻¹ : (Ol q)ˣ) : Ol q) : Ql q) = ib at hb ⊢
  generalize eps q g ^ (n - 1) = E1 at Pl ⊢
  generalize eps q g ^ (N - n - 1) = E2 at Pl H
  linear_combination a * Pl - (E1 * T * ib) * H + (E1 * T * E2 * a) * hb

end ClearedFamilyPolarisation

namespace ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
variable {l n : ℕ} [Fact l.Prime]

def RemainingBadPlaces (l : ℕ) (D : Set (Ideal Zb)) (B : Finset ℕ) : Set (Ideal Zb) :=
  {P | P.IsMaximal ∧ ¬ Off B P ∧ P ∉ D ∧ (l : Zb) ∉ P}

theorem top_ex (hQU : T.GrothendieckQuasiUnipotence) (hFl : PolarisedDeformation.K.Fl) {L' : Fld} {Vl R' : Rep n (Ol l)} {D : Set (Ideal Zb)} {B : Finset ℕ}
    (fd : Fd L') (rV : IsRep (Gal L') Vl) (rR : IsRep (Gal L') R') (lB : l ∈ B)
    (hD : ∀ P ∈ D, P.IsMaximal ∧ ¬ Off B P ∧ (l : Zb) ∉ P) (iD : ∀ P ∈ D, ∀ g ∈ Gal (kp L'), g • P ∈ D)
    {q : ℕ} (q0 : 0 < q) :
    ∃ K, FieldTower₃ L' K ∧ Fd K ∧ (∀ P ∈ D, Spl K P ∧ loc K P = loc L' P) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K P ∧ loc K P = loc L' P) ∧
      ∀ P ∈ RemainingBadPlaces l D B, Spl K P ∧ loc K P ≤ Gal (cyc q) ∧ (∀ g ∈ loc K P, red R' g = 1) ∧
        ∀ x ∈ Ine P ⊓ Gal K, IsNilpotent ((gen Vl x).val - 1) ∧ IsNilpotent ((gen R' x).val - 1) := by
  have lp : l.Prime := Fact.out
  have fL := fd.1.fd
  have hZ : ∀ P ∈ RemainingBadPlaces l D B, P.IsMaximal ∧ ¬ Off B P ∧ (l : Zb) ∉ P := fun P h => ⟨h.1, h.2.1, h.2.2.2⟩
  obtain ⟨M, fM, hM⟩ := th2.sm_red_of_isRep rR
  obtain ⟨N₁, f1, -, k1⟩ := exists_field_inertia_unipotent_uniform hQU hFl fL rV hZ
  obtain ⟨N₂, f2, -, k2⟩ := exists_field_inertia_unipotent_uniform hQU hFl fL rR hZ
  have fc := fd_cyc q0
  obtain ⟨N₀, fN, nN, le, -⟩ := TensorProductLifting.big_normal (∅ : Finset ℕ) (fun _ => ⊥) (by simp)
    (fd_sup (fd_sup fM fc) (fd_sup f1 f2))
  have gN : GalOver ⊥ N₀ := ⟨bot_le, fun g _ h hh => nN g h hh⟩
  have hS : ∀ P ∈ D ∪ {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P}, P.IsMaximal ∧ ¬ Off B P := by
    rintro P (h | ⟨h, h'⟩)
    · exact ⟨(hD P h).1, (hD P h).2.1⟩
    · exact ⟨h, fun o => o l lB lp h'⟩
  obtain ⟨K, t, fK, kS, kZ⟩ := tower hFl (S := D ∪ {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P}) (Z := RemainingBadPlaces l D B)
    fd fN gN hS (fun P h => ⟨h.1, h.2.1⟩) (by
      rintro P (h | ⟨h, h'⟩) g hg
      · exact .inl (iD P h g hg)
      · exact .inr ⟨LocalLiftingRing.smul_max g h, mh1.nat_mem_smul.2 h'⟩)
  have leK : Gal K ≤ Gal L' := Gal_anti (mh1.le_of_fieldTower₃ t)
  refine ⟨K, t, fK, fun P h => kS P (.inl h), fun P h h' => kS P (.inr ⟨h, h'⟩), fun P h => ?_⟩
  have nS : P ∉ D ∪ {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P} := by
    rintro (z | ⟨-, z⟩)
    · exact h.2.2.1 z
    · exact h.2.2.2 z
  obtain ⟨sp, lo⟩ := kZ P h nS
  have u1 : Gal N₀ ≤ Gal M := Gal_anti (le_sup_left.trans (le_sup_left.trans le))
  have u2 : Gal N₀ ≤ Gal (cyc q) := Gal_anti (le_sup_right.trans (le_sup_left.trans le))
  have u3 : Gal N₀ ≤ Gal N₁ := Gal_anti (le_sup_left.trans (le_sup_right.trans le))
  have u4 : Gal N₀ ≤ Gal N₂ := Gal_anti (le_sup_right.trans (le_sup_right.trans le))
  refine ⟨sp, lo.trans u2, fun g hg => hM g (leK hg.2) (u1 (lo hg)), fun x hx => ?_⟩
  have xl : x ∈ loc K P := ⟨Ine_le_Dec P hx.1, hx.2⟩
  exact ⟨k1 P h x ⟨⟨hx.1, leK hx.2⟩, u3 (lo xl)⟩, k2 P h x ⟨⟨hx.1, leK hx.2⟩, u4 (lo xl)⟩⟩

end ClearedFamilyPolarisation
end DworkFamily
