import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part21
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GaloisKernel.Main

noncomputable section
namespace ProPGrothendieck.CurveTowers.M
open Polynomial IntermediateField ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)
theorem mem_adjoin_of_mem_hyperellipticRing {A K E : Type} [CommRing A] [Field K] [Field E] [Algebra A K] [Algebra K E] [Algebra A E] [IsScalarTower A K E] {y w b : E} {f : A[X]} {e : w ^ 2 = aeval y f} (h : b ∈ cmB e) : b ∈ K⟮y, w⟯ := by
  obtain ⟨α, β, rfl⟩ := h
  have : ∀ g : A[X], aeval y g ∈ K⟮y, w⟯ := fun g => aeval_map_algebraMap K y g ▸ adjoin.mono _ _ _ (by simp) (aeval_mem_adjoin_simple₂ _)
  exact add_mem (this _) (mul_mem (this _) (subset_adjoin _ _ (by simp)))
variable {p : ℕ} [hp : Fact p.Prime] {F k κ : Type} [Field F] [Algebra (Qb p) F] [Field k] [Field κ] [Algebra (unitBallValuationSubring₂ p) k] [Algebra (unitBallValuationSubring₂ p) κ]
  {v : AbsoluteValue F ℝ} {Γ : Subalgebra (unitBallValuationSubring₂ p) (F × κ)}
variable (k v Γ) in
structure cmS : Prop where
  hv : IsNonarchimedean v
  hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖
  le : ∀ {a b}, (a, b) ∈ Γ → v a ≤ 1
  ex : ∀ {a}, v a ≤ 1 → ∃ b, (a, b) ∈ Γ
  su : ∀ b, ∃ a, (a, b) ∈ Γ
  z : ∀ {a b}, (a, b) ∈ Γ → (b = 0 ↔ v a < 1)
  rs : Function.Surjective (algebraMap (unitBallValuationSubring₂ p) k)
theorem cm_res (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) : ∃ (k κ : Type) (_ : Field k) (_ : Field κ) (_ : Algebra k κ) (_ : Algebra (unitBallValuationSubring₂ p) k) (_ : Algebra (unitBallValuationSubring₂ p) κ)
    (_ : IsScalarTower (unitBallValuationSubring₂ p) k κ) (_ : IsAlgClosed k) (_ : CharP k p) (_ : CharP κ p) (Γ : Subalgebra (unitBallValuationSubring₂ p) (F × κ)), cmS k v Γ := by
  obtain ⟨A, E, _, _, r, hA, rs, h0⟩ := s0_res hv (show v (p : F) < 1 by rw [s0_nat hc]; exact Padic.norm_p_lt_one) ⊤
  let f : unitBallValuationSubring₂ p →+* A := (algebraMap (unitBallValuationSubring₂ p) F).codRestrict A fun a => (hA _).2 ⟨trivial, (hc _).trans_le a.2⟩
  have : IsLocalHom (r.comp f) := ⟨fun a u => by_contra fun o => u.ne_zero ((h0 _).2 ((hc _).trans_lt ((abvValuationSubring_valuation_lt_one_iff _ _).1 (((unitBallValuationSubring₂ p).valuation_lt_one_iff a).1 o))))⟩
  let _ : Algebra (IsLocalRing.ResidueField (unitBallValuationSubring₂ p)) E := (IsLocalRing.ResidueField.lift (r.comp f)).toAlgebra
  let _ : Algebra (unitBallValuationSubring₂ p) E := (r.comp f).toAlgebra
  refine ⟨IsLocalRing.ResidueField (unitBallValuationSubring₂ p), E, _, _, inferInstance, inferInstance, inferInstance, .of_algebraMap_eq fun _ => rfl, DiscVertices.isAlgClosed_residueField_valuationSubring₂ _,
    (algebraMap _ E).charP (algebraMap (IsLocalRing.ResidueField (unitBallValuationSubring₂ p)) E).injective p, ‹_›, { (A.subtype.prod r).range with algebraMap_mem' := fun c => ⟨f c, rfl⟩ }, hv, hc, ?_,
    fun {a} h => ⟨_, ⟨a, (hA _).2 ⟨trivial, h⟩⟩, rfl⟩, fun b => (rs b).elim fun a h => ⟨a, a, Prod.ext rfl h⟩, ?_, IsLocalRing.residue_surjective⟩
  · rintro _ _ ⟨a, ⟨⟩⟩; exact ((hA _).1 a.2).2
  · rintro _ _ ⟨a, ⟨⟩⟩; exact h0 a
variable (v Γ) in
def cmL (W : ValuationSubring F) (V : ValuationSubring κ) : Prop := (∀ a ∈ W, v a ≤ 1) ∧ ∀ {a b}, (a, b) ∈ Γ → (a ∈ W ↔ b ∈ V)
section
variable {a a' : F} {b b' : κ}
theorem cm_1 : (1, 1) ∈ Γ := one_mem Γ
theorem cm_2 : (2, 2) ∈ Γ := ofNat_mem Γ 2
theorem cm_c (c : unitBallValuationSubring₂ p) : (algebraMap (Qb p) F c, algebraMap _ κ c) ∈ Γ := Γ.algebraMap_mem c
theorem cm_mul (h : (a, b) ∈ Γ) (h' : (a', b') ∈ Γ) : (a * a', b * b') ∈ Γ := mul_mem h h'
theorem cm_add (h : (a, b) ∈ Γ) (h' : (a', b') ∈ Γ) : (a + a', b + b') ∈ Γ := add_mem h h'
theorem pow_mem_reductionGraph (h : (a, b) ∈ Γ) (n : ℕ) : (a ^ n, b ^ n) ∈ Γ := pow_mem h n
theorem prime_mul_zero_mem_reductionGraph [CharP κ p] (h : (a, b) ∈ Γ) : (p * a, 0) ∈ Γ := by
  have : (p • a, p • b) ∈ Γ := nsmul_mem h p
  simpa using this
variable (S : cmS k v Γ)
include S
theorem cm_eq (h : (a, b) ∈ Γ) (h' : (a', b') ∈ Γ) : b = b' ↔ v (a - a') < 1 := sub_eq_zero.symm.trans (S.z (sub_mem h h'))
theorem cm_one (h : (a, b) ∈ Γ) : b ≠ 0 ↔ v a = 1 := by rw [Ne, S.z h, not_lt, (S.le h).ge_iff_eq]
theorem cm_zero (h : v a < 1) : (a, 0) ∈ Γ := (S.ex h.le).elim fun _ m => (S.z m).2 h ▸ m
theorem cm_inv (h : (a, b) ∈ Γ) (n : b ≠ 0) : (a⁻¹, b⁻¹) ∈ Γ := by
  have e := (cm_one S h).1 n
  obtain ⟨c, m⟩ := S.ex (a := a⁻¹) (by simp [e])
  rwa [inv_eq_of_mul_eq_one_right ((cm_eq S (cm_mul h m) cm_1).2 (by simp [mul_inv_cancel₀ (v.pos_iff.1 (e ▸ one_pos))]))]
theorem cm_up (V : ValuationSubring κ) : ∃ W, cmL v Γ W V := by
  refine ⟨⟨(Γ.toSubring ⊓ V.toSubring.comap (.snd _ _)).map (.fst _ _), fun a => ?_⟩, ?_, fun {a b} h => ⟨?_, fun m => ⟨_, ⟨h, m⟩, rfl⟩⟩⟩
  · rcases lt_trichotomy (v a) 1 with l | l | l
    · exact .inl ⟨_, ⟨cm_zero S l, V.zero_mem⟩, rfl⟩
    · obtain ⟨b, m⟩ := S.ex l.le
      exact (V.mem_or_inv_mem b).imp (fun o => ⟨_, ⟨m, o⟩, rfl⟩) fun o => ⟨_, ⟨cm_inv S m ((cm_one S m).2 l), o⟩, rfl⟩
    · exact .inr ⟨_, ⟨cm_zero S (a := a⁻¹) (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ l), V.zero_mem⟩, rfl⟩
  · rintro _ ⟨⟨a, b⟩, h, rfl⟩; exact S.le h.1
  · rintro ⟨⟨a, c⟩, m, rfl⟩
    exact (cm_eq S m.1 h).2 (by simp) ▸ m.2
theorem cm_dn {W : ValuationSubring F} (h : IsSpecialFibrePoint₂ p v W) : ∃ V, cmL v Γ W V := by
  refine ⟨⟨(Γ.toSubring ⊓ W.toSubring.comap (.fst _ _)).map (.snd _ _), fun b => ?_⟩, h.1, fun {a b} m => ⟨fun o => ⟨_, ⟨m, o⟩, rfl⟩, ?_⟩⟩
  · by_cases o : b = 0
    · exact .inl ⟨0, ⟨Γ.zero_mem, W.zero_mem⟩, o.symm⟩
    obtain ⟨a, m⟩ := S.su b
    exact (W.mem_or_inv_mem a).imp (fun o => ⟨_, ⟨m, o⟩, rfl⟩) fun l => ⟨_, ⟨cm_inv S m o, l⟩, rfl⟩
  · rintro ⟨⟨c, b⟩, n, rfl⟩
    exact sub_add_cancel a c ▸ add_mem (h.2.1 _ ((cm_eq S m n.1).1 rfl)) n.2
variable {W : ValuationSubring F} {V : ValuationSubring κ} (l : cmL v Γ W V)
include l
theorem cm_le (h : (a, b) ∈ Γ) (h' : (a', b') ∈ Γ) (n : b' ≠ 0) : W.valuation a ≤ W.valuation a' ↔ V.valuation b ≤ V.valuation b' := by
  have := l.2 (show (a * a'⁻¹, b * b'⁻¹) ∈ Γ from mul_mem h (cm_inv S h' n))
  rwa [← W.valuation_le_one_iff, ← V.valuation_le_one_iff, ← div_eq_mul_inv, ← div_eq_mul_inv, map_div₀, map_div₀, div_le_one₀ (V.valuation.pos_iff.2 n),
    div_le_one₀ (W.valuation.pos_iff.2 (v.pos_iff.1 ((cm_one S h').1 n ▸ one_pos)))] at this
theorem cm_lt (h : (a, b) ∈ Γ) : W.valuation a < 1 ↔ V.valuation b < 1 := by
  by_cases n : b = 0
  · refine iff_of_true ((valuation_lt_one_iff_eq_zero_or_inv_notMem _ _).2 (or_iff_not_imp_left.2 fun o m => ?_)) (by simp [n])
    have := l.1 _ m
    rw [map_inv₀, inv_le_one₀ (v.pos o)] at this
    exact ((S.z h).1 n).not_ge this
  simpa using (cm_le S l cm_1 h n).not
end
variable [Algebra k κ] [IsScalarTower (unitBallValuationSubring₂ p) k κ] {y w : F} {f : (unitBallValuationSubring₂ p)[X]} {y' w' : κ}
variable (k) in
theorem cm_ev (h : (y, y') ∈ Γ) (g : (unitBallValuationSubring₂ p)[X]) : (aeval y g, aeval y' (g.map (algebraMap _ k))) ∈ Γ := by
  have := Algebra.adjoin_le (Set.singleton_subset_iff.2 h) (aeval_mem_adjoin_singleton _ (y, y') (p := g))
  rwa [aeval_prod_apply, ← aeval_map_algebraMap k y'] at this
variable (k v Γ y w f y' w') in
structure cmC : Prop extends cmS k v Γ where
  hy : (y, y') ∈ Γ
  hw : (w, w') ∈ Γ
  e : w ^ 2 = aeval y f
  H : cmH y w (f.map (algebraMap _ (Qb p)))
  H' : cmH y' w' (f.map (algebraMap _ k))
variable (S : cmC k v Γ y w f y' w')
include S
theorem aeval_add_aeval_mul_mem_reductionGraph (α β : (unitBallValuationSubring₂ p)[X]) : (aeval y α + aeval y β * w, aeval y' (α.map (algebraMap _ k)) + aeval y' (β.map (algebraMap _ k)) * w') ∈ Γ :=
  add_mem (cm_ev k S.hy α) (mul_mem (cm_ev k S.hy β) S.hw)
theorem exists_lift_mem_hyperellipticRing {b : κ} (h : b ∈ cmB S.H'.e) : ∃ a ∈ cmB S.e, (a, b) ∈ Γ := by
  obtain ⟨α, β, rfl⟩ := h
  obtain ⟨α, rfl⟩ := map_surjective _ S.rs α
  obtain ⟨β, rfl⟩ := map_surjective _ S.rs β
  exact ⟨_, ⟨α, β, rfl⟩, aeval_add_aeval_mul_mem_reductionGraph S α β⟩
theorem cm_Bd {a : F} (h : a ∈ cmB S.e) : ∃ b ∈ cmB S.H'.e, (a, b) ∈ Γ := by
  obtain ⟨α, β, rfl⟩ := h
  exact ⟨_, ⟨_, _, rfl⟩, aeval_add_aeval_mul_mem_reductionGraph S α β⟩
theorem cm_nrm (N : Subfield (Qb p)) (α β : (Qb p)[X]) (h : ∀ i, α.coeff i ∈ N ∧ β.coeff i ∈ N) : ∃ c ∈ N, ∃ a b : (unitBallValuationSubring₂ p)[X], (∀ i, (a.coeff i).1 ∈ N ∧ (b.coeff i).1 ∈ N) ∧
    aeval y α = c • aeval y a ∧ aeval y β = c • aeval y b ∧ v (aeval y a + aeval y b * w) = 1 := by
  classical
  by_cases o : (α.coeffs ∪ β.coeffs).Nonempty
  swap
  · simp only [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty, coeffs_empty_iff] at o
    exact ⟨0, zero_mem _, 1, 0, fun i => ⟨by rw [coeff_one]; split_ifs <;> simp, by simp⟩, by simp [o]⟩
  obtain ⟨c, c1, c2⟩ := Finset.exists_max_image _ norm o
  obtain ⟨g, i, g1, g2, g3⟩ : ∃ (g : (Qb p)[X]) (i : ℕ), (g = α ∨ g = β) ∧ g.coeff i ≠ 0 ∧ c = g.coeff i := by
    rcases Finset.mem_union.1 c1 with m | m <;> obtain ⟨i, j, e⟩ := mem_coeffs_iff.1 m
    exacts [⟨_, i, .inl rfl, mem_support_iff.1 j, e⟩, ⟨_, i, .inr rfl, mem_support_iff.1 j, e⟩]
  have c0 : c ≠ 0 := g3 ▸ g2
  have cN : c ∈ N := by rcases g1 with rfl | rfl <;> simp [g3, h i]
  have key : ∀ g : (Qb p)[X], g.coeffs ⊆ α.coeffs ∪ β.coeffs → (∀ i, g.coeff i ∈ N) → ∃ a : (unitBallValuationSubring₂ p)[X], (∀ i, (a.coeff i).1 ∈ N) ∧ aeval y g = c • aeval y a ∧ (a.map (algebraMap _ k) = 0 → c ≠ g.coeff i) := fun g s m => by
    obtain ⟨a, e⟩ := (lifts_iff_coeff_lifts (f := algebraMap (unitBallValuationSubring₂ p) (Qb p)) (C c⁻¹ * g)).2 fun j => ⟨⟨(C c⁻¹ * g).coeff j, mem_unitBallValuationSubring_iff.2 (by
      rw [coeff_C_mul, norm_mul, norm_inv, inv_mul_le_one₀ (norm_pos_iff.2 c0)]
      by_cases z : g.coeff j = 0
      · simp [z]
      · exact c2 _ (s (coeff_mem_coeffs z)))⟩, rfl⟩
    have e' : ∀ j, (a.coeff j).1 = c⁻¹ * g.coeff j := fun j => by simpa using congrArg (coeff · j) e
    refine ⟨a, fun j => e' j ▸ mul_mem (inv_mem cN) (m j), ?_, fun z o => ?_⟩
    · rw [← aeval_map_algebraMap (Qb p) y a, show a.map _ = _ from e, ← map_smul, smul_eq_C_mul, ← mul_assoc, ← C_mul, mul_inv_cancel₀ c0, C_1, one_mul]
    · have := congrArg (coeff · i) z
      simp [show a.coeff i = 1 from Subtype.ext (by rw [e', ← o, inv_mul_cancel₀ c0]; rfl)] at this
  obtain ⟨a, a1, a2, a3⟩ := key α Finset.subset_union_left fun i => (h i).1
  obtain ⟨b, b1, b2, b3⟩ := key β Finset.subset_union_right fun i => (h i).2
  refine ⟨c, cN, a, b, fun i => ⟨a1 i, b1 i⟩, a2, b2, (cm_one S.tocmS (aeval_add_aeval_mul_mem_reductionGraph S a b)).1 fun z => ?_⟩
  have z1 := cm_ind S.H' _ _ z
  rw [z1, map_zero, zero_mul, add_zero] at z
  rcases g1 with rfl | rfl
  exacts [a3 (transcendental_iff.1 S.H'.t _ z) g3, b3 z1 g3]
theorem exists_mul_aeval_eq_smul_aeval_add {K : Type} [Field K] [Algebra K (Qb p)] [Algebra K F] [IsScalarTower K (Qb p) F] (N : Subfield (Qb p)) (hN : ∀ c : K, algebraMap _ _ c ∈ N) {g : K[X]} (e : w ^ 2 = aeval y g) {z : F} (h : z ∈ K⟮y, w⟯) :
    ∃ c ∈ N, ∃ a b d : (unitBallValuationSubring₂ p)[X], (∀ i, (a.coeff i).1 ∈ N ∧ (b.coeff i).1 ∈ N ∧ (d.coeff i).1 ∈ N) ∧ v (aeval y d) = 1 ∧ v z = ‖c‖ ∧ z * aeval y d = c • (aeval y a + aeval y b * w) := by
  obtain ⟨γ, g0, α, β, e⟩ := cm_rep e (fun α β o => (Polynomial.map_eq_zero _).1 (cm_ind S.H (α.map (algebraMap _ _)) (β.map (algebraMap _ _)) (by simpa only [aeval_map_algebraMap] using o))) h
  obtain ⟨c, c1, a, b, c2, c3, c4, c5⟩ := cm_nrm S N (α.map (algebraMap _ _)) (β.map (algebraMap _ _)) (by simp [hN])
  obtain ⟨c', d1, d, b', d2, d3, d4, d5⟩ := cm_nrm S N (γ.map (algebraMap _ _)) 0 (by simp [hN])
  rw [aeval_map_algebraMap] at c3 c4 d3
  have c0 : c' ≠ 0 := fun o => g0 (by simp [d3, o])
  rw [(smul_eq_zero.1 (d4.symm.trans (map_zero _))).resolve_left c0, zero_mul, add_zero] at d5
  have e' : z * aeval y d = (c'⁻¹ * c) • (aeval y a + aeval y b * w) := by rw [mul_smul, eq_inv_smul_iff₀ c0, ← mul_smul_comm, ← d3, e, c3, c4, smul_add, smul_mul_assoc]
  refine ⟨_, mul_mem (inv_mem d1) c1, a, b, d, fun i => ⟨(c2 i).1, (c2 i).2, (d2 i).1⟩, d5, ?_, e'⟩
  have := congrArg v e'
  rwa [Algebra.smul_def, map_mul, v.map_mul, d5, c5, mul_one, mul_one, S.hc] at this
theorem exists_mul_aeval_mem_hyperellipticRing {z : F} (h : z ∈ (Qb p)⟮y, w⟯) (l : v z ≤ 1) : ∃ d : (unitBallValuationSubring₂ p)[X], v (aeval y d) = 1 ∧ z * aeval y d ∈ cmB S.e := by
  obtain ⟨c, -, a, b, d, -, h1, h2, h3⟩ := exists_mul_aeval_eq_smul_aeval_add S ⊤ (fun _ => trivial) S.H.e h
  exact ⟨d, h1, h3 ▸ (cmB S.e).smul_mem ⟨a, b, rfl⟩ ⟨c, mem_unitBallValuationSubring_iff.2 (h2 ▸ l)⟩⟩
theorem reduction_mem_adjoin_pair {z : F} {b : κ} (h : z ∈ (Qb p)⟮y, w⟯) (m : (z, b) ∈ Γ) : b ∈ k⟮y', w'⟯ := by
  obtain ⟨d, h1, h2⟩ := exists_mul_aeval_mem_hyperellipticRing S h (S.le m)
  obtain ⟨c, c1, c2⟩ := cm_Bd S h2
  have n := cm_ev k S.hy d
  rw [eq_div_of_mul_eq ((cm_one S.tocmS n).2 h1) ((cm_eq S.tocmS (cm_mul m n) c2).2 (by simp))]
  exact div_mem (mem_adjoin_of_mem_hyperellipticRing c1) (mem_adjoin_of_mem_hyperellipticRing (aeval_mem_hyperellipticRing S.H'.e _))
omit [IsScalarTower (unitBallValuationSubring₂ p) k κ] in
theorem mem_hasGenericSimpleZeros_of_mem {a : F} (h : a ∈ cmB S.e) : a ∈ G.ModelChart (Qb p)⟮y, w⟯ y := by
  obtain ⟨α, β, rfl⟩ := h
  have : ∀ g : (unitBallValuationSubring₂ p)[X], aeval y g ∈ dsB (Qb p)⟮y, w⟯ y := fun g => mem_dsB_of_mem_integralPolynomialRing (subset_adjoin _ _ (by simp)) (mem_integralPolynomialRing_iff.2 ⟨g, rfl⟩)
  exact mem_dsB_iff_mem_Ch.1 (add_mem (this _) (mul_mem (this _) ⟨subset_adjoin _ _ (by simp), .of_pow two_pos (S.e ▸ (this f).2)⟩))
theorem cm_sat {a : F} (h : a ∈ G.ModelChart (Qb p)⟮y, w⟯ y) (c : Qb p) (l : v (c • a) ≤ 1) : c • a ∈ G.ModelChart (Qb p)⟮y, w⟯ y := by
  obtain ⟨α, β, e⟩ := (cmB S.H.e).smul_mem (cm_glob S.H h.1 fun V a b => mem_valuationSubring_of_isIntegral_integralPolynomialRing V (fun c _ => a c) b h.2) c
  obtain ⟨c, -, a, b, -, c3, c4, c5⟩ := cm_nrm S ⊤ α β fun _ => ⟨trivial, trivial⟩
  rw [e, c3, c4, smul_mul_assoc, ← smul_add] at l ⊢
  rw [Algebra.smul_def, map_mul, c5, mul_one, S.hc] at l
  exact mem_hasGenericSimpleZeros_of_mem S ((cmB S.e).smul_mem ⟨a, b, rfl⟩ ⟨c, l⟩)
theorem algebraMap_mem_iff_residue_algebraMap_mem {W : ValuationSubring F} {V : ValuationSubring κ} (l : cmL v Γ W V) : (∀ c : Qb p, ‖c‖ ≤ 1 → algebraMap _ F c ∈ W) ↔ ∀ c, algebraMap k κ c ∈ V := by
  have : ∀ c : unitBallValuationSubring₂ p, algebraMap _ F c.1 ∈ W ↔ algebraMap k κ (algebraMap _ k c) ∈ V := fun c => by
    rw [← IsScalarTower.algebraMap_apply]; exact l.2 (Γ.algebraMap_mem c)
  exact ⟨fun h => S.rs.forall.2 fun c => (this c).1 (h _ c.2), fun h c m => (this ⟨c, m⟩).2 (h _)⟩
theorem cm_lc {W : ValuationSubring F} (h : IsSpecialFibrePoint₂ p v W) (m : y ∈ W) {a : F} (a1 : a ∈ (Qb p)⟮y, w⟯) (a2 : a ∈ W) : ∃ b, (∃ c ∈ G.ModelChart (Qb p)⟮y, w⟯ y, W.valuation c = 1 ∧ b * c ∈ G.ModelChart (Qb p)⟮y, w⟯ y) ∧ v (a - b) < 1 := by
  obtain ⟨V, l⟩ := cm_dn S.tocmS h
  obtain ⟨a', n⟩ := S.ex (h.1 a a2)
  obtain ⟨b, b1, b2, b3⟩ := (cm_loc S.H' V ((algebraMap_mem_iff_residue_algebraMap_mem S l).1 h.2.2.1) ((l.2 S.hy).1 m)).1 a' (reduction_mem_adjoin_pair S a1 n) ((l.2 n).1 a2)
  obtain ⟨c, c1, c2⟩ := exists_lift_mem_hyperellipticRing S b1
  obtain ⟨d, d1, d2⟩ := exists_lift_mem_hyperellipticRing S b3
  have b0 : b ≠ 0 := fun o => by simp [o] at b2
  refine ⟨d * c⁻¹, ⟨c, mem_hasGenericSimpleZeros_of_mem S c1, le_antisymm (by simpa [b2] using cm_le S.tocmS l c2 cm_1 one_ne_zero) (by simpa [b2] using cm_lt S.tocmS l c2), ?_⟩,
    (cm_eq S.tocmS n (mul_mem d2 (cm_inv S.tocmS c2 b0))).1 (mul_inv_cancel_right₀ b0 _).symm⟩
  rw [inv_mul_cancel_right₀ (v.pos_iff.1 ((cm_one S.tocmS c2).1 b0 ▸ one_pos))]
  exact mem_hasGenericSimpleZeros_of_mem S d1
omit [IsScalarTower (unitBallValuationSubring₂ p) k κ] in
theorem cm_w : v w = 1 := (cm_one S.tocmS S.hw).1 fun o => one_ne_zero (cm_ind S.H' 0 1 (by simp [o]))
variable {δ : Derivation (Qb p) F F} (d1 : δ y = 1)
include d1
omit S in
theorem cm_dp (g : (unitBallValuationSubring₂ p)[X]) : δ (aeval y g) = aeval y (derivative g) := by
  rw [← aeval_map_algebraMap (Qb p), δ.map_aeval, d1, derivative_map, aeval_map_algebraMap, smul_eq_mul, mul_one]
omit [IsScalarTower (unitBallValuationSubring₂ p) k κ] in
theorem two_mul_mul_deriv_eq_aeval_derivative : 2 * w * δ w = aeval y (derivative f) := by rw [← cm_dp d1, ← S.e, sq, δ.leibniz, smul_eq_mul]; ring
omit [IsScalarTower (unitBallValuationSubring₂ p) k κ] in
theorem mul_deriv_mem_hyperellipticRing {b : F} (h : b ∈ cmB S.e) : w * δ b ∈ cmB S.e := by
  obtain ⟨α, β, rfl⟩ := h
  have t : ‖(2 : Qb p)‖ = 1 := by
    rw [← S.hc, map_ofNat]
    exact (cm_one S.tocmS cm_2).1 (by simpa only [map_ofNat] using (_root_.map_ne_zero (algebraMap k κ)).2 S.H'.two)
  let u : unitBallValuationSubring₂ p := ⟨2⁻¹, mem_unitBallValuationSubring_iff.2 (by simp [t])⟩
  have e : algebraMap _ F u * 2 = 1 := by
    show algebraMap (Qb p) F 2⁻¹ * 2 = 1
    rw [← map_ofNat (algebraMap (Qb p) F), ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  refine ⟨derivative β * f + C u * β * derivative f, derivative α, ?_⟩
  simp only [map_add, map_mul, δ.leibniz, cm_dp d1, ← two_mul_mul_deriv_eq_aeval_derivative S d1, ← S.e, aeval_C, smul_eq_mul]
  linear_combination -aeval y β * w * δ w * e
theorem cm_der {z : F} (h : z ∈ (Qb p)⟮y, w⟯) : δ z ∈ (Qb p)⟮y, w⟯ ∧ v (δ z) ≤ v z := by
  have w0 : w ≠ 0 := v.pos_iff.1 (cm_w S ▸ one_pos)
  have key : ∀ b ∈ cmB S.e, δ b ∈ (Qb p)⟮y, w⟯ ∧ v (δ b) ≤ 1 := fun b m => by
    have n := mul_deriv_mem_hyperellipticRing S d1 m
    obtain ⟨_, -, o⟩ := cm_Bd S n
    exact ⟨by simpa [w0] using mul_mem (inv_mem (mem_adjoin_of_mem_hyperellipticRing (K := Qb p) (sqrt_mem_hyperellipticRing S.e))) (mem_adjoin_of_mem_hyperellipticRing n), by simpa [cm_w S] using S.le o⟩
  obtain ⟨c, -, a, b, d, -, h1, h2, h3⟩ := exists_mul_aeval_eq_smul_aeval_add S ⊤ (fun _ => trivial) S.H.e h
  obtain ⟨k1, k2⟩ := key _ ⟨a, b, rfl⟩
  obtain ⟨k3, k4⟩ := key _ (aeval_mem_hyperellipticRing _ d)
  have e := congrArg δ h3
  rw [δ.map_smul, δ.leibniz, smul_eq_mul, smul_eq_mul, Algebra.smul_def, ← eq_sub_iff_add_eq', mul_comm] at e
  rw [eq_div_of_mul_eq (v.pos_iff.1 (h1 ▸ one_pos)) e]
  refine ⟨div_mem (sub_mem (mul_mem (IntermediateField.algebraMap_mem _ _) k1) (mul_mem h k3)) (mem_adjoin_of_mem_hyperellipticRing (aeval_mem_hyperellipticRing S.e d)), ?_⟩
  rw [map_div₀, h1, div_one]
  refine (s0_sub S.hv _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
  exacts [S.hc c ▸ h2 ▸ mul_le_of_le_one_right (v.nonneg _) k2, mul_le_of_le_one_right (v.nonneg _) k4]
theorem cm_reg [CharP κ p] {ξ : F} {η : κ} (h : ReducesToRegularForm v δ (Qb p)⟮y, w⟯ ξ) (m : (ξ * w, η) ∈ Γ) : η ∈ cmB S.H'.e := by
  have n := reduction_mem_adjoin_pair S (mul_mem h.1 (mem_adjoin_of_mem_hyperellipticRing (sqrt_mem_hyperellipticRing S.e))) m
  refine cm_glob S.H' n fun V v1 v2 => ?_
  obtain ⟨l1, l2, l3 | ⟨s', s1, s2, s3, s4⟩⟩ := cm_loc S.H' V v1 v2
  · exact l3 _ n
  obtain ⟨W, l⟩ := cm_up S.tocmS V
  obtain ⟨s, t1, t2, t3⟩ : ∃ s ∈ cmB S.e, (s, s') ∈ Γ ∧ δ s ≠ 0 := by
    obtain ⟨s, t1, t2⟩ := exists_lift_mem_hyperellipticRing S s1
    by_cases o : δ s = 0
    · have : CharZero F := charZero_of_injective_algebraMap (algebraMap (Qb p) F).injective
      exact ⟨s + p • y, add_mem t1 (nsmul_mem (by simpa using aeval_mem_hyperellipticRing S.e X) _), by simpa using add_mem t2 (nsmul_mem S.hy p), by rw [map_add, map_nsmul]; simp [o, d1, hp.out.ne_zero]⟩
    · exact ⟨s, t1, t2, o⟩
  have i := cm_inv S.tocmS t2 s2
  have := h.2 W s ⟨l.1, fun a o => (l.2 (cm_zero S.tocmS o)).2 V.zero_mem, (algebraMap_mem_iff_residue_algebraMap_mem S l).2 v1, _, S.le i, (l.2 i).not.2 (((valuation_lt_one_iff_eq_zero_or_inv_notMem _ _).1 s3).resolve_left s2)⟩
    ⟨mem_adjoin_of_mem_hyperellipticRing t1, (cm_lt S.tocmS l t2).2 s3, fun a a1 a2 => by
      have a3 := (W.valuation_le_one_iff a).1 a2.le
      obtain ⟨a', o⟩ := S.ex (l.1 a a3)
      obtain ⟨b, -, b2, b3⟩ := l1 a' (reduction_mem_adjoin_pair S a1 o) ((l.2 o).1 a3)
      have := s4 _ b3
      rw [map_mul, b2, mul_one] at this
      exact (cm_le S.tocmS l o t2 s2).2 (this ((cm_lt S.tocmS l o).1 a2))⟩
  obtain ⟨b, b1, b2⟩ := cm_Bd S (mul_deriv_mem_hyperellipticRing S d1 t1)
  refine (l.2 m).1 ?_
  convert mul_mem this ((l.2 b2).2 (l2 b b1)) using 1
  field_simp
end ProPGrothendieck.CurveTowers.M
