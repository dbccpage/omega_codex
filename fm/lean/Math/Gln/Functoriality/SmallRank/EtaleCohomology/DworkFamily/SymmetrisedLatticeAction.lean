import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.GenericFibreModel
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.SeparatingCharacter
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.DiagonalHypersurfaceVanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.JacobiCount
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.LatticeAndSubstitutions
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.AlgebraicOverFunctionField
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.PoincareDuality
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory TensorProduct
noncomputable section
namespace DworkFamily.G.DworkGenericSpecialisation
attribute [local instance] MvPolynomial.gradedAlgebra
open DworkFibreRepresentation DworkPullbackFunctoriality DworkEigenspaceBasics
variable {M : ℕ} (hM : 1 ≤ M) {n u : ℕ}

theorem up_mulPerm {R : Type} [CommRing R] (w : R) (b : ZMod (M + 1)) (k : Fin (M + 1)) : up w (pm M b k) = up w k := by
  have e : pm M b k = 0 ↔ k = 0 :=
    ⟨fun h => (pm M b).injective (h.trans (mulPerm_zero b).symm), fun h => by rw [h]; exact mulPerm_zero b⟩
  by_cases h : k = 0
  · subst h; rw [mulPerm_zero]
  · rw [up_ne _ h, up_ne _ (mt e.1 h)]

theorem genericFibre_aut_comm_perm {g : DworkFamily.GK} {σ : G} {a : ZMod (M + 1)} {z : Qb} (h : GenericGroupElementData (M := M) n u g σ a z) (b : ZMod (M + 1)) :
    aG hM g ≫ (aK hM).p b = (aK hM).p b ≫ aG hM g := by
  have := (hK hM).1
  refine sq_comm (effP_genericFibre_aut_of_data hM h) (isSub_iff.1 (isSub_perm_action_ring (hK hM) kcH b)).2 (isSub_iff.1 (isSub_perm_action_ring (hK hM) kcH b)).2
    (RingHom.ext fun _ => rfl) (fun k => ?_) (by simp)
  rw [up_mulPerm, map_one, mul_one, one_mul]
  rfl

theorem genericFibre_aut_comm_diagonal {g : DworkFamily.GK} {σ : G} {a : ZMod (M + 1)} {z : Qb} (h : GenericGroupElementData (M := M) n u g σ a z) {ξ : Fin (M + 1) → Qb}
    (hξ : ξ ∈ DiagonalProductOneGroup M) : aG hM g ≫ (aK hM).h ξ = (aK hM).h (fun k => ξ k ^ a.val) ≫ aG hM g := by
  have := (hK hM).1
  refine sq_comm (effP_genericFibre_aut_of_data hM h) (isSub_iff.1 (isSub_diagonal_action_ring (hK hM) kcH ξ hξ)).2
    (isSub_iff.1 (isSub_diagonal_action_ring (hK hM) kcH _ (hg_pow hξ a.val))).2 (RingHom.ext fun _ => rfl) (fun k => ?_) (by simp)
  have e : (g : DworkFamily.Kb →+* DworkFamily.Kb) (kcH (ξ k)) = kcH (ξ k ^ a.val) := by
    rw [← h.om (ξ k) (hξ.1 k)]
    exact h.ov (ξ k)
  rw [e]
  simp [mul_comm]

variable (l : ℕ) [Fact l.Prime]
theorem genericFibre_aut_normalises {g : DworkFamily.GK} {σ : G} {a : ZMod (M + 1)} {z : Qb} (h : GenericGroupElementData (M := M) n u g σ a z) (r : ℕ) :
    Nrm l n u (fun ξ => pb l ((aK hM).h ξ) r) (fun b => pb l ((aK hM).p b) r) a (pb l (aG hM g) r) :=
  ⟨fun b _ => by rw [← cohomology_pullback_comp, ← cohomology_pullback_comp, genericFibre_aut_comm_perm hM h], fun ξ hξ => by rw [← cohomology_pullback_comp, ← cohomology_pullback_comp, genericFibre_aut_comm_diagonal hM h hξ]⟩

theorem genericFibre_aut_one : aG hM 1 = 𝟙 _ := by
  have := (hK hM).1
  have e : (1 : DworkFamily.GK) DworkFamily.tt = DworkFamily.kc 1 * DworkFamily.tt := by
    rw [← kcH_apply, map_one, one_mul]; rfl
  have c := effP_genericFibre_aut hM 1 (one_pow _) e
  have s : up (M := M) (DworkFamily.kc (1 : Qb)⁻¹) = fun _ => 1 := by
    funext k
    by_cases hk : k = 0
    · subst hk; rw [up_zero, inv_one, ← kcH_apply, map_one]
    · rw [up_ne _ hk]
  rw [s] at c
  exact c.uniq ScalesAndPermutesCoordinates.id'

theorem g0_inv (hp : DworkFamily.Par (M + 1) n u) {g : DworkFamily.GK} {σ : G} {a : ZMod (M + 1)} {z : Qb}
    (h : GenericGroupElementData (M := M) n u g σ a z) : ∃ a' : ZMod (M + 1), a * a' = 1 ∧ GenericGroupElementData (M := M) n u g⁻¹ σ⁻¹ a' (σ⁻¹ z⁻¹) := by
  obtain ⟨i, hi, e⟩ := h.ia
  have h1 : a * (u : ZMod (M + 1)) ^ (n - i) = 1 := by
    rw [e, ← pow_add, Nat.add_sub_cancel' hi.le, ← hp.ord, pow_orderOf_eq_one]
  have hov : DworkFamily.Over g⁻¹ σ⁻¹ := fun x => by
    apply g.injective
    change g (g.symm _) = _
    rw [RingEquiv.apply_symm_apply, h.ov]
    congr 1
    exact ((σ : Qb ≃ₐ[ℚ] Qb).apply_symm_apply x).symm
  refine ⟨_, h1, hov, memPowersMod_of_mul_eq_one hp h.ia h1, fun ζ hζ => ?_, ?_, ?_⟩
  · apply σ.injective
    change σ (σ⁻¹ ζ) = σ _
    have s1 : σ (σ⁻¹ ζ) = ζ := (σ : Qb ≃ₐ[ℚ] Qb).apply_symm_apply ζ
    rw [s1, map_pow, h.om ζ hζ, ← pow_mul]
    set a' := (u : ZMod (M + 1)) ^ (n - i)
    have h2 : a.val * a'.val ≡ 1 [MOD M + 1] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa using h1
    have h3 := pow_eq_pow_mod (a.val * a'.val) hζ
    rw [h3, h2, ← pow_eq_pow_mod 1 hζ, pow_one]
  · rw [← map_pow, inv_pow, h.zz, inv_one, map_one]
  · apply g.injective
    change _ = g (DworkFamily.kc _ * DworkFamily.tt)
    change g (g.symm _) = _
    rw [RingEquiv.apply_symm_apply, map_mul, h.gt]
    have s2 : g (DworkFamily.kc (σ⁻¹ z⁻¹)) = DworkFamily.kc z⁻¹ := by
      rw [h.ov]
      congr 1
      exact (σ : Qb ≃ₐ[ℚ] Qb).apply_symm_apply _
    rw [s2, ← mul_assoc, ← kcH_apply, ← kcH_apply, ← map_mul, inv_mul_cancel₀ (z_ne h.zz), map_one, one_mul]

theorem genericFibre_aut_inv (hp : DworkFamily.Par (M + 1) n u) {g : DworkFamily.GK} {σ : G} {a a' : ZMod (M + 1)} {z z' : Qb}
    (h : GenericGroupElementData (M := M) n u g σ a z) (h' : GenericGroupElementData (M := M) n u g⁻¹ σ⁻¹ a' z') :
    aG hM g ≫ aG hM g⁻¹ = 𝟙 _ ∧ aG hM g⁻¹ ≫ aG hM g = 𝟙 _ := by
  rw [← genericFibre_aut_mul hM h h', ← genericFibre_aut_mul hM h' h, mul_inv_cancel, inv_mul_cancel]
  exact ⟨genericFibre_aut_one hM, genericFibre_aut_one hM⟩

variable (j : Qb →+* Ql l)
abbrev GenericFibreLattice (r : ℕ) : Submodule (Ol l) (V l (xK hM) r) :=
  SymmetrisedEigenlattice l j n u (Lat l (xK hM) r) (fun ξ => pb l ((aK hM).h ξ) r) (fun b => pb l ((aK hM).p b) r)

theorem symmetrisedLattice_aut_trace_genericFibre (hp : DworkFamily.Par (M + 1) n u) (hl : ¬ l ∣ M + 1) {g : DworkFamily.GK} {σ : G} {a : ZMod (M + 1)} {z : Qb}
    (h : GenericGroupElementData (M := M) n u g σ a z) (r : ℕ) :
    Stab l (GenericFibreLattice hM l j (n := n) (u := u) r) (pb l (aG hM g) r) ∧ ∃ a', a * a' = 1 ∧ DworkFamily.MemPowersMod (M + 1) n u a' ∧
    ∀ {m : ℕ} (b : Module.Basis (Fin m) (Ol l) (GenericFibreLattice hM l j (n := n) (u := u) r)),
    ((mxB l b (pb l (aG hM g) r)).val.map (algebraMap (Ol l) (Ql l))).trace =
      LinearMap.trace (Ql l) (V l (xK hM) r) ((pb l ((aK hM).p a') r) ∘ₗ pb l (aG hM g) r ∘ₗ
        CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) (fun ξ => pb l ((aK hM).h ξ) r)) := by
  obtain ⟨a', e, h'⟩ := g0_inv hp h
  obtain ⟨i1, i2⟩ := genericFibre_aut_inv hM hp h h'
  have t := symmetrisedLatticeAutTrace_holds eigenProjectorBasicFacts_holds symmetrisedLatticeFree_holds l j a a' (pb l (aG hM g) r) (pb l (aG hM g⁻¹) r) (symmetrySystem_genericFibre hM l hp hl r) h.ia e
    (genericFibre_aut_normalises hM l h r) (genericFibre_aut_normalises hM l h' r) (by rw [← cohomology_pullback_comp, i1]; exact cohomology_pullback_id l _ r)
    (by rw [← cohomology_pullback_comp, i2]; exact cohomology_pullback_id l _ r) (fun v hv => pullback_mem_lattice l _ r v hv) (fun v hv => pullback_mem_lattice l _ r v hv)
  exact ⟨t.1, a', e, h'.ia, fun b => t.2 b⟩
end DworkFamily.G.DworkGenericSpecialisation
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory TensorProduct
noncomputable section
namespace DworkFamily.G.DworkGenericSpecialisation
attribute [local instance] MvPolynomial.gradedAlgebra
open DworkFibreRepresentation DworkPullbackFunctoriality DworkEigenspaceBasics DworkSystemOverField
variable {M : ℕ} (hM : 1 ≤ M) {n u : ℕ} (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l)

theorem finrank_symmetrised_eq_of_dwork_hypersurface (hp : DworkFamily.Par (M + 1) n u) {Y : Scheme.{0}} {A : Act M Y} {r : ℕ}
    (e : V l Y r ≃ₗ[Ql l] V l (xK hM) r) (hL : ∀ v, e v ∈ Lat l (xK hM) r ↔ v ∈ Lat l Y r)
    (hD : ∀ ξ ∈ DiagonalProductOneGroup M, ∀ v, pb l ((aK hM).h ξ) r (e v) = e (pb l (A.h ξ) r v))
    (hP : ∀ b v, pb l ((aK hM).p b) r (e v) = e (pb l (A.p b) r v)) :
    Module.finrank (Ql l) (SymmetrisedEigenspace₃ l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u r) =
      Module.finrank (Ql l) (SymmetrisedEigenspace₃ l A j (DworkFamily.labelNat (M + 1) n u) n u r) := by
  have h9 := (symmetrySystemTransport_holds l (n := n) (u := u) j e hL hD (fun b _ v => hP b v)).1
  have : (SymmetrisedEigenspace₃ l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u r) = (SymmetrisedEigenspace₃ l A j (DworkFamily.labelNat (M + 1) n u) n u r).map e.toLinearMap := by
    ext w
    obtain ⟨v, rfl⟩ := e.surjective w
    constructor
    · intro h
      exact ⟨v, (h9 v).1 h, rfl⟩
    · rintro ⟨v', h', e'⟩
      have : v' = v := e.injective e'
      subst this
      exact (h9 _).2 h'
  rw [this]
  exact LinearEquiv.finrank_map_eq e _

theorem link_E {Y : Scheme.{0}} {A : Act M Y} {r : ℕ} (e : V l Y r ≃ₗ[Ql l] V l (xK hM) r)
    (hD : ∀ ξ ∈ DiagonalProductOneGroup M, ∀ v, pb l ((aK hM).h ξ) r (e v) = e (pb l (A.h ξ) r v)) :
    Ech l (aK hM) j (DworkFamily.labelNat (M + 1) n u) r = 0 ↔ Ech l A j (DworkFamily.labelNat (M + 1) n u) r = 0 := by
  have h := conj_eigenProjector l j (DworkFamily.labelNat (M + 1) n u) e hD
  change CharacterProjector l j _ _ = 0 ↔ CharacterProjector l j _ _ = 0
  rw [← h]
  constructor
  · intro h0
    exact (LinearEquiv.conj e).injective (by rw [h0, map_zero])
  · intro h0
    rw [h0, map_zero]

theorem exists_unit_pow_succ_eq (c : Qb) (hc : c ≠ 0) : ∃ w : Qbˣ, c = (w : Qb) ^ (M + 1) := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.succ_pos M)
  have : w ≠ 0 := fun e => hc (by rw [← hw, e, zero_pow (Nat.succ_ne_zero M)])
  exact ⟨Units.mk0 w this, hw.symm⟩

theorem link_f (hp : DworkFamily.Par (M + 1) n u) (c τ : Qb) (hc : c ≠ 0) (ht : τ ^ (M + 1) ≠ c) (r : ℕ) :
    ∃ e : V l (geometricDworkFibre hM n u c τ) r ≃ₗ[Ql l] V l (xK hM) r, (∀ v, e v ∈ Lat l (xK hM) r ↔ v ∈ Lat l _ r) ∧
      (∀ ξ ∈ DiagonalProductOneGroup M, ∀ v, pb l ((aK hM).h ξ) r (e v) = e (pb l ((fA hM n u c τ).h ξ) r v)) ∧
      (∀ b v, pb l ((aK hM).p b) r (e v) = e (pb l ((fA hM n u c τ).p b) r v)) := by
  obtain ⟨w, hw⟩ := exists_unit_pow_succ_eq (M := M) c hc
  have hw0 : (w : Qb) ≠ 0 := w.ne_zero
  have h1 : (τ / w) ^ (M + 1) ≠ 1 := fun e => ht (by
    rw [div_pow, ← hw] at e
    exact (div_eq_one_iff_eq hc).1 e)
  obtain ⟨p⟩ := nonempty_place₆ (τ / w)
  obtain ⟨e, a, b, d, -⟩ := link l p hM h1 (iqH hM n u c τ) w hw (by field_simp) r
  exact ⟨e, a, b, d⟩

variable {l j}
theorem dwork_rank_vanishing_of_fermat (hp : DworkFamily.Par (M + 1) n u) (hl : ¬ l ∣ M + 1) (h0 : T.FermatFibreRankVanishing l hM n u j) : T.SmoothDworkFibreRank l hM n u j := by
  have h00 : (0 : Qb) ^ (M + 1) ≠ 1 := by rw [zero_pow (Nat.succ_ne_zero M)]; exact zero_ne_one
  intro c τ hc ht
  have K1 : ∀ r, ∃ e : V l (geometricDworkFibre hM n u 1 0) r ≃ₗ[Ql l] V l (xK hM) r, _ := fun r => link_f hM l hp 1 0 one_ne_zero h00 r
  refine ⟨?_, fun r hr => ?_⟩
  · obtain ⟨e, a, b, d⟩ := K1 (M - 1)
    obtain ⟨e', a', b', d'⟩ := link_f hM l hp c τ hc ht (M - 1)
    rw [← finrank_symmetrised_eq_of_dwork_hypersurface hM l j hp e' a' b' d', finrank_symmetrised_eq_of_dwork_hypersurface hM l j hp e a b d]
    exact h0.1
  · obtain ⟨e, a, b, d⟩ := K1 r
    obtain ⟨e', a', b', d'⟩ := link_f hM l hp c τ hc ht r
    exact (link_E hM l j e' b').1 ((link_E hM l j e b).2 (h0.2 r hr))
end DworkFamily.G.DworkGenericSpecialisation
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory TensorProduct
noncomputable section
namespace DworkFamily.G.DworkGenericSpecialisation
attribute [local instance] MvPolynomial.gradedAlgebra
open DworkFibreRepresentation DworkPullbackFunctoriality DworkEigenspaceBasics DworkSystemOverField
variable {M : ℕ} (hM : 1 ≤ M) {n u : ℕ}

theorem pow_congr {ζ : Qb} (hζ : ζ ^ (M + 1) = 1) {x y : ℕ} (h : (x : ZMod (M + 1)) = y) : ζ ^ x = ζ ^ y := by
  rw [pow_eq_pow_mod x hζ, pow_eq_pow_mod y hζ, (ZMod.natCast_eq_natCast_iff' _ _ _).1 h]

theorem mem_gal_of_actsOnRootsOfUnityByPow (hp : DworkFamily.Par (M + 1) n u) {σ : G} {a : ZMod (M + 1)} (ia : DworkFamily.MemPowersMod (M + 1) n u a)
    (om : DworkFamily.ActsOnRootsOfUnityByPow (M + 1) σ a) : σ ∈ Gal (DworkFamily.K0 (M + 1) n u) := by
  refine mem_Gal.2 fun x hx => ?_
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨ζ, hζ, rfl⟩ := hx
    obtain ⟨i, hi, rfl⟩ := ia
    have hu : (u : ZMod (M + 1)) ^ n = 1 := by rw [← hp.ord, pow_orderOf_eq_one]
    have s := sum_shift (n := n) (fun m => ζ ^ (u ^ m)) (fun m => pow_congr hζ (by
      push_cast
      rw [pow_add, hu, mul_one])) i
    rw [map_sum, ← s]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_pow, om ζ hζ, ← pow_mul]
    refine pow_congr hζ ?_
    simp [pow_add, mul_comm]
  | algebraMap x => exact σ.commutes x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

theorem mem_k0 {σ : G} (h : σ ∈ Gal (DworkFamily.K0 (M + 1) n u)) {c τ : Qb} (hc : σ c = c) (ht : σ τ = τ) :
    σ ∈ Gal (k0 (M := M) n u c τ) := by
  refine mem_Gal.2 fun x hx => ?_
  have hle : k0 (M := M) n u c τ ≤ IntermediateField.fixedField (Subgroup.zpowers σ) := by
    refine sup_le (fun y hy => ?_) (IntermediateField.adjoin_le_iff.2 ?_)
    · rintro ⟨f, hf⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hf
      have e : σ y = y := mem_Gal.1 h y hy
      have : ∀ k : ℤ, (σ ^ k) y = y := fun k => by
        have : (σ ^ k) ∈ Gal (DworkFamily.K0 (M + 1) n u) := zpow_mem h k
        exact mem_Gal.1 this y hy
      exact this k
    · intro y hy
      have e : σ y = y := by
        rcases hy with rfl | rfl
        · exact hc
        · exact ht
      rintro ⟨f, hf⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hf
      have hs : σ ∈ MulAction.stabilizer G y := e
      exact (zpow_mem hs k : σ ^ k ∈ MulAction.stabilizer G y)
  exact (IntermediateField.mem_fixedField_iff _ _).1 (hle hx) σ (Subgroup.mem_zpowers σ)

section plc
variable {t0 : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ t0)
theorem dec_t {g : DworkFamily.GK} {σ : G} {z : Qb} (hd : MoretBaillyTheory.DecOn p g Set.univ σ) (h : g DworkFamily.tt = DworkFamily.kc z * DworkFamily.tt) :
    σ t0 = z * t0 := by
  have e := RingHom.congr_fun (dec_pi p hd) (tO p)
  have e2 : thG p g hd.1 (tO p) = thO p z * tO p := Subtype.ext h
  simp only [RingHom.comp_apply, RingHom.coe_coe, piO_tO] at e
  rw [e2, map_mul, piO_thO, piO_tO] at e
  exact e.symm

theorem g0_of {g : DworkFamily.GK} {σ : G} (hd : MoretBaillyTheory.DecOn p g Set.univ σ) (hg : DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g) :
    ∃ a z, GenericGroupElementData (M := M) n u g σ a z := by
  obtain ⟨σ', a, z, ho, ia, om, hz, ht⟩ := hg
  have e : σ' = σ := AlgEquiv.ext fun x => kcH_injective ((ho x).symm.trans (hd.2 x (Set.mem_univ x)))
  subst e
  exact ⟨a, z, ho, ia, om, hz, ht⟩
end plc

theorem exists_bs_eq_some_of_nonempty_basis (l : ℕ) [Fact l.Prime] {X : Scheme.{0}} (A : Act M X) (j : Qb →+* Ql l) (a : Fin (M + 1) → ℕ) (r : ℕ)
    (h : Nonempty (Module.Basis (Fin n) (Ol l) (SymmetrisedEigenlattice₃ l A j a n u r))) : ∃ b, bs l A j a n u r = some b := by
  unfold bs
  split_ifs
  exact ⟨_, rfl⟩
  exact ⟨_, rfl⟩

variable (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l)

theorem exists_bs_eq_some_of_finrank₂ {X : Scheme.{0}} {A : Act M X} {r : ℕ}
    (s : Sys l n u (Lat l X r) (fun ξ => pb l (A.h ξ) r) (fun b => pb l (A.p b) r))
    (hn : Module.finrank (Ql l) (SymmetrisedEigenspace₃ l A j (DworkFamily.labelNat (M + 1) n u) n u r) = n) :
    ∃ b, bs l A j (DworkFamily.labelNat (M + 1) n u) n u r = some b := by
  refine exists_bs_eq_some_of_nonempty_basis l A j _ r ?_
  obtain ⟨b⟩ := (symmetrisedLatticeFree_holds l j s).1
  exact ⟨b.reindex (finCongr hn)⟩

theorem stab_pull {W W' : Type} [AddCommGroup W] [Module (Ql l) W] [AddCommGroup W'] [Module (Ql l) W']
    {L : Submodule (Ol l) W} {L' : Submodule (Ol l) W'} {T : W →ₗ[Ql l] W} {T' : W' →ₗ[Ql l] W'} (e : W ≃ₗ[Ql l] W')
    (he : ∀ v, e v ∈ L' ↔ v ∈ L) (hT : ∀ v, T' (e v) = e (T v)) (h : Stab l L' T') : Stab l L T := by
  refine ⟨⟨fun x y hxy => ?_, fun y => ?_⟩, fun v => ?_⟩
  · apply e.injective
    apply h.1.1
    rw [hT, hT, hxy]
  · obtain ⟨x, hx⟩ := h.1.2 (e y)
    obtain ⟨v, rfl⟩ := e.surjective x
    exact ⟨v, e.injective (by rw [← hT, hx])⟩
  · rw [← he, ← hT, h.2, he]

def integralMonodromy (n u : ℕ) (g : DworkFamily.GK) : GL (Fin n) (Ol l) :=
  mat l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1) (pb l (aG hM g) (M - 1))
def residualMonodromy (n u : ℕ) (g : DworkFamily.GK) : GL (Fin n) (kl l) := DworkFamily.rd (integralMonodromy hM l j n u g)

variable {l j}
variable (hp : DworkFamily.Par (M + 1) n u) (hl : ¬ l ∣ M + 1) (h0 : T.FermatFibreRankVanishing l hM n u j)
include hp hl h0

theorem finrank_symmetrised_genericFibre (r : ℕ) (hr : r = M - 1) :
    Module.finrank (Ql l) (SymmetrisedEigenspace₃ l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u r) = n := by
  subst hr
  have h00 : (0 : Qb) ^ (M + 1) ≠ 1 := by rw [zero_pow (Nat.succ_ne_zero M)]; exact zero_ne_one
  obtain ⟨e, a, b, d⟩ := link_f hM l hp 1 0 one_ne_zero h00 (M - 1)
  rw [finrank_symmetrised_eq_of_dwork_hypersurface hM l j hp e a b d]
  exact h0.1

theorem bsK : ∃ b, bs l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1) = some b :=
  exists_bs_eq_some_of_finrank₂ l j (symmetrySystem_genericFibre hM l hp hl _) (finrank_symmetrised_genericFibre hM hp hl h0 _ rfl)

theorem mat_eq {b : Module.Basis (Fin n) (Ol l) (SymmetrisedEigenlattice₃ l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1))}
    (hb : bs l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1) = some b) (T : V l (xK hM) (M - 1) →ₗ[Ql l] _) :
    mat l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1) T = mxB l b T := by
  unfold mat mxO
  rw [hb]
  rfl

theorem mul_O {g g' : DworkFamily.GK} (hg : DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g) (hg' : DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g') :
    integralMonodromy hM l j n u (g * g') = integralMonodromy hM l j n u g * integralMonodromy hM l j n u g' := by
  obtain ⟨σ, a, z, ho, ia, om, hz, ht⟩ := hg
  obtain ⟨σ', a', z', ho', ia', om', hz', ht'⟩ := hg'
  have d : GenericGroupElementData (M := M) n u g σ a z := ⟨ho, ia, om, hz, ht⟩
  have d' : GenericGroupElementData (M := M) n u g' σ' a' z' := ⟨ho', ia', om', hz', ht'⟩
  obtain ⟨b, hb⟩ := bsK hM hp hl h0
  unfold integralMonodromy
  rw [mat_eq hM hp hl h0 hb, mat_eq hM hp hl h0 hb, mat_eq hM hp hl h0 hb, genericFibre_aut_mul hM d d', cohomology_pullback_comp]
  exact (latticeMatrixMultiplicativity_holds l b b).1 _ _ (symmetrisedLattice_aut_trace_genericFibre hM l j hp hl d _).1 (symmetrisedLattice_aut_trace_genericFibre hM l j hp hl d' _).1

theorem genericFibre_matrices_conj_fibre {c τ : Qb} (hc : c ≠ 0) (ht : τ ^ (M + 1) ≠ c) (hd : T.SmoothDworkFibreRank l hM n u j)
    (e : V l (geometricDworkFibre hM n u c τ) (M - 1) ≃ₗ[Ql l] V l (xK hM) (M - 1))
    (hL : ∀ v, e v ∈ Lat l (xK hM) (M - 1) ↔ v ∈ Lat l _ (M - 1))
    (hD : ∀ ξ ∈ DiagonalProductOneGroup M, ∀ v, pb l ((aK hM).h ξ) (M - 1) (e v) = e (pb l ((fA hM n u c τ).h ξ) (M - 1) v))
    (hP : ∀ b v, pb l ((aK hM).p b) (M - 1) (e v) = e (pb l ((fA hM n u c τ).p b) (M - 1) v)) :
    ∃ X : GL (Fin n) (Ol l), ∀ (T : V l (geometricDworkFibre hM n u c τ) (M - 1) →ₗ[Ql l] _) (T' : V l (xK hM) (M - 1) →ₗ[Ql l] _),
      Stab l (GenericFibreLattice hM l j (n := n) (u := u) (M - 1)) T' → (∀ v, T' (e v) = e (T v)) →
      mat l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1) T' =
        X * fm l hM n u j c τ T * X⁻¹ := by
  obtain ⟨bK, hbK⟩ := bsK hM hp hl h0
  have hF : AllFin l (geometricDworkFibre hM n u c τ) := allFin_of_smoothProper (smoothProper_dwork_hypersurface hM (iqH hM n u c τ) hc ht)
  have s := fun (_ : Unit) => DworkFamily.G.dwork_cohomology_system_field l (RingHom.id Qb) c τ (iq hM n u c τ) hM hp hl (iqH hM n u c τ) (M - 1)
    (hF.fg _) (by
      have := hF.fg (M - 1)
      exact Module.Finite.base_change ℤ_[l] ℚ_[l] (IntegralAdicCohomology l (geometricDworkFibre hM n u c τ) (M - 1)))
  obtain ⟨bY, hbY⟩ := exists_bs_eq_some_of_finrank₂ l j (A := fA hM n u c τ) (s ()) (hd c τ hc ht).1
  have h9 := (symmetrySystemTransport_holds l (n := n) (u := u) j e hL hD (fun b _ v => hP b v)).2
  obtain ⟨X, hX⟩ := ((latticeMatrixMultiplicativity_holds l bY bK).2.2.2 e h9)
  refine ⟨X, fun T T' hs hT => ?_⟩
  rw [mat_eq hM hp hl h0 hbK]
  have : fm l hM n u j c τ T = mxB l bY T := by
    unfold fm mat mxO
    rw [hbY]
    rfl
  rw [this]
  exact hX T T' (stab_pull l e h9 hT hs) hT
end DworkFamily.G.DworkGenericSpecialisation
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory TensorProduct
noncomputable section
namespace DworkFamily.G.DworkGenericSpecialisation
attribute [local instance] MvPolynomial.gradedAlgebra
open DworkFibreRepresentation DworkPullbackFunctoriality DworkEigenspaceBasics DworkRationalTraces
section cyc
variable (l : ℕ) [Fact l.Prime]
def zO : ℤ_[l] →+* Ol l where
  toFun x := ⟨algebraMap ℚ_[l] (Ql l) (x : ℚ_[l]), (mem_integers_iff_norm_le_one₁₅ l _).2 (by
    rw [show ‖algebraMap ℚ_[l] (Ql l) (x : ℚ_[l])‖ = ‖(x : ℚ_[l])‖ from PadicAlgCl.norm_extends l _]
    exact x.2)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)
theorem coe_padicIntInclusion (x : ℤ_[l]) : ((zO l x : Ol l) : Ql l) = algebraMap ℚ_[l] (Ql l) (x : ℚ_[l]) := rfl

theorem res_z (c : ℤ_[l]) : IsLocalRing.residue (Ol l) (zO l c) =
    (((PadicInt.toZModPow 1 c : ZMod (l ^ 1)).val : ℕ) : kl l) := by
  have hn : NeZero (l ^ 1) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  have h : c - (((PadicInt.toZModPow 1 c : ZMod (l ^ 1)).val : ℕ) : ℤ_[l]) ∈ RingHom.ker (PadicInt.toZModPow (p := l) 1) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h
  obtain ⟨y, hy⟩ := h
  have e : c = (((PadicInt.toZModPow 1 c : ZMod (l ^ 1)).val : ℕ) : ℤ_[l]) + (l : ℤ_[l]) ^ 1 * y := by
    rw [← hy]; ring
  have hl : (l : kl l) = 0 := by
    have := res_l l
    rwa [map_natCast] at this
  conv_lhs => rw [e]
  rw [map_add, map_add, map_natCast, map_natCast, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast, hl]
  simp

theorem cast_mod (x : ℕ) : (x : kl l) = ((x % l : ℕ) : kl l) := by
  have hl : (l : kl l) = 0 := by
    have := res_l l
    rwa [map_natCast] at this
  conv_lhs => rw [← Nat.div_add_mod x l]
  rw [Nat.cast_add, Nat.cast_mul, hl, zero_mul, zero_add]

theorem prim_ex (m : ℕ) [NeZero m] : ∃ ζ : Qb, IsPrimitiveRoot ζ m :=
  HasEnoughRootsOfUnity.exists_primitiveRoot Qb m

def cy (σ : G) : (kl l)ˣ :=
  Units.map ((IsLocalRing.residue (Ol l)).comp (zO l)).toMonoidHom (cyclotomicCharacter Qb l σ.toRingEquiv)

theorem cyclotomic_mod_mul (σ σ' : G) : cy l (σ * σ') = cy l σ * cy l σ' := by
  have : (σ * σ').toRingEquiv = σ.toRingEquiv * σ'.toRingEquiv := rfl
  simp only [cy, this, map_mul]

theorem cyclotomic_mod_val {σ : G} {b : ZMod l} (h : DworkFamily.ActsOnRootsOfUnityByPow l σ b) : ((cy l σ : (kl l)ˣ) : kl l) = ((b.val : ℕ) : kl l) := by
  have hn : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := prim_ex l
  have e1 : ζ ^ l = 1 := hζ.pow_eq_one
  have e2 := cyclotomicCharacter.spec l σ.toRingEquiv ζ (n := 1) (by rwa [pow_one])
  have e3 := h ζ e1
  change ((IsLocalRing.residue (Ol l)) (zO l _) : kl l) = _
  rw [res_z]
  have e4 : σ.toRingEquiv ζ = σ ζ := rfl
  rw [e4, e3] at e2
  have hn1 : NeZero (l ^ 1) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  have e5 : b.val = (PadicInt.toZModPow 1 ((cyclotomicCharacter Qb l σ.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) : ZMod (l ^ 1)).val :=
    hζ.pow_inj (ZMod.val_lt b) (by simpa using ZMod.val_lt (PadicInt.toZModPow 1 ((cyclotomicCharacter Qb l σ.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) : ZMod (l ^ 1))) e2
  rw [← e5]
end cyc

theorem root_K {m : ℕ} (hm : 0 < m) {y : DworkFamily.Kb} (hy : y ^ m = 1) : ∃ ζ : Qb, ζ ^ m = 1 ∧ DworkFamily.kc ζ = y := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨ζ, hζ⟩ := prim_ex m
  have h2 : IsPrimitiveRoot (kcH ζ) m := hζ.map_of_injective kcH_injective
  obtain ⟨i, -, rfl⟩ := h2.eq_pow_of_pow_eq_one hy
  exact ⟨ζ ^ i, by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow], by rw [← kcH_apply, map_pow]⟩

variable {M : ℕ} (hM : 1 ≤ M)

structure GenericAutomorphismData (g : DworkFamily.GK) (σ : G) (a : ZMod (M + 1)) (z : Qb) : Prop where
  ov : DworkFamily.Over g σ
  om : DworkFamily.ActsOnRootsOfUnityByPow (M + 1) σ a
  zz : z ^ (M + 1) = 1
  gt : g DworkFamily.tt = DworkFamily.kc z * DworkFamily.tt

theorem GenericAutomorphismData.d {g : DworkFamily.GK} {σ : G} {a : ZMod (M + 1)} {z : Qb} (h : GenericAutomorphismData (M := M) g σ a z) :
    GenericGroupElementData (M := M) 2 a.val g σ a z :=
  ⟨h.ov, ⟨1, by norm_num, by simp⟩, h.om, h.zz, h.gt⟩
theorem GenericGroupElementData.e {n u : ℕ} {g : DworkFamily.GK} {σ : G} {a : ZMod (M + 1)} {z : Qb} (h : GenericGroupElementData (M := M) n u g σ a z) :
    GenericAutomorphismData (M := M) g σ a z := ⟨h.ov, h.om, h.zz, h.gt⟩

theorem GenericAutomorphismData.mul {g g' : DworkFamily.GK} {σ σ' : G} {a a' : ZMod (M + 1)} {z z' : Qb} (h : GenericAutomorphismData (M := M) g σ a z)
    (h' : GenericAutomorphismData (M := M) g' σ' a' z') : GenericAutomorphismData (M := M) (g * g') (σ * σ') (a * a') (z * σ z') := by
  refine ⟨fun x => ?_, fun ζ hζ => ?_, ?_, ?_⟩
  · change g (g' _) = _
    rw [h'.ov, h.ov]; rfl
  · change σ (σ' ζ) = _
    rw [h'.om ζ hζ, map_pow, h.om ζ hζ, ← pow_mul]
    refine pow_congr hζ ?_
    simp
  · rw [mul_pow, h.zz, one_mul, ← map_pow, h'.zz, map_one]
  · change g (g' DworkFamily.tt) = _
    rw [h'.gt, map_mul, h.gt, h.ov z', ← kcH_apply, ← kcH_apply, ← kcH_apply, map_mul]
    ring

theorem GenericAutomorphismData.inv {g : DworkFamily.GK} {σ : G} {a a' : ZMod (M + 1)} {z : Qb} (h : GenericAutomorphismData (M := M) g σ a z) (ha : a * a' = 1) :
    GenericAutomorphismData (M := M) g⁻¹ σ⁻¹ a' (σ⁻¹ z⁻¹) := by
  have hov : DworkFamily.Over g⁻¹ σ⁻¹ := fun x => by
    apply g.injective
    change g (g.symm _) = _
    rw [RingEquiv.apply_symm_apply, h.ov]
    congr 1
    exact ((σ : Qb ≃ₐ[ℚ] Qb).apply_symm_apply x).symm
  refine ⟨hov, fun ζ hζ => ?_, ?_, ?_⟩
  · apply σ.injective
    change σ (σ⁻¹ ζ) = σ _
    have s1 : σ (σ⁻¹ ζ) = ζ := (σ : Qb ≃ₐ[ℚ] Qb).apply_symm_apply ζ
    rw [s1, map_pow, h.om ζ hζ, ← pow_mul]
    have e : ζ = ζ ^ 1 := (pow_one ζ).symm
    conv_lhs => rw [e]
    refine pow_congr hζ ?_
    simpa using ha.symm
  · rw [← map_pow, inv_pow, h.zz, inv_one, map_one]
  · apply g.injective
    change g (g.symm _) = g (DworkFamily.kc _ * DworkFamily.tt)
    rw [RingEquiv.apply_symm_apply, map_mul, h.gt]
    have s2 : g (DworkFamily.kc (σ⁻¹ z⁻¹)) = DworkFamily.kc z⁻¹ := by
      rw [h.ov]
      congr 1
      exact (σ : Qb ≃ₐ[ℚ] Qb).apply_symm_apply _
    rw [s2, ← mul_assoc, ← kcH_apply, ← kcH_apply, ← map_mul, inv_mul_cancel₀ (z_ne h.zz), map_one, one_mul]

theorem isIso_genericFibre_aut {g : DworkFamily.GK} {σ : G} {a a' : ZMod (M + 1)} {z : Qb} (h : GenericAutomorphismData (M := M) g σ a z) (ha : a * a' = 1) :
    aG hM g ≫ aG hM g⁻¹ = 𝟙 _ ∧ aG hM g⁻¹ ≫ aG hM g = 𝟙 _ := by
  have h' := h.inv ha
  rw [← genericFibre_aut_mul hM h.d h'.d, ← genericFibre_aut_mul hM h'.d h.d, mul_inv_cancel, inv_mul_cancel]
  exact ⟨genericFibre_aut_one hM, genericFibre_aut_one hM⟩
end DworkFamily.G.DworkGenericSpecialisation
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory TensorProduct
noncomputable section
namespace DworkFamily.G.DworkGenericSpecialisation
attribute [local instance] MvPolynomial.gradedAlgebra
open DworkFibreRepresentation DworkPullbackFunctoriality DworkEigenspaceBasics DworkSystemOverField
variable {M : ℕ} (hM : 1 ≤ M) {n u l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l}

theorem up_one {R : Type} [CommRing R] : up (M := M) (1 : R) = fun _ => 1 := by
  funext k
  by_cases h : k = 0
  · subst h; exact up_zero _
  · exact up_ne _ h

variable (hp : DworkFamily.Par (M + 1) n u) (hl : ¬ l ∣ M + 1) (h0 : T.FermatFibreRankVanishing l hM n u j)
include hp hl h0

theorem residualMonodromy_specialisation (t0 : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ t0) (ht0 : t0 ≠ 0) (ht : t0 ^ (M + 1) ≠ 1) :
    ∃ X : GL (Fin n) (kl l), ∀ g (σ : G), DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → MoretBaillyTheory.DecOn p g Set.univ σ →
      residualMonodromy hM l j n u g = X * red (DworkFibreRepresentation.R l hM n u j (t0 ^ (M + 1))⁻¹ 1) σ * X⁻¹ := by
  have hd := dwork_rank_vanishing_of_fermat hM hp hl h0
  set c : Qb := (t0 ^ (M + 1))⁻¹ with hcdef
  have hc : c ≠ 0 := inv_ne_zero (pow_ne_zero _ ht0)
  have ht' : (1 : Qb) ^ (M + 1) ≠ c := by
    rw [one_pow, hcdef]
    exact fun e => ht (inv_eq_one.1 e.symm)
  let w : Qbˣ := Units.mk0 t0⁻¹ (inv_ne_zero ht0)
  have h1 : c = (w : Qb) ^ (M + 1) := by simp [w, hcdef]
  have h2 : (1 : Qb) = t0 * w := by simp [w, ht0]
  obtain ⟨e, a, b, d, G'⟩ := link l p hM ht (iqH hM n u c 1) w h1 h2 (M - 1)
  obtain ⟨X, hX⟩ := genericFibre_matrices_conj_fibre hM hp hl h0 hc ht' hd e a b d
  refine ⟨DworkFamily.rd X, fun g σ hg hdc => ?_⟩
  obtain ⟨a', z, D⟩ := g0_of p hdc hg
  have hσ := dec_t p hdc D.gt
  have hz0 := z_ne D.zz
  have hσc : σ c = c := by
    rw [hcdef, map_inv₀, map_pow, hσ, mul_pow, D.zz, one_mul]
  have hgal : σ ∈ Gal (k0 (M := M) n u c 1) := mem_k0 (mem_gal_of_actsOnRootsOfUnityByPow hp D.ia D.om) hσc (map_one σ)
  have Eγ := (fibre_galoisAction_statement l hM n u c 1 hp).1 σ hgal
  rw [← up_one] at Eγ
  have key := G' g σ z 1 _ (aG hM g) hdc D.zz D.gt (effP_genericFibre_aut_of_data hM D) Eγ (by
    change t0⁻¹ * z⁻¹ = 1 * σ t0⁻¹
    rw [map_inv₀, hσ, one_mul, mul_inv, mul_comm])
  have e1 := hX _ _ (symmetrisedLattice_aut_trace_genericFibre hM l j hp hl D (M - 1)).1 key
  have hR : DworkFibreRepresentation.R l hM n u j c 1 σ = fm l hM n u j c 1 (pb l (gm hM n u c 1 σ) (M - 1)) := by
    unfold DworkFibreRepresentation.R
    rw [if_pos ⟨hc, ht'⟩]
  change DworkFamily.rd (mat l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1) (pb l (aG hM g) (M - 1))) = _
  rw [e1]
  change _ = DworkFamily.rd X * DworkFamily.rd (DworkFibreRepresentation.R l hM n u j c 1 σ) * (DworkFamily.rd X)⁻¹
  rw [hR]
  simp only [DworkFamily.rd, map_mul, map_inv]

theorem spec0G (p : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) :
    ∃ X : GL (Fin n) (kl l), ∀ g (σ : G) (z : Qb), DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → MoretBaillyTheory.DecOn p g Set.univ σ →
      g DworkFamily.tt = DworkFamily.kc z * DworkFamily.tt → residualMonodromy hM l j n u g = X * DworkFamily.rd (DworkFibreRepresentation.V0 l hM n u j σ z) * X⁻¹ := by
  have hd := dwork_rank_vanishing_of_fermat hM hp hl h0
  have ht : (0 : Qb) ^ (M + 1) ≠ 1 := by rw [zero_pow (Nat.succ_ne_zero M)]; exact zero_ne_one
  obtain ⟨e, a, b, d, G'⟩ := link l p hM ht (iqH hM n u 1 0) 1 (by simp) (by simp) (M - 1)
  obtain ⟨X, hX⟩ := genericFibre_matrices_conj_fibre hM hp hl h0 one_ne_zero ht hd e a b d
  refine ⟨DworkFamily.rd X, fun g σ z hg hdc hgz => ?_⟩
  obtain ⟨a', z', D⟩ := g0_of p hdc hg
  obtain rfl : z' = z := kcH_injective (mul_right_cancel₀ tt_ne (D.gt.symm.trans hgz))
  have hz0 := z_ne D.zz
  have hgal : σ ∈ Gal (k0 (M := M) n u 1 0) := mem_k0 (mem_gal_of_actsOnRootsOfUnityByPow hp D.ia D.om) (map_one σ) (map_zero σ)
  have Eg := (fibre_galoisAction_statement l hM n u 1 0 hp).1 σ hgal
  have sd : IsSub (iq hM n u 1 0) (up z'⁻¹) 1 ((fA hM n u 1 0).d z'⁻¹) :=
    substitutionMap_isSubstitution_dwork (iqH hM n u 1 0) (up z'⁻¹) 1 rfl (fun k => by
      by_cases h : k = 0
      · subst h; rw [up_zero, inv_pow, D.zz, inv_one]
      · rw [up_ne _ h, one_pow]) (zero_mul _)
  have Ec := (isSub_iff.1 sd).2.comp Eg
  have s1 : (RingHom.id Qb).comp (σ : Qb →+* Qb) = σ := RingHom.id_comp _
  have s2 : (fun k : Fin (M + 1) => up z'⁻¹ ((1 : Equiv.Perm (Fin (M + 1))) k) * (RingHom.id Qb) 1) = up z'⁻¹ := by
    funext k
    simp
  rw [s1, s2, mul_one] at Ec
  have key := G' g σ z' z'⁻¹ _ (aG hM g) hdc D.zz D.gt (effP_genericFibre_aut_of_data hM D) Ec (by
    change (1 : Qb) * z'⁻¹ = z'⁻¹ * σ 1
    rw [map_one, one_mul, mul_one])
  have e1 := hX _ _ (symmetrisedLattice_aut_trace_genericFibre hM l j hp hl D (M - 1)).1 key
  change DworkFamily.rd (mat l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1) (pb l (aG hM g) (M - 1))) = _
  rw [e1, cohomology_pullback_comp]
  simp only [DworkFamily.rd, map_mul, map_inv]
  rfl
end DworkFamily.G.DworkGenericSpecialisation
end
end
section
noncomputable section
namespace DworkFamily.G
namespace T
open DworkGenericSpecialisation AutomorphyLiftingStatement CharactersWithLocalConditions
def ResidualActionFinitelyDetermined (l : ℕ) [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (j : Qb →+* Ql l) : Prop :=
  DworkFamily.Par (M + 1) n u → ¬ l ∣ M + 1 → T.FermatFibreRankVanishing l hM n u j → ∃ S : Finset DworkFamily.Kb, ∀ g h, DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g →
    DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u h → (∀ y ∈ S, g y = h y) → residualMonodromy hM l j n u g = residualMonodromy hM l j n u h
end T
end DworkFamily.G
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.G.GenericMonodromyContinuity
attribute [local instance] MvPolynomial.gradedAlgebra
open DworkFibreRepresentation DworkPullbackFunctoriality DworkGenericSpecialisation
variable {M : ℕ} (hM : 1 ≤ M)

abbrev F0 : IntermediateField ℚ DworkFamily.Kb := IntermediateField.adjoin ℚ ({DworkFamily.tt} : Set DworkFamily.Kb)
def t0 : F0 := ⟨DworkFamily.tt, IntermediateField.subset_adjoin _ _ rfl⟩

theorem tt_pow : DworkFamily.tt ^ (M + 1) ≠ 1 := fun e => by
  have h : algebraMap (Polynomial Qb) DworkFamily.Kb (Polynomial.X ^ (M + 1)) = algebraMap (Polynomial Qb) DworkFamily.Kb 1 := by
    rw [map_pow, map_one]
    exact e
  have h2 := congrArg Polynomial.natDegree (PlaceValuationTrait.alg_inj (K := Qb) h)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at h2
  omega

theorem t0_pow : t0 ^ (M + 1) ≠ 1 := fun e => tt_pow (M := M) (by
  have := congrArg (algebraMap F0 DworkFamily.Kb) e
  rwa [map_pow, map_one] at this)

include hM in
theorem sp0 : UnitarySimilitudeShimura.SP (M - 1) (dwI hM (1 : F0) t0 ≫ ProjSpace.π F0 M) := by
  have h1 := ((dworkFormJacobianCriterion_holds F0 M hM).1 1 t0).2 (Ne.isUnit (Nat.cast_ne_zero.2 (Nat.succ_ne_zero M))) isUnit_one
    (Ne.isUnit (sub_ne_zero.2 t0_pow))
  obtain ⟨a, b⟩ := hypersurfaceSmoothProjective_holds F0 M (M + 1) _ _ (dwI hM (1 : F0) t0) hM (Nat.succ_pos _) ((dworkFormJacobianCriterion_holds F0 M hM).1 1 t0).1
    (dwH hM (1 : F0) t0) h1
  exact ⟨a, b⟩

theorem agree_F0 {g h : DworkFamily.GK} (ht : g DworkFamily.tt = h DworkFamily.tt) {x : DworkFamily.Kb} (hx : x ∈ F0) : g x = h x := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact ht
  | algebraMap x => rw [eq_ratCast (algebraMap ℚ DworkFamily.Kb) x, map_ratCast, map_ratCast]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

theorem specMap_comp₁₀ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (ψ : A →+* B) (φ : B →+* C) :
    UnitarySimilitudeShimura.spectrumMap₂ φ ≫ UnitarySimilitudeShimura.spectrumMap₂ ψ = UnitarySimilitudeShimura.spectrumMap₂ (φ.comp ψ) := by
  simp only [UnitarySimilitudeShimura.spectrumMap₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem fin_gen (E : IntermediateField F0 DworkFamily.Kb) [FiniteDimensional F0 E] : ∃ S : Finset DworkFamily.Kb, ∀ g h : DworkFamily.GK,
    g DworkFamily.tt = h DworkFamily.tt → (∀ y ∈ S, g y = h y) → ∀ e : E, g e = h e := by
  classical
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule F0 E).FG)
  refine ⟨s.image Subtype.val, fun g h ht hy e => ?_⟩
  have he : e ∈ Submodule.span F0 (s : Set E) := hs ▸ Submodule.mem_top
  induction he using Submodule.span_induction with
  | mem x hx => exact hy _ (Finset.mem_image_of_mem _ hx)
  | zero => simp
  | add x y _ _ hx hy => simp only [AddMemClass.coe_add, map_add, hx, hy]
  | smul a x _ hx =>
    have e1 : ((a • x : E) : DworkFamily.Kb) = (a : DworkFamily.Kb) * (x : DworkFamily.Kb) := rfl
    rw [e1, map_mul, map_mul, hx, agree_F0 ht a.2]

variable (l : ℕ) [Fact l.Prime]

theorem dsc (hA : T.AlgebraicOverRatFuncField) (r : ℕ) (x : TorsionEtaleCohomology l (xK hM) 1 r) : ∃ S : Finset DworkFamily.Kb, ∀ (g h : DworkFamily.GK) (z z' : Qb),
    z ^ (M + 1) = 1 → z' ^ (M + 1) = 1 → g DworkFamily.tt = DworkFamily.kc z * DworkFamily.tt → h DworkFamily.tt = DworkFamily.kc z' * DworkFamily.tt →
    (∀ y ∈ S, g y = h y) → ConstantSheafCohomology.pull (aG hM g) (Zn l 1) r x = ConstantSheafCohomology.pull (aG hM h) (Zn l 1) r x := by
  classical
  haveI : Algebra.IsAlgebraic F0 DworkFamily.Kb := hA
  haveI : IsQuasiCompactSeparated (dwX hM (1 : F0) t0) := qs_of_sp_structureMap (sp0 hM)
  obtain ⟨a, ha, hE, hs⟩ := lvl (dwH hM (1 : F0) t0) (algebraMap F0 DworkFamily.Kb) (RingEquiv.refl DworkFamily.Kb) (hK hM)
    (1 : DworkFamily.Kbˣ) (by simp) (by simp; rfl)
  obtain ⟨E, T, π, y, hy, hp⟩ := ConstantSheafCohomology.descend (k := F0) (K := DworkFamily.Kb) (dwI hM (1 : F0) t0 ≫ ProjSpace.π F0 M) (Zn l 1) r
    (ConstantSheafCohomology.pull (inv a) (Zn l 1) r x)
  haveI := E.2
  obtain ⟨S, hS⟩ := fin_gen E.1
  have hx : ConstantSheafCohomology.pull (a ≫ π) (Zn l 1) r y = x := by
    rw [ConstantSheafCohomology.pull_comp, LinearMap.comp_apply, hy, ← LinearMap.comp_apply, ← ConstantSheafCohomology.pull_comp, IsIso.hom_inv_id, ConstantSheafCohomology.pull_id]
    rfl
  have hm := (dwH hM (1 : F0) t0).1
  have key : ∀ (g : DworkFamily.GK) (z : Qb), z ^ (M + 1) = 1 → g DworkFamily.tt = DworkFamily.kc z * DworkFamily.tt →
      (aG hM g ≫ a) ≫ pullback.snd _ _ ≫ UnitarySimilitudeShimura.spectrumMap₂ (algebraMap E.1 DworkFamily.Kb) =
        iK hM ≫ ProjSpace.π DworkFamily.Kb M ≫ UnitarySimilitudeShimura.spectrumMap₂ ((g : DworkFamily.Kb →+* DworkFamily.Kb).comp (algebraMap E.1 DworkFamily.Kb)) := by
    intro g z hz hg
    have e0 : UnitarySimilitudeShimura.spectrumMap₂ ((RingEquiv.refl DworkFamily.Kb : DworkFamily.Kb ≃+* DworkFamily.Kb) : DworkFamily.Kb →+* DworkFamily.Kb) = 𝟙 _ := specMap_ringHom_id₃
    rw [e0, Category.comp_id] at hs
    rw [Category.assoc, reassoc_of% hs, reassoc_of% (effP_genericFibre_aut hM g hz hg).1, specMap_comp₁₀]
  refine ⟨insert DworkFamily.tt S, fun g h z z' hz hz' hg hh hy => ?_⟩
  have ht : g DworkFamily.tt = h DworkFamily.tt := hy _ (Finset.mem_insert_self _ _)
  have hyS : ∀ y ∈ S, g y = h y := fun y m => hy y (Finset.mem_insert_of_mem m)
  have hzz : z = z' := kcH_injective (mul_right_cancel₀ tt_ne ((hg.symm.trans ht).trans hh))
  subst hzz
  have h1 : (aG hM g ≫ a) ≫ pullback.fst _ _ = (aG hM h ≫ a) ≫ pullback.fst _ _ := by
    have c1 := (effP_genericFibre_aut hM g hz hg).comp hE
    have c2 := (effP_genericFibre_aut hM h hz hh).comp hE
    have e1 : (g : DworkFamily.Kb →+* DworkFamily.Kb).comp (((RingEquiv.refl DworkFamily.Kb : DworkFamily.Kb ≃+* DworkFamily.Kb) : DworkFamily.Kb →+* DworkFamily.Kb).comp
        (algebraMap F0 DworkFamily.Kb)) = (h : DworkFamily.Kb →+* DworkFamily.Kb).comp (((RingEquiv.refl DworkFamily.Kb : DworkFamily.Kb ≃+* DworkFamily.Kb) : DworkFamily.Kb →+* DworkFamily.Kb).comp
        (algebraMap F0 DworkFamily.Kb)) := RingHom.ext fun x => agree_F0 ht x.2
    have e2 : (fun k : Fin (M + 1) => up (DworkFamily.kc z⁻¹) ((1 : Equiv.Perm (Fin (M + 1))) k) *
        (g : DworkFamily.Kb →+* DworkFamily.Kb) (up ((1 : DworkFamily.Kbˣ) : DworkFamily.Kb) k)) = fun k => up (DworkFamily.kc z⁻¹) ((1 : Equiv.Perm (Fin (M + 1))) k) *
        (h : DworkFamily.Kb →+* DworkFamily.Kb) (up ((1 : DworkFamily.Kbˣ) : DworkFamily.Kb) k) := by
      funext k
      rw [map_up, map_up]
      simp
    rw [e1, e2] at c1
    simpa only [Category.assoc] using c1.uniq c2
  have h2 : (aG hM g ≫ a) ≫ pullback.snd _ _ ≫ UnitarySimilitudeShimura.spectrumMap₂ (algebraMap E.1 DworkFamily.Kb) =
      (aG hM h ≫ a) ≫ pullback.snd _ _ ≫ UnitarySimilitudeShimura.spectrumMap₂ (algebraMap E.1 DworkFamily.Kb) := by
    rw [key g z hz hg, key h z hz hh]
    congr 3
    exact RingHom.ext fun e => hS g h ht hyS e
  have h3 := hp _ _ h1 h2
  rw [← hx, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← ConstantSheafCohomology.pull_comp, ← ConstantSheafCohomology.pull_comp]
  simp only [Category.assoc] at h3 ⊢
  rw [h3]
end DworkFamily.G.GenericMonodromyContinuity
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory TensorProduct
noncomputable section
namespace DworkFamily.G.GenericMonodromyContinuity
attribute [local instance] MvPolynomial.gradedAlgebra
open DworkFibreRepresentation DworkPullbackFunctoriality DworkGenericSpecialisation DworkEigenspaceBasics
variable (l : ℕ) [Fact l.Prime]

theorem reduction_matrix_eq_of_congr_mod {W : Type} [AddCommGroup W] [Module (Ql l) W] {L : Submodule (Ol l) W} {m : ℕ}
    (b : Module.Basis (Fin m) (Ol l) L) {T T' : W →ₗ[Ql l] W} (hT : Stab l L T) (hT' : Stab l L T')
    (h : ∀ v ∈ L, ∃ v' ∈ L, T v - T' v = (l : Ql l) • v') :
    DworkFamily.rd (mxB l b T) = DworkFamily.rd (mxB l b T') := by
  refine Units.ext (Matrix.ext fun k i => ?_)
  obtain ⟨y, hy, e⟩ := h (b i) (b i).2
  have f1 := (latticeMatrixMultiplicativity_holds l b b).2.2.1 T hT i
  have f2 := (latticeMatrixMultiplicativity_holds l b b).2.2.1 T' hT' i
  have key : ∀ (c : Ol l) (w : W), c • w = (c : Ql l) • w := fun _ _ => rfl
  have e2 : (∑ k, ((mxB l b T).val k i - (mxB l b T').val k i) • b k : L) = (l : Ol l) • (⟨y, hy⟩ : L) := by
    apply Subtype.ext
    have c1 : ((l : Ol l) : Ql l) = (l : Ql l) := by simp
    rw [Submodule.coe_smul, key, c1, ← e, f1, f2, ← Finset.sum_sub_distrib, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Submodule.coe_smul, key, ← sub_smul]
    congr 1
  have e3 := congrArg (fun x => b.repr x k) e2
  simp only [Module.Basis.repr_sum_self, map_smul, Finsupp.smul_apply, smul_eq_mul] at e3
  have e4 := congrArg (IsLocalRing.residue (Ol l)) e3
  rw [map_sub, map_mul, DworkRationalTraces.res_l, zero_mul, sub_eq_zero] at e4
  exact e4

def latticeGenAddHom (X : Scheme.{0}) (r : ℕ) : EtaleCohomologyTheory.IntegralAdicCohomology l X r →+ V l X r := AddMonoidHom.mk' (gen l) fun a b => by
  have e : ((1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] (a + b) : RationalAdicCohomology l X r) = 1 ⊗ₜ a + 1 ⊗ₜ b := TensorProduct.tmul_add _ _ _
  exact (congrArg (fun w : (EtaleCohomologyTheory.W l).H X r => (1 : Ql l) ⊗ₜ[ℚ_[l]] w) e).trans (TensorProduct.tmul_add _ _ _)

theorem pullback_sub_mem_smul_lattice {X Y : Scheme.{0}} (hF : AllFin l X) (a b : X ⟶ Y) (r : ℕ)
    (hx : ∀ x : TorsionEtaleCohomology l Y 1 r, ConstantSheafCohomology.pull a (Zn l 1) r x = ConstantSheafCohomology.pull b (Zn l 1) r x) (v : V l Y r) (hv : v ∈ Lat l Y r) :
    ∃ v' ∈ Lat l X r, pb l a r v - pb l b r v = (l : Ql l) • v' := by
  induction hv using Submodule.span_induction with
  | mem x hx' =>
    obtain ⟨t, rfl⟩ := hx'
    have h1 : (adicPullback (l := l) a r t - adicPullback (l := l) b r t).1 1 = 0 := by
      have s : (adicPullback (l := l) a r t - adicPullback (l := l) b r t).1 1 =
          (adicPullback (l := l) a r t).1 1 - (adicPullback (l := l) b r t).1 1 := rfl
      rw [s, sub_eq_zero]
      exact (IntegralAdicCohomology.pull_apply a r 1 t).trans ((hx _).trans (IntegralAdicCohomology.pull_apply b r 1 t).symm)
    obtain ⟨y, hy⟩ := hF.ker r 1 _ h1
    refine ⟨gen l y, Submodule.subset_span ⟨y, rfl⟩, ?_⟩
    have e1 : pb l a r (gen l t) - pb l b r (gen l t) =
        latticeGenAddHom l X r (adicPullback (l := l) a r t - adicPullback (l := l) b r t) := by
      rw [map_sub]
      rfl
    have e2 : ((l : ℤ_[l]) ^ 1 • y) = l • y := by
      rw [pow_one, Nat.cast_smul_eq_nsmul]
    have e3 : l • gen l y = (l : Ql l) • gen l y := (Nat.cast_smul_eq_nsmul _ _ _).symm
    refine (e1.trans ?_).trans e3
    rw [hy, e2, map_nsmul]
    rfl
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ hx' hy' =>
    obtain ⟨p, hp, ep⟩ := hx'
    obtain ⟨q, hq, eq⟩ := hy'
    refine ⟨p + q, add_mem hp hq, ?_⟩
    rw [map_add, map_add, smul_add, ← ep, ← eq]
    abel
  | smul c x _ hx' =>
    obtain ⟨p, hp, ep⟩ := hx'
    refine ⟨c • p, Submodule.smul_mem _ _ hp, ?_⟩
    have key : ∀ (w : V l X r), c • w = (c : Ql l) • w := fun _ => rfl
    have key' : c • x = (c : Ql l) • x := rfl
    rw [key', map_smul, map_smul, ← smul_sub, ep, key, smul_comm]
theorem reduction_matrix_eq_of_congr_mod_inf {W : Type} [AddCommGroup W] [Module (Ql l) W] {Lt : Submodule (Ol l) W} {Sp : Submodule (Ql l) W} {m : ℕ}
    (b : Module.Basis (Fin m) (Ol l) (Lt ⊓ Sp.restrictScalars (Ol l) : Submodule (Ol l) W)) {T T' : W →ₗ[Ql l] W}
    (hT : Stab l (Lt ⊓ Sp.restrictScalars (Ol l)) T) (hT' : Stab l (Lt ⊓ Sp.restrictScalars (Ol l)) T')
    (h : ∀ v ∈ Lt, ∃ v' ∈ Lt, T v - T' v = (l : Ql l) • v') :
    DworkFamily.rd (mxB l b T) = DworkFamily.rd (mxB l b T') := by
  refine reduction_matrix_eq_of_congr_mod l b hT hT' fun v hv => ?_
  obtain ⟨v', hv', e⟩ := h v (Submodule.mem_inf.1 hv).1
  refine ⟨v', Submodule.mem_inf.2 ⟨hv', ?_⟩, e⟩
  have m1 : T v ∈ Sp := (Submodule.mem_inf.1 ((hT.2 v).2 hv)).2
  have m2 : T' v ∈ Sp := (Submodule.mem_inf.1 ((hT'.2 v).2 hv)).2
  have hl0 : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have e3 : v' = (l : Ql l)⁻¹ • (T v - T' v) := by
    rw [e, smul_smul, inv_mul_cancel₀ hl0, one_smul]
  change v' ∈ Sp
  rw [e3]
  exact Sp.smul_mem _ (sub_mem m1 m2)
end DworkFamily.G.GenericMonodromyContinuity
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory TensorProduct
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
namespace DworkFamily.G
open DworkFibreRepresentation DworkPullbackFunctoriality DworkGenericSpecialisation GenericMonodromyContinuity

theorem cong_aux (l : ℕ) [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) {n u : ℕ} (j : Qb →+* Ql l) (hp : DworkFamily.Par (M + 1) n u)
    (hl : ¬ l ∣ M + 1) (h0 : T.FermatFibreRankVanishing l hM n u j) {g h : DworkFamily.GK} {σ σ' : G} {a a' : ZMod (M + 1)} {z z' : Qb}
    (d : GenericGroupElementData (M := M) n u g σ a z) (d' : GenericGroupElementData (M := M) n u h σ' a' z')
    (hpull : ∀ x : EtaleCohomologyTheory.TorsionEtaleCohomology l (xK hM) 1 (M - 1), ConstantSheafCohomology.pull (aG hM g) (Zn l 1) (M - 1) x = ConstantSheafCohomology.pull (aG hM h) (Zn l 1) (M - 1) x) :
    residualMonodromy hM l j n u g = residualMonodromy hM l j n u h := by
  obtain ⟨b, hb⟩ := bsK hM hp hl h0
  have e1 : integralMonodromy hM l j n u g = mxB l b (pb l (aG hM g) (M - 1)) := mat_eq hM hp hl h0 hb _
  have e2 : integralMonodromy hM l j n u h = mxB l b (pb l (aG hM h) (M - 1)) := mat_eq hM hp hl h0 hb _
  change DworkFamily.rd (integralMonodromy hM l j n u g) = DworkFamily.rd (integralMonodromy hM l j n u h)
  rw [e1, e2]
  exact reduction_matrix_eq_of_congr_mod_inf l (Lt := Lat l (xK hM) (M - 1)) (Sp := SymmetrisedEigenspace₃ l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1)) b
    (symmetrisedLattice_aut_trace_genericFibre hM l j hp hl d (M - 1)).1 (symmetrisedLattice_aut_trace_genericFibre hM l j hp hl d' (M - 1)).1
    (pullback_sub_mem_smul_lattice l (allFin_K hM l) (aG hM g) (aG hM h) (M - 1) hpull)

theorem residual_monodromy_continuous (l : ℕ) [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (j : Qb →+* Ql l) : T.ResidualActionFinitelyDetermined l hM n u j := by
  intro hp hl h0
  classical
  have hfin : Finite (EtaleCohomologyTheory.TorsionEtaleCohomology l (xK hM) 1 (M - 1)) := allFin_K hM l 1 (M - 1)
  choose S hS using dsc hM l algebraic_over_function_field_holds (M - 1)
  refine ⟨(Set.finite_univ (α := EtaleCohomologyTheory.TorsionEtaleCohomology l (xK hM) 1 (M - 1))).toFinset.biUnion S, fun g h hg hh hy => ?_⟩
  obtain ⟨σ, a, z, ho, ia, om, hz, ht⟩ := hg
  obtain ⟨σ', a', z', ho', ia', om', hz', ht'⟩ := hh
  exact cong_aux l hM j hp hl h0 (σ := σ) (σ' := σ') (a := a) (a' := a') (z := z) (z' := z') ⟨ho, ia, om, hz, ht⟩
    ⟨ho', ia', om', hz', ht'⟩ fun x => hS x g h z z' hz hz' ht ht'
    (fun y m => hy y (Finset.mem_biUnion.2 ⟨x, by simp, m⟩))
end DworkFamily.G

end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory TensorProduct
noncomputable section
namespace DworkFamily.G.DworkGenericSpecialisation
attribute [local instance] MvPolynomial.gradedAlgebra
open DworkFibreRepresentation DworkPullbackFunctoriality DworkEigenspaceBasics
section lin
variable (l : ℕ) [Fact l.Prime] {H : Type} [AddCommGroup H] [Module ℚ_[l] H]

theorem bilinForm_baseChange_tmul (b : LinearMap.BilinForm ℚ_[l] H) (a a' : Ql l) (x y : H) :
    LinearMap.BilinForm.baseChange (Ql l) b (a ⊗ₜ x) (a' ⊗ₜ y) = algebraMap ℚ_[l] (Ql l) (b x y) * (a * a') := by
  rw [LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def]

theorem bilinForm_baseChange_nondegenerate_padic [FiniteDimensional ℚ_[l] H] (b : LinearMap.BilinForm ℚ_[l] H) (hb : ∀ x, (∀ y, b x y = 0) → x = 0)
    (v : Ql l ⊗[ℚ_[l]] H) (h : ∀ y, LinearMap.BilinForm.baseChange (Ql l) b v y = 0) : v = 0 := by
  let e := Module.finBasis ℚ_[l] H
  have inj : Function.Injective b :=
    (injective_iff_map_eq_zero _).2 fun x hx => hb x fun y => by simp [hx]
  let Φ := LinearMap.linearEquivOfInjective b inj Subspace.dual_finrank_eq.symm
  let x := e.dualBasis.map Φ.symm
  have hx : ∀ i y, b (x i) y = e.repr y i := fun i y => by
    have h1 : Φ (x i) = e.dualBasis i := by simp [x]
    have h2 : b (x i) = e.dualBasis i := h1
    rw [h2, Module.Basis.dualBasis_apply]
  let X := Algebra.TensorProduct.basis (Ql l) x
  refine X.ext_elem fun i => ?_
  have h1 := h ((1 : Ql l) ⊗ₜ e i)
  rw [← X.sum_repr v, map_sum, LinearMap.sum_apply] at h1
  have h2 : ∀ k, LinearMap.BilinForm.baseChange (Ql l) b (X.repr v k • X k) ((1 : Ql l) ⊗ₜ e i) =
      if k = i then X.repr v k else 0 := fun k => by
    rw [map_smul, LinearMap.smul_apply, Algebra.TensorProduct.basis_apply, bilinForm_baseChange_tmul, hx, smul_eq_mul]
    by_cases c : k = i
    · simp [c]
    · simp [c, Finsupp.single_apply, Ne.symm c, Module.Basis.repr_self]
  simp only [h2, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
  simpa using h1

theorem bilinForm_baseChange_invariant_padic (b : LinearMap.BilinForm ℚ_[l] H) (T : H →ₗ[ℚ_[l]] H) (c : ℚ_[l]) (h : ∀ x y, c * b (T x) (T y) = b x y)
    (x y : Ql l ⊗[ℚ_[l]] H) : algebraMap ℚ_[l] (Ql l) c * LinearMap.BilinForm.baseChange (Ql l) b
      (T.baseChange (Ql l) x) (T.baseChange (Ql l) y) = LinearMap.BilinForm.baseChange (Ql l) b x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, mul_add, hx, hx']
  | tmul a x =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, mul_add, hy, hy']
    | tmul a' y =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, bilinForm_baseChange_tmul, bilinForm_baseChange_tmul, ← h x y, map_mul]
      ring
end lin

variable {M : ℕ} (hM : 1 ≤ M) (l : ℕ) [Fact l.Prime]
instance : CharZero DworkFamily.Kb := charZero_of_injective_ringHom kcH_injective

theorem spK : UnitarySimilitudeShimura.SP (M - 1) (iK hM ≫ ProjSpace.π DworkFamily.Kb M) := by
  have ht : DworkFamily.tt ^ (M + 1) - 1 ≠ 0 := fun e => by
    have e' : algebraMap (Polynomial Qb) DworkFamily.Kb (Polynomial.X ^ (M + 1) - 1) = 0 := by
      rw [map_sub, map_pow, map_one]; exact e
    have := PlaceValuationTrait.alg_inj (K := Qb) (e'.trans (map_zero _).symm)
    exact Polynomial.X_pow_sub_C_ne_zero (Nat.succ_pos M) (1 : Qb) (by simpa using this)
  have h1 := ((dworkFormJacobianCriterion_holds DworkFamily.Kb M hM).1 1 DworkFamily.tt).2 (Ne.isUnit (Nat.cast_ne_zero.2 (Nat.succ_ne_zero M))) isUnit_one
    (Ne.isUnit ht)
  obtain ⟨a, b⟩ := hypersurfaceSmoothProjective_holds DworkFamily.Kb M (M + 1) _ _ (iK hM) hM (Nat.succ_pos _) ((dworkFormJacobianCriterion_holds DworkFamily.Kb M hM).1 1 DworkFamily.tt).1 (hK hM) h1
  exact ⟨a, b⟩

abbrev cZ (σ : G) : ℤ_[l] := ((cyclotomicCharacter Qb l σ.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l])

theorem isIso_specMap_functionFieldAut (g : DworkFamily.GK) : IsIso (UnitarySimilitudeShimura.spectrumMap₂ (g.toRingHom)) := by
  have e1 : CommRingCat.ofHom g.toRingHom ≫ CommRingCat.ofHom g.symm.toRingHom = 𝟙 _ := by
    ext x; simp
  have e2 : CommRingCat.ofHom g.symm.toRingHom ≫ CommRingCat.ofHom g.toRingHom = 𝟙 _ := by
    ext x; simp
  have : IsIso (CommRingCat.ofHom g.toRingHom) := ⟨_, e1, e2⟩
  infer_instance

theorem pairing_galois_cyclotomic_scaling : ∃ B : LinearMap.BilinForm (Ql l) (V l (xK hM) (M - 1)), (∀ x, (∀ y, B x y = 0) → x = 0) ∧
    ∀ (g : DworkFamily.GK) (σ : G) (γ : xK hM ⟶ xK hM), DworkFamily.Over g σ → IsIso γ →
      γ ≫ iK hM ≫ ProjSpace.π DworkFamily.Kb M = iK hM ≫ ProjSpace.π DworkFamily.Kb M ≫ UnitarySimilitudeShimura.spectrumMap₂ g.toRingHom → ∀ x y,
      algebraMap ℚ_[l] (Ql l) ((cZ l σ : ℚ_[l]) ^ (M - 1)) * B (pb l γ (M - 1) x) (pb l γ (M - 1) y) = B x y := by
  obtain ⟨b, h1, h2⟩ := poincare_duality_galois_twist l DworkFamily.Kb (M - 1) (iK hM ≫ ProjSpace.π DworkFamily.Kb M) (spK hM) (allFin_K hM l)
    (i := M - 1) (j := M - 1) (by omega)
  refine ⟨LinearMap.BilinForm.baseChange (Ql l) b, bilinForm_baseChange_nondegenerate_padic l b h1, fun g σ γ ho hi hc x y => ?_⟩
  refine bilinForm_baseChange_invariant_padic l b ((W l).pull γ (M - 1)) _ (fun x y => ?_) x y
  have := isIso_specMap_functionFieldAut g
  refine h2 g γ (cZ l σ) (IsPullback.of_horiz_isIso ⟨hc⟩) (fun n ζ hζ => ?_) x y
  obtain ⟨ζ₀, e1, rfl⟩ := root_K (pow_pos (Fact.out : l.Prime).pos n) hζ
  rw [ho ζ₀, ← kcH_apply, ← kcH_apply, ← map_pow]
  exact congrArg kcH (cyclotomicCharacter.spec l σ.toRingEquiv ζ₀ e1)
end DworkFamily.G.DworkGenericSpecialisation
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory TensorProduct
noncomputable section
namespace DworkFamily.G.DworkGenericSpecialisation
attribute [local instance] MvPolynomial.gradedAlgebra
open DworkFibreRepresentation DworkPullbackFunctoriality DworkEigenspaceBasics
variable {M : ℕ} (hM : 1 ≤ M) {n u l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l}

theorem over_unique {g : DworkFamily.GK} {σ σ' : G} (h : DworkFamily.Over g σ) (h' : DworkFamily.Over g σ') : σ = σ' :=
  AlgEquiv.ext fun x => kcH_injective ((h x).symm.trans (h' x))

open Classical in
def lam (l : ℕ) [Fact l.Prime] (d : ℕ) (g : DworkFamily.GK) : (kl l)ˣ :=
  if h : ∃ σ, DworkFamily.Over g σ then (cy l h.choose)⁻¹ ^ d else 1
theorem lam_eq (d : ℕ) {g : DworkFamily.GK} {σ : G} (h : DworkFamily.Over g σ) : lam l d g = (cy l σ)⁻¹ ^ d := by
  have hx : ∃ σ, DworkFamily.Over g σ := ⟨σ, h⟩
  unfold lam
  rw [dif_pos hx, over_unique hx.choose_spec h]

theorem g0_data {g : DworkFamily.GK} (hg : DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g) : ∃ σ a z, GenericGroupElementData (M := M) n u g σ a z := by
  obtain ⟨σ, a, z, ho, ia, om, hz, ht⟩ := hg
  exact ⟨σ, a, z, ho, ia, om, hz, ht⟩

theorem GenericGroupElementData.in0 {g : DworkFamily.GK} {σ : G} {a : ZMod (M + 1)} {z : Qb} (h : GenericGroupElementData (M := M) n u g σ a z) :
    DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g := ⟨σ, a, z, h.ov, h.ia, h.om, h.zz, h.gt⟩

variable (hp : DworkFamily.Par (M + 1) n u) (hl : ¬ l ∣ M + 1) (h0 : T.FermatFibreRankVanishing l hM n u j)
include hp hl h0

theorem integralMonodromy_one : integralMonodromy hM l j n u 1 = 1 := by
  obtain ⟨b, hb⟩ := bsK hM hp hl h0
  unfold integralMonodromy
  rw [mat_eq hM hp hl h0 hb, genericFibre_aut_one, cohomology_pullback_id]
  exact (latticeMatrixMultiplicativity_holds l b b).2.1

theorem residualMonodromy_inv {g : DworkFamily.GK} (hg : DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g) (hg' : DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g⁻¹) :
    residualMonodromy hM l j n u g⁻¹ = (residualMonodromy hM l j n u g)⁻¹ := by
  have e := mul_O hM hp hl h0 hg hg'
  rw [mul_inv_cancel, integralMonodromy_one hM hp hl h0] at e
  refine eq_inv_of_mul_eq_one_right ?_
  change DworkFamily.rd _ * DworkFamily.rd _ = 1
  rw [DworkFamily.rd, DworkFamily.rd, ← map_mul, ← e, map_one]

theorem trace_residualMonodromy_pow_eq {g : DworkFamily.GK} (hg : DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g) (f : ℕ) (hf : l ^ f ≡ 1 [MOD M + 1]) :
    (residualMonodromy hM l j n u g).val.trace ^ (l ^ f) = (residualMonodromy hM l j n u g).val.trace := by
  obtain ⟨σ, a, z, D⟩ := g0_data hg
  obtain ⟨a', e, D'⟩ := g0_inv hp D
  obtain ⟨i1, i2⟩ := genericFibre_aut_inv hM hp D D'
  obtain ⟨b, hb⟩ := bsK hM hp hl h0
  have h7 := reducedTraceCyclotomic_holds eigenProjectorBasicFacts_holds symmetrisedLatticeFree_holds (symmetrisedLatticeAutTrace_holds eigenProjectorBasicFacts_holds symmetrisedLatticeFree_holds) latticeMatrixMultiplicativity_holds l
    (fun ξ => (W l).pull ((aK hM).h ξ) (M - 1)) (fun b => (W l).pull ((aK hM).p b) (M - 1)) j a a'
    ((W l).pull (aG hM g) (M - 1)) ((W l).pull (aG hM g⁻¹) (M - 1)) b f (symmetrySystem_genericFibre hM l hp hl (M - 1)) D.ia e
    (genericFibre_aut_normalises hM l D (M - 1)) (genericFibre_aut_normalises hM l D' (M - 1))
    (by
      have := (W_pull_comp (l := l) (aG hM g) (aG hM g⁻¹) (M - 1)).symm
      rw [i1, W_pull_id] at this
      exact this)
    (by
      have := (W_pull_comp (l := l) (aG hM g⁻¹) (aG hM g) (M - 1)).symm
      rw [i2, W_pull_id] at this
      exact this)
    (fun v hv => pullback_mem_lattice l _ _ v hv) (fun v hv => pullback_mem_lattice l _ _ v hv) hf
  have e1 : (residualMonodromy hM l j n u g).val = (mxB l b (pb l (aG hM g) (M - 1))).val.map (IsLocalRing.residue (Ol l)) := by
    unfold residualMonodromy integralMonodromy
    rw [mat_eq hM hp hl h0 hb]
    rfl
  rw [e1]
  exact h7

theorem residualMonodromy_trace_polarised (h : DworkFamily.GK) (σ : G) (a : ZMod (M + 1)) (ho : DworkFamily.Over h σ) (ia : DworkFamily.MemPowersMod (M + 1) n u a)
    (om : DworkFamily.ActsOnRootsOfUnityByPow (M + 1) σ (-a)) (hh : h DworkFamily.tt ^ (M + 1) = DworkFamily.tt ^ (M + 1)) :
    ∃ lam : DworkFamily.GK → (kl l)ˣ,
      (∀ g g', DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g' → lam (g * g') = lam g * lam g') ∧
      (∀ g, DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → lam (h * g * h⁻¹) = lam g) ∧
      (∀ (t0 : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ t0) g (σ' : G) (b : ZMod l), (t0 = 0 ∨ t0 ^ (M + 1) ≠ 1) → DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g →
        MoretBaillyTheory.DecOn p g Set.univ σ' → DworkFamily.ActsOnRootsOfUnityByPow l σ' b → (lam g : kl l) * ((b.val : ℕ) : kl l) ^ (M + 1 - 2) = 1) ∧
      ∀ g, DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → (residualMonodromy hM l j n u (h * g * h⁻¹)).val.trace =
        (lam g : kl l) * (residualMonodromy hM l j n u g)⁻¹.val.trace := by
  obtain ⟨i, hi, hai⟩ := id ia
  have haa : a * (u : ZMod (M + 1)) ^ (n - i) = 1 := by
    rw [hai, ← pow_add, Nat.add_sub_cancel' hi.le, ← hp.ord, pow_orderOf_eq_one]
  set a' := (u : ZMod (M + 1)) ^ (n - i)
  obtain ⟨y, hy⟩ : ∃ y : DworkFamily.Kb, h DworkFamily.tt = y * DworkFamily.tt := ⟨h DworkFamily.tt / DworkFamily.tt, (div_mul_cancel₀ _ tt_ne).symm⟩
  have hy1 : y ^ (M + 1) = 1 := by
    rw [hy, mul_pow] at hh
    exact mul_right_cancel₀ (pow_ne_zero _ tt_ne) (hh.trans (one_mul _).symm)
  obtain ⟨zh, hzh, rfl⟩ := root_K (Nat.succ_pos M) hy1
  have HE : GenericAutomorphismData (M := M) h σ (-a) zh := ⟨ho, om, hzh, hy⟩
  have hn1 : (-a) * (-a') = 1 := by rw [neg_mul_neg, haa]
  have HEi := HE.inv hn1
  obtain ⟨g1, g2⟩ := isIso_genericFibre_aut hM HE hn1
  obtain ⟨B, hB, hBi⟩ := pairing_galois_cyclotomic_scaling hM l
  have hsp : UnitarySimilitudeShimura.spectrumMap₂ ((1 : DworkFamily.GK).toRingHom) = 𝟙 _ := specMap_ringHom_id₃
  have hB1 : ∀ (γ : xK hM ⟶ xK hM), IsIso γ → γ ≫ iK hM ≫ ProjSpace.π DworkFamily.Kb M = iK hM ≫ ProjSpace.π DworkFamily.Kb M →
      ∀ x y, B (pb l γ (M - 1) x) (pb l γ (M - 1) y) = B x y := fun γ hi hc x y => by
    have := hBi 1 1 γ (fun _ => rfl) hi (by rw [hc, hsp]; simp) x y
    have c1 : cZ l 1 = 1 := by simp [cZ, show (1 : G).toRingEquiv = 1 from rfl]
    rw [c1] at this
    simpa using this
  have hBD : ∀ ξ ∈ DiagonalProductOneGroup M, ∀ x y, B (pb l ((aK hM).h ξ) (M - 1) x) (pb l ((aK hM).h ξ) (M - 1) y) = B x y :=
    fun ξ hξ x y => by
      have s := isSub_diagonal_action_ring (hK hM) kcH ξ hξ
      exact hB1 _ s.1 s.2.1 x y
  have hBP : ∀ b, DworkFamily.MemPowersMod (M + 1) n u b → ∀ x y, B (pb l ((aK hM).p b) (M - 1) x) (pb l ((aK hM).p b) (M - 1) y) = B x y :=
    fun b _ x y => by
      have s := isSub_perm_action_ring (hK hM) kcH b
      exact hB1 _ s.1 s.2.1 x y
  have cy1 : cy l 1 = 1 := by simp [cy, show (1 : G).toRingEquiv = 1 from rfl]
  refine ⟨lam l (M - 1), fun g g' hg hg' => ?_, fun g hg => ?_, fun t0 p g σ' b _ hg hd hb => ?_, fun g hg => ?_⟩
  · obtain ⟨s, a₁, z, D⟩ := g0_data hg
    obtain ⟨s', a₂, z', D'⟩ := g0_data hg'
    rw [lam_eq _ (D.e.mul D'.e).ov, lam_eq _ D.ov, lam_eq _ D'.ov, cyclotomic_mod_mul, mul_inv, mul_pow]
  · obtain ⟨s, t, z, D⟩ := g0_data hg
    have GG := (HE.mul D.e).mul HEi
    rw [lam_eq _ GG.ov, lam_eq _ D.ov, cyclotomic_mod_mul, cyclotomic_mod_mul]
    have e : cy l σ * cy l s * cy l σ⁻¹ = cy l s := by
      rw [mul_comm (cy l σ), mul_assoc, ← cyclotomic_mod_mul, mul_inv_cancel, cy1, mul_one]
    rw [e]
  · have ov : DworkFamily.Over g σ' := fun x => hd.2 x (Set.mem_univ x)
    rw [lam_eq _ ov, show M + 1 - 2 = M - 1 by omega, ← cyclotomic_mod_val l hb, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
      ← mul_pow, inv_mul_cancel, one_pow, Units.val_one]
  · obtain ⟨s, t, z, D⟩ := g0_data hg
    obtain ⟨t', ett, D'⟩ := g0_inv hp D
    obtain ⟨i1, i2⟩ := genericFibre_aut_inv hM hp D D'
    have GG := (HE.mul D.e).mul HEi
    have et : -a * t * -a' = t := by
      have : -a * t * -a' = t * (a * a') := by ring
      rw [this, haa, mul_one]
    rw [et] at GG
    have DD : GenericGroupElementData (M := M) n u (h * g * h⁻¹) _ t _ := ⟨GG.ov, D.ia, GG.om, GG.zz, GG.gt⟩
    have aGc : aG hM (h * g * h⁻¹) = aG hM h ≫ aG hM g ≫ aG hM h⁻¹ := by
      rw [genericFibre_aut_mul hM (HE.mul D.e).d HEi.d, genericFibre_aut_mul hM HE.d D, Category.assoc]
    have pbc : pb l (aG hM (h * g * h⁻¹)) (M - 1) =
        pb l (aG hM h) (M - 1) ∘ₗ pb l (aG hM g) (M - 1) ∘ₗ pb l (aG hM h⁻¹) (M - 1) := by
      rw [aGc, cohomology_pullback_comp, cohomology_pullback_comp]
    have hBG := hBi g s (aG hM g) D.ov ⟨aG hM g⁻¹, i1, i2⟩ (effP_genericFibre_aut_of_data hM D).1
    have L6 := symmetrisedLatticePolarisation_holds eigenProjectorBasicFacts_holds l j B a t t' (pb l (aG hM h) (M - 1)) (pb l (aG hM h⁻¹) (M - 1)) (pb l (aG hM g) (M - 1))
      (pb l (aG hM g⁻¹) (M - 1)) _ (symmetrySystem_genericFibre hM l hp hl (M - 1)) hB hBD hBP ia D.ia ett
      ⟨fun b _ => by rw [← cohomology_pullback_comp, ← cohomology_pullback_comp, genericFibre_aut_comm_perm hM HE.d], fun ξ hξ => by rw [← cohomology_pullback_comp, ← cohomology_pullback_comp, genericFibre_aut_comm_diagonal hM HE.d hξ]⟩
      (by rw [← cohomology_pullback_comp, g1]; exact cohomology_pullback_id l _ _) (by rw [← cohomology_pullback_comp, g2]; exact cohomology_pullback_id l _ _)
      (genericFibre_aut_normalises hM l D (M - 1)) (by rw [← cohomology_pullback_comp, i1]; exact cohomology_pullback_id l _ _) (by rw [← cohomology_pullback_comp, i2]; exact cohomology_pullback_id l _ _) hBG
    obtain ⟨-, a1, e1, -, t1⟩ := symmetrisedLattice_aut_trace_genericFibre hM l j hp hl DD (M - 1)
    obtain ⟨-, a2, e2, -, t2⟩ := symmetrisedLattice_aut_trace_genericFibre hM l j hp hl D' (M - 1)
    obtain rfl : a1 = t' := left_inv_eq_right_inv ((mul_comm _ _).trans e1) ett
    obtain rfl : t = a2 := left_inv_eq_right_inv ett e2
    obtain ⟨b, hb⟩ := bsK hM hp hl h0
    have T1 := t1 b
    have T2 := t2 b
    rw [pbc] at T1
    rw [← T1, ← T2] at L6
    rw [← pbc] at L6
    set A := (integralMonodromy hM l j n u (h * g * h⁻¹)).val with hA
    set C := (integralMonodromy hM l j n u g⁻¹).val with hC
    have eA : (mxB l b (pb l (aG hM (h * g * h⁻¹)) (M - 1))).val = A := by
      rw [hA]; unfold integralMonodromy; rw [mat_eq hM hp hl h0 hb]
    have eC : (mxB l b (pb l (aG hM g⁻¹) (M - 1))).val = C := by
      rw [hC]; unfold integralMonodromy; rw [mat_eq hM hp hl h0 hb]
    have L7 : algebraMap ℚ_[l] (Ql l) ((cZ l s : ℚ_[l]) ^ (M - 1)) * (A.map (algebraMap (Ol l) (Ql l))).trace =
        (C.map (algebraMap (Ol l) (Ql l))).trace := by
      rw [← eA, ← eC]
      exact L6
    have tA : (A.map (algebraMap (Ol l) (Ql l))).trace = ((A.trace : Ol l) : Ql l) :=
      (AddMonoidHom.map_trace (algebraMap (Ol l) (Ql l)).toAddMonoidHom A).symm
    have tC : (C.map (algebraMap (Ol l) (Ql l))).trace = ((C.trace : Ol l) : Ql l) :=
      (AddMonoidHom.map_trace (algebraMap (Ol l) (Ql l)).toAddMonoidHom C).symm
    rw [tA, tC] at L7
    have E : zO l (cZ l s) ^ (M - 1) * A.trace = C.trace := Subtype.ext (by
      rw [← L7]
      simp [coe_padicIntInclusion])
    have R := congrArg (IsLocalRing.residue (Ol l)) E
    rw [map_mul, map_pow] at R
    have rA : (residualMonodromy hM l j n u (h * g * h⁻¹)).val.trace = IsLocalRing.residue (Ol l) A.trace :=
      (AddMonoidHom.map_trace (IsLocalRing.residue (Ol l)).toAddMonoidHom A).symm
    have rC : (residualMonodromy hM l j n u g⁻¹).val.trace = IsLocalRing.residue (Ol l) C.trace :=
      (AddMonoidHom.map_trace (IsLocalRing.residue (Ol l)).toAddMonoidHom C).symm
    have hu : (((cy l s)⁻¹ ^ (M - 1) : (kl l)ˣ) : kl l) * ((cy l s : (kl l)ˣ) : kl l) ^ (M - 1) = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow, inv_mul_cancel, one_pow, Units.val_one]
    have hc : ((cy l s : (kl l)ˣ) : kl l) = IsLocalRing.residue (Ol l) (zO l (cZ l s)) := rfl
    rw [lam_eq _ D.ov, ← residualMonodromy_inv hM hp hl h0 hg (GenericGroupElementData.in0 D'), rC, ← R, ← hc, ← mul_assoc, hu, one_mul, rA]
end DworkFamily.G.DworkGenericSpecialisation
end
end
