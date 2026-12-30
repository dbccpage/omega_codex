import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.SymmetrisedLattice
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.ProjectiveHypersurfaces
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.JacobiAndGaussSums
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FibreGaloisScaling
open SymmetrisedCharLattice

theorem cg {R R' : Type} [CommRing R] [CommRing R'] {M : ℕ} {X X' : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)}
    {i' : X' ⟶ Proj (HomogeneousGrading₂ R' M)} {ψ ψ' : R' →+* R} {ξ ξ' : Fin (M + 1) → R} {p p' : Equiv.Perm (Fin (M + 1))}
    {α : X ⟶ X'} (h : ActsByPermSubstitution i i' ψ ξ p α) (e1 : ψ = ψ') (e2 : ∀ k, ξ k = ξ' k) (e3 : p = p') :
    ActsByPermSubstitution i i' ψ' ξ' p' α := by
  obtain rfl := e1
  obtain rfl := e3
  obtain rfl : ξ = ξ' := funext e2
  exact h

theorem eff_rw {R R' : Type} [CommRing R] [CommRing R'] {M : ℕ} {X X' : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)}
    {i' : X' ⟶ Proj (HomogeneousGrading₂ R' M)} {ψ : R' →+* R} {ξ : Fin (M + 1) → R} {α β : X ⟶ X'} (h : α = β)
    (E : Eff i i' ψ ξ β) : Eff i i' ψ ξ α := h ▸ E

section pb
variable (l : ℕ) [Fact l.Prime] (r : ℕ)
theorem pullback_comp_of_comm_sq {X Y Z W : Scheme.{0}} {a : X ⟶ Y} {b : Y ⟶ W} {c : X ⟶ Z} {d : Z ⟶ W} (h : a ≫ b = c ≫ d) :
    pb l a r ∘ₗ pb l b r = pb l c r ∘ₗ pb l d r := by
  rw [← (pullback_lattice_statement_allRanks l).2.1, ← (pullback_lattice_statement_allRanks l).2.1, h]
end pb

variable {M : ℕ}

abbrev up (w : Qb) : Fin (M + 1) → Qb := Function.update (fun _ => 1) 0 w

theorem up_zero (w : Qb) : up (M := M) w 0 = w := Function.update_self _ _ _
theorem up_ne (w : Qb) {k : Fin (M + 1)} (h : k ≠ 0) : up (M := M) w k = 1 := Function.update_of_ne h _ _
theorem prod_up (w : Qb) : ∏ k, up (M := M) w k = w := by
  rw [Finset.prod_update_of_mem (Finset.mem_univ 0)]
  simp
theorem up_pow {w : Qb} (h : w ^ (M + 1) = 1) (k : Fin (M + 1)) : up (M := M) w k ^ (M + 1) = 1 := by
  by_cases e : k = 0
  · rw [e, up_zero, h]
  · rw [up_ne _ e, one_pow]
theorem mulPerm_eq_zero_iff₂ (b : ZMod (M + 1)) (k : Fin (M + 1)) : pm M b k = 0 ↔ k = 0 := by
  constructor
  · intro e
    apply (pm M b).injective
    rw [e, mulPerm_zero₃]
  · intro e
    rw [e, mulPerm_zero₃]
theorem up_mulPerm₂ (w : Qb) (b : ZMod (M + 1)) (k : Fin (M + 1)) : up (M := M) w (pm M b k) = up w k := by
  by_cases e : k = 0
  · rw [e, mulPerm_zero₃]
  · rw [up_ne _ e, up_ne _ fun h => e ((mulPerm_eq_zero_iff₂ b k).1 h)]

variable (hM : 1 ≤ M) (n u : ℕ)

instance iq_mono (c τ : Qb) : Mono (iq hM n u c τ) := (dworkFibreBaseChangeDataAllRanks hM n u c τ).mono

theorem actsByPermSubstitution_substitution {c τ : Qb} (ξ : Fin (M + 1) → Qb) (p : Equiv.Perm (Fin (M + 1))) (h0 : p 0 = 0)
    (hx : ∀ k, ξ k ^ (M + 1) = 1) (ht : τ * ∏ k, ξ k = τ) :
    ActsByPermSubstitution (iq hM n u c τ) (iq hM n u c τ) (RingHom.id Qb) ξ p (sm (iq hM n u c τ) ξ p) :=
  (isSub_iff.1 (isSub_substitution_dworkForm (iqH hM n u c τ) ξ p h0 hx ht)).2

theorem h_e {c τ : Qb} {ξ : Fin (M + 1) → Qb} (hξ : ξ ∈ DiagonalRootsProdOne M) :
    ActsByPermSubstitution (iq hM n u c τ) (iq hM n u c τ) (RingHom.id Qb) ξ 1 ((fA hM n u c τ).h ξ) :=
  actsByPermSubstitution_substitution hM n u ξ 1 rfl hξ.1 (by rw [hξ.2, mul_one])

theorem p_e {c τ : Qb} (b : ZMod (M + 1)) :
    ActsByPermSubstitution (iq hM n u c τ) (iq hM n u c τ) (RingHom.id Qb) (fun _ => 1) (pm M b) ((fA hM n u c τ).p b) :=
  actsByPermSubstitution_substitution hM n u _ _ (mulPerm_zero₃ b) (fun _ => one_pow _) (by simp)

theorem d_e {c τ z : Qb} (hz : z ^ (M + 1) = 1) (ht : τ * z = τ) :
    ActsByPermSubstitution (iq hM n u c τ) (iq hM n u c τ) (RingHom.id Qb) (up z) 1 ((fA hM n u c τ).d z) :=
  actsByPermSubstitution_substitution hM n u (up z) 1 rfl (up_pow hz) (by rw [prod_up, ht])

theorem gm_e {c τ : Qb} {g : G} (hg : g ∈ Gal (k0 (M := M) n u c τ)) :
    ActsByPermSubstitution (iq hM n u c τ) (iq hM n u c τ) (g : Qb →+* Qb) (fun _ => 1) 1 (gm hM n u c τ g) := by
  have hk := fix_k0 (M := M) n u c τ hg
  refine ActsByPermSubstitution.of_eff ?_
  refine (dworkFibreBaseChangeDataAllRanks hM n u c τ).lift _ _ _ _ ?_ ?_
  · have e := (dworkFibreBaseChangeDataAllRanks hM n u c τ).snd
    refine (FermatCohomologyPairing.galMap_snd hk).trans ?_
    rw [← Category.assoc]
    exact congrArg (· ≫ _) e.symm
  · have e := (dworkFibreBaseChangeDataAllRanks hM n u c τ).fst
    rw [hk]
    have e2 : gm hM n u c τ g ≫ pullback.fst _ _ = pullback.fst _ _ := FermatCohomologyPairing.galMap_fst hk
    exact eff_rw e2 e

theorem gm_mul {c τ : Qb} {g g' : G} (hg : g ∈ Gal (k0 (M := M) n u c τ)) (hg' : g' ∈ Gal (k0 (M := M) n u c τ)) :
    gm hM n u c τ (g * g') = gm hM n u c τ g ≫ gm hM n u c τ g' :=
  ActsByPermSubstitution.uniq (gm_e hM n u (mul_mem hg hg'))
    (cg (ActsByPermSubstitution.comp (gm_e hM n u hg) (gm_e hM n u hg')) (RingHom.ext fun _ => rfl) (fun k => by simp) (by simp))

theorem gm_one {c τ : Qb} : gm hM n u c τ 1 = 𝟙 _ :=
  ActsByPermSubstitution.uniq (gm_e hM n u (one_mem _)) (cg ActsByPermSubstitution.id' (RingHom.ext fun _ => rfl) (fun _ => rfl) rfl)

theorem gm_p {c τ : Qb} {g : G} (hg : g ∈ Gal (k0 (M := M) n u c τ)) (b : ZMod (M + 1)) :
    gm hM n u c τ g ≫ (fA hM n u c τ).p b = (fA hM n u c τ).p b ≫ gm hM n u c τ g :=
  ActsByPermSubstitution.uniq (ActsByPermSubstitution.comp (gm_e hM n u hg) (p_e hM n u b))
    (cg (ActsByPermSubstitution.comp (p_e hM n u b) (gm_e hM n u hg)) (RingHom.ext fun _ => rfl) (fun k => by simp) (by simp))

theorem gm_h {c τ : Qb} {g : G} (hg : g ∈ Gal (k0 (M := M) n u c τ)) {ξ ξ' : Fin (M + 1) → Qb} (hξ : ξ ∈ DiagonalRootsProdOne M)
    (hξ' : ξ' ∈ DiagonalRootsProdOne M) (hx : ∀ k, g (ξ k) = ξ' k) :
    gm hM n u c τ g ≫ (fA hM n u c τ).h ξ = (fA hM n u c τ).h ξ' ≫ gm hM n u c τ g :=
  ActsByPermSubstitution.uniq (ActsByPermSubstitution.comp (gm_e hM n u hg) (h_e hM n u hξ))
    (cg (ActsByPermSubstitution.comp (h_e hM n u hξ') (gm_e hM n u hg)) (RingHom.ext fun _ => rfl)
      (fun k => by simpa using (hx k).symm) (by simp))

theorem pow_mem_Hg {ξ : Fin (M + 1) → Qb} (hξ : ξ ∈ DiagonalRootsProdOne M) (s : ℕ) : (fun k => ξ k ^ s) ∈ DiagonalRootsProdOne M :=
  ⟨fun k => by rw [← pow_mul, mul_comm, pow_mul, hξ.1 k, one_pow], by rw [Finset.prod_pow, hξ.2, one_pow]⟩

theorem gm_nrm (l : ℕ) [Fact l.Prime] {c τ : Qb} {g : G} (hg : g ∈ Gal (k0 (M := M) n u c τ)) {s : ZMod (M + 1)}
    (hs : DworkFamily.ActsOnRootsOfUnityByPow (M + 1) g s) (r : ℕ) :
    Nrm l n u (fun ξ => pb l ((fA hM n u c τ).h ξ) r) (fun b => pb l ((fA hM n u c τ).p b) r) s
      (pb l (gm hM n u c τ g) r) :=
  ⟨fun b _ => pullback_comp_of_comm_sq l r (gm_p hM n u hg b),
    fun ξ hξ => pullback_comp_of_comm_sq l r (gm_h hM n u hg hξ (pow_mem_Hg hξ _) fun k => hs _ (hξ.1 k))⟩

theorem d_p {c τ z : Qb} (hz : z ^ (M + 1) = 1) (ht : τ * z = τ) (b : ZMod (M + 1)) :
    (fA hM n u c τ).d z ≫ (fA hM n u c τ).p b = (fA hM n u c τ).p b ≫ (fA hM n u c τ).d z :=
  ActsByPermSubstitution.uniq (ActsByPermSubstitution.comp (d_e hM n u hz ht) (p_e hM n u b))
    (cg (ActsByPermSubstitution.comp (p_e hM n u b) (d_e hM n u hz ht)) (RingHom.ext fun _ => rfl)
      (fun k => by simp only [RingHom.id_apply, mul_one, one_mul, up_mulPerm₂]) (by simp))

theorem d_h {c τ z : Qb} (hz : z ^ (M + 1) = 1) (ht : τ * z = τ) {ξ : Fin (M + 1) → Qb} (hξ : ξ ∈ DiagonalRootsProdOne M) :
    (fA hM n u c τ).d z ≫ (fA hM n u c τ).h ξ = (fA hM n u c τ).h ξ ≫ (fA hM n u c τ).d z :=
  ActsByPermSubstitution.uniq (ActsByPermSubstitution.comp (d_e hM n u hz ht) (h_e hM n u hξ))
    (cg (ActsByPermSubstitution.comp (h_e hM n u hξ) (d_e hM n u hz ht)) (RingHom.ext fun _ => rfl)
      (fun k => by simp only [Equiv.Perm.one_apply, RingHom.id_apply, mul_comm]) rfl)

theorem d_one {c τ : Qb} : (fA hM n u c τ).d 1 = 𝟙 _ :=
  ActsByPermSubstitution.uniq (d_e hM n u (one_pow _) (mul_one _))
    (cg ActsByPermSubstitution.id' rfl (fun k => by
      by_cases e : k = 0
      · rw [e, up_zero]
      · rw [up_ne _ e]) rfl)

theorem up_mul (z z' : Qb) (k : Fin (M + 1)) : up (M := M) z k * up z' k = up (z * z') k := by
  by_cases e : k = 0
  · simp only [e, up_zero]
  · simp only [up_ne _ e, mul_one]

theorem d_mul {c τ z z' : Qb} (hz : z ^ (M + 1) = 1) (hz' : z' ^ (M + 1) = 1) (ht : τ * z = τ) (ht' : τ * z' = τ) :
    (fA hM n u c τ).d (z * z') = (fA hM n u c τ).d z ≫ (fA hM n u c τ).d z' :=
  ActsByPermSubstitution.uniq (d_e hM n u (by rw [mul_pow, hz, hz', one_mul]) (by rw [← mul_assoc, ht, ht']))
    (cg (ActsByPermSubstitution.comp (d_e hM n u hz ht) (d_e hM n u hz' ht')) (RingHom.ext fun _ => rfl)
      (fun k => by simp only [Equiv.Perm.one_apply, RingHom.id_apply, up_mul]) rfl)

theorem g_up (g : G) (z : Qb) (k : Fin (M + 1)) : g (up (M := M) z k) = up (g z) k := by
  by_cases e : k = 0
  · simp only [e, up_zero]
  · simp only [up_ne _ e, map_one]

theorem gm_d {c τ z : Qb} {g : G} (hg : g ∈ Gal (k0 (M := M) n u c τ)) (hz : z ^ (M + 1) = 1) (ht : τ * z = τ)
    (ht' : τ * g z = τ) :
    gm hM n u c τ g ≫ (fA hM n u c τ).d z = (fA hM n u c τ).d (g z) ≫ gm hM n u c τ g :=
  ActsByPermSubstitution.uniq (ActsByPermSubstitution.comp (gm_e hM n u hg) (d_e hM n u hz ht))
    (cg (ActsByPermSubstitution.comp (d_e hM n u (by rw [← map_pow, hz, map_one]) ht') (gm_e hM n u hg)) (RingHom.ext fun _ => rfl)
      (fun k => by simpa using (g_up g z k).symm) (by simp))

end FibreGaloisScaling
open SymmetrisedCharLattice FibreGaloisScaling

theorem fibre_galoisAction_statement_allRanks : T.FibreGaloisActionProperties := fun l _ {M} hM n u c τ _ =>
  ⟨fun _ hg => gm_e hM n u hg, fun _ hg _ hg' => gm_mul hM n u hg hg', gm_one hM n u,
    fun _ hg _ hs r => gm_nrm hM n u l hg hs r⟩

theorem zq : T.FibreScalingProperties := fun l _ {M} hM n u c _ r => by
  have : Fact (1 < M + 1) := ⟨by omega⟩
  have t0 : ∀ z : Qb, (0 : Qb) * z = 0 := zero_mul
  refine ⟨fun z hz => ⟨fun b _ => pullback_comp_of_comm_sq l r (d_p hM n u hz (t0 z) b), fun ξ hξ => ?_⟩, ?_,
    fun z z' hz hz' => ?_, fun g hg z hz => pullback_comp_of_comm_sq l r (gm_d hM n u hg hz (t0 z) (t0 _))⟩
  · rw [show (fun k => ξ k ^ (1 : ZMod (M + 1)).val) = ξ by funext k; rw [ZMod.val_one, pow_one]]
    exact pullback_comp_of_comm_sq l r (d_h hM n u hz (t0 z) hξ)
  · rw [d_one]
    exact (pullback_lattice_statement_allRanks l).1 _ r
  · rw [d_mul hM n u hz hz' (t0 z) (t0 z')]
    exact (pullback_lattice_statement_allRanks l).2.1 _ _ r
end DworkFamily.DworkGeometryAllRanks
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FibreGaloisScaling
open SymmetrisedCharLattice
variable {M : ℕ}

theorem ev_sc {B : Type} [CommRing B] (φ : Qb →+* B) {c τ c' τ' w : Qb} (hc : c' * w ^ (M + 1) = c)
    (ht : τ' * w = τ) (a : Fin (M + 1) → B) :
    eval₂Hom φ (fun k => φ (up w k) * a k) (dwF M c' τ') = eval₂Hom φ a (dwF M c τ) := by
  rw [CohomologyLatticePullback.eval_dworkForm_eq, CohomologyLatticePullback.eval_dworkForm_eq]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    by_cases e : k = 0
    · subst e
      simp only [if_true, up_zero]
      rw [← hc, mul_pow, ← map_pow, map_mul]
      ring
    · simp only [if_neg e, up_ne _ e, map_one, one_mul]
  · rw [Finset.prod_mul_distrib, ← map_prod, prod_up, ← ht]
    simp only [map_mul]
    ring

theorem up_ne0 {w : Qb} (hw : w ≠ 0) (k : Fin (M + 1)) : up (M := M) w k ≠ 0 := by
  by_cases e : k = 0
  · rw [e, up_zero]; exact hw
  · rw [up_ne _ e]; exact one_ne_zero

theorem up_inv {w : Qb} (hw : w ≠ 0) (k : Fin (M + 1)) : up (M := M) w⁻¹ k * up w k = 1 := by
  rw [up_mul, inv_mul_cancel₀ hw]
  by_cases e : k = 0
  · rw [e, up_zero]
  · rw [up_ne _ e]

variable (hM : 1 ≤ M) (n u : ℕ)

theorem sc_ex {c τ c' τ' w : Qb} (hw : w ≠ 0) (hc : c' * w ^ (M + 1) = c) (ht : τ' * w = τ) :
    ∃ α : geometricDworkFibreAllRanks hM n u c τ ⟶ geometricDworkFibreAllRanks hM n u c' τ', ActsByPermSubstitution (iq hM n u c τ) (iq hM n u c' τ') (RingHom.id Qb) (up w) 1 α := by
  obtain ⟨α, h1, h2⟩ := DworkGenericFibre.smap (i := iq hM n u c' τ') (i' := iq hM n u c τ) (RingHom.id Qb)
    (iqH hM n u c' τ') (iqH hM n u c τ) (fun k => Units.mk0 (up w k) (up_ne0 hw k)) 1 (fun B _ φ a h => by
      rw [RingHom.comp_id]
      show eval₂Hom φ (fun k => φ (up w k) * a k) _ = 0
      rw [ev_sc φ hc ht, h])
  exact ⟨α, h1, h2⟩

end FibreGaloisScaling
open SymmetrisedCharLattice FibreGaloisScaling

theorem dworkFibreScalingIso_holds₂ : T.FibreScalingIsomorphism := fun {M} hM n u c τ lam _ hc hl => by
  obtain ⟨e, he⟩ := sc_ex hM n u (c := c) (τ := τ) (c' := c * lam ^ (M + 1)) (τ' := τ * lam) (w := lam⁻¹)
    (inv_ne_zero hl) (by rw [inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hl), mul_one])
    (mul_inv_cancel_right₀ hl τ)
  obtain ⟨e', he'⟩ := sc_ex hM n u (c := c * lam ^ (M + 1)) (τ := τ * lam) (c' := c) (τ' := τ) (w := lam) hl rfl rfl
  have i1 : e ≫ e' = 𝟙 _ := ActsByPermSubstitution.uniq (cg (ActsByPermSubstitution.comp he he') (RingHom.ext fun _ => rfl) (fun k => up_inv hl k)
    (mul_one _)) ActsByPermSubstitution.id'
  have i2 : e' ≫ e = 𝟙 _ := ActsByPermSubstitution.uniq (cg (ActsByPermSubstitution.comp he' he) (RingHom.ext fun _ => rfl) (fun k => by
    show up lam k * up lam⁻¹ k = 1
    rw [mul_comm]; exact up_inv hl k) (mul_one _)) ActsByPermSubstitution.id'
  refine ⟨e, ⟨e', i1, i2⟩, fun ξ hξ => ?_, fun b _ => ?_, fun g hg hg' hl' => ?_, fun h0 z hz => ?_,
    fun h0 g hg hg' => ?_⟩
  · exact ActsByPermSubstitution.uniq (ActsByPermSubstitution.comp he (h_e hM n u hξ))
      (cg (ActsByPermSubstitution.comp (h_e hM n u hξ) he) (RingHom.ext fun _ => rfl)
        (fun k => by simp only [Equiv.Perm.one_apply, RingHom.id_apply, mul_comm]) rfl)
  · exact ActsByPermSubstitution.uniq (ActsByPermSubstitution.comp he (p_e hM n u b))
      (cg (ActsByPermSubstitution.comp (p_e hM n u b) he) (RingHom.ext fun _ => rfl)
        (fun k => by simp only [Equiv.Perm.one_apply, RingHom.id_apply, mul_one, one_mul, up_mulPerm₂]) (by simp))
  · refine ActsByPermSubstitution.uniq (ActsByPermSubstitution.comp (gm_e hM n u hg) he)
      (cg (ActsByPermSubstitution.comp he (gm_e hM n u hg')) (RingHom.ext fun _ => rfl) (fun k => ?_) rfl)
    have := g_up (M := M) g lam⁻¹ k
    rw [map_inv₀, hl'] at this
    simp only [Equiv.Perm.one_apply, RingHom.id_apply, map_one, mul_one, one_mul]
    exact this.symm
  · have t1 : τ * z = τ := by rw [h0, zero_mul]
    have t2 : τ * lam * z = τ * lam := by rw [h0, zero_mul, zero_mul]
    exact ActsByPermSubstitution.uniq (ActsByPermSubstitution.comp he (d_e hM n u hz t2))
      (cg (ActsByPermSubstitution.comp (d_e hM n u hz t1) he) (RingHom.ext fun _ => rfl)
        (fun k => by simp only [Equiv.Perm.one_apply, RingHom.id_apply, mul_comm]) rfl)
  · have h1 : g c = c := mem_Gal.1 hg c (c_mem (M := M) n u c τ)
    have h2 : g (c * lam ^ (M + 1)) = c * lam ^ (M + 1) :=
      mem_Gal.1 hg' _ (c_mem (M := M) n u (c * lam ^ (M + 1)) (τ * lam))
    rw [map_mul, h1, map_pow] at h2
    have h3 : g lam ^ (M + 1) = lam ^ (M + 1) := mul_left_cancel₀ hc h2
    have gl : g lam ≠ 0 := fun e0 => hl ((map_eq_zero g).1 e0)
    have hw : (lam / g lam) ^ (M + 1) = 1 := by
      rw [div_pow, h3, div_self (pow_ne_zero _ hl)]
    have t2 : τ * lam * (lam / g lam) = τ * lam := by rw [h0, zero_mul, zero_mul]
    refine ActsByPermSubstitution.uniq (ActsByPermSubstitution.comp (gm_e hM n u hg) he)
      (cg (ActsByPermSubstitution.comp he (ActsByPermSubstitution.comp (d_e hM n u hw t2) (gm_e hM n u hg'))) (RingHom.ext fun _ => rfl)
        (fun k => ?_) (by simp))
    have e1 := g_up (M := M) g lam⁻¹ k
    simp only [mul_one, Equiv.Perm.one_apply, RingHom.id_apply, map_one, one_mul]
    show up lam⁻¹ k * up (lam / g lam) k = g (up lam⁻¹ k)
    rw [e1, up_mul, map_inv₀]
    have : lam⁻¹ * (lam / g lam) = (g lam)⁻¹ := by field_simp
    rw [this]
end DworkFamily.DworkGeometryAllRanks
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
namespace FibreTracePointCount
open SymmetrisedCharLattice EigenProjectorAlgebra CyclotomicTraceField

variable {M : ℕ} {P : Ideal Zb}

def et (M : ℕ) (ξ : Fin (M + 1) → Qb) (k : Fin (M + 1)) : Zb :=
  if h : (ξ k)⁻¹ ^ (M + 1) = 1 then (lift_root (Nat.succ_pos M) h).choose else 0

theorem et_spec {ξ : Fin (M + 1) → Qb} (h : ξ ∈ DiagonalRootsProdOne M) (k : Fin (M + 1)) :
    ((et M ξ k : Zb) : Qb) = (ξ k)⁻¹ ∧ et M ξ k ^ (M + 1) = 1 := by
  have hz : (ξ k)⁻¹ ^ (M + 1) = 1 := by rw [inv_pow, h.1 k, inv_one]
  unfold et
  rw [dif_pos hz]
  exact (lift_root (Nat.succ_pos M) hz).choose_spec

def inverseRootReductionAllRanks (P : Ideal Zb) (ξ : Fin (M + 1) → Qb) : Fin (M + 1) → Zb ⧸ P :=
  fun k => Ideal.Quotient.mk P (et M ξ k)

def Hbu (M : ℕ) (P : Ideal Zb) : Set (Fin (M + 1) → Zb ⧸ P) := {ξ | (∀ k, ξ k ^ (M + 1) = 1) ∧ ∏ k, ξ k = 1}

theorem eq_one_of_coe_eq_one₂ {w : Zb} (h : (w : Qb) = 1) : w = 1 :=
  NumberField.RingOfIntegers.ext (by simpa using h)

theorem prim_res [P.IsMaximal] (hN : ((M + 1 : ℕ) : Zb) ∉ P) :
    ∃ w : Zb, w ^ (M + 1) = 1 ∧ IsPrimitiveRoot (Ideal.Quotient.mk P w) (M + 1) := by
  obtain ⟨ζ, hζ⟩ := prim M
  obtain ⟨w, rfl, hw⟩ := lift_root (Nat.succ_pos M) hζ.pow_eq_one
  refine ⟨w, hw, ⟨by rw [← map_pow, hw, map_one], fun a ha => ?_⟩⟩
  have h1 : (w ^ a) ^ (M + 1) = 1 := by rw [pow_right_comm, hw, one_pow]
  have h2 : w ^ a - 1 ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, ha, map_one, sub_self]
  have h3 := root_eq_one hN h1 h2
  refine hζ.dvd_of_pow_eq_one a ?_
  have := congrArg (fun x : Zb => (x : Qb)) h3
  simpa using this

theorem reduction_mem_of_mem_diagonalGroup [P.IsMaximal] {ξ : Fin (M + 1) → Qb} (h : ξ ∈ DiagonalRootsProdOne M) : inverseRootReductionAllRanks P ξ ∈ Hbu M P := by
  refine ⟨fun k => ?_, ?_⟩
  · change Ideal.Quotient.mk P (et M ξ k) ^ (M + 1) = 1
    rw [← map_pow, (et_spec h k).2, map_one]
  · change ∏ k, Ideal.Quotient.mk P (et M ξ k) = 1
    rw [← map_prod]
    have : ∏ k, et M ξ k = 1 := by
      apply eq_one_of_coe_eq_one₂
      have e : ((∏ k, et M ξ k : Zb) : Qb) = ∏ k, ((et M ξ k : Zb) : Qb) := by
        change algebraMap Zb Qb _ = ∏ k, algebraMap Zb Qb _
        rw [map_prod]
      rw [e, Finset.prod_congr rfl fun k _ => (et_spec h k).1, Finset.prod_inv_distrib, h.2, inv_one]
    rw [this, map_one]

theorem reduction_injOn_diagonalGroup [P.IsMaximal] (hN : ((M + 1 : ℕ) : Zb) ∉ P) : Set.InjOn (inverseRootReductionAllRanks (M := M) P) (DiagonalRootsProdOne M) := by
  intro ξ h ξ' h' e
  funext k
  have e1 : et M ξ k - et M ξ' k ∈ P := Ideal.Quotient.eq.1 (congrFun e k)
  have e2 := root_inj (Nat.succ_pos M) hN (et_spec h k).2 (et_spec h' k).2 e1
  have e3 := (et_spec h k).1
  rw [e2, (et_spec h' k).1] at e3
  exact (inv_injective e3).symm

theorem reduction_surjOn_diagonalGroup [P.IsMaximal] (hN : ((M + 1 : ℕ) : Zb) ∉ P) : Set.SurjOn (inverseRootReductionAllRanks (M := M) P) (DiagonalRootsProdOne M) (Hbu M P) := by
  intro y hy
  obtain ⟨w, hw, hp⟩ := prim_res (M := M) (P := P) hN
  have hi : ∀ k, ∃ i, Ideal.Quotient.mk P (w ^ i) = y k := fun k => by
    obtain ⟨i, -, e⟩ := hp.eq_pow_of_pow_eq_one (hy.1 k)
    exact ⟨i, by rw [map_pow, e]⟩
  choose i hi using hi
  have hz : ∀ k, (w ^ i k) ^ (M + 1) = 1 := fun k => by rw [pow_right_comm, hw, one_pow]
  have hpr : ∏ k, w ^ i k = 1 := by
    refine root_eq_one hN ?_ ?_
    · rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun k _ => hz k
    · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_prod, map_one,
        Finset.prod_congr rfl fun k _ => hi k, hy.2, sub_self]
  have hc : ∀ a : Zb, (a : Qb) ^ (M + 1) = 1 ↔ a ^ (M + 1) = 1 := fun a => by
    constructor
    · intro e
      refine NumberField.RingOfIntegers.ext ?_
      change algebraMap Zb Qb _ = algebraMap Zb Qb _
      rw [map_pow, map_one]; exact e
    · intro e
      have := congrArg (algebraMap Zb Qb) e
      rwa [map_pow, map_one] at this
  have hm : (fun k => (((w ^ i k : Zb) : Qb))⁻¹) ∈ DiagonalRootsProdOne M := by
    refine ⟨fun k => ?_, ?_⟩
    · rw [inv_pow, (hc _).2 (hz k), inv_one]
    · rw [Finset.prod_inv_distrib]
      have e : ∏ k, ((w ^ i k : Zb) : Qb) = ((∏ k, w ^ i k : Zb) : Qb) := by
        change ∏ k, algebraMap Zb Qb _ = algebraMap Zb Qb _
        rw [map_prod]
      rw [e, hpr]; simp
  refine ⟨_, hm, ?_⟩
  funext k
  have e1 := (et_spec hm k).1
  have e2 : et M (fun k => (((w ^ i k : Zb) : Qb))⁻¹) k = w ^ i k := by
    refine NumberField.RingOfIntegers.ext ?_
    rw [e1, inv_inv]
  change Ideal.Quotient.mk P (et M _ k) = y k
  rw [e2, hi k]

theorem reduction_bijOn_diagonalGroup [P.IsMaximal] (hN : ((M + 1 : ℕ) : Zb) ∉ P) : Set.BijOn (inverseRootReductionAllRanks (M := M) P) (DiagonalRootsProdOne M) (Hbu M P) :=
  ⟨fun _ h => reduction_mem_of_mem_diagonalGroup h, reduction_injOn_diagonalGroup hN, reduction_surjOn_diagonalGroup hN⟩

theorem teichmuller_reduction_eq_inv₂ [P.IsMaximal] (hN : ((M + 1 : ℕ) : Zb) ∉ P) {ξ : Fin (M + 1) → Qb} (h : ξ ∈ DiagonalRootsProdOne M)
    (k : Fin (M + 1)) : DworkFamily.tch (M + 1) P (inverseRootReductionAllRanks P ξ k) = (ξ k)⁻¹ := by
  have hx : ∃ z : Zb, z ^ (M + 1) = 1 ∧ Ideal.Quotient.mk P z = inverseRootReductionAllRanks P ξ k := ⟨_, (et_spec h k).2, rfl⟩
  unfold DworkFamily.tch
  rw [dif_pos hx]
  have e := root_inj (Nat.succ_pos M) hN hx.choose_spec.1 (et_spec h k).2
    (Ideal.Quotient.eq.1 hx.choose_spec.2)
  rw [e, (et_spec h k).1]

variable (l : ℕ) [Fact l.Prime]

theorem cnt_eq [P.IsMaximal] (hN : ((M + 1 : ℕ) : Zb) ∉ P) (j : Qb →+* Ql l) (n u : ℕ) (cb τb : Zb ⧸ P) (Q : ℕ) :
    j (DworkFamily.cnt (M + 1) n u P cb τb Q) = ((Nat.card (DiagonalRootsProdOne M) : Ql l) * ((Q : Ql l) - 1))⁻¹ *
      ∑ ξ ∈ DiagonalGroupFinset M, diagonalCharValue l j (DworkFamily.labelNat (M + 1) n u) ξ *
        (Nat.card {x : Fin (M + 1) → Zb ⧸ P // x ≠ 0 ∧ DworkFamily.dw (M + 1) cb τb x = 0 ∧
          ∀ i, x i ^ Q = Ideal.Quotient.mk P (et M ξ i) * x i} : Ql l) := by
  have hb := reduction_bijOn_diagonalGroup (M := M) hN
  have e1 : Nat.card (Hbu M P) = Nat.card (DiagonalRootsProdOne M) := (Nat.card_congr (hb.equiv _)).symm
  have e2 : ∀ F : (Fin (M + 1) → Zb ⧸ P) → Qb, (∑ᶠ (y) (_ : y ∈ Hbu M P), F y) = ∑ ξ ∈ DiagonalGroupFinset M, F (inverseRootReductionAllRanks P ξ) := by
    intro F
    rw [← finsum_mem_eq_of_bijOn (f := fun ξ => F (inverseRootReductionAllRanks P ξ)) (inverseRootReductionAllRanks P) hb (fun _ _ => rfl),
      finsum_mem_eq_finite_toFinset_sum _ (diagonalGroup_finite M)]
    rfl
  change j (((Nat.card (Hbu M P) : Qb) * ((Q : Qb) - 1))⁻¹ * ∑ᶠ (y) (_ : y ∈ Hbu M P), _) = _
  rw [e1, e2, map_mul, map_inv₀, map_mul, map_sub, map_natCast, map_natCast, map_one, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun ξ hξ => ?_
  have h := mem_HF.1 hξ
  rw [map_mul, map_natCast, map_inv₀, map_prod, ← Finset.prod_inv_distrib, diagonalCharValue]
  congr 1
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [teichmuller_reduction_eq_inv₂ hN h, map_pow, map_inv₀, inv_pow, inv_inv]

end FibreTracePointCount
end DworkFamily.DworkGeometryAllRanks
end
end
