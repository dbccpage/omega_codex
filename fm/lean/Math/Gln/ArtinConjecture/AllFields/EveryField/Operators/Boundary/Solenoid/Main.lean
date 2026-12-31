import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.Solenoid.ParabolicLattices
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.Solenoid.UniversalUnit
noncomputable section
open scoped Classical
open Function Set Filter Topology
namespace ArtinAllFields.EF.Op.Bd.Sol
open Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.Bd.Sol
open Kron (IsTest IsDist kuhn)
open ArtinSoluble.Z.K (map_cob cob_congr cob_sub cob_map cob_zero cob_apply)
open scoped Pointwise Matrix
variable {p n n' : ℕ} [hp : Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) (b : Bool)

include X in
theorem adic_vec : ∃ e : (Fin n × Fin n' → Af K) →+ Fin (2 * (deg K * (n * n'))) → ℚ_[p], IsAdic p e := by
  have fin {T : Set (Pl K)} (h : ∑ᶠ v ∈ T, locDeg p v = deg K) : (T ∩ support (locDeg p)).Finite :=
    by_contra fun i => Fintype.card_ne_zero (h.symm.trans (finsum_mem_eq_zero_of_infinite i))
  obtain ⟨e, h, -⟩ := exists_adic (p := p) (g := 2 * (deg K * (n * n'))) (fun _ : Fin n × Fin n' => X.P ∪ X.Pᶜ) ⊤
    (by simp [show idem (univ : Set (Pl K)) = 1 by simpa using idem_add_compl (univ : Set (Pl K))])
    (by rw [finsum_mem_union' disjoint_compl_right (fin X.sum_locDeg.1) (fin X.sum_locDeg.2), X.sum_locDeg.1, X.sum_locDeg.2]; simp; ring)
  let E : (Fin n × Fin n' → Af K) ≃ₜ+ (⊤ : Submodule (Af K) (Fin n × Fin n' → Af K)) := ⟨Submodule.topEquiv.symm.toAddEquiv, continuous_id.subtype_mk _, continuous_subtype_val⟩
  have := h.group; have := h.countable
  exact ⟨e.comp E.toAddMonoidHom, NonarchimedeanAddGroup.nonarchimedean_of_emb E.symm.toAddMonoidHom E.symm.toHomeomorph.isOpenEmbedding, inferInstance, inferInstance,
    E.toHomeomorph.secondCountableTopology, E.symm.toHomeomorph.isHomeomorph.comp (h.homeo.comp E.toHomeomorph.isHomeomorph),
    h.quot.comp E.toHomeomorph.isOpenQuotientMap, fun L x => h.tame (L.comap E.symm.toAddMonoidHom E.symm.continuous) (E x)⟩

def uni (w : Fin n × Fin n' → K) : (toLevi (n := n) (n' := n') (K := K) b).ker := ⟨mk b w 1, toLevi_mk b w 1⟩

theorem val_uni (w : Fin n × Fin n' → K) : (uni b w).1.1 = rad b w := by simp [uni, mk]

theorem uni_bij : Bijective (uni (n := n) (n' := n') (K := K) b) := by
  refine ⟨fun w w' e => rad_injective b (by rw [← val_uni, e, val_uni]), fun ⟨γ, h⟩ => ?_⟩
  obtain ⟨w, m, rfl⟩ := exists_mk γ
  obtain rfl : m = 1 := (toLevi_mk b w m).symm.trans h
  exact ⟨w, rfl⟩

theorem uni_sum (l : List (Fin n × Fin n' → K)) : (l.map (uni b)).prod = uni b l.sum := by
  induction l <;> refine Subtype.ext (Subtype.ext ?_) <;>
    simp only [List.map_nil, List.prod_nil, List.sum_nil, List.map_cons, List.prod_cons, List.sum_cons, Subgroup.coe_mul, Subgroup.coe_one, val_uni, rad_add, rad_zero, *]

theorem onRad_uni (w : Fin n × Fin n' → K) (x) : onRad b (uni b w).1 x = algebraMap K _ ∘ w + x := by simp [uni, onRad_mk]

variable [NeZero n] [NeZero n'] (t : Fin (2 * (deg K * (n * n'))) → Fin n × Fin n' → K) (V : AddSubgroup (Fin n × Fin n' → Af K)) (hV : IsTest .univ (V : Set (Fin n × Fin n' → Af K)))
  (ht : ∀ i, algebraMap K (Af K) ∘ t i ∈ V)
include hV ht

theorem isRad : Rad p (toLevi b) (onLevi X) (onRad b) (uni b ∘ t) V := by
  have B := uni_bij (n := n) (n' := n') (K := K) b
  have mul (w x : Fin n × Fin n' → K) : uni b w * uni b x = uni b (w + x) := by simpa using uni_sum b [w, x]
  refine ⟨fun m => ⟨_, toLevi_mk b 0 m⟩, (isLabelling_levi_congruence_cosets X).cont, continuous_onRad b, B.2.forall₂.2 fun w x => by rw [mul, mul, add_comm w],
    B.2.forall.2 fun w => funext (by simp [onRad_uni]), ⟨(Bijective.of_comp_iff _ B).1 ?_, B.2.forall₂.2 fun w x => funext (by simp [mul, onRad_uni]),
      .of_comp (g := uni b) (by simpa only [comp_def, onRad_uni, add_zero] using dense_vec (n := n) (n' := n') (K := K))⟩, adic_vec X, by simp [NeZero.ne n, NeZero.ne n'], hV, fun j => ?_,
    loc_compact_Haus_tot_disc_of_zero_dim⟩
  · convert B.comp (MulAction.bijective₀ (α := Fin n × Fin n' → K) (show (p : K) ≠ 0 from mod_cast hp.1.ne_zero)) using 1
    exact funext fun w => by simpa [Nat.cast_smul_eq_nsmul] using uni_sum b (.replicate p w)
  · simp only [comp_apply, onRad_uni]; exact leftAddCoset_mem_leftAddCoset V (ht j)

theorem main {f : LeviFamily n n' K} (hf : IsLFund X f) : ∃ u : ℤ_[p]ˣ, ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R], IsNilpotent (p : R) →
    ∀ τ : List (GeneralLinearOver K (n + n')) → LA n n' K → Set (Fin n × Fin n' → Af K) → R, (∀ s m, IsDist .univ (τ s m)) →
      (∀ s U, IsTest .univ U → IsLocallyConstant (τ s · U)) → (∀ s m U, IsTest .univ U → cob (τ · m U) s = 0) →
      (∀ γ ∈ par (endSub n n' K b), ∀ s m U, IsTest .univ U →
        τ (s.map (γ * ·)) ((split b γ).2.map X.emb X.emb * m) ((fun w => (split b (rat γ * rad b w)).1) '' U) = τ s m U) →
      (∀ m, kuhn (τ · m V) (fun I => rad b (∑ i ∈ I, t i)) = 1) → ∀ x : GA K (n + n'),
      let Φ := (leviFib n n' K).sys (fun γ (h : LA n n' K → R) a => h ((X.emb γ.1, X.emb γ.2)⁻¹ * a)) (SchwartzSpan R _)
      ∃ y, (parFib n n' K b).cls (fun a => (parFib n n' K b).keep (X.fund (n + n') (n + n') a))
          (fun z : _ × LA n n' K => (cell X b z.1 z.2 * x) • (cong p K (n + n') : Set (GA K (n + n'))))
          (cup (2 * (deg K * (n * n'))) (fun s => Φ.of (s.map (leviFlagPair b))) fun s h m => integ (τ (s.map Vx.g) m) fun w => h (w, m)) (fun _ => (1 : R)) =
        algebraMap _ R u.val • (leviFib n n' K).cls f (fun m : LA n n' K => (m.1 • (cong p K n : Set (GA K n)), m.2 • (cong p K n' : Set (GA K n')))) Φ.of 1 + d y := by
  have (N : ℕ) : SecondCountableTopology (GA K N) := by
    have := (adic_vec (n := 1) (n' := 1) X).choose_spec.countable
    have : Unique (Fin 1 × Fin 1) := .mk' _
    have := (Homeomorph.funUnique (Fin 1 × Fin 1) (Af K)).symm.secondCountableTopology
    have : SecondCountableTopology (Mat K N N) := inferInstanceAs (SecondCountableTopology (Fin N → Fin N → Af K))
    have : SecondCountableTopology (Mat K N N)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
    exact Units.isEmbedding_embedProduct.secondCountableTopology
  have fund := isFund_par (n := n) (n' := n') X b
  rw [show dimX K (n + n') = dimX K n + dimX K n' + 2 * (deg K * (n * n')) by simp only [dimX, deg]; ring] at fund
  obtain ⟨u, h⟩ := free (isRad X b t V hV ht) (retr_leviFx b) fund hf (isLabelling_levi_congruence_cosets X)
    (fun m m' => ⟨.mulRight (m⁻¹ * m'), mul_inv_cancel_left _ _, fun _ _ => mul_assoc _ _ _⟩) (.plain 1)
  refine ⟨u, fun R _ _ nil τ di sm cl eq per x => ?_⟩
  have := h R nil (fun s => τ (s.map Vx.g)) _ ⟨fun _ => di _, fun _ => sm _, fun s m U u => by rw [← cl (s.map Vx.g) m U u, cob_map],
    fun γ s m U u => by rw [← eq γ γ.2 (s.map Vx.g) m U u]; simp only [List.map_map]; rfl⟩ (fun m => ?_) (lab_parabolic X b x)
  · exact this
  rw [← per m, torus, Kron.kuhn_map (f := Vx.g) (c := (τ · m V))]
  refine congrArg _ (funext fun T => ?_)
  rw [← List.map_map, uni_sum, Finset.sum_map_toList, ← val_uni]; exact mul_one _

end ArtinAllFields.EF.Op.Bd.Sol
