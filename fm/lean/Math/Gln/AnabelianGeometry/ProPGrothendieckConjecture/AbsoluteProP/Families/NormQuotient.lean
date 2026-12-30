import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.FamilySteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.RootOfUnityCharacters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.PuncturedLine.FillingCusp

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup
variable {p : ℕ} [hp : Fact p.Prime] {E F : Type} [Group E] [TopologicalSpace E] [Group F] [TopologicalSpace F]

theorem exists_profinite_quotient_ker_eq₂ [Pf E] (N : Subgroup E) (hn : N.Normal) (c : IsClosed (N : Set E)) :
    ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : Pf F) (j : E →* F), Continuous j ∧ j.ker = N := by
  have : ProPGrothendieck.MeasureValuedCocycles.Pf E := {}
  obtain ⟨F, _, _, _, φ, -, k⟩ := ProPGrothendieck.CuspidalExtension.exists_profinite_quotient_ker_eq N hn c
  exact ⟨F, _, _, {}, φ.toMonoidHom, φ.continuous, k⟩

theorem mem_kn_iff_forall_character_eq_one {n : ℕ} {H : Subgroup E} (u : H) : u.1 ∈ CharacterKernelMod n H ↔ ∀ f : H →* Multiplicative (ZMod n), IsLocallyConstant f → f u = 1 := by
  refine ⟨?_, fun h => ⟨u, mem_iInf.2 fun f => h f.1 f.2, rfl⟩⟩
  rintro ⟨v, m, r⟩ f c
  obtain rfl : v = u := Subtype.ext r
  exact mem_iInf.1 m ⟨f, c⟩

theorem map_mem_characterKernelMod₂ {n : ℕ} {P : Subgroup E} {P' : Subgroup F} (r : E →* F) (c : Continuous r) (h : ∀ x ∈ P, r x ∈ P') : ∀ x ∈ CharacterKernelMod n P, r x ∈ CharacterKernelMod n P' := fun x m => by
  have m' := f3_le _ _ m
  let t : P →* P' := (r.comp P.subtype).codRestrict _ fun y => h y y.2
  exact (mem_kn_iff_forall_character_eq_one ⟨_, h x m'⟩).2 fun f cf => (mem_kn_iff_forall_character_eq_one ⟨x, m'⟩).1 m (f.comp t) (cf.comp_continuous (f := t) ((c.comp continuous_subtype_val).subtype_mk _))

theorem hom_eq_one_of_mem_proPResidual [Pf E] {A : Type} [Group A] {H : Subgroup E} (hH : IsClosed (H : Set E)) (f : H →* A) (c : IsLocallyConstant f) (e : ∀ x, f x ^ p = 1) (u : H) (h : u.1 ∈ ProPResidual₃ p H) : f u = 1 := by
  obtain ⟨v, m, r⟩ := h
  obtain rfl : v = u := Subtype.ext r
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have o : IsOpen (f.ker : Set H) := c.isOpen_fiber 1
  have := Subgroup.quotient_finite_of_isOpen _ o
  refine mem_sInf.1 m f.ker ⟨inferInstance, o, IsPGroup.iff_card.1 fun g => ⟨1, ?_⟩⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
  rw [pow_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, MonoidHom.mem_ker, map_pow, e]

theorem sup_characterKernelMod_eq_of_characters_trivial [Pf E] {Q S : Subgroup E} (hQ : IsClosed (Q : Set E)) (o : IsOpen ((CharacterKernelMod p Q).subgroupOf Q : Set Q)) (hS : S ≤ Q)
    (h : ∀ f : Q →* (Qb p)ˣ, IsLocallyConstant f → (∀ u, f u ^ p = 1) → (∀ u : Q, u.1 ∈ S → f u = 1) → ∀ u, f u = 1) : S ⊔ CharacterKernelMod p Q = Q := by
  refine le_antisymm (sup_le hS (f3_le _ _)) fun x hx => by_contra fun hn => ?_
  have : CompactSpace Q := isCompact_iff_compactSpace.mp hQ.isCompact
  let T := (S ⊔ CharacterKernelMod p Q).subgroupOf Q
  have k : ∀ u : Q, (∀ f : Q →* Multiplicative (ZMod p), f u = 1) → u ∈ T := fun u e => mem_sup_right ((mem_kn_iff_forall_character_eq_one u).2 fun f _ => e f)
  have oT : IsOpen (T : Set Q) := isOpen_mono (subgroupOf_mono _ le_sup_right) o
  have : T.Normal := ⟨fun n m g => by
    have := mul_mem (k (g * n * g⁻¹ * n⁻¹) fun f => by simp) m
    simpa using this⟩
  have := Subgroup.quotient_finite_of_isOpen _ oT
  let _ : CommGroup (Q ⧸ T) := { (inferInstance : Group (Q ⧸ T)) with
    mul_comm := fun a b => by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
      exact QuotientGroup.eq.2 (k _ fun f => by rw [map_mul, map_inv, map_mul, map_mul, mul_comm (f b), inv_mul_cancel]) }
  obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Q ⧸ T) (Qb p) (a := QuotientGroup.mk ⟨x, hx⟩) fun e => hn ((QuotientGroup.eq_one_iff (N := T) _).1 e)
  have z : ∀ u ∈ T, χ.comp (QuotientGroup.mk' T) u = 1 := fun u m => by
    rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).2 m, map_one]
  refine hχ (h (χ.comp (QuotientGroup.mk' T)) ?_ (fun u => ?_) (fun u m => z u (mem_sup_left m)) _)
  · have := QuotientGroup.discreteTopology oT
    exact (IsLocallyConstant.of_discrete χ).comp_continuous continuous_quot_mk
  · rw [← map_pow]
    refine z _ (k _ fun f => ?_)
    rw [map_pow]
    have := pow_card_eq_one' (x := f u)
    rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at this

section
variable {q : E →* G0 p} {b : E → (Qb p)ˣ}
theorem isCrossedMap_one (h : IsCrossedMap₂ q b) : b 1 = 1 := by simpa using h.2 1 1
theorem isCrossedMap_mul_of_mem_ker (h : IsCrossedMap₂ q b) {u : E} (m : u ∈ q.ker) (y) : b (u * y) = b u * b y := by rw [h.2, MonoidHom.mem_ker.1 m, one_smul]
theorem cr_apply_conj_of_mem_ker (h : IsCrossedMap₂ q b) {u : E} (m : u ∈ q.ker) (y) : b (y * u * y⁻¹) = q y • b u := by
  have := isCrossedMap_mul_of_mem_ker h ((MonoidHom.normal_ker q).conj_mem u m y) y
  rw [inv_mul_cancel_right, h.2, mul_comm] at this
  exact (mul_right_cancel this).symm
theorem crossedMap_eq_one_of_mem_proPResidual [Pf E] (h : IsCrossedMap₂ q b) (e : ∀ y, b y ^ p = 1) (c : IsClosed ((RootsOfUnityFixer p p).comap q : Set E)) {z : E} (m : z ∈ ProPResidual₃ p ((RootsOfUnityFixer p p).comap q)) : b z = 1 :=
  hom_eq_one_of_mem_proPResidual c (MonoidHom.mk' (fun y : (RootsOfUnityFixer p p).comap q => b y) fun x y => by rw [Subgroup.coe_mul, h.2, f3_mu x.2 (e _)]) (h.1.comp_continuous continuous_subtype_val) (fun _ => e _) ⟨z, map_subtype_le _ m⟩ m
end
variable {S : Type} [Fintype S] {κ : S → ℕ → E → (Qb p)ˣ}
theorem commutator_mem_characterKernelMod {q : E →* G0 p} (B : Ba q.ker κ) (h : ∀ a n, IsCrossedMap₂ q (κ a n) ∧ ∀ y, κ a n y ^ p ^ n = 1) : ∀ y ∈ (RootsOfUnityFixer p p).comap q, ∀ u ∈ q.ker, y * u * y⁻¹ * u⁻¹ ∈ CharacterKernelMod p q.ker := fun y hy u m => by
  have m' := (MonoidHom.normal_ker q).conj_mem u m y
  refine (mem_kn_iff_forall_character_eq_one (⟨_, m'⟩ * (⟨u, m⟩ : q.ker)⁻¹)).2 fun f c => ?_
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) p
  let i : Multiplicative (ZMod p) ≃* rootsOfUnity p (Qb p) := mulEquivOfCyclicCardEq (by rw [hζ.card_rootsOfUnity]; simp)
  obtain ⟨j, hj, -⟩ := (B 1).2 ((Subgroup.subtype _).comp (i.toMonoidHom.comp f)) (c.comp fun t => (i t).1) fun u => by rw [pow_one]; exact (i (f u)).2
  rw [map_mul, map_inv, mul_inv_eq_one]
  refine i.injective (Subtype.ext ((hj _).trans (Eq.trans ?_ (hj _).symm)))
  exact Finset.prod_congr rfl fun a _ => by rw [cr_apply_conj_of_mem_ker (h a 1).1 m, f3_mu hy (by simpa using (h a 1).2 u)]

open Classical in
theorem projective_map_and_exists_basis_transport [Pf E] [Pf F] {Q : Subgroup E} (hQ : IsClosed (Q : Set E)) (φ : E →* F) (c : Continuous φ) (k : ∀ u ∈ Q, φ u = 1 → u = 1) (P : ProjectiveWithCharacterBasis Q p) (B : Ba Q κ) :
    ProjectiveWithCharacterBasis (Q.map φ) p ∧ ∃ κ' : S → ℕ → F → (Qb p)ˣ, Ba (Q.map φ) κ' ∧ ∀ a n, ∀ u ∈ Q, κ' a n (φ u) = κ a n u := by
  have : CompactSpace Q := isCompact_iff_compactSpace.mp hQ.isCompact
  let j : Q ≃* Q.map φ := MulEquiv.ofBijective (φ.subgroupMap Q) ⟨(injective_iff_map_eq_one _).2 fun u e => Subtype.ext (k u u.2 (congrArg Subtype.val e)), φ.subgroupMap_surjective Q⟩
  have jc : Continuous j := (c.comp continuous_subtype_val).subtype_mk _
  have sc : Continuous j.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := j.toEquiv) jc
  have e : ∀ u, φ (j.symm u) = u := fun u => congrArg Subtype.val (j.apply_symm_apply u)
  constructor
  · intro N _ _ _ r o rc rr
    let r' : N →* Q.map φ := r.codRestrict _ fun n => rr.le ⟨n, rfl⟩
    obtain ⟨σ, cσ, hσ⟩ := P N (Q.subtype.comp (j.symm.toMonoidHom.comp r')) o (continuous_subtype_val.comp (sc.comp (rc.subtype_mk _))) (le_antisymm (by rintro _ ⟨n, rfl⟩; exact (j.symm _).2) fun u m => by
      obtain ⟨n, hn⟩ := rr.ge (j ⟨u, m⟩).2
      exact ⟨n, congrArg Subtype.val (j.symm_apply_eq.2 (Subtype.ext hn : r' n = _))⟩)
    exact ⟨σ.comp j.symm.toMonoidHom, cσ.comp sc, fun u => (e (r' _)).symm.trans ((congrArg φ (hσ (j.symm u))).trans (e u))⟩
  let κ' : S → ℕ → F → (Qb p)ˣ := fun a n y => if h : y ∈ Q.map φ then κ a n (j.symm ⟨y, h⟩) else 1
  have h1 : ∀ a n (u : Q.map φ), κ' a n u = κ a n (j.symm u) := fun a n u => dif_pos u.2
  have h2 : ∀ a n, ∀ u ∈ Q, κ' a n (φ u) = κ a n u := fun a n u m => (h1 a n (j ⟨u, m⟩)).trans (by rw [j.symm_apply_apply])
  refine ⟨κ', fun n => ⟨fun a => ⟨?_, ?_⟩, fun f cf ef => ?_⟩, h2⟩
  · simp only [h1]
    exact ((B n).1 a).1.comp_continuous sc
  · rintro _ ⟨u, m, rfl⟩
    obtain ⟨b1, b2, b3⟩ := ((B n).1 a).2 u m
    refine ⟨by rw [h2 _ _ _ m, b1], by rw [h2 _ _ _ m, h2 _ _ _ m, b2], ?_⟩
    rintro _ ⟨v, m', rfl⟩
    rw [← map_mul, h2 _ _ _ m, h2 _ _ _ m', h2 _ _ _ (mul_mem m m'), b3 v m']
  · refine (existsUnique_congr fun i => ?_).1 ((B n).2 (f.comp j.toMonoidHom) (cf.comp_continuous jc) fun u => ef _)
    simp only [h1]
    exact ⟨fun h u => by simpa using h (j.symm u), fun h u => by simpa using h (j u)⟩

theorem nm_div_eq_one_of_nm_eq {G D : Subgroup (G0 p)} (o : IsOpen (G : Set (G0 p))) {x y : Qb p} (hy : y ≠ 0) (e : nm G D x = nm G D y) : nm G D (x / y) = 1 := by
  have := Subgroup.quotient_finite_of_isOpen _ o
  have := Subgroup.finiteIndex_of_finite_quotient (H := G)
  have := Fintype.ofFinite (D ⧸ G.subgroupOf D)
  simp only [nm, finprod_eq_prod_of_fintype, map_div₀] at e ⊢
  rw [Finset.prod_div_distrib, e, div_self (Finset.prod_ne_zero_iff.2 fun c _ => (map_ne_zero _).2 hy)]
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
