import Gln.ArtinConjecture.AllFields.RigidSpaces.Stalk
namespace ArtinAllFields.CyclicPatchedModules.LocalRingTheory
open Ideal IsLocalRing ArtinSoluble Function
variable {p : ℕ} {A B C Γ T G : Type} [CommRing A] [CommRing B] [CommRing C] [CommGroup Γ] [CommGroup T] [CommGroup G]
  {δ : Γ →* B} {δ₀ : T →* A} {ι : A →+* B} {i : T →* Γ}

abbrev AugmentationIdeal₃ {X : Type} (χ : X → B) : Ideal B := span (Set.range fun g => χ g - 1)
theorem sub_one_mem_augmentationIdeal {X : Type} (χ : X → B) (g) : χ g - 1 ∈ AugmentationIdeal₃ χ := subset_span ⟨g, rfl⟩
theorem AI_le_iff_sub_one_mem {X : Type} {χ : X → B} {I} : AugmentationIdeal₃ χ ≤ I ↔ ∀ g, χ g - 1 ∈ I := span_le.trans Set.range_subset_iff

theorem patch_quot (h : IsPatch p δ) {X : Type} (j : X → Γ) {c : Γ →* G} (su : Surjective c) (cj : ∀ a, c (j a) = 1)
    {δ' : G →* B ⧸ AugmentationIdeal₃ fun a => δ (j a)} (e : ∀ g, δ' (c g) = Ideal.Quotient.mk _ (δ g)) : IsPatch p δ' := by
  intro R S _ _ π h1 h2 h3 a b k
  have := h R S π h1 h2 h3 (a.comp (MonoidAlgebra.mapDomainRingHom ℤ c)) (b.comp (Ideal.Quotient.mk _))
  simp [RelPerf.group_ext, su.forall, e] at this k ⊢
  obtain ⟨g, ⟨g1, g2⟩, un⟩ := this k
  exact ⟨Ideal.Quotient.lift _ g (show AugmentationIdeal₃ _ ≤ RingHom.ker g from AI_le_iff_sub_one_mem.2 (by simp [g1, cj, ← MonoidAlgebra.one_def])),
    ⟨g1, Quotient.ringHom_ext g2⟩, fun g' h => Quotient.ringHom_ext (un _ ⟨h.1, h.2 ▸ rfl⟩)⟩

theorem flat_retract {f : A →+* B} (s : B →+* C) (r : C →+* B) (e : ∀ b, r (s b) = b) (h : (s.comp f).Flat) : f.Flat := by
  algebraize [f, s.comp f]
  exact Module.Flat.of_retract (AlgHom.toLinearMap (R := A) ⟨s, fun _ => rfl⟩) (AlgHom.toLinearMap ⟨r, fun _ => e _⟩) (LinearMap.ext e)

open MonoidAlgebra in
theorem flat_of_graded {f : C →+* B} (fl : f.Flat) (χ : G →* B) (τ : B →+* MonoidAlgebra B G) (h1 : ∀ b, lift B B G 1 (τ b) = b)
    (h2 : ∀ c, τ (f c) = single 1 (f c)) (h3 : ∀ g, τ (χ g) = single g (χ g)) {φ : MonoidAlgebra C G →+* B}
    (hφ : ∀ g c, φ (single g c) = f c * χ g) : φ.Flat := by
  obtain ⟨w, hw⟩ : ∃ w : MonoidAlgebra B G →+* MonoidAlgebra B G, ∀ g b, w (single g b) = single g (b * χ g⁻¹) :=
    ⟨(lift B _ G ((algebraMap B (MonoidAlgebra B G)).toMonoidHom.comp (χ.comp invMonoidHom) * of B G)).toRingHom, by simp⟩
  refine flat_retract (w.comp τ) (lift B B G χ).toRingHom (fun b => .trans ?_ (h1 b)) ?_
  · rw [RingHom.comp_apply]
    induction τ b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y a b => simp only [_root_.map_add, a, b]
    | single g b => simp [hw, mul_assoc, ← χ.map_mul, -map_mul]
  · have : (w.comp τ).comp φ = mapRingHom G f := ringHom_ext (by simp [hφ, h2, hw]) fun g => by
      rw [RingHom.comp_apply, hφ, f.map_one, one_mul, RingHom.comp_apply, h3, hw, ← χ.map_mul, mul_inv_cancel]; simp
    rw [this]
    let _ := f.toAlgebra
    let _ := MonoidAlgebra.algebraMonoidAlgebra (R := C) (S := B) (M := G)
    have := MonoidAlgebra.isScalarTower_monoidAlgebra (R := C) (S := C) (T := B) (M := G)
    exact RingHom.Flat.isStableUnderBaseChange C B (MonoidAlgebra C G) (MonoidAlgebra B G) fl

open MonoidAlgebra in
theorem dvd_of_graded {n : ℕ} [NeZero n] {d : B} {z : MonoidAlgebra B (Multiplicative (ZMod n))} (h : single (.ofAdd 1) d * z = z) :
    ∑ k ∈ Finset.range n, d ^ k ∣ lift B B _ 1 z := by
  have H (k : ℕ) : single (.ofAdd 1) d ^ k * z = z := by
    induction k with
    | zero => rw [pow_zero, one_mul]
    | succ k ih => rw [pow_succ, mul_assoc, h, ih]
  refine ⟨z.coeff 1, ?_⟩
  rw [lift_apply, Finsupp.sum_fintype _ _ (by simp), Finset.sum_mul]
  refine Finset.sum_nbij' (fun g => g.toAdd.val) (fun k => .ofAdd (k : ZMod n)) (by simp [ZMod.val_lt]) (by simp) (by simp)
    (fun k hk => ZMod.val_cast_of_lt (by simpa using hk)) fun g _ => ?_
  conv_lhs => rw [← H g.toAdd.val]
  simp [← ofAdd_nsmul]

variable [Fact p.Prime]

open Polynomial in
theorem geom_eq (h : (p : B) = 0) (d : B) (k : ℕ) : ∑ i ∈ Finset.range (p ^ k), d ^ i = (d - 1) ^ (p ^ k - 1) := by
  have : ∑ i ∈ Finset.range (p ^ k), (X : (ZMod p)[X]) ^ i = (X - 1) ^ (p ^ k - 1) := mul_right_cancel₀ (X_sub_C_ne_zero 1) (by
    rw [C_1, geom_sum_mul, pow_sub_one_mul (NeZero.ne _), sub_pow_char_pow, one_pow])
  have := congrArg (eval₂RingHom (ZMod.castHom (ringChar.dvd h) B) d) this
  rw [map_sum, map_pow] at this
  simpa using this

variable [TopologicalSpace Γ] [IsFiniteZpModule p Γ]
open Iwasawa

theorem flat_push [TopologicalSpace T] [IsFiniteZpModule p T] [IsNoetherianRing A] [PComplete p A] (i : T →ₜ* Γ) (r : Γ →* T) (h : ∀ t, r (i t) = t) :
    (push A i).toRingHom.Flat := by
  have c := IsFiniteZpModule.continuous (p := p) r
  have := IsFiniteZpModule.subgroup r.ker (isClosed_singleton.preimage c)
  obtain ⟨e, he⟩ := IsFiniteZpModule.exists_split ⟨r, c⟩ i h r.ker fun _ => .rfl
  let e₁ : T × r.ker ≃ₜ* Γ := .trans ⟨.prodComm, continuous_swap, continuous_swap⟩ e.symm
  let e' := (prodEquiv A T r.ker).symm.trans (pushEquiv A e₁)
  have : (push A i).toRingHom = e'.toAlgHom.toRingHom.comp (algebraMap _ _) := RingHom.ext fun a => by
    change push A _ a = pushEquiv A e₁ ((prodEquiv A T r.ker).symm (algebraMap _ _ a))
    rw [← prodEquiv_push_inl, AlgEquiv.symm_apply_apply, pushEquiv_apply, push_push]
    exact congrArg (push A · a) (ContinuousMonoidHom.ext fun t => ((he (1, t)).trans (one_mul _)).symm)
  rw [this]
  exact (RingHom.flat_algebraMap_iff.2 inferInstance).comp (.of_bijective e'.bijective)

variable [IsLocalRing B] [IsNoetherianRing B]

variable (p δ δ₀ ι i) in
structure Tower : Prop where
  up : IsPatch p δ
  down : IsPatch p δ₀
  comm : ∀ t, ι (δ₀ t) = δ (i t)
  p_mem : (p : B) ∈ maximalIdeal B

namespace Tower
variable (h : Tower p δ δ₀ ι i)
include h

theorem flat_cm [TopologicalSpace T] [IsFiniteZpModule p T] [IsNoetherianRing A] [FFinite p A] [FFinite p B] (r : Γ →* T) (ri : ∀ t, r (i t) = t) :
    ι.Flat ∧ IsCM B := by
  have : CharP (IsLocalRing.ResidueField B) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((residue_eq_zero_iff _).2 h.p_mem)
  obtain ⟨K, _, _, _, x, l⟩ : ∃ (K : Type) (_ : Field K) (_ : CharP K p) (_ : PerfectRing K p) (x : B →+* K), IsLocalHom x :=
    ⟨AlgebraicClosure (IsLocalRing.ResidueField B), inferInstance, inferInstance, inferInstance, (algebraMap _ _).comp (residue B), inferInstance⟩
  obtain ⟨f, s, f1, f2⟩ := h.up.exists_isStalk x
  obtain ⟨g, t, g1, g2⟩ := h.down.exists_isStalk (x.comp ι)
  have := Stalk.wittVector_isCompleteNoetherianLocal p K
  have := s.cnl
  have : PComplete p (WittVector p K) := .of_mem (maximalIdeal _) (WittVector.irreducible p).1
  have : IsCM (WittVector p K) := ArtinAllFields.RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ _
  have c := Stalk.cover s.etale s.surj (by convert l; exact RingHom.ext f1)
  let i' : T →ₜ* Γ := ⟨i, IsFiniteZpModule.continuous (p := p) i⟩
  have e : f.comp ι = (push _ i').toRingHom.comp g := by
    refine h.down.ext (maximalIdeal _) (le_radical (PComplete.mem_maximalIdeal p _)) (fun t => ?_) fun a u => ?_
    · simp only [RingHom.comp_apply, h.comm, f2, g2]
      simp; rfl
    · refine ((u.map (aug _ Γ)).map WittVector.constantCoeff).ne_zero ?_
      rw [map_sub, map_sub, sub_eq_zero]
      exact (f1 _).trans ((g1 a).symm.trans (congrArg _ (aug_push i' _).symm))
  exact ⟨c.flat_of_comp (e ▸ t.flat.comp (flat_push (p := p) i' r ri)), c.isCohenMacaulay_iff_of_cover.1 (IsCM.iwasawa (p := p) Γ)⟩

variable [PComplete p B]

theorem graded [Finite G] (pg : IsPGroup p G) (c : Γ →* G) (ci : ∀ t, c (i t) = 1) : ∃ τ : B →+* MonoidAlgebra B G,
    (∀ b, MonoidAlgebra.lift B B G 1 (τ b) = b) ∧ (∀ a, τ (ι a) = .single 1 (ι a)) ∧ ∀ g, τ (δ g) = .single (c g) (δ g) := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have := IsFiniteZpModule.of_isPGroup pg
  obtain ⟨c', hc⟩ : ∃ c' : Γ →ₜ* G, ∀ g, c' g = c g := ⟨⟨c, IsFiniteZpModule.continuous (p := p) c⟩, fun _ => rfl⟩
  obtain ⟨τ, ⟨t1, t2⟩, -⟩ := h.up.taylor (.id B)
  let e := toGroupRing B (MonoidHom.id G) (isOpen_discrete _)
  have eo (g) : e (of B g) = .single g 1 := toGroupRing_of ..
  have k : ∀ a, push B c' (τ (ι a)) = algebraMap B _ (ι a) := RingHom.congr_fun <|
    h.down.ext (x := (push B c').toRingHom.comp (τ.comp ι)) (y := (algebraMap B _).comp ι) (maximalIdeal _)
      (le_radical (PComplete.mem_maximalIdeal p _)) (by simp [h.comm, t1, hc, ci]) fun a u => (u.map (aug B G)).ne_zero (by simp [aug_push, t2])
  refine ⟨(e.comp (push B c')).toRingHom.comp τ, fun b => ?_, by simp [k], by simp [t1, hc, eo]⟩
  let l := MonoidAlgebra.lift B (Iwasawa B G) G (of B)
  have e1 : e.comp l = .id _ _ := (MonoidAlgebra.lift B _ G).symm.injective (MonoidHom.ext (by simp [l, eo]))
  have e2 : MonoidAlgebra.lift B B G 1 = (aug B G).comp l := (MonoidAlgebra.lift B _ G).symm.injective (MonoidHom.ext (by simp [l]))
  have e3 (z) : l (e z) = z := toGroupRing_bijective.1 (AlgHom.congr_fun e1 _)
  simp [e2, e3, aug_push, t2]

variable {X : Type} {j : X → Γ} {𝔠 : Ideal A} {I : Ideal B} (hI : I = 𝔠.map ι ⊔ AugmentationIdeal₃ fun a => δ (j a))
include hI

theorem graded_quot [Finite G] (pg : IsPGroup p G) (c : Γ →* G) (ci : ∀ t, c (i t) = 1) (cj : ∀ a, c (j a) = 1) :
    ∃ τ : B ⧸ I →+* MonoidAlgebra (B ⧸ I) G, (∀ b, MonoidAlgebra.lift _ _ G 1 (τ b) = b) ∧
      (∀ a, τ (Ideal.Quotient.mk I (ι a)) = .single 1 (Ideal.Quotient.mk I (ι a))) ∧
      ∀ g, τ (Ideal.Quotient.mk I (δ g)) = .single (c g) (Ideal.Quotient.mk I (δ g)) := by
  obtain ⟨τ, h1, h2, h3⟩ := h.graded pg c ci
  have le : I ≤ RingHom.ker ((MonoidAlgebra.mapRingHom G (Ideal.Quotient.mk I)).comp τ) := by
    refine hI.le.trans (sup_le (map_le_of_le_comap fun a ha => ?_) (AI_le_iff_sub_one_mem.2 fun a => ?_))
    · simp [h2, Quotient.eq_zero_iff_mem.2 (hI.ge (mem_sup_left (mem_map_of_mem ι ha)))]
    · simp [h3, Ideal.Quotient.eq.2 (hI.ge (mem_sup_right (sub_one_mem_augmentationIdeal _ a))), cj, ← MonoidAlgebra.one_def]
  refine ⟨Ideal.Quotient.lift I _ fun _ h => RingHom.mem_ker.1 (le h), Ideal.Quotient.mk_surjective.forall.2 fun b => ?_, by simp [h2], by simp [h3]⟩
  conv_rhs => rw [← h1 b]
  rw [Ideal.Quotient.lift_mk, RingHom.comp_apply]
  induction τ b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y a b => simp only [map_add, a, b]
  | single g b => simp

theorem ann (hp : (p : B) ∈ I) {k : ℕ} (c : Γ →* Multiplicative (ZMod (p ^ k))) (ci : ∀ t, c (i t) = 1) (cj : ∀ a, c (j a) = 1)
    {g : Γ} (cg : c g = .ofAdd 1) {z : B} (hz : (δ g - 1) * z ∈ I) : Ideal.Quotient.mk I (δ g - 1) ^ (p ^ k - 1) ∣ Ideal.Quotient.mk I z := by
  obtain ⟨τ, h1, -, h3⟩ := h.graded_quot hI (.of_card (n := k) (by simp)) c ci cj
  rw [map_sub, map_one, ← geom_eq (by simpa using Quotient.eq_zero_iff_mem.2 hp), ← h1 (Ideal.Quotient.mk I z)]
  refine dvd_of_graded ?_
  rw [sub_one_mul, ← Ideal.Quotient.eq] at hz
  rw [← cg, ← h3, ← map_mul, ← map_mul, hz]

end Tower
end ArtinAllFields.CyclicPatchedModules.LocalRingTheory
