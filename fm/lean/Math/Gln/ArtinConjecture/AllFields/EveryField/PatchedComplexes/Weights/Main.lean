import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Weights.KoszulEigenvalues
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Weights.PatchedComplexSupport
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.UniversalComplex
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.WeightEigenvalues
open CategoryTheory IsLocalRing _root_.ArtinAllFields.Cx HomotopyMultiplicities ArtinSoluble.CA
variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {A Λ U L L' κ : Type} [CommRing A] [CommRing Λ] [CommRing U] [IsCNL U]
  [Algebra ℤ_[p] U] [Field L] [Field L'] {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] {𝒜 : ℕ → Set (Pos D.K)} (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤)
  {y : Datum N (StageRingProduct R) S} {x : StageRingProduct R →+* A} {σ : κ → F.Prime × ℕ} {k : ℤ}

open ArtinSoluble Filter in
theorem exists_lim (res : ∀ a : U, ∃ c : Fin p, a - c.1 ∈ maximalIdeal U) : ∃ x : StageRingProduct (TruncatedStageRing U) →+* U, FactorsThroughGerm x ∧ x.comp (algebraMap U _) = .id U := by
  have s (U : Type) [CommRing U] [IsCNL U] (res : ∀ a : U, ∃ c : Fin p, a - c.1 ∈ maximalIdeal U) :
      (∀ a : UltraRing U, ∃ c : Fin p, a - c.1 ∈ maximalIdeal _) ∧ Function.Bijective (algebraMap U (UltraRing U)) := by
    have k (a : UltraRing U) : ∃ c : Fin p, a - c.1 ∈ maximalIdeal _ := by
      obtain ⟨a, rfl⟩ := UltraRing.mk_surjective a
      refine (Ultrafilter.eventually_exists_iff.1 (Eventually.of_forall (f := NatHyperfilter) fun i => res (a i))).imp fun c e => ?_
      rw [← map_natCast UltraRing.mk, ← map_sub]; exact UltraRing.mk_mem_maximalIdeal.2 e
    have : IsHausdorff ((maximalIdeal U).map (algebraMap U (UltraRing U))) (UltraRing U) := by rw [← UltraRing.maximalIdeal_eq]; infer_instance
    refine ⟨k, FaithfulSMul.algebraMap_injective _ _, surjective_of_mk_map_comp_surjective (I := maximalIdeal U) _ (Ideal.Quotient.mk_surjective.forall.2 fun a => ?_)⟩
    obtain ⟨c, m⟩ := k a
    exact ⟨c.1, (Ideal.Quotient.eq.2 (by rwa [map_natCast, ← UltraRing.maximalIdeal_eq])).symm⟩
  have : IsCNL (UltraRing U) := ⟨⟩
  let e := RingEquiv.ofBijective ((Pat.ultraLimitHom U).comp (Pi.constRingHom StageIndex₂ U)) ((s _ (s U res).1).2.comp (s U res).2)
  exact ⟨e.symm.toRingHom.comp (Sh.lim U), FactorsThroughGerm.comp (A := OO U) (factorsThroughGerm_of_isLim (A := UltraRing (UltraRing U)) (isLim_lim U)) _, RingHom.ext fun a => e.symm_apply_eq.2 (lim_red U fun _ => a)⟩

include h𝒜

theorem specialise (ok : y.Ok) (ae : FactorsThroughGerm x) (s : Tame S × Fin N → A) (t : κ → A) {f : A →+* L} (g : A →+* L') (inj : Function.Injective f)
    (h : mu (fun a => (D.hkx 𝒜 (f.comp x) y).op (f ∘ s) (σ a)) (f ∘ t) k ≠ 0) : mu (fun a => (D.hkx 𝒜 (g.comp x) y).op (g ∘ s) (σ a)) (g ∘ t) k ≠ 0 := by
  rw [← ((((D.hkx 𝒜 x y).op_map s _).like.trans (D.like_point 𝒜 x y _ _)).comp σ).mu, ← Nat.pos_iff_ne_zero] at h ⊢
  obtain ⟨r, b⟩ : ∃ r, Betti 1 (kos.obj ((D.hkx 𝒜 x y).sub s)) r := betti_cones (K := (D.hkx 𝒜 x y).sub s) (D.heckeComplex_betti h𝒜 ok ae) _
  exact h.trans_le (muAt_le (T := fun a => (D.hkx 𝒜 x y).op s (σ a)) b ⟨0, above_kos (K := (D.hkx 𝒜 x y).sub s) (D.heckeComplex_above 𝒜 x y)⟩
    (fun a b => (op_comm (D.heckeComplex_comm 𝒜 x y) s).map ho (σ a) (σ b)) t (f := f) (g := g) (by simp) (by simp [(RingHom.injective_iff_ker_eq_bot f).1 inj]) k)

theorem wild_eq_one [IsLocalRing A] [IsNoetherianRing A] [IsDomain A] [Algebra ℤ_[p] A] (ok : y.Ok) (ae : FactorsThroughGerm x) {z : Datum N A S} (sm : z.Small) (al : (y.map x).Alike z)
    (hp : (p : A) = 0) (η : ∀ v i, z.η v i = 0) (triv : ∀ i a, IsSUnit ∅ a → (z.δ i (D.toH S a) : A) = 1) {f : A →+* L} (inj : Function.Injective f) {s t}
    (h : mu (fun a => (D.hkx 𝒜 (f.comp x) y).op s (σ a)) t k ≠ 0) {ξ : StageRingProduct (TruncatedStageRing A) →+* A} (hξ : FactorsThroughGerm ξ ∧ ξ.comp (algebraMap A _) = .id A) (i a) :
    (z.δ i (S.part {v | Gal.Wild v.1} a) : A) = 1 := by
  have nu : ¬ IsUnit (p : A) := by simp [hp]
  have ok' := sm.ok ok.deep nu
  have e := RingHom.congr_fun hξ.2
  rw [((D.like_heckeComplex h𝒜 nu ae hξ.1 ok ok' sm al ⟨fun _ _ => e _, fun _ _ => e _⟩ f s).comp σ).mu] at h
  obtain ⟨n, ne⟩ := (occurs_of_mu (D.heckeComplex_comm _ _ _) h).not_exact
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp
  have (j : ℕ) : CharP (TruncatedStageRing A j) p := have := (ok'.ring j).isLocal; (CharP.charP_iff_prime_eq_zero Fact.out).2 (by rw [← map_natCast (algebraMap A _), hp, map_zero])
  have := finite_order D ok' (funext₂ fun v i => (congrArg (algebraMap A (StageRingProduct (TruncatedStageRing A))) (η v i)).trans (map_zero _))
    (fun i a u => Units.ext ((congrArg (algebraMap A (StageRingProduct (TruncatedStageRing A))) (triv i a u)).trans (map_one _))) (hξ.1.comp f) h𝒜 ne i a
  exact eq_one_of_order p ((congrArg IsOfFinOrder (e _)).mp ((inj.isOfFinOrder_iff (f := f.toMonoidHom)).1 this)) (sm.δ _ _)

theorem closed_point (dp : S.IsDeep) {u : Datum N U S} (un : u.IsUniv) {ξ : StageRingProduct (TruncatedStageRing U) →+* U} (hξ : FactorsThroughGerm ξ ∧ ξ.comp (algebraMap U _) = .id U) (g : U →+* L) {s t}
    (h : mu (fun a => (D.hkx 𝒜 (g.comp ξ) u.st).op s (σ a)) t k ≠ 0) (hp : g p = 0) (η : ∀ v i, g (u.η v i) = 0)
    (triv : ∀ i a, IsSUnit ∅ a → g (u.δ i (D.toH S a) - 1) = 0) : maximalIdeal U ≤ RingHom.ker g := by
  obtain ⟨A, _, _, π, f, sj, inj, rfl⟩ : ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (π : U →+* A) (f : A →+* L), Function.Surjective π ∧ Function.Injective f ∧ g = f.comp π :=
    ⟨g.range, inferInstance, inferInstance, g.rangeRestrict, g.range.subtype, g.rangeRestrict_surjective, Subtype.val_injective, rfl⟩
  have : IsCNL A := isCNL_of_surjective_of_nontrivial π sj
  have := IsLocalHom.of_surjective π sj
  let _ := (π.comp (algebraMap ℤ_[p] U)).toAlgebra
  have z {a} (h : f.comp π a = 0) : π a = 0 := (map_eq_zero_iff f inj).1 h
  obtain ⟨ξ', hξ'⟩ := exists_lim (p := p) (U := A) (sj.forall.2 fun a => (un.res a).imp fun c m => by simpa only [map_sub, map_natCast] using map_nonunit π _ m)
  have e (a) := congrArg π (RingHom.congr_fun hξ.2 a)
  rw [RingHom.comp_assoc] at h
  have := wild_eq_one D h𝒜 (un.small.ok dp un.p_mem) (hξ.1.comp π) (small_map un.small π) ⟨fun _ _ => e _, fun _ _ => e _⟩ (by simpa only [map_natCast] using z hp)
    (fun v i => z (η v i)) (fun i a h => by have := z (triv i a h); rwa [map_sub, map_one, sub_eq_zero] at this) inj h hξ'
  rw [un.gen, Ideal.span_le]
  rintro _ (rfl | ⟨i, a, rfl⟩ | ⟨v, i, rfl⟩)
  exacts [hp, (RingHom.sub_mem_ker_iff _).2 (congrArg f ((this i a).trans π.map_one.symm)), η v i]

theorem finite [IsCNL Λ] [IsDomain Λ] [Algebra ℤ_[p] Λ] [IsCNL A] [Algebra A Λ] [IsLocalHom (algebraMap A Λ)] (dp : S.IsDeep) (hp : ¬ IsUnit (p : Λ))
    {e : Eig N S Λ} (sm : e.Small) (occ : D.mult 𝒜 .univ e ⊥ k ≠ 0) (η : ∀ v i, e.η v i ∈ (algebraMap A Λ).range)
    (wt : ∀ w ∈ ArtinSoluble.pPlaces p, ∀ g ∈ w.I ⊓ F.G, ∀ i, (e.δ i (S.loc w g) : Λ) - 1 ∈ (algebraMap A Λ).range) :
    Module.Finite A (Algebra.adjoin A ({r | ∃ v k, e.s v k = r} ∪ {r : Λ | ∃ i a, e.δ i (S.part {v | Gal.Wild v.1} a) = r} ∪ {r | ∃ v ∉ S.primes, ∃ k, (e.hecke v).coeff k = r})) := by
  obtain ⟨U, _, _, _, u, un⟩ := Sh.exists_univ N S
  obtain ⟨ξ, hξ⟩ := un.exists_lim
  obtain ⟨_, al⟩ : ∃ _ : Algebra U Λ, (u.map (algebraMap U Λ)).Alike e.toDatum := (un.ex hp sm).elim fun g h => ⟨g.toAlgebra, h⟩
  have pt {B : Type} [CommRing B] (𝔮 : Ideal B) (_ : 𝔮.IsPrime) : ∃ (L : Type) (_ : Field L) (f : B →+* L), RingHom.ker f = 𝔮 :=
    ⟨𝔮.ResidueField, inferInstance, algebraMap _ _, 𝔮.ker_algebraMap_residueField⟩
  obtain ⟨L, _, f, ker⟩ := pt (⊥ : Ideal Λ) inferInstance
  have inj := (RingHom.injective_iff_ker_eq_bot f).2 ker
  have ok := un.small.ok dp un.p_mem
  rw [← ker, D.mult_univ h𝒜 dp hp sm un hξ al] at occ
  let σ (a : (Set.univ \ S.primes : Set F.Prime) × ℕ) : F.Prime × ℕ := (a.1, a.2)
  obtain ⟨B, fg, hs, ht⟩ := fg_of_mu inj (D.heckeComplex_betti h𝒜 ok hξ.1) (D.heckeComplex_above _ _ _) (D.heckeComplex_comm _ _ _) (σ := σ) occ
  replace occ := (((D.like_point 𝒜 ξ u.st (f.comp (algebraMap U Λ)) fun a => f (e.s a.1 a.2)).comp σ).mu _ k).symm.trans_ne occ
  rw [show (f.comp (algebraMap U Λ)).comp ξ = (f.comp B.val.toRingHom).comp ((algebraMap U B).comp ξ) from rfl] at occ
  have := un.finite
  have : Module.Finite U B := .of_fg fg
  refine finite_adjoin fg (fun 𝔮 _ h => ?_) ?_
  swap
  · rintro _ ((⟨v, i, rfl⟩ | ⟨i, a, rfl⟩) | ⟨v, n, i, rfl⟩)
    exacts [hs (v, i), al.δ i a ▸ B.algebraMap_mem _, ht (⟨v, trivial, n⟩, i)]
  obtain ⟨𝔔, pr, rfl⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := B) 𝔮 fun a (z : _ = _) => h a 0 (zero_mem _) ((map_zero _).trans (congrArg Subtype.val z).symm)
  obtain ⟨L', _, g, rfl⟩ := pt 𝔔 pr
  have sp := specialise D h𝒜 (σ := σ) ok (hξ.1.comp (algebraMap U B)) (fun a => ⟨_, hs a⟩) (fun a => ⟨_, ht a⟩) (f := f.comp B.val.toRingHom) g (inj.comp Subtype.val_injective) occ
  rw [← RingHom.comp_assoc] at sp
  have z (a : U) {r} (e : algebraMap U Λ a = r) (m : r ∈ (algebraMap A Λ).range) (nu : ¬ IsUnit r) : g.comp (algebraMap U B) a = 0 := by
    obtain ⟨c, rfl⟩ := m; exact h a c (mt (IsUnit.map _) nu) e.symm
  refine closed_point D h𝒜 dp un hξ _ sp (z _ (map_natCast ..) (natCast_mem ..) hp) (fun v i => z _ (al.η v i) (η v i) (sm.η v i)) fun i a ha =>
    z _ ?_ (sub_mem (wildPartLimit_mem_of_isSUnit D ((algebraMap A Λ).range.toSubmonoid.comap ((Units.coeHom Λ).comp (e.δ i))) (fun w hw g hg => ?_) ha) (one_mem _)) (sm.δ i (D.toH S a))
  · rw [map_sub, map_one, ← part_wild_lim_eq_wildPartLimit]; exact congrArg (· - 1) (al.δ i _)
  · have := add_mem (wt w hw g hg i) (one_mem _); rwa [sub_add_cancel] at this
end ArtinAllFields.EF.Sh.WeightEigenvalues
