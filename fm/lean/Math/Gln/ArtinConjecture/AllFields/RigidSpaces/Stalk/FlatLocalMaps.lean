import Gln.ArtinConjecture.AllFields.RigidSpaces.Tangent
namespace ArtinAllFields.Stalk
open IsLocalRing ArtinSoluble CA TensorProduct

variable {A B S K : Type} [CommRing A] [CommRing B] [CommRing S] [Field K]

structure Cover [IsLocalRing B] (g : B →+* S) : Prop where
  loc : IsLocalHom g
  flat : g.Flat
  reg : IsRegularLocalRing (S ⧸ (maximalIdeal B).map g)

section
variable [IsLocalRing B] [IsLocalRing S] {g : B →+* S}

theorem Cover.flat_of_comp (h : Cover g) {f : A →+* B} (k : (g.comp f).Flat) : f.Flat := by
  obtain ⟨l, fl, -⟩ := h
  algebraize [f, g, g.comp f]
  have : IsLocalHom (algebraMap B S) := l
  have : Module.FaithfullyFlat B S := .of_flat_of_isLocalHom
  refine Module.Flat.iff_lTensor_injective'.2 fun I => ?_
  refine (Module.FaithfullyFlat.lTensor_injective_iff_injective B S (AlgebraTensorModule.lTensor B B I.subtype)).1 ?_
  have i := (Module.Flat.lTensor_preserves_injective_linearMap (M := S) I.subtype I.injective_subtype).comp
    (AlgebraTensorModule.cancelBaseChange A B B S I).injective
  exact .of_comp (f := AlgebraTensorModule.cancelBaseChange A B B S A)
    (congr(Function.Injective ⇑$(AlgebraTensorModule.lTensor_comp_cancelBaseChange A B B (M := S) I.subtype)).mp i)

variable [IsNoetherianRing B] [IsNoetherianRing S]

theorem Cover.regular_iff (h : Cover g) : IsRegularLocalRing S ↔ IsRegularLocalRing B := by
  obtain ⟨_, rfl⟩ : ∃ _ : Algebra B S, algebraMap B S = g := ⟨g.toAlgebra, rfl⟩
  obtain ⟨_, fl, _⟩ := h
  have := RingHom.flat_algebraMap_iff.1 fl
  exact ⟨fun _ => RegularLocalRings.of_flat B S, fun _ => RegularLocalRings.of_fibre B S⟩

theorem Cover.isCohenMacaulay_iff_of_cover (h : Cover g) : IsCM S ↔ IsCM B := by
  obtain ⟨_, rfl⟩ : ∃ _ : Algebra B S, algebraMap B S = g := ⟨g.toAlgebra, rfl⟩
  obtain ⟨_, fl, _⟩ := h
  have := RingHom.flat_algebraMap_iff.1 fl
  exact (IsCM.iff_flat B S).trans (and_iff_left (RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ _))

end

variable (p : ℕ) [CharP K p] [IsLocalRing S] [Algebra S K] (su : Function.Surjective (algebraMap S K)) {ι : Type} {y : ι → S}
  (hy : ∀ i, algebraMap S K (y i) = 0)
include su hy

omit [IsLocalRing S] in
theorem card_le_dim [Fintype ι] [IsRegularLocalRing B] (q : S →+* B) (sq : Function.Surjective q) (kq : ∀ s, q s = 0 → (p : S) ∣ s)
    (h : Function.Surjective fun (D : Derivation ℤ S K) i => D (y i)) : Fintype.card ι ≤ ringKrullDim B := by
  classical
  obtain ⟨_, e⟩ : ∃ _ : Algebra B K, ∀ s, algebraMap B K (q s) = algebraMap S K s :=
    ⟨(q.liftOfSurjective sq ⟨algebraMap S K, fun s m => by obtain ⟨c, rfl⟩ := kq s m; simp⟩).toAlgebra,
      q.liftOfRightInverse_comp_apply _ _ _⟩
  have := IsLocalHom.of_surjective (algebraMap B K) fun k => (su k).elim fun s h => ⟨q s, (e s).trans h⟩
  have des (v : ι → K) : ∃ D : Derivation ℤ B K, ∀ i, D (q (y i)) = v i := by
    obtain ⟨D, rfl⟩ := h v
    obtain ⟨d, hd⟩ : ∃ d : B →+ K, ∀ s, d (q s) = D s :=
      ⟨q.toAddMonoidHom.liftOfSurjective sq ⟨D, fun s m => by obtain ⟨c, rfl⟩ := kq s m; simp [Algebra.smul_def]⟩,
        q.toAddMonoidHom.liftOfRightInverse_comp_apply _ _ _⟩
    refine ⟨.mk' d.toIntLinearMap (sq.forall₂.2 fun a b => ?_), fun i => hd _⟩
    change d _ = _ • d _ + _ • d _
    simp only [← map_mul q, hd, D.leibniz, Algebra.smul_def, e]
  choose D hD using des
  have ind := RegularLocalRings.indep_of_derivation (x := fun i => q (y i)) (fun i u => (u.map (algebraMap B K)).ne_zero ((e _).trans (hy i)))
    (fun j : ι => D fun i => Pi.basisFun K ι i j) (by simpa only [hD] using (Pi.basisFun K ι).linearIndependent)
  rw [← maximalIdeal_height_eq_ringKrullDim]
  exact WithBot.coe_le_coe.2 (ind.height.ge.trans (Ideal.height_mono (Ideal.span_le.2 (Set.range_subset_iff.2 ind.mem))))

omit su hy [IsLocalRing S] in
theorem ker_eq_bot [Fact p.Prime] [IsLocalRing B] [IsNoetherianRing B] [FFinite p B] (q : S →+* B) (sq : Function.Surjective q)
    (p0 : (p : B) = 0) (y0 : ∀ i, q (y i) = 0) (r : B →+* K) (sr : Function.Surjective r) (e : algebraMap S K = r.comp q)
    (h : Function.Injective fun (D : Derivation ℤ S K) i => D (y i)) : maximalIdeal B = ⊥ := by
  have := (CharP.charP_iff_prime_eq_zero Fact.out).2 p0
  have z : tanDim r = 0 := by
    let := q.toAlgebra
    let := r.toAlgebra
    have : IsScalarTower S B K := .of_algebraMap_eq' e
    have : Subsingleton (Derivation ℤ B K) := ⟨fun D D' => Derivation.ext (sq.forall.2 (DFunLike.congr_fun
      (@h (D.compAlgebraMap S) (D'.compAlgebraMap S) (funext fun i => show D (q _) = D' (q _) by simp [y0]))))⟩
    exact Module.finrank_zero_of_subsingleton
  rw [Space.tanDim_eq p (ker_eq_maximalIdeal r sr), Nat.add_eq_zero_iff, Submodule.spanFinrank_eq_zero_iff_eq_bot (IsNoetherian.noetherian _),
    ← Localization.AtPrime.map_eq_maximalIdeal] at z
  exact (Ideal.map_eq_bot_iff_of_injective (IsLocalization.injective (M := (maximalIdeal B).primeCompl) _ fun b m =>
    (notMem_maximalIdeal.1 m).mem_nonZeroDivisors)).1 z.2

omit hy in
theorem maximalIdeal_le [Fact p.Prime] [IsNoetherianRing S] [FFinite p S] (h : Function.Injective fun (D : Derivation ℤ S K) i => D (y i))
    {I : Ideal S} (hp : (p : S) ∈ I) (hI : ∀ i, y i ∈ I) : maximalIdeal S ≤ I := by
  rcases eq_or_ne I ⊤ with rfl | ne
  · exact le_top
  let r := Ideal.Quotient.lift I (algebraMap S K) ((le_maximalIdeal ne).trans (ker_eq_maximalIdeal _ su).ge)
  have := r.domain_nontrivial
  have := IsLocalRing.of_surjective' _ (Ideal.Quotient.mk_surjective (I := I))
  have := ker_eq_bot p (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective (Ideal.Quotient.eq_zero_iff_mem.2 hp)
    (fun i => Ideal.Quotient.eq_zero_iff_mem.2 (hI i)) r (.of_comp (g := Ideal.Quotient.mk I) su) rfl h
  rwa [← map_maximalIdeal_of_surjective _ (Ideal.Quotient.mk_surjective (I := I)), Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker] at this

end ArtinAllFields.Stalk
