import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.GeometryDefs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.BasicPoints.Algebra
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.VersalLevel
open IsLocalRing Polynomial
variable {R Λ K K' ι G : Type} [CommRing R] [CommRing Λ] [Field K] [Field K'] [Fintype ι] [Group G] {I 𝔭 𝔮 𝔵 𝔰 : Ideal R}

theorem codim_succ (h : Btw I 𝔭 𝔮) (q : 𝔮.IsPrime) (ne : 𝔭 ≠ 𝔮) : codim I 𝔭 + 1 ≤ codim I 𝔮 := by
  have := h.prime
  have := Ideal.isPrime_map_quotientMk_of_isPrime h.ge
  have := Ideal.isPrime_map_quotientMk_of_isPrime (h.ge.trans h.le)
  refine Ideal.height_add_one_le_of_lt_of_isPrime ((Ideal.map_mono h.le).lt_of_ne fun e => ne ?_)
  rw [← Ideal.comap_map_mk h.ge, e, Ideal.comap_map_mk (h.ge.trans h.le)]

theorem eq_of_codim (h : Btw I 𝔭 𝔮) (h' : Btw I 𝔮 𝔵) (q : 𝔵.IsPrime) (ne : 𝔭 ≠ 𝔮) (c : codim I 𝔵 ≤ 1) : 𝔮 = 𝔵 := by_contra fun ne' =>
  absurd (((add_le_add_left (le_add_self.trans (codim_succ h h'.prime ne)) 1).trans (codim_succ h' q ne')).trans c) (by decide)

theorem krull [IsNoetherianRing (R ⧸ 𝔮)] [𝔰.IsPrime] (l : 𝔮 ≤ 𝔰) {a} (m : a ∈ 𝔰) : ∃ 𝔵, Btw 𝔮 𝔵 𝔰 ∧ a ∈ 𝔵 ∧ codim 𝔮 𝔵 ≤ 1 := by
  have := Ideal.isPrime_map_quotientMk_of_isPrime l
  obtain ⟨P, min, le⟩ := Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_map_of_mem (Ideal.Quotient.mk 𝔮) m))
  have := min.1.1
  refine ⟨P.comap (Ideal.Quotient.mk 𝔮), ⟨inferInstance, Ideal.mk_ker.ge.trans (Ideal.ker_le_comap _), (Ideal.comap_mono le).trans (Ideal.comap_map_mk l).le⟩,
    min.1.2 (Ideal.mem_span_singleton_self _), ?_⟩
  rw [codim, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ min

theorem codim_le_comap (φ : R →+* Λ) (inj : Function.Injective (Ideal.comap φ)) {J P : Ideal Λ} [P.IsPrime] (l : J ≤ P) :
    codim J P ≤ codim (J.comap φ) (P.comap φ) := by
  have q := Ideal.isPrime_map_quotientMk_of_isPrime l
  let ψ := Ideal.quotientMap J φ le_rfl
  have sm : StrictMono (PrimeSpectrum.comap ψ) := Monotone.strictMono_of_injective (fun _ _ h => Ideal.comap_mono h) fun a b e =>
    PrimeSpectrum.ext (Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective (inj (congrArg (·.1.comap (Ideal.Quotient.mk _)) e)))
  have := Order.height_le_height_apply_of_strictMono _ sm ⟨_, q⟩
  rw [← PrimeSpectrum.height_eq_orderHeight, ← PrimeSpectrum.height_eq_orderHeight] at this
  refine this.trans (congrArg Ideal.height (Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective ?_)).le
  rw [Ideal.comap_map_mk (Ideal.comap_mono l)]
  exact congrArg (Ideal.comap φ) (Ideal.comap_map_mk l)

theorem codim_le_add (r : RegAt I 𝔰) (h : Btw I 𝔮 𝔵) (h' : Btw I 𝔵 𝔰) : codim I 𝔵 ≤ codim I 𝔮 + codim 𝔮 𝔵 := by
  obtain ⟨_, r⟩ := r
  let M := Algebra.algebraMapSubmonoid (R ⧸ I) 𝔰.primeCompl
  obtain ⟨Λ, _, _, _, _⟩ : ∃ (Λ : Type) (_ : CommRing Λ) (_ : IsRegularLocalRing Λ) (_ : Algebra (R ⧸ I) Λ), IsLocalization M Λ := ⟨_, _, r, inferInstance, inferInstance⟩
  let φ := (algebraMap _ Λ).comp (Ideal.Quotient.mk I)
  have key {𝔭} (w : Btw I 𝔭 𝔰) : ∃ P : Ideal Λ, P.IsPrime ∧ P.height = codim I 𝔭 ∧ P.comap φ = 𝔭 := by
    have := w.prime
    have q := Ideal.isPrime_map_quotientMk_of_isPrime w.ge
    have d : Disjoint (M : Set (R ⧸ I)) (𝔭.map (Ideal.Quotient.mk I)) := Set.disjoint_left.2 (by
      rintro _ ⟨a, n, rfl⟩ m; exact n (w.le ((Ideal.mem_quotient_iff_mem w.ge).1 m)))
    exact ⟨_, IsLocalization.isPrime_of_isPrime_disjoint M Λ _ q d, IsLocalization.height_map_of_disjoint M _ d,
      (congrArg (Ideal.comap (Ideal.Quotient.mk I)) (IsLocalization.under_map_of_isPrime_disjoint M Λ q d)).trans (Ideal.comap_map_mk w.ge)⟩
  obtain ⟨Q, _, a, rfl⟩ := key ⟨h.prime, h.ge, h.le.trans h'.le⟩
  obtain ⟨P, _, b, rfl⟩ := key h'
  have mono {J J' : Ideal Λ} (l : J.comap φ ≤ J'.comap φ) : J ≤ J' :=
    (IsLocalization.orderEmbedding M Λ).le_iff_le.1 ((Ideal.comap_le_comap_iff_of_surjective _ Ideal.Quotient.mk_surjective _ _).1 l)
  have : IsCM Λ := ArtinAllFieldsProofs.RRegular4.isCohenMacaulay_of_isRegularLocalRing Λ
  rw [← a, ← b, ← IsCM.height_add_height (mono h.le)]
  exact add_le_add le_rfl (codim_le_comap φ (fun _ _ e => (mono e.le).antisymm (mono e.ge)) (mono h.le))

omit [Fintype ι] in
theorem exists_number {β : Type} (φ : Λ → β) (d : ι → β) (s : Finset ι) (m : Multiset Λ) (e : m.map φ = s.1.map d) :
    ∃ a : ι → Λ, m = s.1.map a ∧ ∀ i ∈ s, φ (a i) = d i := by
  classical
  induction s using Finset.cons_induction generalizing m with
  | empty => exact ⟨0, by simpa using e, by simp⟩
  | cons i s n ih =>
    rw [Finset.cons_val, Multiset.map_cons, ← Multiset.map_eq_cons] at e
    obtain ⟨x, hx, ex, e⟩ := e
    obtain ⟨a, ea, h⟩ := ih _ e
    have u (j) (m : j ∈ s) : Function.update a i x j = a j := Function.update_of_ne (ne_of_mem_of_not_mem m n) ..
    refine ⟨Function.update a i x, ?_, by simpa +contextual [u, h] using ex⟩
    rw [Finset.cons_val, Multiset.map_cons, Multiset.map_congr rfl u, ← ea, Function.update_self, Multiset.cons_erase hx]

theorem exists_roots [IsAlgClosed K] (f : R →+* K) (f' : R →+* K') (l : RingHom.ker f ≤ RingHom.ker f') {P : R[X]} (mon : P.Monic) {d : ι → R}
    (h : P.map f' = ∏ i, (X - C (f' (d i)))) :
    ∃ a : ι → K, P.map f = ∏ i, (X - C (a i)) ∧ ∀ s, IsOfFinOrder (∏ i ∈ s, a i) → IsOfFinOrder (∏ i ∈ s, f' (d i)) := by
  let := f.toAlgebra
  obtain ⟨Λ, _, _, _, _, g, rfl, inj, sp⟩ : ∃ (Λ : Type) (_ : CommRing Λ) (_ : IsDomain Λ) (_ : Algebra R Λ) (_ : Algebra.IsIntegral R Λ) (g : Λ →+* K),
      g.comp (algebraMap R Λ) = f ∧ Function.Injective g ∧ (P.map (algebraMap R Λ)).Splits :=
    ⟨integralClosure R K, inferInstance, inferInstance, inferInstance, inferInstance, algebraMap _ K, rfl, Subtype.val_injective,
      .of_splits_map_of_injective (i := algebraMap _ K) Subtype.val_injective (IsAlgClosed.splits _) fun a m => ⟨⟨a, P, mon, by
        have := isRoot_of_mem_roots m
        rwa [IsRoot, map_map, eval_map] at this⟩, rfl⟩⟩
  have := RingHom.ker_isPrime f'
  obtain ⟨Q, _, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := Λ) (RingHom.ker f') fun r (m : _ = _) => l (by simp [m])
  let ψ := (Ideal.Quotient.mk Q).comp (algebraMap R Λ)
  have k (a b) : ψ a = ψ b ↔ f' a = f' b := by rw [← RingHom.sub_mem_ker_iff f', ← e, Ideal.mem_comap, map_sub]; exact Ideal.Quotient.eq
  have e₁ : P.map ψ = (∏ i, (X - C (d i))).map ψ := by
    ext j
    rw [coeff_map, coeff_map, k, ← coeff_map, ← coeff_map, h]; simp [Polynomial.map_prod]
  obtain ⟨m, em⟩ : ∃ m : Multiset Λ, P.map (algebraMap R Λ) = (m.map (X - C ·)).prod := ⟨_, sp.eq_prod_roots_of_monic (mon.map _)⟩
  obtain ⟨a, rfl, ha⟩ := exists_number (Ideal.Quotient.mk Q) (ψ ∘ d) .univ m (by
    refine (roots_multiset_prod_X_sub_C _).symm.trans ((congrArg roots ?_).trans (roots_multiset_prod_X_sub_C _))
    rw [← map_map, em] at e₁
    simpa [Polynomial.map_multiset_prod, Polynomial.map_prod] using e₁)
  refine ⟨g ∘ a, by simp [← map_map, em, Polynomial.map_prod], fun s fin => ?_⟩
  rw [isOfFinOrder_iff_pow_eq_one] at fin ⊢
  refine fin.imp fun N => .imp_right fun z => ?_
  have := congrArg (Ideal.Quotient.mk Q) (inj (by simpa using z) : (∏ i ∈ s, a i) ^ N = 1)
  simpa using (k ((∏ i ∈ s, d i) ^ N) 1).1 (by simpa only [map_pow, map_prod, map_one, ha _ (Finset.mem_univ _), Function.comp] using this)

variable [IsLocalRing R] (p : ℕ) [Fact p.Prime] [CharP K p] (f : R →+* K)
include p

theorem eq_of_finOrder {u w : R} (hu : residue R u = 1) (hw : residue R w = 1) (h : IsOfFinOrder (f u / f w)) : f u = f w := by
  obtain ⟨N, pos, e⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  obtain ⟨m, N, nd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd pos.ne' p (Fact.out : p.Prime).ne_one
  have e : f u ^ N = f w ^ N := iterateFrobenius_inj K p m (by
    simpa only [iterateFrobenius_def, ← pow_mul'] using eq_of_div_eq_one (div_pow (f u) _ _ ▸ e))
  have : CharP (ResidueField R) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (residue R), residue_eq_zero_iff]; exact fun u => (u.map f).ne_zero (by simp))
  have un : IsUnit (∑ i ∈ Finset.range N, u ^ i * w ^ (N - 1 - i)) := by
    rw [← residue_ne_zero_iff_isUnit]; simpa [hu, hw, CharP.cast_eq_zero_iff _ p] using nd
  rw [← sub_eq_zero, ← (un.map f).mul_right_eq_zero, ← map_sub, ← map_mul, geom_sum₂_mul]; simp [e]

structure IsPr (u : G → R) : Prop where
  res : ∀ g, residue R (u g) = 1
  mul : ∀ g h, f (u (g * h)) = f (u g) * f (u h)

theorem exists_avoid {u w : ι → G → R} (hu : ∀ i, IsPr f (u i)) (hw : ∀ i, IsPr f (w i)) (ne : ∀ i, ∃ g, f (u i g) ≠ f (w i g)) :
    ∃ g, ∀ i, ¬ IsOfFinOrder (f (u i g) / f (w i g)) ∧ f (u i g) ≠ f (w i g) := by
  have nz {u : G → R} (h : IsPr f u) (g) : f (u g) ≠ 0 := (((residue_ne_zero_iff_isUnit _).1 (h.res g ▸ one_ne_zero)).map f).ne_zero
  let χ {u : G → R} (h : IsPr f u) : G →* Kˣ := .mk' (fun g => .mk0 _ (nz h g)) fun g g' => Units.ext (h.mul g g')
  have k (i g) : IsOfFinOrder ((χ (hu i) / χ (hw i)) g) ↔ IsOfFinOrder (f (u i g) / f (w i g)) := by
    rw [← Units.isOfFinOrder_val, MonoidHom.div_apply, Units.val_div_eq_div_val]; rfl
  obtain ⟨g, h⟩ := EisensteinContinuation₃.PlainPoints.exists_avoid (fun i => χ (hu i) / χ (hw i)) fun i => (ne i).imp fun g n z =>
    n (eq_of_finOrder p f ((hu i).res g) ((hw i).res g) ((k i g).1 z))
  exact ⟨g, fun i => ⟨(k i g).not.1 (h i), fun e => h i ((k i g).2 (by rw [e, div_self (nz (hw i) g)]; exact .one))⟩⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.VersalLevel
