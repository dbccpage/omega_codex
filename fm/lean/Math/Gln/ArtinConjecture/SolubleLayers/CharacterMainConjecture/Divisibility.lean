import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Exponent
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.RegularPairs

noncomputable section
namespace ArtinSoluble.C
open Iwasawa Expansion System Finset PowerSeries MatRep Lines

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K L : LimitField p} {S T : Set (Place p)} {w : Place p} {W κ ι : Type}
  [CommRing W] [Field κ] [Algebra W κ] [Algebra ℤ_[p] W] [CA.IsCNL W] [PComplete p W]
  {Θ : ∀ (K : LimitField p) T, Iwasawa W (Cl K.toSubgroup T)} {F F' : ∀ T, Iwasawa W (Cl K.toSubgroup T)}

theorem IsSys.lower_prod (hF : IsSys F) (hS : IsLevel K S) {v : ι → Place p} (hv : ∀ i, v i ∉ S)
    (inj : ∀ i j, ∀ g ∈ K.toSubgroup, g • v i = v j → i = j) {φ : ι → K.toSubgroup} (hφ : ∀ i, (v i).IsFrob K (φ i)) (s : Finset ι)
    (e : T = S ∪ ⋃ i ∈ s, (v i).prime K) (k : S ⊆ T) :
    Associated (lower K.toSubgroup W k (F T)) ((∏ i ∈ s, (1 - of W (toCl _ S (φ i)))) * F S) := by
  classical
  induction s using Finset.induction_on generalizing T with
  | empty => obtain rfl : T = S := by simpa using e
             simp [Associated.refl]
  | insert i s hi ih =>
    rw [set_biUnion_insert, Set.union_comm ((v i).prime _), ← Set.union_assoc] at e
    subst e
    have := (hF _ (hS.union (isPrimeSet_biUnion v s)) (v i) (fun h => h.elim (hv i) (notMem_biUnion inj hi)) _ (hφ i)).map
      (lower K.toSubgroup W Set.subset_union_left)
    simp only [push_push_map, map_mul, map_sub, map_one, push_of, map_toCl, inclusion_self] at this
    rw [prod_insert hi, mul_assoc]
    exact this.trans ((ih rfl _).mul_left _)

theorem IsSys.pw (hF : IsSys F) (a : ℤ_[p]ˣ) : IsSys fun T => push W (pw _ (a : ℤ_[p])) (F T) := fun T hT w hw φ hφ => by
  have := zpFinite hT
  have := zpFinite (hT.union (w.isPrimeSet_prime K))
  simp only [push_padicPow_comm]
  refine ((hF T hT w hw φ hφ).map _).trans ?_
  simpa using (euler_associated_one_sub_padicPow W a (toCl _ T φ)).mul_right _

theorem Chain.associated (c : Chain K.toSubgroup S T) (hF : IsSys F) (hF' : IsSys F') (h : Associated (F T) (F' T)) :
    Associated (F S) (F' S) := by
  induction c with
  | refl => exact h
  | step hS hw hφ hl _ ih =>
    have := zpFinite hS
    exact cancel_assoc (isPrimitive_euler W hl).mem_nonZeroDivisors
      ((hF _ hS _ hw _ hφ).symm.trans (((ih h).map _).trans (hF' _ hS _ hw _ hφ)))

theorem Chain.isPrimitive (c : Chain K.toSubgroup S T) (hF : IsSys F) (h : IsPrimitive (F S)) : IsPrimitive (F T) := by
  induction c with
  | refl => exact h
  | @step S T hS w hw φ hφ l hl _ ih =>
    have := zpFinite hS
    have := zpFinite (hS.union (w.isPrimeSet_prime K))
    obtain ⟨u, hu⟩ := (hF _ hS _ hw _ hφ).symm
    exact ih (.of_push (Cl.map le_rfl Set.subset_union_left)
      (hu ▸ isPrimitive_mul.2 ⟨isPrimitive_mul.2 ⟨isPrimitive_euler W hl, h⟩, .of_isUnit u.isUnit⟩))

theorem exists_unit_number (hp : p ≠ 2) (hK : K ≤ E.E) (hS : IsLevel K S) (P : Ideal (Iwasawa W (Cl K.toSubgroup S))) [P.IsPrime]
    (reg : ∀ w ∈ S, ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ 1 - of W (toCl _ S g) ∉ P)
    (reg' : ∀ w ∈ pPlaces p, ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ algebraMap W _ (algebraMap ℤ_[p] W (eps p g)) - of W (toCl _ S g) ∉ P) :
    ∃ (n : ℕ) (Q : Fin n → Marked p), IsNew K S Q ∧ (∀ i, toCl K.toSubgroup S (inK _ (Q i).φ) = 1) ∧
      ∀ T (k : S ⊆ T), IsLevel K T → primes K Q ⊆ T →
        (∀ w ∈ T \ (S ∪ primes K Q), ∃ φ : K.toSubgroup, w.IsFrob K φ ∧ 1 - of W (toCl _ S φ) ∉ P) →
        ∃ c, xi W E K T = lineForm Q c ∧ lower K.toSubgroup W k (c univ) ∉ P := by
  have := zpFinite hS
  obtain ⟨κ, _, _, z⟩ : ∃ (κ : Type) (_ : Field κ) (_ : Algebra (Iwasawa W (Cl K.toSubgroup S)) κ), ∀ x, algebraMap _ κ x = 0 ↔ x ∈ P :=
    ⟨P.ResidueField, _, _, fun _ => Ideal.algebraMap_residueField_eq_zero⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : K.toSubgroup →* κˣ, ∀ g, χ g = algebraMap _ κ (of W (toCl _ S g)) :=
    ⟨(Units.map (algebraMap _ κ).toMonoidHom).comp (universalChar W _ S), fun _ => rfl⟩
  have hr := (selIdeal_eq (W := W) hK hS (.id _) inferInstance (ρ := ofChar χ) (by simp [hχ])).1
  have n1 : ∀ g, 1 - of W (toCl _ S g) ∉ P → ofChar χ g () () ≠ 1 := fun g h e => h ((z _).1 (by
    rw [ofChar_apply] at e; rw [map_sub, ← hχ, e]; simp))
  have r1 := fun w hw => (reg w hw).imp fun g => And.imp_right (n1 g)
  have r2 : ∀ w ∈ pPlaces p, ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ (ofChar χ).tate (Iwasawa W (Cl K.toSubgroup S)) g () () ≠ 1 :=
    fun w hw => (reg' w hw).imp fun g => And.imp_right fun h e => h ((z _).1 (by
      rw [tate_ofChar, epsChar_eq (PComplete.mem_maximalIdeal p _) ((algebraMap W _).comp (algebraMap _ W))] at e
      rw [map_sub, ← hχ, sub_eq_zero]; exact eq_of_div_eq_one e))
  obtain ⟨_, -, z1⟩ := r1 _ (hS.pPlaces_subset E.v_mem)
  obtain ⟨_, -, z2⟩ := r2 _ E.v_mem
  obtain ⟨n, Q, cos, hl, ne⟩ := (seesPairs_coset (ℓ := 1) hp hr (isDeepCoset hS) (sah_testGroup_of_ne_one _ (fun g h _ => by simp [hχ, h]) z1)
    (sah_testGroup_of_ne_one _ (fun g h e => by simp [tate_ofChar, hχ, h, epsChar_eq_one e]) z2) (by simpa using isLineMat_one (R := κ) 1 1)).exists_galVec_ne_zero
    hp (.xi hK hS) hr (fun w hw => localInv_eq_bot (r1 w hw.1))
    fun w hw => localInv_eq_bot (r2 w (E.P_subset (by_contra fun h => hw.2 ⟨hw.1, h⟩)))
  refine ⟨n, Q, hl.new, fun i => toCl_test (cos i), fun T k hT k' un => ?_⟩
  have := zpFinite hT
  obtain ⟨u, hu, c, e, hc⟩ := xi_expansion hp hl hT (Set.union_subset k k')
    (fun w hw => (un w hw).imp fun g => And.imp_right fun h => by simpa using n1 g h) (lower K.toSubgroup W k).toRingHom (local_push _) (by simp [hχ])
  exact ⟨c, e, fun h => mul_ne_zero hu ne ((hc _).symm.trans ((z _).2 h))⟩

variable (κ E K Θ) in
def DenseExp (a : ℤ_[p]) (S : Set (Place p)) : Prop :=
  ∀ x, (∀ (χ : K.toSubgroup →* κˣ) (b : ℕ), IsCh S χ → IsExp E Θ χ b → (orderOf χ : ℤ_[p]) ∣ a - b → pt W S χ x = 0) → x = 0

variable [CharZero κ]

theorem cross_dvd {R : Type} [CommRing R] (P : Ideal R) [pr : P.IsPrime] {A e θ c x e' ξ : R} (h : A * (e * θ * c - x * (e' * ξ)) = 0)
    (hA : A ∉ P) (he : e ∉ P) (hc : c ∉ P) : ∃ s ∉ P, ξ ∣ s * θ :=
  ⟨A * (e * c), pr.mul_notMem hA (pr.mul_notMem he hc), A * x * e', by linear_combination h⟩

theorem Zeta.dvd_at (H : Zeta E K κ Θ) {a : ℤ_[p]ˣ} (hS : IsLevel K S) (dn : DenseExp E K κ Θ a S)
    (P : Ideal (Iwasawa W (Cl K.toSubgroup S))) [pr : P.IsPrime]
    (reg : ∀ w ∈ S, ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ 1 - of W (toCl _ S g) ∉ P)
    (reg' : ∀ w ∈ pPlaces p, ∃ g : K.toSubgroup, ↑g ∈ w.D ∧
      push W (pw _ (a : ℤ_[p])) (algebraMap W _ (algebraMap ℤ_[p] W (eps p g)) - of W (toCl _ S g)) ∉ P)
    (rich : ∃ g : K.toSubgroup, eps p g = 1 ∧ 1 - of W (toCl _ S g) ∉ P) :
    ∃ s ∉ P, push W (pw _ (a : ℤ_[p])) (xi W E K S) ∣ s * Θ K S := by
  classical
  have := zpFinite hS
  let σ := push W (pw (Cl K.toSubgroup S) (a : ℤ_[p]))
  obtain ⟨n, Q, new, t, hQ⟩ := exists_unit_number H.odd H.le hS (P.comap σ)
    (fun w hw => (reg w hw).imp fun g => And.imp_right fun h k => h (P.mem_of_dvd (euler_associated_one_sub_padicPow W a _).dvd (by simpa [σ] using k))) reg'
  obtain ⟨M, hM⟩ : ∃ M : Subgroup (𝔾 p), ∀ g : K.toSubgroup, ↑g ∈ M ↔ 1 - of W (toCl _ S g) ∈ P :=
    ⟨((Ideal.Quotient.mk P).toMonoidHom.comp ((of W).comp (toCl _ S).toMonoidHom)).ker.map K.toSubgroup.subtype,
      fun g => (Subgroup.mem_map_iff_mem K.toSubgroup.subtype_injective).trans (eq_comm.trans Ideal.Quotient.eq)⟩
  obtain ⟨Q₁, aux, -, onto⟩ := Aux.exists_onto H.odd (E.complex.mono H.le) (hS.union (isPrimeSet_primes _ Q))
    (Aux.Generates.compl (M := M) fun le => by obtain ⟨g, a, b⟩ := rich; exact b ((hM g).1 (le ⟨g.2, a⟩)))
  have frob : ∀ w ∈ Q₁, ∃ φ : K.toSubgroup, w.IsFrob K φ ∧ 1 - of W (toCl _ S φ) ∉ P := fun w hw => by
    obtain ⟨φ, hφ⟩ := w.exists_isFrob K
    obtain ⟨a, ha, aK, e⟩ := aux.cl_frob hw hφ
    exact ⟨⟨φ, hφ.mem⟩, hφ, by rwa [← cl_of_mem, e S Set.subset_union_left, cl_of_mem aK, ← hM]⟩
  have hV := hS.union aux.primeSet
  have hT := hV.union (isPrimeSet_primes _ Q)
  have := zpFinite hV
  have := zpFinite hT
  have k : S ⊆ S ∪ Q₁ ∪ primes K Q := fun _ h => .inl (.inl h)
  obtain ⟨c, ec, hc⟩ := hQ _ k hT Set.subset_union_right fun w hw =>
    (frob w ((hw.1.resolve_right fun h => hw.2 (.inr h)).resolve_left fun h => hw.2 (.inl h))).imp fun g => And.imp_right
      fun h k => h (P.mem_of_dvd (euler_associated_one_sub_padicPow W a _).dvd (by simpa [σ] using k))
  have fQ : ∀ i, (Q i).w.IsFrob K (inK K.toSubgroup (Q i).φ) := fun i => by rw [coe_φ (new.deep i)]; exact (new.deep i).isFrob
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Dir p _ → _ → _, ∀ l x, Λ l x = coeff n (ser (lower K.toSubgroup W k) l x) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, Λ l (xi W E K _) = lower K.toSubgroup W k (c univ) := by
    obtain ⟨f, hf⟩ := onto.free Q new.deep (fun i => .inr (new.isReps.mem i)) new.inj hT.stable (fun _ h => .inl (.inr h))
      fun i => .inr (new.isReps.mem i)
    obtain ⟨j, hj⟩ := IsFiniteZpModule.exists_lift (p := p) (Sum.elim (fun _ : Fin n => Multiplicative.ofAdd (1 : ℤ_[p])) fun _ : Fin n => 1)
    refine ⟨j.comp f, .trans (by rw [hΛ, ec, Fintype.card_fin])
      ((lead_lineForm (Q := Q) hT (lower K.toSubgroup W k) (fun i => ?_) (fun i => by simp [t]) c (j.comp f)).coeff.trans ?_)⟩
    · rw [← cl_coe, lower_of, coe_τ (new.deep i), cl_tau (new.deep i) (new.not_mem i), map_one]
    · simp only [← cl_coe, coe_τ (new.deep _), coe_φ (new.deep _), ContinuousMonoidHom.comp_toFun, hf, hj]
      simpa using form_indicator (fun J => lower K.toSubgroup W k (c J)) univ
  obtain ⟨l', hl'⟩ : ∃ l, ∀ F : ∀ T, Iwasawa W (Cl K.toSubgroup T), IsSys F → ∃ e ∉ P, Λ l (F _) = e * F S := by
    obtain ⟨f, hf⟩ := onto.frob_basis (S := S ∪ Q₁) _ _ fQ (fun i => .inr (new.isReps.mem i)) new.inj Set.subset_union_right
    obtain ⟨j, hj⟩ := IsFiniteZpModule.exists_lift (p := p) fun _ : Fin n => Multiplicative.ofAdd (-1 : ℤ_[p])
    obtain ⟨m, v, hv⟩ := aux.primeSet.exists_reps
    choose φ hφ nφ using fun i => frob _ (hv.mem i)
    refine ⟨(j.comp f).comp (Cl.map le_rfl Set.subset_union_left), fun F hF => ?_⟩
    obtain ⟨u, hu⟩ := (hF.lower_prod (T := S ∪ Q₁ ∪ primes K Q) hV (fun i h => h.elim (new.not_mem i)
      (Set.disjoint_left.1 aux.disjoint (.inr (new.isReps.mem i)))) new.inj fQ univ (by simp) Set.subset_union_left).symm
    obtain ⟨u', hu'⟩ := (hF.lower_prod (T := S ∪ Q₁) hS (fun i h => Set.disjoint_left.1 aux.disjoint (.inl h) (hv.mem i)) hv.inj hφ univ
      (congrArg _ (subset_antisymm (fun w hw => by obtain ⟨i, h⟩ := hv.surj w hw; exact Set.mem_iUnion₂.2 ⟨i, mem_univ _, h⟩)
        (Set.iUnion₂_subset fun i _ => prime_subset aux.primeSet.stable (hv.mem i)))) Set.subset_union_left).symm
    let lw := lower K.toSubgroup W (Set.subset_union_left (s := S) (t := Q₁))
    refine ⟨(∏ i, (1 - of W (toCl _ S (φ i)))) * (u' * lw u), pr.mul_notMem (P.primeCompl.prod_mem fun i _ => nφ i)
      (P.notMem_of_isUnit (u'.isUnit.mul (u.isUnit.map lw))), ?_⟩
    have h := (((Lead.prod univ fun i _ => lead_euler lw (j.comp f) (g := toCl _ _ (inK _ (Q i).φ)) (by simp [lw, t])).mul
      (.zero (ser lw (j.comp f) (F _)))).mul (.zero (ser lw (j.comp f) u))).coeff
    rw [← map_prod, ← map_mul, ← map_mul, hu, ser_push, show lw.comp (push W (Cl.map le_rfl Set.subset_union_left)) = lower K.toSubgroup W k from
      AlgHom.ext fun x => by rw [AlgHom.comp_apply, push_push_map]] at h
    simp only [cl_coe] at hf
    rw [show ∑ _ : Fin n, 1 + 0 + 0 = n by simp] at h
    simp only [ContinuousMonoidHom.comp_toFun, hf, hj, constantCoeff_ser] at h
    rw [hΛ, h, ← hu']; simp; ring
  obtain ⟨m, v, hv⟩ := hV.toIsPrimeSet.exists_reps
  choose g gD gP using fun i => (hv.mem i).elim (reg _) fun h => (frob _ h).imp fun _ => And.imp_left (·.mem_D)
  have cross := dn ((∏ i, (1 - of W (toCl _ S (g i)))) * (Λ l' (Θ K _) * σ (Λ l (xi W E K _)) - Λ l (Θ K _) * σ (Λ l' (xi W E K _))))
    fun χ b h hb ⟨r, hr⟩ => by
      rw [map_mul, mul_eq_zero, or_iff_not_imp_left]
      intro ne
      have ln : ∀ w ∈ S ∪ Q₁ ∪ primes K Q, TrivOn χ w.D → w ∈ primes K Q := fun w hw tw => hw.resolve_left fun hw => ne (by
        obtain ⟨i, hi⟩ := hv.surj w hw
        rw [map_prod]; exact prod_eq_zero (mem_univ i) (by simp [h.pt_of, tw.of_mem (mem_prime_comm hi) _ (gD i)]))
      obtain ⟨c, _, h1, h2, u, rfl⟩ := hb.2 _ ⟨h.mono hT k, fun w hw tw => by
        obtain ⟨i, g, rfl⟩ := mem_primes.1 (ln w hw tw); exact (new.deep i).deep.smul g.2⟩
      obtain ⟨z, -, hz⟩ := PolyFn.eq_of_isUnit u.isUnit
      have hn : nTriv E (S ∪ Q₁ ∪ primes K Q) χ = n := (nPrimes_eq (Z := {w ∈ (S ∪ Q₁ ∪ primes K.toSubgroup Q) \ E.P | TrivOn χ w.D}) (u := fun i => (Q i).w)
        ⟨fun i => ⟨⟨.inr (new.isReps.mem i), fun a => (new.deep i).moving.not_mem_pPlaces (E.P_subset a)⟩,
          (h.trivOn_iff (new.not_mem i) (fQ i)).2 (h.eq_one (t i))⟩, fun w hw => new.isReps.surj w (ln w hw.1.1 hw.2), new.inj⟩).trans (Fintype.card_fin n)
      rw [hn] at h1 h2
      have ev : ∀ {χ : K.toSubgroup →* κˣ} {F : ∀ T, Iwasawa W (Cl K.toSubgroup T)} {c}, IsCh S χ → Lead n (germ F (S ∪ Q₁ ∪ primes K Q) χ) c →
          ∀ l, pt W S χ (Λ l (F _)) = PolyFn.ev l c := fun h ld l => by
        rw [hΛ, ← ld.coeff, germ, (h.mono hT k).smooth.ev_coeff, ← h.pt_lower hT k, ← map_ser, coeff_map, AlgHom.coe_toRingHom]
      have hσ := DFunLike.congr_fun ((h.pow b).eq_pt ((pt W S χ).comp σ) fun g => by
        obtain ⟨g', e⟩ := toCl_surjective _ _ (pw _ r (toCl _ S g))
        rw [AlgHom.comp_apply, push_of, eq_add_of_sub_eq hr, padicPow_add₂, padicPow_mul₂, padicPow_natCast₃, padicPow_natCast₃, ← e, ← map_pow, ← map_pow, ← map_mul, h.pt_of,
          map_mul, map_pow, apply_pow_orderOf]; simp)
      replace hσ := fun x => (AlgHom.comp_apply (pt W S χ) σ x).symm.trans (hσ x)
      simp only [map_sub, map_mul, hσ, ev h h1, ev (h.pow b) h2, hz, AlgHom.commutes]; ring
  obtain ⟨e, he, e1⟩ := hl' _ (H.sys K le_rfl)
  obtain ⟨e', -, e2⟩ := hl' _ (isSys_xi W H.odd H.le)
  rw [e1, e2, hl, map_mul] at cross
  exact cross_dvd P cross (fun h => (pr.prod_mem_iff.1 h).elim fun i h => gP i h.2) he (by rwa [Ideal.mem_comap] at hc)

variable [FaithfulSMul W κ]

theorem Zeta.dvd_step (H : Zeta E K κ Θ) (mu : ∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1) {a : ℤ_[p]ˣ} (am : Ample K.toSubgroup T)
    (dn : DenseExp E K κ Θ a T) (prim : IsPrimitive (xi W E K T))
    (rich : ∃ g h : K.toSubgroup, eps p g = 1 ∧ eps p h = 1 ∧ Indep p (toCl _ T g) (toCl _ T h))
    (ih : ∀ w ∈ T, w ∉ pPlaces p → ¬ w.IsDeep K → push W (pw _ (a : ℤ_[p])) (xi W E K (T \ w.prime K)) ∣ Θ K (T \ w.prime K)) :
    push W (pw _ (a : ℤ_[p])) (xi W E K T) ∣ Θ K T := by
  have := zpFinite am.level
  have := IsDomain.of_faithfulSMul W κ
  have := (algebraMap W κ).charZero
  refine dvd_of_primes (IsPrimitive.of_push (pw _ ((a⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) (by rwa [push_padicPow_inv_cancel])).mem_nonZeroDivisors fun P pr np => ?_
  have two : ∀ {r : K.toSubgroup → Prop} (e : _ ≃+* _), (∃ g h, r g ∧ r h ∧ Indep p (toCl _ T g) (toCl _ T h)) →
      ∃ g, r g ∧ e (1 - of W (toCl _ T g)) ∉ P := fun e ⟨g, h, a, b, i⟩ => by
    by_contra! n; exact np _ (n g a) _ (n h b) ((i.regPair W).map e)
  by_cases! reg : ∀ w ∈ T, ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ 1 - of W (toCl _ T g) ∉ P
  · refine H.dvd_at am.level dn P reg (fun w hw => ?_) (two (.refl _) rich)
    obtain ⟨d, hd⟩ := exists_dagger W mu am.level
    obtain ⟨g, hg, n⟩ := two (d.toRingEquiv.trans (.ofBijective (push W (pw _ (a : ℤ_[p])))
      (Function.bijective_iff_has_inverse.2 ⟨_, push_padicPow_inv_cancel a, push_padicPow_inv_cancel a⁻¹⟩))) (am.pair w (am.level.pPlaces_subset hw) (.inl hw))
    refine ⟨g, hg, fun h => n (P.mem_of_dvd (map_dvd (push W _) ⟨-of W (toCl _ T g)⁻¹, ?_⟩) h)⟩
    change d _ = _
    rw [map_sub, hd, mul_neg, sub_mul, ← map_mul (of W)]; simp
  obtain ⟨w, hw, t⟩ := reg
  obtain ⟨w1, w2⟩ := not_or.1 fun h => (two (.refl _) (am.pair w hw h)).elim fun g k => k.2 (t g k.1)
  have t' : ∀ v ∈ T \ (T \ w.prime K), ∀ x ∈ v.D ⊓ K, 1 - of W (cl K.toSubgroup T x) ∈ P := fun v hv x hx => by
    obtain ⟨g, hg, rfl⟩ : v ∈ w.prime K := by_contra fun h => hv.2 ⟨hv.1, h⟩
    simpa [cl_of_mem hx.2] using t ((⟨g, hg⟩ : K.toSubgroup)⁻¹ * ⟨x, hx.2⟩ * ⟨g, hg⟩) (Place.mem_D_smul.1 hx.1)
  have hU := (am.sdiff w1 w2).level
  have nw : w ∉ T \ w.prime K := fun h => h.2 (w.mem_prime_self _)
  have := zpFinite hU
  let π := Cl.map (le_refl K.toSubgroup) (Set.diff_subset (s := T) (t := w.prime K))
  have : Fintype π.toMonoidHom.ker := @Fintype.ofFinite _ (finite_ker am.level w1 w2)
  have le : RingHom.ker (push W π) ≤ P := by
    rw [ker_push, show {g | π g = 1} = (π.toMonoidHom.ker : Set _) from rfl, Cl.ker_map, augIdeal_topologicalClosure, augIdeal, Ideal.span_le]
    rintro _ ⟨_, ⟨v, hv, x, hx, rfl⟩, rfl⟩
    simpa using P.neg_mem (t' v hv x ⟨v.I_le_D hx.1, hx.2⟩)
  refine ⟨∑ n : π.toMonoidHom.ker, of W n.1, fun h => ?_, ?_⟩
  · obtain ⟨v, hv, φ, l, hφ, hl⟩ := am.reach _ hU ⟨Set.diff_subset, fun h => nw (h hw)⟩
    refine np _ (by simpa using t' v hv φ ⟨hφ.mem_D, φ.2⟩) _ ((P.sub_mem_iff_left h).1 (le ?_))
      (regPair_const (l := l.comp π) (g := toCl _ T φ) (by simpa [π] using hl) (Nat.cast_ne_zero.2 (Fintype.card_ne_zero (α := π.toMonoidHom.ker))))
    have : ∀ n : π.toMonoidHom.ker, π n.1 = 1 := fun n => n.2
    simp only [RingHom.mem_ker, map_sub, map_sum, push_of, this, map_natCast, map_one, sum_const, nsmul_one]
    exact sub_self _
  obtain ⟨φ, hφ⟩ := w.exists_isFrob K
  have nr := fun {F : ∀ T, Iwasawa W (Cl K.toSubgroup T)} (hF : IsSys F) => hF.lower_prod (T := T) hU (v := fun _ : Unit => w) (fun _ => nw) (by simp)
    (φ := fun _ => ⟨φ, hφ.mem⟩) (fun _ => hφ) {()} (by rw [set_biUnion_singleton, Set.diff_union_of_subset (prime_subset am.level.stable hw)]) Set.diff_subset
  obtain ⟨q, hq⟩ := (nr ((isSys_xi W H.odd H.le).pw a)).dvd.trans ((mul_dvd_mul_left _ (ih w hw w1 w2)).trans (nr (H.sys K le_rfl)).symm.dvd)
  obtain ⟨q, rfl⟩ := lower_surjective am.level hU Set.diff_subset q
  have kill : RingHom.ker (push W π) ≤ LinearMap.ker (LinearMap.mulLeft (Iwasawa W (Cl K.toSubgroup T)) (∑ n : π.toMonoidHom.ker, of W n.1)) := by
    rw [ker_push, augIdeal, Ideal.span_le]
    rintro _ ⟨g, hg, rfl⟩
    change _ * (_ - _) = (0 : Iwasawa W _)
    rw [mul_sub, mul_one, sub_eq_zero, sum_mul]
    exact Fintype.sum_equiv (Equiv.mulRight ⟨g, hg⟩) _ _ fun _ => (map_mul _ _ _).symm
  have : (∑ n : π.toMonoidHom.ker, of W n.1) * (Θ K T - push W (pw _ (a : ℤ_[p])) (xi W E K T) * q) = 0 :=
    kill (by rw [RingHom.mem_ker, map_sub, map_mul, sub_eq_zero]; exact hq)
  exact ⟨(∑ n : π.toMonoidHom.ker, of W n.1) * q, by linear_combination this⟩

theorem Pole.associated {θ : Iwasawa W (Cl K.toSubgroup T)} (h : Pole E θ) (hT : IsLevel K T) (σ : Cl K.toSubgroup T →ₜ* Cl K.toSubgroup T)
    (ex : ¬ X ^ nTriv E T (1 : K.toSubgroup →* κˣ) ∣ germ (xi W E K) T (1 : _ →* κˣ)) (d : push W σ (xi W E K T) ∣ θ) :
    Associated θ (push W σ (xi W E K T)) := by
  have := zpFinite hT
  obtain ⟨q, rfl⟩ := d
  obtain ⟨u, h⟩ := h
  choose c h1 h2 using h
  refine associated_mul_unit_left _ _ ((Iwasawa.isUnit_iff q).2 (by_contra fun n => ex ?_))
  have e : ∀ l, u * c l = c (l.comp σ) * aug W _ q := fun l => (h2 l).unique (by
    rw [map_mul, ser_push, show (aug W _).comp (push W σ) = aug W _ from AlgHom.ext (aug_push σ)]
    simpa using (h1 (l.comp σ)).mul (.zero (ser (aug W _) l q)))
  have : Ideal.span (Set.range c) = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ (IsNoetherian.noetherian _)
    (Ideal.span_le.2 (Set.range_subset_iff.2 fun l => (Ideal.unit_mul_mem_iff_mem _ u.isUnit).1 (by
      rw [e, mul_comm]; exact Submodule.smul_mem_smul (I := IsLocalRing.maximalIdeal W) n (Ideal.subset_span ⟨_, rfl⟩))))
    (IsLocalRing.maximalIdeal_le_jacobson _)
  refine X_pow_dvd_iff.2 fun i hi => PolyFn.ext fun l => ?_
  rw [nTriv_one] at hi
  rw [germ, (IsCh.one hT).smooth.ev_coeff, ser_one hT, coeff_map]
  obtain rfl | lt := (Nat.le_sub_one_of_lt hi).eq_or_lt
  · rw [(h1 l).coeff, Ideal.span_eq_bot.1 this _ ⟨l, rfl⟩]; simp
  · rw [(lead_iff.1 (h1 l)).1 i lt]; simp

end ArtinSoluble.C
