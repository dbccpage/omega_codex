import Gln.ArtinConjecture.AllFields.RigidSpaces.Stalk
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
noncomputable section
namespace ArtinAllFields.Top.Gen
open ArtinSoluble CA IsLocalRing
variable {p : ℕ} [Fact p.Prime] {O A R : Type} [CommRing O] [CommRing A] [CommRing R]

theorem charP_residue [IsLocalRing R] (h : (p : R) ∈ maximalIdeal R) : CharP (ResidueField R) p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).2 (by rwa [← map_natCast (residue R), residue_eq_zero_iff])

variable (O) in
theorem etale_coef [IsCoef p O] : PEtale p (Int.castRingHom O) := by
  have k (a : O) : (p : O) ∣ a ↔ residue O a = 0 := by rw [residue_eq_zero_iff, IsCoef.maximalIdeal_eq, Ideal.mem_span_singleton]
  have hp : p.Prime := Fact.out
  refine .of_perfect (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 hp.ne_zero)) (fun a h => ?_) fun a => ?_
  · rw [k, map_pow] at h
    exact (k a).2 ((pow_eq_zero_iff hp.ne_zero).1 h)
  · obtain ⟨b, h⟩ := IsAlgClosed.exists_pow_nat_eq (residue O a) hp.pos
    obtain ⟨b, rfl⟩ := residue_surjective b
    exact ⟨b, by rw [k, map_sub, map_pow, h, sub_self]⟩

variable (O) in
theorem exists_over [IsCoef p O] [IsCNL A] [Finite (ResidueField A)] (hp : (p : A) ∈ maximalIdeal A) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (_ : FFinite p B) (φ : A →+* B) (ι : O →+* B),
      IsLocalHom φ ∧ IsLocalHom ι ∧ φ.Flat ∧ PEtale p φ := by
  have := charP_residue hp
  have := charP_residue (R := O) (IsCoef.maximalIdeal_eq.ge (Ideal.mem_span_singleton_self _))
  have := FFinite.of_completeNoetherianLocal p A
  have c : ResidueField A →+* ResidueField O :=
    let _ := ZMod.algebra (ResidueField A) p
    let _ := ZMod.algebra (ResidueField O) p
    (IsAlgClosed.lift (R := ZMod p)).toRingHom
  obtain ⟨B, _, φ, r, h, e⟩ := exists_isStalk p (c.comp (residue A))
  have := h.cnl
  obtain ⟨ι, ⟨-, e'⟩, -⟩ := Stalk.lift (etale_coef O) h.surj (Int.castRingHom B) (residue O) (Subsingleton.elim _ _)
  have : IsLocalHom (r.comp φ) := e ▸ RingHom.isLocalHom_comp _ _
  have : IsLocalHom (r.comp ι) := e' ▸ inferInstance
  exact ⟨B, _, h.cnl, Stalk.isFFinite p h.surj, φ, ι, isLocalHom_of_comp _ r, isLocalHom_of_comp _ r, h.flat, h.etale⟩

theorem exists_at [IsNoetherianRing A] [FFinite p A] (P : Ideal A) [P.IsPrime] (hp : (p : A) ∈ P) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsCNL R) (_ : FFinite p R) (f : A →+* R), f.Flat ∧ PEtale p f ∧ (maximalIdeal R).comap f = P := by
  obtain ⟨K, _, _, x, rfl⟩ : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (x : A →+* K), RingHom.ker x = P :=
    ⟨AlgebraicClosure P.ResidueField, inferInstance, inferInstance, (algebraMap P.ResidueField _).comp (algebraMap A _),
      (RingHom.ker_comp_of_injective _ (RingHom.injective _)).trans P.ker_algebraMap_residueField⟩
  have : CharP K p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa using hp)
  obtain ⟨R, _, f, r, h, rfl⟩ := exists_isStalk p x
  have := h.cnl
  exact ⟨R, _, h.cnl, Stalk.isFFinite p h.surj, f, h.flat, h.etale, by rw [← ker_eq_maximalIdeal r h.surj]; rfl⟩

theorem exists_below {f : A →+* R} (h : f.Flat) (Q : Ideal R) [Q.IsPrime] (J : Ideal A) [J.IsPrime] (le : J ≤ Q.comap f) :
    ∃ Q' : Ideal R, Q'.comap f = J := by
  algebraize [f]
  obtain ⟨Q', -, -, e⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := J) (q := Q.under A) Q le
  exact ⟨Q', e.over.symm⟩

variable (O) in
theorem exists_stalk [IsCoef p O] [IsCNL A] [Finite (ResidueField A)] (P : Ideal A) [hP : P.IsPrime] (hp : (p : A) ∈ P)
    (s : Finset A) (hs : Ideal.span s = P) (ht : s.card ≤ P.height) :
    ∃ (B R : Type) (_ : CommRing B) (_ : IsCNL B) (_ : CommRing R) (_ : IsCNL R) (_ : IsDomain R) (φ : A →+* B) (ι : O →+* B) (f : B →+* R),
      IsLocalHom φ ∧ IsLocalHom ι ∧ (f.comp φ).Flat ∧ (maximalIdeal R).comap (f.comp φ) = P := by
  obtain ⟨B, _, _, _, φ, ι, lφ, lι, fl, et⟩ := exists_over O (le_maximalIdeal hP.ne_top hp)
  obtain ⟨Q, _, hQ⟩ : ∃ Q : Ideal B, Q.IsPrime ∧ Q.comap φ = P := by
    algebraize [φ]
    have : IsLocalHom (algebraMap A B) := lφ
    have : Module.FaithfullyFlat A B := .of_flat_of_isLocalHom
    obtain ⟨Q, h, e⟩ := P.exists_isPrime_liesOver_of_faithfullyFlat (B := B)
    exact ⟨Q, h, e.over.symm⟩
  obtain ⟨R, _, _, _, f, fl', et', rfl⟩ := exists_at (p := p) Q (by simpa [← hQ] using hp)
  refine ⟨B, R, _, ‹_›, _, ‹_›, ?_, φ, ι, f, lφ, lι, fl.comp fl', hQ⟩
  have := FFinite.of_completeNoetherianLocal p A
  have u (a : P.primeCompl) : IsUnit (f.comp φ a) := not_not.1 fun h => a.2 (hQ.le h)
  obtain ⟨g, e⟩ : ∃ g : Localization.AtPrime P →+* R, g.comp (algebraMap A _) = f.comp φ := ⟨_, IsLocalization.lift_comp u⟩
  have : IsLocalHom g := ((local_hom_TFAE g).out 4 1).1 (by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap, Ideal.comap_comap, e]; exact hQ.ge)
  have eg : PEtale p g := .of_comp (e ▸ et'.comp et) (Stalk.etale_loc P.primeCompl)
  have : IsRegularLocalRing R := (eg.regular_iff (by simpa using hQ.ge hp)).2 <| .of_spanFinrank_maximalIdeal_le _ <| by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P, ← Localization.AtPrime.map_eq_maximalIdeal]
    have h : P.spanFinrank ≤ s.card := hs ▸ (Submodule.spanFinrank_span_le_ncard_of_finite s.finite_toSet).trans (by simp)
    exact WithBot.coe_le_coe.2 (le_trans (Nat.cast_le.2 ((Ideal.spanFinrank_map_le_of_fg _ ⟨s, hs⟩).trans h)) ht)
  exact RegularLocalRings.isDomain R

theorem local_of_finite [IsLocalRing A] [IsLocalRing R] {j : A →+* R} (h : j.Finite) : IsLocalHom j :=
  ((local_hom_TFAE j).out 5 1).1 (eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' j h.to_isIntegral _))

theorem local_ofChr {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [PComplete p O] [IsCNL R]
    (hp : (p : R) ∈ maximalIdeal R) (ι : O →+* R) [IsLocalHom ι] {δ : Γ →* Rˣ} (h : ∀ a, (δ a).1 - 1 ∈ maximalIdeal R) :
    IsLocalHom (Pt.ofChr ι δ) ∧ (Pt.ofChr ι δ).chr = δ := by
  have c := Pt.chr_ofChr ι (η := δ) ⟨_, inferInstance, hp, h⟩
  refine ⟨⟨fun μ u => (Iwasawa.isUnit_iff μ).2 (.of_map ι _ (not_not.1 fun m => ?_))⟩, c⟩
  have le : (RingHom.ker (Iwasawa.aug O Γ)).map (Pt.ofChr ι δ) ≤ maximalIdeal R := by
    rw [Iwasawa.ker_aug, Pt.map_augIdeal, c, Ideal.span_le]
    rintro _ ⟨a, -, rfl⟩; exact h a
  have := le (Ideal.mem_map_of_mem _ (x := μ - algebraMap O _ (Iwasawa.aug O Γ μ)) (by simp))
  rw [map_sub, Pt.ofChr_algebraMap] at this
  exact (Submodule.sub_mem_iff_left (maximalIdeal R) m).1 this u

section
variable {ι G : Type} (y : G → Matrix ι ι R)

theorem map_span {g : R →+* A} (hg : Function.Surjective g) {m} :
    m ∈ Submodule.span A (.range fun a => (y a).map g) ↔ ∃ m' ∈ Submodule.span R (.range y), m'.map g = m := by
  have : RingHomSurjective g := ⟨hg⟩
  let L : Matrix ι ι R →ₛₗ[g] Matrix ι ι A := ⟨⟨(·.map g), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩
  have := Submodule.map_span L (.range y)
  rw [← Set.range_comp] at this
  exact SetLike.ext_iff.1 this.symm m

theorem span_of_residue [IsLocalRing R] [Fintype ι] [DecidableEq ι]
    (h : Submodule.span (ResidueField R) (.range fun a => (y a).map (residue R)) = ⊤) : Submodule.span R (.range y) = ⊤ := by
  refine top_unique (Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top (maximalIdeal_le_jacobson _) fun m _ => ?_)
  obtain ⟨m', a, e⟩ := (map_span y residue_surjective (m := m.map (residue R))).1 (h.ge trivial)
  rw [← add_sub_cancel m' m, Matrix.matrix_eq_sum_single (m - m')]
  refine Submodule.add_mem_sup a (sum_mem fun i _ => sum_mem fun k _ => ?_)
  have : (m - m') i k ∈ maximalIdeal R := Ideal.Quotient.eq.1 (congrFun₂ e i k).symm
  simpa using Submodule.smul_mem_smul this (Submodule.mem_top (x := Matrix.single i k (1 : R)))
end

theorem exists_jump {H : Type} [CommGroup H] (U : Subgroup H) {n : ℕ} {I : Finset (Fin (n + 1))} (h0 : 0 < I.card) (h1 : I.card < n + 1) :
    ∃ j : Fin n, ∀ {M : Type} [CommGroup M] (d : (Fin (n + 1) → H) →* M), (∀ a ∈ U, d (fun _ => a) = 1) →
      (∀ l ≠ j, ∀ a ∈ U, d (fun i => if l.succ ≤ i then a else 1) = 1) → (∀ a ∈ U, d (fun i => if i ∈ I then a else 1) = 1) →
      ∀ a ∈ U, d (fun i => if j.succ ≤ i then a else 1) = 1 := by
  obtain ⟨j, hj⟩ : ∃ j : Fin n, ¬ (j.succ ∈ I ↔ j.castSucc ∈ I) := not_forall.1 fun h => by
    have k (i) : i ∈ I ↔ 0 ∈ I := Fin.inductionOn i .rfl fun j => (h j).trans
    obtain ⟨i, hi⟩ := Finset.card_pos.1 h0
    simp [Finset.eq_univ_of_forall fun l => (k l).2 ((k i).1 hi)] at h1
  refine ⟨j, fun d c o h a ha => ?_⟩
  have dec (e : Fin (n + 1) → H) : e = (fun _ => e 0) * ∏ l : Fin n, fun i => if l.succ ≤ i then e l.succ / e l.castSucc else 1 := by
    ext i
    rw [Pi.mul_apply, Finset.prod_apply, ← Finset.prod_filter]
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have : ({l | l.succ ≤ i.succ} : Finset (Fin n)) = insert i ({l | l.succ ≤ i.castSucc} : Finset (Fin n)) := by
        ext l; simp; omega
      rw [this, Finset.prod_insert (by simp), mul_left_comm, ← ih, div_mul_cancel]
  have key (e : Fin (n + 1) → H) (m : ∀ i, e i ∈ U) (z : d e = 1) : d (fun i => if j.succ ≤ i then e j.succ / e j.castSucc else 1) = 1 := by
    rwa [dec e, map_mul, c _ (m 0), one_mul, map_prod, Fintype.prod_eq_single j fun l ne => o l ne _ (div_mem (m _) (m _))] at z
  have k (a) (ha : a ∈ U) := key _ (fun i => by split_ifs; exacts [ha, one_mem _]) (h a ha)
  by_cases m : j.succ ∈ I
  · simpa [m, show j.castSucc ∉ I by simpa [m] using hj] using k a ha
  · simpa [m, show j.castSucc ∈ I by simpa [m] using hj] using k _ (inv_mem ha)

end ArtinAllFields.Top.Gen
