import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.SelmerMatrix
import Gln.ArtinConjecture.AllFields.BaseChange.ConicCount.RegularSequences
import Gln.ArtinConjecture.AllFields.BaseChange.ConicCount.IwasawaDerivations
import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.Arc
noncomputable section
namespace ArtinAllFields.BaseChange₃.AuxiliaryPrimeTowers
open ArtinSoluble Iwasawa Fld IsLocalRing
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {A R R' Ω : Type} [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R]
  [CommRing R'] [Algebra A R'] [Field Ω] [Algebra A Ω] {w : Place p} {Z : Set (Place p)}
set_option linter.unusedSectionVars false
variable {ι σ : Type} [Fintype ι] {x : S.Λ →+* Ω}

theorem indep_iff {M : ι → σ → Ω} : LinearIndependent Ω M ↔ ∀ c : ι → Ω, (∀ s, ∑ i, c i * M i s = 0) → ∀ i, c i = 0 := by
  simp only [Fintype.linearIndependent_iff, funext_iff, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]

theorem tors_le [CharP Ω p] (x : S.Λ →+* Ω) : tors ℤ_[p] S.LevelClassGroup ≤ RingHom.ker x := augIdeal_le.2 <| (ConicCount.onto S).forall.2 fun _ h =>
  let ⟨m, m0, e⟩ := IsOfFinOrder.exists_pow_eq_one h
  sub_mem_ker.2 (chi_eq_one_of_pow m0.ne' (by rw [chi_apply, ← map_pow, ← map_pow, e]; simp))

theorem height_lt {π : R →+* R'} (su : Function.Surjective π) {P : Ideal R} [P.IsPrime] (lt : P < RingHom.ker π) (Q : Ideal R') [Q.IsPrime] :
    Q.height + 1 ≤ (Q.comap π).height := by
  have := Order.height_le_height_apply_of_strictMono (fun q : WithBot (PrimeSpectrum R') => Option.elim q (⟨P, ‹_›⟩ : PrimeSpectrum R) (PrimeSpectrum.comap π))
    (WithBot.strictMono_iff.2 ⟨π.strictMono_comap_of_surjective su, fun q => lt.trans_le (Ideal.ker_le_comap π)⟩) (WithBot.some ⟨Q, ‹_›⟩)
  rwa [Order.height_coe_withBot, ← PrimeSpectrum.height_eq_orderHeight, ← PrimeSpectrum.height_eq_orderHeight] at this

theorem exists_fibre (S : F.Lev) : ∃ (B : Type) (_ : CommRing B) (_ : IsRegularLocalRing B) (π : S.Λ →+* B),
    Function.Surjective π ∧ RingHom.ker π = tors ℤ_[p] S.LevelClassGroup ⊔ Ideal.span {(p : S.Λ)} := by
  have su := mapCoeff_surjective (G := S.LevelClassGroup) (ZMod.ringHom_surjective (PadicInt.toZMod (p := p)))
  refine ⟨_, _, ConicCount.regular_quot (ZMod p) S.LevelClassGroup, (Ideal.Quotient.mk _).comp _, Ideal.Quotient.mk_surjective.comp su, ?_⟩
  have e : tors (ZMod p) S.LevelClassGroup = (tors ℤ_[p] S.LevelClassGroup).map (mapCoeff S.LevelClassGroup PadicInt.toZMod) := by
    simp only [tors, augIdeal, Ideal.map_span, Set.image_image, map_sub, map_one, mapCoeff_of]
  rw [← RingHom.comap_ker, Ideal.mk_ker, e, Ideal.comap_map_of_surjective' _ su, ker_mapCoeff _ (IsNoetherian.noetherian _), PadicInt.ker_toZMod,
    PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast]

theorem lt_height [CharP Ω p] {μ : ι → S.Λ} (h : ∀ c : ι → Ω, (∀ η ∈ S.homs ℤ_[p], ∑ i, c i * dv x η (μ i) = 0) → ∀ i, c i = 0)
    {𝔮 : Ideal S.Λ} [𝔮.IsPrime] (le : 𝔮 ≤ RingHom.ker x) (hp : (p : S.Λ) ∈ 𝔮) (hμ : ∀ i, μ i ∈ 𝔮) : Fintype.card ι < 𝔮.height := by
  obtain ⟨B, _, _, π, su, k⟩ := exists_fibre S
  have : IsRegularRing B := RegularLocalRings.isRegularRing _
  have pk := k.ge (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have : CharP B p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa using pk)
  have kq : RingHom.ker π ≤ 𝔮 := k ▸ sup_le (by obtain ⟨_, _, _, y, rfl⟩ := exists_point 𝔮 ‹_› hp; exact tors_le y) ((Ideal.span_singleton_le_iff_mem _).2 hp)
  obtain ⟨Q, _, rfl⟩ : ∃ Q : Ideal B, Q.IsPrime ∧ Q.comap π = 𝔮 :=
    ⟨_, Ideal.map_isPrime_of_surjective su kq, by rwa [Ideal.comap_map_of_surjective' _ su, sup_eq_left]⟩
  have der (η : S.homs ℤ_[p]) : ∃ D : Derivation ℤ B B, ∀ a, D (π a) = π (mulBy η.1 a) := by
    have d := dir_hom η.2
    obtain ⟨y, y1, y2⟩ := exists_dual (fun _ : Unit => d) 1 π
    obtain ⟨z, hz⟩ : ∃ z : B →+* DualNumber B, ∀ a, z (π a) = y a := ⟨π.liftOfSurjective su ⟨y, k ▸ sup_le (augIdeal_le.2 <| (ConicCount.onto S).forall.2 fun g h =>
      sub_mem_ker.2 (TrivSqZeroExt.ext ((y1 _).trans (sub_mem_ker.1 (k.ge (Ideal.mem_sup_left (of_sub_one_mem_augIdeal h)))))
        (by simp [chi_apply, y2, derivationCombination, pointDerivative_of π d.fn, bar, Probe.hom_tors η.2 h])))
      ((Ideal.span_singleton_le_iff_mem _).2 (by rw [RingHom.mem_ker, map_natCast]; ext <;> simp))⟩, π.liftOfRightInverse_comp_apply _ _ _⟩
    refine ⟨.mk' (AddMonoidHom.mk' (fun b => (z b).snd) (by simp)).toIntLinearMap (su.forall₂.2 fun a b => by simp [hz, y1, mul_comm]), fun a => ?_⟩
    simp [hz, y2, derivationCombination, mulBy_eq π d.fn]
  choose D hD using der
  have := ConicCount.regular_quot ℤ_[p] S.LevelClassGroup
  have : (tors ℤ_[p] S.LevelClassGroup).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).1 (RegularLocalRings.isDomain _)
  refine (ENat.add_one_le_iff (ENat.coe_ne_top _)).1 (le_trans (add_le_add (card_le_height D (𝔓 := Q) (f := fun i => π (μ i)) hμ ?_) le_rfl)
    (height_lt su (P := tors ℤ_[p] S.LevelClassGroup) (SetLike.lt_iff_le_and_exists.2 ⟨k ▸ le_sup_left, _, pk, fun h => ?_⟩) Q))
  · simp only [hD]
    refine linearIndependent_of_ker_le (x := x) (y := (algebraMap B _).comp π) (M := fun i (η : S.homs ℤ_[p]) => mulBy η.1 (μ i))
      (by rwa [← RingHom.comap_ker, Ideal.ker_algebraMap_residueField]) (indep_iff.2 fun c k => h c fun η m => ?_)
    simpa only [mulBy_eq x (dir_hom m).fn] using k ⟨η, m⟩
  · have : tors ℤ_[p] S.LevelClassGroup ≤ RingHom.ker (aug _ _) := augIdeal_le.2 (by simp)
    simpa [NeZero.ne p] using this h

variable {n : ℕ} {D : Matrix (Fin n) (Fin n) S.Λ}

variable (x D) in
def Versal : Prop := ∀ M : Matrix (Fin n) (Fin n) Ω, D.map x * M = 0 → M * D.map x = 0 → (∀ η ∈ S.homs ℤ_[p], (M * D.map (dv x η)).trace = 0) → M = 0

theorem Versal.of_le [CharP Ω p] (h : Versal x D) {Ω' : Type} [Field Ω'] [CharP Ω' p] {y : S.Λ →+* Ω'} (le : RingHom.ker y ≤ RingHom.ker x) : Versal y D := by
  suffices ∃ (σ : Type) (N : Fin n × Fin n → σ → S.Λ), ∀ (Ω : Type) [Field Ω] [CharP Ω p] (x : S.Λ →+* Ω), Versal x D ↔ LinearIndependent Ω fun i s => x (N i s) from
    let ⟨_, _, k⟩ := this; (k _ y).2 (linearIndependent_of_ker_le le ((k _ x).1 h))
  refine ⟨(Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ S.homs ℤ_[p], fun i => Sum.elim (fun a => if i.2 = a.2 then D a.1 i.1 else 0)
    (Sum.elim (fun a => if i.1 = a.1 then D i.2 a.2 else 0) fun η => mulBy η.1 (D i.2 i.1)), fun Ω _ _ x => ?_⟩
  rw [indep_iff]
  refine (((Equiv.curry _ _ _).trans Matrix.of).forall_congr fun c => ?_).symm
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, fun η : S.homs ℤ_[p] => mulBy_eq x (dir_hom η.2).fn]
  simp [← Matrix.ext_iff, Matrix.mul_apply, Matrix.trace, Fintype.sum_prod_type, apply_ite x, mul_comm]

theorem Versal.smooth [CharP Ω p] (h : Versal x D) (hx : x D.det = 0) (k : ∀ η ∈ S.homs ℤ_[p], dv x η D.det = 0) : 4 < (RingHom.ker x).height := by
  have := RingHom.ker_isPrime x
  have adj : ∀ i j, D.adjugate i j ∈ RingHom.ker x := congrFun₂ <| h (D.adjugate.map x) (by rw [← Matrix.map_mul, D.mul_adjugate]; ext; simp [hx])
    (by rw [← Matrix.map_mul, D.adjugate_mul]; ext; simp [hx]) fun η m => by
      simpa [derivationCombination, k η m, Fintype.sum_prod_type_right, Matrix.trace, Matrix.mul_apply] using (derivationCombination_det (D := D) (fun _ : Unit => dir_hom m) 1 x).symm
  have two {D : Matrix (Fin n) (Fin n) S.Λ} (hx : x D.det = 0) (adj : ∀ i j, D.adjugate i j ∈ RingHom.ker x) :
      ∃ b : Matrix (Fin 2) (Fin n) S.Λ, D.map x * bᵀ.map x = 0 ∧ ∀ {m} (G : Matrix (Fin m) (Fin 2) Ω), G * b.map x = 0 → G = 0 := by
    obtain ⟨b, li, hb⟩ := Near.exists_two_ker_lift (𝔓 := RingHom.ker x) hx adj
    have := indep_iff.1 (linearIndependent_of_ker_le (y := x) (Ideal.ker_algebraMap_residueField _).ge li)
    exact ⟨.of b, by rw [← Matrix.map_mul]; exact Matrix.ext fun i a => hb a i, fun G e => Matrix.ext fun i => this (G i) (congrFun₂ e i)⟩
  obtain ⟨b, hb, lb⟩ := two hx adj
  obtain ⟨c, hc, lc⟩ := two (D := Dᵀ) (by simpa) fun i j => by rw [← Matrix.adjugate_transpose]; exact adj j i
  rw [Matrix.transpose_map, Matrix.transpose_map, ← Matrix.transpose_mul, Matrix.transpose_eq_zero] at hc
  have z : (c * D * bᵀ).map x = 0 := by rw [Matrix.map_mul, Matrix.map_mul, hc, Matrix.zero_mul]
  refine lt_height (x := x) (μ := fun a : Fin 2 × Fin 2 => (c * D * bᵀ) a.2 a.1) (fun g hg a => ?_) le_rfl (by simp) fun a => congrFun₂ z _ _
  let G := Matrix.of g.curry
  have := lc _ (h (bᵀ.map x * G * c.map x) (by simp [← Matrix.mul_assoc, hb]) (by simp [Matrix.mul_assoc, hc]) fun η m => by
    have leib {i j k} (X : Matrix (Fin i) (Fin j) S.Λ) (Y : Matrix (Fin j) (Fin k) S.Λ) :
        (X * Y).map (dv x η) = X.map x * Y.map (dv x η) + X.map (dv x η) * Y.map x := Matrix.ext fun _ _ =>
      (map_sum (AddMonoidHom.mk' _ (dv_add_right x (dir_hom m).fn)) _ _).trans (by simp [(dir_hom m).mul, Finset.sum_add_distrib, Matrix.mul_apply])
    have : (G * (c * D * bᵀ).map (dv x η)).trace = 0 := (Fintype.sum_prod_type _).symm.trans (hg η m)
    rw [leib, leib, Matrix.map_mul, hc] at this
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simpa [Matrix.add_mul, Matrix.mul_assoc, hb] using this)
  exact congrFun₂ (lb Gᵀ (by rwa [← Matrix.transpose_eq_zero, Matrix.transpose_mul] at this)) a.2 a.1

open Module LinearMap in
theorem eq_zero_of_traces {D M : Matrix (Fin n) (Fin n) Ω} (Y : ι → Matrix (Fin n) (Fin n) Ω) (card : finrank Ω (ker D.mulVecLin) ^ 2 ≤ Fintype.card ι)
    (h : ∀ r : ι → Ω, (∀ v, D *ᵥ v = 0 → ∃ v', D *ᵥ v' = (∑ i, r i • Y i) *ᵥ v) → r = 0) (h1 : D * M = 0) (h2 : M * D = 0)
    (h3 : ∀ i, (M * Y i).trace = 0) : M = 0 := by
  let Φ : Matrix (Fin n) (Fin n) Ω →ₗ[Ω] ker D.mulVecLin →ₗ[Ω] _ ⧸ range D.mulVecLin :=
    (Matrix.toLin'.toLinearMap.compl₂ (Submodule.subtype _)).compr₂ (Submodule.mkQ _)
  have z {X} (k : Φ X = 0) v (hv : D *ᵥ v = 0) : ∃ v', D *ᵥ v' = X *ᵥ v := (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun k ⟨v, hv⟩)
  have inj : Function.Injective (Φ ∘ₗ Fintype.linearCombination Ω Y) := (injective_iff_map_eq_zero _).2 fun r k => h r (z k)
  have su : range (Φ ∘ₗ Fintype.linearCombination Ω Y) = ⊤ := Submodule.eq_of_le_of_finrank_le le_top (by
    rw [finrank_range_of_inj inj, finrank_top, finrank_linearMap, finrank_fintype_fun_eq_card]
    have := D.mulVecLin.finrank_range_add_finrank_ker
    have := (range D.mulVecLin).finrank_quotient_add_finrank
    nlinarith)
  refine Matrix.ext_iff_trace_mul_right.2 fun X => ?_
  obtain ⟨r, hr⟩ := range_eq_top.1 su (Φ X)
  have : M * (X - ∑ i, r i • Y i) * M = 0 := Matrix.ext_iff_mulVec.2 fun v => by
    obtain ⟨v', e⟩ := z (X := X - ∑ i, r i • Y i) (by rw [map_sub, ← hr]; exact sub_self _) (M *ᵥ v) (by simp [h1])
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← e]; simp [h2]
  simpa [mul_sub, Finset.mul_sum, h3] using
    (Matrix.isNilpotent_trace_of_isNilpotent (M := M * (X - ∑ i, r i • Y i)) ⟨2, by rw [sq, ← mul_assoc, this, zero_mul]⟩).eq_zero

end ArtinAllFields.BaseChange₃.AuxiliaryPrimeTowers
