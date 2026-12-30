import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Polydiscs.HolomorphicFunctions
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.CompleteDiscreteValuationRing
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfWithCoefficients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Realisation
open PadicHodge Filter Topology
open scoped TensorProduct
namespace ArtinSoluble.C.Rec.Leg
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {K E : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] E]
  {𝒢 X : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] {U : Unif p K} {L : Cover p K (Fin 1)} {D : Disc p (Fin 1) X} {g s : Γ p}

namespace EvAux

theorem extend {A H T : Type} [CommRing A] [CommRing H] [CommRing T] (I : Ideal H) (J : Ideal T) [IsAdicComplete J T] (i : A →+* H) (e : A →+* T)
    (d : ∀ f n, ∃ a, f - i a ∈ I ^ n) (c : ∀ n, ∃ m, ∀ a, i a ∈ I ^ m → e a ∈ J ^ n) : ∃ g : H →+* T, ∀ a, g (i a) = e a := by
  let _ : WithIdeal H := ⟨I⟩
  let _ : WithIdeal T := ⟨J⟩
  obtain ⟨_, _⟩ := (IsAdic.isAdicComplete_iff (I := J) rfl).1 ‹_›
  let _ : UniformSpace A := .comap i inferInstance
  have u : IsUniformInducing i := ⟨rfl⟩
  have : IsUniformAddGroup A := .comap i
  have d : DenseRange i := fun f => (mem_closure_iff_nhds_basis (I.hasBasis_nhds_adic f)).2 fun n _ =>
    let ⟨a, h⟩ := d f n; ⟨_, ⟨a, rfl⟩, _, neg_mem h, by simp⟩
  have v : UniformContinuous e := uniformContinuous_of_tendsto_zero <| by
    rw [u.isInducing.nhds_eq_comap, map_zero]
    exact ((I.hasBasis_nhds_zero_adic.comap i).tendsto_iff J.hasBasis_nhds_zero_adic).2 fun n _ => (c n).imp fun _ h => ⟨trivial, h⟩
  exact ⟨IsDenseInducing.extendRingHom u d v, uniformly_extend_of_ind u d v⟩

variable (D) in
theorem exists_hom {R : Subring ℂ_[p]} [IsRingOfIntegersOfClosed R] {T : Type} [CommRing T] (J : Ideal T) [IsAdicComplete J T] (c : R →+* T)
    (t : AddChar (PInvertedNaturals p) T) (hJ : (p : T) ∈ J) {N : ℕ} (ht : t 1 ^ N ∈ J) :
    ∃ g : D.holIn R →+* T, ∀ f (r : R) b, (∀ x, f.1 x = r * D.T x 0 b) → g f = c r * t b := by
  obtain ⟨i, hi⟩ : ∃ i : AddMonoidAlgebra R (Fin 1 → PInvertedNaturals p) →+* D.holIn R, ∀ a r, (i (.single a r)).1 = r.1 • D.mon a :=
    ⟨AddMonoidAlgebra.liftNCRingHom ((Pi.constRingHom X ℂ_[p]).restrict R (D.holIn R) fun _ => Disc.const_mem)
      ⟨⟨fun a => ⟨D.mon a.toAdd, Disc.mon_mem _⟩, Subtype.ext (Ser.mon_zero (D := D))⟩, fun a b => Subtype.ext (Ser.mon_add (D := D) a.toAdd b.toAdd)⟩ fun _ _ => .all _ _,
      fun _ _ => by rw [AddMonoidAlgebra.liftNCRingHom_single]; rfl⟩
  obtain ⟨e, he⟩ : ∃ e : AddMonoidAlgebra R (Fin 1 → PInvertedNaturals p) →+* T, ∀ a r, e (.single a r) = c r * t (a 0) :=
    ⟨AddMonoidAlgebra.liftNCRingHom c (t.compAddMonoidHom (Pi.evalAddMonoidHom (fun _ : Fin 1 => PInvertedNaturals p) 0)).toMonoidHom fun _ _ => .all _ _,
      fun _ _ => AddMonoidAlgebra.liftNCRingHom_single ..⟩
  have co (P a) : D.coeff (i P) a = P.coeff a := by
    have s (b r) : D.coeff (i (.single b r)) a = (AddMonoidAlgebra.single b r).coeff a := by
      rw [hi, Disc.coeff_smul _ (Disc.mon_mem _), Pi.smul_apply, Disc.coeff_mon]
      split_ifs with h <;> simp [h]
    induction P using AddMonoidAlgebra.induction_linear with
    | zero => simpa using s 0 0
    | add P Q u v => rw [map_add, Subring.coe_add, Disc.coeff_add (Disc.mem_hol (i P).2) (Disc.mem_hol (i Q).2)]; simp [u, v]
    | single b r => exact s b r
  obtain ⟨g, hg⟩ : ∃ g : D.holIn R →+* T, ∀ a, g (i a) = e a := by
    refine extend (D.defIdeal R) J i e (fun f n => ?_) fun n => ⟨n + N * n, fun P h => ?_⟩
    · obtain ⟨g, m, h⟩ := Disc.exists_poly f n
      obtain ⟨P, e⟩ := Ser.poly_ind (P := fun g => ∃ P, (i P).1 = g) (fun r hr a => ⟨_, hi a ⟨r, hr⟩⟩)
        (fun _ _ ⟨P, a⟩ ⟨Q, b⟩ => ⟨P + Q, by rw [map_add, Subring.coe_add, a, b]⟩) m
      exact ⟨P, Subtype.ext e ▸ h⟩
    rw [Disc.defIdeal, Set.range_unique, Ideal.span_insert] at h
    have h := Ideal.sup_pow_add_le_pow_sup_pow h
    have h := (Disc.mem_span_iff (pow_mem (natCast_mem R p) n) {0} (fun _ => (N * n) • 1) (i P)).1 (by
      rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow] at h
      rw [Set.image_singleton, Ideal.span_insert, show D.var R 0 ((N * n) • 1) = D.var R 0 1 ^ (N * n) from
        Subtype.ext (funext fun x => AddChar.map_nsmul_eq_pow _ _ _)]
      exact h)
    rw [← P.sum_coeff_single, map_finsuppSum]
    refine sum_mem fun a _ => ?_
    simp only [he]
    obtain l | l := lt_or_ge (a 0) ((N * n) • 1)
    · have l := h a (by rintro _ rfl; exact l)
      rw [co] at l
      obtain ⟨r, e⟩ := (LF.dvd_iff (a := (p : R) ^ n)).2 l
      rw [e, map_mul, map_pow, map_natCast, mul_assoc]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hJ n)
    · obtain ⟨d, e⟩ := Ser.exponent_exists_add_of_le l
      rw [e, t.map_add_eq_mul, t.map_nsmul_eq_pow, pow_mul, mul_left_comm]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ht n)
  exact ⟨g, fun f r b h => by rw [show f = i (.single (fun _ => b) r) by ext x; simp [hi, h, Disc.mon], hg, he]⟩

theorem aD_injective : Function.Injective (aD p) := (injective_iff_map_eq_zero _).2 fun r h => by
  have := A_complete (p := p)
  refine haus_eq (J0 p) fun n => ?_
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    obtain ⟨s, rfl⟩ := G.xi_dvd_of_xi_dvd_ainfToBdRPlus (r := r) (by rw [h]; exact dvd_zero _)
    rw [map_mul, mul_eq_zero] at h
    rw [pow_succ']; exact Ideal.mul_mem_mul xi_mem_J (ih s (h.resolve_left G.xB_ne_zero))

variable (E) in
theorem exists_back : ∃ c : CoefficientIntegersInCp E →+* OE E, ∀ r, ((c r : Qp p) : ℂ_[p]) = r := by
  let f : OE E →+* CoefficientIntegersInCp E := (algebraMap (Qp p) ℂ_[p]).restrict _ _ fun a h => ⟨⟨a, h.1, rfl⟩, (norm_algebraMap' ℂ_[p] a).trans_le h.2⟩
  let e := RingEquiv.ofBijective f ⟨fun a b h => Subtype.ext ((algebraMap (Qp p) ℂ_[p]).injective (congrArg Subtype.val h)), by
    rintro ⟨_, ⟨a, h, rfl⟩, l⟩; exact ⟨⟨a, h, (norm_algebraMap' ℂ_[p] a).ge.trans l⟩, rfl⟩⟩
  exact ⟨e.symm, fun r => congrArg Subtype.val (e.apply_symm_apply r)⟩

end EvAux

variable (D E) in
theorem exists_ev {t : AddChar (PInvertedNaturals p) (Fl p)} (h : nF (t 1) < 1) : ∃ ev : D.holIn (CoefficientIntegersInCp E) →+* TensorAinf p, IsEv t ev := by
  obtain ⟨c, hc⟩ := EvAux.exists_back E
  obtain ⟨N, hN⟩ := exists_pb_dvd_pow_of_nF_lt_one h
  have := (isCpl_algebraMap_JA_JR (p := p) (A := OE E)).complete
  obtain ⟨g, hg⟩ := EvAux.exists_hom D (CompletedAinfIdeal p (OE E)) ((aR p _).comp c)
    (((iR p (OE E)).toMonoidHom.comp (WittVector.teichmuller p)).compAddChar t) p_mem_completedAinfIdeal (N := N) (show iR p _ (tm (t 1)) ^ N ∈ _ by
      rw [← map_pow, ← tiltTeichmuller_pow]; exact Ideal.mem_map_of_mem _ ((mem_J _).2 hN))
  obtain ⟨j, m, hj⟩ : ∃ j : AinfWithCoefficients p (OE E) →+* TensorAinf p, (∀ x, j x ∈ Lat E) ∧ ∀ a b, j (aR p _ a * iR p _ b) = a.1 ⊗ₜ b :=
    ⟨(Algebra.TensorProduct.map (OE E).val (.id ℤ_[p] (Ainf p))).toRingHom.comp (O.eT E).symm.toRingHom, fun x => ⟨_, rfl⟩, fun a b => by
      rw [RingHom.comp_apply, show (O.eT E).symm.toRingHom _ = a ⊗ₜ b from (O.eT E).symm_apply_eq.2 (alg_tmul a b).symm]; rfl⟩
  have key (f r b h) : j.comp g f = (c r).1 ⊗ₜ tm (t b) := (congrArg j (hg f r b h)).trans (hj _ _)
  refine ⟨j.comp g, fun _ => m _, fun f a e => ?_, fun f b e => ?_⟩
  · have m := Disc.coeff_mem IsRingOfIntegersOfClosed.closed f.2 0
    rw [show f.1 = (a : ℂ_[p]) • D.mon 0 by ext x; simp [e, Ser.mon_zero], Disc.coeff_smul _ (Disc.mon_mem _), Pi.smul_apply, Disc.coeff_mon,
      if_pos rfl, smul_eq_mul, mul_one] at m
    rw [key f ⟨_, m⟩ 0 (by simp [e]), PadicHodge.coe_inj (hc ⟨_, m⟩), t.map_zero_eq_one, tiltTeichmuller_one]; rfl
  · rw [key f 1 b (by simp [e]), map_one]; rfl
theorem cmp_injective {y y' : TensorAinf p} (h : ∀ j, cmp j y = cmp j y') : y = y' := by
  let _ : Algebra ℤ_[p] (BdRPlus p) := ((aD p).comp (algebraMap _ _)).toAlgebra
  have : IsScalarTower ℤ_[p] ℚ_[p] (BdRPlus p) := .of_algebraMap_eq fun a => (G.qD_eq_aD_algebraMap a).symm
  have := IsLocalization.flat ℚ_[p] (nonZeroDivisors ℤ_[p])
  have : Module.Flat ℤ_[p] (Qp p) := .trans ℤ_[p] ℚ_[p] _
  let a : Ainf p →ₐ[ℤ_[p]] BdRPlus p := ⟨aD p, fun _ => rfl⟩
  let e := (IsLocalization.moduleTensorEquiv (nonZeroDivisors ℤ_[p]) ℚ_[p] (Qp p) (BdRPlus p)).symm
  have k (j) (y : TensorAinf p) : G.ev G.algClosureToBdRPlusAlgHom j (e (a.toLinearMap.lTensor (Qp p) y)) = cmp j y := by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y a b => simp only [map_add, a, b]
    | tmul x b => rw [cmp_tmul]; exact G.ev_tmul G.algClosureToBdRPlusAlgHom j x (aD p b)
  exact Module.Flat.lTensor_preserves_injective_linearMap a.toLinearMap EvAux.aD_injective (e.injective (G.ev_inj G.algClosureToBdRPlusAlgHom fun j => by rw [k, k, h]))

end ArtinSoluble.C.Rec.Leg
