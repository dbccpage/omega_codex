import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicTowerBaseChange.ExistenceCriterion
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.QuotientIsomorphism
import Gln.ArtinConjecture.GaloisFields.Parts.AuxiliaryFamily
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.Main
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Kernel
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.PowerSeries
noncomputable section
namespace ArtinSoluble.X.Fr.CuspidalAlongTower
open NumberField Filter Polynomial ArtinGalois.Fam ArtinGaloisProofs.F8T_tower
open DworkFamily.St (Fld Gal AbsGaloisRat Zb IsFrob Ine Ql)
open ArtinGalois.Data (CycExt)
variable {B : Base} {D : Datum B} {c : Coef B} {K L L' : Fld} {e : ℕ}

theorem rot_step {A : F0 D} (le : D.K ≤ L) (r : A.Rot L) (h : CycExt e L L') (n : ¬ A.TildeCompositumField ≤ L') : A.Rot L' := by
  have := B.fp
  obtain ⟨k, σ, hσ, c1, w1⟩ := r
  have s : Gal L' ≤ Gal L := IntermediateField.fixingSubgroup_antitone h.1
  have t : Gal L ≤ Gal D.F := IntermediateField.fixingSubgroup_antitone (D.hFK.trans le)
  obtain ⟨g, m, hg⟩ : ∃ g ∈ Gal L', g ∉ Gal A.Mt := SetLike.not_le_iff_exists.1 fun x =>
    n (sup_le (le.trans h.1) (((IntermediateField.le_iff_le _ _).2 x).trans (InfiniteGalois.fixedField_fixingSubgroup L').le))
  obtain ⟨g, m, c0, w⟩ : ∃ g ∈ Gal L', A.cc g ≠ 0 ∧ A.ω g = 1 := by
    rcases A.ωpm g with w | w
    · exact ⟨g, m, fun z => hg ((A.hMt g).2 ⟨t (s m), z, w⟩), w⟩
    have m' : σ * g * σ⁻¹ ∈ Gal L' := fun x => (congrArg σ (m ⟨_, h.2.2.2.1 _ (inv_mem hσ) x x.2⟩)).trans (σ.apply_symm_apply x)
    have a := A.ωmul _ (t (s m')) _ (t hσ)
    have b := A.cocyc _ (t (s m')) _ (t hσ)
    rw [inv_mul_cancel_right, A.ωmul _ (t hσ) _ (t (s m)), w1, w, one_mul, mul_one] at a
    rw [inv_mul_cancel_right, A.cocyc _ (t hσ) _ (t (s m)), w1, c1, ← a] at b
    refine ⟨_, mul_mem m' m, fun z => ?_, by rw [A.ωmul _ (t (s m')) _ (t (s m)), ← a, w]; rfl⟩
    rw [A.cocyc _ (t (s m')) _ (t (s m)), ← a] at z
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 B.p).1 (by push_cast at b z ⊢; linear_combination b + z))
    have := B.h7; omega
  have P (i : ℕ) : A.cc (g ^ (i + 1)) = (i + 1) * A.cc g ∧ A.ω (g ^ (i + 1)) = 1 := by
    induction i with
    | zero => simp [w]
    | succ i ih =>
      have m := t (s m)
      rw [pow_succ', A.cocyc _ m _ (pow_mem m _), A.ωmul _ m _ (pow_mem m _), ih.1, ih.2, w]
      exact ⟨by push_cast; ring, rfl⟩
  exact ⟨k.trans h.1, _, pow_mem m _, (P ((A.cc g)⁻¹ - 1).val).imp_left (·.trans (by rw [ZMod.natCast_zmod_val, sub_add_cancel, inv_mul_cancel₀ c0]))⟩

theorem deg_one [NumberField K] [NumberField L] (le : K ≤ L) {w : RamanujanSelberg.Pl K} {P f} (hP : Lies P w) (hf : IsFrob K P f) (m : f ∈ Gal L) :
    ∃ v : RamanujanSelberg.Pl L, Lies P v ∧ LiesOverWithResidueDegree v w 1 ∧ IsFrob L P f := by
  have := hP.1
  have := integralZ L
  have mx : (P.under (𝓞 L)).IsMaximal := Ideal.IsMaximal.under _ P
  let v : RamanujanSelberg.Pl L := ⟨_, mx.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField mx (RingOfIntegers.not_isField L)⟩
  have ov : PlaceLiesAbove v w := ⟨P, hP.1, rfl, hP.2⟩
  have q : DworkFamily.St.qN K P = Ideal.absNorm w.asIdeal := by rw [← hP.2]; rfl
  have gt := absNorm_gt w
  have e : Ideal.absNorm v.asIdeal = Ideal.absNorm w.asIdeal := by
    refine le_antisymm ?_ (by rw [(liesOverWithResidueDegree_pu le v).2, ← eq_placeUnder_of_liesOver le ov]; exact Nat.le_self_pow (residueDegree_pos₄ le v).ne' _)
    have key (k : Type) [Field k] [Finite k] (h : ∀ x : k, x = x ^ Ideal.absNorm w.asIdeal) : Nat.card k ≤ Ideal.absNorm w.asIdeal := by
      have := Fintype.ofFinite k
      rw [Nat.card_eq_fintype_card, ← FiniteField.X_pow_card_sub_X_natDegree_eq k gt]
      exact card_le_degree_of_subset_roots fun x _ => (mem_roots (FiniteField.X_pow_card_sub_X_ne_zero k gt)).2 (by simp [← h])
    exact @key _ (Ideal.Quotient.field (P.under (𝓞 L))) (Nat.finite_of_card_ne_zero (absNorm_gt v).ne_bot) (Ideal.Quotient.mk_surjective.forall.2 fun x =>
      (Ideal.Quotient.eq (y := x ^ _)).2 (by rw [Ideal.mem_comap, map_sub, map_pow, ← q]; convert hf.2 (algebraMap _ _ x) using 2; exact Subtype.ext (m x.1).symm))
  exact ⟨v, ⟨hP.1, rfl⟩, ⟨ov, by rw [e, pow_one]⟩, m, by rw [show DworkFamily.St.qN L P = _ from e.trans q.symm]; exact hf.2⟩

def Stays (φ : RamanujanSelberg.G D.K D.N → ℂ) (L : Fld) : Prop := PrimeDegreeTower D.K L ∧ ∃ (_ : NumberField L) (φ' : RamanujanSelberg.G L D.N → ℂ), IsCuspidalBaseChange₃ φ φ'

theorem stays_self {n χ} {φ : RamanujanSelberg.G D.K D.N → ℂ} (h : IsForm n χ φ) : Stays φ D.K := by
  have c : IsAlmostSphericalCuspForm φ := ⟨h.1, ArtinGaloisProofs.F8F_rec.sph_of_form h⟩
  exact ⟨.refl, _, φ, baseChange_of_eventually_satake_pow le_rfl c c (.of_forall fun w a => by simp [placeUnder_refl_and_residueDegree_refl w])⟩

variable [CanP]

theorem Stays.step (hI : AutomorphicInputs) {φ : RamanujanSelberg.G D.K D.N → ℂ} (h : Stays φ L) (pr : e.Prime) (hc : CycExt e L L') {w P f a} (hP : Lies P w) (hf : IsFrob D.K P f)
    (m : f ∈ Gal L ∧ f ∉ Gal L' ∧ Ine P ≤ Gal L') (ha : SatAt w φ a) (ne : a.esymm 1 ≠ 0) : Stays φ L' := by
  obtain ⟨t, _, ψ, b⟩ := h
  have := numberField_of hc.2.1
  have := B.nE; have := B.tcE; have := isTotallyComplex_of_le₉ D.hEK; have := isTotallyComplex_of_le₉ t.le
  have hn : 0 < D.N := B.fp.out.pos
  have cu := (cu_and_cu_of_baseChange b).2
  obtain ⟨σ, η, s1, s2, hη⟩ := step_data pr hc
  refine ⟨t.tail ⟨e, pr, hc⟩, ‹_›, (((hI.bc L L' hc.1 e σ η pr hc s1 s2 hη _ hn).1 ψ cu).2 fun tw => ?_).imp fun _ => baseChange_trans₅ t.le hc.1 b⟩
  obtain ⟨v, hv, ov, fr⟩ := deg_one t.le hP hf m.1
  replace ha : SatAt v ψ a := by simpa using (ex_tower hI hn t φ ψ b).1 v w 1 a ov ha
  obtain ⟨ar, ε, r, hL⟩ := hI.llc.2.2.1
  have op : IsOpen (η.ker : Set (Gal L)) := by
    rw [show (η.ker : Set (Gal L)) = Subtype.val ⁻¹' (Gal L' : Set AbsGaloisRat) from Set.ext hη]
    exact (IntermediateField.fixingSubgroup_isOpen L').preimage continuous_subtype_val
  obtain ⟨⟨V, hV⟩, -, sat⟩ := (hI.smo L _ ψ hn cu).1 ar ε r hL v
  obtain ⟨V', hV', -, hρ⟩ := ((hI.tw L _ ψ cu).2.2.2.1 η ψ op cu tw).2 ar ε r hL v V hV
  obtain ⟨Φ, hΦ⟩ := ArtinGaloisProofs.F8T_tower.exists_frob hL.1 (LocalCorrespondence.lf v)
  obtain ⟨i, g, hi, hg, gf⟩ := frob_img hv fr hΦ
  have k := congrArg (Multiset.esymm · 1) (((sat V' a hV').1 ha).2 Φ hΦ)
  simp only [hρ i Φ g hi hg, roots_smul _ (η g).ne_zero, ((sat V a hV).1 ha).2 Φ hΦ, esymm_smul, pow_one, mul_eq_left₀ ne, Units.val_eq_one, hη] at k
  exact m.2.1 ((mul_mem_cancel_left k).1 (m.2.2 gf))

open IsLocalRing in
theorem prime_rad' {p : ℕ} [hp : Fact p.Prime] {O : Type} (G : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G] (m : (p : O) ∈ maximalIdeal O) :
    (Ideal.span {(p : Iwasawa O G)}).radical.IsPrime := by
  have : CharP (ResidueField O) p := (CharP.charP_iff_prime_eq_zero hp.out).2 ((residue_eq_zero_iff _).2 m)
  have P := RingHom.ker_isPrime (Iwasawa.mapCoeff G (residue O))
  rw [Iwasawa.ker_mapCoeff (p := p) _ (IsNoetherian.noetherian _), ker_residue] at P
  have k := Ideal.mem_map_of_mem (algebraMap O (Iwasawa O G)) m
  rw [map_natCast, ← Ideal.span_singleton_le_iff_mem, ← P.radical_le_iff] at k
  refine (congrArg Ideal.IsPrime (k.antisymm ?_)).mpr P
  rw [Ideal.radical_eq_sInf]
  exact le_sInf fun Q ⟨l, q⟩ => Ideal.map_le_iff_le_comap.2 (eq_maximalIdeal ((q.comap (algebraMap O _)).isMaximal ((Submodule.ne_bot_iff _).2
    ⟨(p : O), by rw [Ideal.mem_comap, map_natCast]; exact l (Ideal.mem_span_singleton_self _), Nat.cast_ne_zero.2 hp.out.ne_zero⟩))).ge

theorem prime_rad (hO : CoefficientRingProperties) (A : F0 D) : (Ideal.span {(B.p : A.AxisIwasawaAlgebra c)}).radical.IsPrime := by
  obtain ⟨_, _, -, -, u, -⟩ := (hO B c).1
  have m : ¬ IsUnit (B.p : c.O) := by rw [u, Subring.coe_natCast, ArtinGaloisProofs.AnchorFamilyExistence.norm_p]; exact ArtinGaloisProofs.AnchorFamilyExistence.inv_p_lt_one.ne
  exact prime_rad' (p := B.p) (O := c.O) A.Wax m

theorem lim_neg {A : F0 D} {x : ℕ → A.AxisIwasawaAlgebra c} {y z} (h : IsIwasawaUltralimit B.p x y) (k : IsIwasawaUltralimit B.p (fun n => -x n) z) : -z = y := by
  have this (U g) : (Iwasawa.proj U (-z - y)).coeff g = 0 := by
    refine Subtype.ext (norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (ArtinGaloisProofs.AnchorFamilyExistence.inv_p_lt_one (B := B))) fun i => ?_))
    obtain ⟨n, a, b⟩ := ((h U i).and (k U i)).exists
    obtain ⟨r, e⟩ := Ideal.mem_span_singleton.1 (add_mem a b)
    rw [show -z - y = x n - y + (-x n - z) by ring, map_add, e, ← Nat.cast_pow, MonoidAlgebra.natCast_def, MonoidAlgebra.coeff_single_one_mul]
    push_cast
    rw [norm_mul, norm_pow, ArtinGaloisProofs.AnchorFamilyExistence.norm_p]
    exact mul_le_of_le_one_right (by positivity) (ArtinGaloisProofs.AnchorFamilyExistence.norm_coe_coefficient_le_one _)
  exact sub_eq_zero.1 (Iwasawa.ext fun U => by rw [map_zero]; ext g : 2; exact this U g)

theorem main (hO : CoefficientRingProperties) (hI : AutomorphicInputs) (hG : InertPrimeNonzeroTrace) : AxisOpenLocus := by
  intro B D c A 𝔊 φ0 𝓕 a seed _ _ m L e _ lim tow
  have key (s : Bool) (S : Submonoid 𝓕.TT) (hs : ∀ w τ, Off D w → -a.α ((𝓕.FamilyHeckePolynomial w).coeff 1) = τ →
      (if s then Iwasawa.aug _ _ τ ≠ 0 else τ ∉ (Ideal.span {(B.p : A.AxisIwasawaAlgebra c)}).radical) → (𝓕.FamilyHeckePolynomial w).coeff 1 ∈ S) :
      ∃ h ∈ S, ∀ χ x Fs, 𝓕.Appr χ x Fs → x h ≠ 0 → ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, Stays (Fs n) (L m n) := by
    let P (M : ℕ → Fld) := (∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, D.K ≤ M n ∧ A.Rot (M n) ∧ NumberField (M n)) ∧
      ∃ h ∈ S, ∀ χ x Fs, 𝓕.Appr χ x Fs → x h ≠ 0 → ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, Stays (Fs n) (M n)
    have prime {l : ℕ} (hl : l.Prime) {M M'} (p : P M) (cy : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, CycExt l (M n) (M' n) ∧ M' n ≤ L m n) : P M' := by
      obtain ⟨r, h, h1, h2⟩ := p
      have r' : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, D.K ≤ M n ∧ CycExt l (M n) (M' n) ∧ A.Rot (M' n) := by
        filter_upwards [r, cy, tow] with n r c t using ⟨r.1, c.1, rot_step r.1 r.2.1 c.1 fun k => t.2.2 (k.trans c.2)⟩
      obtain ⟨w, Q, f, τ, off, fr, gal, l1, ne⟩ := hG B D A c seed.2.2.1 M M' l hl
        (let ⟨N, b, fd, k⟩ := lim; ⟨N, b, fd, (k.and cy).mono fun n ⟨⟨M, k, a, b, c⟩, d⟩ => ⟨M, k, a, d.2.trans b, c⟩⟩) r' s
      have l2 := a.αH w off Q f fr 1
      simp only [Matrix.coeff_charpolyRev_eq_neg_trace, coeff_map] at l2
      refine ⟨r'.mono fun n r => ⟨r.1.trans r.2.1.1, r.2.2, numberField_of r.2.1.2.1⟩, h * (𝓕.FamilyHeckePolynomial w).coeff 1,
        mul_mem h1 (hs w τ off (lim_neg l1 l2) ne), fun χ x Fs ap ne => ?_⟩
      rw [map_mul, mul_ne_zero_iff, ← coeff_map, FamilyThroughAnchor.FamilyHeckePolynomial, Polynomial.map_map] at ne
      obtain ⟨α, s1, s2⟩ := ArtinGaloisProofs.AnchorFamilyExistence.ht_lim hO ap.2.1 off
      filter_upwards [h2 χ x Fs ap ne.1, s1, (s2 1).eventually_ne ne.2, gal, cy] with n st s1 s2 gal cy
      refine st.step hI hl cy.1 (fr n).1 (fr n).2 gal.2 s1 fun z => s2 ?_
      have := coeff_rev ((α n).map B.iC.symm.toRingHom) 1
      rwa [esymm_map, z, map_zero, mul_zero, Multiset.map_map] at this
    have step (l : ℕ) {M M'} (p : P M) (cy : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, CycExt l (M n) (M' n) ∧ M' n ≤ L m n) : P M' := by
      induction l using induction_on_primes generalizing M with
      | zero =>
        obtain ⟨n, ⟨-, _, z, -⟩, -⟩ := cy.exists
        exact (Module.finrank_pos.ne' (z.trans (zero_mul _))).elim
      | one =>
        have e : M =ᶠ[ArtinGalois.Fam.NatHyperfilter₂] M' := cy.mono fun n ⟨⟨le, _, z, _⟩, _⟩ => IntermediateField.eq_of_le_of_finrank_eq le (z.trans (one_mul _)).symm
        exact ⟨(p.1.and e).mono fun n k => k.2 ▸ k.1, p.2.imp fun h k => ⟨k.1, fun χ x Fs a b => ((k.2 χ x Fs a b).and e).mono fun n k => k.2 ▸ k.1⟩⟩
      | prime_mul l d hl ih =>
        obtain rfl | d0 := d.eq_zero_or_pos
        · exact ih p cy
        obtain ⟨N, k⟩ := (show ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, ∃ N, CycExt l (M n) N ∧ CycExt d N (M' n) from
          (p.1.and cy).mono fun n ⟨⟨_, _, _⟩, c⟩ => cyc_split hl.pos d0 c.1).choice
        exact ih (prime hl p ((k.and cy).mono fun n k => ⟨k.1.1, k.1.2.1.trans k.2.2⟩)) ((k.and cy).mono fun n k => ⟨k.1.2, k.2.2⟩)
    suffices ∀ i ≤ m, P (L i) from (this m le_rfl).2
    intro i le
    induction i with
    | zero =>
      exact ⟨tow.mono fun n t => by rw [t.1]; exact ⟨le_rfl, ⟨sup_le D.hEK D.hFK, A.onto 1 1 (.inl rfl)⟩, D.nK⟩, 1, one_mem _,
        fun χ x Fs ⟨_, ⟨_, f, _⟩, _⟩ _ => (tow.and f).mono fun n t => t.1.1 ▸ stays_self t.2.1⟩
    | succ i ih =>
      exact step (e i) (ih (by omega)) (tow.mono fun n t =>
        ⟨t.2.1 i le, Nat.decreasingInduction (motive := fun j _ => L j n ≤ L m n) (fun j h => (t.2.1 j h).1.trans) le_rfl le⟩)
  have := prime_rad (c := c) hO A
  obtain ⟨h₂, n₂, k₂⟩ := key false ((Ideal.span {(B.p : A.AxisIwasawaAlgebra c)}).radical.comap a.α).primeCompl fun w τ _ e n k => n (e ▸ neg_mem (Ideal.mem_comap.1 k))
  obtain ⟨h₁, n₁, k₁⟩ := key true ⟨⟨{h | ∀ x, 𝓕.LiesOverAnchor x → x h ≠ 0}, by simp +contextual⟩, by simp⟩ <| by
    rintro w _ off rfl ne x at0 z
    let y := (Oof B c.Ep).subtype.comp (Iwasawa.aug c.O A.Wax).toRingHom
    obtain ⟨χ, -, -, ap⟩ := a.cl 1 y φ0 .one ⟨by simp [y], by simp [y]⟩ seed.2.2.2
    obtain ⟨α, a1, a2⟩ := ArtinGaloisProofs.AnchorFamilyExistence.ht_lim hO ap.2.1 off
    obtain ⟨β, b1, b2⟩ := ArtinGaloisProofs.AnchorFamilyExistence.ht_lim hO 𝓕.hx0.1.2 off
    have := tendsto_nhds_unique_of_eventuallyEq (a2 1) (b2 1) <| (a1.and b1).mono fun n k => by
      obtain ⟨ar, ε, r, hL⟩ := hI.llc.2.2.1
      have f := 𝓕.hx0.1.1.1
      obtain ⟨⟨V, hV⟩, -, sat⟩ := (hI.smo _ _ φ0 B.fp.out.pos ⟨f.1, ArtinGaloisProofs.F8F_rec.sph_of_form f⟩).1 ar ε r hL (w n)
      obtain ⟨Φ, hΦ⟩ := ArtinGaloisProofs.F8T_tower.exists_frob hL.1 (LocalCorrespondence.lf (w n))
      simp only [← ((sat V _ hV).1 k.1).2 Φ hΦ, ← ((sat V _ hV).1 k.2).2 Φ hΦ]
    rw [← at0] at this
    simp only [FamilyThroughAnchor.FamilyHeckePolynomial, coeff_map, if_true, map_neg, neg_ne_zero] at this z ne
    exact ne (Subtype.ext (this.trans z))
  exact ⟨h₁, h₂, n₁, n₂, fun χ x Fs ap ne => (ne.elim (k₁ χ x Fs ap) (k₂ χ x Fs ap)).mono fun n s => s.2.2⟩

end ArtinSoluble.X.Fr.CuspidalAlongTower

theorem ArtinSoluble.X.Fr.cuspidal_along_tower : ArtinGalois.Fam.AxisOpenLocusImplication := fun _ i _ _ _ => CuspidalAlongTower.main ArtinGalois.Fam.coefficientRingProperties_holds i
