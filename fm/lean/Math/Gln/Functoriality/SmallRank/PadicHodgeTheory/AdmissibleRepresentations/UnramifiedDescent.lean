import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfWithCoefficients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
section

open scoped Classical Matrix
open Ideal

namespace PadicHodge.V
noncomputable section
variable {T G : Type} [CommRing T] [Group G] {n : ℕ} (σ : G → T →+* T) (ρ : G → Matrix (Fin n) (Fin n) T)

def ac (g : G) (W : Matrix (Fin n) (Fin n) T) : Matrix (Fin n) (Fin n) T := ρ g * W.map (σ g)
structure Act : Prop where
  mul : ∀ g h x, σ (g * h) x = σ g (σ h x)
  hom : ∀ g h, ρ (g * h) = ρ g * ρ h
  fix : ∀ g h, (ρ h).map (σ g) = ρ h
def DvdEntries₂ (a : T) (M : Matrix (Fin n) (Fin n) T) : Prop := ∀ i j, a ∣ M i j
variable {σ ρ}
theorem Act.ac_mul (h : Act σ ρ) (g k W) : ac σ ρ (g * k) W = ac σ ρ g (ac σ ρ k W) := by
  simp only [ac, h.hom, Matrix.map_mul, h.fix, mul_assoc, Matrix.map_map, Function.comp_def, ← h.mul]
theorem ac_sub (g W W') : ac σ ρ g (W - W') = ac σ ρ g W - ac σ ρ g W' := by
  rw [ac, ac, ac, Matrix.map_sub _ (map_sub _), mul_sub]
theorem ac_sum {ι : Type} [Fintype ι] (g) (e : ι → T) (W : ι → _) :
    ac σ ρ g (∑ i, e i • W i) = ∑ i, σ g (e i) • ac σ ρ g (W i) := by
  rw [ac, show ∀ X : Matrix (Fin n) (Fin n) T, X.map (σ g) = (σ g).mapMatrix X from fun _ => rfl, map_sum,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by
    rw [RingHom.mapMatrix_apply, Matrix.map_smul' _ _ _ (map_mul _), Matrix.mul_smul, ac]
theorem DvdEntries₂.ac {a : T} {M} (h : DvdEntries₂ a M) (g) (ha : σ g a = a) : DvdEntries₂ a (ac σ ρ g M) := fun i j => by
  rw [V.ac, Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_left (ha ▸ map_dvd (σ g) (h k j)) _
theorem DvdEntries₂.add {a : T} {M M' : Matrix (Fin n) (Fin n) T} (h : DvdEntries₂ a M) (h' : DvdEntries₂ a M') : DvdEntries₂ a (M + M') :=
  fun i j => dvd_add (h i j) (h' i j)
theorem DvdEntries₂.sub {a : T} {M M' : Matrix (Fin n) (Fin n) T} (h : DvdEntries₂ a M) (h' : DvdEntries₂ a M') : DvdEntries₂ a (M - M') :=
  fun i j => dvd_sub (h i j) (h' i j)
theorem DvdEntries₂.sum {ι : Type} [Fintype ι] {a : T} (e : ι → T) {M : ι → Matrix (Fin n) (Fin n) T}
    (h : ∀ i, DvdEntries₂ a (M i)) : DvdEntries₂ a (∑ i, e i • M i) := fun i j => by
  rw [Matrix.sum_apply]
  exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_left (h k i j) _

theorem out_smul (Z : Subgroup G) (g : G) (q : G ⧸ Z) : (((g • q).out : G) : G ⧸ Z) = ↑(g * q.out) :=
  (g • q).out_eq.trans (MulAction.Quotient.coe_smul_out Z g q).symm
theorem desc (h : Act σ ρ) (hu : ∀ g, IsUnit (ρ g)) {J : Type} [Fintype J] [MulAction G J] (e : J → T)
    (he : CompleteOrthogonalIdempotents e) (hs : ∀ g j, σ g (e j) = e (g • j))
    (W : GL (Fin n) T) (hW : ∀ g (j : J), g • j = j → ac σ ρ g W.val = W.val) :
    ∃ W : GL (Fin n) T, ∀ g, ac σ ρ g W.val = W.val := by
  let r : J → J := fun q => (Quotient.mk (MulAction.orbitRel G J) q).out
  choose k hk using fun q => show q ∈ MulAction.orbit G (r q) from
    MulAction.orbitRel_apply.1 (Quotient.exact (Quotient.out_eq _).symm)
  replace hk : ∀ q, k q • r q = q := hk
  have h1 : ∀ g q, ac σ ρ g (ac σ ρ (k q) W.val) = ac σ ρ (k (g • q)) W.val := fun g q => by
    have e : r (g • q) = r q := congrArg Quotient.out (Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩))
    rw [← h.ac_mul, ← mul_inv_cancel_left (k (g • q)) (g * k q), h.ac_mul,
      hW _ (r q) (by rw [mul_smul, mul_smul, hk, inv_smul_eq_iff, ← e, hk])]
  let U : J → GL (Fin n) T := fun q => (hu (k q)).unit * Matrix.GeneralLinearGroup.map (σ (k q)) W
  have h2 : (∑ q, e q • (U q).val) * (∑ q, e q • (U q)⁻¹.val) = 1 := by
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, he.mul_eq, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Units.mul_inv]
    rw [← Finset.sum_smul, he.complete, one_smul]
  refine ⟨⟨_, _, h2, mul_eq_one_comm.1 h2⟩, fun g => ?_⟩
  change ac σ ρ g (∑ q, e q • ac σ ρ (k q) W.val) = ∑ q, e q • ac σ ρ (k q) W.val
  rw [ac_sum]
  simp only [h1, hs]
  exact Equiv.sum_comp (MulAction.toPerm g) fun q => e q • ac σ ρ (k q) W.val

theorem approx (h : Act σ ρ) (π : T) [IsAdicComplete (span {π}) T] (hπ : ∀ g, σ g π = π)
    (Z : ℕ → Subgroup G) [∀ f, (Z f).Normal] [∀ f, Fintype (G ⧸ Z f)] (hZ : Antitone Z)
    (tr : ∀ f, ∃ x : T, (∀ z ∈ Z f, σ z x = x) ∧ ∑ q : G ⧸ Z f, σ q.out x = 1)
    (cont : ∀ k, ∃ f, ∀ z ∈ Z f, DvdEntries₂ (π ^ k) (ρ z - 1)) (one : ∀ g, DvdEntries₂ π (ρ g - 1)) :
    ∃ W : GL (Fin n) T, ∀ g, ac σ ρ g W.val = W.val := by
  have hk : ∀ g k, σ g (π ^ k) = π ^ k := fun g k => by rw [map_pow, hπ]
  let P : ℕ → Matrix (Fin n) (Fin n) T → Prop := fun k W => (∀ g, DvdEntries₂ (π ^ (k + 1)) (ac σ ρ g W - W)) ∧
    ∀ m, ∃ f, ∀ z ∈ Z f, DvdEntries₂ (π ^ m) (ac σ ρ z W - W)
  have step : ∀ k W, ∃ W', P k W → P (k + 1) W' ∧ DvdEntries₂ (π ^ (k + 1)) (W' - W) := fun k W => by
    by_cases hP : P k W
    swap
    · exact ⟨W, fun a => (hP a).elim⟩
    obtain ⟨f, hf⟩ := hP.2 (k + 2)
    obtain ⟨x, x1, x2⟩ := tr f
    refine ⟨∑ q : G ⧸ Z f, σ q.out x • ac σ ρ q.out W, fun _ => ⟨⟨fun g => ?_, fun m => ?_⟩, ?_⟩⟩
    · rw [ac_sum, ← Equiv.sum_comp (MulAction.toPerm g) fun q : G ⧸ Z f => σ q.out x • ac σ ρ q.out W,
        ← Finset.sum_sub_distrib]
      have : ∀ q : G ⧸ Z f, ∃ z ∈ Z f, g * q.out = (g • q).out * z := fun q =>
        ⟨(g • q).out⁻¹ * (g * q.out), QuotientGroup.eq.1 (out_smul _ g q), by simp⟩
      choose z z1 z2 using this
      simp only [← h.mul, ← h.ac_mul, z2, MulAction.toPerm_apply]
      simp only [h.mul, h.ac_mul, x1 _ (z1 _), ← smul_sub, ← ac_sub]
      exact DvdEntries₂.sum _ fun q => (hf _ (z1 q)).ac _ (hk _ _)
    · obtain ⟨f', hf'⟩ := hP.2 m
      refine ⟨max f f', fun z hz => ?_⟩
      have : ∀ q : G ⧸ Z f, ∃ y ∈ Z (max f f'), z * q.out = q.out * y := fun q =>
        ⟨q.out⁻¹ * z * q.out, Subgroup.Normal.conj_mem' inferInstance z hz _, by group⟩
      choose y y1 y2 using this
      rw [ac_sum, ← Finset.sum_sub_distrib]
      simp only [← h.mul, ← h.ac_mul, y2]
      simp only [h.mul, h.ac_mul, x1 _ (hZ (le_max_left _ _) (y1 _)), ← smul_sub, ← ac_sub]
      exact DvdEntries₂.sum _ fun q => (hf' _ (hZ (le_max_right _ _) (y1 q))).ac _ (hk _ _)
    · have : W = ∑ q : G ⧸ Z f, σ q.out x • W := by rw [← Finset.sum_smul, x2, one_smul]
      conv => enter [2, 2]; rw [this]
      simp only [← Finset.sum_sub_distrib, ← smul_sub]
      exact DvdEntries₂.sum _ fun q => hP.1 _
  choose F hF using step
  let s : ℕ → Matrix (Fin n) (Fin n) T := fun k => Nat.rec 1 F k
  have a1 : ∀ g, ac σ ρ g 1 = ρ g := fun g => by simp [ac]
  have hs : ∀ k, P k (s k) := fun k => by
    induction k with
    | zero => exact ⟨fun g => by simpa [s, a1] using one g, fun m => by simpa [s, a1] using cont m⟩
    | succ k ih => exact (hF k _ ih).1
  have hd : ∀ k, DvdEntries₂ (π ^ (k + 1)) (s (k + 1) - s k) := fun k => (hF k _ (hs k)).2
  choose L hL using fun i j => prec_dvd π (fun k => s k i j) fun k => (pow_dvd_pow π k.le_succ).trans (hd k i j)
  have hL' : ∀ k, DvdEntries₂ (π ^ k) (Matrix.of L - s k) := fun k i j => hL i j k
  have h1 : DvdEntries₂ π (Matrix.of L - 1) := by
    have := (hL' 1).add (hd 0)
    rwa [zero_add, sub_add_sub_cancel, pow_one] at this
  have hu : IsUnit (Matrix.of L) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have : (Matrix.of L).map (Ideal.Quotient.mk (span {π})) = 1 := by
      rw [← Matrix.map_one _ (map_zero (Ideal.Quotient.mk (span {π}))) (map_one _)]
      exact Matrix.ext fun i j => Ideal.Quotient.eq.2 (mem_span_singleton.2 (h1 i j))
    have h2 := RingHom.map_det (Ideal.Quotient.mk (span {π})) (Matrix.of L)
    rw [RingHom.mapMatrix_apply, this, Matrix.det_one, ← map_one (Ideal.Quotient.mk (span {π})),
      Ideal.Quotient.eq] at h2
    simpa using unit_one_add _ h2
  refine ⟨hu.unit, fun g => sub_eq_zero.1 (Matrix.ext fun i j => haus_dvd π fun k => ?_)⟩
  have := (((hL' k).ac (ρ := ρ) g (hk _ _)).add fun i j => (pow_dvd_pow π k.le_succ).trans ((hs k).1 g i j)).sub (hL' k)
  rw [ac_sub, sub_add_sub_cancel, sub_sub_sub_cancel_right] at this
  exact this i j
end
end PadicHodge.V
end
section

open scoped Classical Matrix TensorProduct
open Ideal Polynomial

namespace PadicHodge.V
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable (p) in
def FiniteFieldFixingSubgroup (f : ℕ) : Subgroup (Γ p) where
  carrier := {g | ∀ β : Fl p, β ^ p ^ f.factorial = β → σF g β = β}
  one_mem' β _ := σF_one β
  mul_mem' ha hb β h := by rw [σF_mul, hb β h, ha β h]
  inv_mem' {g} ha β h := σF_injective g (by rw [← σF_mul, mul_inv_cancel, σF_one, ha β h])
instance (f : ℕ) : (FiniteFieldFixingSubgroup p f).Normal := ⟨fun z hz g β h => by
  rw [σF_mul, σF_mul, hz _ (by rw [← map_pow, h]), ← σF_mul, mul_inv_cancel, σF_one]⟩
theorem Zf_antitone : Antitone (FiniteFieldFixingSubgroup p) := fun _ _ h _ hg β hβ => by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h
  exact hg β (hc ▸ pow_fix hβ c)
theorem q_gt (f : ℕ) : 1 < p ^ f.factorial := Nat.one_lt_pow f.factorial_ne_zero (Fact.out : p.Prime).one_lt
theorem isOpen_Zf (f : ℕ) : IsOpen (FiniteFieldFixingSubgroup p f : Set (Γ p)) := by
  have := (O.fin_fix (R := Fl p) (q_gt (p := p) f)).to_subtype
  obtain ⟨U, h1, h2⟩ := open_fin fun β : {x : Fl p | x ^ p ^ f.factorial = x} =>
    IsFrobeniusPeriodic.sm (x := β.1) ⟨_, f.factorial_pos, β.2⟩
  exact Subgroup.isOpen_mono (H₁ := U) (fun g hg β h => h2 g hg ⟨β, h⟩) h1
instance (f : ℕ) : (FiniteFieldFixingSubgroup p f).FiniteIndex :=
  have := Subgroup.quotient_finite_of_isOpen _ (isOpen_Zf (p := p) f)
  Subgroup.finiteIndex_of_finite_quotient
theorem deg_of {g : Γ p} (h : ∀ f, g ∈ FiniteFieldFixingSubgroup p f) : Deg g 0 0 := fun x hx => by
  obtain ⟨y, hy⟩ := untilt_surj (⟨x, (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rwa [PadicComplex.norm_extends])⟩ : PadicComplexIntegers₃ p)
  obtain ⟨r, ⟨m, m0, hm⟩, hr⟩ := exists_residue_rep_tiltNorm_sub_lt_one y
  obtain ⟨c, hc⟩ := Nat.dvd_factorial m0 le_rfl
  have h1 : σF g r = r := h m r (hc ▸ pow_fix hm c)
  have h2 : nF (σF g y - y) < 1 := (tiltNorm_sub_le_max_sub_sub _ r _).trans_lt (max_lt
    (by rw [← h1, ← map_sub, tiltNorm_galois₃]; exact hr) (by rwa [tiltNorm_sub_comm]))
  rw [tiltNorm_sub_lt_one_iff_untilt, untilt_σF, hy] at h2
  simp only [pow_zero, pow_one]
  rw [← PadicComplex.norm_extends, UniformSpace.Completion.coe_sub, ← σC_coe]
  exact h2
theorem exists_Zf_inter_subset_of_isOpen {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {U : Set (Γ p)} (hU : IsOpen U)
    (h : ∀ g ∈ H, Deg g 0 0 → g ∈ U) : ∃ f, ∀ g ∈ H, g ∈ FiniteFieldFixingSubgroup p f → g ∈ U := by
  by_contra hn
  push Not at hn
  have cl : ∀ f, IsClosed ((H : Set (Γ p)) ∩ (FiniteFieldFixingSubgroup p f ∩ Uᶜ)) := fun f =>
    (H.isClosed_of_isOpen hH).inter ((Subgroup.isClosed_of_isOpen _ (isOpen_Zf f)).inter hU.isClosed_compl)
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun f => (H : Set (Γ p)) ∩ (FiniteFieldFixingSubgroup p f ∩ Uᶜ)) (fun f g hg => ⟨hg.1, Zf_antitone f.le_succ hg.2.1, hg.2.2⟩)
    hn (cl 0).isCompact cl
  rw [Set.mem_iInter] at hg
  exact (hg 0).2.2 (h g (hg 0).1 (deg_of fun f => (hg f).2.1))

theorem ex_tr (N : Subgroup (Γ p)) (f : ℕ) [Fintype (N ⧸ (FiniteFieldFixingSubgroup p f).subgroupOf N)] :
    ∃ x : Ainf p, (∀ z ∈ (FiniteFieldFixingSubgroup p f).subgroupOf N, σA z.1 x = x) ∧
      ∑ q : N ⧸ (FiniteFieldFixingSubgroup p f).subgroupOf N, σA q.out.1 x = 1 := by
  let K : Subring (Fl p) := (iterateFrobenius (Fl p) p f.factorial).eqLocus (RingHom.id _)
  let χ : N ⧸ (FiniteFieldFixingSubgroup p f).subgroupOf N → K →* Fl p := fun q => ((σF q.out.1).comp K.subtype).toMonoidHom
  have inj : Function.Injective χ := fun a b e => by
    rw [← a.out_eq, ← b.out_eq]
    refine QuotientGroup.eq.2 fun β hβ => ?_
    have : σF a.out.1 β = σF b.out.1 β := DFunLike.congr_fun e ⟨β, hβ⟩
    change σF (a.out.1⁻¹ * b.out.1) β = β
    rw [σF_mul, ← this, ← σF_mul, inv_mul_cancel, σF_one]
  obtain ⟨β, hβ⟩ : ∃ β : K, ∑ q, χ q β ≠ 0 := by
    by_contra hn
    push Not at hn
    exact one_ne_zero (Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom K (Fl p)).comp χ inj)
      (fun _ => 1) (funext fun β => by simpa using hn β) 1)
  have hK : ∑ q, χ q β ∈ K := sum_mem fun q _ => show σF _ β.1 ^ _ = σF _ β.1 by
    rw [← map_pow]; exact congrArg _ β.2
  have u : IsUnit (∑ q, χ q β) := by
    have h1 : (∑ q, χ q β) ^ p ^ f.factorial = ∑ q, χ q β := hK
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (q_gt (p := p) f)
    rw [hm, pow_succ, mul_eq_right₀ hβ, pow_add, pow_one] at h1
    exact IsUnit.of_mul_eq_one _ h1
  have x1 : ∀ z ∈ (FiniteFieldFixingSubgroup p f).subgroupOf N, σA z.1 (tm β.1) = tm β.1 := fun z hz =>
    (WittVector.map_teichmuller _ _ _).trans (congrArg tm (hz β.1 β.2))
  obtain ⟨s, hs⟩ : IsUnit (∑ q : N ⧸ (FiniteFieldFixingSubgroup p f).subgroupOf N, σA q.out.1 (tm β.1)) := by
    rw [A_unit, map_sum]; exact u
  have s1 : ∀ g : N, σA g.1 s = s := fun g => by
    rw [hs, map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) (Equiv.sum_comp (MulAction.toPerm g)
      fun q : N ⧸ (FiniteFieldFixingSubgroup p f).subgroupOf N => σA q.out.1 (tm β.1))
    have := x1 _ (QuotientGroup.eq.1 (out_smul _ g q))
    rw [MulAction.toPerm_apply]
    conv_rhs => rw [← this, ← σA_mul]
    rw [← σA_mul]; simp
  have s2 : ∀ g : N, σA g.1 ↑s⁻¹ = ↑s⁻¹ := fun g =>
    (Units.inv_eq_of_mul_eq_one_right (by rw [← s1 g, ← map_mul]; simp)).symm
  exact ⟨tm β.1 * ↑s⁻¹, fun z hz => by rw [map_mul, x1 z hz, s2],
    by simp only [map_mul, s2, ← Finset.sum_mul, ← hs, Units.mul_inv]⟩

theorem exists_finite_field_surjects_frobenius_fixed (f : ℕ) : ∃ E₀ : PadicCoeffField p, FiniteDimensional ℚ_[p] E₀ ∧ ∀ E, E₀ ≤ E → ∀ (ψ : SpecialFibreComponents E) (β : Fl p),
    β ^ p ^ f.factorial = β → ∃ a, ψ a = β := by
  have hq := q_gt (p := p) f
  generalize p ^ f.factorial = q at hq
  have fin := O.fin_fix (R := Qp p) hq
  have := fin.to_subtype
  refine ⟨IntermediateField.adjoin _ {x : Qp p | x ^ q = x},
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun E hE ψ β hβ => ?_⟩
  have mo : (X ^ q - X : (Qp p)[X]).Monic := monic_X_pow_sub (by simpa using hq)
  obtain ⟨s, hs⟩ : ∃ s : Multiset (OE E), s.map Subtype.val = (X ^ q - X : (Qp p)[X]).roots :=
    CanLift.prf (cond := fun s => ∀ x ∈ s, x ∈ OE E) _ fun x hx => by
      have h1 : x ^ q = x := by simpa [sub_eq_zero] using (mem_roots mo.ne_zero).1 hx
      refine ⟨hE (IntermediateField.subset_adjoin _ _ h1), not_lt.1 fun h => ?_⟩
      have := pow_lt_pow_right₀ h hq
      rw [← norm_pow x q, h1, pow_one] at this
      exact this.false
  have e : (X ^ q - X : (OE E)[X]) = (s.map fun a => X - C a).prod :=
    map_injective (OE E).val.toRingHom Subtype.val_injective (by
      rw [Polynomial.map_multiset_prod, Multiset.map_map]
      simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, Function.comp_def]
      rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic mo, ← hs, Multiset.map_map]; rfl)
  have := congrArg (eval₂RingHom ψ.toRingHom β) e
  rw [map_multiset_prod, Multiset.map_map] at this
  simp only [coe_eval₂RingHom, eval₂_sub, eval₂_X_pow, eval₂_X, hβ, sub_self, Function.comp_def, eval₂_C] at this
  obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 this.symm)
  exact ⟨a, (sub_eq_zero.1 ha).symm⟩

variable {E : PadicCoeffField p}
instance actJ : MulAction (Γ p) (SpecialFibreComponents E) where
  smul g ψ := ⟨(σF g).comp ψ.toRingHom, fun a => (congrArg (σF g) (ψ.commutes a)).trans
    (congrArg (fun x : Ainf p => x.coeff 0) ((σA g).commutes a))⟩
  one_smul _ := AlgHom.ext fun _ => σF_one _
  mul_smul g h _ := AlgHom.ext fun _ => σF_mul g h _
theorem smul_J (g : Γ p) (ψ : SpecialFibreComponents E) (a) : (g • ψ) a = σF g (ψ a) := rfl
theorem red_σ (g : Γ p) (ψ : SpecialFibreComponents E) (r) : red (g • ψ) (coeffTensorMap _ (σA g) r) = σF g (red ψ r) := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add x y a b => simp only [map_add, a, b]
  | tmul a b => rw [O.coeffTensorMap_tmul, O.red_tmul, O.red_tmul, map_mul]; rfl
variable [FiniteDimensional ℚ_[p] E]
theorem σ_eps (g : Γ p) (ψ : SpecialFibreComponents E) : coeffTensorMap _ (σA g) (O.eps ψ) = O.eps (g • ψ) :=
  O.idem_eq ((O.eps_idem ψ).map _) (O.eps_idem _) fun ψ' => by
    rw [← smul_inv_smul g ψ', red_σ, O.red_eps, O.red_eps]
    simp only [smul_left_cancel_iff]
    split_ifs <;> simp
theorem completeOrthogonalIdempotents_specialFibre [Fintype (SpecialFibreComponents E)] : CompleteOrthogonalIdempotents (O.eps (E := E)) := by
  have o : OrthogonalIdempotents (O.eps (E := E)) := ⟨O.eps_idem, fun a b h =>
    O.idem_eq ((O.eps_idem a).mul (O.eps_idem b)) .zero fun ψ => by
      rw [map_mul, O.red_eps, O.red_eps]
      by_cases e : ψ = a
      · simp [e, h]
      · simp [e]⟩
  exact ⟨o, O.idem_eq o.isIdempotentElem_sum .one fun ψ => by simp [O.red_eps]⟩
end
end PadicHodge.V
end
