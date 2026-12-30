import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.DerivationsCharP.Derivations
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CharPDerivations
open ArtinAllFields.Gal IsLocalRing Polynomial
open scoped TrivSqZeroExt IntermediateField nonZeroDivisors

def deg {L K : Type} [Field L] [Field K] (f : L →+* K) : ℕ :=
  letI := f.toAlgebra
  Module.finrank L K

theorem deg_comp {L K M : Type} [Field L] [Field K] [Field M] (f : L →+* K) (g : K →+* M) :
    deg (g.comp f) = deg f * deg g := by
  let _ := f.toAlgebra
  let _ := g.toAlgebra
  let _ := (g.comp f).toAlgebra
  have : IsScalarTower L K M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (Module.finrank_mul_finrank L K M).symm

theorem deg_eq_card {L K ι : Type} [Field L] [Field K] [Fintype ι] (f : L →+* K) (v : ι → K)
    (li : ∀ c : ι → L, ∑ i, f (c i) * v i = 0 → ∀ i, c i = 0)
    (sp : ∀ x, ∃ c : ι → L, ∑ i, f (c i) * v i = x) : deg f = Fintype.card ι := by
  let _ := f.toAlgebra
  have hli : LinearIndependent L v := Fintype.linearIndependent_iff.2 fun c hc => li c (by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hc)
  refine Module.finrank_eq_card_basis (Module.Basis.mk hli fun x _ => ?_)
  obtain ⟨c, rfl⟩ := sp x
  exact sum_mem fun i _ => by
    have := Submodule.smul_mem (Submodule.span L (Set.range v)) (c i) (Submodule.subset_span ⟨i, rfl⟩)
    rwa [Algebra.smul_def] at this

theorem deg_frobenius_eq {p : ℕ} [Fact p.Prime] {L K : Type} [Field L] [Field K] [CharP L p] [CharP K p]
    (g : L →+* K) (hg : deg g ≠ 0) : deg (frobenius K p) = deg (frobenius L p) := by
  have h : g.comp (frobenius L p) = (frobenius K p).comp g := RingHom.ext fun x => by simp [frobenius_def]
  have := congrArg deg h
  rw [deg_comp, deg_comp, Nat.mul_comm] at this
  exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hg) this).symm

section field
variable {p : ℕ} [hp : Fact p.Prime] {K k : Type} [Field K] [CharP K p] [Field k] (f : K →+* k)

def Good (p : ℕ) (f : K →+* k) (F : Subfield K) (E : IntermediateField F K) : Prop :=
  ∃ (m : ℕ) (a : Fin m → E), Module.finrank F E = p ^ m ∧
    (∀ v : Fin m → k, ∃ φ : E →+* TrivSqZeroExt k k, (∀ x, (φ x).fst = f x.1) ∧
      (∀ r : F, (φ (algebraMap F E r)).snd = 0) ∧ ∀ i, (φ (a i)).snd = v i) ∧
    ∀ d : Der f ∅, (∀ i, d.1 (a i).1 = 0) → ∀ x ∈ E, d.1 x = 0

theorem good_step (F : Subfield K) [FiniteDimensional F K] (hpow : ∀ x : K, ∃ r : F, (r : K) = x ^ p)
    (E : IntermediateField F K) (hgood : Good p f F E) (hE : E ≠ ⊤) :
    ∃ E', Good p f F E' ∧ Module.finrank F E < Module.finrank F E' := by
  have ck : CharP k p := (RingHom.charP_iff f f.injective p).1 ‹_›
  obtain ⟨m, a, hm, hlift, hdet⟩ := hgood
  obtain ⟨x, -, hx⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 hE)
  obtain ⟨r, hr⟩ := hpow x
  set c : E := algebraMap F E r with hc_def
  have hc : (c : K) = x ^ p := hr
  have : CharP E p := (RingHom.charP_iff (algebraMap E K) (algebraMap E K).injective p).2 ‹_›
  have hirr : Irreducible (X ^ p - C c) := X_pow_sub_C_irreducible_of_prime hp.out fun b hb => hx (by
    have : ((b : K) - x) ^ p = 0 := by rw [sub_pow_char, ← hc, ← hb]; simp
    have := pow_eq_zero_iff hp.out.ne_zero |>.1 this
    rw [← sub_eq_zero.1 this]; exact b.2)
  have hroot : aeval x (X ^ p - C c) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C]; exact sub_eq_zero.2 hc.symm
  have hmin : minpoly E x = X ^ p - C c :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot (monic_X_pow_sub_C c hp.out.ne_zero)).symm
  have hint : IsIntegral E x := Algebra.IsIntegral.isIntegral x
  let E' : IntermediateField F K := (IntermediateField.adjoin E {x}).restrictScalars F
  have hfin : Module.finrank F E' = p ^ (m + 1) := by
    have h1 := Module.finrank_mul_finrank F E E⟮x⟯
    rw [IntermediateField.adjoin.finrank hint, hmin, natDegree_X_pow_sub_C, hm] at h1
    rw [pow_succ, h1]
    rfl
  have le : E ≤ E' := fun y hy => (IntermediateField.algebraMap_mem E⟮x⟯ ⟨y, hy⟩ : _)
  let a' : Fin (m + 1) → E' := Fin.snoc (fun i => IntermediateField.inclusion le (a i))
    ⟨x, IntermediateField.mem_adjoin_simple_self E x⟩
  refine ⟨E', ⟨m + 1, a', hfin, fun v => ?_, fun d hd y hy => ?_⟩, ?_⟩
  · obtain ⟨φ, φf, φF, φa⟩ := hlift (fun i => v i.castSucc)
    let _ : Algebra E (TrivSqZeroExt k k) := φ.toAlgebra
    let y : TrivSqZeroExt k k := TrivSqZeroExt.inl (f x) + TrivSqZeroExt.inr (v (Fin.last m))
    let pb := IntermediateField.adjoin.powerBasis hint
    have hy : aeval y (minpoly E pb.gen) = 0 := by
      rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen, hmin, map_sub, map_pow, aeval_X, aeval_C,
        sub_eq_zero]
      change y ^ p = φ c
      ext
      · rw [φf, hc]; simp [y]
      · rw [φF]; simp [y, CharP.cast_eq_zero]
    let ψ := pb.lift y hy
    let ψ' : E' →+* TrivSqZeroExt k k := ψ.toRingHom
    have hψ : ∀ e : E, ψ' (IntermediateField.inclusion le e) = φ e := fun e => ψ.commutes e
    have hψx : ψ' ⟨x, IntermediateField.mem_adjoin_simple_self E x⟩ = y := pb.lift_gen y hy
    refine ⟨ψ', fun z => ?_, fun s => ?_, fun i => ?_⟩
    · have key : ((TrivSqZeroExt.fstHom k k k).toRingHom.comp ψ.toRingHom) =
          f.comp (algebraMap E⟮x⟯ K) := by
        let _ : Algebra E k := (f.comp (algebraMap E K)).toAlgebra
        let A : E⟮x⟯ →ₐ[E] k := AlgHom.mk ((TrivSqZeroExt.fstHom k k k).toRingHom.comp ψ.toRingHom)
          fun e => (congrArg TrivSqZeroExt.fst (ψ.commutes e)).trans (φf e)
        let B : E⟮x⟯ →ₐ[E] k := AlgHom.mk (f.comp (algebraMap E⟮x⟯ K)) fun e => rfl
        have : A = B := pb.algHom_ext ((congrArg TrivSqZeroExt.fst (pb.lift_gen y hy)).trans (by simp [y, B]; rfl))
        exact congrArg AlgHom.toRingHom this
      exact RingHom.congr_fun key z
    · exact (congrArg TrivSqZeroExt.snd (hψ (algebraMap F E s))).trans (φF s)
    · induction i using Fin.lastCases with
      | last => simp only [a', Fin.snoc_last, hψx]; simp [y]
      | cast i => simp only [a', Fin.snoc_castSucc, hψ, φa]
  · let Z : Subfield K :=
      { carrier := {z | d.1 z = 0}
        mul_mem' := fun {u w} hu hw => by simp_all [d.2.2.1]
        one_mem' := der_one d
        add_mem' := fun {u w} hu hw => by simp_all [d.2.1]
        zero_mem' := der_zero d
        neg_mem' := fun {u} hu => by
          have := d.2.1 (-u) u; simp_all [der_zero]
        inv_mem' := fun u hu => by
          rcases eq_or_ne u 0 with rfl | h0
          · rw [inv_zero]; exact hu
          have e := d.2.2.1 u u⁻¹
          rw [mul_inv_cancel₀ h0, der_one, show d.1 u = 0 from hu, mul_zero, add_zero] at e
          exact (mul_eq_zero.1 e.symm).resolve_left ((map_ne_zero f).2 h0) }
    have hd' := hdet d fun i => by simpa [a'] using hd i.castSucc
    have hx' : d.1 x = 0 := by simpa [a'] using hd (Fin.last m)
    have : IntermediateField.adjoin E {x} ≤ Z.toIntermediateField fun e => hd' e.1 e.2 :=
      IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 hx')
    exact this hy
  · rw [hfin, hm]; exact Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self m)

theorem finrank_der_field {n : ℕ} (hn : deg (frobenius K p) = p ^ n) : Module.finrank k (Der f ∅) = n := by
  classical
  let F : Subfield K := (frobenius K p).fieldRange
  have ck : CharP k p := (RingHom.charP_iff f f.injective p).1 ‹_›
  have hF : Module.finrank F K = p ^ n := by
    let _ := (frobenius K p).toAlgebra
    let i : K ≃+* F := RingEquiv.ofBijective ((frobenius K p).rangeRestrictField)
      ⟨RingHom.injective _, fun ⟨_, x, e⟩ => ⟨x, Subtype.ext e⟩⟩
    rw [← hn]
    exact (Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl K) (RingHom.ext fun _ => rfl)).symm
  have : FiniteDimensional F K := Module.finite_of_finrank_pos (hF ▸ pow_pos hp.out.pos n)
  have hpow : ∀ x : K, ∃ r : F, (r : K) = x ^ p := fun x => ⟨⟨x ^ p, x, rfl⟩, rfl⟩
  have dF : ∀ d : Der f ∅, ∀ r : F, d.1 r = 0 := by
    rintro d ⟨_, y, rfl⟩
    show d.1 (y ^ p) = 0
    simp [der_pow]
  have hbot : Good p f F ⊥ := by
    refine ⟨0, Fin.elim0, by simp [IntermediateField.finrank_bot], fun v => ⟨(TrivSqZeroExt.inlHom k k).comp
      (f.comp (algebraMap (⊥ : IntermediateField F K) K)), fun x => rfl, fun r => rfl, fun i => i.elim0⟩, fun d _ x hx => ?_⟩
    obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hx
    exact dF d r
  have step : ∀ E, Good p f F E → E ≠ ⊤ → ∃ E', Good p f F E' ∧ Module.finrank F E < Module.finrank F E' :=
    fun E hE => good_step f F hpow E hE
  obtain ⟨E, hE, hmax⟩ : ∃ E, Good p f F E ∧ ∀ E', Good p f F E' → Module.finrank F E' ≤ Module.finrank F E := by
    let P : ℕ → Prop := fun j => ∃ E, Good p f F E ∧ Module.finrank F E = j
    have hb : ∀ E : IntermediateField F K, Module.finrank F E ≤ Module.finrank F K :=
      fun E => E.toSubalgebra.toSubmodule.finrank_le
    obtain ⟨E, hE, e⟩ := Nat.findGreatest_spec (P := P) (hb ⊥) ⟨⊥, hbot, rfl⟩
    exact ⟨E, hE, fun E' h' => e ▸ Nat.le_findGreatest (hb E') ⟨E', h', rfl⟩⟩
  have htop : E = ⊤ := by
    by_contra h
    obtain ⟨E', h', lt⟩ := step E hE h
    exact (hmax E' h').not_gt lt
  subst htop
  obtain ⟨m, a, hm, hlift, hdet⟩ := hE
  rw [IntermediateField.finrank_top', hF] at hm
  obtain rfl := Nat.pow_right_injective hp.out.two_le hm
  let e : Der f ∅ →ₗ[k] (Fin n → k) :=
    { toFun := fun d i => d.1 (a i).1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have inj : Function.Injective e := (injective_iff_map_eq_zero e).2 fun d hd =>
    Subtype.ext (funext fun x => hdet d (congrFun hd) x IntermediateField.mem_top)
  have surj : Function.Surjective e := fun v => by
    obtain ⟨φ, φf, -, φa⟩ := hlift v
    let ψ : K →+* TrivSqZeroExt k k := φ.comp (IntermediateField.topEquiv (F := F) (E := K)).symm.toRingHom
    exact ⟨⟨_, snd_mem_der ψ (fun x => φf _) (by simp)⟩, funext fun i => φa i⟩
  exact (LinearEquiv.ofBijective e ⟨inj, surj⟩).finrank_eq.trans (Module.finrank_fin_fun k)

end field

section series
variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [CommRing k] [IsDomain k] [CharP k p] [PerfectRing k p] {n : ℕ}

open MvPowerSeries in
theorem deg_frobenius_series [CharP (FractionRing (MvPowerSeries (Fin n) k)) p] :
    deg (frobenius (FractionRing (MvPowerSeries (Fin n) k)) p) = p ^ n := by
  classical
  let A := MvPowerSeries (Fin n) k
  let L := FractionRing A
  have p0 := hp.out.ne_zero
  let u : (Fin n → Fin p) → (Fin n →₀ ℕ) := fun e => Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)
  let v : (Fin n → Fin p) → A := fun e => MvPowerSeries.monomial (u e) 1
  have key : ∀ (c : A) (t : Fin n →₀ ℕ) (e e' : Fin n → Fin p),
      MvPowerSeries.coeff (p • t + u e) (c ^ p * v e') = if e' = e then MvPowerSeries.coeff t c ^ p else 0 := by
    intro c t e e'
    rw [MvPowerSeries.coeff_mul_monomial, mul_one, ← MvPowerSeries.map_frobenius_expand p p0]
    split_ifs with hle he he
    · subst he; rw [add_tsub_cancel_right, MvPowerSeries.coeff_map, MvPowerSeries.coeff_expand_smul, frobenius_def]
    · rw [MvPowerSeries.coeff_map]
      suffices h0 : MvPowerSeries.coeff (p • t + u e - u e') (MvPowerSeries.expand p p0 c) = 0 by rw [h0, map_zero]
      by_contra h0
      obtain ⟨i, -, hi : p • i = _⟩ := MvPowerSeries.support_expand_subset p p0 c h0
      refine he (funext fun j => Fin.ext ?_)
      have h1 : p * i j = p * t j + (e j : ℕ) - (e' j : ℕ) := by simpa [u] using DFunLike.congr_fun hi j
      have h2 : (e' j : ℕ) ≤ p * t j + e j := by simpa [u] using hle j
      have h3 : (p * t j + (e j : ℕ)) % p = (p * i j + (e' j : ℕ)) % p := by congr 1; omega
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt (e j).isLt, Nat.mod_eq_of_lt (e' j).isLt] using h3.symm
    · subst he; exact absurd le_add_self hle
    · rfl
  have hcoeff : ∀ (c : (Fin n → Fin p) → A) (t : Fin n →₀ ℕ) (e : Fin n → Fin p),
      MvPowerSeries.coeff (p • t + u e) (∑ e', c e' ^ p * v e') = MvPowerSeries.coeff t (c e) ^ p := by
    intro c t e
    simp [key]
  refine (deg_eq_card _ (fun e => algebraMap A L (v e)) (fun c hc e => ?_) fun x => ?_).trans (by simp)
  · obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite A⁰ c
    choose a ha using hb
    have h : ∑ e', a e' ^ p * v e' = 0 := IsFractionRing.injective A L (by
      rw [map_sum, map_zero]
      calc _ = algebraMap A L (b : A) ^ p * ∑ e', frobenius L p (c e') * algebraMap A L (v e') := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun e' _ => by
              rw [map_mul, map_pow, ha, Algebra.smul_def, mul_pow, frobenius_def, mul_assoc]
        _ = 0 := by rw [hc, mul_zero])
    have : a e = 0 := MvPowerSeries.ext fun t => by
      have := hcoeff a t e
      rw [h, map_zero] at this
      rw [map_zero]; exact eq_zero_of_pow_eq_zero this.symm
    have := ha e
    simp only [‹a e = 0›, map_zero, Algebra.smul_def] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors L le_rfl b.2)
  · obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective A x
    let a' := a * b ^ (p - 1)
    let c : (Fin n → Fin p) → A := fun e t => (frobeniusEquiv k p).symm (MvPowerSeries.coeff (p • t + u e) a')
    have hsum : ∑ e, c e ^ p * v e = a' := MvPowerSeries.ext fun m => by
      let t : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => m j / p
      let e : Fin n → Fin p := fun j => ⟨m j % p, Nat.mod_lt _ hp.out.pos⟩
      have hm : p • t + u e = m := Finsupp.ext fun j => by simpa [t, e, u] using Nat.div_add_mod (m j) p
      have hc := hcoeff c t e
      rw [hm] at hc
      rw [hc]
      show ((frobeniusEquiv k p).symm (MvPowerSeries.coeff (p • t + u e) a')) ^ p = _
      rw [frobeniusEquiv_symm_pow_p, hm]
    have hb0 : algebraMap A L b ≠ 0 := IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors L le_rfl hb
    refine ⟨fun e => algebraMap A L (c e) / algebraMap A L b, ?_⟩
    calc _ = (∑ e, algebraMap A L (c e ^ p * v e)) / algebraMap A L b ^ p := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun e _ => by rw [frobenius_def, div_pow, map_mul, map_pow]; exact div_mul_eq_mul_div _ _ _
      _ = _ := by
          rw [← map_sum, hsum, div_eq_div_iff (pow_ne_zero _ hb0) hb0, map_mul, map_pow, mul_assoc, pow_sub_one_mul p0]

end series

end ArtinAllFieldsProofs.CharPDerivations
