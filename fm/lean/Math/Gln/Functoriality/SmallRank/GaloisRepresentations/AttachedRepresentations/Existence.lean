import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnramifiedCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.LocalGlobalCompatibility
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.GeneralLinearGroup
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnlinkedPrincipalSeries
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)

noncomputable section
namespace PolarisedDeformation
namespace kc
variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {n : ℕ}

theorem mem_pt (p : ℕ) {P : Ideal Zb} (hP : P.IsMaximal) :
    (p : 𝓞 K) ∈ (pt K P hP).v.asIdeal ↔ (p : Zb) ∈ P := by
  change (p : 𝓞 K) ∈ P.under (𝓞 K) ↔ _
  rw [Ideal.under_def, Ideal.mem_comap, map_natCast]

theorem scAt_of [IsCMField K] {π : Cusp K (Fin n)} (hn : 0 < n) {P : Ideal Zb} (spl : Spl K P) (sc : IsSupercuspidalAt₂ π P)
    (nl : (l : Zb) ∉ P) : ∃ hP, UnitarySimilitudeShimura.ScAt π l (pt K P hP).v := by
  obtain ⟨hP, cu⟩ := sc
  exact ⟨hP, (ke.spl_iff K _ hP).1 spl, ⟨hn, BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π _, LocalHarmonicAnalysis.LinkedSegments.Cu.sc cu⟩, fun h => nl ((mem_pt l hP).1 h)⟩

theorem hasOtherSupercuspidalPlace_transfer [IsCMField K] {π : Cusp K (Fin n)} (hn : 0 < n) {P : Ideal Zb} (h : HasOtherSupercuspidalPlace l π P) : UnitarySimilitudeShimura.ExistsPlaceOverOtherPrime π l P := by
  obtain ⟨P', spl, sc, nl, far⟩ := h
  obtain ⟨hP', s⟩ := scAt_of hn spl sc nl
  exact ⟨_, s, fun p pp hp m => far p pp hp ((mem_pt p hP').1 m)⟩

theorem far_of {P₁ : Ideal Zb} (hP₁ : P₁.IsMaximal) : ∃ B : Finset ℕ, ∀ P, Off B P → Far P P₁ := by
  obtain ⟨p, pp, hp⟩ := ke.prime_mem (K := ⊥) inferInstance hP₁
  refine ⟨{p}, fun P o q qq hq hq1 => ?_⟩
  by_cases e : q = p
  · exact o p (Finset.mem_singleton_self p) pp (e ▸ hq)
  · have c : IsCoprime (q : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes qq pp).2 e)
    obtain ⟨a, b, hab⟩ := c.map (Int.castRingHom Zb)
    apply hP₁.ne_top
    rw [Ideal.eq_top_iff_one, ← hab]
    simp only [eq_intCast, Int.cast_natCast]
    exact add_mem (Ideal.mul_mem_left _ _ hq1) (Ideal.mul_mem_left _ _ hp)

theorem hp_loc (π : Cusp K (Fin n)) (P : Ideal Zb) (hP : P.IsMaximal) :
    ((AutomorphicTensorProduct.sat (π.loc (pt K P hP).v)).map fun a =>
      X - C ((SymplecticTransfer.qv (pt K P hP).v : ℂ) ^ ((n - 1) / 2) * a)).prod = hp π (hf n) P hP := by
  have q : ((SymplecticTransfer.qv (pt K P hP).v : ℝ) : ℂ) = (GaloisComparison.qq K P : ℂ) := by
    rw [SymplecticTransfer.qv, Complex.ofReal_natCast, ka.absNorm_pt]
  simp only [hp, q, zpow_natCast]

theorem frob {π : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {R : Rep n (Ol l)} {P : Ideal Zb} {hP : P.IsMaximal}
    (L : UnitarySimilitudeShimura.LocalGaloisConditions π ι R P hP) (nl : (l : Zb) ∉ P) (s : Sph π P) : UnramifiedWithFrobeniusCharpoly ι K P R (hp π (hf n) P hP) := by
  obtain ⟨_, s⟩ := s
  have := L.u nl s
  exact ⟨this.1, fun φ hφ => (this.2 φ hφ).trans (hp_loc π P hP)⟩

theorem gen_inv' {H : Subgroup G} {r : Rep n (Ol l)} (h : IsRep H r) {g : G} (hg : g ∈ H) :
    gen r g⁻¹ = (gen r g)⁻¹ := by
  have one : r 1 = 1 := by
    have := h.1 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact mul_eq_left.1 this.symm
  refine eq_inv_of_mul_eq_one_left ?_
  have := h.1 g⁻¹ (inv_mem hg) g hg
  rw [inv_mul_cancel, one] at this
  simp only [gen, ← map_mul, ← this, map_one]

lemma cyclotomic_pow_mul_trace_conj_eq_trace_inv {k : Fld} {r : Rep n (Ol l)} (hr : IsRep (Gal k) r) (hcsd : UnitarySimilitudeShimura.IsConjugateSelfDual k r) {c : G} (hc : AutomorphicRepresentationsGL.IsCx c)
    {g : G} (hg : g ∈ Gal k) :
    eps l g ^ (n - 1) * (gen r (c * g * c⁻¹)).val.trace = (gen r g⁻¹).val.trace := by
  obtain ⟨X, hX⟩ := hcsd c hc
  have h := hX g hg
  set s := eps l g ^ (n - 1)
  set A := (gen r (c * g * c⁻¹)).val
  have hb : (gen r g).valᵀ * (gen r g⁻¹).valᵀ = 1 := by
    rw [← Matrix.transpose_mul, gen_inv' hr hg, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.transpose_one]
  have e : s • A = X.val * (gen r g⁻¹).valᵀ * (X⁻¹ : GL (Fin n) (Ql l)).val := by
    calc s • A = s • A * (X.val * ((gen r g).valᵀ * (gen r g⁻¹).valᵀ) * (X⁻¹ : GL (Fin n) (Ql l)).val) := by
          rw [hb, Matrix.mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
      _ = (s • (A * X.val * (gen r g).valᵀ)) * (gen r g⁻¹).valᵀ * (X⁻¹ : GL (Fin n) (Ql l)).val := by
          simp only [Matrix.smul_mul, Matrix.mul_assoc]
      _ = _ := by rw [h]
  have := congrArg Matrix.trace e
  rw [Matrix.trace_smul, Matrix.trace_units_conj, Matrix.trace_transpose, smul_eq_mul] at this
  exact this

theorem pol_of {R : Rep n (Ol l)} (cm : CM (kp K) K) (rep : IsRep (Gal K) R) (cs : UnitarySimilitudeShimura.IsConjugateSelfDual K R) :
    Pol (kp K) K (eps l) (gen R) := by
  intro s hs hs' g hg
  obtain ⟨φ⟩ : Nonempty (Qb →+* ℂ) := ⟨(IsAlgClosed.lift (R := ℚ) (M := ℂ) : Qb →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
  have hcK : c ∉ Gal K := cm.cx c ⟨φ, hc⟩
  have hcF : c ∈ Gal (kp K) := kb.conj_mem ⟨φ, hc⟩
  have hh : c⁻¹ * s ∈ Gal K := cm.two _ (inv_mem hcF) _ hs (fun h => hcK (inv_mem_iff.1 h)) hs'
  set h := c⁻¹ * s with hd
  have hg' : h * g * h⁻¹ ∈ Gal K := mul_mem (mul_mem hh hg) (inv_mem hh)
  have t := cyclotomic_pow_mul_trace_conj_eq_trace_inv rep cs (c := c) ⟨φ, hc⟩ hg'
  have e1 : eps l (h * g * h⁻¹) = eps l g := by simpa using GaloisComparison.eps_conj l h⁻¹ g
  have e2 : c * (h * g * h⁻¹) * c⁻¹ = s * g * s⁻¹ := by rw [hd]; group
  have gm : ∀ a ∈ Gal K, ∀ b ∈ Gal K, gen R (a * b) = gen R a * gen R b := fun a ha b hb => by
    simp only [gen, rep.1 a ha b hb, map_mul]
  have e3 : (gen R (h * g * h⁻¹)⁻¹).val.trace = (gen R g⁻¹).val.trace := by
    rw [show (h * g * h⁻¹)⁻¹ = h * g⁻¹ * h⁻¹ by group, gm _ (mul_mem hh (inv_mem hg)) _ (inv_mem hh),
      gm _ hh _ (inv_mem hg), show gen R h⁻¹ = (gen R h)⁻¹ from gen_inv' rep hh, Units.val_mul, Units.val_mul]
    exact Matrix.trace_units_conj _ _
  rw [e1, e2, e3] at t
  exact t

theorem ga (h : UnitarySimilitudeShimura.GaloisRepOfCuspidalGL) (ι : Ql l ≃+* ℂ) (π : Cusp K (Fin n)) (P₁ : Ideal Zb) (rg : Rg π) (wl : WeightZeroOrSplitOverEll l π)
    (spl : Spl K P₁) (sc : IsSupercuspidalAt₂ π P₁) (nl : (l : Zb) ∉ P₁) : ∃ R : Rep n (Ol l), IsAttachedIntegerExponent π ι (hf n) R ∧
      AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R) ∧ Pol (kp K) K (eps l) (gen R) ∧ ∀ P hP, HasOtherSupercuspidalPlace l π P → UnitarySimilitudeShimura.LocalGaloisConditions π ι R P hP := by
  obtain ⟨_, u⟩ := fd_cm K rg.fd
  obtain ⟨un, _, cs⟩ := rg.conjSelfDual₂
  obtain ⟨⟨E₀, iq, le, two⟩, rq⟩ := rg.fd.2
  have hn : 0 < n := by have := rg.one; omega
  obtain ⟨hP₁, s⟩ := scAt_of (l := l) hn spl sc nl
  obtain ⟨r, h1, h2, h3, h4⟩ := h K E₀ n π l ι ⟨iq, le, rq, two⟩ u rg.odd rg.one ⟨rg.ra, cs⟩
    (fun w => by
      have e := ka.place_point_of_place w
      rcases rg.gd _ (WeilDeligneTheory.ptV K w).max with h | ⟨_, h⟩
      · left
        have := (ke.spl_iff K _ (WeilDeligneTheory.ptV K w).max).1 h
        rwa [e] at this
      · right
        rwa [e] at h) ⟨_, s⟩
    (wl.imp id fun h w hw => by
      have e := ka.place_point_of_place w
      have m : (l : Zb) ∈ (WeilDeligneTheory.ptV K w).P := (mem_pt l (WeilDeligneTheory.ptV K w).max).1 (by rw [e]; exact hw)
      have := (ke.spl_iff K _ (WeilDeligneTheory.ptV K w).max).1 (h _ (WeilDeligneTheory.ptV K w).max m)
      rwa [e] at this)
  have lg : ∀ P hP, HasOtherSupercuspidalPlace l π P → UnitarySimilitudeShimura.LocalGaloisConditions π ι r P hP := fun P hP o => h4 P hP (hasOtherSupercuspidalPlace_transfer hn o)
  refine ⟨r, ?_, h2, pol_of rg.fd.1 h1 h3, lg⟩
  obtain ⟨B, hB⟩ := ka.sph_AE π
  obtain ⟨B₂, hB₂⟩ := far_of hP₁
  refine ⟨h1, B ∪ B₂ ∪ {l}, fun P hP o => ?_⟩
  have o1 : Off B P := fun p m => o p (by simp [m])
  have o2 : Off B₂ P := fun p m => o p (by simp [m])
  have o3 : (l : Zb) ∉ P := o l (by simp) Fact.out
  have sp := hB P hP o1
  exact ⟨sp, frob (lg P hP ⟨P₁, spl, sc, nl, hB₂ P o2⟩) o3 sp⟩

end kc
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)

noncomputable section
namespace PolarisedDeformation
namespace kc
variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {n : ℕ}

theorem map_cons' {α : Type*} {m : ℕ} (x : α) (a : Fin m → α) :
    Finset.univ.val.map (Fin.cons x a : Fin (m + 1) → α) = x ::ₘ Finset.univ.val.map a := by
  simp [Fin.univ_succ, Function.comp_def, Finset.cons_val, Finset.map_val, Multiset.map_map]

theorem rel_fin {α β : Type*} {r : α → β → Prop} {A : Multiset α} {B : Multiset β} (h : Multiset.Rel r A B) :
    ∃ (m : ℕ) (a : Fin m → α) (b : Fin m → β), A = Finset.univ.val.map a ∧ B = Finset.univ.val.map b ∧
      ∀ i, r (a i) (b i) := by
  induction h with
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp, by simp, fun i => i.elim0⟩
  | @cons x y s t hab _ ih =>
    obtain ⟨m, a, b, e1, e2, h⟩ := ih
    refine ⟨m + 1, Fin.cons x a, Fin.cons y b, by rw [map_cons', e1], by rw [map_cons', e2], fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hab
    · simpa using h j

theorem nu_add (x : WeilDeligneTheory.Pt) (z w : ℂ) : BaseChangeAndInduction.nu x (z + w) = BaseChangeAndInduction.nu x z * BaseChangeAndInduction.nu x w :=
  MonoidHom.ext fun a => Units.ext (by
    have q0 : ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ _
    rw [MonoidHom.mul_apply, Units.val_mul, kb.normPowerChar_apply_eq_cpow, kb.normPowerChar_apply_eq_cpow, kb.normPowerChar_apply_eq_cpow, ← Complex.cpow_add _ _ q0]
    congr 1
    ring)

theorem no_link {x : WeilDeligneTheory.Pt} {a b : BaseChangeAndInduction.Chr x} {z w : ℂ} (hz : |z.re| < 1 / 2) (hw : |w.re| < 1 / 2)
    (ha : ∀ u, ‖(a u : ℂ)‖ = ‖(BaseChangeAndInduction.nu x z u : ℂ)‖) (hb : ∀ u, ‖(b u : ℂ)‖ = ‖(BaseChangeAndInduction.nu x w u : ℂ)‖) :
    a ≠ b * BaseChangeAndInduction.nu x 1 := fun e => by
  have : z.re = (w + 1).re := kb.re_eq x fun u => by
    rw [← ha, e, nu_add, MonoidHom.mul_apply, MonoidHom.mul_apply, Units.val_mul, Units.val_mul, norm_mul, norm_mul, hb]
  simp only [Complex.add_re, Complex.one_re] at this
  rw [abs_lt] at hz hw
  linarith [hz.2, hw.1]

theorem exists_fin_chars_of_principalSeries {π : Cusp K (Fin n)} {P : Ideal Zb} {X : Multiset (G → ℂ)} (hn : 0 < n) (h : IsUnlinkedPrincipalSeries π P X) :
    ∃ (hP : P.IsMaximal) (ξ : Fin n → BaseChangeAndInduction.Chr (pt K P hP)) (b : Fin n → G → ℂ), X = Finset.univ.val.map b ∧
      (∀ i, Continuous (ξ i)) ∧ supp (clP π P hP) = Finset.univ.val.map (fun i => BaseChangeAndInduction.ch (ξ i)) ∧
      (∀ i j, ξ i ≠ ξ j * BaseChangeAndInduction.nu _ 1) ∧ ∀ i, ∀ g ∈ Ine P ⊓ Gal K, WeilDeligneTheory.chQ (pt K P hP) (ξ i) g = b i g := by
  obtain ⟨hP, Y, hs, hY, hr⟩ := h
  obtain ⟨m, a, b, rfl, rfl, hab⟩ := rel_fin hr
  have dmn : dm (clP π P hP) = n := BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent π _
  have hm : m = n := by
    have c := kb.card_eq_dm_of_supp_eq_map_ch (by rw [dmn]; exact hn) _ (fun χ h => (hY χ h).1) hs
    simpa [dmn] using c
  subst hm
  have mem : ∀ i, a i ∈ Finset.univ.val.map a := fun i => Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  refine ⟨hP, a, b, rfl, fun i => (hY _ (mem i)).1, by rw [hs, Multiset.map_map]; rfl, fun i j => ?_, hab⟩
  obtain ⟨-, z, hz, nz⟩ := hY _ (mem i)
  obtain ⟨-, w, hw, nw⟩ := hY _ (mem j)
  exact no_link hz hw nz nw
end kc

theorem gAL (h : UnitarySimilitudeShimura.GaloisRepOfCuspidalGL) : GaloisRepresentationAtSplitPlace := by
  intro l n _ K _ ι π P₁ rg wl spl sc nl
  obtain ⟨R, att, ss, pol, lg⟩ := kc.ga h ι π P₁ rg wl spl sc nl
  have hn : 0 < n := by have := rg.one; omega
  refine ⟨R, att, ss, pol, fun P hP o => ⟨fun nP => ⟨fun s => kc.frob (lg P hP o) nP s, fun X ps => ?_⟩,
    fun il w ⟨_, s⟩ => ?_⟩⟩
  · obtain ⟨hP', ξ, b, rfl, cont, sp, lk, hχ⟩ := kc.exists_fin_chars_of_principalSeries hn ps
    obtain ⟨⟨e, he, hR⟩, tr⟩ := (lg P hP' o).ps nP ξ cont sp lk
    exact kc.inertialType_of_galoisChar_eq att.1 he hR tr b hχ
  · obtain ⟨c, M, d, b⟩ := (lg P hP o).cr il w s
    exact ⟨c, M, d, fun j _ a ha => b j a ha⟩

theorem galoisWeilCompatibility_of_galoisRepOfCuspidalGL (h : UnitarySimilitudeShimura.GaloisRepOfCuspidalGL) : TameTaylorWilesSystems.T.GaloisWeilCompatibility := by
  intro l n _ K _ ι π R P hP ξ rg w0 att ss oth nP cont sp lk
  obtain ⟨P', spl, sc, nl, far⟩ := id oth
  obtain ⟨R₀, a₀, s₀, -, lg⟩ := kc.ga h ι π P' rg (Or.inl w0) spl sc nl
  obtain ⟨⟨e, he, hR⟩, tr⟩ := (lg P hP oth).ps nP ξ cont sp lk
  obtain ⟨r, -, f⟩ := ka.isAttachedIntegerExponent_iff.1 att
  obtain ⟨r₀, -, f₀⟩ := ka.isAttachedIntegerExponent_iff.1 a₀
  obtain ⟨Xm, hX⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.brauerNesbitt_semisimple_of_chebotarev ka.cheb n l K ι (gen R₀) (gen R) _ inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre r₀) (AutomorphicRepresentationsGL.isRep_genericFibre r) s₀ ss f₀ f
  refine ⟨⟨e, he, fun g hg => ?_⟩, fun g => ?_⟩
  · have e1 : gen R₀ g ^ e = 1 := by simp only [gen, ← map_pow, hR g hg, map_one]
    have e2 : gen R g ^ e = 1 := by rw [hX g hg.2, conj_pow, e1, mul_one, mul_inv_cancel]
    refine gen_inj ?_
    simpa only [gen, map_pow, map_one] using e2
  · have hg : (g : G) ∈ Gal K := ((WeilDeligneTheory.weil.le (pt K P hP)).2 g.2).2
    rw [hX g hg, Units.val_mul, Units.val_mul]
    rw [Matrix.trace_units_conj]
    exact tr g
end PolarisedDeformation
end
end
