import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.MonomialIrreducibility
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PolarisedDeformation.kf
variable {K : Fld} {P : Ideal Zb} {n e : ℕ} {ϑ : G → ℂˣ}

theorem out_cyc (fd : FiniteDimensional ℚ K) (hP : P.IsMaximal) (hn : n ≠ 0) {m : ℕ}
    (hm : m + 1 = GaloisComparison.qq K P ^ n) : ClassFieldsTheory.R.Out m P := by
  haveI := hP
  have qin : (GaloisComparison.qq K P : Zb) ∈ P := WeilDeligneTheory.F.q_mem (WeilDeligneTheory.ptP K fd P hP)
  intro e
  have e2 : ((GaloisComparison.qq K P ^ n : ℕ) : Zb) ∈ P := by push_cast; exact Ideal.pow_mem_of_mem P qin n (Nat.pos_of_ne_zero hn)
  have : (1 : Zb) ∈ P := by
    have := sub_mem e2 e
    rwa [← hm, Nat.cast_add, Nat.cast_one, add_sub_cancel_left] at this
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 this)

theorem qv_sup_cyc_eq_qq_pow (fd : FiniteDimensional ℚ K) (hP : P.IsMaximal) {m : ℕ} [NeZero m]
    (hm : m + 1 = GaloisComparison.qq K P ^ n) : TameTaylorWilesSystems.residueFieldCard₃ (K ⊔ cyc m) P = GaloisComparison.qq K P ^ n := by
  haveI := hP
  have m0 : m ≠ 0 := NeZero.ne m
  have hn : n ≠ 0 := by rintro rfl; simp at hm; exact m0 hm
  have out := out_cyc fd hP hn hm
  have hqf : 1 < GaloisComparison.qq K P ^ n := by omega
  have e1 : ((GaloisComparison.qq K P ^ n : ℕ) : ZMod m) = 1 := by rw [← hm]; simp
  have : FiniteDimensional ℚ ↥(K ⊔ cyc m) := fd_sup fd (fd_cyc (NeZero.pos m))
  show GaloisComparison.qq _ P = _
  refine le_antisymm ?_ ?_
  · obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob K P
    refine ke.qq_le_of_smul_sub_pow_mem (ψ := φ ^ n) ?_ (ke.frob_pow hφ n) hqf
    rw [mem_Gal_sup]
    refine ⟨pow_mem hφ.1 n, ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff.1 (Units.ext ?_)⟩
    rw [map_pow, Units.val_pow_eq_pow_val, ClassFieldsTheory.R.modCyclotomicChar_frobenius out hφ, ← Nat.cast_pow, e1, Units.val_one]
  · obtain ⟨ψ, hψ⟩ := WeilDeligneTheory.ex_frob (K ⊔ cyc m) P
    have h1 := ClassFieldsTheory.R.modCyclotomicChar_frobenius out hψ
    rw [ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff.2 ((mem_Gal_sup.1 hψ.1).2), Units.val_one] at h1
    have h1' : ((1 : ℕ) : ZMod m) = ((GaloisComparison.qq (K ⊔ cyc m) P : ℕ) : ZMod m) := by rw [Nat.cast_one]; exact h1
    have hL : 1 < GaloisComparison.qq (K ⊔ cyc m) P := WeilDeligneTheory.one_lt_residueCard₁₃ _ P
    have h2 := (Nat.modEq_iff_dvd' hL.le).1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 h1')
    have := Nat.le_of_dvd (by omega) h2
    omega

theorem relIndex_cyc (fd : FiniteDimensional ℚ K) (hP : P.IsMaximal) (hn : 0 < n) {m : ℕ} [NeZero m]
    (hm : m + 1 = GaloisComparison.qq K P ^ n) : (loc (K ⊔ cyc m) P).relIndex (loc K P) = n := by
  haveI := hP
  have hq := WeilDeligneTheory.one_lt_residueCard₁₃ K P
  have out := out_cyc fd hP hn.ne' hm
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob K P
  let f : ↥(loc K P) →* (ZMod m)ˣ := (ClassFieldsTheory.R.ep m).comp (loc K P).subtype
  have hk : (loc (K ⊔ cyc m) P).subgroupOf (loc K P) = f.ker := by
    ext x
    simp only [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, f, MonoidHom.comp_apply, Subgroup.coe_subtype,
      ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff]
    constructor
    · intro h; exact (mem_Gal_sup.1 (Subgroup.mem_inf.1 h).2).2
    · intro h
      exact Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 x.2).1, mem_Gal_sup.2 ⟨(Subgroup.mem_inf.1 x.2).2, h⟩⟩
  have hr : f.range = Subgroup.zpowers (ClassFieldsTheory.R.ep m φ) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨a, σ, u, hσ, hu, huN, e⟩ := (LocalLiftingRing.unr K P φ fd hP hφ).1 (cyc m) (fd_cyc (NeZero.pos m)) x x.2
      refine ⟨a, ?_⟩
      simp only [f, MonoidHom.comp_apply, Subgroup.coe_subtype, e, map_mul, map_pow,
        ClassFieldsTheory.R.modCyclotomicChar_eq_one_of_mem_inertia out (Subgroup.mem_inf.1 hσ).1, ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff.2 huN, one_mul, mul_one, zpow_natCast]
    · rw [Subgroup.zpowers_le]; exact ⟨⟨φ, WeilDeligneTheory.frob_loc hφ⟩, rfl⟩
  rw [Subgroup.relIndex, hk, Subgroup.index_ker, hr, Nat.card_zpowers, orderOf_eq_iff hn]
  have hv : ((ClassFieldsTheory.R.ep m φ : (ZMod m)ˣ) : ZMod m) = GaloisComparison.qq K P := ClassFieldsTheory.R.modCyclotomicChar_frobenius out hφ
  refine ⟨Units.ext ?_, fun k hk hk0 h => ?_⟩
  · rw [Units.val_pow_eq_pow_val, hv, Units.val_one, ← Nat.cast_pow, ← hm]; simp
  · have := congrArg Units.val h
    rw [Units.val_pow_eq_pow_val, hv, Units.val_one, ← Nat.cast_pow, ← Nat.cast_one,
      ZMod.natCast_eq_natCast_iff] at this
    have h1 : 1 ≤ GaloisComparison.qq K P ^ k := Nat.one_le_pow _ _ (by omega)
    have h2 := (Nat.modEq_iff_dvd' h1).1 this.symm
    have h3 : GaloisComparison.qq K P ≤ GaloisComparison.qq K P ^ k := Nat.le_self_pow hk0.ne' _
    have h4 := Nat.le_of_dvd (by omega) h2
    have h5 : GaloisComparison.qq K P ^ k < GaloisComparison.qq K P ^ n := Nat.pow_lt_pow_right hq hk
    omega

theorem decomposition_cyclotomic_conj_mem {m : ℕ} [NeZero m] {g h : G} (hg : g ∈ loc K P) (hh : h ∈ loc (K ⊔ cyc m) P) :
    g * h * g⁻¹ ∈ loc (K ⊔ cyc m) P := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hh
  obtain ⟨g1, g2⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨h2a, h2b⟩ := mem_Gal_sup.1 h2
  refine Subgroup.mem_inf.2 ⟨mul_mem (mul_mem g1 h1) (inv_mem g1), mem_Gal_sup.2 ⟨mul_mem (mul_mem g2 h2a)
    (inv_mem g2), ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff.1 ?_⟩⟩
  rw [map_mul, map_mul, ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff.2 h2b, mul_one, map_inv, mul_inv_cancel]

theorem inertia_le_gal_sup_cyclotomic (fd : FiniteDimensional ℚ K) (hP : P.IsMaximal) (hn : n ≠ 0) {m : ℕ} [NeZero m]
    (hm : m + 1 = GaloisComparison.qq K P ^ n) : Ine P ⊓ Gal K ≤ Gal (K ⊔ cyc m) := fun τ hτ => by
  haveI := hP
  exact mem_Gal_sup.2 ⟨(Subgroup.mem_inf.1 hτ).2,
    ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff.1 (ClassFieldsTheory.R.modCyclotomicChar_eq_one_of_mem_inertia (out_cyc fd hP hn hm) (Subgroup.mem_inf.1 hτ).1)⟩

theorem th_inv (fd : FiniteDimensional ℚ K) (hP : P.IsMaximal) (ht : Tm K P e ϑ)
    (hc : e.Coprime (GaloisComparison.qq K P)) (ho : orderOf (GaloisComparison.qq K P : ZMod e) = n) {m : ℕ} [NeZero m]
    (hm : m + 1 = GaloisComparison.qq K P ^ n) {g τ : G} (hg : g ∈ loc (K ⊔ cyc m) P) (hτ : τ ∈ Ine P ⊓ Gal K) :
    ϑ (g * τ * g⁻¹) = ϑ τ := by
  haveI := hP
  have m0 : m ≠ 0 := NeZero.ne m
  have hn : n ≠ 0 := by rintro rfl; simp at hm; exact m0 hm
  have out := out_cyc fd hP hn hm
  have he : e ∣ m := by
    have h1 : ((GaloisComparison.qq K P ^ n : ℕ) : ZMod e) = 1 := by rw [Nat.cast_pow, ← ho, pow_orderOf_eq_one]
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff] at h1
    have := (Nat.modEq_iff_dvd' (by omega)).1 h1.symm
    rwa [← hm, Nat.add_sub_cancel] at this
  obtain ⟨N0, fN0, hN0⟩ := ht.2.1
  have : FiniteDimensional ℚ ↥(N0 ⊔ cyc m) := fd_sup fN0 (fd_cyc (NeZero.pos m))
  obtain ⟨N, fN, le, nN⟩ := CharactersWithLocalConditions.exists_normal (N0 ⊔ cyc m)
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob K P
  obtain ⟨a, σ, u, hσ, hu, huN, rfl⟩ := (LocalLiftingRing.unr K P φ fd hP hφ).1 N fN g (loc_mono le_sup_left hg)
  have hgc := (mem_Gal_sup.1 (Subgroup.mem_inf.1 hg).2).2
  have huc : u ∈ Gal (cyc m) := Gal_anti (le_sup_right.trans le) huN
  have hqa : GaloisComparison.qq K P ^ a ≡ 1 [MOD e] := by
    have h1 := ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff.2 hgc
    rw [map_mul, map_mul, ClassFieldsTheory.R.modCyclotomicChar_eq_one_of_mem_inertia out (Subgroup.mem_inf.1 hσ).1, ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff.2 huc, one_mul, mul_one,
      map_pow] at h1
    have h2 := congrArg Units.val h1
    rw [Units.val_pow_eq_pow_val, ClassFieldsTheory.R.modCyclotomicChar_frobenius out hφ, Units.val_one, ← Nat.cast_pow, ← Nat.cast_one,
      ZMod.natCast_eq_natCast_iff] at h2
    exact Nat.ModEq.of_dvd he h2
  have hτ1 := (Subgroup.mem_inf.1 hτ).1
  have hτ2 := (Subgroup.mem_inf.1 hτ).2
  have hu1 := (Subgroup.mem_inf.1 hu).1
  have hu2 := (Subgroup.mem_inf.1 hu).2
  have I1 : u * τ * u⁻¹ ∈ Ine P ⊓ Gal K := Subgroup.mem_inf.2 ⟨LocalLiftingRing.B.conj_mem_inertia₅ hu1 hτ1,
    mul_mem (mul_mem hu2 hτ2) (inv_mem hu2)⟩
  have e1 : ϑ (u * τ * u⁻¹) = ϑ τ := by
    have m1 : u * τ * u⁻¹ * τ⁻¹ ∈ Ine P ⊓ Gal K := mul_mem I1 (inv_mem hτ)
    have m2 : u * τ * u⁻¹ * τ⁻¹ ∈ Gal N := by
      rw [show u * τ * u⁻¹ * τ⁻¹ = u * (τ * u⁻¹ * τ⁻¹) by group]
      exact mul_mem huN (nN τ _ (inv_mem huN))
    have := hN0 _ m1 (Gal_anti (le_sup_left.trans le) m2)
    rw [ht.1 _ I1 _ (inv_mem hτ), ht.1.inv hτ, mul_inv_eq_one] at this
    exact this
  have hφa : φ ^ a ∈ loc K P := pow_mem (WeilDeligneTheory.frob_loc hφ) a
  have e2 := tame_th fd hP ht hc hφa (ke.frob_pow hφ a) I1
  rw [pow_modEq (ht.2.2.1 _ I1) hqa, pow_one, e1] at e2
  have I2 : φ ^ a * (u * τ * u⁻¹) * (φ ^ a)⁻¹ ∈ Ine P ⊓ Gal K := Subgroup.mem_inf.2
    ⟨LocalLiftingRing.B.conj_mem_inertia₅ (Subgroup.mem_inf.1 hφa).1 (Subgroup.mem_inf.1 I1).1,
      mul_mem (mul_mem (Subgroup.mem_inf.1 hφa).2 (Subgroup.mem_inf.1 I1).2) (inv_mem (Subgroup.mem_inf.1 hφa).2)⟩
  rw [show σ * φ ^ a * u * τ * (σ * φ ^ a * u)⁻¹ = σ * (φ ^ a * (u * τ * u⁻¹) * (φ ^ a)⁻¹) * σ⁻¹ by group,
    ht.1 _ (mul_mem hσ I2) _ (inv_mem hσ), ht.1 _ hσ _ I2, ht.1.inv hσ, e2, mul_comm, ← mul_assoc,
    inv_mul_cancel, one_mul]
end PolarisedDeformation.kf
end
section

open scoped Matrix
open Matrix CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace PolarisedDeformation.kf

theorem root_dist {l e : ℕ} [Fact l.Prime] (he : ¬ l ∣ e) {x y : Ql l} (hx : x ^ e = 1) (hy : y ^ e = 1)
    (hxy : x ≠ y) : 1 ≤ ‖x - y‖ := by
  have he0 : e ≠ 0 := by rintro rfl; exact he (dvd_zero l)
  have ny : ‖y‖ = 1 := by
    have := congrArg norm hy; rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) he0).1 this
  have y0 : y ≠ 0 := fun h => by rw [h, norm_zero] at ny; exact zero_ne_one ny
  set z := x / y
  have hz : z ^ e = 1 := by rw [div_pow, hx, hy, div_one]
  have z1 : z ≠ 1 := fun h => hxy (by rw [div_eq_one_iff_eq y0] at h; exact h)
  have exy : x - y = y * (z - 1) := by simp only [z]; field_simp
  rw [exy, norm_mul, ny, one_mul]
  by_contra hlt
  push Not at hlt
  have nz : ‖z‖ ≤ 1 := by
    have := congrArg norm hz; rw [norm_pow, norm_one] at this
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) he0).1 this).le
  let zo : Ol l := ⟨z, AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 nz⟩
  have r1 : residue (Ol l) zo = 1 := by
    have : residue (Ol l) (zo - 1) = 0 := LocalLiftingRing.res_eq_zero.2 (by simpa using hlt)
    rwa [map_sub, map_one, sub_eq_zero] at this
  have zo1 : zo ≠ 1 := fun h => z1 (congrArg Subtype.val h)
  have zoe : zo ^ e = 1 := Subtype.ext (by simpa [zo] using hz)
  have sum0 : ∑ i ∈ Finset.range e, zo ^ i = 0 := by
    have := geom_sum_mul zo e
    rw [zoe, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 zo1)
  have ek : (e : kl l) = 0 := by
    have := congrArg (residue (Ol l)) sum0
    simpa [map_sum, r1] using this
  have lk : (l : kl l) = 0 := by
    rw [← map_natCast (residue (Ol l))]; exact LocalLiftingRing.res_eq_zero.2 (by simpa using LocalLiftingRing.norm_natCast_lt_one_and_ne_zero.1)
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 (((Fact.out : l.Prime).coprime_iff_not_dvd).2 he)
  have := congrArg (Int.cast : ℤ → kl l) huv
  push_cast at this
  rw [lk, ek, mul_zero, mul_zero, add_zero] at this
  exact zero_ne_one this

theorem diag_of_comm {F : Type} [Field F] {n : ℕ} (D : Fin n → F) (hD : Function.Injective D)
    (A : Matrix (Fin n) (Fin n) F) (h : A * diagonal D = diagonal D * A) {i j : Fin n} (hij : i ≠ j) :
    A i j = 0 := by
  have := congrFun (congrFun h i) j
  simp only [mul_diagonal, diagonal_mul] at this
  by_contra h0
  exact hij (hD (mul_left_cancel₀ h0 (by rw [this, mul_comm])).symm)

theorem diag_ne {F : Type} [Field F] {n : ℕ} (A : GL (Fin n) F) (h : ∀ i j, i ≠ j → A.val i j = 0)
    (i : Fin n) : A.val i i ≠ 0 := fun h0 =>
  ((Matrix.isUnit_iff_isUnit_det _).1 A.isUnit).ne_zero (det_eq_zero_of_row_eq_zero i fun j => by
    by_cases e : i = j
    · rw [← e]; exact h0
    · exact h i j e)
end PolarisedDeformation.kf
end
section

open scoped Matrix
open Matrix CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace PolarisedDeformation

theorem hp.tyC {l n e : ℕ} [Fact l.Prime] {K : Fld} {ι : Ql l ≃+* ℂ} {R : Rep n (Ol l)} {P : Ideal Zb}
    {ϑ : G → ℂˣ} (fd : FiniteDimensional ℚ K) (hP : P.IsMaximal) (rR : IsRep (loc K P) R) (ht : Tm K P e ϑ)
    (hc : e.Coprime (GaloisComparison.qq K P)) (ho : orderOf (GaloisComparison.qq K P : ZMod e) = n)
    (hI : InT ι K P R (charPowerOrbit n (GaloisComparison.qq K P) ϑ)) (hle : ¬ l ∣ e) :
    Irr (loc K P) (red R) ∧ ∃ (m : ℕ) (_ : NeZero m), m + 1 = GaloisComparison.qq K P ^ n ∧
      Shape K (K ⊔ cyc m) P (red R) ∧ ∀ g ∈ Ine P ⊓ Gal K, R g ^ e = 1 := by
  classical
  haveI := hP
  have hq : 1 < GaloisComparison.qq K P := WeilDeligneTheory.one_lt_residueCard₁₃ K P
  have he0 : e ≠ 0 := by rintro rfl; rw [Nat.coprime_zero_left] at hc; omega
  have hn : 0 < n := by
    haveI : NeZero e := ⟨he0⟩
    rw [← ho, ← ZMod.coe_unitOfCoprime _ hc.symm, orderOf_units]
    exact orderOf_pos _
  obtain ⟨g0, hg0, og0⟩ := ht.2.2.2
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob K P
  have hφL := WeilDeligneTheory.frob_loc hφ
  obtain ⟨χ, Y, hχ, hY⟩ := hI
  obtain ⟨κ, hκb, hκ⟩ := kf.levels hc ho og0 χ hχ
  obtain ⟨s, hs, hcyc⟩ := kf.shift hn κ hκb
  let c : Fin n → G → Ql l := fun j g => ι.symm (χ j g)
  have hYc : ∀ τ ∈ Ine P ⊓ Gal K, (Y * gen R τ * Y⁻¹).val = diagonal fun j => c j τ := fun τ hτ => by
    have := congrArg (·.map ι.symm) (hY τ hτ)
    simp only [Matrix.map_map, diagonal_map (map_zero _)] at this
    rw [← this]; ext i j; simp
  have hg0L : g0 ∈ loc K P := LocalLiftingRing.mem_loc_of_mem_inertia_inf_gal hg0
  have hτ0 : φ⁻¹ * g0 * φ ∈ Ine P ⊓ Gal K := by
    have h1 := LocalLiftingRing.B.conj_mem_inertia₅ (inv_mem (Subgroup.mem_inf.1 hφL).1) (Subgroup.mem_inf.1 hg0).1
    rw [inv_inv] at h1
    exact Subgroup.mem_inf.2 ⟨h1, mul_mem (mul_mem (inv_mem hφ.1) (Subgroup.mem_inf.1 hg0).2) hφ.1⟩
  have hϑ0 : ϑ g0 = ϑ (φ⁻¹ * g0 * φ) ^ GaloisComparison.qq K P := by
    have := kf.tame_th fd hP ht hc hφL hφ.2 hτ0
    rwa [show φ * (φ⁻¹ * g0 * φ) * φ⁻¹ = g0 by group] at this
  have rel : ∀ j, c j (φ⁻¹ * g0 * φ) = c (s j) g0 := fun j => by
    simp only [c, hκ]
    congr 2
    rw [hϑ0, ← pow_mul, ← pow_succ', kf.pow_modEq (ht.2.2.1 _ hτ0) ((kf.qq_pow_modEq_iff hc ho).2 (hs j))]
  have cinj : Function.Injective fun j => c j g0 := fun i j h => by
    have h' : χ i g0 = χ j g0 := ι.symm.injective h
    rw [hκ, hκ] at h'
    exact hκb.1 (Fin.ext (kf.orb_inj hc ho og0 (κ i).2 (κ j).2 (Units.ext h')))
  have genH : IsHom (loc K P) (gen R) := fun a ha b hb => by simp only [gen, rR.1 a ha b hb, map_mul]
  let M : G → GL (Fin n) (Ql l) := fun g => Y * gen R g * Y⁻¹
  have hM : IsHom (loc K P) M := fun a ha b hb => by simp only [M, genH a ha b hb]; group
  obtain ⟨irrM, -⟩ := kf.mono_irr hM hg0L hφL (fun j => c j g0) cinj s (hYc g0 hg0)
    (by rw [hYc _ hτ0]; congr 1; funext j; exact rel j) hcyc
  have irrG : Irr (loc K P) (gen R) := irrM.iso ⟨Y⁻¹, fun g _ => by simp only [M]; group⟩
  have cpow : ∀ j, ∀ τ ∈ Ine P ⊓ Gal K, c j τ ^ e = 1 := fun j τ hτ => by
    simp only [c, hκ]
    rw [← map_pow, ← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul, ht.2.2.1 τ hτ, one_pow,
      Units.val_one, map_one]
  have hd : ∀ i j, i ≠ j → 1 ≤ ‖c i g0 - c j g0‖ := fun i j h =>
    kf.root_dist hle (cpow i g0 hg0) (cpow j g0 hg0) fun e => h (cinj e)
  obtain ⟨Z, hZ⟩ := kf.int_diag (I' := ((Ine P ⊓ Gal K : Subgroup G) : Set G)) R Y c hYc hg0 hd
  let cO : Fin n → G → Ol l := fun j g => (Z * R g * Z⁻¹).val j j
  have finj := FaithfulSMul.algebraMap_injective (Ol l) (Ql l)
  have hZO : ∀ τ ∈ Ine P ⊓ Gal K, (Z * R τ * Z⁻¹).val = (diagonal fun j => cO j τ) ∧
      ∀ j, ((cO j τ : Ol l) : Ql l) = c j τ := fun τ hτ => by
    have key : ((Z * R τ * Z⁻¹).val).map (algebraMap (Ol l) (Ql l)) = diagonal fun j => c j τ := by
      rw [← hZ τ hτ]
      have : Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) (Z * R τ * Z⁻¹) =
          Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) Z * gen R τ *
            (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) Z)⁻¹ := by
        rw [map_mul, map_mul, map_inv]; rfl
      exact congrArg Units.val this
    refine ⟨Matrix.ext fun i j => ?_, fun j => ?_⟩
    · by_cases h : i = j
      · subst h; simp [cO]
      · have := congrFun (congrFun key i) j
        simp only [Matrix.map_apply, diagonal_apply_ne _ h] at this
        rw [diagonal_apply_ne _ h]
        exact (map_eq_zero_iff _ finj).1 this
    · have := congrFun (congrFun key j) j
      simpa [cO] using this
  let X := Matrix.GeneralLinearGroup.map (residue (Ol l)) Z
  let Mb : G → GL (Fin n) (kl l) := fun g => X * red R g * X⁻¹
  have hMb : ∀ g, Mb g = Matrix.GeneralLinearGroup.map (residue (Ol l)) (Z * R g * Z⁻¹) := fun g => by
    simp only [Mb, X, red, map_mul, map_inv]
  have hMbd : ∀ τ ∈ Ine P ⊓ Gal K, (Mb τ).val = diagonal fun j => residue (Ol l) (cO j τ) := fun τ hτ => by
    rw [hMb]
    show ((Z * R τ * Z⁻¹).val).map _ = _
    rw [(hZO τ hτ).1, diagonal_map (map_zero _)]
  have injb : Function.Injective fun j => residue (Ol l) (cO j g0) := fun i j h => by
    by_contra hij
    have := LocalLiftingRing.res_eq_zero.1 (by rw [map_sub, sub_eq_zero]; exact h : residue (Ol l) (cO i g0 - cO j g0) = 0)
    push_cast at this
    rw [(hZO g0 hg0).2, (hZO g0 hg0).2] at this
    exact absurd (hd i j hij) (not_le.2 this)
  have redH : IsHom (loc K P) (red R) := fun a ha b hb => by simp only [red, rR.1 a ha b hb, map_mul]
  have hMbH : IsHom (loc K P) Mb := fun a ha b hb => by simp only [Mb, redH a ha b hb]; group
  have relb : ∀ j, cO j (φ⁻¹ * g0 * φ) = cO (s j) g0 := fun j =>
    Subtype.ext (by rw [(hZO _ hτ0).2, (hZO _ hg0).2, rel])
  obtain ⟨irrMb, monoMb⟩ := kf.mono_irr hMbH hg0L hφL (fun j => residue (Ol l) (cO j g0)) injb s
    (hMbd g0 hg0) (by rw [hMbd _ hτ0]; congr 1; funext j; simp only [Function.comp_apply]; rw [relb]) hcyc
  have irrR : Irr (loc K P) (red R) := irrMb.iso ⟨X⁻¹, fun g _ => by simp only [Mb]; group⟩
  set m := GaloisComparison.qq K P ^ n - 1
  have hm : m + 1 = GaloisComparison.qq K P ^ n := by have := Nat.one_lt_pow hn.ne' hq; omega
  haveI : NeZero m := ⟨by have := Nat.one_lt_pow hn.ne' hq; omega⟩
  have cmem : ∀ g ∈ loc (K ⊔ cyc m) P, g * g0 * g⁻¹ ∈ Ine P ⊓ Gal K := fun g hg => by
    have hgK : g ∈ loc K P := loc_mono le_sup_left hg
    exact Subgroup.mem_inf.2 ⟨LocalLiftingRing.B.conj_mem_inertia₅ (Subgroup.mem_inf.1 hgK).1 (Subgroup.mem_inf.1 hg0).1,
      mul_mem (mul_mem (Subgroup.mem_inf.1 hgK).2 (Subgroup.mem_inf.1 hg0).2) (inv_mem (Subgroup.mem_inf.1 hgK).2)⟩
  have ceq : ∀ g ∈ loc (K ⊔ cyc m) P, ∀ j, cO j (g * g0 * g⁻¹) = cO j g0 := fun g hg j => by
    refine Subtype.ext ?_
    rw [(hZO _ (cmem g hg)).2, (hZO _ hg0).2]
    simp only [c, hκ, kf.th_inv fd hP ht hc ho hm hg hg0]
  have diagMb : ∀ g ∈ loc (K ⊔ cyc m) P, ∀ i j, i ≠ j → (Mb g).val i j = 0 := fun g hg i j hij => by
    have hgK : g ∈ loc K P := loc_mono le_sup_left hg
    refine kf.diag_of_comm (fun j => residue (Ol l) (cO j g0)) injb _ ?_ hij
    have e1 : Mb g * Mb g0 = Mb (g * g0 * g⁻¹) * Mb g := by
      rw [← hMbH _ (mul_mem (mul_mem hgK hg0L) (inv_mem hgK)) _ hgK, ← hMbH _ hgK _ hg0L]; congr 1; group
    have e2 : (Mb g).val * (Mb g0).val = (Mb (g * g0 * g⁻¹)).val * (Mb g).val := by
      rw [← Units.val_mul, ← Units.val_mul, e1]
    rw [hMbd g0 hg0, hMbd _ (cmem g hg)] at e2
    rw [e2]; congr 2; funext j; rw [ceq g hg j]
  let ψ : Fin n → G → (kl l)ˣ := fun i g => if h : (Mb g).val i i ≠ 0 then Units.mk0 _ h else 1
  have dgEq : ∀ g ∈ loc (K ⊔ cyc m) P, LocalLiftingRing.cj X (red R) g = TensorProductLifting.dg ψ g := fun g hg => by
    have hne := kf.diag_ne (Mb g) (diagMb g hg)
    refine Units.ext (Matrix.ext fun i j => ?_)
    rw [TensorProductLifting.diagonalCharacters_val₂, Matrix.diagonal_apply]
    show (Mb g).val i j = _
    split_ifs with h
    · subst h; simp [ψ, hne i]
    · exact diagMb g hg i j h
  have hψ : ∀ g ∈ loc (K ⊔ cyc m) P, ∀ i, ((ψ i g : (kl l)ˣ) : kl l) = (Mb g).val i i := fun g hg i => by
    simp [ψ, kf.diag_ne (Mb g) (diagMb g hg) i]
  have hg0' : g0 ∈ loc (K ⊔ cyc m) P :=
    Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg0L).1, kf.inertia_le_gal_sup_cyclotomic fd hP hn.ne' hm hg0⟩
  refine ⟨irrR, m, inferInstance, hm, ⟨le_sup_left, fd_sup fd (fd_cyc (NeZero.pos m)),
    fun g hg h hh => kf.decomposition_cyclotomic_conj_mem hg hh, kf.relIndex_cyc fd hP hn hm, X, ψ, dgEq, fun i j hij =>
      ⟨g0, Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg0).1, kf.inertia_le_gal_sup_cyclotomic fd hP hn.ne' hm hg0⟩, ?_⟩,
    fun i j => ?_⟩, fun g hg => ?_⟩
  · intro h
    have := congrArg Units.val h
    rw [hψ g0 hg0' i, hψ g0 hg0' j, hMbd g0 hg0, diagonal_apply_eq, diagonal_apply_eq] at this
    exact hij (injb this)
  · obtain ⟨a, ha⟩ := hcyc j i
    exact ⟨φ ^ a, pow_mem hφL a, by rw [← ha]; exact (monoMb a j).1⟩
  · have h2 : (Z * R g * Z⁻¹) ^ e = 1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, (hZO g hg).1, diagonal_pow, Units.val_one, ← diagonal_one]
      congr 1; funext j
      exact Subtype.ext (by rw [Pi.pow_apply]; push_cast; rw [(hZO g hg).2]; exact cpow j g hg))
    calc R g ^ e = Z⁻¹ * (Z * R g * Z⁻¹) ^ e * Z := by rw [conj_pow]; group
      _ = 1 := by rw [h2]; group

end PolarisedDeformation
end
section

open scoped Matrix
open Matrix CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

noncomputable section
namespace PolarisedDeformation.hp
variable {l n e : ℕ} [Fact l.Prime] {L Mt : Fld} {ι : Ql l ≃+* ℂ} {R : Rep n (Ol l)} {P : Ideal Zb} {ϑ : G → ℂˣ}

lemma range_eq {α : Type} (n : ℕ) (F : ℕ → α) :
    (Multiset.range n).map F = Finset.univ.val.map fun a : Fin n => F a.val := by
  have : (Finset.univ : Finset (Fin n)).val.map Fin.val = Multiset.range n := by
    rw [Fin.univ_def]; simp [Multiset.range, List.map_coe_finRange_eq_range]
  rw [← this, Multiset.map_map]; rfl

lemma pow_gen {q q' : ℕ} (hc : e.Coprime q) (ho : orderOf (q : ZMod e) = n) (ho' : orderOf (q' : ZMod e) = n)
    {f : ℕ} (hf : q' = q ^ f) (hn : 0 < n) (he : e ≠ 0) : ∃ b : ℕ, ∀ a : ℕ, q' ^ (b * a % n) ≡ q ^ a [MOD e] := by
  haveI : NeZero e := ⟨he⟩
  set u := ZMod.unitOfCoprime _ hc.symm
  have hu : orderOf u = n := by rw [← orderOf_units]; exact ho
  have hu' : orderOf (u ^ f) = n := by
    rw [← orderOf_units, ← ho']; congr 1; subst hf; simp [u]
  have hz : Subgroup.zpowers (u ^ f) = Subgroup.zpowers u :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 (Subgroup.npow_mem_zpowers u f))
      (by rw [Nat.card_zpowers, Nat.card_zpowers, hu, hu'])
  have hm : u ∈ Submonoid.powers (u ^ f) := by
    rw [mem_powers_iff_mem_zpowers, hz]; exact Subgroup.mem_zpowers u
  obtain ⟨b, hb⟩ := hm
  refine ⟨b, fun a => ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  have : (u ^ f) ^ (b * a % n) = u ^ a := by
    have hb' : (u ^ f) ^ b = u := hb
    rw [← hu', pow_mod_orderOf, pow_mul, hb']
  have h2 := congrArg Units.val this
  subst hf
  simpa [u] using h2

theorem coprime_and_inertialType_orbit_extension (fL : FiniteDimensional ℚ L) (fM : FiniteDimensional ℚ Mt) (hP : P.IsMaximal) (le : L ≤ Mt) (ht : Tm L P e ϑ)
    (hc : e.Coprime (GaloisComparison.qq L P)) (ho : orderOf (GaloisComparison.qq L P : ZMod e) = n)
    (ho' : orderOf (GaloisComparison.qq Mt P : ZMod e) = n) (hI : InT ι L P R (charPowerOrbit n (GaloisComparison.qq L P) ϑ)) :
    e.Coprime (GaloisComparison.qq Mt P) ∧ InT ι Mt P R (charPowerOrbit n (GaloisComparison.qq Mt P) ϑ) := by
  classical
  haveI := hP
  obtain ⟨f, f0, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ le P
  refine ⟨by rw [hf]; exact Nat.Coprime.pow_right f hc, ?_⟩
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [Nat.coprime_zero_left] at hc
    have := WeilDeligneTheory.one_lt_residueCard₁₃ L P
    omega
  have hn : 0 < n := by
    haveI : NeZero e := ⟨he0⟩
    rw [← ho, ← ZMod.coe_unitOfCoprime _ hc.symm, orderOf_units]
    exact orderOf_pos _
  obtain ⟨g0, hg0, og0⟩ := ht.2.2.2
  obtain ⟨χ, Y, hχ, hY⟩ := hI
  obtain ⟨κ, hκb, hκ⟩ := kf.levels hc ho og0 χ hχ
  obtain ⟨b, hb⟩ := pow_gen hc ho ho' hf hn he0
  let π : Fin n → Fin n := fun j => ⟨b * j.val % n, Nat.mod_lt _ hn⟩
  have πi : Function.Injective π := fun i j h => by
    have h1 : b * i.val % n = b * j.val % n := congrArg Fin.val h
    have h2 := (hb i.val).symm.trans ((by rw [h1] : _ ≡ _ [MOD e]).trans (hb j.val))
    exact Fin.ext (((kf.qq_pow_modEq_iff hc ho).1 h2).eq_of_lt_of_lt i.2 j.2)
  have πb : Function.Bijective π := ⟨πi, Finite.injective_iff_surjective.1 πi⟩
  refine ⟨fun j g => ((ϑ g ^ GaloisComparison.qq Mt P ^ (π (κ j)).val : ℂˣ) : ℂ), Y, ?_, fun g hg => ?_⟩
  · rw [charPowerOrbit, range_eq]
    have := Multiset.map_univ_val_equiv (Equiv.ofBijective _ (πb.comp hκb))
    conv_rhs => rw [← this, Multiset.map_map]
    rfl
  · have hgL : g ∈ Ine P ⊓ Gal L := ⟨hg.1, Gal_anti le hg.2⟩
    rw [hY g hgL]
    congr 1
    funext j
    rw [hκ j]
    exact congrArg Units.val (kf.pow_modEq (ht.2.2.1 g hgL) (hb _).symm)
end PolarisedDeformation.hp
end
end
section

open scoped Matrix
open Matrix CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace PolarisedDeformation

theorem K.tyIrr : K.TypeIrreducibleModEll := by
  classical
  intro l n e _ K ι R P ϑ fd hP rR ht hc ho hI
  haveI := hP
  have hq : 1 < GaloisComparison.qq K P := WeilDeligneTheory.one_lt_residueCard₁₃ K P
  have he0 : e ≠ 0 := by rintro rfl; rw [Nat.coprime_zero_left] at hc; omega
  have hn : 0 < n := by
    haveI : NeZero e := ⟨he0⟩
    rw [← ho, ← ZMod.coe_unitOfCoprime _ hc.symm, orderOf_units]
    exact orderOf_pos _
  obtain ⟨g0, hg0, og0⟩ := ht.2.2.2
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob K P
  have hφL := WeilDeligneTheory.frob_loc hφ
  obtain ⟨χ, Y, hχ, hY⟩ := hI
  obtain ⟨κ, hκb, hκ⟩ := kf.levels hc ho og0 χ hχ
  obtain ⟨s, hs, hcyc⟩ := kf.shift hn κ hκb
  let c : Fin n → G → Ql l := fun j g => ι.symm (χ j g)
  have hYc : ∀ τ ∈ Ine P ⊓ Gal K, (Y * gen R τ * Y⁻¹).val = diagonal fun j => c j τ := fun τ hτ => by
    have := congrArg (·.map ι.symm) (hY τ hτ)
    simp only [Matrix.map_map, diagonal_map (map_zero _)] at this
    rw [← this]; ext i j; simp
  have hg0L : g0 ∈ loc K P := LocalLiftingRing.mem_loc_of_mem_inertia_inf_gal hg0
  have hτ0 : φ⁻¹ * g0 * φ ∈ Ine P ⊓ Gal K := by
    have h1 := LocalLiftingRing.B.conj_mem_inertia₅ (inv_mem (Subgroup.mem_inf.1 hφL).1) (Subgroup.mem_inf.1 hg0).1
    rw [inv_inv] at h1
    exact Subgroup.mem_inf.2 ⟨h1, mul_mem (mul_mem (inv_mem hφ.1) (Subgroup.mem_inf.1 hg0).2) hφ.1⟩
  have hϑ0 : ϑ g0 = ϑ (φ⁻¹ * g0 * φ) ^ GaloisComparison.qq K P := by
    have := kf.tame_th fd hP ht hc hφL hφ.2 hτ0
    rwa [show φ * (φ⁻¹ * g0 * φ) * φ⁻¹ = g0 by group] at this
  have rel : ∀ j, c j (φ⁻¹ * g0 * φ) = c (s j) g0 := fun j => by
    simp only [c, hκ]
    congr 2
    rw [hϑ0, ← pow_mul, ← pow_succ', kf.pow_modEq (ht.2.2.1 _ hτ0) ((kf.qq_pow_modEq_iff hc ho).2 (hs j))]
  have cinj : Function.Injective fun j => c j g0 := fun i j h => by
    have h' : χ i g0 = χ j g0 := ι.symm.injective h
    rw [hκ, hκ] at h'
    exact hκb.1 (Fin.ext (kf.orb_inj hc ho og0 (κ i).2 (κ j).2 (Units.ext h')))
  have genH : IsHom (loc K P) (gen R) := fun a ha b hb => by simp only [gen, rR.1 a ha b hb, map_mul]
  let M : G → GL (Fin n) (Ql l) := fun g => Y * gen R g * Y⁻¹
  have hM : IsHom (loc K P) M := fun a ha b hb => by simp only [M, genH a ha b hb]; group
  obtain ⟨irrM, -⟩ := kf.mono_irr hM hg0L hφL (fun j => c j g0) cinj s (hYc g0 hg0)
    (by rw [hYc _ hτ0]; congr 1; funext j; exact rel j) hcyc
  have irrG : Irr (loc K P) (gen R) := irrM.iso ⟨Y⁻¹, fun g _ => by simp only [M]; group⟩
  refine ⟨irrG, fun hle => ?_⟩
  have cpow : ∀ j, ∀ τ ∈ Ine P ⊓ Gal K, c j τ ^ e = 1 := fun j τ hτ => by
    simp only [c, hκ]
    rw [← map_pow, ← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul, ht.2.2.1 τ hτ, one_pow,
      Units.val_one, map_one]
  have hd : ∀ i j, i ≠ j → 1 ≤ ‖c i g0 - c j g0‖ := fun i j h =>
    kf.root_dist hle (cpow i g0 hg0) (cpow j g0 hg0) fun e => h (cinj e)
  obtain ⟨Z, hZ⟩ := kf.int_diag (I' := ((Ine P ⊓ Gal K : Subgroup G) : Set G)) R Y c hYc hg0 hd
  let cO : Fin n → G → Ol l := fun j g => (Z * R g * Z⁻¹).val j j
  have finj := FaithfulSMul.algebraMap_injective (Ol l) (Ql l)
  have hZO : ∀ τ ∈ Ine P ⊓ Gal K, (Z * R τ * Z⁻¹).val = (diagonal fun j => cO j τ) ∧
      ∀ j, ((cO j τ : Ol l) : Ql l) = c j τ := fun τ hτ => by
    have key : ((Z * R τ * Z⁻¹).val).map (algebraMap (Ol l) (Ql l)) = diagonal fun j => c j τ := by
      rw [← hZ τ hτ]
      have : Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) (Z * R τ * Z⁻¹) =
          Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) Z * gen R τ *
            (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) Z)⁻¹ := by
        rw [map_mul, map_mul, map_inv]; rfl
      exact congrArg Units.val this
    refine ⟨Matrix.ext fun i j => ?_, fun j => ?_⟩
    · by_cases h : i = j
      · subst h; simp [cO]
      · have := congrFun (congrFun key i) j
        simp only [Matrix.map_apply, diagonal_apply_ne _ h] at this
        rw [diagonal_apply_ne _ h]
        exact (map_eq_zero_iff _ finj).1 this
    · have := congrFun (congrFun key j) j
      simpa [cO] using this
  let X := Matrix.GeneralLinearGroup.map (residue (Ol l)) Z
  let Mb : G → GL (Fin n) (kl l) := fun g => X * red R g * X⁻¹
  have hMb : ∀ g, Mb g = Matrix.GeneralLinearGroup.map (residue (Ol l)) (Z * R g * Z⁻¹) := fun g => by
    simp only [Mb, X, red, map_mul, map_inv]
  have hMbd : ∀ τ ∈ Ine P ⊓ Gal K, (Mb τ).val = diagonal fun j => residue (Ol l) (cO j τ) := fun τ hτ => by
    rw [hMb]
    show ((Z * R τ * Z⁻¹).val).map _ = _
    rw [(hZO τ hτ).1, diagonal_map (map_zero _)]
  have injb : Function.Injective fun j => residue (Ol l) (cO j g0) := fun i j h => by
    by_contra hij
    have := LocalLiftingRing.res_eq_zero.1 (by rw [map_sub, sub_eq_zero]; exact h : residue (Ol l) (cO i g0 - cO j g0) = 0)
    push_cast at this
    rw [(hZO g0 hg0).2, (hZO g0 hg0).2] at this
    exact absurd (hd i j hij) (not_le.2 this)
  have redH : IsHom (loc K P) (red R) := fun a ha b hb => by simp only [red, rR.1 a ha b hb, map_mul]
  have hMbH : IsHom (loc K P) Mb := fun a ha b hb => by simp only [Mb, redH a ha b hb]; group
  have relb : ∀ j, cO j (φ⁻¹ * g0 * φ) = cO (s j) g0 := fun j =>
    Subtype.ext (by rw [(hZO _ hτ0).2, (hZO _ hg0).2, rel])
  obtain ⟨irrMb, monoMb⟩ := kf.mono_irr hMbH hg0L hφL (fun j => residue (Ol l) (cO j g0)) injb s
    (hMbd g0 hg0) (by rw [hMbd _ hτ0]; congr 1; funext j; simp only [Function.comp_apply]; rw [relb]) hcyc
  have irrR : Irr (loc K P) (red R) := irrMb.iso ⟨X⁻¹, fun g _ => by simp only [Mb]; group⟩
  set m := GaloisComparison.qq K P ^ n - 1
  have hm : m + 1 = GaloisComparison.qq K P ^ n := by have := Nat.one_lt_pow hn.ne' hq; omega
  haveI : NeZero m := ⟨by have := Nat.one_lt_pow hn.ne' hq; omega⟩
  have cmem : ∀ g ∈ loc (K ⊔ cyc m) P, g * g0 * g⁻¹ ∈ Ine P ⊓ Gal K := fun g hg => by
    have hgK : g ∈ loc K P := loc_mono le_sup_left hg
    exact Subgroup.mem_inf.2 ⟨LocalLiftingRing.B.conj_mem_inertia₅ (Subgroup.mem_inf.1 hgK).1 (Subgroup.mem_inf.1 hg0).1,
      mul_mem (mul_mem (Subgroup.mem_inf.1 hgK).2 (Subgroup.mem_inf.1 hg0).2) (inv_mem (Subgroup.mem_inf.1 hgK).2)⟩
  have ceq : ∀ g ∈ loc (K ⊔ cyc m) P, ∀ j, cO j (g * g0 * g⁻¹) = cO j g0 := fun g hg j => by
    refine Subtype.ext ?_
    rw [(hZO _ (cmem g hg)).2, (hZO _ hg0).2]
    simp only [c, hκ, kf.th_inv fd hP ht hc ho hm hg hg0]
  have diagMb : ∀ g ∈ loc (K ⊔ cyc m) P, ∀ i j, i ≠ j → (Mb g).val i j = 0 := fun g hg i j hij => by
    have hgK : g ∈ loc K P := loc_mono le_sup_left hg
    refine kf.diag_of_comm (fun j => residue (Ol l) (cO j g0)) injb _ ?_ hij
    have e1 : Mb g * Mb g0 = Mb (g * g0 * g⁻¹) * Mb g := by
      rw [← hMbH _ (mul_mem (mul_mem hgK hg0L) (inv_mem hgK)) _ hgK, ← hMbH _ hgK _ hg0L]; congr 1; group
    have e2 : (Mb g).val * (Mb g0).val = (Mb (g * g0 * g⁻¹)).val * (Mb g).val := by
      rw [← Units.val_mul, ← Units.val_mul, e1]
    rw [hMbd g0 hg0, hMbd _ (cmem g hg)] at e2
    rw [e2]; congr 2; funext j; rw [ceq g hg j]
  let ψ : Fin n → G → (kl l)ˣ := fun i g => if h : (Mb g).val i i ≠ 0 then Units.mk0 _ h else 1
  have dgEq : ∀ g ∈ loc (K ⊔ cyc m) P, LocalLiftingRing.cj X (red R) g = TensorProductLifting.dg ψ g := fun g hg => by
    have hne := kf.diag_ne (Mb g) (diagMb g hg)
    refine Units.ext (Matrix.ext fun i j => ?_)
    rw [TensorProductLifting.diagonalCharacters_val₂, Matrix.diagonal_apply]
    show (Mb g).val i j = _
    split_ifs with h
    · subst h; simp [ψ, hne i]
    · exact diagMb g hg i j h
  have hψ : ∀ g ∈ loc (K ⊔ cyc m) P, ∀ i, ((ψ i g : (kl l)ˣ) : kl l) = (Mb g).val i i := fun g hg i => by
    simp [ψ, kf.diag_ne (Mb g) (diagMb g hg) i]
  have hg0' : g0 ∈ loc (K ⊔ cyc m) P :=
    Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg0L).1, kf.inertia_le_gal_sup_cyclotomic fd hP hn.ne' hm hg0⟩
  refine ⟨irrR, K ⊔ cyc m, ⟨le_sup_left, fd_sup fd (fd_cyc (NeZero.pos m)),
    fun g hg h hh => kf.decomposition_cyclotomic_conj_mem hg hh, kf.relIndex_cyc fd hP hn hm, X, ψ, dgEq, fun i j hij =>
      ⟨g0, Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg0).1, kf.inertia_le_gal_sup_cyclotomic fd hP hn.ne' hm hg0⟩, ?_⟩,
    fun i j => ?_⟩, kf.inertia_le_gal_sup_cyclotomic fd hP hn.ne' hm, kf.qv_sup_cyc_eq_qq_pow fd hP hm, fun g hg => ?_⟩
  · intro h
    have := congrArg Units.val h
    rw [hψ g0 hg0' i, hψ g0 hg0' j, hMbd g0 hg0, diagonal_apply_eq, diagonal_apply_eq] at this
    exact hij (injb this)
  · obtain ⟨a, ha⟩ := hcyc j i
    exact ⟨φ ^ a, pow_mem hφL a, by rw [← ha]; exact (monoMb a j).1⟩
  · have h2 : (Z * R g * Z⁻¹) ^ e = 1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, (hZO g hg).1, diagonal_pow, Units.val_one, ← diagonal_one]
      congr 1; funext j
      exact Subtype.ext (by rw [Pi.pow_apply]; push_cast; rw [(hZO g hg).2]; exact cpow j g hg))
    calc R g ^ e = Z⁻¹ * (Z * R g * Z⁻¹) ^ e * Z := by rw [conj_pow]; group
      _ = 1 := by rw [h2]; group

end PolarisedDeformation
end
