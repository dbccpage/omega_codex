import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.CycleEigenvalueStep
open scoped Classical
open MulAction
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.L6
variable {Γ : Type} [Group Γ] {X : Type} [MulAction Γ X] {Ω : Type} [MulAction Γ Ω] {S : Sys Γ}

theorem kappa (C : Subgroup Γ) (g : Γ) (x : X) (hC : ∀ h ∈ C, ∃ k : ℤ, ∀ u : X, h • u = g ^ k • u) (ζ : ℂˣ)
    (hζ : ζ ^ period g x = 1) : ∃ κ : C →* ℂˣ, ∀ (h : C) (k : ℤ), (h : Γ) • x = g ^ k • x → κ h = ζ ^ k := by
  have wd : ∀ i j : ℤ, g ^ i • x = g ^ j • x → ζ ^ i = ζ ^ j := fun i j h => by
    have : g ^ (-j + i) • x = x := by rw [zpow_add, mul_smul, h, zpow_neg, inv_smul_smul]
    obtain ⟨k, hk⟩ := zpow_smul_eq_iff_period_dvd.1 this
    have e : ζ ^ (-j + i) = 1 := by rw [hk, zpow_mul, zpow_natCast, hζ, one_zpow]
    rw [zpow_add, zpow_neg, inv_mul_eq_one] at e
    exact e.symm
  choose k hk using hC
  refine ⟨MonoidHom.mk' (fun h => ζ ^ k h h.2) fun a b => ?_, fun h j hj => wd _ _ ((hk h h.2 x).symm.trans hj)⟩
  rw [← zpow_add]
  refine wd _ _ ?_
  rw [← hk, Subgroup.coe_mul, mul_smul, hk _ a.2, hk _ b.2, zpow_add, mul_smul]

theorem prim (hS : S.Ax) {g : Γ} (hg : S.η g ≠ 1) : IsPrimitiveRoot (S.η g) S.p := by
  have : Fact S.p.Prime := ⟨hS.base.1⟩
  have h : S.η g ^ S.p = 1 := by rw [← MonoidHom.pow_apply, hS.base.2.1, MonoidHom.one_apply]
  rw [← orderOf_eq_prime h hg]
  exact IsPrimitiveRoot.orderOf _

theorem cop (hS : S.Ax) (hF : Fix X S.A) {g : Γ} (hg : S.η g ≠ 1) {x : X} (hst : stabilizer Γ x ≤ Subgroup.zpowers g ⊔ S.A)
    (hT : Trs X S.η.ker) : S.p.Coprime (period g x) := by
  have := (hS.base.2.2.2.2.2.1 _ hS.base.2.2.2.2.1).1
  rw [hS.base.1.coprime_iff_not_dvd]
  intro hd
  obtain ⟨h, hh, e⟩ := hT.2 x (g • x)
  obtain ⟨_, ⟨k, rfl⟩, a, ha, e'⟩ := Subgroup.mem_sup_of_normal_right.1 (hst (show g⁻¹ * h ∈ stabilizer Γ x by
    rw [mem_stabilizer_iff, mul_smul, e, inv_smul_smul]))
  have e1 : g ^ k • x = x := by
    have : (g ^ k * a) • x = x := by rw [e', mul_smul, e, inv_smul_smul]
    rwa [mul_smul, hF a ha] at this
  have e2 : S.η g ^ k = 1 := ((prim hS hg).zpow_eq_one_iff_dvd k).2
    ((Int.natCast_dvd_natCast.2 hd).trans (zpow_smul_eq_iff_period_dvd.1 e1))
  have e3 := congrArg S.η e'
  rw [map_mul, map_mul, map_zpow, e2, MonoidHom.mem_ker.1 hh, MonoidHom.mem_ker.1 (hS.base.2.2.2.1 ha), map_inv] at e3
  exact hg (by simpa using e3.symm)

theorem main (E : Eig) (hS : S.Ax) {c : Coc Γ X} (hc : S.Ok c) {y : S.Y} (hy : S.Dn y c.ch) {w : S.Pl} (hw : S.Good c w)
    (x : X) (hi : ∀ x', c.1 (S.Fr w ^ LL S) x' = c.1 (S.Fr w ^ LL S) x → x' ∈ orbit (Subgroup.zpowers (S.Fr w)) x)
    (hg : S.η (S.Fr w) ≠ 1) (hcop : S.p.Coprime (period (S.Fr w) x)) [Finite Ω] (hF : Fix Ω S.A) (hT : Trs Ω (⊤ : Subgroup Γ))
    (ω : Ω) (hω : stabilizer Γ ω = Subgroup.zpowers (S.Fr w) ⊔ S.A) :
    ∃ a : ℕ, (S.sat y w).filter (fun b : ℂ => b ^ LL S = c.1 (S.Fr w ^ LL S) x) =
      (Sys.cyc c (S.Fr w) x).map ((S.η (S.Fr w) : ℂ) ^ a * ·) := by
  have := hc.1.1
  obtain ⟨hp, -, -, -, hAL, hLv, -⟩ := hS.base
  have hA := (hLv _ hAL).1
  have hA' := (hLv _ hAL).2.1
  obtain ⟨N, hN, hk⟩ := hc.1.2.2
  have hNn := (hLv _ hN).1
  have hNf := (hLv _ hN).2.1
  set g := S.Fr w with hgdef
  have hL : 0 < LL S := Nat.mul_pos hp.pos (Nat.pos_of_ne_zero hA'.index_ne_zero)
  have hM0 : 0 < N.index := Nat.pos_of_ne_zero hNf.index_ne_zero
  have hM : ∀ x', c.1 (g ^ LL S) x' ^ N.index = 1 := fun x' => by
    rw [← cpow c (hc.1.2.1 _ (powA hS g) x')]
    exact (hk _ (N.pow_index_mem _) x').2
  have hgω : g • ω = ω := by
    rw [← mem_stabilizer_iff, hω]; exact Subgroup.mem_sup_left (Subgroup.mem_zpowers g)
  obtain ⟨l, hl, hlp⟩ := Nat.exists_infinite_primes (LL S * N.index + 1)
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℂˣ, IsPrimitiveRoot ξ l := ⟨_, (Complex.isPrimitiveRoot_exp l hlp.ne_zero).isUnit_unit hlp.ne_zero⟩
  have hz : ∀ u : Ω, IsOfFinOrder (if u = ω then 1 else ξ) ∧ (if g • u = ω then 1 else ξ) = (if u = ω then 1 else ξ) := fun u => by
    refine ⟨?_, ?_⟩
    · split_ifs
      · exact IsOfFinOrder.one
      · exact isOfFinOrder_iff_pow_eq_one.2 ⟨l, hlp.pos, hξ.pow_eq_one⟩
    · have : g • u = ω ↔ u = ω := by
        conv_lhs => rw [← hgω]
        exact smul_left_cancel_iff g
      simp only [this]
  obtain ⟨φ, hφa, hφg, -, hv, -, i, hiN, u₀, ho, hi1⟩ := hS.mark Ω inferInstance hF hT N hN w w (fun u => if u = ω then 1 else ξ)
    (fun u => if u = ω then 1 else ξ) 2 hw.1 hw.1 (Or.inr ⟨rfl, rfl⟩) hz hz two_pos
  have hi0 : φ.1 i u₀ ≠ 1 := fun e => by rw [e, orderOf_one] at ho; omega
  have hφω : φ.1 g ω = 1 := by
    have := hv ω
    rw [period_eq_one_iff.2 hgω, pow_one] at this
    exact this.trans (if_pos rfl)
  have h0 : φ.1 (g ^ LL S) ω = 1 := by rw [cpow φ hgω, hφω, one_pow]
  have h1 : ∀ u ≠ ω, φ.1 (g ^ LL S) u ^ N.index ≠ 1 := fun u hu e => by
    obtain ⟨m, hm⟩ := pow_smul_eq_iff_period_dvd.1 (hF _ (powA hS g) u)
    have hv' : φ.1 (g ^ period g u) u = ξ := (hv u).trans (if_neg hu)
    rw [hm, pow_mul, cpow φ (pow_period_smul g u), hv', ← pow_mul, hξ.pow_eq_one_iff_dvd] at e
    have h2 : l ∣ LL S * N.index := e.trans (Nat.mul_dvd_mul_right (Dvd.intro_left _ hm.symm) _)
    have := Nat.le_of_dvd (Nat.mul_pos hL hM0) h2
    omega
  obtain ⟨hf, hcard, hnd, -⟩ := (E.2 Γ X c g).2.1 x
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂˣ, IsPrimitiveRoot ζ (period g x) := ⟨_, (Complex.isPrimitiveRoot_exp _ hf.ne').isUnit_unit hf.ne'⟩
  obtain ⟨κ, hκ⟩ := kappa (stabilizer Γ ω) g x (fun h hh => by
    obtain ⟨_, ⟨k, rfl⟩, a, ha, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (hω ▸ hh)
    exact ⟨k, fun u => by rw [mul_smul, hc.1.2.1 a ha]⟩) ζ hζ.pow_eq_one
  have hκ1 : ∀ h : stabilizer Γ ω, (h : Γ) • x = x → κ h = 1 := fun h hh => by simpa using hκ h 0 (by simpa using hh)
  obtain ⟨e, he, heK⟩ := (E.2 Γ Ω φ g).2.2.2.2.2.2 ω κ hT
  have heA : e.Kill S.A := heK _ hA fun n hn => ⟨hF n hn ω, hκ1 _ (hc.1.2.1 n hn x)⟩
  have km : ∀ M M' : Subgroup Γ, φ.Kill M → M' ≤ M → M' ≤ S.A → (φ * e).Kill M' := fun M M' h m m' n hn u =>
    ⟨(h n (m hn) u).1, by rw [Coc.mul_ap, (h n (m hn) u).2, (heA n (m' hn) u).2, one_mul]⟩
  have hA1 : ∀ a ∈ S.A, ∀ u, (φ * e).1 a u = φ.1 a u := fun a ha u => by rw [Coc.mul_ap, (heA a ha u).2, mul_one]
  have R := reg_mark hS hNn hk hc.2.2 hF hT hiN hi0 hi1
  have R' := reg_mark (φ := φ * e) hS hNn hk hc.2.2 hF hT hiN (u₀ := u₀) (by rwa [hA1 _ hiN.2])
    fun u hu => by rw [hA1 _ hiN.2, hi1 u hu]
  have hφa' : S.Adm (φ * e) := by
    obtain ⟨k1, k2, N', hN', k3⟩ := hφa
    exact ⟨k1, k2, _, (hLv _ hN').2.2 _ hAL, km _ _ k3 inf_le_left inf_le_right⟩
  obtain ⟨z, t, hz1, ht, hP⟩ := step E hS hc hy hw x hi hM ⟨hφa, hT, R.1⟩ hφg R.2 hgω h0 h1
  obtain ⟨z', t', hz2, ht', hP'⟩ := step E hS hc hy hw x hi hM ⟨hφa', hT, R'.1⟩ ⟨hw.1, km _ _ hφg.2 le_rfl hw.1⟩ R'.2 hgω
    (by rw [hA1 _ (powA hS _)]; exact h0) (fun u hu => by rw [hA1 _ (powA hS _)]; exact h1 u hu)
  have hq : (x, ω) ∈ orbit Γ (Quotient.mk (orbitRel Γ (X × Ω)) (x, ω)).out :=
    orbitRel_apply.1 (Quotient.exact (Quotient.out_eq _).symm)
  generalize (Quotient.mk (orbitRel Γ (X × Ω)) (x, ω)).out = q at hq hz1 hz2
  have hok := admissible_orb hS (adm_prod hS hc.1 hφa) R.2 q
  have hch : ((c.prod (φ * e)).orb q).ch = ((c.prod φ).orb q).ch := funext fun γ => by
    refine ((E.2 Γ _ ((c.prod (φ * e)).orb q) γ).2.2.2.2.2.1 _ ((c.prod φ).orb q)).2 ⟨_, hq⟩ ⟨_, hq⟩ hok.2.1 hok.2.1 rfl ?_
    intro h hh
    have hh' : h • (x, ω) = (x, ω) := congrArg Subtype.val hh
    show c.1 h x * (φ.1 h ω * e.1 h ω) = c.1 h x * φ.1 h ω
    rw [he ⟨h, (Prod.ext_iff.1 hh').2⟩, hκ1 _ (Prod.ext_iff.1 hh').1, mul_one]
  rw [hch] at hz2
  obtain ⟨j, hj⟩ := hS.uq _ _ hok z z' hz1 hz2
  have hj' := hj w (good_orb ⟨hw.1, kill_prod hw.2 hφg.2 le_rfl le_rfl⟩ _)
  have hη : IsPrimitiveRoot (S.η g : ℂ) S.p := IsPrimitiveRoot.coe_units_iff.2 (prim hS hg)
  have hηj : ((S.η g : ℂ) ^ j) ^ S.p = 1 := by rw [← pow_mul, mul_comm, pow_mul, hη.pow_eq_one, one_pow]
  have hηL : ((S.η g : ℂ) ^ j) ^ LL S = 1 := by rw [LL, pow_mul, hηj, one_pow]
  rw [hj', Multiset.filter_map] at hP'
  simp only [Function.comp_def, mul_pow, ← hgdef, hηL, one_mul] at hP'
  rw [← hgdef, hφω, Units.val_one, one_pow] at ht
  rw [← hgdef, Coc.mul_ap, hφω, one_mul, he ⟨g, hgω⟩, hκ _ 1 (by simp), zpow_one] at ht'
  have hζ' : IsPrimitiveRoot (ζ : ℂ) (period g x) := IsPrimitiveRoot.coe_units_iff.2 hζ
  have hr0 : (S.η g : ℂ) ^ j * t ≠ 0 := fun e0 => by
    have : ((S.η g : ℂ) ^ j * t) ^ S.p = 1 := by rw [mul_pow, hηj, ht, one_mul]
    rw [e0, zero_pow hp.ne_zero] at this
    exact zero_ne_one this
  refine coset hf hp.pos (r := t' / ((S.η g : ℂ) ^ j * t)) (Units.ne_zero _) (hζ'.pow_of_coprime _ hcop) hη
    (by rw [div_pow, mul_pow, hηj, ht, ht', one_mul, div_one]) ?_ hcard hnd (sat_filter E hS hc hy hw x hi)
  intro b hb
  have h3 := Multiset.mem_map_of_mem (t' * ·) hb
  rw [← hP'] at h3
  obtain ⟨b1, hb1, e1⟩ := Multiset.mem_map.1 h3
  have hb2 : b1 ∈ (S.sat z w).filter (fun b : ℂ => b ^ LL S = c.1 (g ^ LL S) x) := by
    rw [Multiset.mem_filter] at hb1 ⊢; exact hb1
  rw [hP] at hb2
  obtain ⟨b2, hb3, rfl⟩ := Multiset.mem_map.1 hb2
  have : t' / ((S.η g : ℂ) ^ j * t) * b = b2 := by
    rw [div_mul_eq_mul_div, div_eq_iff hr0, ← e1]; ring
  rw [this]; exact hb3
end SolubleTowers.L6

namespace SolubleTowers
open L6
theorem l6 (E : Eig) : L6 := by
  intro Γ _ S hS X _ c hc y hy w x hw hg hst hiso
  have := hc.1.1
  have hA := (hS.base.2.2.2.2.2.1 _ hS.base.2.2.2.2.1).1
  have hA' := (hS.base.2.2.2.2.2.1 _ hS.base.2.2.2.2.1).2.1
  have H := (E.2 Γ X c (S.Fr w)).2.1
  have hL := hc.1.2.1 _ (powA hS (S.Fr w))
  have ex : ∀ x', ∃ e ∈ Sys.cyc c (S.Fr w) x', e ^ LL S = c.1 (S.Fr w ^ LL S) x' := fun x' => by
    obtain ⟨e, he⟩ := Multiset.card_pos_iff_exists_mem.1 ((H x').2.1 ▸ (H x').1)
    exact ⟨e, he, cyc_pow c (hL _) (H _).1 he⟩
  have hi : ∀ x', c.1 (S.Fr w ^ LL S) x' = c.1 (S.Fr w ^ LL S) x → x' ∈ orbit (Subgroup.zpowers (S.Fr w)) x := fun x' h => by
    by_contra hn
    obtain ⟨a, ha, ha'⟩ := ex x
    obtain ⟨b, hb, hb'⟩ := ex x'
    exact hiso x' hn a ha b hb (ha'.trans (h ▸ hb'.symm))
  have hiff : ∀ b ∈ S.sat y w, (∃ e ∈ Sys.cyc c (S.Fr w) x, S.Cls b e) ↔ b ^ LL S = c.1 (S.Fr w ^ LL S) x := fun b _ =>
    ⟨fun ⟨e, he, h⟩ => Eq.trans h (cyc_pow c (hL _) (H _).1 he), fun h => (ex x).imp fun e he => ⟨he.1, h.trans he.2.symm⟩⟩
  rw [Multiset.filter_congr hiff]
  by_cases hT : Trs X S.η.ker
  · have : (Subgroup.zpowers (S.Fr w) ⊔ S.A).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_right
    refine main (Ω := Γ ⧸ (Subgroup.zpowers (S.Fr w) ⊔ S.A)) E hS hc hy hw x hi hg (cop hS hc.1.2.1 hg hst hT) ?_
      ⟨⟨((1 : Γ) : Γ ⧸ _)⟩, fun u v => (exists_smul_eq Γ u v).imp fun h hh => ⟨trivial, hh⟩⟩ ((1 : Γ) : Γ ⧸ _) (stabilizer_quotient _)
    intro a ha u
    induction u using QuotientGroup.induction_on with
    | H γ =>
      refine QuotientGroup.eq.2 (Subgroup.mem_sup_right ?_)
      simpa [mul_assoc] using hA.conj_mem' _ (S.A.inv_mem ha) γ
  · refine ⟨0, ?_⟩
    have : S.sat y w = eig c (S.Fr w) := E.1 _ _ fun j =>
      ((hS.pw X c hc y hy w hw).2 hT j).trans ((E.2 Γ X c (S.Fr w)).1 j).symm
    rw [this, eig_filter E c hL x hi]
    simp
end SolubleTowers
