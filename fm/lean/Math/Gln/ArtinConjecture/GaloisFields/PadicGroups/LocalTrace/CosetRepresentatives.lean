import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalTrace.DoubleCosetTorusPart
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OrdinaryPart.DoubleCosetFiniteness
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.loctrin
variable {x : LocalCorrespondence.LF} {n : ℕ} {ϖ : x.Kˣ}

theorem shapeSubgroup_relIndex (hu : RamanujanSelberg.Unif x.v ϖ) {Q : Fin n → Fin n → Prop} (hQ : IsTransitiveUpperPositions Q) {M : ℕ} {m : Fin n → ℤ}
    (hm : StrictAnti m) : (ShiftedLevelSubgroup (x := x) Q hQ M m).relIndex (ShiftedLevelSubgroup Q hQ M 0) =
      ∏ p : {p : Fin n × Fin n // Q p.1 p.2}, x.q ^ (m p.1.1 - m p.1.2).toNat := by
  obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ a b : Fin n, m a - m b ≤ L :=
    ⟨(Finset.univ : Finset (Fin n × Fin n)).sup fun p => (m p.1 - m p.2).toNat, fun a b => by
      have := Finset.le_sup (f := fun p : Fin n × Fin n => (m p.1 - m p.2).toNat) (Finset.mem_univ (a, b))
      simp only at this; omega⟩
  have hg : ∀ a b, Q a b → 0 < m a - m b := fun a b h => by have := hm (hQ.lt a b h); omega
  have h1 := Hs_relIndex (x := x) hu hQ (M := M) (T := M + L) (e := m) (fun a b h => by have := hg a b h; omega)
    (fun a b h => by have := hL a b; push_cast; omega)
  have h2 := Hs_relIndex (x := x) hu hQ (M := M) (T := M + L) (e := 0) (fun a b h => by simp)
    (fun a b h => by push_cast; simp)
  have hle : ShiftedLevelSubgroup (x := x) Q hQ (M + L) 0 ≤ ShiftedLevelSubgroup Q hQ M m := fun g (hg' : HasShiftedLevelShape Q (M + L) 0 g.val) =>
    ⟨hg'.1, hg'.2.1, fun a b h => (hg'.2.2 a b h).trans (valuationPower_le_iff.2 (by have := hL a b; simp; omega))⟩
  have h3 := Subgroup.relIndex_mul_relIndex _ _ _ hle (Hs_m_le (x := x) hQ (M := M) hm)
  rw [h1, h2] at h3
  refine mul_left_cancel₀ (Finset.prod_ne_zero_iff.2 fun p _ => pow_ne_zero _ (ArtinGaloisProofs.f42.q_pos (x := x)).ne') (h3.trans ?_)
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← pow_add]; congr 1
  have := hg _ _ p.2; have := hL p.1.1 p.1.2
  simp; omega

abbrev TorusClasses (x : LocalCorrespondence.LF) (n M : ℕ) (hM : 1 ≤ M) : Type := T0 x n ⧸ (T1 x n M hM).subgroupOf (T0 x n)
abbrev UnipotentClasses (x : LocalCorrespondence.LF) (n M : ℕ) (m : Fin n → ℤ) : Type :=
  (ShiftedLevelSubgroup (x := x) (up n) (up_sh n) M 0) ⧸ (ShiftedLevelSubgroup (x := x) (up n) (up_sh n) M m).subgroupOf (ShiftedLevelSubgroup (up n) (up_sh n) M 0)

theorem finite_Td (hu : RamanujanSelberg.Unif x.v ϖ) (M : ℕ) (hM : 1 ≤ M) : Finite (TorusClasses x n M hM) := by
  haveI := finite_quotient_principalCongruenceSubgroup (x := x) (n := n) M hu
  refine Finite.of_injective (fun q : TorusClasses x n M hM => (QuotientGroup.mk ⟨dg q.out.1, dg_mem_Kc_zero q.out.2⟩ :
    (PrincipalCongruenceSubgroup₈ 0 : Subgroup (GL (Fin n) x.K)) ⧸ (PrincipalCongruenceSubgroup₈ M).subgroupOf (PrincipalCongruenceSubgroup₈ 0))) fun p q h => ?_
  rw [← QuotientGroup.out_eq' p, ← QuotientGroup.out_eq' q]
  refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 fun i => ?_)
  have h1 := (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 h)).2.2 i i
  simpa [diagonalUnit_inv₆, diagonalGL_val₆, Matrix.diagonal_mul] using h1

theorem finite_Ud (hu : RamanujanSelberg.Unif x.v ϖ) (M : ℕ) {m : Fin n → ℤ} (hm : StrictAnti m) : Finite (UnipotentClasses x n M m) := by
  refine Nat.finite_of_card_ne_zero ?_
  show (ShiftedLevelSubgroup (x := x) (up n) (up_sh n) M m).relIndex (ShiftedLevelSubgroup (up n) (up_sh n) M 0) ≠ 0
  rw [shapeSubgroup_relIndex hu (up_sh n) hm]
  exact Finset.prod_ne_zero_iff.2 fun p _ => pow_ne_zero _ (ArtinGaloisProofs.f42.q_pos (x := x)).ne'

def rep {M : ℕ} {hM : 1 ≤ M} (ϖ : x.Kˣ) (m : Fin n → ℤ) (p : TorusClasses x n M hM × UnipotentClasses x n M m) : GL (Fin n) x.K :=
  dg p.1.out.1 * p.2.out.1 * tt ϖ m

def cx (ϖ : x.Kˣ) (C0 : Fin n → (x.Kˣ →* ℂˣ)) (M : ℕ) (m : Fin n → ℤ) (g : GL (Fin n) x.K) : ℂ :=
  if h : ∃ d, InDoubleCosetSupport ϖ M m g d then ∏ i, (((C0 i (h.choose i))⁻¹ : ℂˣ) : ℂ) else 0

variable {M : ℕ} {hM : 1 ≤ M} {m : Fin n → ℤ} {C0 : Fin n → (x.Kˣ →* ℂˣ)}

theorem coeff_eq_prod_inv_of_inDoubleCosetSupport (hu : RamanujanSelberg.Unif x.v ϖ) (hC0 : Triv C0 M) (hM : 1 ≤ M) {g : GL (Fin n) x.K} {d : Fin n → x.Kˣ}
    (h : InDoubleCosetSupport ϖ M m g d) : cx ϖ C0 M m g = ∏ i, (((C0 i (d i))⁻¹ : ℂˣ) : ℂ) := by
  have he : ∃ d, InDoubleCosetSupport ϖ M m g d := ⟨d, h⟩
  rw [cx, dif_pos he]
  have hs := he.choose_spec
  obtain ⟨-, q', hq', u', hu', e'⟩ := hs
  obtain ⟨-, q, hq, u, hu1, e⟩ := h
  have hd := (doubleCoset_decomposition_unique hu hM hq hq' hu1 hu' (e.symm.trans e')).1
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 := hC0 i _ (hd i)
  rw [Pi.mul_apply, Pi.inv_apply, map_mul, map_inv, inv_mul_eq_one] at h1
  rw [h1]

theorem cx_biinvariant (hu : RamanujanSelberg.Unif x.v ϖ) (hC0 : Triv C0 M) (hM : 1 ≤ M) (hm : StrictAnti m)
    {u1 u2 : GL (Fin n) x.K} (h1 : u1 ∈ PrincipalCongruenceSubgroup₈ M) (h2 : u2 ∈ PrincipalCongruenceSubgroup₈ M) (g : GL (Fin n) x.K) :
    cx ϖ C0 M m (u1 * g * u2) = cx ϖ C0 M m g := by
  by_cases h : ∃ d, InDoubleCosetSupport ϖ M m g d
  · obtain ⟨d, hd⟩ := h
    rw [coeff_eq_prod_inv_of_inDoubleCosetSupport hu hC0 hM hd, coeff_eq_prod_inv_of_inDoubleCosetSupport hu hC0 hM (inDoubleCosetSupport_mul_mul hu hM hm hd h1 h2)]
  · rw [cx, cx, dif_neg h, dif_neg]
    rintro ⟨d, hd⟩
    exact h ⟨d, by simpa [mul_assoc] using inDoubleCosetSupport_mul_mul hu hM hm hd (inv_mem h1) (inv_mem h2)⟩

theorem inDoubleCosetSupport_rep (p : TorusClasses x n M hM × UnipotentClasses x n M m) : InDoubleCosetSupport ϖ M m (rep ϖ m p) p.1.out.1 :=
  ⟨p.1.out.2, p.2.out.1, p.2.out.2, 1, one_mem _, (mul_one _).symm⟩

theorem coeff_rep_eq_prod_inv (hu : RamanujanSelberg.Unif x.v ϖ) (hC0 : Triv C0 M) (p : TorusClasses x n M hM × UnipotentClasses x n M m) :
    cx ϖ C0 M m (rep ϖ m p) = ∏ i, (((C0 i (p.1.out.1 i))⁻¹ : ℂˣ) : ℂ) := coeff_eq_prod_inv_of_inDoubleCosetSupport hu hC0 hM (inDoubleCosetSupport_rep p)

theorem rep_uniq (hu : RamanujanSelberg.Unif x.v ϖ) {p p' : TorusClasses x n M hM × UnipotentClasses x n M m}
    (h : (rep ϖ m p)⁻¹ * rep ϖ m p' ∈ PrincipalCongruenceSubgroup₈ M) : p = p' := by
  have e : dg p.1.out.1 * p.2.out.1 * tt ϖ m * ((rep ϖ m p)⁻¹ * rep ϖ m p') =
      dg p'.1.out.1 * p'.2.out.1 * tt ϖ m * 1 := by
    show rep ϖ m p * _ = rep ϖ m p' * 1
    group
  obtain ⟨h1, h2⟩ := doubleCoset_decomposition_unique hu hM p.2.out.2 p'.2.out.2 h (one_mem _) e
  have e1 : p.1 = p'.1 := by
    rw [← QuotientGroup.out_eq' p.1, ← QuotientGroup.out_eq' p'.1]
    exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 h1)
  have e2 : p.2 = p'.2 := by
    rw [← QuotientGroup.out_eq' p.2, ← QuotientGroup.out_eq' p'.2]
    exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (h2 (by rw [e1])))
  exact Prod.ext e1 e2

theorem rep_exists (hu : RamanujanSelberg.Unif x.v ϖ) (hM : 1 ≤ M) {g : GL (Fin n) x.K} {d : Fin n → x.Kˣ}
    (h : InDoubleCosetSupport ϖ M m g d) : ∃ p : TorusClasses x n M hM × UnipotentClasses x n M m, (rep ϖ m p)⁻¹ * g ∈ PrincipalCongruenceSubgroup₈ M := by
  obtain ⟨hd, q, hq, u, hu1, rfl⟩ := h
  let a : TorusClasses x n M hM := QuotientGroup.mk ⟨d, hd⟩
  have ha : a.out.1⁻¹ * d ∈ T1 x n M hM :=
    Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' a))
  set ε := a.out.1⁻¹ * d with hε
  have hq' : dg ε * q * (dg ε)⁻¹ ∈ ShiftedLevelSubgroup (up n) (up_sh n) M 0 := dg_conj_mem_Hs _ (T1_le hM ha) hq
  let b : UnipotentClasses x n M m := QuotientGroup.mk ⟨_, hq'⟩
  have hb : b.out.1⁻¹ * (dg ε * q * (dg ε)⁻¹) ∈ ShiftedLevelSubgroup (up n) (up_sh n) M m :=
    Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' b))
  refine ⟨(a, b), ?_⟩
  have e : (rep ϖ m (a, b))⁻¹ * (dg d * q * tt ϖ m * u) =
      ((tt ϖ m)⁻¹ * (b.out.1⁻¹ * (dg ε * q * (dg ε)⁻¹)) * tt ϖ m) * dg ε * u := by
    have ed : dg d = dg a.out.1 * dg ε := by
      rw [hε]; exact Units.ext (by simp [diagonalGL_val₆, mul_inv_cancel_left₀])
    have ec : dg ε * tt ϖ m = tt ϖ m * dg ε := Units.ext (by simp [tt, diagonalGL_val₆, mul_comm])
    simp only [rep]
    rw [ed, mul_assoc _ (tt ϖ m) (dg ε), ← ec]
    group
  rw [e]
  exact mul_mem (mul_mem (Gt_conj hu hM hb) (dg_mem_Kc hM ha)) hu1

variable [Fintype (TorusClasses x n M hM)] [Fintype (UnipotentClasses x n M m)]
omit [Fintype (UnipotentClasses x n M m)] in
variable (hM) in
def CosetRepresentativeSet (ϖ : x.Kˣ) (m : Fin n → ℤ) [Fintype (UnipotentClasses x n M m)] : Finset (GL (Fin n) x.K) :=
  (Finset.univ : Finset (TorusClasses x n M hM × UnipotentClasses x n M m)).image (rep ϖ m)

theorem cx_ne_zero_of_mem_Rset (hu : RamanujanSelberg.Unif x.v ϖ) (hC0 : Triv C0 M) {g : GL (Fin n) x.K} (h : g ∈ CosetRepresentativeSet hM ϖ m) :
    cx ϖ C0 M m g ≠ 0 := by
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 h
  rw [coeff_rep_eq_prod_inv hu hC0]
  exact Finset.prod_ne_zero_iff.2 fun i _ => Units.ne_zero _

theorem existsUnique_mem_Rset_of_cx_ne_zero (hu : RamanujanSelberg.Unif x.v ϖ) {g : GL (Fin n) x.K} (h : cx ϖ C0 M m g ≠ 0) :
    ∃! y, y ∈ CosetRepresentativeSet hM ϖ m ∧ y⁻¹ * g ∈ PrincipalCongruenceSubgroup₈ M := by
  have he : ∃ d, InDoubleCosetSupport ϖ M m g d := by
    by_contra he; exact h (dif_neg he)
  obtain ⟨d, hd⟩ := he
  obtain ⟨p, hp⟩ := rep_exists hu hM hd
  refine ⟨_, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ p), hp⟩, ?_⟩
  rintro y ⟨hy, hy'⟩
  obtain ⟨p', -, rfl⟩ := Finset.mem_image.1 hy
  rw [rep_uniq hu (p := p') (p' := p) (by
    have := mul_mem hy' (inv_mem hp)
    rwa [show (rep ϖ m p')⁻¹ * g * ((rep ϖ m p)⁻¹ * g)⁻¹ = (rep ϖ m p')⁻¹ * rep ϖ m p by group] at this)]

theorem sum_Rset_eq_sum_sum (hu : RamanujanSelberg.Unif x.v ϖ) (f : GL (Fin n) x.K → ℂ) :
    ∑ g ∈ CosetRepresentativeSet hM ϖ m, f g = ∑ d : TorusClasses x n M hM, ∑ q : UnipotentClasses x n M m, f (rep ϖ m (d, q)) := by
  rw [CosetRepresentativeSet, Finset.sum_image (fun p _ p' _ h => rep_uniq hu (by rw [h, inv_mul_cancel]; exact one_mem _)),
    Fintype.sum_prod_type]

end ArtinGaloisProofs.loctrin
