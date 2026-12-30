import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.FrobeniusPolynomial.BoundedCoefficients
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.FrobeniusPolynomial.Compactness
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalClassFieldTheory
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
namespace ArtinAllFieldsProofs.BoundedPeriodFrobeniusPoly
variable {p : ℕ} [Fact p.Prime]

theorem resDeg_spec (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] :
    0 < resDeg 𝒦 ∧ EichlerShimuraIwahori.ResidueFieldDegreeDivides 𝒦.fixingSubgroup (resDeg 𝒦) := by
  let u : 𝒦ˣ := Units.mk0 (p : 𝒦) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hu : ‖(u : 𝒦)‖ ^ Module.finrank ℚ_[p] 𝒦 = ‖(p : ℚ_[p])‖ ^ Module.finrank ℚ_[p] 𝒦 := by
    rw [Units.val_mk0, show (p : 𝒦) = algebraMap ℚ_[p] 𝒦 p from (map_natCast _ _).symm, norm_algebraMap']
  obtain ⟨h0, s, hs, hd⟩ : resDeg 𝒦 ∈ {f | 0 < f ∧ ∃ s ∈ 𝒦.fixingSubgroup, HasDeg s f} :=
    Nat.sInf_mem ⟨_, Module.finrank_pos, _, (art 𝒦 u).2, hasDeg_artinMap hu⟩
  refine ⟨h0, h0, fun x hx hx1 => ?_⟩
  simpa [hx s hs] using hd x hx1

theorem splits {n : ℕ} (A : Matrix (Fin n) (Fin n) (PadicAlgCl p)) :
    ∃ α : Fin n → PadicAlgCl p, A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (α i)) := by
  have hs : A.charpoly.Splits := IsAlgClosed.splits _
  have hc : A.charpoly.roots.toList.length = n := by
    rw [Multiset.length_toList, ← hs.natDegree_eq_card_roots, A.charpoly_natDegree_eq_dim, Fintype.card_fin]
  refine ⟨fun i => A.charpoly.roots.toList[i.1]'(hc.symm ▸ i.2), ?_⟩
  have key : ∀ l : List (PadicAlgCl p), ∀ h : l.length = n, (l.map fun a => Polynomial.X - Polynomial.C a).prod =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (l[i.1]'(h.symm ▸ i.2))) := fun l h => by
    subst h
    conv_lhs => rw [← List.ofFn_getElem (xs := l), List.map_ofFn, List.prod_ofFn]
    rfl
  conv_lhs => rw [hs.eq_prod_roots_of_monic A.charpoly_monic, ← Multiset.coe_toList A.charpoly.roots,
    Multiset.map_coe, Multiset.prod_coe]
  exact key _ hc

theorem det_unit {G : Type} [Group G] [TopologicalSpace G] {E : PField p} {X : Dom E} {n : ℕ}
    {ρ : G → Mat n X} (h : IsLift ρ) (g : G) : IsUnit (ρ g).det := by
  have e : (ρ g).map (IsLocalRing.residue X) = 1 := by
    ext i k
    have h1 : IsLocalRing.residue X ((ρ g - 1) i k) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 (h.res g i k))
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h1
    rw [Matrix.map_apply, h1]
    rcases eq_or_ne i k with rfl | hik <;> simp [*]
  refine (isUnit_map_iff (IsLocalRing.residue X) _).1 ?_
  rw [RingHom.map_det, RingHom.mapMatrix_apply, e, Matrix.det_one]
  exact isUnit_one

def zI (E : PField p) : ℤ_[p] →+* IntegerSubring₂ E :=
  ((algebraMap ℚ_[p] (PadicAlgCl p)).comp (PadicInt.Coe.ringHom (p := p))).codRestrict _ fun z =>
    ⟨E.algebraMap_mem _, by
      show ‖algebraMap ℚ_[p] (PadicAlgCl p) (z : ℚ_[p])‖ ≤ 1
      rw [norm_algebraMap']; exact z.norm_le_one⟩

theorem bdd (C : Const p) (w : ℕ) : ∃ a : ℕ, ∀ γ, ∀ b ∈ Finset.univ.val.map (hodge C w γ), -(a : ℤ) ≤ b ∧ b ≤ a := by
  refine ⟨w + ∑ i : Fin C.N, (C.h i).natAbs, fun γ b hb => ?_⟩
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hb
  have h1 : (C.h i).natAbs ≤ ∑ i : Fin C.N, (C.h i).natAbs :=
    Finset.single_le_sum (f := fun i : Fin C.N => (C.h i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  unfold hodge
  split_ifs <;> omega

theorem frobPoly (C : Const p) (w : ℕ) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] {E : PField p} (X : Dom E)
    (ρ : 𝒦.fixingSubgroup → Mat (2 * C.b) X) (hX : ArtinAllFieldsProofs.CrystallinePath.IsComp 𝒦 (hodge C w) X ρ) :
    ∃ (P : Polynomial X) (k : ℕ), ArtinAllFieldsProofs.CrystallinePath.FrobPoly C 𝒦 ρ P k ∧
      ∀ i < C.N, P.coeff i ∈ Ideal.span {(p : X)} := by
  classical
  obtain ⟨f0, hr⟩ := resDeg_spec 𝒦
  set f := resDeg 𝒦
  letI : Algebra ℤ_[p] X := ((algebraMap (IntegerSubring₂ E) X).comp (zI E)).toAlgebra
  let y : X.Pt → X →ₐ[ℤ_[p]] PadicHodge.Qp p := fun x => ⟨x.f, fun z => x.lin (zI E z)⟩
  let ρ' : PadicHodge.Γ p → GL (Fin C.N) X := fun g =>
    if h : g ∈ 𝒦.fixingSubgroup then Matrix.GeneralLinearGroup.mk'' (ρ ⟨g, h⟩) (det_unit hX.lift _) else 1
  let τ : X.Pt → PadicHodge.LRep p C.N := fun x => ArtinAllFieldsProofs.CrystallinePath.toL (ArtinAllFieldsProofs.CrystallinePath.pt ρ x)
  have hτ : ∀ (x : X.Pt), ∀ g ∈ 𝒦.fixingSubgroup, (τ x g).val = (ρ' g).val.map (y x) := fun x g hg => by
    have hu : IsUnit (ArtinAllFieldsProofs.CrystallinePath.pt ρ x ⟨g, hg⟩).det := by
      have := (det_unit hX.lift ⟨g, hg⟩).map x.f
      rwa [RingHom.map_det] at this
    simp only [τ, ρ', ArtinAllFieldsProofs.CrystallinePath.toL, dif_pos hg, dif_pos hu]
    rfl
  have exA : ∀ x : X.Pt, ∃ A, EichlerShimuraIwahori.HasFrobeniusMatrix 𝒦.fixingSubgroup (τ x) f A := fun x =>
    (EichlerShimuraIwahori.laws_holds p).ex _ _ _ _ hr (hX.crys x).1
  choose A hA using exA
  choose α hα using fun x => splits (A x)
  obtain ⟨a, ha⟩ := bdd C w
  choose c hc using fun i : Fin C.N => finite_bd 𝒦 hr C.N a i i.2.le
  let t : Fin C.N → X.Pt → PadicAlgCl p := fun i x => (p : PadicAlgCl p) ^ c i * (A x).charpoly.coeff i
  have ex : ∀ i, ∃ r : X, ∀ x : X.Pt, x.f r = t i x := fun i => glue (t i) fun F => by
    obtain ⟨r, hr'⟩ := hc i (fun x : F => y x.1)
      (fun x => let ⟨E', _, fd, h⟩ := x.1.finite; ⟨E', fd, fun r => ⟨h r, x.1.le r⟩⟩)
      ρ' (fun x => τ x.1) (fun x => hτ x.1) (fun x => (hX.crys x.1).1) _ ha (fun x => (hX.crys x.1).2)
      (fun x => A x.1) (fun x => hA x.1)
    exact ⟨r, fun x hx => hr' ⟨x, hx⟩⟩
  choose r hr' using ex
  set k := (∑ i, c i) + 1 with hk
  let co : Fin C.N → X := fun i => (p : X) ^ (k * (C.N - i) - c i) * r i
  have ck : ∀ i : Fin C.N, c i < k * (C.N - i) := fun i => by
    have h1 : c i ≤ ∑ i, c i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : k ≤ k * (C.N - i) := Nat.le_mul_of_pos_right _ (by have := i.2; omega)
    omega
  let P : Polynomial X := Polynomial.X ^ C.N + ∑ i : Fin C.N, Polynomial.C (co i) * Polynomial.X ^ (i : ℕ)
  have deg : (∑ i : Fin C.N, Polynomial.C (co i) * Polynomial.X ^ (i : ℕ)).degree < (C.N : WithBot ℕ) :=
    Polynomial.degree_sum_fin_lt co
  have hm : P.Monic := Polynomial.monic_X_pow_add deg
  have hd : P.natDegree = C.N := by
    refine Polynomial.natDegree_eq_of_degree_eq_some ?_
    rw [Polynomial.degree_add_eq_left_of_degree_lt] <;> rw [Polynomial.degree_X_pow]
    exact deg
  have hP : ∀ j : Fin C.N, P.coeff j = co j := fun j => by
    simp [P, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff, j.2.ne, Fin.val_inj]
  refine ⟨P, k, ⟨hm, hd, fun x => ⟨α x, ⟨A x, hA x, hα x⟩, ?_⟩⟩, fun i hi => ?_⟩
  · have e : ∏ i, (Polynomial.X - Polynomial.C ((p : PadicAlgCl p) ^ k * α x i)) =
        ((p : PadicAlgCl p) ^ k • Matrix.diagonal (α x)).charpoly := by
      rw [← Matrix.diagonal_smul, Matrix.charpoly_diagonal]; rfl
    change P.map x.f = ∏ i : Fin C.N, _
    rw [e]
    refine Polynomial.ext fun j => ?_
    rcases lt_trichotomy j C.N with hj | rfl | hj
    · have h1 : (Matrix.diagonal (α x)).charpoly = (A x).charpoly := by
        rw [Matrix.charpoly_diagonal, hα x]
      rw [charpoly_smul _ ((IsUnit.mk0 _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)).pow k) hj.le, h1,
        Polynomial.coeff_map, hP ⟨j, hj⟩, map_mul, map_pow, map_natCast, hr', ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel (ck ⟨j, hj⟩).le, ← pow_mul]
    · rw [Polynomial.coeff_map, show P.coeff C.N = 1 by rw [← hd]; exact hm, map_one]
      have := (Matrix.charpoly_monic ((p : PadicAlgCl p) ^ k • Matrix.diagonal (α x))).coeff_natDegree
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
      exact this.symm
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (((P.natDegree_map_le).trans hd.le).trans_lt hj),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [Matrix.charpoly_natDegree_eq_dim] using hj)]
  · rw [hP ⟨i, hi⟩, Ideal.mem_span_singleton]
    exact (dvd_pow_self _ (Nat.sub_pos_of_lt (ck ⟨i, hi⟩)).ne').mul_right _

end ArtinAllFieldsProofs.BoundedPeriodFrobeniusPoly
