import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Slope
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.RankOneSlope
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.WeilDeligneIsocliny
open PadicHodge
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem pow_comm_of_fin {M : Type} [Monoid M] (u : Mˣ) (x : M) {S : Set M} (hS : S.Finite)
    (h : ∀ k : ℕ, ∃ s ∈ S, (↑(u ^ k) : M) * x = s * x * ↑(u ^ k)) :
    Commute (↑(u ^ (hS.toFinset.card + 1).factorial) : M) x := by
  choose s hs e using h
  obtain ⟨i, hi, j, hj, ne, eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (hS.toFinset.card + 1))
    (t := hS.toFinset) (f := s) (by simp) fun k _ => hS.mem_toFinset.2 (hs k)
  have key : ∀ i j : ℕ, i < j → j ≤ hS.toFinset.card → s i = s j →
      Commute (↑(u ^ (hS.toFinset.card + 1).factorial) : M) x := by
    intro i j lt le eq
    obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
    have c : Commute (↑(u ^ d) : M) x := by
      have e1 := e (i + d)
      rw [← eq, pow_add, Units.val_mul, ← mul_assoc (s i * x), ← e i, mul_assoc, mul_assoc] at e1
      exact (Units.mul_right_inj _).1 e1
    obtain ⟨q, hq⟩ := Nat.dvd_factorial (show 0 < d by omega) (show d ≤ hS.toFinset.card + 1 by omega)
    rw [hq, pow_mul, Units.val_pow_eq_pow_val]
    exact c.pow_left q
  simp only [Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne ne with l | l
  · exact key i j l (by omega) eq
  · exact key j i l (by omega) eq.symm

theorem deg_cancel {g : Γ p} {a b : ℕ} (k : ℕ) (h : Deg g (a + k) (b + k)) : Deg g a b := by
  induction k with
  | zero => simpa using h
  | succ k ih => exact ih (SemistableCompatibility.WeilGroupFrobeniusDegree.deg_down (by simpa [add_assoc] using h))

theorem deg_pow {g : Γ p} {a b : ℕ} (h : Deg g a b) (k : ℕ) : Deg (g ^ k) (a * k) (b * k) := by
  induction k with
  | zero => simpa using SemistableCompatibility.WeilGroupFrobeniusDegree.deg_one
  | succ k ih => rw [pow_succ, mul_add, mul_add, mul_one, mul_one]; exact SemistableCompatibility.WeilGroupFrobeniusDegree.deg_mul ih h

theorem scalar_pow {H : Subgroup (Γ p)} {ρ : LRep p n} {r : Γ p → Matrix (Fin n) (Fin n) (Qp p)}
    (hw : IsWeilDeligneRepOf H ρ r 0)
    (irr : Submodule.span (Qp p) {M | ∃ γ ∈ H, ∃ a b : ℕ, Deg γ a b ∧ r γ = M} = ⊤) {g : Γ p} (hg : g ∈ H) {f : ℕ}
    (hd : Deg g 0 f) : ∃ m : ℕ, 0 < m ∧ ∃ c : Qp p, r g ^ m = Matrix.scalar (Fin n) c := by
  obtain ⟨-, hu, hm, -, U, hU, hI⟩ := SemistableCompatibility.WeilDeligneStructure.wd_str hw
  have hH : IsOpen (H : Set (Γ p)) := hw.1.1
  let S : Set (Matrix (Fin n) (Fin n) (Qp p)) := r '' {γ | γ ∈ H ∧ Deg γ 0 0}
  have one : r 1 = 1 := hI 1 U.one_mem H.one_mem SemistableCompatibility.WeilGroupFrobeniusDegree.deg_one
  have hS : S.Finite := by
    have hop : IsOpen ((U ⊓ H : Subgroup (Γ p)) : Set (Γ p)) := hU.inter hH
    have : Finite (Γ p ⧸ (U ⊓ H)) := Subgroup.quotient_finite_of_isOpen _ hop
    classical
    refine (Set.finite_range fun q : Γ p ⧸ (U ⊓ H) =>
      if h : ∃ γ, γ ∈ H ∧ Deg γ 0 0 ∧ (γ : Γ p ⧸ (U ⊓ H)) = q then r h.choose else 0).subset ?_
    rintro _ ⟨γ, ⟨hγ, dγ⟩, rfl⟩
    refine ⟨γ, ?_⟩
    have h : ∃ δ, δ ∈ H ∧ Deg δ 0 0 ∧ (δ : Γ p ⧸ (U ⊓ H)) = γ := ⟨γ, hγ, dγ, rfl⟩
    simp only [dif_pos h]
    obtain ⟨hδ, dδ, eq⟩ := h.choose_spec
    generalize h.choose = δ at hδ dδ eq ⊢
    have hmem : δ⁻¹ * γ ∈ U ⊓ H := (QuotientGroup.eq (s := U ⊓ H)).1 eq
    have dd : Deg (δ⁻¹ * γ) (0 + 0) (0 + 0) := SemistableCompatibility.WeilGroupFrobeniusDegree.deg_mul (SemistableCompatibility.WeilGroupFrobeniusDegree.deg_inv dδ) dγ
    have e1 := hm δ hδ (δ⁻¹ * γ) hmem.2 ⟨0, 0, dδ⟩ ⟨_, _, dd⟩
    rw [mul_inv_cancel_left, hI (δ⁻¹ * γ) hmem.1 hmem.2 (deg_cancel 0 dd), mul_one] at e1
    exact e1.symm
  obtain ⟨u, hu'⟩ := hu g hg ⟨_, _, hd⟩
  have rp : ∀ k : ℕ, r (g ^ k) = r g ^ k := fun k => by
    induction k with
    | zero => simpa using one
    | succ k ih =>
      rw [pow_succ, hm _ (H.pow_mem hg k) _ hg ⟨_, _, deg_pow hd k⟩ ⟨_, _, hd⟩, ih, pow_succ]
  refine ⟨_, Nat.factorial_pos (hS.toFinset.card + 1), ?_⟩
  have hc : ∀ M : Matrix (Fin n) (Fin n) (Qp p), Commute (r g ^ (hS.toFinset.card + 1).factorial) M := by
    intro M
    have hM : M ∈ Submodule.span (Qp p) {M | ∃ γ ∈ H, ∃ a b : ℕ, Deg γ a b ∧ r γ = M} := irr ▸ Submodule.mem_top
    induction hM using Submodule.span_induction with
    | zero => exact Commute.zero_right _
    | add _ _ _ _ h₁ h₂ => exact h₁.add_right h₂
    | smul c _ _ h => exact h.smul_right c
    | mem x hx =>
      obtain ⟨δ, hδ, a, b, dδ, rfl⟩ := hx
      rw [← hu', ← Units.val_pow_eq_pow_val]
      refine pow_comm_of_fin u (r δ) hS fun k => ?_
      have dk := deg_pow hd k
      have dc : Deg (g ^ k * δ * (g ^ k)⁻¹ * δ⁻¹) 0 0 := deg_cancel (f * k + a + b) (by
        have := SemistableCompatibility.WeilGroupFrobeniusDegree.deg_mul (SemistableCompatibility.WeilGroupFrobeniusDegree.deg_mul (SemistableCompatibility.WeilGroupFrobeniusDegree.deg_mul dk dδ) (SemistableCompatibility.WeilGroupFrobeniusDegree.deg_inv dk))
          (SemistableCompatibility.WeilGroupFrobeniusDegree.deg_inv dδ)
        simp only [zero_mul, zero_add, add_zero] at this ⊢
        convert this using 1 <;> omega)
      have mc : g ^ k * δ * (g ^ k)⁻¹ * δ⁻¹ ∈ H :=
        H.mul_mem (H.mul_mem (H.mul_mem (H.pow_mem hg k) hδ) (H.inv_mem (H.pow_mem hg k))) (H.inv_mem hδ)
      refine ⟨_, ⟨_, ⟨mc, dc⟩, rfl⟩, ?_⟩
      rw [Units.val_pow_eq_pow_val, hu', ← rp, ← hm _ mc _ hδ ⟨_, _, dc⟩ ⟨_, _, dδ⟩,
        ← hm _ (H.pow_mem hg k) _ hδ ⟨_, _, dk⟩ ⟨_, _, dδ⟩,
        ← hm _ (H.mul_mem mc hδ) _ (H.pow_mem hg k) ⟨_, _, SemistableCompatibility.WeilGroupFrobeniusDegree.deg_mul dc dδ⟩ ⟨_, _, dk⟩]
      congr 1
      group
  obtain ⟨c, e⟩ := Matrix.mem_range_scalar_of_commute_single (M := r g ^ (hS.toFinset.card + 1).factorial)
    fun i j _ => (hc _).symm
  exact ⟨c, e.symm⟩

theorem iso_roots [NeZero n] {A : Matrix (Fin n) (Fin n) (Qp p)} {m : ℕ} (m0 : 0 < m) {c : Qp p}
    (e : A ^ m = Matrix.scalar (Fin n) c) :
    ∃ r : ℝ, 0 ≤ r ∧ ‖A.det‖ = r ^ n ∧ ∀ s ≤ A.charpoly.roots, ‖s.prod‖ = r ^ s.card := by
  have ev : ∀ x ∈ A.charpoly.roots, x ^ m = c := fun x hx => by
    have h1 : x ∈ spectrum (Qp p) A :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots hx)
    have h2 := spectrum.pow_mem_pow A m h1
    rw [e, show Matrix.scalar (Fin n) c = algebraMap (Qp p) (Matrix (Fin n) (Fin n) (Qp p)) c from rfl,
      spectrum.scalar_eq] at h2
    exact h2
  have hr : ∀ x ∈ A.charpoly.roots, ‖x‖ = ‖c‖ ^ ((m : ℝ)⁻¹) := fun x hx => by
    rw [← ev x hx, norm_pow, Real.pow_rpow_inv_natCast (norm_nonneg _) m0.ne']
  have hprod : ∀ s ≤ A.charpoly.roots, ‖s.prod‖ = (‖c‖ ^ ((m : ℝ)⁻¹)) ^ s.card := fun s hs => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.prod_cons, norm_mul, hr a (Multiset.mem_of_le hs (Multiset.mem_cons_self a s)),
        ih ((Multiset.le_cons_self s a).trans hs), Multiset.card_cons, pow_succ']
  refine ⟨_, Real.rpow_nonneg (norm_nonneg _) _, ?_, hprod⟩
  rw [Matrix.det_eq_prod_roots_charpoly, hprod _ le_rfl, IsAlgClosed.card_roots_eq_natDegree, A.charpoly_natDegree_eq_dim,
    Fintype.card_fin]

def detT (V : LRep p n) : LRep p 1 := fun g => Matrix.GeneralLinearGroup.scalar _ (Matrix.GeneralLinearGroup.det (V g))

theorem detRep_val₂ (V : LRep p n) (g : Γ p) : (detT V g).val 0 0 = (V g).val.det := by
  simp [detT, Matrix.GeneralLinearGroup.scalar]

theorem crys_det {H : Subgroup (Γ p)} {V : LRep p n} (hc : Crys H V) : Crys H (detT V) := by
  refine ⟨⟨hc.1.1, fun a ha b hb => ?_, ?_⟩, ?_⟩
  · simp [detT, hc.1.2.1 a ha b hb, map_mul]
  · refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact ((continuous_id.matrix_det).comp_continuousOn hc.1.2.2).congr fun g _ => detRep_val₂ V g
  · obtain ⟨W, hW⟩ := hc.2
    refine ⟨Matrix.GeneralLinearGroup.scalar _ (Matrix.GeneralLinearGroup.det W), fun g hg => ?_⟩
    have := congrArg Matrix.det (hW g hg)
    unfold act at this ⊢
    have h1 : ((V g).val.map (algebraMap (Qp p) (TensorProduct ℤ_[p] (Qp p) (Bcris p)))).det =
        algebraMap _ _ (V g).val.det := (RingHom.map_det _ _).symm
    have h2 : (W.val.map (algClosureTensorMap (σB g))).det = algClosureTensorMap (σB g) W.val.det := (AlgHom.map_det _ _).symm
    rw [Matrix.det_mul, h1, h2] at this
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simpa [Matrix.mul_apply, detRep_val₂, Matrix.GeneralLinearGroup.scalar] using this

theorem ht_det {H : Subgroup (Γ p)} {V : LRep p n} (hc : Crys H V) {δ : Γ p} {a₀ : Fin n → ℤ}
    (h : HasHT H V δ (Finset.univ.val.map a₀)) : HasHT H (detT V) δ {∑ i, a₀ i} := by
  have hT := (crys_det hc).1
  obtain ⟨a, ea, U, A, hU, hb⟩ := PadicHodge.W.exists_hodgeTateBasis_of_card_eq hc.1.1 h (by simp)
  have zp : ∀ {x : ℂ_[p]}, x ≠ 0 → ∏ i, x ^ a i = x ^ ∑ i, a i := fun {x} hx => by
    classical
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ hx]
  have B : PadicHodge.W.HasWeightEigenbasis₂ (detT V) δ fun _ : Fin 1 => ∑ i, a i := by
    refine ⟨U, Matrix.GeneralLinearGroup.scalar _ (Matrix.GeneralLinearGroup.det A), hU, fun g hg => ?_⟩
    have := congrArg Matrix.det (hb g hg)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, zp (PadicHodge.G.cyclotomicCharacter_padicComplex_ne_zero g)] at this
    erw [← RingHom.map_det, ← RingHom.map_det] at this
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simpa [Matrix.mul_apply, detRep_val₂, Matrix.GeneralLinearGroup.scalar] using this
  have := B.has hT
  have e : ∑ i, a i = ∑ i, a₀ i := by
    rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum, ea]
  simpa [e] using this

theorem frobeniusMatrix_det {H : Subgroup (Γ p)} {V : LRep p n} {f : ℕ} {A : Matrix (Fin n) (Fin n) (Qp p)}
    (h : EichlerShimuraIwahori.HasFrobeniusMatrix H V f A) : EichlerShimuraIwahori.HasFrobeniusMatrix H (detT V) f (Matrix.scalar (Fin 1) A.det) :=
  (EichlerShimuraIwahori.laws_holds p).det _ H V (detT V) f A (fun g _ => detRep_val₂ V g) h

theorem flip (B : ArtinSoluble.L.Base p) : ∃ σ : Γ p, σ (B.j B.root) = -B.j B.root := by
  by_contra h
  push Not at h
  have sq : (B.j B.root) ^ 2 = -(B.d₀ : PadicAlgCl p) := by
    rw [← map_pow, B.root_sq, map_neg, map_natCast]
  have fx : ∀ σ : Γ p, σ (B.j B.root) = B.j B.root := fun σ => by
    refine (sq_eq_sq_iff_eq_or_eq_neg.1 ?_).resolve_right (h σ)
    rw [← map_pow, sq, map_neg, map_natCast]
  have : IsGalois ℚ_[p] (PadicAlgCl p) := IsGalois.mk
  obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed _).2 fx)
  have e : y * y = -(B.d₀ : ℚ_[p]) := by
    apply (algebraMap ℚ_[p] (PadicAlgCl p)).injective
    rw [map_neg, map_natCast, map_mul, hy, ← sq, pow_two]
  have n1 : ‖y‖ * ‖y‖ ≤ 1 := by
    rw [← norm_mul, e, norm_neg]; exact IsUltrametricDist.norm_natCast_le_one _ _
  have n2 : ‖y‖ ≤ 1 := by nlinarith [norm_nonneg y]
  let z : ℤ_[p] := ⟨y, n2⟩
  have ez : z * z = -(B.d₀ : ℤ_[p]) := Subtype.ext (by
    show ((z * z : ℤ_[p]) : ℚ_[p]) = ((-(B.d₀ : ℤ_[p]) : ℤ_[p]) : ℚ_[p])
    rw [PadicInt.coe_mul, PadicInt.coe_neg, PadicInt.coe_natCast]
    exact e)
  refine B.inert ⟨PadicInt.toZMod z, ?_⟩
  rw [← map_mul, ez, map_neg, map_natCast]

end ArtinAllFieldsProofs.WeilDeligneIsocliny
