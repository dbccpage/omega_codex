import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.EquivariantMapsBound

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Module Function Polynomial ProPGrothendieck.AbsoluteGenusZero.N

section rank
variable {k H : Type*} [Field k] [CharZero k] [AddCommGroup H] [Module k H]

omit [CharZero k] in
theorem t4_comm (f D : End k H) (hf : Commute f D) (c : k[X]) : Commute f (aeval D c) := by
  induction c using Polynomial.induction_on' with
  | add a b h1 h2 => rw [map_add]; exact h1.add_right h2
  | monomial e a =>
    rw [aeval_monomial]
    exact Commute.mul_right (Algebra.commutes a f).symm (hf.pow_right e)

theorem t4_rank (n : ℕ) (hirr : Irreducible (cyclotomic n k)) (D : End k H)
    (hΦ : aeval D (cyclotomic n k) = 0) (Q : Fin 2 → End k H) (hQ : ∀ i, Injective (Q i))
    (ha : Q 0 * Q 1 = -(Q 1 * Q 0)) (hQD : ∀ i, Commute (Q i) D) (j : H) (hj : j ≠ 0)
    (S : Set H) (hjS : j ∈ S) (hD : ∀ x ∈ S, D x ∈ S) (hQS : ∀ i, ∀ x ∈ S, Q i x ∈ S) :
    ∃ f : Fin (2 * n.totient) → H, LinearIndependent k f ∧ ∀ i, f i ∈ S := by
  have : Fact (Irreducible (cyclotomic n k)) := ⟨hirr⟩
  let K := AdjoinRoot (cyclotomic n k)
  let ρ : K →ₐ[k] End k H := Ideal.Quotient.liftₐ (Ideal.span {cyclotomic n k}) (aeval D)
    fun a h => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 h
      rw [map_mul, hΦ, zero_mul]
  let _ : Module K H := Module.compHom H ρ.toRingHom
  have hs : ∀ (c : k[X]) (x : H), (AdjoinRoot.mk _ c : K) • x = aeval D c x := fun c x => rfl
  have : IsScalarTower k K H := ⟨fun a b x => by
    change ρ (a • b) x = a • ρ b x
    rw [map_smul]; rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, ∀ a : K, a • j ≠ Q κ j := by
    by_contra hn
    push Not at hn
    obtain ⟨a, h0⟩ := hn 0
    obtain ⟨c, h1⟩ := hn 1
    obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective a
    obtain ⟨c, rfl⟩ := AdjoinRoot.mk_surjective c
    rw [hs] at h0 h1
    have c0 : ∀ x, Q 0 (aeval D c x) = aeval D c (Q 0 x) := fun x =>
      LinearMap.congr_fun (t4_comm _ _ (hQD 0) c).eq x
    have c1 : ∀ x, Q 1 (aeval D a x) = aeval D a (Q 1 x) := fun x =>
      LinearMap.congr_fun (t4_comm _ _ (hQD 1) a).eq x
    have e1 : Q 0 (Q 1 j) = Q 1 (Q 0 j) := by
      rw [← h1, ← h0, c0, c1, ← h0, ← h1, ← End.mul_apply, ← End.mul_apply, ← map_mul, ← map_mul,
        mul_comm]
    have e2 : Q 0 (Q 1 j) = -(Q 1 (Q 0 j)) := LinearMap.congr_fun ha j
    have e3 : (2 : k) • Q 0 (Q 1 j) = 0 := by
      rw [two_smul]; nth_rewrite 1 [e2]; rw [e1]; simp
    have e4 : Q 0 (Q 1 j) = 0 := by simpa using e3
    exact hj ((map_eq_zero_iff _ (hQ 1)).1 ((map_eq_zero_iff _ (hQ 0)).1 e4))
  have hpair : LinearIndependent K ![j, Q κ j] := (LinearIndependent.pair_iff' hj).2 hκ
  let pb := AdjoinRoot.powerBasis hirr.ne_zero
  have hli := linearIndependent_smul (R := k) pb.basis.linearIndependent hpair
  have hdim : pb.dim = n.totient := by
    rw [AdjoinRoot.powerBasis_dim, natDegree_cyclotomic]
  let e : Fin (2 * n.totient) ≃ Fin pb.dim × Fin 2 :=
    (finCongr (by rw [hdim, mul_comm])).trans finProdFinEquiv.symm
  have hDp : ∀ (a : ℕ) x, x ∈ S → (D ^ a) x ∈ S := by
    intro a
    induction a with
    | zero => intro x hx; exact hx
    | succ a ih => intro x hx; rw [pow_succ', End.mul_apply]; exact hD _ (ih x hx)
  have hm : ∀ x : Fin 2, ![j, Q κ j] x ∈ S := by
    intro x; fin_cases x
    · exact hjS
    · exact hQS κ j hjS
  refine ⟨_, hli.comp e e.injective, fun i => ?_⟩
  have : pb.basis (e i).1 • ![j, Q κ j] (e i).2 = (D ^ ((e i).1 : ℕ)) (![j, Q κ j] (e i).2) := by
    rw [PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis_gen, ← AdjoinRoot.mk_X, ← map_pow, hs,
      aeval_X_pow]
  change pb.basis (e i).1 • ![j, Q κ j] (e i).2 ∈ S
  rw [this]
  exact hDp _ _ (hm _)
end rank

section
variable {p : ℕ} [Fact p.Prime] {G E : Type} [Group G] [AddCommGroup E] [Module ℚ_[p] E]
  (C : Cy p G E) {X : Type} [AddCommGroup X] [Module ℚ_[p] X] (g : G → End ℚ_[p] X)

theorem aeval_lcomp_apply (f : End ℚ_[p] X) (c : ℚ_[p][X]) (j : X →ₗ[ℚ_[p]] E) :
    aeval (LinearMap.lcomp ℚ_[p] E f : End ℚ_[p] (X →ₗ[ℚ_[p]] E)) c j = j ∘ₗ aeval f c := by
  have hp : ∀ n (j : X →ₗ[ℚ_[p]] E),
      ((LinearMap.lcomp ℚ_[p] E f : End ℚ_[p] (X →ₗ[ℚ_[p]] E)) ^ n) j = j ∘ₗ f ^ n := by
    intro n
    induction n with
    | zero => intro j; rfl
    | succ n ih => intro j; rw [pow_succ, End.mul_apply, ih, pow_succ']; rfl
  induction c using Polynomial.induction_on' with
  | add a b h1 h2 => simp [h1, h2, LinearMap.comp_add]
  | monomial e a =>
    simp only [aeval_monomial, ← Algebra.smul_def, LinearMap.smul_apply, hp, LinearMap.comp_smul]

theorem t4_quot [FiniteDimensional ℚ_[p] X] (hb : ∀ σ ∈ C.H, Bijective (g σ))
    (K : Submodule ℚ_[p] X) (hK : ∀ σ ∈ C.H, K ≤ K.comap (g σ))
    (P : Submodule ℚ_[p] (X →ₗ[ℚ_[p]] E)) (hP : P ≤ equivariantMapSubmodule C g) (h0 : ∀ j ∈ P, K ≤ LinearMap.ker j) :
    finrank ℚ_[p] P + 2 * finrank ℚ_[p] K ≤ 2 * finrank ℚ_[p] X := by
  classical
  have fW := (s1_bound C g hb).1
  have fP : FiniteDimensional ℚ_[p] P := Submodule.finiteDimensional_of_le hP
  let b := Module.finBasis ℚ_[p] P
  have := C.rb (X ⧸ K) (fun σ => if h : σ ∈ C.H then K.mapQ K (g σ) (hK σ h) else 0) _
    (fun i => K.liftQ (b i).1 (h0 _ (b i).2)) (fun σ hσ => by
      simp only [dif_pos hσ]
      have hs : Surjective (K.mapQ K (g σ) (hK σ hσ)) := by
        intro y
        obtain ⟨y, rfl⟩ := K.mkQ_surjective y
        obtain ⟨z, rfl⟩ := (hb σ hσ).2 y
        exact ⟨K.mkQ z, rfl⟩
      refine ⟨⟨LinearMap.injective_iff_surjective.2 hs, hs⟩, fun i => ?_⟩
      ext y
      exact LinearMap.congr_fun (hP (b i).2 σ hσ) y)
    (LinearIndependent.of_comp (LinearMap.lcomp ℚ_[p] E K.mkQ)
      (b.linearIndependent.map' P.subtype (Submodule.ker_subtype _)))
  have h2 := K.finrank_quotient_add_finrank
  omega

theorem t4_part {W : Type} [AddCommGroup W] [Module ℚ_[p] W] [FiniteDimensional ℚ_[p] W]
    (ρ : G → End ℚ_[p] W) (hb : ∀ σ ∈ C.H, Bijective (ρ σ)) (R : X →ₗ[ℚ_[p]] W) (hR : Injective R)
    (hc : ∀ σ ∈ C.H, R ∘ₗ g σ = ρ σ ∘ₗ R) (hF : 2 * finrank ℚ_[p] W ≤ finrank ℚ_[p] (equivariantMapSubmodule C ρ)) :
    FiniteDimensional ℚ_[p] X ∧ (∀ σ ∈ C.H, Bijective (g σ)) ∧
      (equivariantMapSubmodule C ρ).map (LinearMap.lcomp ℚ_[p] E R) = equivariantMapSubmodule C g ∧
      finrank ℚ_[p] (equivariantMapSubmodule C g) = 2 * finrank ℚ_[p] X := by
  have fX : FiniteDimensional ℚ_[p] X := FiniteDimensional.of_injective R hR
  have hbg : ∀ σ ∈ C.H, Bijective (g σ) := fun σ hσ => by
    have hi : Injective (g σ) := fun x y e => hR ((hb σ hσ).1 (by
      have h1 := LinearMap.congr_fun (hc σ hσ) x
      have h2 := LinearMap.congr_fun (hc σ hσ) y
      simp only [LinearMap.comp_apply] at h1 h2
      rw [← h1, ← h2, e]))
    exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  obtain ⟨fW, -⟩ := s1_bound C ρ hb
  obtain ⟨fg, hg⟩ := s1_bound C g hbg
  have hle : (equivariantMapSubmodule C ρ).map (LinearMap.lcomp ℚ_[p] E R) ≤ equivariantMapSubmodule C g := by
    rintro _ ⟨j, hj, rfl⟩ σ hσ
    change (j ∘ₗ R) ∘ₗ g σ = C.t σ ∘ₗ (j ∘ₗ R)
    rw [LinearMap.comp_assoc, hc σ hσ, ← LinearMap.comp_assoc, hj σ hσ, LinearMap.comp_assoc]
  let f := (LinearMap.lcomp ℚ_[p] E R).domRestrict (equivariantMapSubmodule C ρ)
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 : LinearMap.range f = (equivariantMapSubmodule C ρ).map (LinearMap.lcomp ℚ_[p] E R) :=
    LinearMap.range_domRestrict _ _
  have h3 := t4_quot C ρ hb (LinearMap.range R) (by
      rintro σ hσ _ ⟨x, rfl⟩
      exact ⟨g σ x, LinearMap.congr_fun (hc σ hσ) x⟩)
    ((LinearMap.ker f).map (equivariantMapSubmodule C ρ).subtype) (Submodule.map_subtype_le _ _) (by
      rintro _ ⟨j, hj, rfl⟩ _ ⟨x, rfl⟩
      exact LinearMap.congr_fun (LinearMap.mem_ker.1 hj) x)
  rw [Submodule.finrank_map_subtype_eq, LinearMap.finrank_range_of_inj hR] at h3
  rw [h2] at h1
  have h4 := Submodule.finrank_mono hle
  exact ⟨fX, hbg, Submodule.eq_of_le_of_finrank_le hle (by omega), by omega⟩
end
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
