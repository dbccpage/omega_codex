import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionSix.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionOne.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionTwo.Part03
import Gln.AnabelianGeometry.Foundations.Curves.PatchedCorrespondence.Main

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf
open scoped Classical
def FewLogarithmsOnPart : Prop := ForallModelCharts fun l _ _ _ _ _ _ _ _ _ a ε k Λ M τ _ S X => (∃ n u u' N, IsRationalDualBasisFamily (n := n) M k τ a u u' N) → ∀ (V : Type) [AddCommGroup V] [Module ℚ_[l] V] [FiniteDimensional ℚ_[l] V] (m n : ℕ) (ι : Fin m → V →ₗ[ℚ_[l]] S.Z) (g : Au l → End ℚ_[l] V),
  finrank ℚ_[l] V = 2 * n → (∀ σ, IsIsometryFixingField k σ → algebraMap _ ℂ_[l] (g σ).det = chi σ ^ n ∧ ∀ i, ι i ∘ₗ g σ = S.V.g σ ∘ₗ ι i) → (∀ i v, (∃ c : ℕ, l ^ c • S.at (ι i v) 0 = 0) ∧ S.V.π (ι i v) = ((ε : ℤ) * l) ^ Λ.f • ι i v) →
  (∃ j : Fin (4 * n) → Fin m → InducedHomLattice X Λ.E, LinearIndependent ℚ_[l] fun q => ∑ i, (j q i).1 ∘ₗ ι i) → (∀ j : Fin (4 * n + 1) → Fin m → InducedHomLattice X Λ.E, ¬ LinearIndependent ℤ fun q => ∑ i, (j q i).1 ∘ₗ ι i) →
  ∀ z : Fin (n + 1) → Fin m → S.Z, (∀ q, (∀ i, S.V.π (z q i) = ((ε : ℤ) * l) ^ Λ.f • z q i) ∧ ∀ j : Fin m → InducedHomLattice X Λ.E, ∑ i, (j i).1 ∘ₗ ι i = 0 → ∑ i, (j i).1 (z q i) = 0) → ¬ LinearIndependent ℂ_[l] fun q i => S.C.co (lg0 S (z q i))
section
variable {C K R E Z : Type} [Field C] [Field K] [CharZero K] [CommRing R] [AddCommGroup E] [Module C E] [AddCommGroup Z] [Module C Z] (θ : R →+* K) {j : E →ₗ[C] Z}
theorem apply_mem_span_range_of_closure {I G : Type} [Fintype I] (f : G → Z →+ R) {J : I → E →ₗ[C] Z} (h : PadicSections.G.LocalCurveModels.IsInSaturation (AddSubgroup.closure (Set.range J)) j) (γ) : (fun e => θ (f γ (j e))) ∈ Submodule.span K (Set.range fun (x : I × G) e => θ (f x.2 (J x.1 e))) := by
  obtain ⟨N, N0, u⟩ := h
  obtain ⟨n, u⟩ := r_cl u
  refine (Submodule.smul_mem_iff _ (Int.cast_ne_zero.2 N0 : (N : K) ≠ 0)).1 (Set.mem_of_eq_of_mem (funext fun e => ?_) (sum_mem fun t (_ : t ∈ Finset.univ) => zsmul_mem (Submodule.subset_span (Set.mem_range_self (t, γ))) (n t)))
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply, Int.cast_smul_eq_zsmul] using congrArg (fun j => θ (f γ (j e))) u
theorem apply_eq_zero_of_two_term_combinations (f : Z →+ R) {q : Fin 2 → End C E} (hq : (∀ e, q 0 (q 1 e) = -q 1 (q 0 e)) ∧ ∃ μ : Fin 2 → ℤ, ∀ i, μ i ≠ 0 ∧ ∀ e, q i (q i e) = μ i • e) {L L' : E → K} {T : Submodule K (E → K)} (o : L ∉ T)
    (A : (∃ c d, ∀ e, θ (f (j e)) = c * L e + d * L' e) ∧ (fun e => θ (f (j e))) ∈ T) (A' : ∀ t, (∃ c d, ∀ e, θ (f ((j ∘ₗ q t) e)) = c * L e + d * L' e) ∧ (fun e => θ (f ((j ∘ₗ q t) e))) ∈ T) (e) : θ (f (j e)) = 0 := by
  have B : ∀ c : K, c • L ∈ T → c = 0 := fun c q => by_contra fun n => o ((T.smul_mem_iff n).1 q)
  obtain ⟨⟨c, d, u⟩, v⟩ := A
  obtain rfl | d0 := eq_or_ne d 0
  · rw [u, B c (by convert v using 1; ext e; simp [u])]; simp
  choose c' d' u' using fun t => (A' t).1
  obtain ⟨w, n, hn⟩ := hq
  refine r_ac (θ.toAddMonoidHom.comp (f.comp j.toAddMonoidHom)) (fun t => q t) n (fun t => d' t / d) Set.univ (fun t => ⟨(hn t).1, fun e _ => ⟨trivial, (hn t).2 e, (u' t e).trans (.trans ?_ (congrArg (_ * ·) (u e).symm))⟩⟩) w _ trivial
  have := B (d * c' t - d' t * c) (by convert sub_mem (T.smul_mem d (A' t).2) (T.smul_mem (d' t) v) using 1; ext e; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, u, u']; ring)
  field_simp
  linear_combination L e * this
end
section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {k : FinitePadicSubfield l} {Λ : Lw b a ε k} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {r : ℕ} {S : Sv Λ.P r} (X : ModelInDiscsAtInfinity M τ S.C)
set_option maxHeartbeats 1600000 in
theorem theta_log_mem_span_pushPull (nl : TorsionRankAndQuaternionAction) (up : PullbacksCommuteWithFrobenius) (p0 : P0) {I : Type} [Fintype I] {Φ : Fa Λ.E S I} (sp : LatticesFilledFormDefinite Φ Λ.Y X) (s : I) : (fun e => Λ.P.θ (Λ.E.V.lg (0, 0) e)) ∈ Submodule.span ℂ_[l] (Set.range fun (x : I × PolarIndex r) e => Λ.P.θ (S.V.lg x.2 (Φ.J' x.1 e))) := by_contra fun o => by
  obtain ⟨-, bl, t1, -, t3, -⟩ := sp
  obtain ⟨-, ⟨e₀, e0, e1⟩, n1⟩ := nl l Ω κ b a ε k Λ
  obtain ⟨i, hi⟩ : ∃ i, ∀ d : k.1, ∃ e, lg0 _ e = 0 ∧ Λ.E.V.lg (0, 0) (Λ.Y.I i e) ≠ Λ.P.al d * Λ.E.V.lg (0, 0) e := by
    by_contra! q
    have : ∀ i z, lg0 Λ.E.toSv z = 0 → lg0 Λ.E.toSv (Λ.Y.I i z) = 0 := fun i z t => let ⟨d, g⟩ := q i; r_e0 (by rw [g z t, map_mul]; exact mul_eq_zero_of_right _ ((r_th _ _).trans (by rw [t, map_zero]; rfl)))
    exact e0 (n1 _ e1 (fun i => this i _ e1) (this _ _ (this _ _ e1)))
  refine e0 (r_sep X nl up p0 bl (t1 s).1 (fun e => (t1 s).2.2 (by rw [e]; rfl)) e₀ fun j m γ => ?_)
  have A := fun j (m : j ∈ RationalPullbacks Λ.Y X) => And.intro (show ∃ c d : ℂ_[l], ∀ e, Λ.P.θ (S.V.lg γ (j e)) = c * Λ.P.θ (Λ.E.V.lg (0, 0) e) + d * Λ.P.θ (Λ.E.V.lg (0, 0) (Λ.Y.I i e)) by
    obtain ⟨c, h⟩ := p0 l Ω κ b a ε k Λ F M τ r S X _ bl (.inl ⟨j, m, γ, rfl⟩) i hi
    refine ⟨c 0, c 1, fun e => ?_⟩
    have := congrArg Λ.P.θ (h e)
    rwa [map_add Λ.P.θ, map_mul Λ.P.θ, map_mul Λ.P.θ, (Λ.P.cs _).1, (Λ.P.cs _).1, comp_apply] at this) (apply_mem_span_range_of_closure Λ.P.θ S.V.lg (t3 j m) γ)
  exact apply_eq_zero_of_two_term_combinations Λ.P.θ (j := j) (S.V.lg γ) (q := fun t => Λ.Y.I t) (r_q Λ) (L' := fun e => Λ.P.θ (Λ.E.V.lg (0, 0) (Λ.Y.I i e))) o (A j m) (fun t => A _ (comp_mem_rationalPullbacks X m t)) _
set_option maxHeartbeats 1600000 in
theorem exists_le_finrank_span_theta_log {V : Type} [AddCommGroup V] [Module ℚ_[l] V] [FiniteDimensional ℚ_[l] V] {n : ℕ} {g : Au l → End ℚ_[l] V} {j : Fin (4 * n) → V →ₗ[ℚ_[l]] Λ.E.toSv.Z} (d : finrank ℚ_[l] V = 2 * n) (h : ∀ σ, IsIsometryFixingField k σ → algebraMap _ ℂ_[l] (g σ).det = chi σ ^ n ∧ ∀ q v, j q (g σ v) = Λ.E.V.g σ (j q v))
    (li : LinearIndependent ℚ_[l] j) : ∃ J : Finset (Fin (4 * n)), n ≤ finrank ℂ_[l] (Submodule.span ℂ_[l] (Set.range fun (q : J) v => Λ.P.θ (Λ.E.V.lg (0, 0) (j q v)))) := by
  obtain ⟨h1, h2, h3, h4⟩ := legendre_parameter_rationality Λ.E
  obtain ⟨J, u, v⟩ := (hC3 l Λ.f k Λ.ρ Λ.R Λ.E.K V _ Λ.P Λ.E.D Λ.E.C Λ.E.V _ ε j h3 h1 h2 h4 (hG4 l Λ.f 0 k Λ.ρ Λ.R Ω κ Ω Λ.B Λ.P b a ε Λ.E Λ.Y).1 li).2
  have pe := (Λ.E.V.pe (0, 0)).1
  obtain ⟨x, y⟩ := hBd l Λ.f k Λ.ρ Λ.R V J Λ.P g (fun q : J => (Λ.E.V.lg (0, 0)).comp (j q).toAddMonoidHom) (fun σ o => bijective_of_det_eq_chi_pow n (g σ) σ (h σ o).1) (fun q x => ⟨(pe (j q x)).1, fun c => (congrArg (Λ.E.V.lg (0, 0)) (map_smul (j q) c x)).trans ((pe (j q x)).2.1 c), fun σ o => (congrArg (Λ.E.V.lg (0, 0)) ((h σ o).2 q x)).trans ((pe (j q x)).2.2 σ o)⟩) v
  rw [Fintype.card_coe, d] at x y
  rw [Fintype.card_fin] at u
  exact ⟨J, Nat.le_of_add_le_add_left ((by omega : n + n ≤ J.card).trans (y n (by omega) fun σ o => (h σ o).1).1)⟩
theorem exists_addSubgroup_picard_incidence : ∃ A : AddSubgroup ((ℕ → Pic Ω F) × S.Z), ∀ y z, (y, z) ∈ A ↔ X.PicardSequenceMapsTo y z :=
  ⟨{ carrier := {u | X.PicardSequenceMapsTo u.1 u.2}, add_mem' := fun x y n => let ⟨u, v⟩ := x n; let ⟨s, t⟩ := y n; ⟨add_mem u s, (congrArg₂ (· + ·) v t).trans (map_add X.io ..).symm⟩, zero_mem' := fun _ => ⟨zero_mem _, (map_zero X.io).symm⟩,
      neg_mem' := fun x n => let ⟨u, v⟩ := x n; ⟨neg_mem u, (congrArg (-·) v).trans (map_neg X.io _).symm⟩ }, fun _ _ => .rfl⟩
theorem cr_zsmul {φ : Pic Ω F →+ Pic Ω F} (h : IsCorrespondence₂ φ) (N : ℤ) : IsCorrespondence₂ (N • φ) := let ⟨n, L, u, v, w, p, q, c, h⟩ := h
  ⟨n, L, u, v, w, p, q, N • c, fun D D' D'' o => (congrArg (N • ·) (h D D' D'' o)).trans (by simp only [← QuotientAddGroup.mk_zsmul, Finset.smul_sum, Pi.smul_apply, smul_assoc])⟩
end
end ProPGrothendieck.ProPGrothendieckLemmas
