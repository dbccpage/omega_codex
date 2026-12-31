import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Extension
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.FiniteSlope
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.LocalValuation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Polynomial TensorProduct
namespace ArtinAllFieldsProofs.RieszFinitePieces
open ArtinAllFields.EF ArtinAllFields.EF.An ArtinSoluble.L ArtinSoluble.L.Loc Filter

theorem fg_inf {R M : Type} [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M] {P : Submodule R M} (h : P.FG)
    (X : Submodule R M) : (P ⊓ X).FG := by
  have := isNoetherian_of_fg_of_noetherian P h
  rw [← Submodule.map_comap_subtype]
  exact (IsNoetherian.noetherian _).map _

theorem rk_free {O W : Type} [CommRing O] [AddCommGroup W] [Module O W] {κ : W →ₗ[O] W} {c m : ℕ} (v : Fin m → W)
    (h : ∀ f, ∃ g, κ f - c • g ∈ Submodule.span O (Set.range v)) (A : Type) [CommRing A] [Algebra O A]
    (fr : Module.Free A (A ⊗[O] W)) (a : A) : SmallSlope.HasRankLeModulo c m (a • κ.baseChange A) := by
  have key : ∀ x : A ⊗[O] W, ∃ (co : Fin m → A) (y : A ⊗[O] W), κ.baseChange A x = ∑ j, co j • ((1 : A) ⊗ₜ[O] v j) + c • y := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by simp⟩
    | tmul r f =>
      obtain ⟨g, hg⟩ := h f
      obtain ⟨s, hs⟩ := (Submodule.mem_span_range_iff_exists_fun O).1 hg
      have e : κ f = ∑ j, s j • v j + c • g := by rw [hs]; abel
      refine ⟨fun j => r * algebraMap O A (s j), r ⊗ₜ g, ?_⟩
      rw [LinearMap.baseChange_tmul, e, TensorProduct.tmul_add, TensorProduct.tmul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
        congr 1
        rw [smul_eq_mul, mul_one, Algebra.smul_def, mul_comm]
      · exact TensorProduct.tmul_smul _ _ _
    | add x y hx hy =>
      obtain ⟨co, a, ha⟩ := hx
      obtain ⟨co', b, hb⟩ := hy
      exact ⟨co + co', a + b, by rw [map_add, ha, hb]; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, smul_add]; abel⟩
  have := fr
  let B := Module.Free.chooseBasis A (A ⊗[O] W)
  choose co y hy using key
  refine SmallSlope.HasRankLeModulo.comp (κ := κ.baseChange A) ?_ .id (a • .id)
  refine ⟨B.constr A fun i => co (B i), Fintype.linearCombination A (fun j => (1 : A) ⊗ₜ[O] v j), B.constr A fun i => y (B i), B.ext fun i => ?_⟩
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, B.constr_basis, Fintype.linearCombination_apply, hy]

variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K : PField p} [FiniteDimensional ℚ_[p] K] {s : Bool} {𝒱 : Weight N}

def mkM (Q : Piece K s 𝒱) : Q.hi →ₗ[(NormalClosureIntegers K)[X]] Q.M := (Q.lo.comap Q.hi.subtype).mkQ

theorem piece_mk_surjective (Q : Piece K s 𝒱) (m : Q.M) : ∃ f, mkM Q f = m := Submodule.Quotient.mk_surjective _ m

theorem rho_mk (Q : Piece K s 𝒱) {x : GL (Fin N) K} (hx : x ∈ mon K N) (f : Q.hi) :
    Q.ρ x (mkM Q f) = mkM Q ⟨Crit.act s 𝒱 x f, Q.act_hi x hx f f.2⟩ := by
  simp only [Piece.ρ, hx, ↓reduceDIte]; rfl

variable [HasQuad K]

theorem isAct_rho (hp : 2 < p) (Q : Piece K s 𝒱) : IsAct (mon K N) fun x => Q.ρ x := by
  have h := Crit.isAct (s := s) (𝒱 := 𝒱) (K := K) (N := N) hp
  refine ⟨h.le, fun x a b => map_add _ a b, fun m => ?_, fun x hx y hy m => ?_⟩
  · obtain ⟨f, rfl⟩ := piece_mk_surjective Q m
    rw [rho_mk Q (one_mem _)]
    exact congrArg _ (Subtype.ext (h.one f.1))
  · obtain ⟨f, rfl⟩ := piece_mk_surjective Q m
    rw [rho_mk Q (mul_mem hx hy), rho_mk Q hx, rho_mk Q hy]
    exact congrArg _ (Subtype.ext (h.mul x hx y hy f.1))

theorem smooth_rho (hp : 2 < p) (Q : Piece K s 𝒱) (n : ℕ) :
    ∀ᶠ x in nhds (1 : GL (Fin N) K), ∀ f : Q.M, ∃ g, Q.ρ x f = f + p ^ n • g := by
  obtain ⟨c, sm⟩ := Crit.smooth K s 𝒱 hp
  obtain ⟨b, hb⟩ := Q.bdd
  filter_upwards [LocalMonoidModule.eventually_mem_iwahori (N := N) (L := K), basis_lev.mem (n + b + c)] with x hi hl f
  obtain ⟨f, rfl⟩ := piece_mk_surjective Q f
  obtain ⟨g, hg⟩ := sm (n + b) x hl f.1
  have m : p ^ b • g ∈ Q.hi := hb g (n + b) (by rw [eq_sub_of_add_eq' hg.symm]; exact sub_mem (Q.act_hi x (iwahori_le_monoid hi) _ f.2) f.2)
  refine ⟨mkM Q ⟨p ^ b • g, m⟩, ?_⟩
  rw [rho_mk Q (iwahori_le_monoid hi), ← map_nsmul, ← map_add]
  congr 1
  apply Subtype.ext
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower]
  rw [hg, smul_smul, ← pow_add]

theorem piece_mod (hp : 2 < p) (Q : Piece K s 𝒱) (k : ℤ) :
    ∀ᶠ g in nhds 1, ∀ {R : Type} [CommRing R] (j : NormalClosureIntegers K →+* R) w v, ∃ y, (LocalMonoidModule.of Q.ρ k j w).A g v = v + p • y := by
  have key (O : Type) [CommRing O] : ∃ (Q : Type) (_ : CommRing Q) (π : O →+* Q), IsNilpotent (p : Q) ∧
      ∀ {R : Type} [CommRing R] (j : O →+* R) {c}, π c = 1 → (p : R) ∣ j c - 1 :=
    ⟨_, inferInstance, Ideal.Quotient.mk (.span {(p : O)}), ⟨1, (pow_one _).trans (Ideal.Quotient.mk_singleton_self (p : O))⟩, fun j c h => by
      simpa using map_dvd j ((Ideal.Quotient.eq_zero_iff_dvd (p : O) (c - 1)).1 (by simp [h]))⟩
  obtain ⟨Q', _, π, nil, H⟩ := key (NormalClosureIntegers K)
  filter_upwards [LocalMonoidModule.near_eps (N := N) k π nil, smooth_rho hp Q 1] with g a m R _ j w
  let _ := (Polynomial.eval₂RingHom j w).toAlgebra
  exact (SmallSlope.mod_baseChange m (H j a) :)

theorem piece_compact (hp : 2 < p) (Q : Piece K s 𝒱) {z : Kˣ} (hz : ‖z.val‖ ≤ (p : ℝ)⁻¹) (e : ℕ) :
    ∃ P : Submodule (NormalClosureIntegers K)[X] Q.M, P.FG ∧ ∀ f, ∃ g, Q.ρ (dg N 1 z) f - p ^ e • g ∈ P := by
  obtain ⟨b, hb⟩ := Q.bdd
  obtain ⟨P, fg, hP⟩ := Crit.compact K s 𝒱 hp hz (e + b)
  have hm : dg N 1 z ∈ mon K N := stepDiagonal_mem_monoid (hz.trans (inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)))
  let X : Submodule (NormalClosureIntegers K)[X] (Crit K s 𝒱) := Q.hi ⊔ LinearMap.range ((p ^ (e + b) : ℕ) • LinearMap.id)
  obtain ⟨m, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (fg_inf fg X)
  have hvX : ∀ i, v i ∈ X := fun i => (show v i ∈ P ⊓ X from hv ▸ Submodule.subset_span ⟨i, rfl⟩).2
  choose h hh t ht hs using fun i => Submodule.mem_sup.1 (hvX i)
  choose u hu using ht
  simp only [LinearMap.smul_apply, LinearMap.id_apply] at hu
  refine ⟨Submodule.span _ (Set.range fun i => mkM Q ⟨h i, hh i⟩), Submodule.fg_span (Set.finite_range _), fun f => ?_⟩
  obtain ⟨f, rfl⟩ := piece_mk_surjective Q f
  obtain ⟨g, hg⟩ := hP f.1
  have hf : Crit.act s 𝒱 (dg N 1 z) f.1 ∈ Q.hi := Q.act_hi _ hm _ f.2
  have qX : Crit.act s 𝒱 (dg N 1 z) f.1 - p ^ (e + b) • g ∈ P ⊓ X :=
    ⟨hg, sub_mem (Submodule.mem_sup_left hf) (Submodule.mem_sup_right ⟨g, rfl⟩)⟩
  rw [← hv] at qX
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 qX
  simp only [← hs, ← hu, smul_add, Finset.sum_add_distrib, smul_comm (a _) (p ^ (e + b)), ← Finset.smul_sum] at ha
  set G := g + ∑ i, a i • u i
  have hG : Crit.act s 𝒱 (dg N 1 z) f.1 - ∑ i, a i • h i = p ^ (e + b) • G := by
    rw [smul_add, ← eq_sub_iff_add_eq.1 ha]; abel
  have mG : p ^ b • G ∈ Q.hi := hb G (e + b) (hG ▸ sub_mem hf (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hh i)))
  refine ⟨mkM Q ⟨p ^ b • G, mG⟩, ?_⟩
  have key : (⟨Crit.act s 𝒱 (dg N 1 z) f.1, hf⟩ : Q.hi) - p ^ e • ⟨p ^ b • G, mG⟩ = ∑ i, a i • (⟨h i, hh i⟩ : Q.hi) := by
    apply Subtype.ext
    simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, Submodule.coe_sum]
    rw [smul_smul, ← pow_add, ← hG, sub_sub_cancel]
  rw [rho_mk Q hm, ← map_nsmul, ← map_sub, key, map_sum]
  exact Submodule.sum_mem _ fun i _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem cpt_pieces (hp : 2 < p) {L : Type} [Field L] [NumberField L] (V : Places p L) {R : ℕ → Type} [∀ n, CommRing (R n)]
    {𝒱 : Weight N} (Q : ∀ u, Piece (V.𝒦 u) (V.s u) 𝒱) (k : V.ι → ℤ) (j : ∀ (i : Sh.StageIndex₂) u, NormalClosureIntegers (V.𝒦 u) →+* R i.1)
    (fr : ∀ (i : Sh.StageIndex₂) u, Module.Free (R i.1) (LocalMonoidModule.of (Q u).ρ (k u) (j i u) 0).M) :
    ∃ z, SmallSlope.Cpt (fun i u => LocalMonoidModule.of (Q u).ρ (k u) (j i u) 0) 1 z := by
  choose z h using fun u => exists_pow_lt_of_lt_one (show 0 < (p : ℝ)⁻¹ by have := (Fact.out : p.Prime).pos; positivity) (((V.unif u).lt _).2 le_rfl)
  refine ⟨z, fun b u => ?_⟩
  have hz : ‖(V.ϖ u ^ z u).val‖ ≤ (p : ℝ)⁻¹ := by rw [Units.val_pow_eq_pow_val, norm_pow]; exact (h u).le
  obtain ⟨P, fg, hP⟩ := piece_compact hp (Q u) hz b
  obtain ⟨m, v, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  refine ⟨m, fun i => ?_⟩
  let _ := (Polynomial.eval₂RingHom (j i u) (0 : R i.1)).toAlgebra
  exact (rk_free v hP (R i.1) (fr i u) _ :)

end ArtinAllFieldsProofs.RieszFinitePieces
