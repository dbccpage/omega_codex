import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Boundary.UniversalUnitCharacter
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Boundary.PolarPartComparison
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K]

namespace BlockBoundary
open scoped Classical
variable (F : Frame K) {Φ : weil K} (hΦ : IsFrob Φ)

include hΦ in
theorem sum_exponent {e : ℤ} {v : Kˣ} (hv : ‖(v : K)‖ = 1) (h : primeUnit₂ = v * recip Φ ^ e) (t) (n : ℕ) :
    ∑ σ ∈ cmType K t, (deg (F.pt σ) + (2 * n : ℕ)) / deg Φ.1 = e * n + ∑ σ ∈ cmType K t, deg (F.pt σ) / deg Φ.1 := by
  have ef : Module.finrank ℚ_[p] K = e * deg Φ.1 := by
    have k := norm_recip (Φ ^ e)
    rw [map_zpow, ← one_mul ‖_‖, ← hv, ← norm_mul, ← Units.val_mul, ← h, primeUnit₂, Units.val_mk0, Pow.norm_p p K, ← zpow_natCast, inv_zpow'] at k
    simpa using (zpow_right_strictMono₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).injective k
  have succ : ∀ a : ℤ, (a + 1) / deg Φ.1 = a / deg Φ.1 + if deg Φ.1 ∣ a + 1 then 1 else 0 := fun a => by
    have f0 := hΦ.1
    have lo := Int.ediv_mul_le (a + 1) f0.ne'; have hi := Int.lt_ediv_add_one_mul_self (a + 1) f0
    rw [← sub_eq_iff_eq_add, eq_comm, Int.ediv_eq_iff_of_pos f0]
    split_ifs with d
    · have := Int.ediv_mul_cancel d; constructor <;> linarith
    · have := lo.lt_of_ne fun e => d (Dvd.intro_left _ e); constructor <;> linarith
  have par : ∀ σ, side σ = decide (2 ∣ deg (F.pt σ)) := fun σ => by
    rw [side_eq (F.gal_pt σ)]; obtain ⟨k, h | h⟩ := (deg (F.pt σ)).even_or_odd' <;> simp [h, Int.bodd_two]
  have cnt : ∀ d, ∑ σ, (if deg Φ.1 ∣ deg (F.pt σ) + d then 1 else 0) = e := fun d => by
    rw [← mul_right_cancel₀ hΦ.1.ne' ((hΦ.card (-d)).trans ef), Finset.sum_boole]
    refine congrArg _ (Nat.subtype_card _ fun σ => (Finset.mem_filter_univ σ).trans ⟨fun ⟨k, h⟩ => ?_, fun ⟨w, a, b⟩ => ?_⟩).symm
    · exact ⟨F.pt σ * (Φ ^ (-k)).1, by simp; linarith, fun x => (congrArg (gal (F.pt σ)) ((Φ ^ (-k)).2 x)).trans (F.gal_pt σ x)⟩
    · simpa [a, add_comm] using hΦ.2 ⟨w⁻¹ * F.pt σ, fun x => (gal w).symm_apply_eq.2 ((F.gal_pt σ x).trans (b x).symm)⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ n, mul_add_one e, add_right_comm, ← ih, ← cnt ((2 * n : ℕ) + 1 + t.toNat)]
    simp only [cmType, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have ev := fun a => dvd_trans (c := a) (even_deg Φ).two_dvd
    have a := ev (deg (F.pt σ) + 2 * n + 1); have b := ev (deg (F.pt σ) + 2 * n + 1 + 1)
    rw [show deg (F.pt σ) + (2 * (n + 1) : ℕ) = deg (F.pt σ) + 2 * n + 1 + 1 by omega, succ, succ, par]
    by_cases d : 2 ∣ deg (F.pt σ)
    · have := mt a (by omega); cases t <;> simp [d, ← add_assoc, this]
    · have := mt b (by omega); cases t <;> simp [d, ← add_assoc, this]

theorem exists_matrix (hp : p ≠ 2) {R : Type} [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
    {χ : Kˣ →ₜ* Rˣ} {t} (n : Near 2 χ) (ps : ∀ σ ∈ cmType K t, Pos χ σ) {y : Emb p K → H χ} (sp : .span R (y '' cmType K t) = pos (ofChar χ) 0 t) :
    ∃ A : Matrix (cmType K t) (cmType K t) R, IsUnit A.det ∧ ∀ σ, ∑ τ, A σ τ • y τ.1 = F.exp χ σ.1 := by
  have : ∀ σ : cmType K t, ∃ a : cmType K t → R, ∑ τ, a τ • y τ.1 = F.exp χ σ.1 := fun ⟨σ, h⟩ =>
    (Fintype.mem_span_image_iff_exists_fun R).1 (sp.ge (by obtain rfl := (Finset.mem_filter.1 h).2; exact F.exp_mem_pos hp (ps σ h)))
  choose A hA using this
  refine ⟨.of A, by_contra fun h => ?_, hA⟩
  obtain ⟨C, _, _, _, _, f, lin, b, z⟩ := exists_point p (Ideal.span_singleton_ne_top h)
  have k := (lin.isHom (AddMonoidHomClass.continuous_of_bound f 1 (by simpa))).spec χ
  obtain ⟨v, ne, z⟩ := Matrix.exists_vecMul_eq_zero_iff.2 ((f.map_det _).symm.trans (z (Ideal.mem_span_singleton_self _)))
  refine ne (funext fun σ => (Fintype.linearIndependent_iff (ι := cmType K t)).1 ((F.exp_independent hp (δ := push f k.hom.cont χ) (I := cmType K t) ⟨σ, σ.2⟩
    fun σ h => (ps σ h).imp fun w h => ⟨h.1, by rw [k.wt_eq lin, h.2, map_natCast]⟩).2 fun m _ => ((n.map k.hom.cont fun u _ => k.eq u).avoids m).1) v ?_ σ)
  simp only [← fun σ : cmType K t => F.map_exp hp k lin (ps σ σ.2), ← hA, map_sum, map_smulₛₗ, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun τ _ => by rw [← Finset.sum_smul]; exact smul_eq_zero_of_left (congrFun z τ) _

def Base.h (S : Base Φ) (m : Emb p K → H S.δ) (A : Fam K) (σ : Emb p K) : H A.δ :=
  (A.δ (recip Φ ^ (deg (F.pt σ) / deg Φ.1))).val • Classical.epsilon (S.IsTransport₂ A (m σ))

variable (S : Base Φ) (m : Emb p K → H S.δ) {A B : Fam K}
include hΦ

theorem Base.map_h {f} (k : Spec f A.δ B.δ) (n : Near S.c A.δ) (σ) : k.map (S.h F m A σ) = S.h F m B σ := by
  obtain _ | _ := subsingleton_or_nontrivial B.R; · exact (Module.subsingleton B.R _).elim ..
  have := f.domain_nontrivial
  have u := S.existsUnique_is (A := B) hΦ (n.map k.hom.cont fun u _ => k.eq u) (m σ)
  rw [h, h, map_smulₛₗ, k.eq]
  exact congrArg _ (u.unique (IsTransport₂.map (Classical.epsilon_spec (S.existsUnique_is hΦ n _).exists) k) (Classical.epsilon_spec u.exists))

theorem Base.h_eq [Nontrivial A.R] {s f χ} (ct : HasCentre₂ A s) (n : Near S.c A.δ) (r : Red Φ χ A.δ) (l : Spec f S.δ χ) {E : H χ ≃ₗ[A.R] H A.δ}
    (hE : ∀ x y, Same Φ s x y ↔ E x = y) : S.h F m A = fun σ => A.δ (recip Φ) ^ (deg (F.pt σ) / deg Φ.1) • E (l.map (m σ)) := funext fun σ => by
  rw [(hE _ _).1 (Classical.epsilon_spec (S.existsUnique_is hΦ n (m σ)).exists (.refl _) l ct r), Spec.map_id, ← map_zpow]; rfl

end BlockBoundary

open BlockBoundary Submodule Classical in
theorem nonempty_bd₀ (hp : p ≠ 2) (F : Frame K) : Nonempty (Bd₀ F) := by
  obtain ⟨Φ, hΦ⟩ := exists_isFrob K
  obtain ⟨S⟩ := nonempty_base hp hΦ
  obtain ⟨c, le, m, hm⟩ := S.exists_basis hp hΦ F
  have half : ∀ {A : BlockBoundary.Fam K} [Nontrivial A.R] {s}, HasCentre₂ A s → Near c A.δ → ∀ t,
      LinearIndepOn A.R (S.h F m A) (cmType K t) ∧ span A.R (S.h F m A '' cmType K t) = pos (ofChar A.δ) s t := fun ct n t => by
    obtain ⟨χ, f, r, l⟩ := S.exists_spec hΦ (n.mono le)
    obtain ⟨E, hE, ps⟩ := S.same hΦ ct (n.mono le) r
    obtain ⟨li, sp⟩ := hm (r.centre ct) (r.near n) l t
    dsimp only at li sp
    rw [S.h_eq F hΦ m ct (n.mono le) r l hE, ← ps, ← sp, map_span, Set.image_image]
    exact ⟨(LinearIndependent.map' li E.toLinearMap E.ker).units_smul _, by
      simp only [Set.image_eq_iUnion, span_iUnion, span_singleton_group_smul_eq]; rfl⟩
  refine ⟨{ c, h δ := S.h F m (.mk δ), map_h := fun {_ _ _ _ _ _ _ _ _ δ η} k n => S.map_h (A := .mk δ) (B := .mk η) F hΦ m k (n.mono le),
            basis := ?_, span_h := fun U => ?_, span_far := ?_, exp_eq := ?_ }⟩
  · intro R _ _ _ δ n
    suffices h : LinearIndependent R (M := H δ) (S.h F m (.mk δ)) ∧ ⊤ ≤ span R (M := H δ) (.range (S.h F m (.mk δ))) from ⟨.mk h.1 h.2, Module.Basis.coe_mk ..⟩
    obtain _ | _ := subsingleton_or_nontrivial R
    · have := Module.subsingleton R (H δ); exact ⟨linearIndependent_of_subsingleton, (Subsingleton.elim ..).le⟩
    obtain ⟨B, e, g⟩ := exists_good (A := .mk δ) (Nat.ne_zero_of_lt (S.two.trans le)) n
    have := e.g.domain_nontrivial
    have k := half g.at g.strict.near
    have cp := (S.cut g.at (g.strict.near.mono le)).isCompl
    rw [← (k _).2, ← (k _).2] at cp
    have un : (cmType K true ∪ cmType K false : Set (Emb p K)) = .univ := by ext; simp [cmType]
    have li := (k _).1.union (k _).1 cp.disjoint; have sp := cp.sup_eq_top
    rw [un, linearIndepOn_univ_iff, Fintype.linearIndependent_iff] at li
    rw [← span_union, ← Set.image_union, un, Set.image_univ] at sp
    refine ⟨Fintype.linearIndependent_iff.2 fun a z σ => (map_eq_zero_iff e.f (Function.LeftInverse.injective e.left)).1 (li (e.f <| a ·)
      (by simpa [S.map_h F hΦ m e.spec (n.mono le)] using congrArg e.spec.map z) σ), fun x _ => ?_⟩
    obtain ⟨a, h⟩ := (mem_span_range_iff_exists_fun _).1 (eq_top_iff'.1 sp (e.spec.map x))
    exact (mem_span_range_iff_exists_fun R).2 ⟨(e.g <| a ·), by
      simpa [S.map_h F hΦ m e.inv (g.strict.near.mono le), e.inv.map_map e.spec (.refl _) e.left] using congrArg e.inv.map h⟩
  · refine (near_and_at_centre_of_tip hp U c).imp fun c' h R _ _ _ δ T u => ?_
    obtain _ | _ := subsingleton_or_nontrivial R
    · have := Module.subsingleton R (H δ); exact ⟨⟨isUnit_of_subsingleton _, (Set.toFinite _).isBounded⟩, fun _ => Subsingleton.elim ..⟩
    obtain ⟨n, ct⟩ := h (.mk δ) T u
    exact ⟨n, fun t => (half ct n t).2⟩
  · intro R _ _ _ δ n near lev
    obtain _ | _ := subsingleton_or_nontrivial R
    · have := Module.subsingleton R (H δ); have := fun J => Module.subsingleton R (Ann p R J)
      exact ⟨fun _ => ⟨Function.injective_of_subsingleton _, (Subsingleton.elim ..).le⟩, fun _ => Subsingleton.elim ..⟩
    have ct := at_of_level (A := .mk δ) hp lev
    exact ⟨fun j => by simpa using S.cut ct (near.mono le) (2 * n + j), fun t => (half ct near t).2.trans (pos_far ..)⟩
  intro R _ _ _ _ _ χ n t near lev ps
  have := NormOneClass.nontrivial (G := R)
  have ct := at_of_level (A := .mk χ) hp lev
  obtain ⟨χ₀, f₀, r, l⟩ := S.exists_spec (A := .mk χ) hΦ (near.mono le)
  dsimp only at χ₀ f₀ r
  obtain ⟨A, ⟨μ, hμ⟩, hA⟩ := exists_matrix F hp (χ := χ₀) (r.near (A := .mk χ) (near.mono (S.two.trans le))) (fun σ h => r.pos (ps σ h))
    ((hm (r.centre ct) (r.near (A := .mk χ) near) l t).2.trans (pos_far ..))
  obtain ⟨e, v, hv, ep⟩ := BlockBoundary.exists_split hΦ primeUnit₂
  refine ⟨μ * χ (v ^ n)⁻¹, fun {T} _ _ _ _ _ f δ cf lin eq => ?_⟩
  have := NormOneClass.nontrivial (G := T)
  have near := (near.map (η := δ) cf fun u h => eq u (Pow.norm_of_sub_one h)).mono le
  have ct := ct.map (B := .mk δ) (f := f) (SemilinearMapClass.bound_of_continuous (⟨f, lin⟩ : R →ₐ[PadicAlgCl p] T) cf)
    (by simp only [StrictBoundaryNorm.tOf_eq, map_sub, map_one, eq _ (Pow.norm_of_sub_one StrictBoundaryNorm.gen_lt)])
  have r' : Red Φ (push f cf χ₀) δ := r.map (A := .mk χ) (B := .mk δ) cf eq
  have k := (lin.isHom cf).spec χ₀
  obtain ⟨E, hE, -⟩ := S.same hΦ ct near r'
  let D (i : Emb p K → ℤ) : Matrix (cmType K t) (cmType K t) T := .diagonal fun σ => (δ (recip Φ) ^ i σ).val
  have det : ∀ i : Emb p K → ℤ, ∏ σ ∈ cmType K t, (δ (recip Φ) ^ i σ).val = (δ (recip Φ) ^ ∑ σ ∈ cmType K t, i σ).val := fun i => by
    rw [← Units.coe_prod]
    exact congrArg _ (map_prod (zpowersHom _ (δ (recip Φ))) (fun σ => .ofAdd (i σ)) _).symm
  have det : ∀ i j, (D i * f.mapMatrix A * D j).det =
      (δ (recip Φ) ^ ∑ σ ∈ cmType K t, i σ).val * f A.det * (δ (recip Φ) ^ ∑ σ ∈ cmType K t, j σ).val := fun i j => by
    simp only [Matrix.det_mul, D, Matrix.det_diagonal, ← det, f.map_det, ← Finset.prod_coe_sort (cmType K t)]
  refine ⟨D (fun σ => (deg (F.pt σ) + (2 * n : ℕ)) / deg Φ.1) * f.mapMatrix A * D fun σ => -(deg (F.pt σ) / deg Φ.1), ?_, fun σ => ?_⟩
  · refine .trans ?_ ((det (fun σ => (deg (F.pt σ) + (2 * n : ℕ)) / deg Φ.1) fun σ => -(deg (F.pt σ) / deg Φ.1)).trans ?_); congr!
    rw [sum_exponent F hΦ hv ep, Finset.sum_neg_distrib, mul_right_comm, ← Units.val_mul,
      ← zpow_add, add_neg_cancel_right, Units.val_mul, map_mul, eq _ (by rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
        norm_inv, norm_pow, hv, one_pow, inv_one]), hμ, mul_comm, mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 2; simp [ep, mul_pow, zpow_mul]
  rw [S.h_eq F hΦ m ct near r' (k.comp l) hE, ← (hE _ _).1 (same_exp hp F hΦ r'.eq r'.one (σ := σ) ((r.pos (ps σ σ.2)).imp fun w h => ⟨h.1, by
    rw [← wt_congr ((LocalCharacterWeights.eventually_norm p K).mono r'.eq), k.wt_eq lin, h.2, map_natCast]⟩) (2 * n)), ← F.map_exp hp k lin (r.pos (ps σ σ.2)), ← hA]
  simp [D, Finset.smul_sum, Units.smul_def, smul_smul, k.map_map l (k.comp l) fun _ => rfl]

end ArtinSoluble.L.Blk
