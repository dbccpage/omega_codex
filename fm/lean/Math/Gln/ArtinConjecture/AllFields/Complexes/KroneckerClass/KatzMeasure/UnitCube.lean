import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.KatzMeasure.ThetaComparison
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.KatzMeasure.Unfolding
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Affine.Monic.TorusCycle
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ThetaClass.KroneckerCycle
noncomputable section
namespace ArtinAllFields.Kron.KroneckerKatzMeasure
open Matrix NumberField Filter Topology ArtinSoluble.Z.K.Ad
open ArtinSoluble.Z.K (Af Pl idem cob box CMTypeData Witt psi schwartz coset gauss herm Induces)
local notation:10000 n "!" => Nat.factorial n
open ArtinSoluble.L.Op (IsThetaAdmissible IsForm frac)
open ArtinSoluble.L.Op.Ker (kr sqf isForm_squareForm herm_squareForm)
open ArtinSoluble.Z.K.Katz (bx pe padicEmb_eq_padicEmbHom padicEmbHom_algebraMap)
open ArtinSoluble.C.Zeta (UnitsAt hecke)
open ArtinSoluble.C.Zeta.MixedLevelCochains (Setup IsFund GlobalUnits)
open ArtinSoluble.C.Zeta.Flip (transform)
variable {E K J : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K] [Fintype J] [DecidableEq J]
  {p r : ℕ} [hp : Fact p.Prime] {X : CMTypeData E p} {χ : Eˣ →* Witt p} {V Mx : Set (Pl K)} (S : Setup X r V Mx) (β : Module.Basis J E K) {u : Fin r → Kˣ}

def rho : Kˣ →* GL J E := Units.map (Algebra.leftMulMatrix β).toMonoidHom

theorem rho_val (a) : (rho β a).val = Algebra.leftMulMatrix β a := rfl

theorem kuhn_inv {Γ M : Type} [CommGroup Γ] [AddCommGroup M] {b : List Γ → M} (nil : b [] = 0) (inv : ∀ g (s : List Γ), b (s.map (g * ·)) = b s) (u : Fin r → Γ) :
    kuhn (cob b) (∏ i ∈ ·, u i) = 0 := by
  cases r
  · simp [kuhn_point, cob, nil]
  · exact MonicAffineCocycles.tor_cob (G := Additive Γ) inv u

variable (q : IsQuad X χ)
include q

theorem σ_vecMul (i) (a : K) : (S.σ i ∘ β) ᵥ* (Algebra.leftMulMatrix β a).map (sg X) = S.σ i a • (S.σ i ∘ β) := funext fun j => by
  simpa [vecMul, dotProduct, Algebra.leftMulMatrix_eq_repr_mul] using σ_repr S β q i (a * β j)

open scoped ComplexOrder in
theorem isWeight {w} (dv : 2 * Units.torsionOrder E ∣ w + 1) : IsWeight ((rho β).comp (GlobalUnits K).subtype) X (fun g => sumOfSquaresForm S β g.1) (nm S β ^ w) χ := by
  have := β.index_nonempty
  refine ⟨fun g => ⟨posSemidef_sum _ fun i _ => (isForm_squareForm _ _).pos.smul (by positivity), fun z => ?_⟩, fun g g' z z' => ?_, fun g => ⟨(∏ i, S.σ i g.1) ^ w, ?_, ?_⟩⟩
  · obtain ⟨v, -, e⟩ := exists_eigen S β q
    simp only [hermitian_metric_eq_sum, ← e, mul_assoc, Complex.star_def, Complex.mul_conj']
    norm_cast
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity]
    simp [v.ext_elem_iff (x := z)]
  · simp only [hermitian_metric_eq_sum, MonoidHom.comp_apply, rho_val, dotProduct_mulVec, σ_vecMul S β q, smul_dotProduct]
    refine Fintype.sum_congr _ _ fun i => ?_
    have a := (map_ne_zero (S.σ i)).2 g.1.ne_zero
    have := (map_ne_zero (starRingEnd ℂ)).2 a
    simp only [Complex.ofReal_inv, Complex.ofReal_pow, ← Complex.mul_conj']
    simp; field_simp
  · have e (z) : (nm S β).eval z = ∏ i, z ⬝ᵥ S.σ i ∘ β.traceDual := by simp [nm, dotProduct]
    refine MvPolynomial.funext fun z => ?_
    rw [eval_subst, _root_.map_mul, MvPolynomial.eval_C, _root_.map_pow, _root_.map_pow, e, e, ← mul_pow, ← Finset.prod_mul_distrib]
    refine congrArg (· ^ w) (Fintype.prod_congr _ _ fun i => ?_)
    rw [← dotProduct_mulVec, ← vecMul_transpose, ← transpose_map, MonoidHom.comp_apply, rho_val, ← ArtinSoluble.C.Zeta.Flip.ThetaClass.dual_mul, σ_vecMul S _ q, dotProduct_smul]; rfl
  · rw [eps_eq q, finitePlace_mk_prime q.rank q.split, GeneralLinearGroup.val_det_apply, MonoidHom.comp_apply, rho_val, ← Algebra.norm_eq_matrix_det, (trace_norm S q _).2, Subgroup.subtype_apply]
    have e := congrArg X.ι (S.prod_pow g.2 dv)
    rw [_root_.map_pow, _root_.map_one] at e
    rw [(isOfFinOrder_iff_pow_eq_one.2 ⟨_, w.succ_pos, e⟩).norm_eq_one, Complex.ofReal_one, one_mul, _root_.map_pow, ← pow_succ', e]

theorem poly_norm₂ (x : K) (l) : poly X (nm S β) (pt X.conn (β.traceDual.equivFun x, l)) = om X ^ (r + 1) * ∏ i, X.ι (S.σ i x) := by
  have ex (t : Rat E J) (j) : pe X (sg X) (pt X.conn t j) = X.ι (sg X (t.1 j)) := by simpa [pe_idem_conn_eq_one q, padicEmbHom_algebraMap] using congrArg (pe X (sg X)) (pt_x X.conn t j)
  rw [poly, nm, MvPolynomial.eval₂_prod, ← Fin.prod_const, ← Finset.prod_mul_distrib]
  refine Fintype.prod_congr _ _ fun i => ?_
  rw [← σ_repr S β.traceDual q i x, dotProduct_comm]
  simp [ex, dotProduct, Finset.mul_sum, mul_assoc]

def cubeVertex (γ : Kˣ →* GL J E) (u : Fin r → Kˣ) (T : Finset (Fin (r + 1))) : LVx E J := (γ (∏ i, if i.succ ∈ T then u i else 1), if 0 ∈ T then ⊤ else ⊥)

theorem moment_unit_cube_eq_hecke (hV : ∀ v, v ∈ V ↔ v.under (𝓞 E) ∈ X.conn) (hu : IsFund u) {μ c} (h : IsKatz X μ) (hc : (lin J X.conn χ).IsCocycle (Fintype.card J) c)
    (sy : HasSymbol X.conn μ c) : ∃ C : ℂ_[p], (∃ a, C ^ 2 = χ a) ∧ ∀ w ≥ 2, 2 * Units.torsionOrder E ∣ w + 1 →
      ∀ U φ, IsTest (punct X.conn) U → (∀ g ∈ GlobalUnits K, act X.conn (rho β g) '' U = U) → Reads X β U φ → IsInv φ →
        moment₂ X (nm S β ^ w) U (kuhn c (cubeVertex (rho β) u)) = C * Units.torsionOrder K * X.ι (hecke V S.σ φ (w + 1)) / om X ^ (r + 1) := by
  have := β.index_nonempty
  have card : r + 1 = Fintype.card J := by simpa [Module.finrank_eq_card_basis β, Φ_eq q.rank] using S.card
  obtain ⟨o, e, hm⟩ : ∃ (o : Fin (r + 1) ≃ J) (e : ℤˣ), IsPow X.conn μ fun U => (e : ℤ) * cube o c U := by rw [card]; exact ⟨_, sy⟩
  obtain ⟨C, sq, H⟩ := theta_cube S β q hV hu o
  have ee : ((e : ℤ) : ℂ_[p]) ^ 2 = 1 := by obtain rfl | rfl := Int.units_eq_one_or e <;> simp
  refine ⟨(e : ℤ) * (-1) ^ r * X.ι C, ⟨.mk0 _ (Algebra.discr_not_zero_of_basis E β), ?_⟩, fun w w2 dv U φ t inv rd hφ => ?_⟩
  · rw [eps_eq q, Units.val_mk0, ← sq, mul_pow, mul_pow, ee, pow_right_comm]; simp
  obtain ⟨b, nil, hb, k⟩ := edge_theta o q (isWeight S β q dv) h (card ▸ hc) hm t fun g => inv g g.2
  obtain ⟨v, hv⟩ : ∃ v : Fin r → GlobalUnits K, ∀ i, v i = u i := ⟨fun i => ⟨_, hu.un i⟩, fun _ => rfl⟩
  have e1 : kuhn c (cubeVertex (rho β) u) = kuhn (edge c [] ((rho β).comp (GlobalUnits K).subtype)) (∏ i ∈ ·, v i) := funext fun U => by
    rw [kuhn_apply, kuhn_apply]
    refine (kuhn_succ _ (cut ⊥) id _ (fun T => ?_) fun T => ?_).trans (kuhn_map _ _ _).symm <;> simp [cubeVertex, cut, hv]
  have e2 := congrArg (X.ι · / om X ^ (r + 1)) (H w w2 dv U φ t.univ rd hφ)
  have e3 := Fintype.sum_eq_zero _ fun π : Equiv.Perm (Fin r) => smul_eq_zero_of_right (π.sign : ℤ) (k fun i => ∏ j ∈ {j | (π.symm j).1 < i.1}, v j)
  have e4 := kuhn_inv nil hb v
  simp only [smul_add, Finset.sum_add_distrib, ← mul_smul_comm, ← Finset.mul_sum] at e3
  simp only [map_sum, _root_.map_mul, _root_.map_intCast, _root_.map_natCast, Finset.sum_div, mul_div_assoc, ArtinSoluble.C.Zeta.kuhn, Pi.zero_apply, zero_add, pow_ite,
    zpow_one, zpow_zero, ← Finset.prod_filter] at e2
  rw [e1, map_kuhn]
  simp only [kuhn, zsmul_eq_mul, eis, ← card, SubmonoidClass.coe_finset_prod, hv] at e3 e4 ⊢
  rw [e2, e4] at e3
  generalize Finset.sum (ι := Equiv.Perm (Fin r)) (M := ℂ_[p]) _ _ = z at e3 ⊢
  linear_combination (e : ℤ) * e3 - z * ee

end ArtinAllFields.Kron.KroneckerKatzMeasure
