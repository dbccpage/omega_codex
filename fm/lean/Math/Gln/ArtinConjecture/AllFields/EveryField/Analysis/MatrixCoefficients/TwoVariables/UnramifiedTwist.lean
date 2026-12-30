import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.TwoVariables.CosetParts
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.TwoVariables.Coefficients
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.TwoVariables.HahnBanach
noncomputable section
open scoped Polynomial Classical
namespace ArtinAllFields.EF.An.Diag
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter Topology
open ArtinSoluble.L.Loc (Curve Model Z2 IsCc)
open ArtinSoluble.C.Rec (Pole)
open scoped MC Vec.CoefficientExtension₂
open MC (𝕆)
open ArtinSoluble.L.Vec (cen)
open _root_.ArtinAllFields.Cx (integ)
open _root_.ArtinAllFields.Kron (IsDist)
open _root_.ArtinAllFields.Cx.Lc
open _root_.ArtinAllFields.EF.Op (meas adic IsCont)
variable {p N e : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (𝒯 : Torus K) (F : Model 𝔈 K)
  {R B : Type} [CommRing R] [IsCNL R] [PComplete p R] [Ring B]
  [HasQuad K] [Algebra (NormalClosureIntegers K)[X] B] {P : Par N} {ρ : GL (Fin N) K → B} (hρ : P.IsSub ρ) {U : OpenSubgroup 𝒯.G} (q : 𝒯.G ⧸ U.toSubgroup)
variable {𝒯 F}

def cut : Module.End (NormalClosureIntegers K)[X] (𝒯.G → Pole p (F.Idx N) → B) where
  toFun t c α := if ↑c = q then t c α else 0
  map_add' _ _ := by funext c α; simp [ite_add_ite]
  map_smul' _ _ := by funext c α; simp

theorem cut_apply (t : 𝒯.G → Pole p (F.Idx N) → B) (c α) : cut q t c α = if ↑c = q then t c α else 0 := rfl

include hρ

theorem eq_of_near {a b : B} (h : ∀ e : ℕ, (p : B) ^ e ∣ a - b) : a = b := sub_eq_zero.1 (hρ.complete.haus' _ fun e => SModEq.zero.2 ((mem_iff_dvd _).2 (h e)))

theorem mv_cut (t) (g h : GL (Fin N) K) (c β) : mv F (integersToAlgebraHom K B) 𝒯.S.π (cut q t) g h c β = if ↑c = q * 𝒯.S.π (g * h).det then mv F (integersToAlgebraHom K B) 𝒯.S.π t g h c β else 0 := by
  simp only [mv, cut_apply, map_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_iff_eq_mul]
  split_ifs
  exacts [rfl, eq_of_near hρ fun e => by simpa using (psum_spec (isPadicallyComplete_of_isAdicComplete hρ.complete) (x := fun _ : Pole p (F.Idx N) => 0) (by simp) e).exists]

theorem isTest_cut (le : ∀ g ∈ 𝒯.E.D, g ∈ U) {t} (T : IsTest F P ρ 𝒯.S t) : IsTest F P ρ 𝒯.S (cut q t) := by
  refine ⟨⟨fun c e => (T.null c e).mono fun α h => ?_, fun g i h j c β => ?_⟩, fun e => (T.cts e).elim fun V h => ⟨U ⊓ V, fun u m c α => ?_⟩⟩ <;> simp only [cut_apply]
  · split_ifs; exacts [h, dvd_zero _]
  · rw [mv_cut hρ, (QuotientGroup.eq_one_iff _).2 (le _ (𝒯.S.mem (g * h).det (Overconvergence.mem_cpt ((P.J K).mul_mem i j)).2)), mul_one]
    split_ifs; exacts [T.act g i h j c β, by simp]
  · rw [QuotientGroup.mk_mul_of_mem (s := U.toSubgroup) c m.1]; split_ifs; exacts [h u m.2 c α, by simp]

theorem vec_part (le : ∀ g ∈ 𝒯.E.D, g ∈ U) (ℓ) : vec 𝒯 F P ρ (ℓ ∘ₗ part _ 𝒯.E U q) = cut q (vec 𝒯 F P ρ ℓ) := funext₂ fun c α => eq_of_near hρ fun e => by
  obtain ⟨W, _, _, r, lin, ker⟩ : ∃ (W : Type) (_ : AddCommGroup W) (_ : Module (Z2 p) W) (r : B →+ W), (∀ a b, r (integersToAlgebraHom K B a * b) = a • r b) ∧ ∀ {a b}, r a = r b ↔ (p : B) ^ e ∣ a - b :=
    let _ := Module.compHom B (integersToAlgebraHom K B)
    ⟨_, _, inferInstance, (Ideal.span {(p : Z2 p)} ^ e • ⊤ : Submodule (Z2 p) B).mkQ.toAddMonoidHom, fun _ _ => rfl, (Submodule.Quotient.eq _).trans (mem_iff_dvd (Z2 p))⟩
  have nil (b) : p ^ e • r b = 0 := by rw [← map_nsmul, ← r.map_zero, ker]; simp
  have s := (step_heckeFunction hρ).isSchwartz_comp_of_step r nil
  replace s : IsSch (Vec.cpt K N) fun x => r (P.hk ρ 1 x) := ⟨s.1, s.2, Function.support_subset_iff'.2 fun x n => by rw [heckeFunction_eq_zero_of_not_mem_compact n, map_zero]⟩
  have v (ℓ) : r (vec 𝒯 F P ρ ℓ c α) = _ := (step_heckeFunction hρ).map_pint_eq_integ r nil (isPadicallyComplete_of_isAdicComplete hρ.complete) lin ((((EF.Op.isMeas F P.s N 𝒯.S _).dist α).const_mul _).map ℓ.toAddMonoidHom)
  obtain ⟨G, _, _, _, E, S, un⟩ := Vec.exists_isUniv K
  obtain ⟨κ, hκ, κπ⟩ := un.exists_hom 𝒯.S
  have k (V) (l : V ⊆ Vec.cpt K N) := EF.Op.meas_map F P.s S _ 𝒯.S hκ (.id (Z2 p)) κπ (fun _ => rfl) (fun _ m => κπ _ (l m).2) α
  rw [← ker, cut_apply, apply_ite r, v, v, map_zero]
  split_ifs with h
  · exact integ_congr s fun V t _ => congrArg ℓ (by rw [← k V t.3, part_map q le hκ un.D_eq, if_pos h])
  · exact integ_eq_zero s fun V t _ => (congrArg ℓ (by rw [← k V t.3, part_map q le hκ un.D_eq, if_neg h])).trans ℓ.map_zero

theorem form_twist [Algebra (Z2 p) R] [Algebra (NormalClosureIntegers K)[X] R] {η : 𝒯.G →* Rˣ} (hη) (unr : ∀ g ∈ 𝒯.E.D, η g = 1) {Z θ} (bd : HasBdry F P ρ 𝒯.S Z θ) :
    ∃ Z', HasBdry F P ρ 𝒯.S Z' (𝒯.E.twist η hη θ) ∧ ∀ H m a (c : Rˣ), (∀ g : GL (Fin N) K, H g ≠ 0 → η (𝒯.S.π g.det) = c) →
      Eig F P ρ 𝒯.S Z H m a → Eig F P ρ 𝒯.S Z' H m (c * a) := by
  let χ (e : ℕ) := (Ideal.Quotient.mk (maximalIdeal R ^ e)).toMonoidHom.comp ((Units.coeHom R).comp η)
  let U (e) : OpenSubgroup 𝒯.G := ⟨(χ e).ker, (AdicCont.of_sub_one_mem (PComplete.mem_maximalIdeal p R) hη e).elim fun V h =>
    Subgroup.isOpen_mono (H₁ := V) (fun g m => Ideal.Quotient.eq.2 (h g m)) V.isOpen⟩
  have le (e) : ∀ g ∈ 𝒯.E.D, g ∈ U e := fun g m => show χ e g = 1 by simp [χ, unr g m]
  have eq (e) (g h : 𝒯.G) : (g : _ ⧸ (U e).toSubgroup) = h ↔ (η g).1 - η h ∈ maximalIdeal R ^ e := QuotientGroup.eq_iff_div_mem.trans ((χ e).div_mem_ker_iff.trans Ideal.Quotient.eq)
  clear_value U
  let _ (e) := Fintype.ofFinite (_ ⧸ (U e).toSubgroup)
  obtain ⟨L, lim, -⟩ := exists_limit R (atTop : Filter ℕ)
  obtain ⟨Z', h⟩ : ∃ Z' : (𝒯.G → Pole p (F.Idx N) → B) →ₗ[(NormalClosureIntegers K)[X]] R, ∀ t, Z' t = L fun e => ∑ q : _ ⧸ (U e).toSubgroup, η q.out * Z (cut q t) :=
    ⟨L.restrictScalars _ ∘ₗ .pi fun e => ∑ q : _ ⧸ (U e).toSubgroup, (η q.out).1 • Z ∘ₗ cut q, fun t => congrArg L (funext fun e => by simp)⟩
  refine ⟨Z', fun ℓ ℓ₀ u v base => ((h (vec 𝒯 F P ρ ℓ₀)).trans (lim _ _ fun k => ?_)).symm, fun H m a c det eig t T => ?_⟩
  · obtain ⟨n, hn⟩ := (u k).1
    filter_upwards [eventually_ge_atTop n] with e l
    have key (q) : ℓ (part R 𝒯.E (U e) q θ) = Z (cut q (vec 𝒯 F P ρ ℓ₀)) := by
      rw [← vec_part hρ q (le e)]; exact bd _ _ (isCts_part q (le e) u) (isCts_part q (le e) v) fun x => by simp only [LinearMap.comp_apply, part_spec, base]
    have := hn _ (Ideal.pow_le_pow_right l (twist_sub 𝒯.E (U e) hη (fun u m => by simpa using (eq e u 1).1 ((QuotientGroup.eq_one_iff _).2 m)) θ))
    simp only [map_sub, map_sum, ℓ.map_smul, key, smul_eq_mul] at this
    exact sub_mem_comm_iff.1 this
  rw [h, h, ← sub_eq_zero, ← smul_eq_mul, ← smul_eq_mul _ (L _), ← L.map_smul, ← L.map_smul, ← map_sub]
  refine lim _ _ fun k => (eventually_ge_atTop k).mono fun e l => Ideal.pow_le_pow_right l ?_
  simp only [sub_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_mul_mul_comm c.1 a, fun q => (eig _ (isTest_cut hρ q (le e) T)).symm]
  by_cases! n : ∀ g, H g = 0
  · simp [show ∀ t, conv F (integersToAlgebraHom K B) 𝒯.S.π (P.J K) H t = 0 from fun t => funext₂ fun _ _ => by simp [conv, n]]
  obtain ⟨g, n⟩ := n
  rw [← Equiv.sum_comp (Equiv.mulRight (𝒯.S.π g.det : _ ⧸ (U e).toSubgroup)), ← Finset.sum_sub_distrib]
  refine sum_mem fun q _ => ?_
  have : conv F (integersToAlgebraHom K B) 𝒯.S.π (P.J K) H (cut q t) = cut (U := U e) (q * QuotientGroup.mk (𝒯.S.π g.det)) (conv F (integersToAlgebraHom K B) 𝒯.S.π (P.J K) H t) := funext₂ fun x β => by
    have (y : GL (Fin N) K) : H y * mv F (integersToAlgebraHom K B) 𝒯.S.π (cut q t) 1 y x β = if ↑x = q * 𝒯.S.π g.det then H y * mv F (integersToAlgebraHom K B) 𝒯.S.π t 1 y x β else 0 := by
      by_cases z : H y = 0
      · simp [z]
      rw [mv_cut hρ, one_mul, (eq e (𝒯.S.π y.det) (𝒯.S.π g.det)).2 (by simp [det y z, det g n]), mul_ite, mul_zero]
    simp only [conv, cut_apply, this]; split_ifs; exacts [rfl, finsum_zero]
  rw [this, mul_left_comm, Equiv.coe_mulRight, ← sub_mul, ← det g n, ← Units.val_mul, ← map_mul]
  exact Ideal.mul_mem_right _ _ ((eq ..).1 (by simp [mul_comm]))

end ArtinAllFields.EF.An.Diag
