import Gln.ArtinConjecture.AllFields.EveryField.Operators.ZetaCoefficients.AlgebraLift
import Gln.ArtinConjecture.AllFields.EveryField.Operators.ZetaCoefficients.NaturalHomotopy
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Zeta
noncomputable section
open scoped Classical
open Matrix Function
namespace ArtinAllFields.EF.Op
open Ch ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K A A' R R' W W' M : Type} [Field K] [NumberField K] [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A']
  [CommRing R] [CommRing R'] [AddCommGroup W] [Module R W] [AddCommGroup M] [Module R M] [AddCommGroup W'] [Module R' W'] {X : Side p K} {S T : Set (Pl K)}
  {χ : Kˣ →* A} {c c' : Ker N N K A} {la la' : (Af K)ˣ → A} {Ψ : OrdinaryCoefficientSystem N K R W}

theorem IsZeta.of_katz (h : X.IsStdZ S c la) : IsZeta X S 1 c la := by
  refine ⟨h.lev, h.nil, ⟨⟨h.ker.nil, fun s a => (h.ker.dist s a).mono (Set.subset_univ _), fun s U a t => h.ker.supp s U a t.univ, h.toZ'.ker.sym⟩, h.ker.deg,
    h.toZ'.ker.closed⟩, h.cls.smooth, h.toZ'.lambda_mul_principal, h.cls.unram⟩

namespace IsZeta
variable (h : IsZeta X S χ c la) (ℓ ℓ' : A →+ R)
include h

theorem mono (le : S ⊆ T) (fin : T.Finite) : IsZeta X T χ c la :=
  have z := h.toZ'.enlarge le fin
  ⟨z.lev, h.nil, ⟨⟨z.ker.nil, z.ker.dist, fun s U a t => h.ker.supp s U a ⟨t.1, t.2, fun _ m v k => t.3 m v (le k)⟩, z.ker.sym⟩, z.ker.deg, z.ker.closed⟩,
    z.lambda_isLocallyConstant, z.lambda_mul_principal, z.lambda_unramified⟩

theorem mul (k : IsClassFn S la') (t) : IsZeta X S χ c fun x => la' x * la (x * t) :=
  have z := h.toZ'.translate t
  ⟨h.lev, h.nil, h.ker, k.smooth.mul z.lambda_isLocallyConstant, fun x u => (congrArg₂ (· * ·) (k.princ x u) (z.lambda_mul_principal x u)).trans (mul_left_comm ..),
    fun x u m => congrArg₂ (· * ·) (k.unram x u m) (z.lambda_unramified x u m)⟩

theorem translate (t) : IsZeta X S χ c fun x => la (x * t) :=
  have z := h.toZ'.translate t
  ⟨h.lev, h.nil, h.ker, z.lambda_isLocallyConstant, z.lambda_mul_principal, z.lambda_unramified⟩

theorem map (φ : A →+* A') : IsZeta X S (φ.toMonoidHom.comp χ) (φ ∘ c ·) (φ ∘ la) :=
  have z := h.toZ'.map φ
  ⟨z.lev, z.nil, ⟨⟨z.ker.nil, z.ker.dist, fun s U a t d => (congrArg φ (h.ker.supp s U a t d)).trans φ.map_zero, z.ker.sym⟩, z.ker.deg, z.ker.closed⟩,
    z.lambda_isLocallyConstant, z.lambda_mul_principal, z.lambda_unramified⟩

theorem coeff_ringHom [Algebra ℤ_[p] R] (k : X.IsOrd S Ψ) (φ : A →+* R) : coeff X S c la φ.toAddMonoidHom Ψ = X.zeta S (φ ∘ c ·) (φ ∘ la) Ψ := by
  rw [Side.zeta, ← ZetaCoefficients.map_stdTest φ]
  exact Cx.Cv.desc_congr fun s _ m => (k.toPair'.mem m).elim fun _ m' => ZetaCoefficients.zetaCo_congr h.toZ' φ (h.toZ'.map φ) (ZetaCoefficients.tens_mem A k.toPair' m) m'
    (fun _ => contract φ.toAddMonoidHom) (.id _) Ψ.of s (by simp [TensorProduct.smul_tmul', ZetaCoefficients.map_wt h.toZ'])

theorem coeff_map (k : X.IsOrd S Ψ) (φ : A →+* A') (ℓ : A' →+ R) : coeff X S (φ ∘ c ·) (φ ∘ la) ℓ Ψ = coeff X S c la (ℓ.comp φ.toAddMonoidHom) Ψ :=
  (ZetaCoefficients.coeffGen_congr h.toZ' k.toPair' φ (h.map φ).toZ' (ZetaCoefficients.map_stdTest φ) (by simp)).symm

theorem isHom (k : X.IsOrd S Ψ) : IsHom 0 (coeff X S c la ℓ Ψ) := ZetaCoefficients.coeffGen_isHom h.toZ' k.toPair'

theorem finite (k : X.IsOrd S Ψ) (x : Ψ.Ch) : ∃ (n : ℕ) (a : Fin n → A) (y : Fin n → Ψ.Ch), ∀ ℓ : A →+ R, coeff X S c la ℓ Ψ x = ∑ i, ℓ (a i) • y i := by
  obtain ⟨ι, _, a, y, e⟩ := ZetaCoefficients.coeffGen_finite h.toZ' k.toPair' x
  exact ⟨_, _, _, fun ℓ => (e ℓ).trans ((Fintype.equivFin ι).symm.sum_comp _).symm⟩

theorem linear (k : X.IsOrd S Ψ) (r : R) : coeff X S c la (r • ℓ + ℓ') Ψ = r • coeff X S c la ℓ Ψ + coeff X S c la ℓ' Ψ := by
  ext x
  obtain ⟨n, a, y, e⟩ := h.finite k x
  simp [e, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

theorem coeff_smul_add (k : X.IsOrd S Ψ) (h' : IsTwFn S χ la') (a : A) :
    coeff X S c (a • la + la') ℓ Ψ = coeff X S c la (ℓ.comp (.mulLeft a)) Ψ + coeff X S c la' ℓ Ψ := by
  let φ : A →+* A × A := .prod (.id A) (.id A)
  have H : IsZeta X S (φ.toMonoidHom.comp χ) (φ ∘ c ·) fun x => (la x, la' x) := ⟨h.lev, (h.map φ).nil, (h.map φ).ker, h.cls.smooth.prodMk h'.smooth,
    fun x u => Prod.ext (h.cls.princ x u) (h'.princ x u), fun x u m => Prod.ext (h.cls.unram x u m) (h'.unram x u m)⟩
  have e {l} (t : IsTwFn S χ l) (ℓ : A →+ R) (ℓ' : A × A →+ R) (e : ∀ x b, ℓ (l x * b) = ℓ' (la x * b, la' x * b)) :
      coeff X S c l ℓ Ψ = coeff X S (φ ∘ c ·) (fun x => (la x, la' x)) ℓ' Ψ :=
    ZetaCoefficients.coeffGen_congr (toZ' ⟨h.lev, h.nil, h.ker, t⟩) k.toPair' φ H.toZ' (ZetaCoefficients.map_stdTest φ) e
  rw [e h.cls (ℓ.comp (.mulLeft a)) ((ℓ.comp (.mulLeft a)).comp (.fst _ _)) fun _ _ => rfl, e h' ℓ (ℓ.comp (.snd _ _)) fun _ _ => rfl,
    e (l := a • la + la') _ ℓ ((1 : R) • (ℓ.comp (.mulLeft a)).comp (.fst A A) + ℓ.comp (.snd A A)) (by simp [add_mul, mul_assoc]), H.linear _ _ k, one_smul]
  exact ⟨(h.cls.smooth.comp (a * ·)).add h'.smooth, fun x u => by simp [h.cls.princ, h'.princ]; ring, by simp +contextual [h.cls.unram, h'.unram]⟩

theorem natural {Ψ' : OrdinaryCoefficientSystem N K R M} (k : X.IsOrd S Ψ) (k' : X.IsOrd S Ψ') (le : T ⊆ S) {φ} (m : Ψ.IsMap Ψ' id id (locOp T φ)) :
    coeff X S c la ℓ Ψ' ∘ₗ Ψ.map _ id (locOp T φ) = Ψ.map _ id (locOp T φ) ∘ₗ coeff X S c la ℓ Ψ := by
  have E := ZetaCoefficients.ext p ℓ
  obtain ⟨Θ, L⟩ := ZetaCoefficients.exists_ordLift E k
  obtain ⟨Θ', L'⟩ := ZetaCoefficients.exists_ordLift E k'
  obtain ⟨m, o⟩ := L.lift.over_locOp L'.lift le m
  rw [L.coeff h subset_rfl, L'.coeff h subset_rfl]
  exact o.square E.l o ((h.map E.φ).toZ'.natural L.ord'.toPair' L'.ord'.toPair' le m m)

theorem change {Ψ' : OrdinaryCoefficientSystem N K R' W'} (k : X.IsOrd S Ψ) (k' : X.IsOrd S Ψ') {φ : R →+* R'} {w : W →ₛₗ[φ] W'} (m : IsChange w Ψ Ψ') (x) :
    coeff X S c la (φ.toAddMonoidHom.comp ℓ) Ψ' (Cx.change w Ψ _ x) = Cx.change w Ψ _ (coeff X S c la ℓ Ψ x) := by
  refine Sys.Ch.ind (fun s f a => ?_) (fun x y a b => by simp only [map_add, a, b]) x
  rw [m.of a, ZetaCoefficients.coeff_eq, ZetaCoefficients.coeff_eq, ZetaCoefficients.coeffGen_of h.toZ' k.toPair' a, ZetaCoefficients.coeffGen_of h.toZ' k'.toPair' (m.sub s f a)]
  refine ((ZetaCoefficients.map_coeffCo h.toZ' k.toPair' a ℓ (Cx.change w Ψ Ψ').toAddMonoidHom fun _ _ => m.of).trans ?_).symm
  exact ZetaCoefficients.zetaCo_congr h.toZ' id h.toZ' (ZetaCoefficients.tens_mem A k.toPair' a) (ZetaCoefficients.tens_mem A k'.toPair' (m.sub s f a)) (fun _ => w.toAddMonoidHom.comp (contract ℓ))
    (contract (φ.toAddMonoidHom.comp ℓ)) Ψ'.of s (by simp [TensorProduct.smul_tmul'])

theorem twist {Ψ' : OrdinaryCoefficientSystem N K R W} (k : X.IsOrd S Ψ) (k' : X.IsOrd S Ψ') {ξ : (Af K)ˣ →* R} (hξ : IsClassFn S ξ) (h' : IsClassFn S la')
    (e : ∀ x a, ℓ (la' x * a) = ξ x * ℓ a) (m : Ψ'.IsMap Ψ id id (X.twist ξ)) :
    coeff X S c (la * la') ℓ Ψ ∘ₗ Ψ'.map Ψ id (X.twist ξ) = Ψ'.map Ψ id (X.twist ξ) ∘ₗ coeff X S c la ℓ Ψ' := by
  have H : IsZeta X S χ c (la * la') := by rw [mul_comm, Pi.mul_def]; simpa only [mul_one] using h.mul h' 1
  have o t g (a : g ∈ Ψ'.sub t) : Ψ'.map Ψ id (X.twist ξ) (Ψ'.of t g) = Ψ.of t (X.twist ξ g) := by rw [m.map_of a, List.map_id]
  refine Sys.hom_ext fun s ne f a => ?_
  have a' := m.sub s ne f a
  rw [List.map_id] at a'
  rw [LinearMap.comp_apply, LinearMap.comp_apply, o s f a, ZetaCoefficients.coeff_eq, ZetaCoefficients.coeff_eq, ZetaCoefficients.coeffGen_of h.toZ' k'.toPair' a, ZetaCoefficients.coeffGen_of H.toZ' k.toPair' a']
  refine ((ZetaCoefficients.map_coeffCo h.toZ' k'.toPair' a ℓ (Ψ'.map Ψ id (X.twist ξ)).toAddMonoidHom o).trans ?_).symm
  refine ZetaCoefficients.zetaCo_congr h.toZ' id H.toZ' (ZetaCoefficients.tens_mem A k'.toPair' a) (ZetaCoefficients.tens_mem A k.toPair' a') (fun a => (smulAddHom R W (ξ (X.cls a))).comp (contract ℓ)) (contract ℓ) Ψ.of s
    fun a y x b => ?_
  simp only [Tr.wt, AddMonoidHom.comp_apply, smulAddHom_apply, TensorProduct.smul_tmul', ZetaCoefficients.contract_tmul, smul_eq_mul, mul_one, Side.twist, id, Pi.mul_apply]
  generalize X.cls a = u, X.cls x = v, X.orientationGenerator A a x = o, (stdTest (_ : Mat K N N) : A) = t
  rw [show b * (la (u / v) * la' (u / v) * o * t) = la' (u / v) * (b * (la (u / v) * o * t)) by generalize la _ = i, la' _ = j; ring, e, smul_smul, smul_smul,
    mul_right_comm (ξ _), ← ξ.map_mul, div_mul_cancel]

omit [NeZero N] in
theorem map_exact (e : (zetaSite N X S χ).IsExact (c - c')) (φ : A →+* A') : (zetaSite N X S (φ.toMonoidHom.comp χ)).IsExact ((φ ∘ c ·) - (φ ∘ c' ·)) := by
  obtain ⟨b, hb, e⟩ := e
  refine ⟨(φ ∘ b ·), ⟨by simp [hb.nil], fun s a => (hb.dist s a).map φ.toAddMonoidHom, fun s U a t d => by simp [hb.supp s U a t d], ?_⟩,
    fun s U a t => by simpa [ArtinSoluble.Z.K.map_cob] using congrArg φ (e s U a t)⟩
  rintro _ ⟨γ, rfl⟩ s U a t
  simpa [Tr.ringHom_map_ori_of_isNilpotent h.nil] using congrArg φ (hb.sym _ ⟨γ, rfl⟩ s U a t)

theorem congr_nat (h' : IsZeta X S χ c' la) (e : (zetaSite N X S χ).IsExact (c - c')) :
    NatHtpy (fun C : X.Coef N R S => coeff X S c la ℓ (C.sys (cong p K N))) fun _ => coeff X S c' la ℓ _ :=
  have E := ZetaCoefficients.ext p ℓ
  ZetaCoefficients.natHtpy E.l (ZetaCoefficients.zetaGen_congr_nat (h.map E.φ).toZ' (h'.map E.φ).toZ' (ZetaCoefficients.isExact h.lev (h.map_exact e E.φ))) fun C =>
    ⟨(ZetaCoefficients.ordLift_coef E C).coeff h subset_rfl, (ZetaCoefficients.ordLift_coef E C).coeff h' subset_rfl⟩

theorem congr (h' : IsZeta X S χ c' la) (e : (zetaSite N X S χ).IsExact (c - c')) (k : X.IsOrd S Ψ) : Htpy R 0 (coeff X S c la ℓ Ψ) (coeff X S c' la ℓ Ψ) := by
  have E := ZetaCoefficients.ext p ℓ
  obtain ⟨Θ, L⟩ := ZetaCoefficients.exists_ordLift E k
  rw [L.coeff h subset_rfl, L.coeff h' subset_rfl]
  exact L.lift.htpy E.l L.lift (ZetaCoefficients.zetaGen_congr (h.map E.φ).toZ' (h'.map E.φ).toZ' (ZetaCoefficients.isExact h.lev (h.map_exact e E.φ)) L.ord'.toPair')

theorem hecke_nat {v} (hv : v ∉ S) (i) :
    NatHtpy (fun C : X.Coef N R S => hecke v i (C.sys (cong p K N)) * coeff X S c la ℓ _) fun _ => coeff X S c la ℓ _ * hecke v i _ :=
  have E := ZetaCoefficients.ext p ℓ
  ZetaCoefficients.natHtpy E.l ((h.map E.φ).toZ'.hecke_uniform hv i).natHtpy fun C => (ZetaCoefficients.ordLift_coef E C).hecke h subset_rfl h.lev hv i

theorem hecke_comm (lev : IsLev p T) (le : T ⊆ S) (k : X.IsOrd T Ψ) {v} (hv : v ∉ T) (i) :
    Htpy R 0 ⇑(hecke v i Ψ * coeff X S c la ℓ Ψ) ⇑(coeff X S c la ℓ Ψ * hecke v i Ψ) := by
  have E := ZetaCoefficients.ext p ℓ
  obtain ⟨Θ, L⟩ := ZetaCoefficients.exists_ordLift E k
  rw [(L.hecke h le lev hv i).1, (L.hecke h le lev hv i).2]
  exact L.lift.htpy E.l L.lift ((h.map E.φ).toZ'.hecke_zeta lev le subset_rfl le L.ord'.toPair' hv i).1

private theorem euler_relation_eq_sand_sum_zeta_mul_hecke {E : ZetaCoefficients.Ext p ℓ} {Θ} (L : ZetaCoefficients.IsOrdLift X S Ψ E Θ) {v} (hv : v ∉ S) :
    coeff X (insert v S) c la ℓ Ψ = ZetaCoefficients.operatorCoefficient E.l Ψ Ψ (X.zeta (insert v S) (E.φ ∘ c ·) (E.φ ∘ la) Θ) ∧
    ∑ i ∈ Finset.range (N + 1), coeff X S c (fun x => la (x * unif v ^ i)) ℓ Ψ * hecke v i Ψ =
      ZetaCoefficients.operatorCoefficient E.l Ψ Ψ (∑ i ∈ Finset.range (N + 1), X.zeta S (E.φ ∘ c ·) (fun x => (E.φ ∘ la) (x * unif v ^ i)) Θ * hecke v i Θ) := by
  rw [map_sum]
  exact ⟨L.coeff (h.mono (S.subset_insert v) (h.lev.finite.insert v)) (S.subset_insert v),
    Finset.sum_congr rfl fun i _ => (L.hecke (h.translate _) subset_rfl h.lev hv i).2⟩

theorem euler_nat {v} (hv : v ∉ S) : NatHtpy (fun C : X.Coef N R S => coeff X (insert v S) c la ℓ (C.sys (cong p K N)))
    fun _ => ∑ i ∈ Finset.range (N + 1), coeff X S c (fun x => la (x * unif v ^ i)) ℓ _ * hecke v i _ :=
  have E := ZetaCoefficients.ext p ℓ
  ZetaCoefficients.natHtpy E.l ((h.map E.φ).toZ'.euler_uniform hv).natHtpy fun C => euler_relation_eq_sand_sum_zeta_mul_hecke h ℓ (ZetaCoefficients.ordLift_coef E C) hv

theorem euler (k : X.IsOrd S Ψ) {v} (hv : v ∉ S) :
    Htpy R 0 (coeff X (insert v S) c la ℓ Ψ) ⇑(∑ i ∈ Finset.range (N + 1), coeff X S c (fun x => la (x * unif v ^ i)) ℓ Ψ * hecke v i Ψ) := by
  have E := ZetaCoefficients.ext p ℓ
  obtain ⟨Θ, L⟩ := ZetaCoefficients.exists_ordLift E k
  rw [(euler_relation_eq_sand_sum_zeta_mul_hecke h ℓ L hv).1, (euler_relation_eq_sand_sum_zeta_mul_hecke h ℓ L hv).2]
  exact L.lift.htpy E.l L.lift ((h.map E.φ).toZ'.euler L.ord'.toPair' hv)

end ArtinAllFields.EF.Op.IsZeta
