import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.Basic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.InvariantDerivations
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.AuxiliarySets
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.EulerFactors
namespace ArtinSoluble.L.Fix
open Lines Polynomial
variable {p : ℕ} [Fact p.Prime] {B : Base p} {D D' : ArtinSoluble.R.Setting p} [B.Over D.K.toSubgroup] [B.Over D'.K.toSubgroup]
  {Λ Λ' R : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing Λ'] [CA.IsCNL Λ'] [PComplete p Λ'] [CommRing R]
  {f : ℕ} {Z : Set (Place p)} {γ : D.GK}

namespace Slope

def IsDer {A : Type} [CommRing A] (y : A →+* R) (δ : A →+ R) : Prop := ∀ a b, δ (a * b) = y a * δ b + y b * δ a

theorem algebra {A : Type} [CommRing A] {y : A →+* R} {δ ε : A →+ R} (hδ : IsDer y δ) (hε : IsDer y ε) {τ φ Θ Θ' e E s u v : A} {θ : R}
    (yτ : y τ = 1) (yφ : y φ = 1) (δτ : δ τ = 1) (δφ : δ φ = 0) (ετ : ε τ = 0) (εφ : ε φ = f) (y0 : y Θ = 0) (der : ε Θ ∣ y E * θ)
    (hA : Θ ∣ Θ' * e) (he : y e ∈ nonZeroDivisors R) (hd : E ∣ Θ) (hE : y E ∈ nonZeroDivisors R)
    (h : s * Θ' = u * (τ - 1) + v * (1 - φ)) : f * y v ∣ θ * y u := by
  obtain ⟨t, rfl⟩ := hd
  obtain ⟨Ψ, hΨ⟩ := hA
  have t0 : y t = 0 := hE.1 _ (map_mul y .. ▸ y0)
  have key {δ} (k : IsDer y δ) : y e * (y u * δ τ - y v * δ φ) = y (s * E * Ψ) * δ t := by
    have one : δ 1 = 0 := by simpa using k 1 1
    have : e * (u * (τ - 1) - v * (φ - 1)) = s * E * Ψ * t := by linear_combination s * hΨ - e * h
    simpa [k _ _, one, yτ, yφ, t0] using congrArg δ this
  rw [hε, t0, zero_mul, add_zero, dvd_cancel_left_mem_nonZeroDivisors hE] at der
  refine dvd_trans ⟨-δ t, (mul_cancel_left_mem_nonZeroDivisors he).1 ?_⟩ (mul_dvd_mul_right der _)
  have a := key hδ; have b := key hε
  rw [δτ, δφ] at a; rw [ετ, εφ] at b
  linear_combination ε t * a - δ t * b

variable {S T U : Lev D.K}

theorem exists_der (F : Cl D.K.toSubgroup T.S →ₜ* Multiplicative ℤ_[p]) (y : 𝔸 B Λ T →+* R) : ∃ δ, IsDer y δ ∧
    (∀ g (n : ℕ), F (toCl _ _ g) = .ofAdd (n : ℤ_[p]) → δ (univ B Λ T g) = n * y (univ B Λ T g)) ∧
    ∀ g P, δ (at' B T g P) = y (at' B T g (derivative P)) * δ (univ B Λ T g) := by
  obtain ⟨i⟩ := Der.zp Λ p
  obtain ⟨d, hd⟩ := (T.edge B).exists_derivation (i.toAddMonoidHom.toMultiplicative.comp (Torus.lift F).toMonoidHom)
  refine ⟨y.toAddMonoidHom.comp d.toAddMonoidHom, fun a b => ?_, fun g n e => ?_, fun g P => ?_⟩ <;> change y (d _) = _
  · rw [d.leibniz, smul_eq_mul, smul_eq_mul, y.map_add, y.map_mul, y.map_mul]; rfl
  · refine (congrArg y (hd (toTorus _ _ g))).trans ((y.map_mul _ _).trans (congrArg (· * _) ?_))
    change y (algebraMap Λ _ (i (F (toCl _ _ g)).toAdd)) = _
    rw [e, toAdd_ofAdd, map_natCast, map_natCast, map_natCast]
  · rw [at', d.map_aeval, smul_eq_mul, y.map_mul]; rfl

theorem lower_lower (h : S.S ⊆ T.S) (k : T.S ⊆ U.S) (y : 𝔸 B Λ U) : lower B h (lower B k y) = lower B (h.trans k) y := push_push ..
theorem lower_univ (h : S.S ⊆ T.S) (g) : lower B h (univ B Λ T g).1 = univ B Λ S g := push_univ ..
theorem lower_at (h : S.S ⊆ T.S) (g) (P : Λ[X]) : lower B h (at' B T g P) = at' B S g P := by rw [lower, push_at, map_id]

theorem lower_self (h : S.S ⊆ S.S) : lower B h = .id (𝔸 B Λ S) := by
  refine (Bdry.hom_ext ((S.edge B).𝕀 Λ) (fun _ m => Ideal.mem_map_of_mem (algebraMap (Iwasawa Λ _) _) m) fun a => ?_).symm
  rw [lower, push, Edge.map_algebraMap, show Torus.map (Cl.map (K := D.K.toSubgroup) (L := D.K.toSubgroup) le_rfl h) = .id _ from
    DFunLike.ext _ _ (toTorus_surjective.forall.2 (torus_map le_rfl h))]
  simp

theorem good_sub (hS : D.IsGoodModulus S.S) (hU : D.IsGoodModulus U.S) (h : S.S ⊆ T.S) (k : T.S ⊆ U.S) : D.IsGoodModulus T.S :=
  ⟨⟨T.level, hS.R_subset.trans h⟩, fun w m => hU.good w (k m), fun w m => hU.deep w (k m)⟩

theorem lower_dvd {Θ : ∀ T : Lev D.K, 𝔸 B Λ T} {H η} (hΘ : NormRel D Θ H η) (hS : D.IsGoodModulus S.S) {x : 𝔸 B Λ S →+* R} {Q}
    (hQ : IsPrimeSet D.K.toSubgroup Q) (dis : Disjoint Q S.S)
    (u : ∀ w ∈ Q, ∀ φ : D.GK, w.IsFrob D.K φ → ∀ P : Λ[X], P.coeff 0 = 1 → IsUnit (x (at' B S φ P))) :
    ∀ (T : Lev D.K) (h : S.S ⊆ T.S), T.S = S.S ∪ Q → D.IsGoodModulus T.S → x (lower B h (Θ T)) ∣ x (Θ S) := by
  refine System.prime_induction hQ (P := fun Q => ∀ (T : Lev D.K) (h : S.S ⊆ T.S), T.S = S.S ∪ Q → D.IsGoodModulus T.S → x (lower B h (Θ T)) ∣ x (Θ S))
    (fun T h e _ => ?_) fun Y _ hY w m n ih T h e hT => ?_
  · obtain rfl : T = S := by cases T; cases S; simpa using e
    rw [lower_self]; rfl
  obtain ⟨U, hU⟩ : ∃ U : Lev D.K, U.S = S.S ∪ Y := ⟨⟨_, S.level.union hY⟩, rfl⟩
  rw [← Set.union_assoc, ← hU] at e
  have a : S.S ⊆ U.S := hU ▸ Set.subset_union_left
  have b : U.S ⊆ T.S := e ▸ Set.subset_union_left
  have g := good_sub hS hT a b
  have nS := dis.notMem_of_mem_left m
  have np := mt (@S.level.pPlaces_subset w) nS
  have wT : w ∈ T.S := e ▸ .inr ⟨1, one_mem _, one_smul _ _⟩
  obtain ⟨φ, hφ⟩ := Place.exists_isFrob D.K w
  rw [← lower_lower a b, hΘ.lower_eq U T b g hT w (hU ▸ not_or.2 ⟨nS, n⟩) e ⟨φ, hφ.1⟩ hφ, RingHom.map_mul, RingHom.map_mul, lower_at]
  refine (u w m _ hφ _ ?_).mul_left_dvd.2 (ih U a hU g)
  simpa using hΘ.coeff_zero w (mt (@hS.R_subset w) nS) (hT.good w wT np) (hT.deep w wT np)

theorem cl_eq {S} (g : D.GK) : cl D.K.toSubgroup S g = toCl _ _ g := dif_pos g.2

theorem good_of_cl {g h : 𝔾 p} (hg : D.IsNontrivialInGamma g) (m : h ∈ D.K) (e : cl D.K.toSubgroup S.S h = cl D.K.toSubgroup S.S g) : D.IsNontrivialInGamma h :=
  ⟨m, by rw [← D.clToΓ_toCl S.level.pPlaces_subset, ← cl_eq, e.trans (cl_eq ⟨g, hg.1⟩), D.clToΓ_toCl]; exact hg.2⟩

theorem exists_aux (hS : D.IsGoodModulus S.S) {a} (wide : Wide D S a) (h : S.S ⊆ T.S) : ∃ Q, IsPrimeSet D.K.toSubgroup Q ∧ Disjoint Q T.S ∧
    Aux.Onto D.K.toSubgroup ℤ_[p] T.S Q ∧ ∀ w ∈ Q, (D.Good w ∧ w.IsDeep D.K) ∧ ∀ L ≤ D.K, ∀ φ : D.GK, w.IsFrob L.toSubgroup φ → a (toCl _ _ φ) ≠ 1 := by
  have rich : Aux.Rich D.K.toSubgroup {g | D.IsNontrivialInGamma g ∧ a (cl _ _ g) ≠ 1} := by
    refine (ArtinSoluble.R.Moduli.rich_isNontrivialInGamma D).trans (closure_mono (SetLike.coe_subset_coe.2 ((Subgroup.closure_le _).2 fun g hg => ?_)))
    by_cases e : a (cl _ _ g) = 1; swap
    · exact Subgroup.subset_closure ⟨⟨hg.1, e⟩, hg.2⟩
    obtain ⟨v, hv, t, ht, n⟩ := wide.ram
    obtain ⟨g, rfl⟩ : ∃ x : D.GK, ↑x = g := ⟨⟨g, hg.1.1⟩, rfl⟩
    have np : v ∉ pPlaces p := fun m => hv.2 (.inl m)
    have (k : ℕ) (k0 : k ≠ 0) : (g * t ^ k).1 ∈ Subgroup.closure ({g | D.IsNontrivialInGamma g ∧ a (cl _ _ g) ≠ 1} ∩ ↑(D.K.toSubgroup ⊓ epsKer p)) := by
      refine Subgroup.subset_closure ⟨⟨⟨(g * t ^ k).2, (?_ : D.toΓ (g * t ^ k) ≠ 1)⟩, ?_⟩, (g * t ^ k).2,
        (epsKer p).mul_mem hg.2.2 ((epsKer p).pow_mem ((hS.deep v hv.1 np).2 ⟨v.I_le_D ht, t.2⟩) k)⟩
      · rw [map_mul, map_pow, toTor_inertia np ht, one_pow, mul_one]; exact hg.1.2
      · rwa [cl_eq, map_mul, map_mul, ← cl_eq g, e, one_mul, map_pow, map_pow, Ne, pow_eq_one_iff_left k0]
    simpa [sq, mul_assoc] using mul_mem (mul_mem (this 1 one_ne_zero) (inv_mem (this 2 two_ne_zero))) (this 1 one_ne_zero)
  obtain ⟨Q, aux, deep, onto⟩ := Aux.exists_onto (by have := D.seven_le; omega) D.K_complex T.level rich
  refine ⟨Q, aux.primeSet, aux.disjoint.symm, onto, fun w m => ?_⟩
  obtain ⟨φ, hφ⟩ := Place.exists_isFrob D.K w
  obtain ⟨g, hg, -, e⟩ := aux.cl_frob m hφ
  refine ⟨⟨⟨(aux.isMoving m).not_mem_pPlaces, φ, hφ.mem_D, good_of_cl hg.1 hφ.1 (e _ h)⟩, deep w m⟩, fun L le ψ hψ => ?_⟩
  have k := cl_eq_one_of_mem_ramKer (I_le_ramKer _ (mt (@h w) (aux.disjoint.notMem_of_mem_right m)) (hφ.of_le hψ le))
  have n0 := Nat.div_pos (Nat.le_of_dvd (Place.resDeg_pos L w) (w.resDeg_dvd (K := D.K.toSubgroup) le)) (Place.resDeg_pos D.K w)
  generalize w.resDeg L.toSubgroup / _ = n at k n0
  have k := (cl_eq ((⟨φ, hφ.1⟩ ^ n)⁻¹ * ψ)).symm.trans k
  rw [map_mul, map_inv, inv_mul_eq_one] at k
  rw [← k, map_pow, map_pow, Ne, pow_eq_one_iff_left n0.ne', ← cl_eq]
  exact (e _ h).symm ▸ hg.2

theorem exists_levels (hS : D.IsGoodModulus S.S) {a} (wide : Wide D S a) {q : Marked p} (hq : q.IsDeep D.K) (n : q.w ∉ S.S) (good : D.Good q.w) :
    ∃ (Q : _) (U T : Lev D.K), IsPrimeSet D.K.toSubgroup Q ∧ Disjoint Q S.S ∧ U.S = S.S ∪ Q ∧ T.S = U.S ∪ q.w.prime D.K ∧ q.w ∉ U.S ∧ q.w ∈ T.S ∧
      D.IsGoodModulus T.S ∧ (∀ w ∈ Q, ∀ L ≤ D.K, ∀ φ : D.GK, w.IsFrob L.toSubgroup φ → a (toCl _ _ φ) ≠ 1) ∧
      (∃ F : Cl D.K.toSubgroup T.S →ₜ* Multiplicative ℤ_[p], F (cl _ _ q.τ) = .ofAdd 1 ∧ F (cl _ _ q.φ) = .ofAdd 0) ∧
      ∃ F : Cl D.K.toSubgroup U.S →ₜ* Multiplicative ℤ_[p], F (cl _ _ q.φ) = .ofAdd 1 := by
  have pr := Place.isPrimeSet_prime D.K.toSubgroup q.w
  have self : q.w ∈ q.w.prime D.K := ⟨1, one_mem _, one_smul _ _⟩
  obtain ⟨Q, hQ, dis, onto, k⟩ := exists_aux (T := ⟨_, S.level.union pr⟩) hS wide Set.subset_union_left
  have lev := (S.level.union hQ).union pr
  have all : ∀ w ∈ S.S ∪ Q ∪ q.w.prime D.K, w ∉ pPlaces p → D.Good w ∧ w.IsDeep D.K := by
    rintro w ((m | m) | ⟨g, m, rfl⟩) np
    exacts [⟨hS.good w m np, hS.deep w m np⟩, (k w m).1, ⟨(D.good_smul (D.K_le_F m)).2 good, hq.deep.smul m⟩]
  obtain ⟨F, hF⟩ := onto.free (fun _ : Unit => q) (fun _ => hq) (fun _ => .inr self) (fun _ _ _ _ _ => rfl) lev.stable (fun _ m => .inl (.inr m)) fun _ => .inr self
  obtain ⟨G, hG⟩ := onto.frob_basis (S := S.S ∪ Q) (fun _ : Unit => q.w) _ (fun _ => hq.isFrob) (fun _ => .inr self) (fun _ _ _ _ _ => rfl) Set.subset_union_right
  exact ⟨Q, ⟨_, S.level.union hQ⟩, ⟨_, lev⟩, hQ, dis.mono_right Set.subset_union_left, rfl, rfl, not_or.2 ⟨n, dis.notMem_of_mem_right (.inr self)⟩, .inr self,
    ⟨⟨lev, fun _ m => .inl (.inl (hS.R_subset m))⟩, fun w a b => (all w a b).1, fun w a b => (all w a b).2⟩, fun w m => (k w m).2,
    ⟨(Aux.mulHom (Pi.evalAddMonoidHom (fun _ : Unit ⊕ Unit => ℤ_[p]) (.inl ())) (continuous_apply _)).comp F,
      congrFun (hF ()).1 (.inl ()), congrFun (hF ()).2 (.inl ())⟩,
    (Aux.mulHom (Pi.evalAddMonoidHom (fun _ : Unit => ℤ_[p]) ()) (continuous_apply _)).comp G, congrFun (hG ()) ()⟩

theorem one_prime (C : Cyclic D D' f Z γ) {S} {q : Marked p} (hq : Like D.K (D.pR ∪ Z) S γ q) : q.w.prime D.K ⊆ q.w.prime D'.K := by
  rintro _ ⟨g, m, rfl⟩
  obtain ⟨π, one, k⟩ := C.char
  have : NeZero f := ⟨C.ne_zero⟩
  have e := (k (γ⁻¹ * ⟨q.φ, hq.deep.isFrob.1⟩)).2 ((ramKer_le_iff (L := D'.K.toSubgroup) C.primeSet.stable D'.K.isClosed).2 C.unr
    (ramKer_mono le_rfl Set.subset_union_right hq.frob))
  rw [map_mul, map_inv, inv_mul_eq_one, one] at e
  refine ⟨g * q.φ ^ (-(π ⟨g, m⟩).toAdd).val, (k (⟨g, m⟩ * ⟨q.φ, hq.deep.isFrob.1⟩ ^ _)).1 ?_, ?_⟩
  · rw [map_mul, map_pow, ← e]; exact Multiplicative.toAdd.injective (by simp)
  · rw [mul_smul]; exact congrArg _ (Place.mem_D.1 (pow_mem hq.deep.isFrob.mem_D _))

end Slope

open Slope in
theorem first_dvd [IsLocalRing R] (C : Cyclic D D' f Z γ) (b : Λ' →+* Λ) [IsLocalHom b]
    {Θ : ∀ T : Lev D.K, 𝔸 B Λ T} {H : Place p → Λ[X]} {η : D.GK →* Λˣ} (hΘ : NormRel D Θ H η)
    {Θ' : ∀ T : Lev D'.K, 𝔸 B Λ' T} {H' : Place p → Λ'[X]} (hΘ' : NormRel D' Θ' H' 1)
    {S : Lev D.K} (hS : D.IsGoodModulus S.S) {x : 𝔸 B Λ S →+* R} (hx : Generic D x)
    (hA : ∀ (T : Lev D.K) (h : S.S ⊆ T.S), D.IsGoodModulus T.S →
      ∃ e, Θ T ∣ down B T C.le b (Θ' _) * e ∧ x (lower B h e) ∈ nonZeroDivisors R)
    {E θ : R} (hE : E ∈ nonZeroDivisors R) (hθ : x (Θ S) = E * θ)
    (hd : ∀ (T : Lev D.K) (h : S.S ⊆ T.S), D.IsGoodModulus T.S → ∃ E', E' ∣ Θ T ∧ x (lower B h E') = E)
    (hγ : D.IsNontrivialInGamma γ) {q : Marked p} (hq : Like D.K (D.pR ∪ Z) S.S γ q) (hζ : x (univ B Λ S γ) ^ f = 1)
    (h0 : x (at' B S γ ((H q.w).comp (Polynomial.C (η (inK D.K q.φ) : Λ) * X))) = 0)
    (h1 : IsUnit (x (at' B S γ ((derivative (H q.w)).comp (Polynomial.C (η (inK D.K q.φ) : Λ) * X)))))
    {d : R} (h : IsFirst D' Θ' H' (x.comp (down B S C.le b)) (up f q) d) :
    f * x (down B S C.le b (Θ' _)) ∣ θ * d := by
  obtain ⟨a, wide, unit⟩ := hx
  have nS : q.w ∉ S.S := fun m => hq.notMem (.inr m)
  have fr := hq.deep.isFrob
  obtain ⟨Q, U, T, hQ, dis, eU, eT, nU, qT, hT, ne, ⟨F, Fτ, Fφ⟩, G, Gφ⟩ :=
    exists_levels hS wide hq.deep nS ⟨hq.deep.moving.not_mem_pPlaces, _, fr.mem_D, good_of_cl hγ fr.1 hq.cl⟩
  have SU : S.S ⊆ U.S := eU ▸ Set.subset_union_left
  have UT : U.S ⊆ T.S := eT ▸ Set.subset_union_left
  have ST := SU.trans UT
  have hU := good_sub hS hT SU UT
  have hT' := C.goodModulus hT
  obtain ⟨s, u, v, c, eq, hu, hv⟩ := h (T.up C.le) ST hT' qT fun w ⟨(m : w ∈ T.S), n⟩ φ hφ => by
    have wQ : w ∈ Q := (eU.le ((eT.le m).resolve_right fun k => n (.inr (one_prime C hq k)))).resolve_left fun k => n (.inl k)
    have np : w ∉ pPlaces p := fun k => n (.inl (S.level.pPlaces_subset k))
    rw [RingHom.comp_apply, down, push_at]
    refine unit _ (ne w wQ _ C.le _ hφ) _ ?_
    rw [coeff_map, hΘ'.coeff_zero w (fun k => n (.inl (hS.R_subset (C.R ▸ k)))) (hT'.good w m np) (hT'.deep w m np), b.map_one]
  have comm (z) : down B S C.le b (lower B (S := S.up C.le) (T := T.up C.le) ST z) = lower B ST (down B T C.le b z) :=
    (push_push ..).trans (push_push le_rfl ST (.id Λ) (U := T.up C.le) C.le subset_rfl b z).symm
  rw [RingHom.comp_apply, comm] at hu hv
  obtain ⟨τ, hτ⟩ : ∃ g : D.GK, ↑g = q.τ := ⟨⟨_, hq.deep.isTau.1.2⟩, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ g : D.GK, ↑g = q.φ := ⟨⟨_, fr.1⟩, rfl⟩
  have dn {g : 𝔾 p} (m : g ∈ D'.K.toSubgroup) (k : D.GK) (e : ↑k = g) : down B T C.le b (univ B Λ' (T.up C.le) (inK D'.K g)) = univ B Λ T k := by
    rw [down, push_univ]; subst e; simp only [inK, dif_pos m]
  have eq := congrArg (down B T C.le b) eq
  simp only [RingHom.map_mul, RingHom.map_add, RingHom.map_sub, RingHom.map_one] at eq
  rw [dn (C.inert hq).1.isTau.1.2 τ hτ, dn (C.inert hq).1.isFrob.1 (φ ^ f) (congrArg (· ^ f) hφ)] at eq
  have cτ := cl_eq_one_of_mem_ramKer (I_le_ramKer _ nU hq.deep.isTau.1)
  have cφ := hq.cl
  simp only [← hτ, ← hφ, cl_eq] at Fτ Fφ Gφ cτ cφ
  have same {S : Lev D.K} {g h} (e : toCl _ S.S g = toCl _ _ h) : univ B Λ S g = univ B Λ S h :=
    congrArg (fun z => (S.edge B).univ Λ (Torus.ofCl _ _ z)) e
  have xτ : x (univ B Λ S τ) = 1 := by
    rw [← lower_univ SU, same (cτ.trans (map_one _).symm), MonoidHom.map_one, Units.val_one, RingHom.map_one, x.map_one]
  have xφ : x (univ B Λ S (φ ^ f)) = 1 := by rwa [MonoidHom.map_pow, same cφ, Units.val_pow_eq_pow_val, x.map_pow]
  rw [show at' (Λ := Λ) B S γ = at' B S φ by rw [at', at', same cφ], show inK D.K q.φ = φ by rw [← hφ]; exact dif_pos φ.2] at h0 h1
  obtain ⟨δ, hδ, δu, -⟩ := exists_der F (x.comp (lower B ST))
  obtain ⟨ε, hε, εu, εP⟩ := exists_der G (x.comp (lower B SU))
  simp only [IsDer, RingHom.comp_apply, lower_univ, lower_at] at δu hε εu εP
  obtain ⟨ε', hε'⟩ : ∃ ε' : 𝔸 B Λ T →+ R, ∀ z, ε' z = ε (lower B UT z) := ⟨ε.comp (lower B UT).toAddMonoidHom, fun _ => rfl⟩
  obtain ⟨e, e1, e2⟩ := hA T ST hT
  obtain ⟨E', E1, rfl⟩ := hd T ST hT
  have nr := hΘ.lower_eq U T UT hU hT _ nU eT φ (hφ ▸ fr)
  have key := Slope.algebra (f := f) (ε := ε') (θ := θ) hδ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ e1 e2 E1 hE eq
  · rwa [RingHom.comp_apply, RingHom.comp_apply, hu, hv, mul_left_comm, mul_left_comm θ, c.isUnit.mul_left_dvd, c.isUnit.dvd_mul_left] at key
  · intro a b; simp only [hε', RingHom.comp_apply, RingHom.map_mul, hε, lower_lower]
  · rwa [RingHom.comp_apply, lower_univ]
  · rwa [RingHom.comp_apply, lower_univ]
  · rw [δu τ 1 (by simpa), xτ]; simp
  · rw [δu _ 0 (by simp [Fφ]), xφ]; simp
  · rw [hε', lower_univ, εu _ 0 (by simp [cτ]), xτ]; simp
  · rw [hε', lower_univ, εu _ f (by simp [Gφ, ← ofAdd_nsmul]), xφ, mul_one]
  · rw [RingHom.comp_apply, ← lower_lower SU UT, nr, RingHom.map_mul, x.map_mul, lower_at, h0, zero_mul]
  · rw [hε', nr, hε, lower_at, h0, zero_mul, zero_add, εP, εu _ 1 (by simpa), RingHom.comp_apply, ← hθ, Nat.cast_one, one_mul,
      derivative_comp, derivative_C_mul_X, map_mul, x.map_mul]
    exact ((((((η φ).isUnit.map Polynomial.C).map (at' B S φ)).map x).mul h1).mul ((Units.isUnit _).map x)).mul_right_dvd.2
      (lower_dvd hΘ hS hQ dis (fun w m φ k => unit _ (ne w m _ le_rfl φ k)) U SU eU hU)

end ArtinSoluble.L.Fix
