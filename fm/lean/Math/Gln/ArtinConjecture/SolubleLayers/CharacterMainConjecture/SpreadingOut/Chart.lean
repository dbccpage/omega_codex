import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SpreadingOut.Annihilators
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Points
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Levels.WeightZeroHomomorphisms
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Local.LocalGroups
noncomputable section
namespace ArtinSoluble.C.Mix.SpreadingBranches
open Iwasawa System Lines Filter Topology PointsOnArcs IsUltrametricDist
open PadicHodge (Qp Γ)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K : LimitField p} {T : Set (Place p)} {W σ 𝕂 : Type} [CommRing W]
  [Algebra W (𝕌 p)] [Fintype σ] [NormedField 𝕂] [NormedAlgebra (Qp p) 𝕂]

theorem hasSum_any (f : MvPowerSeries σ W →ₐ[W] 𝕌 p) (le : ∀ x, ‖f x‖ ≤ 1) (lt : ∀ i, ‖f (.X i)‖ < 1) (a : MvPowerSeries σ W) :
    HasSum (fun m => f (.monomial m (a.coeff m))) (f a) := Metric.tendsto_nhds.2 fun ε ε0 => by
  classical
  choose N hN using fun i => exists_pow_lt_of_lt_one ε0 (lt i)
  have : ∀ (s : Finset σ) (a : MvPowerSeries σ W), (∀ m : σ →₀ ℕ, (∀ i ∈ s, m i < N i) → a.coeff m = 0) → ‖f a‖ < ε := fun s => by
    induction s using Finset.induction with
    | empty => intro a h; simpa [show a = 0 from MvPowerSeries.ext (by simpa using h)]
    | insert i s _ ih =>
      intro a h
      obtain ⟨b, e⟩ : ∃ b : MvPowerSeries σ W, ∀ m, b.coeff m = if m i < N i then a.coeff m else 0 := ⟨fun m => if m i < N i then a.coeff m else 0, fun _ => rfl⟩
      obtain ⟨c, k⟩ : MvPowerSeries.X i ^ N i ∣ a - b := MvPowerSeries.X_pow_dvd_iff.2 fun m l => by simp [e, l]
      rw [← sub_add_cancel a b, k, map_add, map_mul]
      exact (norm_add_le_max _ _).trans_lt (max_lt ((norm_mul_le_of_le le_rfl (le c)).trans_lt (by simpa using hN i))
        (ih b fun m l => (e m).trans (ite_eq_right_iff.2 fun k => h m (by simpa [k] using l))))
  refine (eventually_ge_atTop (Finset.Iic (Finsupp.equivFunOnFinite.symm N))).mono fun s l => ?_
  rw [dist_eq_norm, ← map_sum, ← map_sub]
  refine this .univ _ fun m k => ?_
  simp [MvPowerSeries.coeff_monomial, show m ∈ s from l (Finset.mem_Iic.2 fun i => (k i (by simp)).le)]

scoped instance : NormedAlgebra (Qp p) (𝕌 p) where
  toAlgebra := emb.toAlgebra
  norm_smul_le a x := ((norm_mul (emb a) x).trans (by rw [norm_emb])).le

scoped instance (priority := high) : Algebra ℤ_[p] (𝕌 p) := (emb.comp (algebraMap ℤ_[p] (Qp p))).toAlgebra

scoped instance : CA.IsCNL ℤ_[p] := {}

scoped instance : Coef p ℤ_[p] where
  le a := ((norm_emb _).trans (norm_algebraMap' (Qp p) (a : ℚ_[p]))).trans_le a.2
  dvr := inferInstance
  faithful := (faithfulSMul_iff_algebraMap_injective _ _).2 (padic_injective _)
  lt a h := ((norm_emb _).trans (norm_algebraMap' (Qp p) (a : ℚ_[p]))).trans_lt (PadicInt.mem_nonunits.1 h)
  zp _ := rfl

theorem near {ι : Type} (χ : P.Chars p ι) (x) : ‖(χ x).1 - 1‖ < 1 := by
  obtain ⟨κ, e⟩ : ∃ κ : AddChar ℤ_[p] (Qp p), ⇑κ = fun a => (χ (.ofAdd (a • x.toAdd))).1 :=
    ⟨⟨fun a => (χ (.ofAdd (a • x.toAdd))).1, by simp, by simp [add_smul]⟩, rfl⟩
  have c : Continuous fun a : ℤ_[p] => Multiplicative.ofAdd (a • x.toAdd) := continuous_ofAdd.comp (by fun_prop)
  simpa [e] using P.Disc.norm_addChar_lt κ (by rw [e]; exact Units.continuous_val.comp ((map_continuous χ).comp c))

theorem isPt_comp (hT : IsLevel K T) (ν : Cl K.toSubgroup T →ₜ* (Qp p)ˣ) : IsPt T (ν.comp (toCl _ T)) := by
  have := zpFinite hT
  refine ⟨fun w hw g hg => show ν (toCl _ T g) = 1 by rw [← cl_coe, cl_eq_one_of_mem_I hw hg, map_one], fun g => ?_⟩
  obtain ⟨ι, _, f, hf⟩ := IsFiniteZpModule.exists_surjective (p := p) (Cl K.toSubgroup T)
  obtain ⟨x, e⟩ := hf (toCl _ T g)
  simpa [e] using near (ν.comp f) x

variable (K T) in
structure Chart where
  level : IsLevel K T
  n : ℕ
  q : Cl K.toSubgroup T →ₜ* Multiplicative (Fin n → ℤ_[p])
  s : Multiplicative (Fin n → ℤ_[p]) →ₜ* Cl K.toSubgroup T
  qs : ∀ x, q (s x) = x
  ker : ∀ g, IsOfFinOrder g ↔ q g = 1
  ν : Cl K.toSubgroup T →ₜ* (Qp p)ˣ
  νs : ∀ x, ν (s x) = 1

namespace Chart
variable (A : Chart K T)

def pt (a : ℤ_[p]) (ξ : P.Chars p (Fin A.n)) : Z.Twist K := ((A.ν * ξ.comp A.q).comp (pw _ a)).comp (toCl _ T)

theorem isPt (a ξ) : IsPt T (A.pt a ξ) := isPt_comp A.level _

theorem pt_apply (a ξ g) : A.pt a ξ g = A.ν (pw _ a (toCl _ T g)) * ξ (A.q (pw _ a (toCl _ T g))) := rfl

theorem pt_one (ξ g) : A.pt 1 ξ g = A.ν (toCl _ T g) * ξ (A.q (toCl _ T g)) := by
  have := zpFinite A.level
  rw [pt_apply, padicPow_one₂]

theorem tors (g) : IsOfFinOrder (g / A.s (A.q g)) := by simp [A.ker, A.qs]

theorem fin : IsOpen (A.ν.toMonoidHom.ker : Set (Cl K.toSubgroup T)) ∧ ∃ n : ℕ, 0 < n ∧ ∀ g, A.ν g ^ n = 1 :=
  have := zpFinite A.level
  P.isOpen_ker_and_finite_order_of_padicLog _ fun g => (P.padicLogarithm_eq_zero_iff (P.Log.norm_char _ g)).2 (by
    simpa [A.νs] using ((Units.coeHom _).comp A.ν.toMonoidHom).isOfFinOrder (A.tors g))

theorem pt_fin (a) {ξ} (h : IsOfFinOrder ξ) : IsOfFinOrder (A.pt a ξ) := by
  obtain ⟨m, m0, h⟩ := fin_iff.1 h
  obtain ⟨-, n, n0, k⟩ := A.fin
  exact fin_iff.2 ⟨n * m, Nat.mul_pos n0 m0, fun g => by rw [pt_apply, mul_pow, pow_mul, k, pow_mul', h]; simp⟩

theorem exists_of_pt (hT : IsLevel K T) {χ₀ : Z.Twist K} (h : IsPt T χ₀) : ∃ A : Chart K T, ∀ χ, OnBranch T χ₀ χ ↔ ∃ ξ, A.pt 1 ξ = χ := by
  have := zpFinite hT
  obtain ⟨A, e⟩ : ∃ A : Chart K T, ∀ g, IsOfFinOrder (toCl _ T g) → A.ν (toCl _ T g) = χ₀ g := by
    obtain ⟨n, q, s, a, b⟩ := IsFiniteZpModule.exists_torus (p := p) (G := Cl K.toSubgroup T)
    obtain ⟨F, e⟩ := descend h
    exact ⟨⟨hT, n, q, s, a, b, F / F.comp (s.comp q), fun x => show F _ / F (s (q (s x))) = 1 by simp [a]⟩,
      fun g o => show F (toCl _ T g) / F (s (q (toCl _ T g))) = _ by simp [(b _).1 o, e]⟩
  refine ⟨A, fun χ => ⟨fun k => ?_, ?_⟩⟩
  · obtain ⟨F, hF⟩ := descend k.toIsPt
    refine ⟨F.comp A.s, ContinuousMonoidHom.ext fun g => ?_⟩
    have : ∀ g, IsOfFinOrder g → A.ν g = F g := (toCl_surjective _ T).forall.2 fun g o => by rw [e g o, hF, k.eq g o]
    simpa [pt_one, A.νs, hF, eq_div_iff_mul_eq'] using this _ (A.tors (toCl _ T g))
  · rintro ⟨ξ, rfl⟩; exact ⟨A.isPt _ _, fun g o => by simp [pt_one, e g o, (A.ker _).1 o]⟩

theorem linear {h : K.toSubgroup → ℚ_[p]} (a : C.Lev.IsHom T h) : ∃ c : Fin A.n → ℚ_[p], ∀ g, ∑ i, c i * (A.q (toCl _ T g)).toAdd i = h g := by
  obtain ⟨d, -, l, e⟩ := a.scale
  have k (i) (x : ℤ_[p]) : (l (A.s (.ofAdd (x • Pi.single i 1)))).toAdd = (l (A.s (.ofAdd (Pi.single i 1)))).toAdd * x :=
    PadicInt.denseRange_natCast.induction_on x (isClosed_eq (continuous_toAdd.comp ((l.comp A.s).continuous.comp
      (continuous_ofAdd.comp (continuous_id.smul continuous_const)))) (continuous_const_mul _))
      fun n => by rw [Nat.cast_smul_eq_nsmul, ofAdd_nsmul, map_pow, map_pow, toAdd_pow, nsmul_eq_mul']
  refine ⟨fun i => d * ((l (A.s (.ofAdd (Pi.single i 1)))).toAdd : ℤ_[p]), fun g => ?_⟩
  have : l (_ / _) = 1 := (l.toMonoidHom.isOfFinOrder (A.tors (toCl _ T g))).eq_one'
  rw [map_div, div_eq_one, ← ofAdd_toAdd (A.q _), pi_eq_sum_univ' (A.q _).toAdd] at this
  rw [e, this, mul_comm _ d]; simp only [ofAdd_sum, map_prod, toAdd_prod, k, PadicInt.coe_sum, PadicInt.coe_mul, Finset.mul_sum, mul_assoc]

variable (B) in
def π (g : 𝔾 p) (s : Γ p) : Fin A.n → ℤ_[p] := C.Lev.atEmb B (fun x => (A.q (toCl _ T x)).toAdd) g s

open C.Lev (decHom decHom_apply decHom_open atEmb_eq)

theorem isHom_π (g) : P.IsHom (K.toSubgroup.comap (decHom B g)) (A.π B g) :=
  C.Lev.IsHom.atEmb (S := .univ) ⟨by simp, (A.q.comp (toCl _ T)).continuous, by simp⟩ g

open C.Lev in
variable (B) in
theorem exists_log : ∃ ℓ : Fin A.n → ℚ_[p], ∀ g, ∀ s ∈ K.toSubgroup.comap (decHom B g), ∑ i, ℓ i * A.π B g s i = P.logEps s := by
  have hS := A.level
  let ε : K.toSubgroup →* (Qp p)ˣ := .mk' (fun x => Units.map (algebraMap ℤ_[p] (Qp p)).toMonoidHom (eps p x)) (by simp)
  let χ : K.toSubgroup →ₜ* (Qp p)ˣ := ⟨ε, Continuous.of_coeHom_comp (f := ε)
    ((continuous_algebraMap ℚ_[p] _).comp (continuous_subtype_val.comp Aux.AuxiliaryPrimeExistence₃.continuous_eps))⟩
  let L (x : K.toSubgroup) := P.padicLogarithm ((eps p x : ℤ_[p]) : ℚ_[p])
  have eL (x) : algebraMap _ (Qp p) (L x) = P.padicLogarithm (χ x : Qp p) := (P.padicLog_algebraMap (PadicInt.norm_units _)).symm
  have L0 : C.Lev.Zero L (epsKer p) := fun x hx => (map_eq_zero _).1 ((eL x).trans (by change P.padicLogarithm (ε x).1 = 0; simp [ε, mem_epsKer.1 hx]))
  have hL : C.Lev.IsHom T L := ⟨fun x y => (algebraMap _ (Qp p)).injective (by simp only [map_add, eL, P.padicLog_char_mul]),
    (algebraMap_isometry ℚ_[p] (Qp p)).comp_continuous_iff.1 ((P.continuous_padicLog_char₂ χ).congr fun x => (eL x).symm),
    fun w hw x hx => L0 x (Place.eps_eq_one_of_mem_I (fun k => hw (hS.pPlaces_subset k)) hx)⟩
  refine (A.linear hL).imp fun ℓ h g s (hs : decHom B g s ∈ K.toSubgroup) => ?_
  rw [π, atEmb_eq _ ⟨_, hs⟩ rfl, h]; simp [L, P.logEps, decHom_apply, B.eps_dec]

theorem irred (P92 : P.P9_2 p) (wide : Wide t K T) {ι : Type} [Finite ι] (g : ι → 𝔾 p) (f : ℕ) [NeZero f]
    (inj : ∀ i j, ∀ k ∈ K, k • (g i)⁻¹ • B.place 1 = (g j)⁻¹ • B.place 1 → i = j)
    (ext : ∀ i, P.IsExt f (K.toSubgroup.comap (decHom B (g i)))) (ν : ι → ZMod f) {X : Set (P.Chars p (Fin A.n))}
    (hX : ∀ χ ∈ X, ∀ ξ, (∀ i s, ¬ P.Over f s (ν i) → P.wt (P.along (A.π B (g i)) ξ) s = P.wt (P.along (A.π B (g i)) χ) s) → ξ ∈ X) :
    Spread.Irred (𝕌 p) X := by
  wlog ne : Nonempty ι generalizing ι f
  · obtain ⟨d, -, hd⟩ := P.exists_overHom p 1
    exact this (fun _ : Unit => 1) 1 (by simp) (fun _ => ⟨decHom_open K B _, fun _ _ => (hd _ _).2 (Subsingleton.elim ..)⟩) 0
      (fun χ x ξ _ => hX χ x ξ fun i => (ne ⟨i⟩).elim) ⟨()⟩
  obtain ⟨ℓ, hℓ⟩ := A.exists_log B
  refine Spread.C2_2 P92 ext (fun i => A.isHom_π _) (fun l hl => ?_) (v₀ := ne.some) (hℓ _) ν hX
  have loc (i) := (D.isLoc_dec B 1).smul (g i)⁻¹
  have e (i) : decHom B (g i) = (D.conjLoc (g i)⁻¹ (B.dec 1)).toMonoidHom := MonoidHom.ext fun s => by simp [decHom_apply]
  simp only [e] at hl ⊢
  obtain ⟨Q, sub, onto⟩ := wide.onto
  obtain ⟨F, F1, -, F3⟩ := onto (fun i => (g i)⁻¹ • B.place 1) (fun i => Place.smul_mem_pPlaces.2 (B.place_mem 1)) inj fun i =>
    .comp ⟨.mk' (fun s => .ofAdd (l i s.1)) fun a b => (hl i).1 _ a.2 _ b.2, (hl i).2.restrict⟩ (B := K.toSubgroup.comap (D.conjLoc (g i)⁻¹ (B.dec 1)).toMonoidHom)
      ⟨((loc i).equiv K).symm.toMonoidHom, ((loc i).equiv K).symm.continuous⟩
  refine (A.linear (h := fun x => (F x).toAdd) ⟨by simp, F.continuous,
    fun w n => F3 w fun k => n (k.elim (wide.level.pPlaces_subset ·) (sub ·))⟩).imp fun c hc i s hs => ?_
  rw [π, atEmb_eq _ ⟨_, Subgroup.mem_comap.1 hs⟩ (by rw [e]), hc]
  exact (F1 i ⟨_, Subgroup.mem_comap.1 hs⟩ ((loc i).mem_D s)).trans (congrArg (l i ∘ Subtype.val) (((loc i).equiv K).symm_apply_apply ⟨s, hs⟩) :)

variable [IsDomain W] [Algebra ℤ_[p] W] [CA.IsCNL W] [PComplete p W] [Coef p W]

theorem ev_of (ξ g) : ev T W (A.pt 1 ξ) (of W g) = emb (A.ν g * ξ (A.q g)).1 := by
  obtain ⟨g, rfl⟩ := toCl_surjective _ T g
  rw [(A.isPt _ _).ev_of A.level, ← pt_one]; rfl

theorem ev_push_padicPow (a ξ x) : ev T W (A.pt 1 ξ) (push W (pw _ a) x) = ev T W (A.pt a ξ) x :=
  DFunLike.congr_fun ((A.isPt a ξ).eq_ev A.level ((ev T W (A.pt 1 ξ)).comp (push W (pw _ a))) fun g => by simp [ev_of, up, pt_apply]) x

theorem exists_series (x : Iwasawa W (Cl K.toSubgroup T)) : ∃ a : _ → Iwasawa W (Cl K.toSubgroup T),
    ∀ ξ, ∑' m, ev T W (A.pt 1 1) (a m) * P.Disc.mon (𝕌 p) ξ m = ev T W (A.pt 1 ξ) x := by
  have := zpFinite A.level
  obtain ⟨τ, hτ⟩ : ∃ τ : Cl K.toSubgroup T →ₜ* Cl K.toSubgroup T, ∀ g, τ g = g / A.s (A.q g) := ⟨.id _ / A.s.comp A.q, fun _ => rfl⟩
  obtain ⟨E, E1, E2⟩ : ∃ E : Iwasawa W (Cl K.toSubgroup T × Multiplicative (Fin A.n → ℤ_[p])) ≃+* MvPowerSeries (Fin A.n) (Iwasawa W (Cl K.toSubgroup T)),
      (∀ c, E (push W (.inl _ _) c) = algebraMap _ _ c) ∧ ∀ i, E (of W (1, .ofAdd (Pi.single i 1))) = 1 + .X i :=
    ⟨(prodEquiv W _ _).toRingEquiv.trans (coords (Iwasawa W (Cl K.toSubgroup T)) (.refl _)).toRingEquiv, by simp [prodEquiv_push_inl],
      fun i => by simp; exact coords_of_basis (p := p) (.refl _) i⟩
  refine ⟨fun m => (E (push W (.prod (.id _) A.q) x)).coeff m, fun ξ => ?_⟩
  let _ := (ev T W (A.pt 1 1)).toRingHom.toAlgebra
  let F := (ev T W (A.pt 1 ξ)).comp (push W (τ.coprod A.s))
  have hF (g) : F (of W g) = emb (A.ν g.1 * ξ g.2).1 := by simp [F, ev_of, hτ, A.qs, A.νs]
  let f : MvPowerSeries (Fin A.n) (Iwasawa W (Cl K.toSubgroup T)) →ₐ[Iwasawa W (Cl K.toSubgroup T)] 𝕌 p := ⟨F.toRingHom.comp E.symm.toRingHom, fun c =>
    (congrArg F (E.symm_apply_eq.2 (E1 c).symm)).trans
      (DFunLike.congr_fun ((A.isPt 1 1).eq_ev A.level (F.comp (push W (.inl _ _))) fun g => by simp [hF, up, pt_one]) c)⟩
  have hf (x) : f (E x) = F x := congrArg F (E.symm_apply_apply x)
  have X (i) : f (.X i) = algebraMap _ _ (P.coord ξ i) := by
    rw [← sub_eq_of_eq_add' (E2 i), map_sub, hf, hF, P.coord]; simp; congr!
  refine Eq.trans (tsum_congr fun m => ?_) ((hasSum_any f (fun _ => (A.isPt 1 ξ).norm_le A.level _)
    (by simp [X, P.Disc.coord_lt]) _).tsum_eq.trans ((hf _).trans
    (DFunLike.congr_fun ((A.isPt 1 ξ).eq_ev A.level (F.comp (push W (.prod (.id _) A.q))) fun g => by simp [hF, up, pt_one]) x)))
  rw [MvPowerSeries.monomial_eq', map_mul]
  exact congrArg₂ _ (f.commutes _).symm (by simp [X, P.Disc.mon])

variable (W) in
theorem exists_lift (e : 𝕂 →ₐ[Qp p] 𝕌 p) (he : ∀ x, ‖e x‖ = ‖x‖) (R : Subring 𝕂) (hW : ∀ w, ∃ c ∈ R, e c = algebraMap W _ w)
    (hν : ∀ g, algebraMap _ 𝕂 (A.ν g).1 ∈ R)
    (sum : ∀ a : MvPowerSeries _ 𝕂, (∀ m, a.coeff m ∈ R) → P.Bdd a → ∀ ξ : P.Chars p (Fin A.n), Summable fun m => a.coeff m * P.Disc.mon 𝕂 ξ m) :
    ∃ y : _ → Iwasawa W (Cl K.toSubgroup T) →+* 𝕂, (∀ ξ x, e (y ξ x) = ev T W (A.pt 1 ξ) x) ∧
      ∀ x, ∃ a : MvPowerSeries _ 𝕂, (∀ m, a.coeff m ∈ R) ∧ P.Bdd a ∧ (y · x) = P.ev a := by
  have := zpFinite A.level
  have : ∀ x, ev T W (A.pt 1 1) x ∈ R.map e.toRingHom := measure_induction (p := p) ⟨_, A.fin.1⟩ (fun _ _ a b => by rw [map_add]; exact add_mem a b)
    (fun w g => by rw [map_mul, AlgHom.commutes]; exact mul_mem (hW w) ⟨_, hν g, by simp [ev_of]; rfl⟩)
    fun r u (h : A.ν u = 1) => by simp [ev_of, h]
  choose c c1 c2 using show ∀ x, ∃ c ∈ R, e c = ev T W (A.pt 1 1) x from this
  have ex (x) : ∃ a : MvPowerSeries _ 𝕂, (∀ m, a.coeff m ∈ R) ∧ P.Bdd a ∧ ∀ ξ, e (P.ev a ξ) = ev T W (A.pt 1 ξ) x := by
    obtain ⟨a, ha⟩ := A.exists_series x
    obtain ⟨b, hb⟩ : ∃ b : MvPowerSeries _ 𝕂, ∀ m, b.coeff m = c (a m) := ⟨c ∘ a, fun _ => rfl⟩
    have m (m) : b.coeff m ∈ R := hb m ▸ c1 _
    have bd : P.Bdd b := ⟨1, fun m => by rw [← he, hb, c2]; exact (A.isPt _ _).norm_le A.level _⟩
    exact ⟨b, m, bd, fun ξ => by rw [← Spread.ev_map e he (.inr (sum b m bd ξ)), P.Disc.ev_eq, ← ha]; simp [hb, c2]⟩
  choose a a1 a2 a3 using ex
  have inj : Function.Injective e := e.injective
  exact ⟨fun ξ => .mk' ⟨⟨fun x => P.ev (a x) ξ, inj (by simp only [a3, map_one])⟩, fun _ _ => inj (by simp only [a3, map_mul])⟩
    fun _ _ => inj (by simp [a3]), fun ξ x => a3 x ξ, fun x => ⟨a x, a1 x, a2 x, rfl⟩⟩

theorem finite_range : (Set.range fun g => (A.ν g).1).Finite := by
  obtain ⟨-, n, n0, h⟩ := A.fin
  exact (Polynomial.nthRootsFinset n (1 : Qp p)).finite_toSet.subset (Set.range_subset_iff.2 fun g =>
    (Polynomial.mem_nthRootsFinset n0 _).2 congr($(h g).1))

theorem exists_isIwasawa_ringHom : ∃ y : _ → Iwasawa ℤ_[p] (Cl K.toSubgroup T) →+* Qp p, (∀ ξ x, emb (y ξ x) = ev T ℤ_[p] (A.pt 1 ξ) x) ∧
    ∀ x, P.IsIwasawa (y · x) := by
  have := A.finite_range.to_subtype
  obtain ⟨E, fin, h⟩ : ∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧ (Set.range fun g => (A.ν g).1) ⊆ E :=
    ⟨.adjoin _ (Set.range fun g => (A.ν g).1), IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, IntermediateField.subset_adjoin _ _⟩
  obtain ⟨y, a, b⟩ := A.exists_lift ℤ_[p] (Algebra.ofId _ _) norm_emb E.toSubring (fun w => ⟨_, E.algebraMap_mem w, rfl⟩) (fun g => h ⟨g, rfl⟩)
    fun _ => Spread.summable_of_mem E
  exact ⟨y, a, fun x => (b x).imp fun _ k => ⟨E, fin, k⟩⟩

variable (W) in
def _root_.ArtinSoluble.C.Mix.Inside (𝒞 : Z.Coeffs B) : Prop := ∃ s : Finset 𝒞.C, (∀ c ∈ s, 𝒞.bd.j.IsIntegralElem c) ∧
  ∀ w, ∃ c ∈ Subring.closure (Set.range 𝒞.bd.j ∪ s), 𝒞.emb c = algebraMap W _ w

theorem exists_tw {𝒞 : Z.Coeffs B} (h : Inside W 𝒞) (ℓ) : ∃ y : _ → Iwasawa W (Cl K.toSubgroup T) →+* 𝒞.C,
    (∀ ξ x, 𝒞.emb (y ξ x) = ev T W (A.pt 1 ξ) x) ∧ ∀ x, ∃ a, 𝒞.bd.IsTw ℓ (y · x) a := by
  obtain ⟨s, s1, s2⟩ := h
  have := 𝒞.bd.complete
  obtain ⟨u, hu⟩ := (s.finite_toSet.union (A.finite_range.image (algebraMap _ 𝒞.C))).exists_finset_coe
  obtain ⟨y, a, b⟩ := A.exists_lift W ⟨𝒞.emb, 𝒞.emb_alg⟩ 𝒞.norm_emb (.closure (Set.range 𝒞.bd.j ∪ u))
    (fun w => (s2 w).imp fun _ k => ⟨Subring.closure_mono (Set.union_subset_union_right _ fun _ h => hu.ge (.inl h)) k.1, k.2⟩)
    (fun g => Subring.subset_closure (.inr (hu.ge (.inr ⟨_, ⟨g, rfl⟩, rfl⟩)))) fun _ _ b ξ => (P.Disc.hasSum_ev b ξ).summable
  refine ⟨y, a, fun x => (b x).elim fun c k => k.2.2 ▸ (𝒞.bd.exists_tw ℓ u (fun c m => (hu.le m).elim (s1 c) ?_) c k.1).imp fun _ => And.left⟩
  rintro ⟨_, ⟨g, rfl⟩, rfl⟩
  obtain ⟨-, n, n0, h⟩ := A.fin
  exact ⟨_, Polynomial.monic_X_pow_sub_C 1 n0.ne', by simp [← map_pow, show (A.ν g).1 ^ n = 1 from congr($(h g).1)]⟩

end Chart
end ArtinSoluble.C.Mix.SpreadingBranches
