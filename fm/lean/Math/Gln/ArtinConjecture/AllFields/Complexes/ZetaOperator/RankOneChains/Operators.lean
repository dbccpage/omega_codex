import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneChains.Defs
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KroneckerKernel
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Zeta
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneChains.LatticeCoefficients
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.Shapiro
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneMeasure.TateIntegral
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.VanishingOrder
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DerivedInvariantsMain
import Gln.ArtinConjecture.AllFields.Chains.CapProduct
import Gln.ArtinConjecture.AllFields.Chains.Homotopy
import Gln.ArtinConjecture.AllFields.Chains.Index
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.RankOneChains
open Matrix Ch ArtinAllFields.Cx
variable {p n q r : ℕ} [Fact p.Prime] {K R R' : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [CommRing R'] [Algebra ℤ_[p] R']
  (X : Side p K) {S S' : Set (Pl K)} {χ : (Af K)ˣ →* Rˣ} {χ' : (Af K)ˣ →* R'ˣ} {la : (Af K)ˣ → R}

open LatticeCoefficients Lc

namespace LatticeCoefficients
open ArtinSoluble.Z.K.Ad (val)

theorem mem_latOne (lev : IsLev p S) {a : GA K 1} : a ∈ latOne p S ↔ IsSUnit S (X.cls a) := by
  rw [← RankOneMeasure.mem_latOne lev, show RankOneMeasure.scale₃ (X.cls a) = X.nat a from RankOneMeasure.scalar_det₂ _]
  simp only [latOne, Subgroup.mem_comap, ← X.nat_part]
  exact ⟨nat_mem_cong X, fun h => by simpa only [X.nat_nat] using nat_mem_cong X h⟩

theorem mem_of_unif (H : Subgroup (Af K)ˣ) (un : ∀ x, IsSUnit S x → x ∈ H) (h : ∀ v ∉ S, unif v ∈ H) (x) : x ∈ H := by
  refine (mul_mem_cancel_right (H.prod_mem (t := {v ∈ (RankOneMeasure.finite_val x).toFinset | v ∉ S})
    fun v m => zpow_mem (h v (Finset.mem_filter.1 m).2) (val v x.val).log)).1 (un _ fun v hv => ?_)
  obtain ⟨F, e⟩ : ∃ F : (Af K)ˣ →* _, ∀ x, F x = val v x.val := ⟨(val v).toMonoidWithZeroHom.toMonoidHom.comp (Units.coeHom _), fun _ => rfl⟩
  have ne : val v x.val ≠ 0 := (x.isUnit.map _).ne_zero
  rw [← e, map_mul, map_prod, Finset.prod_eq_single v]
  · rw [map_zpow, e, e, valuation_unif, if_pos rfl, ← WithZero.exp_zsmul]; simp [ne, WithZero.exp_neg, -WithZero.inv_exp]
  · intro u _ ne; rw [map_zpow, e, valuation_unif, if_neg ne.symm, _root_.one_zpow]
  · simp +contextual [hv]

omit [Algebra ℤ_[p] R] in
theorem per_dvd (a : Cyc R q) : per R q 0 ∣ algebraMap R _ (Cyc.aug R q a) - a := by
  let f := Ideal.Quotient.mkₐ R (Ideal.span {per R q 0})
  suffices f.comp ((Algebra.ofId R _).comp (Cyc.aug R q)) = f from Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 congr($this a))
  refine (MonoidAlgebra.lift R _ _).symm.injective (MonoidHom.ext fun g => ?_)
  obtain ⟨k, e⟩ := ZMod.intCast_surjective g.toAdd
  have := ((MonoidAlgebra.lift R _ _).symm f).ker.zpow_mem (x := .ofAdd 1) (Ideal.Quotient.eq.2 (by simp [per])) k
  rw [← ofAdd_zsmul, zsmul_one, e, ofAdd_toAdd, MonoidHom.mem_ker] at this
  rw [this]; simp [Cyc.aug, ← MonoidAlgebra.one_def]

theorem transfer_ite {c : Ker 1 1 K R} (h0 : ∀ s, c s ∅ = 0) (P : Set (GA K 1)) (g ℓ) (η : _ → _ → R) (s : List (SubspaceFlagVertex K 1)) (k : Pt 1 1 K → R) :
    X.transfer g c id ℓ η s (fun z => if z.1 ∈ P then k z else 0) = X.transfer g c id ℓ (fun s f => η s (P.indicator f)) s k := by
  have (r) (m : Pt 1 1 K → ℤ) : (push c r fun z => m z • if z.1 ∈ P then k z else 0) = P.indicator (push c r fun z => m z • k z) := by
    ext a
    by_cases h : a ∈ P <;> simp [push, h, integ_zero (h0 _)]
  delta Side.transfer
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cup, this]

end LatticeCoefficients

theorem finite_pic (S) : Finite (Pic X S) := by
  obtain ⟨T, h⟩ := Lat.classes (X := X) (S := S) 1
  refine .of_surjective (fun a : T => (a.1 : Pic X S)) fun c => ?_
  obtain ⟨a, m, γ, e⟩ := h c.out
  exact ⟨⟨a, m⟩, ((pic_eq X).2 ⟨γ, lt_eq.2 e⟩).trans c.out_eq⟩

section
variable (h : Ok p S χ)
include h

theorem d_gen (ℓ s) : d (gen X S χ ℓ s) = cob (gen X S χ ℓ) s := X.valid_sys.d_of (delta_mem X h ℓ)
theorem gen_move {γ : GeneralLinearOver K 1} {ℓ ℓ' : GA K 1} (e : ℓ'⁻¹ * (X.emb γ * ℓ) ∈ latOne p S) (s) :
    (χ (part S (princ γ.det)) : R) • gen X S χ ℓ' (s.map (γ • ·)) = gen X S χ ℓ s := w_emb X (χ := χ) γ ▸ (rels_gen X h).move γ ℓ ℓ' s (lt_eq.2 e)
theorem gen_ind {P : (X.one S χ).Ch → Prop} (of : ∀ (a : R) (c : Pic X S) s, P (a • gen X S χ c.out s)) (add : ∀ x y, P x → P y → P (x + y)) (x) : P x := by
  have lin := (X.one S χ).isCo_of.lin
  refine Sys.Ch.ind (fun s => ps_ind X h (fun r ℓ => ?_) fun f a g b => ?_) add x
  · obtain ⟨γ, e⟩ := (pic_eq X).1 (QuotientGroup.out_eq' (ℓ : Pic X S))
    rw [(lin s).smul _ _ (delta_mem X h ℓ), ← gen, ← gen_move X h (lt_eq.1 e), smul_smul]; exact of ..
  · rw [(lin s).add f a g b]; exact add _ _
theorem LatticeCoefficients.gen_ext {M : Type} [AddCommGroup M] [Module R M] (f g : (X.one S χ).Ch →ₗ[R] M) (e : ∀ ℓ s, f (gen X S χ ℓ s) = g (gen X S χ ℓ s)) :
    ∀ x, f x = g x := gen_ind X h (fun _ _ _ => by rw [map_smul, map_smul, e]) fun _ _ a b => by rw [map_add, map_add, a, b]
theorem gen_lift {W : Type} [AddCommGroup W] (θ : Pic X S → List (SubspaceFlagVertex K 1) → R →+ W) (nil : ∀ c, θ c [] = 0)
    (inv : ∀ γ : GeneralLinearOver K 1, X.emb γ ∈ latOne p S → ∀ c s (a : R), θ c (s.map (γ • ·)) (χ (part S (princ γ.det)) * a) = θ c s a) :
    ∃ F : (X.one S χ).Ch →+ W, ∀ c s (a : R), F (a • gen X S χ c.out s) = θ c s a := by
  obtain ⟨F, k⟩ := exists_coords X h
  refine ⟨(Finsupp.liftAddHom θ.uncurry).comp F.toAddMonoidHom, fun c s a => ?_⟩
  rcases eq_or_ne s [] with rfl | ne
  · simp [gen, nil]
  obtain ⟨γ, m, e⟩ := k c s ne
  rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, F.map_smul, e, Finsupp.smul_single', Finsupp.liftAddHom_apply_single, mul_comm]
  exact inv γ m c s a

theorem projective : Module.Projective R (X.one S χ).Ch := by
  obtain ⟨F, k⟩ := exists_coords X h
  refine .of_split F (Finsupp.linearCombination R fun x => gen X S χ x.1.out x.2)
    (LinearMap.ext (gen_ind X h (fun a c s => ?_) fun _ _ a b => by rw [map_add, map_add, a, b]))
  rcases eq_or_ne s [] with rfl | ne
  · simp [gen]
  obtain ⟨γ, m, e⟩ := k c s ne
  rw [map_smul, LinearMap.comp_apply, e, Finsupp.linearCombination_single, gen_move X h (ℓ := c.out) (by simpa)]; rfl
theorem chg_gen {φ : R →+* R'} (e : ∀ x, φ (χ (part S x)) = χ' (part S x)) (ℓ s) : chg X S χ φ χ' (gen X S χ ℓ s) = gen X S χ' ℓ s := 
  ((isChange X h e).of (delta_mem X h ℓ)).trans (congrArg _ (map_delta X e))
theorem isHom_chg {φ : R →+* R'} (e : ∀ x, φ (χ (part S x)) = χ' (part S x)) : IsHom 0 (chg X S χ φ χ') := (isChange X h e).isHom X.valid_sys X.valid_sys
omit h in
theorem LatticeCoefficients.tr_delta (g ℓ) : (fun a => delta X S χ ℓ (a * part Sᶜ g)) = delta X S χ (g⁻¹ * ℓ) := by
  ext a; simp [delta_eq, inv_mul_eq_iff_eq_mul, mul_comm (lt p S a)]
theorem LatticeCoefficients.isMap_tr (g : GA K 1) : (X.one S χ).IsMap (X.one S χ) id id fun f a => f (a * part Sᶜ g) :=
  isMap X h h rfl ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩ g⁻¹ (tr_delta X g)
theorem tr_gen (g ℓ s) : tr X S χ g (gen X S χ ℓ s) = gen X S χ (g⁻¹ * ℓ) s := 
  ((isMap_tr X h g).map_of (delta_mem X h ℓ)).trans (by rw [tr_delta, List.map_id, gen])
theorem isHom_tr (g) : IsHom 0 (tr X S χ g) := (isMap_tr X h g).isHom X.valid_sys X.valid_sys
theorem LatticeCoefficients.tr_tr (g g') : ∀ x, tr X S χ g (tr X S χ g' x) = tr X S χ (g * g') x :=
  gen_ext X h (tr X S χ g ∘ₗ tr X S χ g') _ fun ℓ s => by simp only [LinearMap.comp_apply, tr_gen X h, mul_inv, mul_assoc]
theorem LatticeCoefficients.tr_lat {g} (m : g ∈ latOne p S) : ∀ x, tr X S χ g x = x :=
  gen_ext X h _ .id fun ℓ s => (tr_gen X h ..).trans (congrArg (Sys.of _ s) (delta_congr X (by simp [lt_eq_one.2 m])))
theorem tr_emb (γ : GeneralLinearOver K 1) : Htpy R 0 (tr X S χ (X.emb γ)) ((χ (part S (princ γ.det)) : R) • ·) := by
  have m (γ : GeneralLinearOver K 1) : (X.one S χ).IsMap (X.one S χ) id (γ • ·) id := ⟨fun _ _ => smul_comm _ _ _, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩,
    fun _ _ _ _ _ => rfl, fun _ _ _ m => m, fun _ _ _ _ m => (mem_null X).2 ((mem_null X).1 m)⟩
  have e (γ : GeneralLinearOver K 1) (ℓ s) : Sys.map _ _ (γ • ·) id (gen X S χ ℓ s) = gen X S χ ℓ (s.map (γ • ·)) := (m γ).map_of (delta_mem X h ℓ)
  refine .trans (.of_eq ?_) (((m 1).htpy_retract (m γ) X.valid_sys (fun _ => rfl)
    fun _ _ _ m => ⟨rfl, m, fun m => (mem_null X).2 ((mem_null X).1 m)⟩).smul X.valid_sys.isDifferentialGraded₂ (χ (part S (princ γ.det))))
  refine gen_ext X h _ ((χ (part S (princ γ.det)) : R) • Sys.map (X.one S χ) _ (γ • ·) id ∘ₗ Sys.map _ _ ((1 : GeneralLinearOver K 1) • ·) id) fun ℓ s => ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, e, e, tr_gen X h, gen_move X h (ℓ := (X.emb γ)⁻¹ * ℓ) (by simp)]; simp
theorem htpy_unit {u : Kˣ} (hu : IsSUnit S (princ u)) : Htpy R 0 (fun x : (X.one S χ).Ch => (χ (part S (princ u)) : R) • x) id := by
  have := (tr_emb X h (RankOneMeasure.scale₃ u)).symm
  rw [RankOneMeasure.det_scalar₂] at this
  exact this.trans (.of_eq (tr_lat X h ((LatticeCoefficients.mem_latOne X h.lev).2 (by rwa [X.cls_emb, RankOneMeasure.det_scalar₂]))))
theorem hecke_eq {v} (hv : v ∉ S) (i : ℕ) :
    hecke v i (X.one S χ) = if i = 0 then 1 else if i = 1 then -tr X S χ (Cx.diag fun _ => (unif v)⁻¹) else 0 := by
  have pp (a : GA K 1) : part Sᶜ (part {v} a) = part {v} a := by rw [part_part, Set.inter_eq_right.2 (by simpa)]
  have orb (g : GA K 1) : MulAction.orbit ((cong 1 K 1).map (part {v})) (g : GA K 1 ⧸ (cong 1 K 1).map (part {v})) = {↑g} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨MulAction.mem_orbit_self _, by
      rintro _ ⟨u, rfl⟩
      exact (congrArg QuotientGroup.mk (mul_comm u.1 g)).trans (QuotientGroup.mk_mul_of_mem g u.2)⟩
  have key (le : i ≤ 1) : hecke v i (X.one S χ) = (-1 : R) ^ i • tr X S χ (Cx.diag fun j => if j.1 < i then (unif v)⁻¹ else 1) := by
    generalize hg : (Cx.diag fun j : Fin 1 => if j.1 < i then (unif v)⁻¹ else 1) = g
    have pg : part {v} g = g := by simp [← hg, part_diag, apply_ite, unif, part_part]
    have e (s f) (m : f ∈ (X.one S χ).sub s) : ((-1 : R) ^ i • tr X S χ g) (Sys.of _ s f) = Sys.of _ (s.map id) (heckeP v i f) := by
      rcases eq_or_ne s [] with rfl | ne
      · simp
      rw [LinearMap.smul_apply, (isMap_tr X h g).map_of m, ← ((Sys.isCo_of _).lin _).smul _ _ ((isMap_tr X h g).sub s ne f m)]
      obtain ⟨⟨_, u, hu, rfl⟩, e⟩ := QuotientGroup.mk_out_eq_mul ((cong 1 K 1).map (part {v})) g
      have := m.2.1 _ (part_mem_cong_of_tame (p := p) (T := {v}) (fun _ e k => hv (e ▸ h.lev.wild k)) hu)
      rw [pp] at this
      congr 1; ext a
      simp [heckeP, heckeT, le, -Fin.val_eq_zero, hg, orb, e, ← mul_assoc, this, pg ▸ pp g, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le le)]
    have ex : ∃ F : Module.End R (X.one S χ).Ch, ∀ s, ∀ f ∈ (X.one S χ).sub s, F (Sys.of _ s f) = Sys.of _ (s.map id) (heckeP v i f) := ⟨_, e⟩
    exact (dif_pos ex).trans (Sys.hom_ext fun s _ f m => (ex.choose_spec s f m).trans (e s f m).symm)
  split_ifs with a b
  · subst a
    ext x; simp [key, ← Pi.one_def, tr_lat X h (one_mem _)]
  · subst b; simp [key]
  · have (f : GA K 1 → R) : heckeP v i f = 0 := by ext; simp [heckeP, heckeT, show ¬ i ≤ 1 by omega]
    refine dite_eq_right_iff.2 fun ex => Sys.hom_ext fun s _ f m => (ex.choose_spec s f m).trans (by simp [this])

theorem LatticeCoefficients.isOrd (le : S ⊆ S') (lev : IsLev p S') : X.IsOrd S' (X.one S χ) := .mono (.sys _ _ fun _ _ _ _ => trivial) le lev.finite isLv_congruence_group

theorem zeta_tr {c : Ker 1 1 K R} (z : X.IsStdZ S' c la) (le : S ⊆ S') (g) :
    Htpy R 0 (X.zeta S' c la (X.one S χ) ∘ tr X S χ g) (tr X S χ g ∘ X.zeta S' c la (X.one S χ)) := by
  have hk (v) (hv : v ∉ S) := Side.hecke_zeta z h.lev le (isOrd X h le_rfl h.lev) hv 1
  generalize X.zeta S' c la (X.one S χ) = Z at hk
  have one {g} (m : g ∈ latOne p S) : Htpy R 0 (Z ∘ tr X S χ g) (tr X S χ g ∘ Z) := .of_eq (by simp [tr_lat X h m])
  let H : Subgroup (GA K 1) :=
    { carrier := {g | Htpy R 0 (Z ∘ tr X S χ g) (tr X S χ g ∘ Z)}
      one_mem' := one (one_mem _)
      mul_mem' {g g'} a b := ((Htpy.right (isHom_tr X h g') a).trans (Htpy.left (isHom_tr X h g) b :)).congr (by simp [tr_tr X h])
      inv_mem' {g} a := ((Htpy.right (isHom_tr X h g⁻¹) a).left (isHom_tr X h g⁻¹)).symm.congr (by simp [tr_tr X h, tr_lat X h (one_mem _)]) }
  obtain ⟨x, rfl⟩ := RankOneMeasure.scl_surjective g
  refine LatticeCoefficients.mem_of_unif (S := S) (H.comap RankOneMeasure.scale₃) (fun x u => one ((RankOneMeasure.mem_latOne h.lev).2 u)) (fun v hv => (Subgroup.inv_mem_iff _).1 ?_) x
  have e := LatticeCoefficients.diag_det (RankOneMeasure.scale₃ (unif v)⁻¹)
  rw [RankOneMeasure.det_scalar₂] at e
  exact (hk v hv).congr (by simp [hecke_eq X h hv, e, neg_add_eq_sub])
theorem chg_zeta {c : Ker 1 1 K R} (z : X.IsStdZ S c la) {φ : R →+* R'} (e : ∀ x, φ (χ (part S x)) = χ' (part S x)) (x) :
    chg X S χ φ χ' (X.zeta S c la _ x) = X.zeta S (φ ∘ c ·) (φ ∘ la) _ (chg X S χ φ χ' x) := 
  (z.change (isOrd X h le_rfl h.lev) (isOrd X (isRankOneCharacter_map h e) le_rfl h.lev) (isChange X h e) (isChange X h e) x).symm.trans <| by
    rw [show (φ ∘ stdTest : Mat K 1 1 → R') = stdTest by ext; simp [stdTest]]; rfl

omit h in
theorem isRed {χ' : (Af K)ˣ →* (Cyc R q)ˣ} (h : Ok p S χ') (e : ∀ x, Cyc.aug R q (χ' (part S x)) = χ (part S x)) :
    IsRed R q (chg X S χ' (Cyc.aug R q).toRingHom χ) := by
  have h' := isRankOneCharacter_map h (φ := (Cyc.aug R q).toRingHom) e
  have eq (a : Cyc R q) (ℓ s) : chg X S χ' (Cyc.aug R q).toRingHom χ (a • gen X S χ' ℓ s) = Cyc.aug R q a • gen X S χ ℓ s := by
    rw [LinearMap.map_smulₛₗ, chg_gen X h e]; rfl
  refine ⟨X.valid_sys.isDifferentialGraded₂, X.valid_sys.isDifferentialGraded₂, projective X h, map_add _, LinearMap.map_smulₛₗ _, isHom_chg X h e,
    gen_ind X h' (fun a c s => ⟨_, (eq (algebraMap R _ a) c.out s).trans (by rw [AlgHom.commutes]; rfl)⟩)
      fun _ _ ⟨x, a⟩ ⟨y, b⟩ => ⟨x + y, by rw [map_add, a, b]⟩, fun x z => ?_⟩
  let N := LinearMap.range (LinearMap.lsmul _ (X.one S χ').Ch (per R q 0))
  have red (a : Cyc R q) (x) : algebraMap R (Cyc R q) (Cyc.aug R q a) • N.mkQ x = a • N.mkQ x := by
    obtain ⟨b, k⟩ := per_dvd a
    rw [← sub_eq_zero, ← sub_smul, k, ← map_smul, mul_smul]; exact (Submodule.Quotient.mk_eq_zero N).2 ⟨_, rfl⟩
  obtain ⟨F, hF⟩ := gen_lift X h' (fun c s => .mk' (fun a => algebraMap R (Cyc R q) a • N.mkQ (gen X S χ' c.out s)) fun _ _ => by rw [map_add, add_smul])
    (fun _ => by ext; simp [gen]) fun γ m c s a => by
      simp only [AddMonoidHom.mk'_apply]
      rw [mul_comm, map_mul, mul_smul, ← e, red, ← N.mkQ.map_smul, gen_move X h (ℓ := c.out) (by simpa)]
  have : ∀ x, N.mkQ x = F (chg X S χ' (Cyc.aug R q).toRingHom χ x) :=
    gen_ind X h (fun a c s => by rw [eq, hF, AddMonoidHom.mk'_apply, red, map_smul]) fun _ _ a b => by simp only [map_add, a, b]
  obtain ⟨y, k⟩ := (Submodule.Quotient.mk_eq_zero N).1 ((this x).trans (by rw [z, map_zero]))
  exact ⟨y, k.symm⟩

theorem zeta_cap (κ : X.KroneckerData R) (cl : IsClassFn S la) (ch : (p : R) = 0) (pow : ∃ e, q = p ^ (e + 1)) {τ : Chr q K} (sm : IsLocallyConstant (τ ∘ part S))
    {k : ℕ} {cap} (b : IsCap X S χ τ k cap) :
    Htpy R (-k) (X.zeta S (kernel κ 1 1) la (X.one S χ) ∘ cap) (cap ∘ X.zeta S (kernel κ 1 1) la (X.one S χ)) := by
  obtain ⟨χ', e, b⟩ := b
  have h' : Ok p S χ' := ⟨h.lev, by simpa only [map_natCast] using h.nil.map (algebraMap R (Cyc R q)), fun i =>
    .desc _ Units.val (by simpa only [Function.comp_def, e] using sm.comp₂ (h.smooth i) fun a b => (.single a b.val : Cyc R q)) Units.val_injective⟩
  have e' (x) : Cyc.aug R q (χ' (part S x)) = χ (part S x) := by simp [e, Cyc.aug]
  obtain ⟨κ', hκ⟩ := exists_kernel_eq_map κ (IsScalarTower.toAlgHom ℤ_[p] R (Cyc R q))
  have z : X.IsStdZ S (kernel κ' 1 1) (algebraMap R _ ∘ la) := Side.isStdZ h.lev h'.nil (isKernel κ' 1 1)
    ⟨cl.smooth.comp _, fun x u => congrArg (algebraMap R _) (cl.princ x u), fun x u m => congrArg (algebraMap R _) (cl.unram x u m)⟩
  rw [← zero_sub]
  refine (isRed X h' e').iteratedBockstein_natural_up_to_homotopy ⟨p, Fact.out, ch, pow⟩ (isRed X h' e') b b (z.isHom (isOrd X h' le_rfl h.lev)) .zero
    fun x => (chg_zeta X h' z e' x).trans ?_
  simp only [Function.comp_def, hκ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IsScalarTower.coe_toAlgHom', AlgHom.commutes]; rfl
end

variable (h : Ok p S (1 : (Af K)ˣ →* Rˣ))
include h

theorem mass_gen (ℓ s) : mass R X S (gen X S 1 ℓ s) = if s.length = 1 then 1 else 0 := Lat.mass_ind ℓ s
theorem massAt_gen (c) (ℓ : GA K 1) (s) : massAt R X S c (gen X S 1 ℓ s) = if s.length = 1 ∧ (ℓ : Pic X S) = c then 1 else 0 := by
  refine .trans ?_ (desc_gen X h (θ := fun (ℓ : GA K 1) s => if s.length = 1 ∧ (ℓ : Pic X S) = c then (1 : R) else 0)
    ⟨by simp, fun γ ℓ ℓ' s e => by simp [(pic_eq X).2 ⟨γ, e⟩]⟩ ℓ s)
  rw [massAt]; congr 2; ext s f
  by_cases k : s.length = 1 <;> simp [pair, k]

variable {X} in
def LatticeCoefficients.Dens (μ : (X.one S (1 : (Af K)ˣ →* Rˣ)).Ch →ₗ[R] R) (m : GA K 1 → R) : Prop := ∀ ℓ s, μ (gen X S 1 ℓ s) = if s.length = 1 then m ℓ else 0

namespace LatticeCoefficients.Dens
variable {X} {μ : (X.one S (1 : (Af K)ˣ →* Rˣ)).Ch →ₗ[R] R} {m : GA K 1 → R} (k : Dens μ m)
include k

theorem map_d : ∀ x, μ (d x) = 0 := gen_ext X h (μ ∘ₗ Sys.D _) 0 fun ℓ s => by
  rw [LinearMap.comp_apply, Sys.D_apply, d_gen X h, ArtinSoluble.Z.K.map_cob]
  by_cases l : s.length = 2
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 l
    simp [ArtinSoluble.Z.K.cob_cons, k ℓ]
  · exact (ArtinSoluble.Z.K.cob_congr fun t _ _ => (k ℓ t).trans (if_neg (by omega))).trans ArtinSoluble.Z.K.cob_zero

theorem deg {i : ℤ} (hi : i ≠ 0) {x} (hx : x ∈ DifferentialGrading.X i) : μ x = 0 := by
  have lin := (X.one S (1 : (Af K)ˣ →* Rˣ)).isCo_of.lin
  refine Sys.mem_of_deg μ (S := ⊥) (fun s => ps_ind X h (fun r ℓ l => ?_) fun f a g b u v l => ?_) hx
  · rw [(lin s).smul _ _ (delta_mem X h ℓ), ← gen, map_smul, k, if_neg (by omega), smul_zero]; rfl
  · rw [(lin s).add f a g b, map_add]; exact add_mem (u l) (v l)

theorem zeta {c : Ker 1 1 K R} (z : X.IsStdZ S c la) {a : R} (e : ∀ g, μ (tr X S 1 g (X.zeta S c la _ (gen X S 1 1 [default]))) = a) :
    ∀ x, μ (X.zeta S c la _ x) = a * mass R X S x := by
  have hom : IsHom 0 (X.zeta S c la _) := z.isHom (isOrd X h le_rfl h.lev)
  refine gen_ext X h (μ ∘ₗ X.zeta S c la _) (a • mass R X S) fun ℓ s => ?_
  rw [LinearMap.comp_apply, LinearMap.smul_apply, mass_gen X h]
  split_ifs with l
  swap
  · rw [smul_zero]; exact k.deg h (by omega) (hom.deg (Sys.of_mem (n := s.length - 1) (by omega)))
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 l
  obtain ⟨H, -, t⟩ := zeta_tr X h z le_rfl ℓ⁻¹
  have t := congrArg μ (t (gen X S 1 1 [default]))
  have u := k.map_d h (X.zeta S c la _ (gen X S 1 ℓ [default, v]))
  have nil : gen X S (1 : (Af K)ˣ →* Rˣ) 1 [] = 0 := Sys.of_nil
  simp [hom.comm, d_gen X h, ArtinSoluble.Z.K.cob_cons, sub_eq_zero] at u
  simpa [k.map_d h, d_gen X h, tr_gen X h, ArtinSoluble.Z.K.cob_cons, nil, sub_eq_zero, e, u] using t

end LatticeCoefficients.Dens

theorem mass_d (x) : mass R X S (d x) = 0 := Dens.map_d h (mass_gen X h) x
theorem mass_deg {i : ℤ} (hi : i ≠ 0) {x} (m : x ∈ DifferentialGrading.X i) : mass R X S x = 0 := Dens.deg h (mass_gen X h) hi m
theorem mass_tr (g x) : mass R X S (tr X S 1 g x) = mass R X S x := 
  gen_ext X h (mass R X S ∘ₗ tr X S 1 g) _ (by simp [tr_gen X h, mass_gen X h]) x
theorem LatticeCoefficients.massAt_tr (c) (g : GA K 1) (x) : massAt R X S c (tr X S 1 g x) = massAt R X S (g * c) x :=
  gen_ext X h (massAt R X S c ∘ₗ tr X S 1 g) _ (by simp [tr_gen X h, massAt_gen X h, inv_mul_eq_iff_eq_mul]) x

theorem LatticeCoefficients.desc_zeta {c : Ker 1 1 K R} (z : X.IsStdZ S c la) {η : _ → _ → R} (co : (X.one S (1 : (Af K)ˣ →* Rˣ)).IsCo η) (s) :
    Sys.desc _ η (X.zeta S c la _ (gen X S 1 1 s)) = X.zetaCo S (cong p K 1) (cong p K 1) stdTest c la η s fun a => if a ∈ latOne p S then 1 else 0 := by
  obtain ⟨a, b⟩ := z.isCo (isOrd X h le_rfl h.lev) co
  refine (LinearMap.congr_fun b _).symm.trans ((a.desc_of (delta_mem X h 1)).trans (congrArg _ ?_))
  ext; simp [delta]

theorem LatticeCoefficients.exists_sum (h' : Ok p S' (1 : (Af K)ˣ →* Rˣ)) (le : S ⊆ S') : ∃ φ, (X.one S (1 : (Af K)ˣ →* Rˣ)).IsMap (X.one S' 1) id id (locOp S' φ) ∧
    ∀ ℓ, locOp S' φ (delta X S 1 ℓ) = delta X S' 1 ℓ := by
  have mono {a b : GA K 1} (e : lt p S a = lt p S b) : lt p S' a = lt p S' b :=
    lt_eq.2 ((LatticeCoefficients.mem_latOne X h'.lev).2 fun v n => (LatticeCoefficients.mem_latOne X h.lev).1 (lt_eq.1 e) v fun m => n (le m))
  have e {f : GA K 1 → R} (m : f ∈ X.ps R S fun _ => (1 : (Af K)ˣ →* Rˣ)) (a) :
      locOp S' (pair X S 1 (delta (R := R) X S' 1 · 1)) f a = pair X S 1 (delta X S' 1 · a) f := by
    refine finsum_eq_of_bijective (lt p S a * ·) (Group.mulLeft_bijective _) fun x => ?_
    simp only [delta_eq, mono (show lt p S (lt p S a * x).out = lt p S (a * x.out) by simp), map_mul, map_one, mul_eq_left]
    split_ifs with k
    · have one : lt p S (part S'ᶜ x.out) = 1 := lt_eq_one.2 (Lat.of_cong (lt_eq_one.1 k))
      have := congrArg (lt p S) (part_mul_compl S' x.out)
      rw [map_mul, one, mul_one] at this
      simpa using LatticeCoefficients.ps_eq X m (ℓ := a * part S' x.out) (a := (lt p S a * x).out) (by simp [this])
    · simp
  have dl (ℓ) : locOp S' (pair X S 1 (delta (R := R) X S' 1 · 1)) (delta (R := R) X S 1 ℓ) = delta X S' 1 ℓ :=
    funext fun a => (e (delta_mem X h ℓ) a).trans (pair_delta X fun b k => congrFun (delta_congr X (mono k)) a)
  refine ⟨_, isMap X h h' rfl ⟨fun f a g b => ?_, fun r f a => ?_⟩ 1 (by simpa only [one_mul] using dl), dl⟩ <;> ext x
  · rw [Pi.add_apply, e a, e b, e (add_mem a b), (pair_lin X _).add f a g b]
  · rw [Pi.smul_apply, e a, e (Submodule.smul_mem _ r a), (pair_lin X _).smul r f a]

theorem mass_zeta (κ : X.KroneckerData R) (lev : IsLev p S') (le : S ⊆ S') (cl : IsClassFn S' la) (x) :
    mass R X S (X.zeta S' (kernel κ 1 1) la _ x) = zetaOne κ S' la * mass R X S x := by
  have h' : Ok p S' (1 : (Af K)ˣ →* Rˣ) := ⟨lev, h.nil, fun _ => .const 1⟩
  have z := Side.isStdZ lev h.nil (isKernel κ 1 1) cl
  obtain ⟨φ, m, e⟩ := exists_sum X h h' le
  have k : ∀ x, mass R X S x = mass R X S' (Sys.map _ _ id (locOp S' φ) x) := gen_ext X h _ (mass R X S' ∘ₗ Sys.map _ _ id (locOp S' φ)) fun ℓ s => by
    rw [mass_gen X h, LinearMap.comp_apply, gen, m.map_of (delta_mem X h ℓ), e, ← gen, mass_gen X h', List.map_id]
  rw [k, k]
  refine (congrArg _ (LinearMap.congr_fun (z.natural (isOrd X h le lev) (isOrd X h' le_rfl lev) le_rfl m m) x)).symm.trans ?_
  exact Dens.zeta h' (mass_gen X h') z (fun g => (mass_tr X h' ..).trans (desc_zeta X h' z Lat.isCo_mass _)) _

theorem LatticeCoefficients.massAt_point (κ : X.KroneckerData R) (cl : IsClassFn S la) {ι : (Af K)ˣ →* Pic X S} (hι : ∀ a : GA K 1, ι (X.cls a) = a) (c) :
    massAt R X S c (X.zeta S (kernel κ 1 1) la _ (gen X S 1 1 [default])) = zetaOne κ S fun x => if ι x = c then la x else 0 := by
  rw [massAt, desc_zeta X h (Side.isStdZ h.lev h.nil (isKernel κ 1 1) cl), zetaOne, Side.zetaCo, Side.zetaCo]
  · have : X.zetaKernel S (cong p K 1) stdTest (fun x => if ι x = c then la x else 0) (fun a => if a ∈ latOne p S then (1 : R) else 0) = fun z =>
        @ite _ (z.1 ∈ {a : GA K 1 | (a : Pic X S) = c}) (Classical.propDecidable _)
          (X.zetaKernel S (cong p K 1) stdTest la (fun a => if a ∈ latOne p S then 1 else 0) z) 0 := by
      ext z
      have one {a : GA K 1} (m : a ∈ latOne p S) : (a : Pic X S) = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_left m)
      by_cases k : (z.1 : Pic X S) = c
      · refine .trans (finsum_congr fun x => ?_) (if_pos k).symm
        by_cases m : x.out ∈ latOne p S <;> simp [m, hι, k, one]
      · refine .trans (finsum_eq_zero_of_forall_eq_zero fun x => ?_) (if_neg k).symm
        by_cases m : x.out ∈ latOne p S <;> simp [m, hι, k, one]
    rw [this, transfer_ite X fun s => (isKernel κ 1 1).supp s ∅ trivial ⟨isCompact_empty, isOpen_empty, by simp⟩ (by simp)]
    simp only [Set.indicator_apply, Set.mem_setOf_eq]
  · convert isCo_pair X h (θ := fun (ℓ : GA K 1) s => if s.length = 1 ∧ (ℓ : Pic X S) = c then (1 : R) else 0)
      ⟨by simp, fun γ ℓ ℓ' s e => by simp [(pic_eq X).2 ⟨γ, e⟩]⟩ using 1
    ext s f
    by_cases k : s.length = 1 <;> simp [pair, k]

theorem massAt_zeta (κ : X.KroneckerData R) (ch : (p : R) = 0) (pic : ∃ m, ¬ p ∣ m ∧ ∀ x : (Af K)ˣ, ∃ a, IsSUnit S (x ^ m * princ a)) (po : IsPolar p S la) :
    ∃ a : R, ∀ c x, massAt R X S c (X.zeta S (kernel κ 1 1) la _ x) = a * mass R X S x := by
  obtain ⟨ι, hι⟩ : ∃ ι : (Af K)ˣ →* Pic X S, ∀ a : GA K 1, ι (X.cls a) = a := ⟨(QuotientGroup.mk' _).comp (X.nat.comp RankOneMeasure.scale₃),
    fun a => congrArg QuotientGroup.mk ((congrArg X.nat (RankOneMeasure.scalar_det₂ _)).trans (X.nat_nat a))⟩
  have onto (x) : ∃ a : GA K 1, X.cls a = x := ⟨X.nat (RankOneMeasure.scale₃ x), by rw [cls_nat, RankOneMeasure.det_scalar₂]⟩
  have un {x} (u : IsSUnit S x) : ι x = 1 := by
    obtain ⟨a, rfl⟩ := onto x
    exact (hι a).trans ((QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_left ((LatticeCoefficients.mem_latOne X h.lev).2 u)))
  have pr (u) : ι (princ u) = 1 := by
    rw [← RankOneMeasure.det_scalar₂ u, ← X.cls_emb, hι]; exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_right ⟨_, rfl⟩)
  have op : IsOpen (ι.ker : Set (Af K)ˣ) := Subgroup.isOpen_of_mem_nhds (g := 1) _ <| Filter.mem_of_superset
    (((ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂.preimage Units.continuous_val).inter (ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂.preimage Units.continuous_coe_inv)).mem_nhds
      (by simp)) fun x m => un (isSUnit_of_mem S m.1 m.2)
  have lc : IsLocallyConstant ι := IsLocallyConstant.iff_isOpen_fiber_apply.2 fun x => by
    convert op.preimage (continuous_mul_const x⁻¹) using 1; ext y; simp [mul_inv_eq_one]
  obtain ⟨m, hm, pic⟩ := pic
  obtain ⟨k, pro⟩ := po.pro
  have ord (x) : ι x ^ m = 1 := (pic x).elim fun a u => by simpa [pr] using un u
  have key (c) : (zetaOne κ S fun x => if ι x = c then la x else 0) = zetaOne κ S fun x => if ι x = 1 then la x else 0 := by
    obtain ⟨y, e⟩ : ∃ y, ι (y ^ p ^ k) = c := by
      obtain ⟨t, e⟩ := exists_pow_eq_self_of_coprime ((((Fact.out : p.Prime).coprime_iff_not_dvd.2 hm).pow_left k).coprime_dvd_right
        (orderOf_dvd_of_pow_eq_one (ord (X.cls c.out))))
      exact ⟨X.cls c.out ^ t, by rw [pow_right_comm, map_pow, map_pow, e, hι, QuotientGroup.out_eq']⟩
    refine (zetaOne_translate κ h.lev ch ⟨lc.comp₂ po.cls.smooth fun a b => if a = c then b else 0, by simp [pr, po.cls.princ], fun x u hu => ?_⟩
      (fun x u => ?_) (g := y ^ p ^ k) hm fun x => ?_).symm.trans (by simp only [map_mul, e, pro, mul_eq_right])
    · simp [po.cls.unram x u hu, un (x := part Sᶜ u) fun v n => by simp [valuation_part, hu v n]]
    · have {T} (l : T ⊆ S) : ι (part T u) = 1 := un fun v n => by rw [valuation_part, if_neg fun m => n (l m)]
      by_cases e : ι x = c
      · exact (finsum_mem_congr rfl fun T l => by simp [this l, e]).trans (po.kills x u)
      · exact finsum_mem_of_eqOn_zero fun T l => by simp [this l, e]
    · simp only [map_mul, map_pow ι _ m, ord, mul_one]; rw [pow_right_comm, pro]
  exact ⟨_, fun c => Dens.zeta h (fun ℓ s => (massAt_gen X h c ℓ s).trans (ite_and ..)) (Side.isStdZ h.lev h.nil (isKernel κ 1 1) po.cls)
    fun g => (massAt_tr X h ..).trans ((massAt_point X h κ po.cls hι _).trans (key _))⟩

end ArtinAllFields.Zeta.RankOneChains
