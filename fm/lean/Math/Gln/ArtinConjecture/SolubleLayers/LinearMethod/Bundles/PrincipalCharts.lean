import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.SelmerModules
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.PrincipalSliceForms
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.Main
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Function Charts R.Setting IsLocalRing
open Rep (BoundaryRing boundaryRingReduction)

theorem BundleSplitting.mem_val {A K ι : Type} [CommRing A] [Field K] [Fintype ι] [DecidableEq ι] {c : ι → ι} {w : (ι → ι ⊕ ι) → K} (h : IsLagrangianPlucker c w) {V : ValuationSubring K}
    {j : A →+* K} (m : ∀ a, j a ∈ V) {d : Finset ι → A} (e : ∀ J, w (sel J) = j (d J)) (a) : w a ∈ V := by
  obtain ⟨y, e⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V)).1 (isIntegral_of_isLagr h (algebraMap V K) (fun J => ⟨⟨_, m _⟩, (e J).symm⟩) a)
  exact e ▸ y.2

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} [X.Principal] {F : Forms D.toR (BoundaryRing D X.Λ)} {L B : D.Layer} {Q Q' : Finset D.Probe}
  {x : PrimeSpectrum (BoundaryRing D X.Λbar)}

theorem BundleSplitting.both_mem {A K ι P : Type} [CommRing A] [Field K] [Fintype ι] [DecidableEq ι] [Fintype P] {c : ι → ι} {lab : ι → P} (f : A →+* K) (two : IsUnit (2 : A))
    {w : Pair ι K} (os : ∀ m, orbitSum₂ c lab m (both w) ∈ Set.range f) {Y} {Ω : _ → A} {t z} (e : tensor w Y = t • (f ∘ Ω)) (hz : f z * (t * t) = 1)
    (as : ∀ s, ¬ Sym.Triv s → ∃ a b, IsUnit (Ω a * Ω b - Sym.act c lab s Ω a * Sym.act c lab s Ω b)) (a b) : both w a * both w b ∈ Set.range f := by
  classical
  let := f.toAlgebra
  let 𝒜 := Algebra.adjoin A (Set.range fun a s => Sym.act c lab s (both w) a)
  have m (a) : (fun s => Sym.act c lab s (both w) a) ∈ 𝒜 := Algebra.subset_adjoin ⟨a, rfl⟩
  have mt (a) : (fun s => Sym.act c lab s (tensor w Y) a) ∈ 𝒜 := by
    simp only [Sym.act, monomialTensorAction, tensor, Finset.mul_sum, mul_smul_comm]
    rw [← Finset.sum_fn]
    refine sum_mem fun σ _ => 𝒜.zsmul_mem (x := fun s => _) ((congrArg (· ∈ 𝒜) (funext fun s => ?_)).mp (m (a ∘ σ.out))) _
    rw [← Equiv.prod_comp σ.out]; rfl
  have tr {s} (h : Sym.Triv s) (v : (ι ⊕ ι → _) → K) (a b) : Sym.act c lab s v a * Sym.act c lab s v b = v a * v b := by
    obtain ⟨x, hx⟩ := h.act c lab
    simp only [hx, Pi.smul_apply, smul_eq_mul]; rw [mul_mul_mul_comm, sign_mul_self, one_mul]
  have this (s : {s : Sym P // ¬ Sym.Triv s}) : ∃ g ∈ 𝒜, g s = 0 ∧ ∃ u, IsUnit u ∧ ∀ s, Sym.Triv s → g s = f u := by
    obtain ⟨a, b, u⟩ := as s s.2
    refine ⟨fun r => Sym.act c lab r (f ∘ Ω) a * Sym.act c lab r (f ∘ Ω) b - f (Sym.act c lab s Ω a * Sym.act c lab s Ω b),
      𝒜.sub_mem (x := fun r => _) ((congrArg (· ∈ 𝒜) (funext fun r => ?_)).mp (𝒜.smul_mem (mul_mem (mt a) (mt b)) z)) (𝒜.algebraMap_mem _), by simp [Sym.act_map], _, u, fun r h => by simp [tr h]⟩
    change f z * _ = _
    simp only [e, Sym.act_smul, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; rw [mul_mul_mul_comm, ← mul_assoc, hz, one_mul]
  choose g mg g0 u hu g1 using this
  obtain ⟨y, (hy : f y = _)⟩ := sum_mem_bot_of_orbitSum (R := A) os (mul_mem (𝒜.prod_mem (t := .univ) fun s _ => mg s) (mul_mem (m a) (m b)))
  let H : Subgroup (Sym P) := .ofDiv {s | Sym.Triv s} ⟨1, rfl, 1, fun _ => rfl⟩ fun _ ⟨a, d, b⟩ _ ⟨a', d', b'⟩ => ⟨by simp [a, a'], d * d', by simp [b, b']⟩
  have un : IsUnit (Nat.card {s : Sym P // Sym.Triv s} : A) := isUnit_of_dvd_unit (Nat.cast_dvd_cast H.card_subgroup_dvd_card) (by simp [two, two.pow])
  obtain ⟨v, hv⟩ := (un.mul (IsUnit.prod_univ_iff.2 hu)).exists_left_inv
  rw [Finset.sum_congr rfl (g := fun s => if Sym.Triv s then f (∏ s, u s) * (both w a * both w b) else 0) fun s _ => by
    split_ifs with h
    · simp [g1 _ s h, tr h]
    · exact mul_eq_zero_of_left ((Finset.prod_apply ..).trans (Finset.prod_eq_zero (f := (g · s)) (Finset.mem_univ _) (g0 ⟨s, h⟩))) _,
    ← Finset.sum_filter, Finset.sum_const, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← smul_mul_assoc, ← map_nsmul, nsmul_eq_mul] at hy
  exact ⟨v * y, by rw [map_mul, hy, ← mul_assoc, map_mul_eq_one f hv, one_mul]⟩

theorem BundleSplitting.fibre_symmetry_descends {C : Data X} {y} (h : C.HasAsymmetricFibre B Q y) (sf : L.Safe) (m : L ∈ R.Cube.layers B Q (R.Cube.harmlessSet y)) :
    ∃ Y a Ω, Fits L.r Y ∧ UnitAt y (C.ρ (tensor (C.w L Q) Y a)) ∧ tensor (C.wK L Q) Y = tensor (C.wK L Q) Y a • (C.f y ∘ Ω) ∧
      ∀ s, ¬ Sym.Triv s → ∃ a b, IsUnit (Ω a * Ω b - Sym.act (cPl L Q) (under le_top) s Ω a * Sym.act (cPl L Q) (under le_top) s Ω b) := by
  have k := h.case sf m.2.1
  have G := C.good k
  obtain ⟨Z, u₀⟩ := C.exists_unit h.1
  obtain ⟨Y, a, f, zo, u⟩ := u₀.up h.1 subset_rfl ⟨sf, k.2, h.suff.inU, h.suff.simple⟩ m
  obtain ⟨Ω, one, -, -, eq⟩ := C.exists_model h.1 m.1 k f u
  have n := (C.tensorK Y a).trans_ne (C.i_ne (C.ne_zero u))
  have e : tensor (C.wK L Q) Y = tensor (C.wK L Q) Y a • (C.f y ∘ Ω) := funext fun b => by rw [C.tensorK, C.tensorK, eq b, map_mul]; rfl
  refine ⟨Y, a, Ω, f, u, e, fun s => not_imp_comm.1 fun H => h.triv s fun v hv => ?_⟩
  let π := (Data.fib y).toRingHom.comp ((X.reduction D.Γ).red y)
  obtain ⟨c, fix⟩ : ∃ c : y.asIdeal.ResidueField, π ∘ Ω = c • (π ∘ Sym.act (cPl L Q) (under le_top) s Ω) := ⟨π (Sym.act (cPl L Q) (under le_top) s Ω a), funext fun b => by
    have : π _ = 0 := (residue_eq_zero_iff _).2 fun k => H ⟨a, b, .of_map ((X.reduction D.Γ).red y) _ k⟩
    rwa [one, one_mul, map_sub, sub_eq_zero, map_mul] at this⟩
  rw [← Sym.act_map, Sym.act_eq, smul_smul] at fix
  have one : π (Ω a) = 1 := by rw [one, map_one]
  obtain ⟨n₁, n₂⟩ := mul_ne_zero_iff.1 ((congrFun fix a).symm.trans_ne (one.trans_ne one_ne_zero))
  have pull {x b} (hx : C.f y ∘ x ∈ flag (C.wK B Q) true) (nb : π (Ω b) ≠ 0) : (π ∘ x) ∘ two (under m.1) ∈ cut Y (π ∘ Ω) b true := by
    refine map_mem_cut (v := x ∘ _) π ((map_mem_cut_iff (C.f_inj y)).1 ?_)
    rw [← cut_smul n.isUnit, ← e, ← flag_eq_cut G.vec G.rank f (by rw [e]; exact mul_ne_zero n ((map_ne_zero_iff _ (C.f_inj y)).2 (ne_zero_of_map nb)))]
    exact G.flag_pull m.1 _ _ hx
  have su := (u₀.hasChart h.1 le_rfl h.self true).surj
  obtain ⟨Y₀, a₀, f₀, -, u₀⟩ := u₀
  obtain ⟨Ω₀, one₀, alt, e₀, eq₀⟩ := C.exists_model h.1 le_rfl h.self f₀ u₀
  have ua : IsUnit (Ω₀ a₀) := one₀ ▸ isUnit_one
  have tr := C.mem_cut_iff h.1 f₀ (Ω := (X.reduction D.Γ).red y ∘ Ω₀) (C.ne_zero u₀) (funext fun b => by rw [C.tensorκ, eq₀ b, map_mul, C.rho_apply_eq_loc_reduction]; rfl) (ua.map _) (Data.fib y) true
  obtain ⟨x, hx, rfl⟩ := alt.exists_lift ua (g := π) (residue_surjective.comp ((X.reduction D.Γ).red_surjective y)) ((tr v).2 hv)
  have mv := mono_mem_cut (a := a) _ (flipCoef (Sym.gauge _ (under le_top) s) s.2.1) (pull ((e₀ _).ge (map_mem_cut _ hx)) (right_ne_zero_of_mul n₂))
  rw [← cut_smul n₁.isUnit, ← fix, ← show Sym.gauge y.asIdeal.ResidueField (under le_top) s ∘ under m.1 = Sym.gauge _ (under le_top) s from
    funext fun z => by simp only [comp_apply, Sym.gauge, under_under], ← move_pull] at mv
  rw [← move_map] at mv ⊢
  generalize move (cPl B Q) _ s.2.1 x = x at mv
  obtain ⟨x', hx', ag⟩ := su x
  rw [show π ∘ x = π ∘ x' from ?_]
  · exact (tr _).1 (map_mem_cut π ((map_mem_cut_iff (C.f_inj y)).1 ((e₀ _).le hx')))
  have su : Surjective (under (Q := Q) m.1) := surjective_id.prodMap (Layer.res_surjective _)
  have ne := one.trans_ne one_ne_zero
  refine funext ((su.sumMap su).forall.2 fun i => mul_right_cancel₀ ne (((mv i).trans (Finset.sum_congr rfl fun j hj => ?_)).trans (pull hx' ne i).symm))
  refine congrArg (π · * _) (ag _ ?_).symm
  obtain ⟨z, hz, e⟩ | ⟨z, n, -⟩ := (fin_amb_iff m.1 subset_rfl _ _).1 ((congrFun₂ zo true (a j)).mp ⟨j, (Finset.mem_filter.1 hj).2, rfl⟩)
  · rw [← e]; cases z <;> exact hz
  · exact (n z.1.2).elim

theorem BundleSplitting.exists_place (A : Type) [CommRing A] [IsDomain A] [IsLocalRing A] : ∃ (K κ : Type) (_ : Field K) (_ : Field κ) (V : ValuationSubring K)
    (o : A →+* V) (ρ : V →+* κ), IsAlgClosed K ∧ IsAlgClosed κ ∧ Injective o ∧ ∀ a, ρ (o a) = 0 ↔ ¬ IsUnit a := by
  obtain ⟨V, m, l⟩ := exists_factor_valuationRing (algebraMap A (AlgebraicClosure (FractionRing A)))
  exact ⟨_, AlgebraicClosure (ResidueField V), _, inferInstance, V, (algebraMap A _).codRestrict V m, (algebraMap _ _).comp (residue V), inferInstance, inferInstance,
    fun a b e => IsFractionRing.injective A _ ((algebraMap (FractionRing A) (AlgebraicClosure (FractionRing A))).injective (congrArg Subtype.val e)),
    fun a => by rw [RingHom.comp_apply, map_eq_zero, residue_eq_zero_iff]; exact not_congr ⟨l.1 a, .map _⟩⟩

theorem Imports.rimData (I : Imports F) : Nonempty (BoundaryRingData F) := by
  obtain ⟨K, κ, _, _, V, o, ρ, _, _, oi, hρ⟩ := BundleSplitting.exists_place ((boundaryRingReduction X).O ⊥)
  let j := V.subtype.comp (o.comp (algebraMap (BoundaryRing D X.Λ) _))
  have ji : Injective j := Subtype.val_injective.comp (oi.comp ((boundaryRingReduction X).algebraMap_injective ⊥))
  have tr (a : Iwasawa X.Λ D.Γ) : Rep.toBoundaryRing X (algebraMap _ _ a) = algebraMap (BoundaryRing D X.Λ) _ (algebraMap _ _ a) := Reduction.map_algebraMap ..
  have ti : Injective (Rep.toBoundaryRing X) := (injective_iff_map_eq_zero _).2 fun z => not_imp_not.1 fun n => by
    obtain ⟨n, t, rfl, u⟩ := Reduction.exists_eq_pow_mul _ _ n
    rw [map_mul, map_pow, tr]
    exact mul_ne_zero (pow_ne_zero _ ((boundaryRingReduction X).localCompletion_uO_ne_zero ⊥)) (((Reduction.isUnit_bot_iff _ t).2 u).map _).ne_zero
  have : CharZero (Iwasawa X.Λ D.Γ) := (Iwasawa.aug X.Λ D.Γ).toRingHom.charZero
  have : CharZero K := charZero_of_injective_ringHom (f := V.subtype.comp (o.comp ((Rep.toBoundaryRing X).comp (algebraMap (Iwasawa X.Λ D.Γ) _))))
    (Subtype.val_injective.comp (oi.comp (ti.comp (Reduction.algebraMap_injective _ ⊥))))
  have z (a) : ρ (o (algebraMap _ _ a)) = 0 ↔ (boundaryRingReduction X).π a = 0 := (hρ _).trans ((boundaryRingReduction X).isUnit_algebraMap_iff ⊥ a).not_left
  obtain ⟨g, hg⟩ : ∃ g : BoundaryRing D X.Λbar →+* κ, ∀ a, g ((boundaryRingReduction X).π a) = ρ (o (algebraMap _ _ a)) :=
    ⟨(boundaryRingReduction X).π.liftOfSurjective (boundaryRingReduction X).surj ⟨ρ.comp (o.comp (algebraMap _ _)), fun a => (z a).2⟩, RingHom.liftOfRightInverse_comp_apply _ _ _ _⟩
  have gi : Injective g := (injective_iff_map_eq_zero _).2 ((boundaryRingReduction X).surj.forall.2 fun a h => (z a).1 (hg a ▸ h))
  let := (g.comp (algebraMap (Iwasawa X.Λbar D.Γ) _)).toAlgebra
  obtain ⟨N, h⟩ := I.solved
  obtain ⟨lam, w, ne, h⟩ := h K j ji
  have this (L : D.Layer) (Q) (s : L.Safe) (k : L.Splits Q) : ∃ v : Pair (L.Places Q) V, (fun t => V.subtype ∘ v t) = w L Q :=
    ⟨fun t a => ⟨_, BundleSplitting.mem_val (j := j) (V := V) ((h L Q s k).1.isLagrangianPlucker_of_solves t) (fun _ => (o _).2) ((h L Q s k).1.form t) a⟩, rfl⟩
  choose! v hv using this
  replace hv {L : D.Layer} {Q} (s k) : Lifts.map v V.subtype L Q = w L Q := hv L Q s k
  have re := I.residual κ ⟨g, fun _ => rfl⟩ gi
  rw [show RingHom.comp _ (boundaryRingReduction X).π = ρ.comp (o.comp (algebraMap _ _)) from RingHom.ext hg] at re
  refine ⟨{
    K, O := V, κ, o := o.comp (Rep.toBoundaryRing X), i := V.subtype, ρ, o_inj := oi.comp ti, i_inj := Subtype.val_injective
    inj := gi.comp ((injective_iff_map_eq_zero (algebraMap (Iwasawa X.Λbar D.Γ) (BoundaryRing D X.Λbar))).2 fun _ h => (Rep.under_bot (X := X)).le h)
    ρ_o := fun a => by rw [RingHom.comp_apply, tr, ← hg, Rep.boundaryRing_pi_algebraMap]; rfl
    F := F.map (o.comp (algebraMap _ _))
    drops := fun s k => (I.drops s k).imp fun c h => ⟨h.1, fun t J => by simp only [Forms.map_lay, h.2, RingHom.comp_apply, map_mul, tr]⟩
    residual := re, w := v, lam, lam_ne := fun e => ne (by simp [e]), solves := fun {L Q} s k => ?_, N, 𝔸 := .range j
    rational := fun s k n => by simp only [hv s k, RingHom.comp_apply, tr]; exact (h _ _ s k).2 n
    o' := o, o'_inj := oi, o_eq := rfl, F_eq := rfl, 𝔸_eq := rfl }⟩
  have S := (h L Q s k).1
  constructor <;> rw [hv s k]
  exacts [S.1, S.2, S.3, fun t B le => hv (s.mono le) (k.mono le) ▸ S.pull t B le, fun t Q' le => hv s (k.subset le) ▸ S.drop t Q' le, S.block]

variable (F L Q x) in
def BundleSplitting.IsPrincipalChart (J : Bool → Finset (L.Places Q)) : Prop := ∀ t, IsUnit (algebraMap _ ((boundaryRingReduction X).O x) (F.lay L Q t (J t)))

theorem BundleSplitting.IsPrincipalChart.bot {J} (h : IsPrincipalChart F L Q x J) : IsPrincipalChart F L Q ⊥ J := fun t =>
  ((boundaryRingReduction X).spec (bot_le (a := x))).commutes (F.lay L Q t (J t)) ▸ (h t).map _

namespace BoundaryRingData
open BundleSplitting
variable (C : BoundaryRingData F)

variable (x) in
def chartRingHom₃ : (boundaryRingReduction X).O x →+* C.O := C.o'.comp ((boundaryRingReduction X).spec bot_le).toRingHom
variable (x) in
def fx : (boundaryRingReduction X).O x →+* C.K := C.i.comp (C.chartRingHom₃ x)

theorem fx_injective : Injective (C.fx x) := C.i_inj.comp (C.o'_inj.comp ((boundaryRingReduction X).spec_injective _))
theorem fx_bot_eq_comp : C.fx ⊥ = C.i.comp C.o' := RingHom.ext fun z => congrArg (C.i.comp C.o') ((boundaryRingReduction X).spec_self z)
theorem ox_algebraMap_eq (a : BoundaryRing D X.Λ) : C.chartRingHom₃ x (algebraMap _ _ a) = C.o' (algebraMap _ _ a) := congrArg C.o' (AlgHom.commutes _ a)
variable (x) in
theorem lay_eq_ox_algebraMap (t J) : C.F.lay L Q t J = C.chartRingHom₃ x (algebraMap _ _ (F.lay L Q t J)) := by rw [C.F_eq, ox_algebraMap_eq]; rfl
variable (x) in
theorem form_eq (k : Case X L Q) (t J) : C.wK L Q t (Charts.sel J) = C.fx x (algebraMap _ _ (F.lay L Q t J)) := ((C.good k).form t J).trans (congrArg C.i (C.lay_eq_ox_algebraMap x t J))

variable (x) in
theorem exists_map : ∃ m : X.O (Rep.under x) →+* (boundaryRingReduction X).O x, ∀ z, C.chartRingHom₃ x (m z) = C.oy _ z := by
  obtain ⟨m, hm⟩ := (X.reduction D.Γ).exists_map (Rep.under x) (boundaryRingReduction X) x (algebraMap _ _) dvd_rfl fun a h => by rwa [Rep.boundaryRing_pi_algebraMap] at h
  have e (a) := (congrArg ((boundaryRingReduction X).spec bot_le) (hm a)).trans (AlgHom.commutes _ _)
  have : ((boundaryRingReduction X).spec bot_le).toRingHom.comp m = (Rep.toBoundaryRing X).comp ((X.reduction D.Γ).spec bot_le).toRingHom :=
    Reduction.hom_ext _ _ (.span {(boundaryRingReduction X).uO ⊥}) (Ideal.subset_span (e _))
      fun a => (e a).trans ((congrArg (Rep.toBoundaryRing X) (AlgHom.commutes _ a)).trans (Reduction.map_algebraMap ..)).symm
  exact ⟨m, fun z => by rw [Data.oy, C.o_eq]; exact congrArg C.o' (RingHom.congr_fun this z)⟩

theorem isUnit_of {z z' : (boundaryRingReduction X).O x} {c : C.κ} (u : UnitAt (Rep.under x) c) (u' : IsUnit z') (e : C.ρ (C.chartRingHom₃ x z) = c * C.ρ (C.chartRingHom₃ x z')) : IsUnit z := by
  obtain ⟨b, -, a, ha, k⟩ := u
  obtain ⟨m, hm⟩ := C.exists_map x
  have u := (((X.reduction D.Γ).isUnit_algebraMap _ (((X.reduction D.Γ).surj a).choose_spec.symm ▸ ha)).map m).mul u'
  obtain ⟨b, rfl⟩ := (X.reduction D.Γ).surj b
  rw [← sub_add_cancel (_ * z') (m (algebraMap _ _ b) * z)] at u
  refine isUnit_of_mul_isUnit_right ((isUnit_or_isUnit_of_isUnit_add u).resolve_left fun u => ((u.map (C.chartRingHom₃ x)).map C.ρ).ne_zero ?_)
  simp only [map_sub, map_mul, hm, C.oy_algebraMap_eq_o, C.ρ_o, ((X.reduction D.Γ).surj a).choose_spec, e, ← mul_assoc, k, sub_self]

theorem exists_inv (h : Bottom X B Q (Rep.under x)) (le : L ≤ B) (k : Case X L Q) {Y a} (f : Fits L.r Y) (u : UnitAt (Rep.under x) (C.ρ (tensor (C.w L Q) Y a))) :
    ∃ z, C.fx x z * (tensor (C.wK L Q) Y a * tensor (C.wK L Q) Y a) = 1 := by
  obtain ⟨z, hz⟩ := C.tensor_mul_mem h le k f a a
  obtain ⟨m, hm⟩ := C.exists_map x
  obtain ⟨v, e⟩ := (C.isUnit_of (z := m z) (u.mul u) isUnit_one (by simp only [hm, hz, map_mul, map_one, mul_one])).exists_left_inv
  exact ⟨v, by rw [C.tensorK, ← map_mul, ← hz, ← hm]; exact map_mul_eq_one (C.fx x) e⟩

include C in
theorem exists_principal_chart (h : Bottom X B Q (Rep.under x)) : ∃ J, IsPrincipalChart F B Q x J := by
  obtain ⟨_, Y, a, f, -, u⟩ := C.exists_unit h
  obtain ⟨z, e⟩ := C.exists_inv h le_rfl h.self f u
  obtain ⟨V, m, l⟩ := exists_factor_valuationRing (C.fx x)
  have lag := (C.solves h.self.1 h.self.2).isLagrangianPlucker_of_solves
  let w : Pair (B.Places Q) V := fun t a => ⟨C.wK B Q t a, mem_val (lag t) m (C.form_eq x h.self t) a⟩
  rw [show tensor (C.wK B Q) Y = _ from tensor_map V.subtype w Y, ← mul_assoc] at e
  have ne : tensor (fun t => residue V ∘ w t) Y a ≠ 0 := by
    rw [tensor_map]; exact ((IsUnit.of_mul_eq_one_right ((⟨_, m z⟩ : V) * tensor w Y a) (Subtype.ext e) : IsUnit (tensor w Y a)).map (residue V)).ne_zero
  choose a ha using fun t => Function.ne_iff.1 (ne_zero_of_tensor ne t)
  choose J hJ using fun t => (IsLagrangianPlucker.of_map (w := w t) (f := V.subtype) (lag t) Subtype.val_injective).exists_isUnit ((residue_ne_zero_iff_isUnit _).1 (ha t))
  exact ⟨J, fun t => l.1 _ ((congrArg IsUnit (Subtype.ext (C.form_eq x h.self t (J t)) : w t _ = ⟨_, m _⟩)).mp (hJ t))⟩

include C in
theorem principalChart_of_mem_layers {J} (u : IsPrincipalChart F B Q x J) (h : Bottom X B Q (Rep.under x)) (sf : L.Safe) (m : L ∈ R.Cube.layers B Q (R.Cube.harmlessSet (Rep.under x))) :
    IsPrincipalChart F L Q x fun t => {z | under m.1 z ∈ J t} := by
  obtain ⟨c, uc, eq⟩ := C.residual.kida h.1 h.2 h.3 m sf
  refine Bool.forall_bool.2 (IsUnit.mul_iff.1 (C.isUnit_of uc (((u true).mul (u false)).pow (Nat.card (Layer.res m.1).ker)) ?_))
  simp only [Forms.map_lay] at eq
  simp only [map_mul, map_pow, ← C.lay_eq_ox_algebraMap, eq]; ring

include C in
theorem principalChart_image_of_subset {J} (u : IsPrincipalChart F L Q x J) (s : Q ⊆ Q') (k : X.SafeAt L Q' (Rep.under x)) : IsPrincipalChart F L Q' x fun t => (J t).image (placesInclusion s) := fun t => by
  obtain ⟨c, uc, eq⟩ := C.drops s k
  exact C.isUnit_of (unitAt_algebraMap uc) (u t) (by rw [← C.lay_eq_ox_algebraMap, ← C.lay_eq_ox_algebraMap, eq, map_mul, ← C.ρ_o]; rfl)

theorem mem_range {J} (pr : IsPrincipalChart F L Q x J) (h : C.HasAsymmetricFibre B Q (Rep.under x)) (le : L ∈ R.Cube.layers B Q (R.Cube.harmlessSet (Rep.under x))) (k : Case X L Q)
    (n : C.N L ≤ Q.card) (t b) : C.wK L Q t b ∈ Set.range (C.fx x) := by
  obtain ⟨Y, a, Ω, f, u, e, as⟩ := fibre_symmetry_descends h k.1 le
  obtain ⟨m, hm⟩ := C.exists_map x
  obtain ⟨z, hz⟩ := C.exists_inv h.1 le.1 k f u
  have bm := both_mem (C.fx x) (Ω := m ∘ Ω) (map_ofNat m 2 ▸ (isUnit_two _).map m)
    (fun l => (C.𝔸_eq.le ((C.rational k.1 k.2 n).both l)).elim fun a e => ⟨_, (congrArg C.i (C.ox_algebraMap_eq a)).trans e⟩)
    (e.trans (congrArg _ (funext fun b => congrArg C.i (hm _).symm))) hz fun s n => (as s n).imp fun a => .imp fun b u => by
      simpa only [Sym.act_map, comp_apply, map_sub, map_mul] using u.map m
  have can (t) {y} : y * C.wK L Q t (Charts.sel (J t)) ∈ Set.range (C.fx x) → y ∈ Set.range (C.fx x) := fun ⟨z, e⟩ =>
    (pr t).exists_right_inv.elim fun c hc => ⟨z * c, by rw [map_mul, e, C.form_eq x k, mul_assoc, map_mul_eq_one _ hc, mul_one]⟩
  have bm (a b) : C.wK L Q true a * C.wK L Q false b ∈ Set.range (C.fx x) :=
    can true (can false (by rw [mul_assoc]; exact bm (Sum.elim a b) (Sum.elim (Charts.sel (J true)) (Charts.sel (J false)))))
  cases t
  exacts [can true (by rw [mul_comm]; exact bm _ b), can false (bm b _)]

variable (L Q x) in
structure IsFrame (t : Bool) (J : Finset (L.Places Q)) (M : Matrix (L.Places Q ⊕ L.Places Q) (L.Places Q) ((boundaryRingReduction X).O x)) : Prop where
  eq : C.wK L Q t = C.wK L Q t (Charts.sel J) • pluckerVector₂ (M.map (C.fx x))
  one : ∀ i j, M (Charts.sel J i) j = if i = j then 1 else 0
  mem : ∀ j, (M · j) ∈ lattice (C.fx x) (space (C.wK L Q t))
  inj : ∀ v ∈ space (C.wK L Q t), (∀ j, v (Charts.sel J j) = 0) → v = 0

theorem exists_frame {J} (u : IsPrincipalChart F L Q x J) (h : Bottom X B Q (Rep.under x)) (le : L ∈ R.Cube.layers B Q (R.Cube.harmlessSet (Rep.under x)))
    (k : Case X L Q) (t) : ∃ M, C.IsFrame L Q x t (J t) M := by
  obtain ⟨M, eq, one, mem, all⟩ := exists_fr ((C.good k).pluck t) ((C.form_eq x k t _).trans_ne ((u t).map _).ne_zero)
  suffices ∀ i j, M i j ∈ Set.range (C.fx x) by
    choose N e using this
    obtain rfl : (Matrix.of N).map (C.fx x) = M := Matrix.ext e
    exact ⟨_, eq, fun i j => C.fx_injective ((one i j).trans (by simp)), mem, fun v m z => funext fun i => by simp [all v m i, z]⟩
  intro i j
  obtain ⟨Q', s, sp, n, as⟩ := C.exists_large h le.1 k.2
  have k' := k.mono s sp
  obtain ⟨c, hc⟩ := (C.principalChart_image_of_subset u s ⟨k.1, sp, h.3.inU, as.suff.simple⟩ t).exists_right_inv
  let a := Charts.sel ((J t).image (placesInclusion s))
  have alt (z) (n : z ≠ placesInclusion s j) := ((C.good k').pluck t).alt a z _ n
  have ms (z) : two (placesInclusion s) (Charts.sel (J t) z) = a (placesInclusion s z) := sum_map_select (placesInclusion_injective s).mem_finset_image
  have e := all _ (C.drop k s sp t _ (TorusRestriction.gen_mem _ (a, placesInclusion s j)) fun z n => by
    rw [← mem_range_placesInclusion s] at n
    rw [← show a z = .inl z from if_neg fun m => n ((Finset.mem_image.1 m).imp fun _ => And.right)]
    exact alt z fun e => n ⟨_, e.symm⟩) i
  simp only [comp_apply, ms, TorusRestriction.gen] at e
  replace e := e.trans (Fintype.sum_eq_single j fun z n => mul_eq_zero_of_right _ (alt _ ((placesInclusion_injective s).ne n)))
  rw [update_eq_self] at e
  obtain ⟨z, hz⟩ := C.mem_range (C.principalChart_image_of_subset u s ⟨k.1, sp, h.3.inU, as.suff.simple⟩) as ⟨le.1, sp, le.2.2⟩ k' n t (update a (placesInclusion s j) (two (placesInclusion s) i))
  exact ⟨z * c, by rw [map_mul, hz.trans (e.trans (congrArg _ (C.form_eq x k' t _))), mul_assoc, map_mul_eq_one _ hc, mul_one]⟩

variable {C} in
theorem IsFrame.mulVec {t J M} (h : C.IsFrame L Q x t J M) (v) : M.mulVec v ∈ lattice (C.fx x) (space (C.wK L Q t)) :=
  (Submodule.span_le.2 (Set.range_subset_iff.2 h.mem)) (M.range_mulVecLin.le ⟨v, rfl⟩)

variable {C} in
theorem IsFrame.hasChart {t J M} (h : C.IsFrame L Q x t J M) : HasChart (C.fx x) (space (C.wK L Q t)) (Sum.elim (· ∉ J) (· ∈ J)) := by
  have e (k) : Sum.elim (· ∉ J) (· ∈ J) k ↔ ∃ z, Charts.sel J z = k := by cases k <;> simp [Charts.sel, ite_eq_iff, -Prod.exists]
  refine ⟨fun v m z => h.inj v m fun j => z _ ((e _).2 ⟨j, rfl⟩), fun v => ⟨_, h.mulVec (v ∘ Charts.sel J), fun k z => ?_⟩⟩
  obtain ⟨z, rfl⟩ := (e k).1 z
  simp [Matrix.mulVec, dotProduct, h.one]

theorem exists_sum (h : Bottom X B Q (Rep.under x)) {v} (hv : v ∈ lattice (C.fx x) (flag (C.wK B Q) true)) :
    ∃ a : Bool → _, v = a true + a false ∧ ∀ t, a t ∈ lattice (C.fx x) (space (C.wK B Q t)) := by
  obtain ⟨J, u⟩ := C.exists_principal_chart h
  choose M hM using C.exists_frame u h ⟨le_rfl, h.self.2, fun _ _ => inf_le_right⟩ h.self
  obtain ⟨Z, u⟩ := C.exists_unit h
  have inj := (u.hasChart h le_rfl h.self true).inj
  obtain ⟨Y, a, f, rfl, u⟩ := u
  obtain ⟨z, e⟩ := C.exists_inv h le_rfl h.self f u
  have mp (a) : pluckerVector₂ (big fun t => (M t).map (C.fx x)) a = C.fx x (pluckerVector₂ (big M) a) := by
    refine Eq.trans (congrArg (pluckerVector₂ · a) ?_) (TorusRestriction.map_pluck _ (big M) a).symm
    ext ⟨_ | _, i⟩ (j | j) <;> simp [big]
  rw [tensor_of_fr fun t => (hM t).eq, mp, C.form_eq x h.self, C.form_eq x h.self] at e
  simp only [← map_mul (C.fx x), map_eq_one_iff _ C.fx_injective, ← mul_assoc] at e
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.2 ((((big M).submatrix (fun j => (Y j, a j)) id).isUnit_iff_isUnit_det).2 (.of_mul_eq_one_right _ e)) (v ∘ a)
  have m (t) := (hM t).mulVec (c ∘ cond t .inl .inr)
  refine ⟨_, funext fun k => sub_eq_zero.1 ((map_eq_zero_iff _ C.fx_injective).1 ?_), m⟩
  have le (t) : lattice (C.fx x) (space (C.wK B Q t)) ≤ lattice (C.fx x) (flag (C.wK B Q) true) := Submodule.comap_mono (by cases t; exacts [le_sup_right, le_sup_left])
  refine congrFun (inj _ (mem_lattice.1 (sub_mem hv (add_mem (le _ (m true)) (le _ (m false))))) ?_) k
  rintro _ ⟨j, y, rfl⟩
  exact (map_eq_zero_iff _ C.fx_injective).2 (sub_eq_zero.2 ((congrFun hc j).symm.trans ((big_mulVec M c (Y j) (a j)).trans (by rw [if_pos y]; rfl))))

end BoundaryRingData
end ArtinSoluble.L.LagrangianBundles
