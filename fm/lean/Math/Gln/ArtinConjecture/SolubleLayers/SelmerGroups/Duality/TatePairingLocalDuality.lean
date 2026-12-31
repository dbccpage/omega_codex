import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.LocalInvariant
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.Dimensions
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Models.CocycleCount

open Function Matrix Module

namespace ArtinSoluble.Tate
open Selmer

variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {w : Place p} {H : Subgroup (𝔾 p)} {A R R' M M' κ ι : Type} [CommRing A]
  [CommRing R] [Algebra A R] [CommRing R'] [Algebra A R'] [Field κ] [Algebra A κ] [Fintype ι] [DecidableEq ι]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower A R M]
  [AddCommGroup M'] [Module A M'] [Module R M'] [IsScalarTower A R M']

variable (A) in
structure IsTate (r r' : MatRep H ι R) : Prop where
  p_mem : (p : A) ∈ nonunits A
  cont : r.Cont A
  eq : r.tate A = r'

theorem _root_.ArtinSoluble.MatRep.IsRep.isTate {ρ : MatRep H ι R} {S} (hρ : ρ.IsRep A S) (w : Place p) :
    IsTate A (ρ.loc w) ((ρ.tate A).loc w) := ⟨hρ.p_mem, (hρ.res _).cont, MatRep.tate_res _⟩

variable (A) in
def md : (ι → M) →ₗ[A] (ι → R) →ₗ[A] M :=
  .mk₂ A (fun x y => ∑ i, y i • x i) (by simp [Finset.sum_add_distrib])
    (fun a x y => by simp [Finset.smul_sum, smul_comm a]) (by simp [add_smul, Finset.sum_add_distrib]) (by simp [Finset.smul_sum])

theorem cup_eq {G : Type} [Group G] [TopologicalSpace G] {r' : MatRep G ι R} {J h'} (hh' : IsContCocycle A r'.lin J h')
    (h : G → ι → M) (a b : G) : cup h h' a b = md A (h a) (r'.lin a (h' b)) := by
  rw [cup, hh'.mul, add_sub_cancel_left]; rfl

omit [DecidableEq ι] in
theorem md_eq_dotProduct (x y : ι → R) : md A x y = x ⬝ᵥ y := dotProduct_comm y x

variable [CA.IsCNL A]

namespace IsTate

section
variable {r r' : MatRep H ι R} (t : IsTate A r r')
include t

theorem apply (g : H) : r' g = ep A g.1 • (r g⁻¹)ᵀ := by
  obtain ⟨ψ⟩ := padicHom_nonempty (A := A) t.p_mem
  rw [← t.eq, MatRep.tate_apply, epsChar_eq t.p_mem ψ, ep_eq_map_eps t.p_mem ψ, algebraMap_smul]

theorem symm : IsTate A r' r := t.eq ▸ ⟨t.p_mem,
  (MatRep.IsRep.tate (S := Set.univ) ⟨t.p_mem, t.cont, fun _ ⟨_, h, _⟩ => (h trivial).elim⟩ (Set.subset_univ _)).cont,
  MatRep.tate_tate⟩

theorem equiv (g : H) (x : ι → M) (y : ι → R) : ep A g.1 • md A x y = md A (r.tensor M g x) (r'.lin g y) := by
  have : ∀ (B : Matrix ι ι R) (x : ι → M), md A x (Bᵀ *ᵥ y) = md A (mvec B x) y := fun B x => by
    simp only [md, LinearMap.mk₂_apply, mvec, mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]; simp [mul_comm]
  rw [MatRep.lin_apply, t.apply, smul_mulVec, map_smul, this, MatRep.tensor_apply, ← matVec_mul, ← map_mul, inv_mul_cancel,
    map_one, matVec_one]

theorem isC2_cup {J J' h h'} (hh : IsContCocycle A (r.tensor M) J h) (hh' : IsContCocycle A r'.lin J' h') : IsTateTwistTwoCocycle A (cup h h') := by
  refine ⟨t.p_mem, (hh.cont.comp continuous_fst).map₂ ((hh'.cont.comp continuous_mul).sub (hh'.cont.comp continuous_fst))
    (md A), fun a b d => ?_⟩
  simp only [cup_eq hh', t.equiv, hh.mul, hh'.mul, map_mul, Module.End.mul_apply, map_add, LinearMap.add_apply]
  abel

end

section
variable {r r' : MatRep (Loc K.toSubgroup w) ι R} (t : IsTate A r r') {h k : Loc K.toSubgroup w → ι → M}
  {h' : Loc K.toSubgroup w → ι → R}
include t

theorem pair_map (hh : IsContCocycle A (r.tensor M) ∅ h) (hh' : IsContCocycle A r'.lin ∅ h') (f : M →ₗ[R] M') :
    pair A (fun g i => f (h g i)) h' = f (pair A h h') :=
  (congrArg (localInvariantCoeff A) (by ext; simp [cup])).trans ((t.isC2_cup hh hh').localInvariant_map (f.restrictScalars A))

theorem pair_algHom {h} (hh : IsContCocycle A r.lin ∅ h) (hh' : IsContCocycle A r'.lin ∅ h') (f : R →ₐ[A] R') :
    pair A (fun g i => f (h g i)) (fun g i => f (h' g i)) = f (pair A h h') :=
  (congrArg (localInvariantCoeff A) (by ext; simp [cup])).trans ((t.isC2_cup hh hh').localInvariant_map f.toLinearMap)

theorem pair_add (hh : IsContCocycle A (r.tensor M) ∅ h) (hk : IsContCocycle A (r.tensor M) ∅ k)
    (hh' : IsContCocycle A r'.lin ∅ h') : pair A (h + k) h' = pair A h h' + pair A k h' :=
  (congrArg (localInvariantCoeff A) (by ext; simp [cup_eq hh'])).trans ((t.isC2_cup hh hh').localInvariant_add (t.isC2_cup hk hh'))

theorem pair_add' {k'} (hh : IsContCocycle A (r.tensor M) ∅ h) (hh' : IsContCocycle A r'.lin ∅ h')
    (hk' : IsContCocycle A r'.lin ∅ k') : pair A h (h' + k') = pair A h h' + pair A h k' :=
  (congrArg (localInvariantCoeff A) (by ext; simp [cup, add_sub_add_comm, add_smul, Finset.sum_add_distrib])).trans
    ((t.isC2_cup hh hh').localInvariant_add (t.isC2_cup hh hk'))

variable (M) in
noncomputable def form : contCocycles A (r.tensor M) ∅ →ₗ[R] contCocycles A r'.lin ∅ →ₗ[R] M :=
  .mk₂ R (fun h h' => pair A h.1 h'.1) (fun h k h' => t.pair_add h.2 k.2 h'.2)
    (fun a h h' => t.pair_map h.2 h'.2 (LinearMap.lsmul R M a)) (fun h h' k' => t.pair_add' h.2 h'.2 k'.2)
    fun a h h' => (congrArg (localInvariantCoeff A) (by ext; simp [cup, smul_smul, ← mul_sub, mul_comm])).trans
      (t.pair_map h.2 h'.2 (LinearMap.lsmul R M a))

@[simp] theorem form_apply (h h') : t.form M h h' = pair A h.1 h'.1 := rfl

theorem pair_cobd (x : ι → M) (hh' : IsContCocycle A r'.lin ∅ h') : pair A (cobd (r.tensor M) x) h' = 0 := by
  refine (congrArg (localInvariantCoeff A) (funext₂ fun a b => ?_)).trans (localInvariant_coboundary t.p_mem (hh'.cont.map (md A x)))
  simp only [cup_eq hh', d1, t.equiv, hh'.mul, cobd_apply, map_add, map_sub, LinearMap.sub_apply]
  abel

omit [CA.IsCNL A] in
theorem cobd_mem (x : ι → M) : IsContCocycle A (r.tensor M) ∅ (cobd (r.tensor M) x) := .cobd (t.cont.orbit x) nofun

theorem pair_cobd' (hh : IsContCocycle A (r.tensor M) ∅ h) (y : ι → R) : pair A h (cobd r'.lin y) = 0 := by
  refine (congrArg (localInvariantCoeff A) (funext₂ fun a b => ?_)).trans
    (localInvariant_coboundary t.p_mem (u := fun g => md A (-h g) (r'.lin g y)) (hh.cont.neg.map₂ (t.symm.cont.orbit y) (md A)))
  rw [cup_eq (t.symm.cobd_mem y), d1, t.equiv]
  simp only [hh.mul, cobd_apply, map_add, map_sub, map_neg, map_mul, Module.End.mul_apply, LinearMap.add_apply, LinearMap.neg_apply]
  abel

theorem pair_flip {h} (hh : IsContCocycle A r.lin ∅ h) (hh' : IsContCocycle A r'.lin ∅ h') : pair A h' h = -pair A h h' := by
  rw [eq_neg_iff_add_eq_zero, pair, pair, ← (t.symm.isC2_cup hh' hh).localInvariant_add (t.isC2_cup hh hh')]
  refine (congrArg (localInvariantCoeff A) (funext₂ fun a b => ?_)).trans
    (localInvariant_coboundary t.p_mem (u := fun g => md A (-h g) (h' g)) (hh.cont.neg.map₂ hh'.cont (md A)))
  rw [cup_eq hh, cup_eq hh', d1, t.equiv, md_eq_dotProduct, dotProduct_comm, ← md_eq_dotProduct (A := A)]
  simp only [hh.mul, hh'.mul, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply]
  abel

theorem pair_deep (hh : IsContCocycle A (r.tensor M) ∅ h) (hh' : IsContCocycle A r'.lin ∅ h') {τ φ : Loc K.toSubgroup w}
    (hq : Marked.IsDeep ⟨w, τ, φ⟩ K) (hu : w.I ≤ K) (ψ : ℤ_[p] →+* A) :
    ψ (w.tame τ) • pair A h h' = md A (h τ) (r'.lin τ (h' φ)) - md A (h φ) (r'.lin φ (h' τ)) := by
  rw [pair, (t.isC2_cup hh hh').localInvariantCoeff_of_isDeep hq hu, cup_eq hh', cup_eq hh']

theorem pair_res (hh : IsContCocycle A (r.tensor M) ∅ h) (hh' : IsContCocycle A r'.lin ∅ h') {L : LimitField p}
    (hL : L.toSubgroup ≤ K) : pair A (h ∘ Subgroup.inclusion (inf_le_inf_left w.D hL))
      (h' ∘ Subgroup.inclusion (inf_le_inf_left w.D hL)) = L.toSubgroup.relIndex (w.D ⊓ K) • pair A h h' :=
  (t.isC2_cup hh hh').localInvariant_res hL

theorem pair_extend (hh : IsContCocycle A (r.tensor M) ∅ h) (hh' : IsContCocycle A r'.lin ∅ h') (B : Type) [CommRing B]
    [CA.IsCNL B] [Algebra A B] [IsLocalHom (algebraMap A B)] [Module B M] [IsScalarTower A B M] : pair B h h' = pair A h h' := by
  have hc := t.isC2_cup hh hh'
  obtain ⟨ψ⟩ := padicHom_nonempty (A := A) t.p_mem
  have hp : (p : B) ∈ nonunits B := by simpa using (map_mem_nonunits_iff (algebraMap A B) _).2 t.p_mem
  have hB : IsTateTwistTwoCocycle B (cup h h') := ⟨hp, hc.cont.extend (IsCont.jacobson_le _), fun a b d => by
    rw [hc.eq, ep_eq_map_eps t.p_mem ψ, ep_eq_map_eps hp ((algebraMap A B).comp ψ), RingHom.comp_apply, algebraMap_smul]⟩
  obtain ⟨x, e, hx⟩ := hc.spec
  obtain ⟨y, e', hy⟩ := hB.spec
  have := Module.Finite.iff_fg.2 hB.cont.fg_span
  let j : Submodule.span A (Set.range (uncurry (cup h h'))) →ₗ[A] Submodule.span B (Set.range (uncurry (cup h h'))) :=
    ⟨⟨fun x => ⟨x, Submodule.span_subset_span A B _ x.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine e'.symm.trans ((congrArg Subtype.val (hy.unique (y := j x) fun Y _ _ f n hY => ?_)).trans e)
  let _ := Module.compHom Y (algebraMap A B)
  have : IsScalarTower A B Y := .of_algebraMap_smul fun _ _ => rfl
  refine hx Y (f.restrictScalars A ∘ₗ j) n fun a ha => hY (algebraMap A B a) ?_
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal] at ha ⊢
  exact Ideal.le_comap_pow (algebraMap A B) n (by rwa [IsLocalRing.maximalIdeal_comap])

end

variable {r r' : MatRep (Loc K.toSubgroup w) ι κ} (t : IsTate A r r')
include t

theorem finrank_contCocycles : FiniteDimensional κ (contCocycles A r.lin ∅) ∧
    finrank κ (contCocycles A r.lin ∅) = finrank κ r'.lin.invariants + (1 + Dual.pDeg K w) * Fintype.card ι := by
  obtain ⟨m, n, D, u, u', P, P', e⟩ := (Model.counts_local (K := K) (w := w)).presents Model.continuous_epsOn
    (Net.Eqns.bounded_cocycle _) Model.bounded_invEqns t.p_mem t.cont t.symm.cont
    (fun φ g => by rw [t.apply, ep_eq_map_eps t.p_mem φ]; rfl) (r.cocycleFam A ∅)
    (fun M _ _ _ _ => (r'.tensor M).invariants.comap (LinearEquiv.funUnique Unit κ (ι → M)).toLinearMap)
    (fun _ _ _ _ _ _ => Net.Eqns.sol_cocycle) fun _ _ _ _ _ _ => Model.sol_invEqns
  have h1 : D.rank + finrank κ (contCocycles A r.lin ∅) = n := finrank_of_presents P
  have h2 := finrank_of_presents P'
  rw [rank_transpose, ((LinearEquiv.funUnique Unit κ (ι → κ)).ofSubmodule' _).finrank_eq] at h2
  exact ⟨(P.equiv κ).finiteDimensional, by linarith⟩

theorem mem_range_cobd {h} (hh : IsContCocycle A r.lin ∅ h) (h0 : ∀ h', IsContCocycle A r'.lin ∅ h' → pair A h h' = 0) :
    h ∈ LinearMap.range (cobd r.lin) := by
  by_contra hn
  let E : MatRep (Loc K.toSubgroup w) (ι ⊕ Unit) κ := ⟨⟨fun g => fromBlocks (r g) (replicateCol _ (h g)) 0 1, by simp [hh.one]⟩,
    fun a b => by simp [fromBlocks_multiply, hh.mul, replicateCol_mulVec, add_comm]⟩
  have hE : ∀ g, E g = fromBlocks (r g) (replicateCol _ (h g)) 0 1 := fun _ => rfl
  have tE : IsTate A E (E.tate A) := ⟨t.p_mem, by
    rintro (i | i) (j | j); exacts [t.cont i j, hh.cont.apply i, IsCont.const (0 : κ), IsCont.const (1 : κ)], rfl⟩
  have t1 : IsTate A (1 : MatRep (Loc K.toSubgroup w) Unit κ) _ := ⟨t.p_mem, fun _ _ => IsCont.const (1 : κ), rfl⟩
  clear_value E
  generalize E.tate A = E' at tE
  generalize MatRep.tate A (1 : MatRep (Loc K.toSubgroup w) Unit κ) = r1 at t1
  have e1 : ∀ g y i, E'.lin g y (.inl i) = r'.lin g (y ∘ .inl) i := fun g y i => by
    simp [tE.apply, t.apply, hE, mulVec, dotProduct]
  have e2 : ∀ g y i, E'.lin g y (.inr i) = -md A (h g) (r'.lin g (y ∘ .inl)) + ep A g.1 • y (.inr i) := fun g y i => by
    have := t.equiv g (h g⁻¹) (y ∘ .inl)
    conv_rhs at this => rw [hh.inv, map_neg, Representation.self_inv_apply, map_neg, LinearMap.neg_apply]
    rw [← this]
    simp [tE.apply, hE, md_eq_dotProduct, mulVec, dotProduct, Finset.smul_sum]
  have mk : ∀ {h' u}, IsContCocycle A r'.lin ∅ h' → IsCont A u → (∀ a b, cup h h' a b + d1 A u a b = 0) →
      (fun g => Sum.elim (h' g) fun _ => -u g) ∈ contCocycles A E'.lin ∅ := fun {h' u} hh' hu e => by
    refine ⟨fun a b => funext ?_, .pi (Sum.rec hh'.cont.apply fun _ => hu.neg), nofun⟩
    rintro (i | i)
    · rw [Pi.add_apply, e1]; exact congrFun (hh'.mul a b) i
    · have := e a b
      rw [cup_eq hh', d1] at this
      simp only [Pi.add_apply, e2, Sum.elim_inr, Sum.elim_comp_inl, smul_neg]
      linear_combination this
  let f : contCocycles A E'.lin ∅ →ₗ[κ] contCocycles A r'.lin ∅ := ((LinearMap.funLeft κ κ Sum.inl).compLeft _).restrict
    fun y hy => IsContCocycle.map hy (LinearMap.funLeft A κ Sum.inl) fun g y => funext (e1 g y)
  have hf : LinearMap.range f = ⊤ := LinearMap.range_eq_top.2 fun h' =>
    let ⟨u, hu, e⟩ := (t.isC2_cup hh h'.2).exists_d1 (h0 _ h'.2); ⟨⟨_, mk h'.2 hu e⟩, rfl⟩
  obtain ⟨_, dE⟩ := tE.symm.finrank_contCocycles
  have hk : contCocycles A r1.lin ∅ ≤ (LinearMap.ker f).map
      (-(LinearMap.funLeft κ κ Sum.inr).compLeft _ ∘ₗ Submodule.subtype _) := fun u (hu : IsContCocycle _ _ _ u) =>
    ⟨⟨_, mk (contCocycles A r'.lin ∅).zero_mem (hu.cont.apply ()) fun a b => by
      simp [cup, d1, hu.mul, t1.apply, smul_mulVec]⟩, rfl, funext₂ fun g _ => neg_neg (u g ())⟩
  have hi : E.lin.invariants ≤ r.lin.invariants.map
      ((LinearEquiv.sumArrowLequivProdArrow ι Unit κ κ).symm.toLinearMap ∘ₗ .inl _ _ _) := fun y hy => by
    have e : ∀ g, r.lin g (y ∘ .inl) + y (.inr ()) • h g = y ∘ .inl := fun g => funext fun i => by
      simpa [hE, mulVec, dotProduct, mul_comm] using congrFun (hy g) (.inl i)
    have : y (.inr ()) = 0 := by_contra fun H => hn ((Submodule.smul_mem_iff _ H).1 ⟨-(y ∘ .inl), funext fun g => by
      rw [cobd_apply, map_neg, Pi.smul_apply]; linear_combination (norm := module) -e g⟩)
    exact ⟨y ∘ .inl, fun g => by simpa only [this, zero_smul, add_zero] using e g,
      funext (Sum.rec (fun _ => rfl) fun _ => this.symm)⟩
  have a1 := (Submodule.finrank_mono hk).trans (Submodule.finrank_map_le _ _)
  have a2 := (Submodule.finrank_mono hi).trans (Submodule.finrank_map_le _ _)
  have a3 := f.finrank_range_add_finrank_ker
  rw [hf, finrank_top, dE, t.symm.finrank_contCocycles.2, Fintype.card_sum] at a3
  rw [t1.symm.finrank_contCocycles.2, show (1 : MatRep (Loc K.toSubgroup w) Unit κ).lin.invariants = ⊤ from
    eq_top_iff.2 fun x _ g => by simp, finrank_top, finrank_fintype_fun_eq_card] at a1
  rw [Fintype.card_unit] at a1 a3
  linarith

end IsTate
end ArtinSoluble.Tate
