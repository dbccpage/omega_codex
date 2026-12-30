import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Centre.Chains
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Hecke.AdelicOperators
import Gln.ArtinConjecture.AllFields.IwahoriLevel.HeckeAlgebra
import Gln.ArtinConjecture.AllFields.IwahoriLevel.Completions
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical ArtinAllFields.Cx.Lc
namespace ArtinAllFields.EF.Sh.CentralScalarChains
open CategoryTheory _root_.ArtinAllFields.Cx _root_.ArtinAllFields.Cx.Lc Function
open Finsupp (single mapDomain)
variable {p N : ℕ} {K R R' ι G H : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] [Group G] [Group H]

theorem map_esym {Φ : Type} [FunLike Φ R R'] [RingHomClass Φ R R'] (f : Φ) (x : Fin N → R) (i) : f (esym x i) = esym (fun k => f (x k)) i := by
  simp [esym]

open MvPolynomial in
def IsNorm (η : Polynomial R) (s : Fin N → R) (c : R) : Prop := ∃ P : MvPolynomial (Fin N) R, eval s P = c ∧
  ∀ (B : Type) [CommRing B] (f : R →+* B) (x : Fin N → B), eval₂ f (esym x) P = ∏ i, (1 + η.eval₂ f (x i - 1))

open MvPolynomial in
theorem exists_isNorm (η : Polynomial R) (s : Fin N → R) : ∃ c, IsNorm η s c := by
  obtain ⟨P, e⟩ := (esymmAlgHom_fin_bijective R N).2 ⟨∏ i, (1 + η.aeval (X i - 1)), fun σ => by
    rw [map_prod]; exact Fintype.prod_equiv σ _ _ fun i => by simp [← Polynomial.aeval_algHom_apply]⟩
  refine ⟨_, P, rfl, fun B _ f x => ?_⟩
  let _ := f.toAlgebra
  have := congrArg (fun Q : symmetricSubalgebra (Fin N) R => aeval x Q.1) e
  simp only [esymmAlgHom_apply, comp_aeval_apply, esymm, map_sum, map_prod, map_add, map_one, ← Polynomial.aeval_algHom_apply, map_sub, aeval_X] at this
  exact this

theorem IsNorm.map {η} {s : Fin N → R} {c} (f : R →+* R') : IsNorm η s c → IsNorm (η.map f) (f ∘ s) (f c) := fun ⟨P, e, h⟩ =>
  ⟨P.map f, by rw [← e, MvPolynomial.map_eval], fun B _ g x => by simp only [MvPolynomial.eval₂_map, Polynomial.eval₂_map, h]⟩

theorem IsNorm.eq {η} {x : Fin N → R} {c} : IsNorm η (esym x) c → c = ∏ i, (1 + η.eval (x i - 1)) := fun ⟨_, e, h⟩ => e.symm.trans (h R (.id R) x)

theorem hk_eq_lmapDomain_of_central (J : Subgroup G) {z : G} (h : ∀ a, z * a = a * z) : Loc.hk R J J z = Finsupp.lmapDomain R R (z • ·) :=
  Finsupp.lhom_ext' <| QuotientGroup.mk_surjective.forall.2 fun x => LinearMap.ext_ring <| by simp [Loc.hecke_single₂, orbit_central J h, h]

theorem hk_comp_of_direct_factor (f : H →* G) {J : Subgroup G} {J' : Subgroup H} (m : ∀ a, f a ∈ J ↔ a ∈ J') (c : ∀ j ∈ J, ∃ a ∈ J', ∀ x, (f (a * x))⁻¹ * (j * f x) ∈ J)
    {a b d} (e : Loc.hk R J' J' d = Loc.hk R J' J' a ∘ₗ Loc.hk R J' J' b) : Loc.hk R J J (f d) = Loc.hk R J J (f a) ∘ₗ Loc.hk R J J (f b) := by
  have eq (a b : H) : (f a : G ⧸ J) = f b ↔ (a : H ⧸ J') = b := by simp [QuotientGroup.eq, ← m]
  obtain ⟨i, hi⟩ : ∃ i : H ⧸ J' → G ⧸ J, ∀ a : H, i a = f a := ⟨fun x => f x.out, fun a => by simp [eq]⟩
  have inj : Injective i := QuotientGroup.mk_surjective.forall₂.2 (by simp [hi, eq])
  have orb (a : H) : MulAction.orbit J (f a : G ⧸ J) = i '' MulAction.orbit J' (a : H ⧸ J') := Set.ext fun _ => by
    constructor
    · rintro ⟨j, rfl⟩
      obtain ⟨b, hb, e⟩ := c j j.2
      exact ⟨↑(b * a), ⟨⟨b, hb⟩, rfl⟩, (hi _).trans (QuotientGroup.eq.2 (e a))⟩
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨⟨f j, (m _).2 j.2⟩, ((hi (j * a)).trans (by rw [map_mul]; rfl)).symm⟩
  have key (a) : Loc.hk R J J (f a) ∘ₗ Finsupp.lmapDomain R R i = Finsupp.lmapDomain R R i ∘ₗ Loc.hk R J' J' a :=
    Finsupp.lhom_ext' <| QuotientGroup.mk_surjective.forall.2 fun x => LinearMap.ext_ring <| by
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, hi, Loc.hecke_single₂]
      rw [orb, finsum_mem_image inj.injOn]
      refine .trans (finsum_congr (QuotientGroup.mk_surjective.forall.2 fun y => ?_))
        ((Finsupp.mapDomain.addMonoidHom i).map_finsum_of_injective (Finsupp.mapDomain_injective inj) _).symm
      simp only [finsum_eq_if]; split_ifs <;> simp [hi]
  replace key (a y) : Loc.hk R J J (f a) (mapDomain i y) = mapDomain i (Loc.hk R J' J' a y) := LinearMap.congr_fun (key a) y
  refine Finsupp.lhom_ext <| QuotientGroup.mk_surjective.forall.2 fun x r => ?_
  rw [show single (x : G ⧸ J) r = mapDomain (x • ·) (mapDomain i (single ((1 : H) : H ⧸ J') r)) by simp [hi]]
  simp only [LinearMap.comp_apply, Loc.hecke_mapDomain_smul, key, e]

theorem hecke_hom_eq_local (J : Subgroup (GA K N)) (a) : ⇑(hk N R J a).hom = Loc.hk R J J a := by
  have e : ∃ φ : perm R J ⟶ perm R J, ⇑φ.hom = Loc.hk R J J a :=
    (exists_hom (A := perm R J) (B := perm R J) (Loc.hk R J J a) (Loc.hecke_mapDomain_smul J J a)).imp fun _ => funext
  rw [hk, lin, dif_pos e]; exact e.choose_spec

theorem IsNorm.poly {B M M' : Type} [CommRing B] [Algebra R B] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] {η s c}
    (r : B →ₐ[R] Module.End R M) (π : M →ₗ[R] M') (x d : Fin N → B) (U : ι → Module.End R M') (k : Fin N → ι) (h : IsNorm η (s ∘ k) c)
    (hU : ∀ i y, U (k i) (π y) = π (r (esym x i) y)) (hd : ∀ i y, π (r (d i - 1 - Polynomial.aeval (R := R) (x i - 1) η) y) = 0) :
    ∃ P : FreeAlgebra R ι, aug P = c ∧ ∀ y, FreeAlgebra.lift R (fun a => U a - s a • 1) P (π y) = π (r (∏ i, d i) y) := by
  obtain ⟨P, rfl, h⟩ := h
  let I : Ideal B := ⟨⟨⟨{b | ∀ y, π (r b y) = 0}, by simp +contextual⟩, by simp⟩, fun a b h y => by rw [smul_eq_mul, mul_comm, map_mul]; exact h _⟩
  have : ∏ i, d i - MvPolynomial.aeval (esym x) P ∈ I := by
    rw [MvPolynomial.aeval_def, h, ← Ideal.Quotient.eq, map_prod, map_prod]
    exact Fintype.prod_congr _ _ fun i => Ideal.Quotient.eq.2 (by rw [← sub_sub]; exact hd i)
  replace this (y) : π (r (∏ i, d i) y) = π (r (MvPolynomial.aeval (esym x) P) y) := by simpa [sub_eq_zero] using this y
  simp only [this]
  clear * - hU
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨algebraMap _ _ a, by simp⟩
  | add _ _ a b => obtain ⟨P, a⟩ := a; obtain ⟨Q, b⟩ := b; exact ⟨P + Q, by simp [a, b]⟩
  | mul_X _ i a => obtain ⟨P, a⟩ := a; exact ⟨P * (.ι R (k i) + algebraMap _ _ (s (k i))), by simp [a, hU]⟩

variable [Fact p.Prime] {g : ι → Gen K} {η : ι → Polynomial R} {I : Ideal R}

theorem rho_mk (z) (x : perm R (iwQ p N g)) : (chart p N g η).ρ (sca N z) (Submodule.Quotient.mk x) = Submodule.Quotient.mk (Loc.hk R _ _ (sca N z) x) := by
  rw [hk_eq_lmapDomain_of_central _ (scalar_comm₂ z)]; rfl

theorem mem_iwahoriLevel_iff₂ {a} : a ∈ iwQ p N g ↔ ∀ j, evG (g j).w a ∈ Loc.iwahoriSubgroupWithDiagonal _ (Loc.powUnits _ (p ^ depth p (g j).w)) := Subgroup.mem_iInf

theorem depth_dvd (w : Pl K) : p ^ depth p w * p ^ depth p w ∣ Ideal.absNorm w.asIdeal - 1 := by
  rw [← pow_add]; exact (pow_dvd_pow _ (by unfold depth; omega)).trans pow_padicValNat_dvd

theorem chart_triv {z : (Af K)ˣ} (m : ∀ j, evU (g j).w z ∈ Loc.powUnits _ (p ^ depth p (g j).w)) : ∀ y, (chart p N g η).ρ (sca N z) y = y :=
  (Submodule.Quotient.mk_surjective _).forall.2 fun x => by
    rw [rho_mk, Loc.hecke_eq_one_of_mem (mem_iwahoriLevel_iff₂.2 fun j => ?_)]; rfl
    have t := Loc.isTame_powUnits (g j).w (dvd_of_mul_right_dvd (depth_dvd (p := p) _))
    rw [Loc.mem_iwahori_iff₇ t, show (evG (g j).w (sca N z)).val = .diagonal fun _ => (evU (g j).w z).val from map_diag ..]
    exact ⟨fun a b => by by_cases e : a = b <;> simp [e, t.norm_eq _ (m j)], fun a b l => by simp [l.ne'], fun _ => ⟨_, m j, by simp⟩⟩

variable (h : IsChart p g η I) (j : ι)
include h

theorem depth_zero : ((p ^ depth p (g j).w : ℕ) : R) = 0 := by simpa [h.deep] using I.pow_mem_pow h.p_mem (depth p (g j).w)

theorem norm_one : (Ideal.absNorm (g j).w.asIdeal : R) = 1 := by
  have := Nat.cast_dvd_cast (α := R) (dvd_of_mul_right_dvd (depth_dvd (p := p) (g j).w))
  rwa [depth_zero h, zero_dvd_iff, Nat.cast_pred (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 (g j).w.ne_bot)), sub_eq_zero] at this

variable (N) in
theorem exists_torus : ∃ T : (Fin N → (Af K)ˣ) →* Module.End R (GA K N ⧸ iwQ p N g →₀ R), ∀ t, T t = Loc.hk R _ _ (part {(g j).w} (diag t)) := by
  refine ⟨⟨⟨fun t => Loc.hk R _ _ (part {(g j).w} (diag t)), Loc.hecke_eq_one_of_mem (by simp)⟩, fun a b => ?_⟩, fun _ => rfl⟩
  have pt (a : GA K N) : part {(g j).w} a = HeckeOperators.put (g j).w (evG _ a) := ga_ext fun v => by obtain rfl | e := eq_or_ne v (g j).w <;> simp [*]
  have mo (t : Fin N → (Af K)ˣ) : evG (g j).w (diag t) ∈ Loc.monomials _ _ := ⟨fun i => evU _ (t i), 1, by rw [map_one, mul_one]; exact Units.ext (map_diag ..)⟩
  have := Loc.hecke_mul_of_mem_monomials (Loc.isDeep_powUnits _ (depth_dvd _) (depth_zero h j)) (mo b) (mo a)
  rw [← map_mul, ← map_mul, mul_comm] at this
  simp only [pt]
  refine hk_comp_of_direct_factor _ (fun a => mem_iwahoriLevel_iff₂.trans ⟨fun m => by simpa using m j, fun m k => ?_⟩) (fun a m => ⟨_, mem_iwahoriLevel_iff₂.1 m j, fun x => mem_iwahoriLevel_iff₂.2 fun k => ?_⟩) this
  all_goals obtain rfl | e := eq_or_ne k j
  · simpa using m
  · simp [h.inj.ne e]
  · simp [mul_assoc]
  · simpa [h.inj.ne e] using mem_iwahoriLevel_iff₂.1 m k

variable {j} (s : ι × Fin N → R) (mk : ∀ (i : Fin N) (x : perm R (iwQ p N g)), (chartT p N g η j i).hom (Submodule.Quotient.mk x) = Submodule.Quotient.mk
  (∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard (i + 1), (hk N R (iwQ p N g) (diag fun k => if k ∈ s then (g j).ϖ else 1)).hom x))
include mk

omit h in
theorem poly_ϖ (i : Fin N) (e : i + 1 = N) : IsPoly (s (j, i)) (sca N (g j).ϖ) (fun a => chartT p N g η a.1 a.2) s := by
  refine ⟨.ι R (j, i) + s (j, i) • 1, by simp, (Submodule.Quotient.mk_surjective _).forall.2 fun x => ?_⟩
  rw [map_add, map_smul, map_one, FreeAlgebra.lift_ι_apply, sub_add_cancel, rho_mk]
  refine (mk i x).trans ?_
  simp only [e.trans (Finset.card_fin N).symm, Finset.powersetCard_self, Finset.sum_singleton, Finset.mem_univ, if_true]
  exact congrArg _ (congrFun (hecke_hom_eq_local _ (sca N (g j).ϖ)) x)

omit h mk in
def toEnd (V : Rep.{0} R G) : CategoryTheory.End V →ₐ[R] Module.End R V :=
  ⟨⟨⟨⟨fun f => f.hom.toLinearMap, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩

theorem poly_τ {c} (n : IsNorm (η j) (fun i => s (j, i)) c) : IsPoly c (sca N (g j).τ) (fun a => chartT p N g η a.1 a.2) s := by
  obtain ⟨B, _, _, r, o, e⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (r : B →ₐ[R] Module.End R (perm R (iwQ p N g))) (o : (Fin N → (Af K)ˣ) →* B),
      ∀ t, (∀ i, part {(g j).w} (t i) = t i) → r (o t) = Loc.hk R _ _ (diag t) := by
    obtain ⟨T, e⟩ := exists_torus N h j
    exact ⟨MonoidAlgebra R (Fin N → (Af K)ˣ), _, _, MonoidAlgebra.lift _ _ _ T, MonoidAlgebra.of _ _, fun t k => by
      rw [MonoidAlgebra.lift_of, e, part_diag, funext k]⟩
  have one {a} (k : part {(g j).w} a = a) (i) : r (o (Pi.mulSingle i a)) = toEnd _ (iwQDiagHeckeOperator p N R g i a) :=
    (e _ fun l => by simp [Pi.mulSingle_apply, apply_ite (part _), k]).trans (DFunLike.coe_injective (hecke_hom_eq_local ..).symm)
  refine (IsNorm.poly (s := s) r (Submodule.mkQ _) (fun i => o (Pi.mulSingle i (g j).ϖ)) (fun i => o (Pi.mulSingle i (g j).τ))
    (fun a => (chartT p N g η a.1 a.2).hom.toLinearMap) (j, ·) n (fun i y => (mk i y).trans (congrArg _ ?_)) fun i y => ?_).imp fun P a =>
      ⟨a.1, (Submodule.Quotient.mk_surjective _).forall.2 fun x => (a.2 x).trans ?_⟩
  · rw [esym, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hecke_hom_eq_local, ← e _ fun l => by simp [apply_ite (part _), (h.valid j).ϖ_at], ← map_prod]
    exact congrArg (fun t => r (o t) y) (funext fun k => by simp)
  · refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Set.mem_iUnion.2 ⟨1, _, .inl (Set.mem_iUnion₂.2 ⟨j, i, y, rfl⟩), ?_⟩))
    rw [map_one]
    change toEnd _ (iwQDiagHeckeOperator p N R g i (g j).τ - 1 - Polynomial.aeval (iwQDiagHeckeOperator p N R g i (g j).ϖ - 1) (η j)) y = _
    simp only [map_sub, map_one, ← Polynomial.aeval_algHom_apply, one (h.valid j).ϖ_at, one (h.valid j).τ_at]
  · rw [rho_mk, ← map_prod, Finset.univ_prod_mulSingle, e _ fun _ => (h.valid j).τ_at]; rfl

end ArtinAllFields.EF.Sh.CentralScalarChains
