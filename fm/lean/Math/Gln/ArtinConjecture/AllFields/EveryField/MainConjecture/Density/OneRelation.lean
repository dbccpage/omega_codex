import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Word
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Lemmas
import Gln.ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.LocalAbelianLifts
import Gln.ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.Cohomology
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
noncomputable section
open scoped Matrix
namespace ArtinAllFields.EF.MC.ParallelDensity
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
open Gal (Mat triangularAlgebraMul opow orderPolyShift toMat tri)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι] {H : Subgroup (𝔾 p)}
  {b : ι → H} {s : ι} {I J : Ideal A} {t : Fin n → A} {y : ι → Mat n A} {X : 𝔾 p → Mat n A} {e : ℕ}
open DensityLemmas

namespace OneRelation

variable (b s) in
structure IsDemushkinPresentation : Prop where
  gen : Generates H .univ (.range fun a => (b a).1)
  dual : ∀ a, ∃ χ : H →* Multiplicative (ZMod p), IsLocallyConstant χ ∧ ∀ c, χ (b c) = .ofAdd (if a = c then 1 else 0)
  chr : ∀ (M : Type) [CommGroup M] (γ : ι → M) (e : ℕ), γ s = 1 → (∀ a, γ a ^ p ^ e = 1) →
    ∃ χ : H →* M, IsLocallyConstant χ ∧ (∀ a, χ (b a) = γ a) ∧ ∀ g : H, IsOfFinOrder (cl H .univ g) → χ g = 1
  tors : IsOfFinOrder (cl H .univ (b s))
  obs : ∀ (V : Type) [AddCommGroup V] [Module (ZMod p) V] (c : H → H → V), IsLocallyConstant c.uncurry → (∀ g h l, c g h + c (g * h) l = c h l + c g (h * l)) →
    ∃ (o : V) (u : H → V), IsLocallyConstant u ∧ ∀ g h, c g h + u g + u h - u (g * h) ∈ ZMod p ∙ o

open LocalPair Gal in
variable (D) in
theorem exists_dem_generators_local_group {w : Place p} (hw : w ∈ pPlaces p) : ∃ b : Fin (w.locDeg D.k + 2) → ↥(w.D ⊓ D.k), IsDemushkinPresentation b 0 := by
  have eq : w.D ⊓ D.k = w.D ⊓ D.K.G := le_antisymm (fun g m => ⟨m.1, D.L_le_K (D.split hw ⟨m.1, m.2.1⟩)⟩) fun g m => ⟨m.1, D.K_le_k m.2⟩
  obtain ⟨v, γ, m, rfl⟩ : ∃ v : D.K.Prime, ∃ γ ∈ D.K.G, γ • v.place = w := ⟨_, _, inv_mem (D.K.mover_mem w), inv_smul_eq_iff.2 (D.K.mover_smul w).symm⟩
  have deg : (γ • v.place).locDeg D.k = v.place.locDeg D.K.G := by
    rw [← Fld.locDeg_smul_of_mem (w := v.place) m, Place.locDeg, ← Subgroup.inf_relIndex_left, eq, Subgroup.inf_relIndex_left]; rfl
  rw [deg, eq]
  obtain ⟨B⟩ := nonempty_locBasis D.f1 (((wildLev D.K).smul_mem_iff m).1 hw)
  have k : ∀ g ∈ (γ • v.place).D ⊓ D.K.G, γ⁻¹ * g * γ⁻¹⁻¹ ∈ v.D := fun g a => by rw [inv_inv]; exact ⟨Place.mem_D_smul.1 a.1, D.K.G.mul_mem (mul_mem (inv_mem m) a.2) m⟩
  obtain ⟨j, c, c', tors⟩ : ∃ j : ↥((γ • v.place).D ⊓ D.K.G) ≃* Dec v, Continuous j ∧ Continuous j.symm ∧ ∀ g : ↥((γ • v.place).D ⊓ D.K.G), IsOfFinOrder (cl ((γ • v.place).D ⊓ D.K.G) .univ g.1) ↔ (j g).1 ∈ Tors v := by
    refine ⟨⟨⟨fun g => ⟨⟨_, (k g g.2).2⟩, (k g g.2).1⟩, fun g => ⟨γ * g.1.1 * γ⁻¹, Place.mem_D_smul.2 (by convert (show g.1.1 ∈ v.place.D from g.2) using 1; group),
      D.K.G.mul_mem (mul_mem m g.1.2) (inv_mem m)⟩, fun g => Subtype.ext (by simp [mul_assoc]), fun g => Subtype.ext (Subtype.ext (by simp [mul_assoc]))⟩,
      fun g h => Subtype.ext (Subtype.ext (by simp [mul_assoc]))⟩, .subtype_mk (.subtype_mk (by fun_prop) _) _, .subtype_mk (by fun_prop) _, fun g => .symm ⟨fun o => ?_, fun o => ⟨(k g g.2).1, ?_⟩⟩⟩
    · have k' : ∀ g ∈ v.D, γ * g * γ⁻¹ ∈ (γ • v.place).D ⊓ D.K.G := fun g a =>
        ⟨Place.mem_D_smul.2 (by convert (show g ∈ v.place.D from a.1) using 1; group), D.K.G.mul_mem (mul_mem m a.2) (inv_mem m)⟩
      have : IsOfFinOrder (Cl.conj (S := .univ) (T := .univ) _ k' (fun _ _ => Set.mem_univ _) (cl v.D .univ (γ⁻¹ * g * γ⁻¹⁻¹))) := MonoidHom.isOfFinOrder _ o.2
      rw [Cl.conj_cl _ _ (k g g.2)] at this; convert this using 2; group
    have : IsOfFinOrder (Cl.conj (S := .univ) (T := .univ) _ k (fun _ _ => Set.mem_univ _) _) := MonoidHom.isOfFinOrder _ o
    rwa [Cl.conj_cl _ _ g.2] at this
  refine ⟨fun a => j.symm (Matrix.vecCons B.s B.g a), ⟨Set.range_subset_iff.2 fun _ => Subtype.prop _, fun G _ _ f pG q g mg => ?_⟩, Fin.cases ?z fun a => ?s,
    fun M _ x e one pw => ?_, (tors _).2 (by simpa using B.s_mem), fun V _ _ c lc rel => ?_⟩
  · obtain ⟨e, he⟩ := pG.exists_card_eq
    simpa [WordLimits.toHom] using (Pres.wildBasis B).mem ((WordLimits.toHom q).comp j.symm.toMonoidHom) (q.lc.comp_continuous c') (fun _ => he ▸ pow_card_eq_one')
      (.closure (f '' .range fun a => (j.symm (Matrix.vecCons B.s B.g a)).1))
      (Submonoid.subset_closure ⟨_, ⟨0, rfl⟩, rfl⟩) (fun i => Submonoid.subset_closure ⟨_, ⟨i.succ, rfl⟩, rfl⟩) (j ⟨g, mg⟩)
  case z =>
    obtain ⟨χ, a, b⟩ := B.s_class
    exact ⟨χ.toMonoidHom.comp j.toMonoidHom, (IsLocallyConstant.iff_continuous _).2 (χ.continuous.comp c), Fin.cases (by simpa) fun i => by simp [b, (Fin.succ_ne_zero i).symm]⟩
  case s =>
    exact ⟨((Pres.red p 1).toMonoidHom.comp (B.l a).toMonoidHom |> (ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p)).toAddMonoidHom.toMultiplicative.comp).comp j.toMonoidHom,
      ((IsLocallyConstant.iff_continuous _).2 ((Pres.red p 1).continuous.comp ((B.l a).continuous.comp c))).comp (ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p)).toAddMonoidHom.toMultiplicative,
      Fin.cases (by simp [(B.tors _).1 B.s_mem]) fun i => by simp [B.dual, Pres.red_ofAdd, -ZMod.castHom_apply]⟩
  · obtain ⟨χ, lc, -, val, z⟩ := (Pres.wildBasis B).lift (1 : M →* Unit) 1 (.const _) (b := 0) (fun _ => rfl) rfl (fun a => x a.succ) (fun _ => pw _) (fun _ => rfl) fun _ _ => .all ..
    replace z {g : Dec v} (h) := z g ((B.tors g).1 h)
    exact ⟨χ.comp j.toMonoidHom, lc.comp_continuous c, Fin.cases (by simp [one, z B.s_mem]) (by simpa [Pres.wildBasis] using val), fun g o => z ((tors g).1 o)⟩
  have : IsCNL (ZMod p) := {}
  have hp : (p : ZMod p) ∈ nonunits (ZMod p) := by simp
  have e1 {g : 𝔾 p} (h : g ∈ D.K.G) : epsA (ZMod p) g = 1 := (epsA_eq_map_eps hp _ g).trans (Pres.toZMod_eps h)
  have two : IsTwo (ZMod p) c := ⟨hp, .of_isLocallyConstant lc, fun a b d => by rw [e1 a.2.2, one_smul, ← rel, add_comm]⟩
  let U := ZMod p ∙ LocalPair.inv (K := D.K.K) (ZMod p) c
  have k : Killed (ZMod p) (V ⧸ U) := ⟨1, fun r h x => by
    rw [pow_one, IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] at h; rw [h, zero_smul]⟩
  have t := two.map U.mkQ
  have z : U.mkQ _ = 0 := (Submodule.Quotient.mk_eq_zero U).2 (Submodule.mem_span_singleton_self _)
  rw [← two.inv_map, t.inv_disc k] at z
  obtain ⟨u, su, hu⟩ := (ArtinSoluble.Dual.inv_eq_zero_iff (ArtinSoluble.Dual.isTwist_twist _ _) (t.mem_Z2 k)).1 z
  choose σ hσ using U.mkQ_surjective
  refine ⟨_, fun g => -σ (u (incl (K := D.K.K) _ g)), (Pres.lc_of_smoothOn su (fun g : LG D.K.K (γ • v.place) => ⟨g, g.2.2⟩) (by fun_prop) (·.2.1)).comp fun x => -σ x, fun a b => U.ker_mkQ.le ?_⟩
  simp only [LinearMap.mem_ker, map_sub, map_add, map_neg, hσ]
  have := hu (incl (K := D.K.K) _ a) (incl (K := D.K.K) _ b) a.2.1 b.2.1
  simp only [toLoc_incl] at this
  rw [k.twist hp, e1 (Subtype.prop _), one_smul] at this
  simp only [this, map_mul]; abel

theorem IsDemushkinPresentation.entry (h : IsDemushkinPresentation b s) (hp : ∀ a ∈ I, p * a ∈ J) (c : H → H → A) (mc : ∀ g h, c g h ∈ I) (lc : IsLocallyConstant c.uncurry)
    (rel : ∀ g h l, c g h + c (g * h) l - (c h l + c g (h * l)) ∈ J) (m : ι → A) (mm : ∀ a, m a ∈ I) :
    ∃ o ∈ I, ((∀ g h, c g h ∈ J) → o ∈ J) ∧ ∃ u : H → A, IsLocallyConstant u ∧ (∀ g, u g ∈ I) ∧ (∀ a, u (b a) - m a ∈ J) ∧
      ∀ K, J ≤ K → o ∈ K → ∀ g h, c g h + u g + u h - u (g * h) ∈ K := by
  obtain ⟨V, _, q, su, hq⟩ : ∃ (V : Type) (_ : AddCommGroup V) (q : I →+ V), Function.Surjective q ∧ ∀ {a b}, q a = q b ↔ a.1 - b.1 ∈ J :=
    ⟨_, _, (Submodule.comap I.subtype J).mkQ.toAddMonoidHom, Submodule.mkQ_surjective _, Submodule.Quotient.eq _⟩
  have q0 {a} : q a = 0 ↔ a.1 ∈ J := by simpa using @hq a 0
  have : Module (ZMod p) V := AddCommGroup.zmodModule (su.forall.2 fun a => by rw [← map_nsmul, q0]; simpa using hp a a.2)
  let C (g h) : I := ⟨_, mc g h⟩
  obtain ⟨o, z, u, lu, k⟩ : ∃ o : V, ((∀ g h, c g h ∈ J) → o = 0) ∧ ∃ u : H → V, IsLocallyConstant u ∧ ∀ g h, q (C g h) + u g + u h - u (g * h) ∈ ZMod p ∙ o := by
    by_cases z : ∀ g h, c g h ∈ J
    · exact ⟨0, fun _ => rfl, 0, .const _, fun g h => by simpa [q0] using z g h⟩
    exact (h.obs V (fun g h => q (C g h)) ((IsLocallyConstant.desc C.uncurry Subtype.val lc Subtype.val_injective).comp q)
      fun g h l => by rw [← map_add, ← map_add, hq]; exact rel g h l).imp fun _ k => ⟨z.elim, k⟩
  choose χ lχ dual using h.dual
  choose σ hσ using su
  let v (g) := u g + ∑ a, (χ a g).toAdd • (q ⟨_, mm a⟩ - u (b a))
  refine ⟨σ o, (σ o).2, fun h => q0.1 (by rw [hσ, z h]), fun g => σ (v g), (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_, fun _ => Subtype.prop _,
    fun a => (hq (b := ⟨_, mm a⟩)).1 (by simp [hσ, v, dual]), fun K le mo g h => ?_⟩
  · filter_upwards [lu.eventually_eq g, eventually_all.2 fun a => (lχ a).eventually_eq g] with h a b; simp only [v, a, b]
  obtain ⟨a, e⟩ := Submodule.mem_span_singleton.1 (k g h)
  obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective a
  refine (K.sub_mem_iff_left (nsmul_mem mo a)).1 (le ((@hq (C g h + σ (v g) + σ (v h) - σ (v (g * h))) (a • σ o)).1 ?_))
  rw [Nat.cast_smul_eq_nsmul] at e
  simp only [map_sub, map_add, map_nsmul, hσ, e, v, map_mul, toAdd_mul, add_smul, Finset.sum_add_distrib]; abel

variable (H t X I) in
structure Ok : Prop where
  mul : ∀ (g h : H) i k, triangularAlgebraMul t (X g) (X h) i k - X (g * h) i k ∈ I
  lc : ∀ g : H, ∀ᶠ h : H in nhds g, ∀ i k, X h i k - X g i k ∈ I

theorem Ok.mono (h : Ok H I t X) (l : I ≤ J) : Ok H J t X := ⟨fun _ _ _ _ => l (h.1 ..), fun g => (h.2 g).mono fun _ h _ _ => l (h ..)⟩

variable [IsCNL A] [PComplete p A] [Finite (ResidueField A)]

variable (b s t y X J) in
structure IsTriangularModIdeal : Prop extends IsDemushkinPresentation b s where
  near : ∀ a, Near (y a)
  word : ∀ g ∈ H, Word H .univ t (fun a => (b a).1) y g (X g)
  val : ∀ a, X (b a) = y a
  upper : ∀ a i k, k < i → y a i k ∈ J
  uni : ∀ i, y s i i - 1 ∈ J

variable (h : IsTriangularModIdeal b s J t y X)
include h

theorem IsTriangularModIdeal.ok {B : Type} [CommRing B] [IsCNL B] [PComplete p B] [Finite (ResidueField B)] (z : A →+* B) [IsLocalHom z] {C} (hC : IsResiduallyTrivialRep H .univ (z ∘ t) C)
    (val : ∀ a, C (b a) = (y a).map z) (e : ℕ) : Ok H ((maximalIdeal B ^ e).comap z) t X := by
  have eq (g : H) := (show Word H .univ (z ∘ t) _ (fun a => (y a).map z) g ((X g).map z) from
    have e (l : List ι) : (l.map fun i => (y i).map z).foldr (triangularAlgebraMul (z ∘ t)) 1 = ((l.map y).foldr (triangularAlgebraMul t) 1).map z := by induction l <;> simp [Gal.map_orderMul, *]
    ⟨g.2, fun G _ _ f a b m => ((h.word g g.2).2 G f a b m).imp fun l k => ⟨k.1, e l ▸ fun i j => map_cong z (k.2 i j)⟩⟩).eq (fun a => (b a).2) hC val
  refine ⟨fun g h i k => Ideal.ker_le_comap z ((RingHom.sub_mem_ker_iff z).2 ?_), fun g => eventually_all.2 fun i => eventually_all.2 fun k => by simpa [eq] using isCont_self_iff.1 (hC.cont i k) e g⟩
  have := (hC.mul g g.2 h h.2).symm.trans (eq (g * h))
  rw [eq, eq, ← Gal.map_orderMul] at this; exact congrFun₂ this i k

theorem IsTriangularModIdeal.diag (l : J ⊔ maximalIdeal A ^ e ≤ I) (i) : ∃ χ : H →* A ⧸ I, IsLocallyConstant χ ∧ (∀ g : H, IsOfFinOrder (cl H .univ g) → χ g = 1) ∧
    ∀ g : H, (X g).map (Ideal.Quotient.mk I) ∈ tri n _ true ∧ Ideal.Quotient.mk I (X g i i) = χ g := by
  obtain ⟨lJ, le⟩ := sup_le_iff.1 l
  have := WordLimits.finite_quot A e
  have := Finite.of_surjective _ (Ideal.Quotient.factor_surjective le)
  have pw (a) : Ideal.Quotient.mk I (y a i i) ^ p ^ e = 1 := by
    have : y a i i ≡ 1 [SMOD maximalIdeal A] := SModEq.sub_mem.2 (by simpa using h.near a i i)
    simpa [SModEq.def] using (this.pow_pow_add_one (PComplete.mem_maximalIdeal p A) e).mono ((Ideal.pow_le_pow_right e.le_succ).trans le)
  have ex (u : rootsOfUnity (p ^ e) (A ⧸ I)) : u ^ p ^ e = 1 := Subtype.ext u.2
  obtain ⟨χ, lc, val, tors⟩ := h.chr _ (fun a => rootsOfUnity.mkOfPowEq _ (pw a)) e (Subtype.ext (Units.ext (Ideal.Quotient.eq.2 (lJ (h.uni i))))) fun _ => ex _
  refine ⟨(Units.coeHom _).comp ((Subgroup.subtype _).comp χ), lc.comp (·.1.1), fun g o => by simp [tors g o], fun g => ?_⟩
  obtain ⟨f, hf⟩ : ∃ f : 𝔾 p → _, ∀ g : H, f g = χ g := ⟨_, Subtype.val_injective.extend_apply χ 1⟩
  obtain ⟨l, a, c⟩ := (h.word g g.2).2 _ f (fun u => ⟨e, ex u⟩) ⟨fun g a k b => by rw [hf ⟨g, a⟩, hf ⟨k, b⟩, ← map_mul, ← hf]; rfl, by simpa only [hf], by simp⟩ e
  simp only [hf, val] at a
  change _ ∧ (X g).map (Ideal.Quotient.mk I) i i = (χ g).1.1
  rw [a, cong_iff.1 fun i k => le (c i k)]; clear a c
  induction l with
  | nil => exact ⟨fun i k (o : k < i) => by simp [o.ne'], by simp⟩
  | cons a l ih =>
    have := Gal.triangularAlgebraMul_mem_triangular (Ideal.Quotient.mk I ∘ t) (x := (y a).map (Ideal.Quotient.mk I)) (up := true) (fun i k o => Ideal.Quotient.eq_zero_iff_mem.2 (lJ (h.upper a i k o))) ih.1
    rw [List.map_cons, List.foldr_cons, Gal.map_orderMul, this.2, ih.2]; exact ⟨this.1, rfl⟩

theorem IsTriangularModIdeal.step (ok : Ok H I t X) {I'} (l : J ⊔ maximalIdeal A ^ e ≤ I') (sm : maximalIdeal A * I ≤ I') (lm : I ≤ maximalIdeal A) :
    ∃ o : Mat n A, (∀ i k, o i k ∈ I) ∧ ∀ K ≤ maximalIdeal A, I' ≤ K → (∀ i k, i < k → o i k ∈ K) → Ok H K t X := by
  rw [Ideal.mul_le] at sm
  choose χ lχ _ tr dg using h.diag l
  obtain ⟨x, lc, near, cg, tr, dg⟩ : ∃ x : H → Mat n A, IsLocallyConstant x ∧ (∀ g, Near (x g)) ∧ (∀ g, (x g).map (Ideal.Quotient.mk I) = (X g).map (Ideal.Quotient.mk I)) ∧
      (∀ g, (x g).map (Ideal.Quotient.mk I') ∈ tri n _ true) ∧ ∀ g i, (x g).map (Ideal.Quotient.mk I') i i = χ i g := by
    let F (g : H) := ((X g).map (Ideal.Quotient.mk I), fun i => χ i g)
    have lc : IsLocallyConstant F := (IsLocallyConstant.iff_eventually_eq _).2 fun g => ((ok.lc g).and (eventually_all.2 fun i => (lχ i).eventually_eq g)).mono
      fun _ k => Prod.ext (cong_iff.1 k.1) (funext k.2)
    have e (g) := Function.apply_invFun_apply (f := F) (a := g)
    exact ⟨fun g => X (F.invFun (F g)).1, lc.comp fun a => X (F.invFun a).1, fun _ => WordLimits.word_near (h.word _ (Subtype.prop _)) h.near, fun g => congrArg Prod.fst (e g), fun _ => tr 0 _,
      fun g i => (dg i _).trans (congrArg (·.2 i) (e g))⟩
  have L {a u : Mat n A} (ha : Near a) (hu : ∀ i k, u i k ∈ I) (i k) : triangularAlgebraMul t a u i k - u i k ∈ I' := by
    rw [← sub_add_cancel a 1, Gal.add_orderMul, Gal.one_orderMul, Matrix.add_apply, add_sub_cancel_right, Gal.orderMul_apply]
    exact I'.sum_mem fun m _ => sm _ (Ideal.mul_mem_left _ _ (ha i m)) _ (hu m k)
  have R {a u : Mat n A} (ha : Near a) (hu : ∀ i k, u i k ∈ I) (i k) : triangularAlgebraMul t u a i k - u i k ∈ I' := by
    have := L (u := uᵀ) (WordLimits.near_tr ha) (fun i k => hu k i) k i; rwa [← Gal.orderMul_transpose] at this
  let c (g h) := triangularAlgebraMul t (x g) (x h) - x (g * h)
  have hc (g h) : triangularAlgebraMul t (x g) (x h) = x (g * h) + c g h := (add_sub_cancel ..).symm
  have mc (g h) : ∀ i k, c g h i k ∈ I := cong_iff.2 (by simpa only [Gal.map_orderMul, cg, H.coe_mul] using cong_iff.1 (ok.mul g h))
  choose o mo z u lu mu ub sol using fun i k => h.entry (sm _ (PComplete.mem_maximalIdeal p A)) (fun g h => c g h i k) (fun g h => mc g h i k)
    ((((lc.comp_continuous continuous_fst).comp₂ (lc.comp_continuous continuous_snd) (triangularAlgebraMul t)).sub (lc.comp_continuous continuous_mul)).comp fun a => a i k) (fun g h l => by
      have := congrFun₂ (Gal.orderMul_assoc t (x g) (x h) (x l)) i k
      simp only [hc, Gal.add_orderMul, Gal.orderMul_add, Matrix.add_apply, mul_assoc] at this
      convert sub_mem (L (near g) (mc h l) i k) (R (near l) (mc g h) i k) using 1; linear_combination this)
    (fun a => y a i k - x (b a) i k) fun a => cong_iff.2 (by rw [cg, h.val]) i k
  refine ⟨o, mo, fun K km le ko => ?_⟩
  replace ko (i k) : o i k ∈ K := (lt_or_ge i k).elim (ko i k) fun ge => le <| z i k fun g h => Ideal.Quotient.eq.1 <| by
    have := Gal.triangularAlgebraMul_mem_triangular (Ideal.Quotient.mk I' ∘ t) (tr g) (tr h)
    change (triangularAlgebraMul t (x g) (x h)).map (Ideal.Quotient.mk I') i k = (x (g * h)).map (Ideal.Quotient.mk I') i k
    rw [Gal.map_orderMul]
    rcases ge.lt_or_eq with l | rfl
    · rw [this.1 i k l, tr _ i k l]
    rw [this.2, dg, dg, dg, map_mul]
  have su := Ideal.Quotient.mk_surjective (I := K)
  have := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' km)
  have := isCNL_of_surjective_of_nontrivial _ su
  have := IsLocalHom.of_surjective _ su
  have := pComplete (p := p) (Ideal.Quotient.mk K)
  have : Finite (ResidueField (A ⧸ K)) := .of_surjective (ResidueField.map (Ideal.Quotient.mk K)) (residue_surjective.forall.2 (su.forall.2 fun a => ⟨residue _ a, rfl⟩))
  obtain ⟨U, hU⟩ : ∃ U : H → Mat n A, ∀ g i k, U g i k = u i k g := ⟨_, fun _ _ _ => rfl⟩
  have mU (g i k) : U g i k ∈ I := hU g i k ▸ mu i k g
  have nU (g) : Near (x g + U g) := fun i k => by rw [add_sub_right_comm]; exact add_mem (near g i k) (lm (mU g i k))
  obtain ⟨C, hC⟩ : ∃ C : 𝔾 p → Mat n (A ⧸ K), ∀ g : H, C g = (x g + U g).map (Ideal.Quotient.mk K) := ⟨_, Subtype.val_injective.extend_apply (fun g => (x g + U g).map (Ideal.Quotient.mk K)) 1⟩
  refine (h.ok (Ideal.Quotient.mk K) (C := C) ⟨fun g m => hC ⟨g, m⟩ ▸ map_near _ (nU _), fun g a h b => ?_, fun i k => ?cont, by simp⟩
    (fun a => (hC _).trans (cong_iff.1 fun i k => le ?_)) e).mono ?_
  · lift g to H using a; lift h to H using b
    rw [← H.coe_mul, hC, hC, hC, ← Gal.map_orderMul, eq_comm, ← cong_iff, Gal.orderMul_add, Gal.add_orderMul, hc]; intro i k
    convert add_mem (sol i k K le (ko i k) g h) (le (add_mem (L (nU g) (mU h) i k) (R (near h) (mU g) i k))) using 1
    simp only [Matrix.add_apply, hU]; ring
  case cont => exact isCont_self_iff.2 fun e g => ((lc.eventually_eq g).and ((lu i k).eventually_eq g)).mono fun _ h => by simp [hC, hU, h]
  · convert ub i k a using 1; rw [Matrix.add_apply, hU]; ring
  rw [← map_maximalIdeal_of_surjective _ su, ← Ideal.map_pow, Ideal.map_mk_eq_bot_of_le (le_sup_right.trans (l.trans le))]; exact Ideal.mk_ker.le

theorem IsTriangularModIdeal.eqs : ∃ o : Mat n A, ∀ (e : ℕ) K, J ⊔ maximalIdeal A ^ e ≤ K → (Ok H K t X ↔ ∀ i k, i < k → o i k ∈ K) := by
  suffices k : ∀ e : ℕ, ∃ o : Mat n A, ∀ K, J ⊔ maximalIdeal A ^ e ≤ K → (Ok H K t X ↔ ∀ i k, i < k → o i k ∈ K) by
    choose o k using k
    choose O c using fun i k => exists_conv (o · i k)
    refine ⟨O, fun e K l => ?_⟩
    obtain ⟨m, c, ge⟩ := ((eventually_all.2 fun i => eventually_all.2 fun k => c i k e).and (Nat.hyperfilter_le_atTop (eventually_ge_atTop e))).exists
    exact (k m K ((sup_le_sup_left (Ideal.pow_le_pow_right ge) J).trans l)).trans (forall₃_congr fun i k _ => by
      rw [← K.sub_mem_iff_left (l (Ideal.mem_sup_right (c i k))), sub_sub_cancel])
  intro e
  by_cases top : J ⊔ maximalIdeal A ^ e = ⊤
  · exact ⟨0, fun K l => iff_of_true (.mono ⟨by simp [top], by simp [top]⟩ l) (by simp)⟩
  have one (g : H) : (X g).map (Ideal.Quotient.mk (maximalIdeal A)) = 1 := near_iff.1 (WordLimits.word_near (h.word g g.2) h.near)
  let 𝔪 : {K // J ⊔ maximalIdeal A ^ e ≤ K ∧ Ok H K t X} := ⟨_, le_maximalIdeal top, fun g h => cong_iff.2 (by rw [Gal.map_orderMul, ← H.coe_mul, one, one, one, Gal.one_orderMul]),
    fun g => .of_forall fun h => cong_iff.2 (by rw [one, one])⟩
  have := Nonempty.intro 𝔪
  obtain ⟨⟨I, l, ok⟩, min⟩ := exists_least_sup_pow (fun K : {K // J ⊔ maximalIdeal A ^ e ≤ K ∧ Ok H K t X} => K.1) (fun ⟨a, la, x⟩ ⟨b, lb, y⟩ =>
    ⟨⟨a ⊓ b, le_inf la lb, fun _ _ _ _ => ⟨x.1 .., y.1 ..⟩, fun g => ((x.2 g).and (y.2 g)).mono fun _ h i k => ⟨h.1 i k, h.2 i k⟩⟩, inf_le_left, inf_le_right⟩) e
  replace min (K l o) : I ≤ K := (min ⟨K, l, o⟩).trans (sup_le le_rfl (le_sup_right.trans l))
  have lm : I ≤ maximalIdeal A := min _ 𝔪.2.1 𝔪.2.2
  obtain ⟨o, mo, k⟩ := h.step ok (e := e) le_sup_left le_sup_right lm
  refine ⟨o, fun K lK => ⟨fun a i k _ => min K lK a (mo i k), fun a => ok.mono ?_⟩⟩
  by_cases ne : K = ⊤
  · simp [ne]
  exact Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson _) (min _ (lK.trans le_sup_left)
    (k _ (sup_le (le_maximalIdeal ne) (Ideal.mul_le_inf.trans inf_le_left)) (sup_le_sup_right lK _) fun i k l => Ideal.mem_sup_left (a i k l)))

end OneRelation

end ArtinAllFields.EF.MC.ParallelDensity
