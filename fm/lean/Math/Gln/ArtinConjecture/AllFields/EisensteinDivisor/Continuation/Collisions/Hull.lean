import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Collisions.Maps
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Flag.Parameters
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet
import Gln.ArtinConjecture.AllFields.GaloisPoints.JacobianCriterion
import Gln.ArtinConjecture.AllFields.GaloisPoints.Presentation
namespace ArtinAllFields.EisensteinContinuation₃.CollisionDescent
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n : ℕ} {b : Frame F} {j : Fin (n + 1)} {w : F.Prime}
  {A W R : Type} [CommRing A] [CommRing W] [CommRing R]

theorem isCompleteNoetherianLocal_quotient₂ [IsCNL W] {I : Ideal W} (le : I ≤ maximalIdeal W) : IsCNL (W ⧸ I) :=
  have := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal W).ne_top le)
  isCNL_of_surjective_of_nontrivial _ Ideal.Quotient.mk_surjective

theorem coord_of_flat [IsCNL A] [IsCNL W] {g : A →+* W} (flat : g.Flat) {τ : Fin n → A} (fr : IsFrame τ)
    (reg : IsRegularLocalRing (W ⧸ ideal (g ∘ τ))) : IsCoord (g ∘ τ) := by
  have le : ideal (g ∘ τ) ≤ maximalIdeal W := le_maximalIdeal (Ideal.Quotient.nontrivial_iff.1 inferInstance)
  have key (s : Finset (Fin n)) (h : IsRegularLocalRing (W ⧸ (Ideal.span (τ '' s)).map g)) : IsRegularLocalRing W := by
    induction s using Finset.induction with
    | empty => exact .of_ringEquiv ((Ideal.quotEquivOfEq (I := (Ideal.span (τ '' (∅ : Finset (Fin n)))).map g) (by simp)).trans (.quotientBot W))
    | insert i s hi ih =>
      have := Box.frame_prime fr s
      have ne := Box.frame_notMem fr (V := s) hi
      have := isCompleteNoetherianLocal_quotient₂ ((Ideal.map_mono (Ideal.span_mono (Set.image_subset_range τ s))).trans ((Box.map_ideal g τ).le.trans le))
      rw [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, sup_comm, Ideal.map_sup] at h
      generalize Ideal.span (τ '' s) = J at *
      refine ih (FlagBlowupChart.coord_cons (t := Ideal.Quotient.mk (J.map g) (g (τ i))) (y := ![]) (fun x e => ?_) ⟨?_, fun i => i.elim0, fun _ _ i => i.elim0⟩).1
      · let := (Ideal.quotientMap (J.map g) g Ideal.le_comap_map).toAlgebra
        have : Module.Flat (A ⧸ J) (W ⧸ J.map g) := Stalk.flat_quotient flat J
        exact (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := W ⧸ J.map g)
          (mem_nonZeroDivisors_of_ne_zero (show Ideal.Quotient.mk J (τ i) ≠ 0 from mt Ideal.Quotient.eq_zero_iff_mem.1 ne))).right_eq_zero_of_smul e
      · exact .of_ringEquiv ((DoubleQuot.quotQuotEquivQuotSup (J.map g) ((Ideal.span {τ i}).map g)).symm.trans
          (Ideal.quotEquivOfEq (by simp [Ideal.map_span])))
  have := key .univ (by rwa [Finset.coe_univ, Set.image_univ, Box.map_ideal])
  algebraize [g]
  exact FlagBlowupChart.coord_of_rel (FlagBlowupChart.flat_rel fr (Box.ideal_le.1 le))

theorem exists_loc_hom [IsLocalRing W] (g : A →+* W) (P : Ideal A) [P.IsPrime] (e : (maximalIdeal W).comap g = P) :
    ∃ u : Localization.AtPrime P →+* W, IsLocalHom u ∧ u.comp (algebraMap A _) = g := by
  refine ⟨IsLocalization.lift (M := P.primeCompl) (g := g) fun y => not_not.1 fun m => y.2 (e.le m), ?_, IsLocalization.lift_comp _⟩
  apply ((local_hom_TFAE _).out 1 3 rfl rfl).2
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, IsLocalization.lift_comp]
  exact Ideal.map_le_iff_le_comap.2 e.ge

theorem regular_of_etale [IsNoetherianRing A] [FFinite p A] [IsCNL W] [FFinite p W] {g : A →+* W} (et : PEtale p g) {P I : Ideal A}
    [P.IsPrime] (e : (maximalIdeal W).comap g = P) (le : I ≤ P) (hp : (p : A) ∈ P)
    (reg : IsRegularLocalRing (Localization.AtPrime P ⧸ I.map (algebraMap A (Localization.AtPrime P)))) : IsRegularLocalRing (W ⧸ I.map g) := by
  have cnl := isCompleteNoetherianLocal_quotient₂ (Ideal.map_le_iff_le_comap.2 (le.trans e.ge))
  have hp : (p : W) ∈ maximalIdeal W := map_natCast g p ▸ e.ge hp
  obtain ⟨u, _, rfl⟩ := exists_loc_hom g P e
  rw [← Ideal.map_map] at cnl ⊢
  generalize I.map (algebraMap A (Localization.AtPrime P)) = J at *
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk (J.map u)) Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.quotientMap (J.map u) u Ideal.le_comap_map) :=
    ⟨Ideal.Quotient.mk_surjective.forall.2 fun x h => (IsUnit.of_map u x (.of_map (Ideal.Quotient.mk (J.map u)) _ h)).map _⟩
  exact (((et.of_comp (Stalk.etale_loc _)).quotient J).regular_iff ((mem_max (Ideal.Quotient.mk (J.map u))).2 hp)).2 reg

theorem Der_span {z : Point A} {s : Set A} (h : s ⊆ z.ker) : Der z.f (Ideal.span s) = Der z.f s := by
  refine le_antisymm (fun d m => ⟨m.1, m.2.1, fun a k => m.2.2 a (Ideal.subset_span k)⟩) fun d m => ⟨m.1, m.2.1, fun a k => ?_⟩
  induction k using Submodule.span_induction with
  | mem x k => exact m.2.2 x k
  | zero => simpa using m.1 0 0
  | add x y _ _ a b => rw [m.1, a, b, add_zero]
  | smul r x k a => simp [m.2.1, a, z.mem_ker.1 (Ideal.span_le.2 h k)]

theorem exists_extend [IsLocalRing W] [IsCNL R] {c : A →+* W} {c' : A →+* R} {P : Ideal A} (e : (maximalIdeal W).comap c = P)
    (e' : (maximalIdeal R).comap c' = P) (dense : ∀ r, RegAt c (maximalIdeal W) P r)
    (le : ∀ k : ℕ, (maximalIdeal W ^ k).comap c ≤ (maximalIdeal R ^ k).comap c') : ∃ g : W →+* R, g.comp c = c' := by
  have : P.IsPrime := e ▸ inferInstance
  obtain ⟨u, -, rfl⟩ := exists_loc_hom c P e
  obtain ⟨u', -, rfl⟩ := exists_loc_hom c' P e'
  have su (k : ℕ) (r) : ∃ l, r - u l ∈ maximalIdeal W ^ k := by
    obtain ⟨s, hs, a, h⟩ := dense r k
    obtain ⟨v, hv⟩ := (IsLocalization.map_units (M := P.primeCompl) (Localization.AtPrime P) ⟨s, hs⟩).exists_left_inv
    exact ⟨v * algebraMap _ _ a, by
      simpa only [RingHom.comp_apply, mul_sub, ← mul_assoc, ← map_mul, hv, map_one, one_mul] using Ideal.mul_mem_left _ (u v) h⟩
  have ex (k : ℕ) : ∃ f : W →+* R ⧸ maximalIdeal R ^ k, ∀ r l, r - u l ∈ maximalIdeal W ^ k → f r = u' l := by
    have le : (maximalIdeal W ^ k).comap u ≤ (maximalIdeal R ^ k).comap u' := (IsLocalization.orderEmbedding P.primeCompl _).le_iff_le.1 (le k)
    have inj := Ideal.quotientMap_injective (I := maximalIdeal W ^ k) (f := u)
    obtain ⟨f, hf⟩ := exists_factor inj (Ideal.Quotient.mk _) fun r => let ⟨l, h⟩ := su k r; ⟨l, (Ideal.Quotient.eq.2 h).symm⟩
    exact ⟨(Ideal.quotientMap _ u' le).comp f, fun r l h =>
      congrArg (Ideal.quotientMap _ u' le) (inj (a₂ := Ideal.Quotient.mk _ l) ((hf r).trans (Ideal.Quotient.eq.2 h)))⟩
  choose f hf using ex
  have comp {m k : ℕ} (h : m ≤ k) : (Ideal.Quotient.factorPow (maximalIdeal R) h).comp (f k) = f m := RingHom.ext fun r => by
    obtain ⟨l, hl⟩ := su k r
    rw [RingHom.comp_apply, hf k r l hl, hf m r l (Ideal.pow_le_pow_right h hl)]; rfl
  refine ⟨IsAdicComplete.liftRingHom _ f comp, DFunLike.coe_injective (IsHausdorff.funext' (maximalIdeal R) fun k a => ?_)⟩
  rw [RingHom.comp_apply, IsAdicComplete.mk_liftRingHom]
  exact hf _ _ _ (by simp)

variable {𝒜 : Base O (n + 1) b S}

theorem Hull.p_reg [IsCNL W] [IsCNL R] {f : 𝒜.A →+* W} {c : W →+* R} (H : Hull f c) : (p : R) ∈ nonZeroDivisors R := by
  refine mem_nonZeroDivisors_iff_right.2 fun x e => (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top).le (Ideal.mem_iInf.2 fun k => ?_)
  obtain ⟨l, ar⟩ := (𝒜.AugmentationIdealModP.map f).exists_pow_inf_eq_pow_smul (Ideal.span {(p : W)})
  obtain ⟨s, hs, r, m⟩ := H.dense x (k + l)
  have pr : r * p ∈ 𝒜.AugmentationIdealModP.map f ^ (k + l) := (H.comap_pow _).le (by
    simpa [sub_mul, mul_assoc, e] using Ideal.mul_mem_right (p : R) _ m)
  obtain ⟨r', hr, eq⟩ := Ideal.mem_mul_span_singleton.1 (Ideal.mul_mono_right inf_le_right
    ((ar (k + l) (by omega)).le (x := r * p) ⟨by simpa using pr, Ideal.mem_span_singleton'.2 ⟨r, rfl⟩⟩))
  obtain rfl : r' = r := sub_eq_zero.1 (FlagBlowupChart.frame_cancel H.coord.isFrame 0 (by rw [Matrix.cons_val_zero]; linear_combination eq))
  exact (Ideal.unit_mul_mem_iff_mem _ (not_not.1 fun u => hs (H.comap.le u))).1
    ((Submodule.sub_mem_iff_left (maximalIdeal R ^ k) ((H.comap_pow k).ge (by simpa using hr))).1 (Ideal.pow_le_pow_right (by omega) m))

theorem sheet_local [IsNoetherianRing A] [IsLocalRing W] [IsLocalRing R] (P : Th.ComplexesTheorems) (hS : S.Large) {δ : Pt O (S.Tor (n + 1)) A} {φ : A →+* W}
    (h : Th.IsSheet δ φ) {k : W →+* R} (e : (maximalIdeal W).comap φ = (maximalIdeal R).comap (k.comp φ)) : IsLocalHom k := by
  refine ⟨fun x u => ?_⟩
  obtain ⟨s, hs, r, m⟩ := isSheet_dense P hS h x 1
  rw [pow_one] at m
  have le : S.eis O _ ≤ ((maximalIdeal W).comap φ).comap δ := h.on.near.seed.eis_le
  have m1 : φ s * x - φ r ∈ maximalIdeal W := (Ideal.map_le_iff_le_comap (f := δ.map φ)).2 le m
  rw [e] at le hs
  have m2 : φ s * x - φ r ∈ (maximalIdeal R).comap k := (Ideal.map_le_iff_le_comap (f := δ.map φ)).2 le m
  by_contra hx
  have hr : φ r ∈ (maximalIdeal R).comap k := e.le ((Submodule.sub_mem_iff_right (maximalIdeal W) (Ideal.mul_mem_left _ _ hx)).1 m1)
  exact (Ideal.IsPrime.mem_or_mem inferInstance ((Submodule.sub_mem_iff_left _ hr).1 m2)).elim hs (· u)

def IsStalkV [IsLocalRing W] (f : 𝒜.A →+* W) : Prop :=
  ∃ g : 𝒜.A ⧸ Ideal.span {𝒜.P.t (Fin.last n)} →+* W, g.comp (Ideal.Quotient.mk _) = f ∧ IsStalk p g (residue W)

theorem exists_stalkV {z : Point 𝒜.A} (le : 𝒜.AugmentationIdealModP ≤ z.ker) : ∃ (W : Type) (_ : CommRing W) (_ : IsCNL W) (f : 𝒜.A →+* W) (γ : z.k →+* ResidueField W),
    IsAlgClosed (ResidueField W) ∧ IsStalkV f ∧ IsMoved γ ∧ (residue W).comp f = γ.comp z.f := by
  obtain ⟨K, _, _, γ, mv⟩ := exists_moved z.k
  have : CharP z.k p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa using le (InitialPoints₂.p_mem 𝒜))
  have : CharP K p := charP_of_injective_ringHom γ.injective p
  have := FFinite.of_completeNoetherianLocal p 𝒜.A
  obtain ⟨W, _, g, r, st, e⟩ := exists_isStalk p (γ.comp (Ideal.Quotient.lift (Ideal.span {𝒜.P.t (Fin.last n)}) z.f
    ((Ideal.span_singleton_le_iff_mem _).2 (le (InitialPoints₂.t_mem 𝒜 _)))))
  have := st.cnl
  have := IsLocalHom.of_surjective r st.surj
  let i := RingEquiv.ofBijective (ResidueField.lift r) ⟨RingHom.injective _, .of_comp (g := residue W) st.surj⟩
  exact ⟨W, _, st.cnl, _, i.symm.toRingHom.comp γ, .of_ringEquiv _ _ i.symm, ⟨g, rfl, st.cnl, residue_surjective, st.etale, st.flat⟩,
    mv.comp (.id _) _, RingHom.ext fun a => i.eq_symm_apply.2 (RingHom.congr_fun e a)⟩

namespace IsStalkV
variable [IsCNL W] {f : 𝒜.A →+* W} (h : IsStalkV f)
include h

theorem last : f (𝒜.P.t (Fin.last n)) = 0 := by obtain ⟨g, rfl, -⟩ := h; simp

theorem memAt {I : Ideal 𝒜.A} {x} (m : f x ∈ I.map f) : MemAt ((maximalIdeal W).comap f) (I ⊔ Ideal.span {𝒜.P.t (Fin.last n)}) x := by
  obtain ⟨g, rfl, st⟩ := h
  rw [← Ideal.map_map] at m
  obtain ⟨s, hs, m⟩ := memAt_of_flat st.flat m
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  exact ⟨s, hs, Ideal.mem_quotient_iff_mem_sup.1 m⟩

theorem generic (cl : Clean (n + 1) b S) [IsLocalRing R] {c : W →+* R} (H : Hull f c) : (maximalIdeal R).comap (c.comp f) = 𝒜.AugmentationIdealModP := by
  rw [← Ideal.comap_comap, H.comap]
  refine le_antisymm (fun x m => ?_) Ideal.le_comap_map
  obtain ⟨s, hs, m⟩ := h.memAt m
  rw [sup_eq_left.2 ((Ideal.span_singleton_le_iff_mem _).2 (InitialPoints₂.t_mem 𝒜 _))] at m
  exact ((InitialPoints₂.normal 𝒜 cl).1.mem_or_mem m).resolve_left fun k => hs fun u => H.comap.ge (Ideal.mem_map_of_mem f k) (u.map c)

theorem coord [IsAlgClosed (ResidueField W)] (cl : Clean (n + 1) b S) {z : Point 𝒜.A} (le : 𝒜.AugmentationIdealModP ≤ z.ker) (e : (maximalIdeal W).comap f = z.ker)
    (sm : (z.comap 𝒜.ι).tangentDim (ts _ b S) ≤ expectedDimension (n + 1) S) : IsCoord (Matrix.vecCons (p : W) (f ∘ Fin.init 𝒜.P.t)) := by
  have tle : Ideal.span {𝒜.P.t (Fin.last n)} ≤ 𝒜.AugmentationIdealModP := (Ideal.span_singleton_le_iff_mem _).2 (InitialPoints₂.t_mem 𝒜 _)
  have reg : IsRegularLocalRing (W ⧸ 𝒜.AugmentationIdealModP.map f) := by
    have le' : I0 _ b S ≤ (z.comap 𝒜.ι).ker := fun _ m => le (Ideal.mem_map_of_mem 𝒜.ι m)
    have eq : Ideal.span (ts (n + 1) b S) ⊔ .span {(p : Y (n + 1) b S)} = I0 _ b S := by rw [sup_comm, ← Ideal.span_insert]; rfl
    have hp := le' (Ideal.subset_span (.inl rfl))
    have cut : IsCut p (Ideal.span (ts (n + 1) b S)) (expectedDimension (n + 1) S) := by
      classical
      obtain ⟨a, π, s, h1, h2, h3⟩ := cl.toOk.isCut
      have := (Finset.card_image_le (s := .univ) (f := (upt (n + 1) b S).t)).trans (Finset.card_fin _).le
      simpa using IsCut.sup (I := ⊥) (d := expectedDimension (n + 1) S) (Finset.univ.image (upt (n + 1) b S).t) ⟨a, π, s, h1, h2, by omega⟩
    have reg := cut.regular (le_sup_left.trans (eq.le.trans le')) hp (by rwa [Point.tangentDim, Der_span (Ideal.span_le.1 (le_sup_left.trans (eq.le.trans le')))])
    rw [eq] at reg
    have := FFinite.of_completeNoetherianLocal p 𝒜.A
    have : CharP (ResidueField W) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
      simpa only [map_natCast] using (residue_eq_zero_iff _).2 (Ideal.mem_comap.1 (e.ge (le (InitialPoints₂.p_mem 𝒜)))))
    obtain ⟨W', _, g', r, st', e'⟩ := exists_isStalk p ((residue W).comp f)
    have := st'.cnl
    have := Stalk.isFFinite p st'.surj
    have ce : (maximalIdeal W').comap g' = z.ker := by rw [← ker_eq_maximalIdeal r st'.surj, RingHom.comap_ker, e', ← RingHom.comap_ker, ker_residue, e]
    have reg := regular_of_etale (st'.etale.comp (InitialPoints₂.etale 𝒜)) (P := (z.comap 𝒜.ι).ker) (congrArg (Ideal.comap 𝒜.ι) ce) le' hp reg
    rw [← Ideal.map_map, ← Base.AugmentationIdealModP] at reg
    obtain ⟨g, rfl, st⟩ := h
    obtain ⟨i, hi, -⟩ := (Stalk.quotient st' _ (Ideal.map_le_iff_le_comap.2 (by
      rw [ker_eq_maximalIdeal r st'.surj, ce]; exact tle.trans le))).unique st (Ideal.Quotient.ringHom_ext e')
    refine .of_ringEquiv ((DoubleQuot.quotQuotEquivQuotOfLE (Ideal.map_mono (f := g') tle)).symm.trans (Ideal.quotientEquiv _ _ i ?_))
    rw [Ideal.map_map, Ideal.map_map]
    exact congrArg (Ideal.map · _) (RingHom.ext fun a => (hi a).symm)
  rw [map_I0 h.last] at reg
  obtain ⟨g, rfl, st⟩ := h
  have := isCompleteNoetherianLocal_quotient₂ (tle.trans (le.trans (le_maximalIdeal_of_isPrime _)))
  have fr := Box.frame_quot (InitialPoints₂.normal 𝒜 cl).2.2 (Fin.castSucc_injective _) (Ideal.Quotient.mk (Ideal.span {𝒜.P.t (Fin.last n)}))
    Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker, ← Fin.succAbove_last, Fin.range_succAbove, compl_compl, Set.image_singleton]; rfl)
  have eq : Matrix.vecCons (p : W) (g.comp (Ideal.Quotient.mk _) ∘ Fin.init 𝒜.P.t) =
      g ∘ Ideal.Quotient.mk _ ∘ Matrix.vecCons (p : 𝒜.A) 𝒜.P.t ∘ Fin.castSucc := funext (Fin.cases (by simp) fun _ => rfl)
  rw [eq] at reg ⊢
  exact coord_of_flat st.flat fr reg

theorem exists_hull [IsAlgClosed (ResidueField W)] (co : IsCoord (Matrix.vecCons (p : W) (f ∘ Fin.init 𝒜.P.t))) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsCNL R) (c : W →+* R), Hull f c := by
  have := FFinite.of_completeNoetherianLocal p W
  have : (𝒜.AugmentationIdealModP.map f).IsPrime := map_I0 h.last ▸ co.isFrame.prime
  obtain ⟨R, _, _, c, al⟩ := ArtinAllFields.Sheet.exists_along p (le_refl (𝒜.AugmentationIdealModP.map f))
  have := al.noetherian
  have : IsAdicComplete (maximalIdeal R) R := al.map ▸ al.complete
  refine ⟨R, _, {}, c, h.last, co, al.map, fun k => ?_, al.map ▸ al.dense⟩
  rw [← al.map, ← Ideal.map_pow c]
  refine le_antisymm (fun x m => ?_) Ideal.le_comap_map
  obtain ⟨s, hs, m⟩ := memAt_of_flat al.flat m
  rw [al.comap] at hs
  rw [map_I0 h.last] at hs m ⊢
  exact co.isFrame.mem_of_mul_mem hs m

variable [IsCNL R] {c : W →+* R} (H : Hull f c) (Γ : GenericLocalData Th 𝒜)
include H

theorem exists_isLocalHom_comp_c_eq_comp : ∃ g : Γ.C →+* R, IsLocalHom g ∧ g.comp Γ.c = c.comp f := by
  have gen := h.generic Γ.ready.toClean H
  obtain ⟨g, hg⟩ := exists_extend (c := Γ.c) (by simpa [InitialPoints₂.t_mem] using Γ.comap_pow 1) gen Γ.dense fun k => by
    rw [Γ.comap_pow]
    exact sup_le (gen ▸ Ideal.le_comap_pow _ k) (by simp [h.last])
  refine ⟨g, ((local_hom_TFAE g).out 1 3).2 ?_, hg⟩
  rw [← Γ.max, Ideal.map_map, hg, ← Ideal.map_map, H.max]

theorem descend {g : Γ.C →+* R} (hg : g.comp Γ.c = c.comp f) {r w} (e : g r = c w) :
    RegAt Γ.c (maximalIdeal Γ.C) ((maximalIdeal W).comap f) r := fun k => by
  obtain ⟨s, hs, a, m⟩ := Γ.dense r k
  have us : IsUnit (Γ.c s) := not_not.1 fun u => hs (by simpa [InitialPoints₂.t_mem] using (Γ.comap_pow 1).le (x := s) (by simpa using u))
  have m' := Ideal.mem_map_of_mem g m
  rw [Ideal.map_pow, ← Γ.max, Ideal.map_map, hg, ← Ideal.map_map, H.max] at m'
  have hg (x) : g (Γ.c x) = c (f x) := RingHom.congr_fun hg x
  have m' : f s * w - f a ∈ 𝒜.AugmentationIdealModP.map f ^ k := (H.comap_pow k).le (by simpa [hg, e] using m')
  obtain ⟨u, hu, mem⟩ := h.memAt (I := Ideal.span {s} ⊔ 𝒜.AugmentationIdealModP ^ k) (x := a) (by
    rw [Ideal.map_sup, Ideal.map_pow, Ideal.map_span, Set.image_singleton]
    exact Ideal.mem_span_singleton_sup.2 ⟨w, _, neg_mem m', by ring⟩)
  rw [sup_assoc, ← Γ.comap_pow] at mem
  obtain ⟨x, y, hy, eq⟩ := Ideal.mem_span_singleton_sup.1 mem
  refine ⟨u, hu, x, (Ideal.unit_mul_mem_iff_mem _ us).1 ?_⟩
  convert add_mem (Ideal.mul_mem_left _ (Γ.c u) m) (Ideal.mem_comap.1 hy) using 1
  rw [eq_sub_of_add_eq' eq]
  simp only [map_sub, map_mul]; ring

end IsStalkV
end ArtinAllFields.EisensteinContinuation₃.CollisionDescent
