import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.GlobalComparison
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.Quotient
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.LocalModel
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.GlobalModelMaps
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.ResidualModelExistence

noncomputable section
namespace ArtinSoluble.R.ModelComparison₂
open Matrix Function Lines IsLocalRing Setting

theorem mem_iff_cone {p : ℕ} [Fact p.Prime] {D : Setting p} {B : D.Layer} {Q : Finset D.Probe} {A S R M ν I0 I J0 J κ : Type}
    [CommRing A] [CommRing S] [IsDomain S] [CommRing R] [Algebra R S] [Fintype ν] [Fintype I0] [Fintype J0] [Fintype κ]
    [AddCommGroup M] [Module A M] [Module S M] [Module R M] [IsScalarTower R S M] (r : Reduction A S) (hA : ∀ a (x : M), r.π a • x = a • x)
    (W : Bundle r.u D.Probe D.GK) (j : Relabel D) {Γ : Submonoid S} (hM : ∀ t ∈ Γ, Bijective fun x : M => t • x)
    {T : FunctorComplex R ν I0 I κ} {Y : FunctorComplex R ν J0 J Empty} (f : T.Hom Y) (Θ : κ → Prop) (C : Matrix (B.Places Q ⊕ B.Places Q) (Fin T.P.n) R)
    (h0 : ∀ (M : Type) [AddCommGroup M] [Module R M] (a : I0 → M), mvec C (mvec T.D0 a) = 0)
    (ex : ∀ y : PrimeSpectrum S, Γ ≤ y.asIdeal.primeCompl → ∀ x : _ → y.asIdeal.ResidueField,
      mvec (T.QuotientDifferential Θ) x = 0 → mvec C x = 0 → ∃ z, mvec T.D0 z = x)
    (inj : ∀ y : PrimeSpectrum S, Γ ≤ y.asIdeal.primeCompl → ∀ a : _ → y.asIdeal.ResidueField, mvec Y.D0 a = 0 → a = 0)
    (su : ∀ y : PrimeSpectrum S, Γ ≤ y.asIdeal.primeCompl → Surjective (mvec (M := y.asIdeal.ResidueField) (T.QuotientDifferential Θ)) ∧
      ∀ z : _ → y.asIdeal.ResidueField, mvec Y.P.B z = 0 → ∃ x w, mvec f.φ1 x + mvec Y.D0 w = z ∧ mvec (T.QuotientDifferential Θ) x = 0)
    (gauss : Γ ≤ (⊥ : PrimeSpectrum S).asIdeal.primeCompl → ∀ y, j.un y ∈ W.lat Q 1 ↔ ∃ x : _ → (⊥ : PrimeSpectrum S).asIdeal.ResidueField,
      mvec (T.QuotientDifferential Θ) x = 0 ∧ (∃ a, mvec Y.D0 a = mvec f.φ1 x) ∧ mvec C x = algebraMap S _ ∘ r.π ∘ y)
    (x : _ → M) (hx : mvec (T.QuotientDifferential Θ) x = 0) : W.Mem B.sub Q (j.un (mvec C x)) ↔ ∃ a, mvec Y.D0 a = mvec f.φ1 x := by
  classical
  obtain ⟨U, hU⟩ : ∃ U : Matrix _ (Fin T.P.m ⊕ {k // ¬ Θ k}) R, U * T.QuotientDifferential Θ = Y.D1 * f.φ1 :=
    f.exists_U.elim fun U e => ⟨fromCols U 0, by simp [FunctorComplex.QuotientDifferential, fromCols_mul_fromRows, ← e, Subsingleton.elim f.α 0]⟩
  have sp {α β M : Type} (v : α ⊕ β → M) : ∃ a b, Sum.elim a b = v := ⟨_, _, Sum.elim_comp_inl_inr v⟩
  let E := fromRows (fromCols (T.QuotientDifferential Θ) 0) (fromCols f.φ1 (0 - Y.D0))
  let K := fromCols C (0 : Matrix _ J0 R)
  have hE {M : Type} [AddCommGroup M] [Module R M] (x) (a : _ → M) :
      mvec E (Sum.elim x a) = Sum.elim (mvec (T.QuotientDifferential Θ) x) (mvec f.φ1 x - mvec Y.D0 a) ∧ mvec K (Sum.elim x a) = mvec C x := by
    simp only [E, K, mv_fromRows, mv_fromCols, sub_mv, zero_mv, Sum.elim_comp_inl, Sum.elim_comp_inr, add_zero, add_sub, and_self]
  have z {α β M : Type} [Zero M] (a : α → M) (b : β → M) : Sum.elim a b = 0 ↔ a = 0 ∧ b = 0 := by simp [funext_iff]
  have im {M : Type} [AddCommGroup M] [Module R M] (v : _ → M) : (∃ x, mvec E x = 0 ∧ mvec K x = v) ↔
      ∃ x, mvec (T.QuotientDifferential Θ) x = 0 ∧ (∃ a, mvec Y.D0 a = mvec f.φ1 x) ∧ mvec C x = v := by
    refine ⟨fun ⟨x, h⟩ => ?_, fun ⟨x, h, ⟨a, e⟩, c⟩ => ⟨Sum.elim x a, by simp [hE, h, e, c]⟩⟩
    obtain ⟨x, a, rfl⟩ := sp x
    simp only [hE, z, sub_eq_zero] at h
    exact ⟨x, h.1.1, ⟨a, h.1.2.symm⟩, h.2⟩
  have hF {M : Type} [AddCommGroup M] [Module R M] (x) (b : _ → M) :
      mvec (fromCols (0 - U) Y.D1) (Sum.elim (mvec (T.QuotientDifferential Θ) x) b) = mvec Y.D1 (b - mvec f.φ1 x) := by
    rw [mv_fromCols, Sum.elim_comp_inl, Sum.elim_comp_inr, sub_mv, zero_mv, ← matVec_mul, hU, matVec_mul, mv_sub]; abel
  rw [mem_iff_image r hA W j hM (fromRows T.D0 f.φ0) E K ?_ ?_ (fromCols (0 - U) Y.D1) ?_ ?_ fun hy y => (gauss hy y).trans (im _).symm]
  · simp only [j.inverse_injective.eq_iff, im]
    refine ⟨fun ⟨y, hy, ⟨b, hb⟩, e⟩ => ?_, fun h => ⟨x, hx, h, rfl⟩⟩
    obtain ⟨a, ha⟩ := exact_of_points hM (D := fromRows (T.QuotientDifferential Θ) C) (fun a => mv_fromRows_eq_zero.2 ⟨T.mulVec_Dq_mulVec_D0 _ a, h0 _ a⟩)
      (fun y hy x e => (mv_fromRows_eq_zero.1 e).elim (ex y hy x)) (y - x) (mv_fromRows_eq_zero.2 (by simp [mv_sub, hx, hy, e]))
    exact ⟨b - mvec f.φ0 a, by rw [mv_sub, FunctorComplex.Hom.D0_φ0, ha, hb, mv_sub, sub_sub_cancel]⟩
  · intro M _ _ a
    rw [mv_fromRows_eq_zero, mv_fromRows T.D0]
    simp [hE, T.mulVec_Dq_mulVec_D0, h0, f.D0_φ0]
  · intro y hy x h
    obtain ⟨x, b, rfl⟩ := sp x
    simp only [mv_fromRows_eq_zero, hE, z] at h
    obtain ⟨a, rfl⟩ := ex y hy x h.1.1 h.2
    rw [← f.D0_φ0, ← mv_sub] at h
    exact ⟨a, by rw [mv_fromRows, sub_eq_zero.1 (inj y hy _ h.1.2)]⟩
  · intro x
    obtain ⟨x, b, rfl⟩ := sp x
    rw [(hE x b).1, hF, mv_sub, mv_sub, show mvec Y.D1 (mvec Y.D0 b) = 0 from mv_fromRows_eq_zero.2 ⟨Y.B_D0 b, Y.S_D0 b⟩]; simp
  · intro y hy v h
    obtain ⟨x, b, rfl⟩ := sp v
    obtain ⟨x, rfl⟩ := (su y hy).1 x
    obtain ⟨x', w, e, e'⟩ := (su y hy).2 _ (mv_fromRows_eq_zero.1 ((hF x b).symm.trans h)).1
    exact ⟨Sum.elim (x + x') (0 - w), by
      rw [(hE _ _).1, mv_add, mv_add, mv_sub, mv_zero, e', add_zero, zero_sub, sub_neg_eq_add, add_assoc, e, add_sub_cancel]⟩

variable {p : ℕ} [Fact p.Prime] {D : Setting p} [D.Strict] {X : Slice D} (V : Small X) {B B' : D.Layer} {Q Q' : Finset D.Probe}
  {t : Bool} (r : Reps B t) (r' : Reps B' t) (h : B.Splits Q) {M : Type} [AddCommGroup M]

namespace Small
section
variable [Module V.R M]

theorem mvec_localModelOverBottom_d (x) (a : _ → M) : mvec ((V.localModelOverBottom r).d x) a =
    mvec (V.res B ⟨x.2, x.2.2.2⟩) (fun i => a (x.1, i)) - fun i => a (x.1, i) := by
  rw [localModelOverBottom_d, matVec_mul, sub_mv, matVec_one, mv_pick]

theorem ev_homLoc {x : _ → M} (hx : mvec (V.residualModelX h).T.P.B x = 0) (z) :
    (V.localModelOverBottom r).P.ev (mvec (V.homLoc r h).φ1 x) z = (V.residualModelX h).cocycleOfSolution x ⟨z.2, z.2.2.2⟩ :=
  ((V.homLoc r h).ev_φ1 hx z).trans (matVec_one _)

theorem loc_null {x : _ → M} (hx : mvec (V.residualModelX h).T.P.B x = 0) :
    (∃ a, mvec (V.localModelOverBottom r).D0 a = mvec (V.homLoc r h).φ1 x) ↔ (V.residualModelX h).cocycleOfSolution x ∈ trivialOn ((V.res B).tensor M) (D.strictAt t) := by
  simp only [(V.localModelOverBottom r).D0_eq ((V.homLoc r h).B_φ1 hx), V.ev_homLoc r h hx, mvec_localModelOverBottom_d]
  refine ⟨fun ⟨a, ha⟩ w hw => ?_, fun H => ?_⟩
  · obtain ⟨k, g, hg, rfl⟩ := r.isReps.surj w hw
    exact ⟨_, IsContCocycle.trivial_smul (z := r.v k) ((V.residualModelX h).coc_mem_globalCocycleFamily hx).1 (x := fun i => a (k, i))
      (fun d hd => ha ⟨k, d, hd, d.2⟩) ⟨g, hg⟩⟩
  · choose a ha using fun k => H _ (r.isReps.mem k)
    exact ⟨fun i => a i.1 i.2, fun z => ha z.1 _ z.2.2.1⟩

theorem loc_nat (h' : B'.Splits Q') (hB : B' ≤ B) (hQ : Q ⊆ Q') (g : D.GK) {x : _ → M} (hx : mvec (V.residualModelX h).T.P.B x = 0) :
    ∃ w, mvec (V.localModelOverBottom r').D0 w = mvec (V.localModelHom r r' hB g).φ1 (mvec (V.homLoc r h).φ1 x) -
      mvec (V.homLoc r' h').φ1 (mvec (V.cocycleModelHom h h' hB hQ g).φ1 x) := by
  have b1 := (V.homLoc r h).B_φ1 hx
  have b2 := (V.cocycleModelHom h h' hB hQ g).B_φ1 hx
  have key : ∀ (γ : D.GK) (hγ : γ ∈ B.sub) y, mvec (V.ρ (g * γ)) ((V.residualModelX h).cocycleOfSolution x (baseLayerConj hB (g * γ) y)) -
      mvec (V.ρ g) ((V.residualModelX h).cocycleOfSolution x (baseLayerConj hB g y)) =
      mvec (V.res B' y) (mvec (V.ρ g) ((V.residualModelX h).cocycleOfSolution x ⟨γ, hγ⟩)) - mvec (V.ρ g) ((V.residualModelX h).cocycleOfSolution x ⟨γ, hγ⟩) := fun γ hγ y => by
    have := congrArg ((V.residualModelX h).cocycleOfSolution x) (show (⟨γ, hγ⟩ : B.U.toSubgroup) * baseLayerConj hB (g * γ) y = baseLayerConj hB g y * ⟨γ, hγ⟩ from
      Subtype.ext (by change (γ : 𝔾 p) * (((g : 𝔾 p) * γ)⁻¹ * y * (g * γ)) = (g : 𝔾 p)⁻¹ * y * g * γ; group))
    rw [IsContCocycle.mul ((V.residualModelX h).coc_mem_globalCocycleFamily hx).1, IsContCocycle.mul ((V.residualModelX h).coc_mem_globalCocycleFamily hx).1] at this
    rw [← matVec_mul, ← V.rho_mul_res_baseLayerConj hB, map_mul, matVec_mul, matVec_mul, ← mv_sub, ← mv_sub]
    exact congrArg _ (sub_eq_sub_iff_add_eq_add.2 ((add_comm _ _).trans (this.trans (add_comm _ _))))
  refine ⟨fun i => mvec (V.ρ g) ((V.residualModelX h).cocycleOfSolution x ⟨r.γ (g⁻¹ • r'.v i.1), r.γ_mem _⟩) i.2,
    ((V.localModelOverBottom r').D0_eq (by rw [mv_sub, FunctorComplex.Hom.B_φ1 _ b1, FunctorComplex.Hom.B_φ1 _ b2, sub_self])).2 fun z => ?_⟩
  rw [map_sub, Pi.sub_apply, V.ev_homLoc r' h' b2, FunctorComplex.Hom.ev_φ1 _ b1, V.ev_homLoc r h hx, mvec_localModelOverBottom_d, GlobalStrictModel.cocycleOfSolution.eq_1 (V.residualModelX h'),
    FunctorComplex.Hom.ev_φ1 _ hx]
  exact key _ (r.γ_mem _) ⟨z.2, z.2.2.2⟩

variable {Θ : B.Places Q → Prop} {ι : Type} [Fintype ι] {σ : ι → B.Places Q}

theorem pt_loc {k : Type} [Field k] [Algebra V.R k] (H : IsPt (K := B.U) k (V.res B) (fun w : B.Places Q => B.marked w.1 w.2)
    (fun w => V.ρ (B.lift w.2)⁻¹ 0) Θ σ) (z : _ → k) (hz : mvec (V.localModelOverBottom r).P.B z = 0) :
    ∃ x w, mvec (V.homLoc r h).φ1 x + mvec (V.localModelOverBottom r).D0 w = z ∧ mvec ((V.residualModelX h).T.QuotientDifferential Θ) x = 0 := by
  classical
  have L := H.lined (le_side B false)
  obtain ⟨c, hc, e⟩ := L.bundle_onto (k := k) L.odd H.pt k r.v (fun j => Setting.Strict.subset D t (r.isReps.mem j)) r.isReps.inj
    (fun j g => (V.localModelOverBottom r).P.ev z ⟨j, g⟩) fun j =>
      (isContCocycle_base (ρ := (V.res B).res inf_le_right) (R' := k)).2 ((V.localModelOverBottom r).P.ev_mem hz j)
  choose a ha using e
  obtain ⟨h1, h2⟩ := H.mem_globalCocycleFamily (V.fixed h) (isContCocycle_base.1 hc)
  obtain ⟨x, hx, e⟩ := (V.residualModelX h).T.P.ev_surj h1
  replace e : (V.residualModelX h).cocycleOfSolution x = c := e
  refine ⟨x, 0 - fun i => a i.1 i.2, ?_, (FunctorComplex.mulVec_Dq_eq_zero_iff _).2 ⟨hx, fun i hi => by rw [GlobalStrictModel.mv_S, e, h2 i hi, map_zero]⟩⟩
  rw [mv_sub, mv_zero, ((V.localModelOverBottom r).D0_eq (x := mvec (V.homLoc r h).φ1 x - z)
    (by rw [mv_sub, FunctorComplex.Hom.B_φ1 _ hx, hz, sub_self])).2 fun y => ?_]
  · abel
  rw [map_sub, Pi.sub_apply, V.ev_homLoc r h hx, e, ha y.1 y.2, mvec_localModelOverBottom_d, add_sub_cancel_left]
  exact congrArg (· - _) (matVec_map_algebraMap (R' := k) _ _)

theorem loc_inj (H : Reg (K := B.U) M (V.res B)) (a : _ → M) (ha : mvec (V.localModelOverBottom r).D0 a = 0) : a = 0 :=
  funext fun i => congrFun (H _ (Setting.Strict.subset D t (r.isReps.mem i.1)) (fun j => a (i.1, j)) fun g hg =>
    sub_eq_zero.1 ((V.mvec_localModelOverBottom_d r ⟨i.1, g, hg, g.2⟩ a).symm.trans ((V.localModelOverBottom r).D0_eq_zero.1 ha _))) i.2

theorem on_face [Module (Iwasawa X.Λbar D.Γ) M] [IsScalarTower V.R (Iwasawa X.Λbar D.Γ) M] {Γ : Submonoid (Iwasawa X.Λbar D.Γ)}
    (hM : ∀ t ∈ Γ, Bijective fun x : M => t • x) (hQ : Q' ⊆ Q)
    (H : ∀ y : D.Pt X.toSliceRing, Γ ≤ y.asIdeal.primeCompl → B.Sufficient y Q') :
    (∀ a : _ → M, mvec (V.localModelOverBottom r).D0 a = 0 → a = 0) ∧ Surjective (mvec (M := M) (V.localModelOverBottom r).D1) ∧
    (∀ z : _ → M, mvec (V.localModelOverBottom r).D1 z = 0 → ∃ x w, mvec (V.homLoc r h).φ1 x + mvec (V.localModelOverBottom r).D0 w = z ∧
      mvec ((V.residualModelX h).T.QuotientDifferential fun w => w.1.1 ∈ Q') x = 0) := by
  have pt := fun y hy => V.isPt (H y hy) hQ
  refine ⟨inj_of_points hM fun y hy => V.loc_inj r (pt y hy).reg, fun z => ?_, fun z hz => ?_⟩
  · obtain ⟨x, hx⟩ := surj_of_points hM (N := (V.localModelOverBottom r).P.B) (fun y hy =>
      (exists_pres_localCocycleFamily (K := B.U) (ρ := V.res B) (V.rep.res _) r.v).choose_spec (fun j => Setting.Strict.subset D t (r.isReps.mem j)) _ (pt y hy).reg_tate)
      (z ∘ .inl)
    exact ⟨x, funext (Sum.forall.2 ⟨congrFun hx, isEmptyElim⟩)⟩
  · exact lift_of_points hM _ _ _ _ (V.localModelOverBottom r).B_D0 (fun _ _ _ x hx => (V.homLoc r h).B_φ1 ((FunctorComplex.mulVec_Dq_eq_zero_iff _).1 hx).1)
      (fun y hy => ⟨(V.residualModelX h).pt_surj (pt y hy), V.pt_loc r h (pt y hy)⟩) z (mv_fromRows_eq_zero.1 hz).1

theorem mem_lineSpace {k : Type} [Field k] [Algebra V.R k] (H : IsPt (K := B.U) k (V.res B) (fun w : B.Places Q => B.marked w.1 w.2)
    (fun w => V.ρ (B.lift w.2)⁻¹ 0) Θ σ) {v} : v ∈ ((V.res B).base k).lineSpace V.R (pPlaces p) (D.strictAt t)
      (fun i => B.marked (σ i).1 (σ i).2) (fun i => algebraMap V.R _ ∘ V.ρ (B.lift (σ i).2)⁻¹ 0) ↔
    ∃ x, mvec ((V.residualModelX h).T.QuotientDifferential Θ) x = 0 ∧ (∃ a, mvec (V.localModelOverBottom r).D0 a = mvec (V.homLoc r h).φ1 x) ∧ mvec ((V.residualModelX h).C σ) x = v := by
  have tr (c) (Z : Set (Place p)) : c ∈ trivialOn ((V.res B).base k).lin Z ↔ c ∈ trivialOn ((V.res B).tensor k) Z := by
    simp only [mem_trivialOn, MatRep.lin, MatRep.base_tensor]
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨h1, h2⟩ := H.mem_globalCocycleFamily (V.fixed h) (isContCocycle_base.1 hc.1)
    obtain ⟨x, hx, e⟩ := (V.residualModelX h).T.P.ev_surj h1
    obtain rfl : (V.residualModelX h).cocycleOfSolution x = c := e
    refine ⟨x, (FunctorComplex.mulVec_Dq_eq_zero_iff _).2 ⟨hx, fun i hi => by rw [GlobalStrictModel.mv_S, h2 i hi, map_zero]⟩, (V.loc_null r h hx).2 ((tr _ _).1 hc.2), ?_⟩
    rw [GlobalStrictModel.mv_C]; ext (i | i) <;> exact (dot_alg _ _).symm
  · rintro ⟨x, hx, e, rfl⟩
    refine ⟨_, ⟨(V.residualModelX h).coc_mem_cocycles H hx, (tr _ _).2 ((V.loc_null r h ((FunctorComplex.mulVec_Dq_eq_zero_iff _).1 hx).1).1 e)⟩, ?_⟩
    rw [GlobalStrictModel.mv_C]; ext (i | i) <;> exact dot_alg _ _

theorem mem_strict [X.Principal] [Module (Iwasawa X.Λ D.Γ) M] [Module (Iwasawa X.Λbar D.Γ) M] [IsScalarTower V.R (Iwasawa X.Λbar D.Γ) M]
    {Γ : Submonoid (Iwasawa X.Λbar D.Γ)} (hM : ∀ t ∈ Γ, Bijective fun x : M => t • x) (hQ : Q' ⊆ Q)
    (H : ∀ y : D.Pt X.toSliceRing, Γ ≤ y.asIdeal.primeCompl → B.Sufficient y Q') (hA : ∀ a (x : M), (X.reduction D.Γ).π a • x = a • x)
    {W} {j : Relabel D} (gauss : B.Sufficient (⊥ : D.Pt X.toSliceRing) Q' → AtGauss (X := X) W j (D.strictAt t) B Q') (x : _ → M)
    (hx : mvec ((V.residualModelX h).T.QuotientDifferential fun w => w.1.1 ∈ Q') x = 0) :
    W.Mem B.sub Q' (j.un (mvec ((V.residualModelX h).C (incl B hQ)) x)) ↔ ∃ a, mvec (V.localModelOverBottom r).D0 a = mvec (V.homLoc r h).φ1 x :=
  have pt := fun y hy => V.isPt (H y hy) hQ
  mem_iff_cone (X.reduction D.Γ) hA W j hM (V.homLoc r h) _ _ (fun _ _ _ => (V.residualModelX h).C_D0) (fun y hy _ => (V.residualModelX h).pt_exact (pt y hy))
    (fun y hy => V.loc_inj r (pt y hy).reg) (fun y hy => ⟨(V.residualModelX h).pt_surj (pt y hy), V.pt_loc r h (pt y hy)⟩)
    (fun hy y => (gauss (H ⊥ hy) y).trans ((V.mem_galSpace (H ⊥ hy) hQ _).trans (V.mem_lineSpace r h (pt ⊥ hy)))) x hx

end

open Glue ArtinSoluble.Cech
variable [X.Principal] {S : Type} [CommRing S] [Algebra (Iwasawa X.Λ D.Γ) S] {f : Fin 5 → Iwasawa X.Λ D.Γ}

theorem mem_pre_iff [Module S M] {ν I0 I κ : Type} [Fintype ν] [Fintype I0] (T : FunctorComplex V.R ν I0 I κ) {Θ} {x : _ → M} :
    x ∈ (V.mat3 S T).pre (Sum.elim (fun _ => False) Θ) M ↔ mvec ((T.QuotientDifferential Θ).map (V.lift S)) x = 0 :=
  ⟨fun h => funext (Sum.forall.2 ⟨fun i => h (.inl i) id, fun i => h (.inr i.1) i.2⟩),
    fun h => Sum.forall.2 ⟨fun i _ => congrFun h (.inl i), fun i hi => congrFun h (.inr ⟨i, hi⟩)⟩⟩

theorem cmem_iff_exists_mulVec_eq [Module S M] [Module (Iwasawa X.Λ D.Γ) M] [IsScalarTower (Iwasawa X.Λ D.Γ) S M] {j : Relabel D} {a : Dat X f}
    (H : Fits j (D.strictAt t) B Q a) (I : Face) (hM : Bundle.Lives (algebraMap X.Λ (Iwasawa X.Λ D.Γ) X.u) 1 (mon f I) M) (x : _ → M)
    (hx : mvec (((V.residualModelX h).T.QuotientDifferential fun w => w.1.1 ∈ a.faceIndexUnion I).map (V.lift S)) x = 0) (v : _ → _ → M)
    (fn : Bundle.IsFn a.N ((a.faceIndexUnion I).disjSum (a.faceIndexUnion I)) v)
    (e : B.toFin _ (j.fn v) = mvec (((V.residualModelX h).C (incl B (H.sub I))).map (V.lift S)) x) : a.W.IsAdicSection a.N (a.faceIndexUnion I) v ↔
      ∃ b, mvec ((V.localModelOverBottom r).D0.map (V.lift S)) b = mvec ((V.homLoc r h).φ1.map (V.lift S)) x := by
  have k (x : M) : uS X S • x = 0 := by rw [algebraMap_smul, ← hM.1 x, pow_one]
  let := modBar k
  let := V.mod k
  have := V.tower k
  have hA (a) (x : M) : (X.reduction D.Γ).π a • x = a • x := (liftBar_smul k a x).trans (algebraMap_smul S a x)
  rw [H.N] at fn ⊢
  rw [Bundle.isAdicSection_iff_mem_of_pow_smul_zero hM.1, ← j.inverse_fn fn, e]
  exact V.mem_strict r h (Γ := (mon f I).map (X.reduction D.Γ).π) (by rintro _ ⟨t, ht, rfl⟩; simpa only [hA] using hM.2 t ht) (H.sub I)
    (fun y hy => H.red I y fun s hs => hy ⟨s, hs, rfl⟩) hA H.gauss x hx

theorem exists_local_comparison_over_homLoc {ι : Type} [Preorder ι] (F : Glue.Family D.Probe D.GK ι (algebraMap X.Λ (Iwasawa X.Λ D.Γ) X.u) f) (a : ι)
    {j : Relabel D} (cX : Std V S j (V.residualModelX h) (F.datum none a)) (cS : Fits j (D.strictAt t) B Q (F.datum (some t) a))
    (H : ∀ I (y : D.Pt X.toSliceRing), (∀ t ∈ mon f I, (X.reduction D.Γ).π t ∉ y.asIdeal) →
      B.Sufficient y ((F.datum none a).faceIndexUnion I)) :
    ∃ E : Cmp (algebraMap _ S ∘ f) (V.mat3 S (V.localModelOverBottom r)) (fun _ _ => False) ((F.inc (.bar _ f S) t).coker.obj a),
      cX.toCmp.Over E (V.toMatrixComplexHom S (V.homLoc r h)) ((F.inc (.bar _ f S) t).toCoker.app a) := by
  have kill := onFace_kill (uS X S) (algebraMap _ S ∘ f)
  have bij (I) : letI := modBar (kill I)
      ∀ t ∈ (mon f I).map (X.reduction D.Γ).π, Bijective fun x : OnFace (uS X S) (algebraMap _ S ∘ f) I => t • x := by
    rintro _ ⟨s, hs, rfl⟩
    have := smul_bijective (A := S ⧸ Ideal.span {uS X S}) (T := mon (algebraMap _ S ∘ f) I) (t := algebraMap _ S s)
      (by rw [mon_map]; exact ⟨s, hs, rfl⟩)
    rwa [← funext (liftBar_smul (kill I) s)] at this
  have face := fun I => letI := modBar (kill I); letI := V.mod (kill I); haveI := V.tower (kill I)
    V.on_face r h (bij I) (cX.sub I) fun y hy => H I y fun s hs => hy ⟨s, hs, rfl⟩
  let inc := (F.inc (.bar _ f S) t).app a
  refine cX.toCmp.exists_quot _ _ (fun I => toCoker_surj (inc.app I) 1) (fun I n hn => ?_) (fun I y hy => ?_)
    (fun I => (face I).1) (fun I => (face I).2.1) (fun I z hz => ?_) fun I x => ?_
  · refine Submodule.Quotient.subsingleton_iff.2 (LinearMap.range_eq_top.2 fun y => ?_)
    by_cases h2 : n = 2
    · subst h2
      exact ⟨y, Subtype.ext (funext₂ fun q g => congrArg (Subtype.val y q) (show 1⁻¹ * g = g by simp))⟩
    · exact ⟨0, (cX.triv I n hn h2).elim _ _⟩
  · let := V.mod (kill I)
    have := (V.homLoc r h).φ2_elim (y ∘ .inr)
    rw [show Sum.elim (0 : Fin (V.residualModelX h).T.P.m → OnFace (uS X S) (algebraMap _ S ∘ f) I) (y ∘ .inr) = y from funext (Sum.forall.2 ⟨fun i => (hy (.inl i) id).symm, fun _ => rfl⟩)] at this
    exact this.trans (funext (Sum.forall.2 ⟨fun _ => rfl, isEmptyElim⟩))
  · obtain ⟨x, w, e, hx⟩ := (face I).2.2 z hz
    exact ⟨⟨x, (V.mem_pre_iff _).2 hx⟩, w, e⟩
  refine (toCoker_exact (inc.app I) 1 _).trans (Iff.trans ?_ (V.cmem_iff_exists_mulVec_eq r h (S := S) (M := OnFace (uS X S) (algebraMap _ S ∘ f) I) cS I
    (Loc.lives kill_bar) x.1 ((V.mem_pre_iff _).1 x.2) _ (Bundle.IsAdicSection.isFn (cX.c1 I x).2) (cX.std1 I x)))
  generalize cX.c1 I x = v
  have co (l) : Subtype.val ((inc.app I).f 1 l) = Subtype.val l :=
    (secMap_same (F.datum_le t a) (le_refl I) 1 .id ((Coeff.bar _ f S).lives I) rfl l).trans
      (funext₂ fun q g => congrArg (Subtype.val l q) (show 1⁻¹ * g = g by simp))
  exact ⟨by rintro ⟨l, rfl⟩; exact (congrArg _ (co l)).mpr l.2, fun m => ⟨⟨_, m⟩, Subtype.ext (co _)⟩⟩

end Small
end ArtinSoluble.R.ModelComparison₂
