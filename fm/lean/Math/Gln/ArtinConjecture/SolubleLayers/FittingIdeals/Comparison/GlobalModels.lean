import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.GlobalCocycles
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.FreeModels
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.SelmerBundles.Main

noncomputable section
namespace ArtinSoluble.R.ModelComparison₂
open Matrix Function Lines IsLocalRing Module

variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {R ν ι ι' I0 I M k : Type} [CommRing R] [Fintype ν] [DecidableEq ν]
  [AddCommGroup M] [Module R M] [Field k] [Algebra R k] [Fintype ι] [Fintype I0]
  {ρ : MatRep K.toSubgroup ν R} {Z : Set (Place p)} {Q : ι → Marked p} {e ℓ : ι → ν → R} {E : ImagQuad p}

variable (ρ Q ℓ k) in
structure IsPt (Θ : ι → Prop) (σ : ι' → ι) : Prop where
  inj : Injective σ
  range : ∀ i, Θ i ↔ ∃ j, σ j = i
  ex : ∃ E : ImagQuad p, K ≤ E.E
  lined : ∀ {E : ImagQuad p}, K ≤ E.E →
    (ρ.base k).Lined R E (pPlaces p) E.ConjugatePlaces (fun i => Q (σ i)) fun i => algebraMap R k ∘ ℓ (σ i)
  pt : (ρ.base k).IsBundlePoint R (pPlaces p) (fun i => Q (σ i)) fun i => algebraMap R k ∘ ℓ (σ i)

variable (ρ M) in
def Reg : Prop := ∀ v ∈ pPlaces p, ∀ x : ν → M, (∀ g : K.toSubgroup, g • v = v → mvec (ρ g) x = x) → x = 0

variable (ρ Q e ℓ Z) in
structure GlobalStrictModel (I0 I : Type) [Fintype I0] where
  T : FunctorComplex R ν I0 I ι
  path : K.toSubgroup → I
  fixed : Fixed ρ Q e ℓ
  τ_eq : ∀ i, T.τ i = path (inK K (Q i).τ)
  ℓ_eq : T.ℓ = ℓ
  mem : ∀ {M : Type} [AddCommGroup M] [Module R M], ∀ b ∈ T.F M, b ∘ path ∈ globalCocycleFamily ρ Q e M ⊓ trivialOn (ρ.tensor M) Z
  surj : ∀ {M : Type} [AddCommGroup M] [Module R M], ∀ h ∈ globalCocycleFamily ρ Q e M ⊓ trivialOn (ρ.tensor M) Z,
    ∃ b ∈ T.F M, ∃ x, b ∘ path = h - cobd (ρ.tensor M) x
  d_path : ∃ X : Matrix ν I0 R, ∀ g, T.d (path g) = ρ g * X - X
  inj : ∀ {M : Type} [AddCommGroup M] [Module R M], Reg M ρ → ∀ b ∈ T.F M, ∀ x, b ∘ path = cobd (ρ.tensor M) x →
    ∃ a, ∀ t, b t = mvec (T.d t) a
  d_inj : ∀ {M : Type} [AddCommGroup M] [Module R M], Reg M ρ → ∀ a : I0 → M, (∀ t, mvec (T.d t) a = 0) → a = 0
  dim : ∀ {k ι' : Type} [Field k] [Algebra R k] [Fintype ι'] {Θ} {σ : ι' → ι}, IsPt k ρ Q ℓ Θ σ →
    finrank k ((ρ.base k).lineSpace R (pPlaces p) Z (fun i => Q (σ i)) fun i => algebraMap R k ∘ ℓ (σ i)) +
      Fintype.card I0 + T.P.m + Fintype.card ι ≤ T.P.n + Fintype.card ι'

variable [CA.IsCNL R] {Θ : ι → Prop} {σ : ι' → ι}

theorem Fixed.lower (h : Fixed ρ Q e ℓ) {c} (hc : c ∈ globalCocycleFamily ρ Q e M) {S : Set (Place p)} (hS : pPlaces p ⊆ S)
    (hs : ∀ i, (Q i).w.prime K ⊆ S ∨ dot (ℓ i) (c (inK K (Q i).τ)) = 0) :
    IsContCocycle R (ρ.tensor M) (inertiaOff K S) c := by
  have a : IsContCocycle R (ρ.tensor M) _ c := hc.1
  refine ⟨a.mul, a.cont, fun x ⟨w, hw, hx⟩ => ?_⟩
  by_cases hq : w ∈ primes K Q
  swap; exact a.unr x ⟨w, fun H => H.elim (fun H => hw (hS H)) hq, hx⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hq
  have h0 := (hs i).resolve_left fun H => hw (H hi)
  obtain ⟨m, hm⟩ := hc.2 i
  rw [← hm, dot_along, h.one, one_smul] at h0
  rw [h0, map_zero] at hm
  obtain ⟨g, hg, rfl⟩ := hi
  obtain ⟨y, rfl⟩ := (MulAut.conj (⟨g, hg⟩ : K.toSubgroup)).surjective x
  have hy : (y : 𝔾 p) ∈ (Q i).w.I := Place.conj_mem_I_smul.1 hx
  obtain ⟨y', (h1 : c y' = 0), h2⟩ := (h.new.deep i).isTau.I_le (h.new.deep i).moving
    (isClosed_map_subtype (H := a.zeros) a.cont.isClosed_zero) ⟨_, hm.symm, h.coe_τ i⟩ ⟨hy, y.2⟩
  obtain rfl : y' = y := Subtype.ext h2
  rw [MulAut.conj_apply, a.conj _ fun v => by simp [h.rep.unr y' ⟨_, h.new.not_mem i, hy⟩], h1, map_zero]

theorem IsPt.reg (H : IsPt k ρ Q ℓ Θ σ) : Reg k ρ := fun v hv x hx =>
  (H.pt.reg v hv).le fun g hg => (MatRep.base_tensor g x).trans (hx g hg)

theorem IsPt.reg_tate (H : IsPt k ρ Q ℓ Θ σ) : Reg k (ρ.tate R) := fun v hv x hx =>
  (H.pt.reg_tate v hv).le fun g hg => by rw [MatRep.tate_base]; exact (MatRep.base_tensor g x).trans (hx g hg)

theorem IsPt.mem_globalCocycleFamily (H : IsPt k ρ Q ℓ Θ σ) (h : Fixed ρ Q e ℓ) {c}
    (a : IsContCocycle R (ρ.tensor k) (inertiaOff K (pPlaces p ∪ primes K fun i => Q (σ i))) c) :
    c ∈ globalCocycleFamily ρ Q e k ∧ ∀ i, ¬ Θ i → c (inK K (Q i).τ) = 0 := by
  have off : ∀ i, ¬ Θ i → c (inK K (Q i).τ) = 0 := fun i hi => a.unr _ ⟨_, fun m => m.elim (h.new.not_mem i) fun m => by
    obtain ⟨j, g, hg, e⟩ := Set.mem_iUnion.1 m
    exact hi ((H.range i).2 ⟨j, h.new.inj _ _ g hg e⟩), h.τ_mem i⟩
  refine ⟨⟨a.anti (inertiaOff_anti (Set.union_subset_union_right _ (Set.iUnion_mono' fun j => ⟨σ j, le_rfl⟩))), fun i => ?_⟩, off⟩
  by_cases hi : Θ i
  swap; exact ⟨0, by simp [off i hi]⟩
  have L : IsLineMat 1 (ρ.base k (inK K (Q i).φ)) (algebraMap R k ∘ ℓ i) 0 0 := by
    obtain ⟨j, rfl⟩ := (H.range i).1 hi; exact (H.lined H.ex.choose_spec).line j
  have fx := congrArg c (show inK K (Q i).φ * inK K (Q i).τ = inK K (Q i).τ * inK K.toSubgroup (Q i).φ from
    Subtype.ext ((h.new.deep i).deep.commute ⟨by rw [h.coe_φ]; exact (h.new.deep i).isFrob.mem_D, Subtype.prop _⟩
      ⟨(Q i).w.I_le_D (h.τ_mem i), Subtype.prop _⟩))
  simp only [a.mul, MatRep.tensor_apply, h.ρ_τ, matVec_one, add_comm (c (inK K (Q i).τ)), add_right_inj] at fx
  refine ⟨dot (ℓ i) (c (inK K (Q i).τ)), mulVec_injective_of_isUnit
    (L.isUnit (e := algebraMap R k ∘ e i) (by rw [← RingHom.map_dotProduct, h.one, map_one])) ?_⟩
  simp only [add_mulVec, sub_mulVec, one_mulVec, add_zero, one_smul, MatRep.map_apply, mv_alg, fx, mv_along, h.fix, sub_self,
    vecMulVec_mulVec, dot_alg, dot_along, h.one]

namespace GlobalStrictModel
variable (G : GlobalStrictModel ρ Z Q e ℓ I0 I)

def cocycleOfSolution (x : Fin G.T.P.n → M) (g : K.toSubgroup) : ν → M := G.T.P.ev x (G.path g)

def C (σ : ι' → ι) : Matrix (ι' ⊕ ι') (Fin G.T.P.n) R :=
  fromRows (G.T.rows (fun i => G.path (inK K (Q (σ i)).τ)) fun i => ℓ (σ i))
    (G.T.rows (fun i => G.path (inK K (Q (σ i)).φ)) fun i => ℓ (σ i))

theorem mv_S (x : _ → M) (i) : mvec G.T.S x i = dot (ℓ i) (G.cocycleOfSolution x (inK K (Q i).τ)) := by
  rw [FunctorComplex.mv_S, G.τ_eq, G.ℓ_eq, cocycleOfSolution]

theorem mv_C (x : _ → M) : mvec (G.C σ) x = Sum.elim (fun i => dot (ℓ (σ i)) (G.cocycleOfSolution x (inK K (Q (σ i)).τ)))
    fun i => dot (ℓ (σ i)) (G.cocycleOfSolution x (inK K (Q (σ i)).φ)) := by
  ext (i | i) <;> simp [C, mv_fromRows, FunctorComplex.mv_rows, cocycleOfSolution]

theorem coc_mem_globalCocycleFamily {x : _ → M} (hx : mvec G.T.P.B x = 0) : G.cocycleOfSolution x ∈ globalCocycleFamily ρ Q e M := (G.mem _ (G.T.P.ev_mem hx)).1

theorem coc_mem_trivialOn {x : _ → M} (hx : mvec G.T.P.B x = 0) : G.cocycleOfSolution x ∈ trivialOn (ρ.tensor M) Z :=
  (G.mem _ (G.T.P.ev_mem hx)).2

theorem C_D0 (a : I0 → M) : mvec (G.C σ) (mvec G.T.D0 a) = 0 := by
  obtain ⟨X, hX⟩ := G.d_path
  ext (i | i) <;> simp [mv_C, cocycleOfSolution, FunctorComplex.ev_D0, hX, sub_mv, matVec_mul, dot_mv, G.fixed.ρ_τ, G.fixed.row]

variable (σ) in
theorem exists_cocycle_with_coordinates {c} (hc : c ∈ globalCocycleFamily ρ Q e M) (ht : c ∈ trivialOn (ρ.tensor M) Z)
    (hs : ∀ i, ¬ Θ i → dot (ℓ i) (c (inK K (Q i).τ)) = 0) : ∃ x : _ → M, mvec (G.T.QuotientDifferential Θ) x = 0 ∧
    (∃ v, G.cocycleOfSolution x = c - cobd (ρ.tensor M) v) ∧ mvec (G.C σ) x =
      Sum.elim (fun i => dot (ℓ (σ i)) (c (inK K (Q (σ i)).τ))) fun i => dot (ℓ (σ i)) (c (inK K (Q (σ i)).φ)) := by
  obtain ⟨b, hb, v, hv⟩ := G.surj c ⟨hc, ht⟩
  obtain ⟨x, hx, rfl⟩ := G.T.P.ev_surj hb
  replace hv : G.cocycleOfSolution x = c - cobd (ρ.tensor M) v := hv
  refine ⟨x, G.T.mulVec_Dq_eq_zero_iff.2 ⟨hx, fun i hi => ?_⟩, ⟨v, hv⟩, ?_⟩
  · simp [mv_S, hv, G.fixed.ρ_τ, hs i hi]
  · simp [mv_C, hv, G.fixed.ρ_τ, dot_mv, G.fixed.row]

variable (H : IsPt k ρ Q ℓ Θ σ)
include H

theorem coc_mem_cocycles {x : _ → k} (hx : mvec (G.T.QuotientDifferential Θ) x = 0) :
    G.cocycleOfSolution x ∈ (ρ.base k).cocycles R (pPlaces p ∪ primes K fun i => Q (σ i)) := by
  obtain ⟨h1, h2⟩ := G.T.mulVec_Dq_eq_zero_iff.1 hx
  refine isContCocycle_base.2 (G.fixed.lower (G.coc_mem_globalCocycleFamily h1) Set.subset_union_left fun i => (em (Θ i)).imp (fun hi => ?_)
    fun hi => (G.mv_S x i).symm.trans (h2 i hi))
  obtain ⟨j, rfl⟩ := (H.range i).1 hi
  exact fun w hw => .inr (Set.mem_iUnion.2 ⟨j, hw⟩)

theorem mem_lineSpace {y} : y ∈ (ρ.base k).lineSpace R (pPlaces p) Z (fun i => Q (σ i)) (fun i => algebraMap R k ∘ ℓ (σ i)) ↔
    ∃ x, mvec (G.T.QuotientDifferential Θ) x = 0 ∧ mvec (G.C σ) x = y := by
  have tr : ∀ c, c ∈ trivialOn (ρ.base k).lin Z ↔ c ∈ trivialOn (ρ.tensor k) Z := fun c => by
    simp only [mem_trivialOn, MatRep.lin, MatRep.base_tensor]
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨h1, h2⟩ := H.mem_globalCocycleFamily G.fixed (isContCocycle_base.1 hc.1)
    obtain ⟨x, hx, -, e⟩ := G.exists_cocycle_with_coordinates (Θ := Θ) σ h1 ((tr c).1 hc.2) fun i hi => by simp [h2 i hi]
    exact ⟨x, hx, by rw [e]; ext (i | i) <;> simp [dot_alg]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨G.cocycleOfSolution x, ⟨G.coc_mem_cocycles H hx, (tr _).2 (G.coc_mem_trivialOn (G.T.mulVec_Dq_eq_zero_iff.1 hx).1)⟩, by
      rw [mv_C]; ext (i | i) <;> simp [dot_alg]⟩

theorem pt_inj (a : I0 → k) (ha : mvec G.T.D0 a = 0) : a = 0 := G.d_inj H.reg a (G.T.D0_eq_zero.1 ha)

variable [Fintype ι']

theorem pt_exact {x : _ → k} (hx : mvec (G.T.QuotientDifferential Θ) x = 0) (hC : mvec (G.C σ) x = 0) : ∃ a, mvec G.T.D0 a = x := by
  classical
  have L := H.lined H.ex.choose_spec
  rw [mv_C] at hC
  obtain ⟨v, hv⟩ := L.bundle_injective (k := k) L.odd H.pt k (G.coc_mem_cocycles H hx)
    (fun i => (dot_alg _ _).trans (congrFun hC (.inl i))) fun i => (dot_alg _ _).trans (congrFun hC (.inr i))
  have hB := (G.T.mulVec_Dq_eq_zero_iff.1 hx).1
  exact (G.inj H.reg _ (G.T.P.ev_mem hB) v (funext fun g => (hv g).trans (by simp [mv_alg]))).imp fun a => (G.T.D0_eq hB).2

theorem pt_surj : Surjective (mvec (M := k) (G.T.QuotientDifferential Θ)) := by
  classical
  let d := ((G.T.QuotientDifferential Θ).map (algebraMap R k)).mulVecLin
  have hd : ∀ x, d x = mvec (G.T.QuotientDifferential Θ) x := mv_alg _
  clear_value d
  let c := ((G.C σ).map (algebraMap R k)).mulVecLin ∘ₗ (LinearMap.ker d).subtype
  have hc : ∀ x, c x = mvec (G.C σ) x.1 := fun x => mv_alg (G.C σ) x.1
  clear_value c
  have h1 := Submodule.finrank_mono (s := LinearMap.range c) fun _ ⟨x, e⟩ =>
    (G.mem_lineSpace H).2 ⟨x.1, (hd _).symm.trans x.2, (hc _).symm.trans e⟩
  have h2 := (Submodule.finrank_mono (s := (LinearMap.ker c).map (LinearMap.ker d).subtype)
    (t := LinearMap.range (G.T.D0.map (algebraMap R k)).mulVecLin) (by
      rintro _ ⟨x, hx, rfl⟩
      exact (G.pt_exact H ((hd _).symm.trans x.2) ((hc _).symm.trans hx)).imp fun a => (mv_alg _ _).trans)).trans
    (LinearMap.finrank_range_le _)
  have h3 := c.finrank_range_add_finrank_ker
  have h4 := d.finrank_range_add_finrank_ker
  have h5 := G.dim H
  have h6 : Fintype.card ι' = Fintype.card {i // Θ i} :=
    Fintype.card_congr ((Equiv.ofInjective σ H.inj).trans (Equiv.subtypeEquivRight H.range).symm)
  have h7 := Fintype.card_subtype_le Θ
  rw [Submodule.finrank_map_subtype_eq, finrank_pi] at h2
  rw [finrank_pi, Fintype.card_fin] at h4
  rw [← funext hd, ← LinearMap.range_eq_top]
  refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
  rw [finrank_pi, Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype_compl]
  omega

end GlobalStrictModel

variable [Finite (ResidueField R)]

theorem finrank_colSpan_le {a b : Type} [Fintype b] (L : Matrix a b k) : finrank k (Charts.colSpan L) ≤ Fintype.card b :=
  L.rank_le_card_width

def Fixed.globalModelX (h : Fixed ρ Q e ℓ) (hK : K ≤ E.E) : GlobalStrictModel ρ ∅ Q e ℓ ν K.toSubgroup where
  T :=
    { F := globalCocycleFamily ρ Q e
      P := (h.exists_pres_globalCocycleFamily hK).choose
      d g := ρ g - 1
      τ i := inK K (Q i).τ
      ℓ := ℓ
      d_mem M _ _ a := by
        simp only [sub_mv, matVec_one]
        exact ⟨(h.rep.mono Set.subset_union_left).cobd a, fun i => ⟨0, by simp [h.ρ_τ]⟩⟩
      d_τ i := by simp [h.ρ_τ] }
  path g := g
  fixed := h
  τ_eq _ := rfl
  ℓ_eq := rfl
  mem b hb := ⟨hb, fun _ h => h.elim⟩
  surj c hc := ⟨c, hc.1, 0, by rw [map_zero, sub_zero]; rfl⟩
  d_path := ⟨1, by simp⟩
  inj _ b _ x e := ⟨x, fun t => (congrFun e t).trans (by simp [sub_mv])⟩
  d_inj r a ha := r E.v E.v_mem a fun g _ => by simpa [sub_mv, sub_eq_zero] using ha g
  dim {k _} _ _ _ _ _ H := by
    classical
    obtain ⟨m, Y, hm, -, e, -⟩ := (H.lined hK).bundle_Y (k := k) (H.lined hK).odd H.pt
    have := (finrank_colSpan_le Y).trans_eq (Fintype.card_fin m)
    have := (h.exists_pres_globalCocycleFamily hK).choose_spec
    rw [e]; dsimp only; omega

def Fixed.globalModelS (h : Fixed ρ Q e ℓ) (hK : K ≤ E.E) : GlobalStrictModel ρ E.ConjugatePlaces Q e ℓ Empty (Place p × Place p) :=
  let z := E.nonempty_Pbar.choose
  have hz : z ∈ E.ConjugatePlaces := E.nonempty_Pbar.choose_spec
  have st : ∀ g : K.toSubgroup, ∀ z ∈ E.ConjugatePlaces, g • z ∈ E.ConjugatePlaces := fun g => (E.isPrimeSet_conjugatePlaces (K := K) hK).1 g g.2
  { T :=
      { F := strictSymbolFamily ρ Q e E.ConjugatePlaces z
        P := (h.exists_pres_strictSymbolFamily hK hz).choose
        d _ := 0
        τ i := (z, inK K (Q i).τ • z)
        ℓ := ℓ
        d_mem M _ _ a := by simp only [zero_mv]; exact zero_mem _
        d_τ _ := rfl }
    path g := (z, g • z)
    fixed := h
    τ_eq _ := rfl
    ℓ_eq := rfl
    mem b hb := ⟨⟨IsSymbol.cocycle hb.1 st hz, hb.2⟩, IsSymbol.mem_trivialOn hb.1 st hz⟩
    surj {M} _ _ c hc := by
      obtain ⟨r, v, hv⟩ := (E.isPrimeSet_conjugatePlaces (K := K) hK).exists_reps
      choose a ha using fun i => hc.2 _ (hv.mem i)
      obtain ⟨b, hb, hbv⟩ := IsContCocycle.exists_symbol (Z := E.ConjugatePlaces) hc.1.1 (h.rep.mono Set.subset_union_left).cobd (v := v)
        (fun w => ⟨fun hw => let ⟨k, g, hg, e⟩ := hv.surj w hw; ⟨k, ⟨g, hg⟩, e⟩, fun ⟨k, g, e⟩ => e ▸ st g _ (hv.mem k)⟩)
        (fun i j g => hv.inj i j g g.2) a ha
      obtain ⟨o, -⟩ := hv.surj z hz
      have e1 : ∀ g : K.toSubgroup, b (z, g • z) = c g - (ρ.tensor M g (a o - b (v o, z)) - (a o - b (v o, z))) := fun g => by
        have := hbv o o g
        rw [hb.eq_sub hz (hv.mem o) (st g _ (hv.mem o))] at this
        rw [hb.cocycle_eq st hz (hv.mem o), map_sub]
        linear_combination (norm := abel) this
      exact ⟨b, ⟨hb, fun i => by simpa [e1, h.ρ_τ] using hc.1.2 i⟩, a o - b (v o, z), funext e1⟩
    d_path := ⟨0, by simp⟩
    inj {M} _ _ r b hb x e := by
      have s : IsSymbol R (ρ.tensor M) _ E.ConjugatePlaces b := hb.1
      have key : ∀ w ∈ E.ConjugatePlaces, b (w, z) = x := fun w hw => sub_eq_zero.1 (r w hw.1 _ fun g hg => by
        have := (s.cocycle_eq st hz hw g).symm.trans (congrFun e g)
        rw [hg] at this
        rw [mv_sub]; exact sub_eq_sub_iff_sub_eq_sub.1 this)
      refine ⟨0, fun ⟨w, w'⟩ => Eq.trans ?_ (mv_zero _).symm⟩
      by_cases hw : w ∈ E.ConjugatePlaces ∧ w' ∈ E.ConjugatePlaces
      · rw [s.eq_sub hz hw.1 hw.2, key _ hw.1, key _ hw.2, sub_self]
      · exact s.zero _ _ hw
    d_inj _ _ _ := Subsingleton.elim _ _
    dim {k _} _ _ _ _ _ H := by
      classical
      obtain ⟨Y, -, -, -, e, -⟩ := (H.lined hK).bundle_L (k := k) (H.lined hK).odd H.pt
      have := finrank_colSpan_le Y
      have := (h.exists_pres_strictSymbolFamily hK hz).choose_spec
      rw [e, Fintype.card_eq_zero (α := Empty)]; dsimp only; omega }

end ArtinSoluble.R.ModelComparison₂
