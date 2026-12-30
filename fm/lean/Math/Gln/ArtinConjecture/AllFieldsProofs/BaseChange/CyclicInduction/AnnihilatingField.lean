import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Symbol
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Restriction
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.ProPGroup
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.CyclicInduction.TriangularMatrices
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.CyclicInduction.BaseCase
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CyclicColumnMatrices
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EisensteinLadder ArtinSoluble IsLocalRing ArtinAllFields.EisensteinContinuation₃

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O]
  {Th : Theory E O} {n : ℕ} {A : Set (Place p)} {S : F.Lev} (σ : Site Th n A S)

theorem span_le_I0 {c : ℕ} (hc : c = p ∨ c = 0) : σ.ideal c ≤ σ.𝒜.AugmentationIdealModP := by
  rw [Site.ideal, Ideal.span_le]
  rintro a (rfl | rfl)
  · rcases hc with h | h <;> rw [h]
    · rw [SetLike.mem_coe, ← map_natCast σ.𝒜.ι p]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span (.inl rfl))
    · simp
  · exact Ideal.mem_map_of_mem σ.𝒜.ι (Ideal.subset_span (.inr ⟨_, rfl⟩))

theorem t_mem (c : ℕ) : σ.𝒜.P.t (Fin.last n) ∈ σ.ideal c := Ideal.subset_span (.inr rfl)

theorem t_mem_I0 (j : Fin (n + 1)) : σ.𝒜.P.t j ∈ σ.𝒜.AugmentationIdealModP :=
  Ideal.mem_map_of_mem σ.𝒜.ι (Ideal.subset_span (.inr ⟨j, rfl⟩))

theorem ne_top {c : ℕ} (hc : c = p ∨ c = 0) : σ.ideal c ≠ ⊤ := (σ.isPrime hc).ne_top

theorem det_sub_notMem {c : ℕ} (hc : c = p ∨ c = 0) {φ : F.G}
    (hφ : ¬ IsOfFinOrder (S.toCl φ) ∨ ∃ w ∈ S, w ∉ pPlaces p ∧ w.IsFrob F.G φ) :
    (sub σ.𝒜.P.t (σ.𝒜.P.x φ).y).det ∉ σ.ideal c := fun h => by
  have h0 := span_le_I0 σ hc h
  have := σ.isPrime_I0
  rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_det] at h0
  rw [Matrix.det_of_upperTriangular] at h0
  · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h0
    refine σ.sub_notMem hφ (Fin.castSucc_ne_last i) (Ideal.Quotient.eq_zero_iff_mem.1 (Eq.trans ?_ hi))
    simp [sub, GPt.χ, toMat_apply]
  · intro i m (hmi : m < i)
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, sub, Matrix.of_apply, if_neg hmi.ne', sub_zero, toMat_apply, map_mul]
    have h1 : Ideal.Quotient.mk σ.𝒜.AugmentationIdealModP (wt σ.𝒜.P.t i.castSucc m.castSucc) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]
      unfold wt
      refine Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ m)) ?_
      rw [if_pos ⟨by simp, by simpa using hmi⟩]
      exact t_mem_I0 σ m
    simp [h1]

structure Killer (c : ℕ) (P : Place p → Prop) : Type where
  ξ : Derivation ℤ σ.𝒜.A σ.𝒜.A
  β : σ.𝒜.A
  sym : IsSymmetry σ.𝒜.P ξ β
  notMem : β ∉ σ.ideal c
  thin : ∀ J : Ideal σ.𝒜.A, σ.ideal c ≤ J → ∀ h : F.G, (∀ i l, ((σ.𝒜.P.x h).y - 1) i l ∈ J) →
    ∀ i l, ξ ((σ.𝒜.P.x h).y i l) ∈ J
  marked : ∀ v, P v → ∀ h : F.G, ↑h ∈ v.D → ∀ i l, ξ ((σ.𝒜.P.x h).y i l) ∈ σ.ideal c
  flag : ∀ v, P v → v ∈ pPlaces p → v = (F.prime v).place ∧ ∀ i l, ξ (σ.𝒜.P.k (F.prime v) i l) ∈ σ.ideal c

theorem t_last_zero {J : Ideal σ.𝒜.A} (c : ℕ) (hJ : σ.ideal c ≤ J) :
    (Ideal.Quotient.mk J ∘ σ.𝒜.P.t) (Fin.last n) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (hJ (t_mem σ c))

section comb
variable {ξ₀ ξ₁ : Derivation ℤ σ.𝒜.A σ.𝒜.A}

theorem isSymmetry_comb (d : σ.𝒜.A) (h₀ : IsSymmetry σ.𝒜.P ξ₀ 1) (h₁ : IsSymmetry σ.𝒜.P ξ₁ 0) :
    IsSymmetry σ.𝒜.P (d • ξ₀ + ξ₁) d := by
  constructor
  · intro j
    rw [Derivation.add_apply, Derivation.smul_apply, h₀.t, h₁.t, smul_eq_mul]
    split_ifs <;> ring
  · intro v hv g hg i; simp [h₀.δ v hv g hg i, h₁.δ v hv g hg i]
  · intro w i; simp [h₀.η w i, h₁.η w i]
  · intro g i; simp [h₀.charpoly g i, h₁.charpoly g i]

theorem map_comb (d : σ.𝒜.A) (y : Mat (n + 1) σ.𝒜.A) :
    y.map (d • ξ₀ + ξ₁) = d • y.map ξ₀ + y.map ξ₁ := by
  ext; simp

theorem mk_comb {J : Ideal σ.𝒜.A} (d : σ.𝒜.A) (col : Bool) (a : Mat (n + 1) σ.𝒜.A)
    (h₀ : ∀ g, (σ.𝒜.P.x g).y.map ξ₀ = edge col (σ.𝒜.P.x g).y)
    (h₁ : ∀ g, (σ.𝒜.P.x g).y.map ξ₁ = algebraCommutator σ.𝒜.P.t a (σ.𝒜.P.x g).y) (h : F.G) :
    ((σ.𝒜.P.x h).y.map (d • ξ₀ + ξ₁)).map (Ideal.Quotient.mk J) =
      Ideal.Quotient.mk J d • edge col ((σ.𝒜.P.x h).y.map (Ideal.Quotient.mk J))
        + algebraCommutator (Ideal.Quotient.mk J ∘ σ.𝒜.P.t) (a.map (Ideal.Quotient.mk J)) ((σ.𝒜.P.x h).y.map (Ideal.Quotient.mk J)) := by
  rw [map_comb, h₀, h₁, ← edge_map, ← obr_map_ringHom]
  ext; simp

theorem mem_of_map {J : Ideal σ.𝒜.A} {f : σ.𝒜.A → σ.𝒜.A} {y : Mat (n + 1) σ.𝒜.A}
    (h : (y.map f).map (Ideal.Quotient.mk J) = 0) (i l : Fin (n + 2)) : f (y i l) ∈ J :=
  Ideal.Quotient.eq_zero_iff_mem.1 (congrFun (congrFun h i) l)

theorem thin_comb (d : σ.𝒜.A) (col : Bool) (a : Mat (n + 1) σ.𝒜.A)
    (h₀ : ∀ g, (σ.𝒜.P.x g).y.map ξ₀ = edge col (σ.𝒜.P.x g).y)
    (h₁ : ∀ g, (σ.𝒜.P.x g).y.map ξ₁ = algebraCommutator σ.𝒜.P.t a (σ.𝒜.P.x g).y) (J : Ideal σ.𝒜.A) (h : F.G)
    (hh : ∀ i l, ((σ.𝒜.P.x h).y - 1) i l ∈ J) (i l : Fin (n + 2)) :
    (d • ξ₀ + ξ₁) ((σ.𝒜.P.x h).y i l) ∈ J := by
  refine mem_of_map σ ?_ i l
  have e : (σ.𝒜.P.x h).y.map (Ideal.Quotient.mk J) = 1 := by
    ext i l
    have := Ideal.Quotient.eq_zero_iff_mem.2 (hh i l)
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
    rw [Matrix.map_apply, this]
    by_cases hil : i = l <;> simp [Matrix.one_apply, hil]
  rw [mk_comb σ d col a h₀ h₁, e, edge_one, algebraCommutator_one, smul_zero, add_zero]

end comb

theorem exists_killer_comm {c : ℕ} (hc : c = p ∨ c = 0) {φ : F.G}
    (hφ : ¬ IsOfFinOrder (S.toCl φ) ∨ ∃ w ∈ S, w ∉ pPlaces p ∧ w.IsFrob F.G φ) {P : Place p → Prop}
    (hP : ∀ v, P v → v ∉ pPlaces p ∧ ∀ h : F.G, ↑h ∈ v.D → triangularAlgebraMul σ.𝒜.P.t (σ.𝒜.P.x h).y (σ.𝒜.P.x φ).y = triangularAlgebraMul σ.𝒜.P.t (σ.𝒜.P.x φ).y (σ.𝒜.P.x h).y) :
    Nonempty (Killer σ c P) := by
  obtain ⟨ξ₀, s₀, h₀, -⟩ := σ.exists_euler true
  let u := (sub σ.𝒜.P.t (σ.𝒜.P.x φ).y).adjugate.mulVec (col (σ.𝒜.P.x φ).y)
  let d := (sub σ.𝒜.P.t (σ.𝒜.P.x φ).y).det
  obtain ⟨ξ₁, s₁, h₁, -⟩ := σ.exists_inner (colMat u)
  refine ⟨⟨d • ξ₀ + ξ₁, d, isSymmetry_comb σ d s₀ s₁, det_sub_notMem σ hc hφ,
    fun J _ h hh => thin_comb σ d true _ h₀ h₁ J h hh, fun v hv h hh => mem_of_map σ ?_,
    fun v hv hw => absurd hw (hP v hv).1⟩⟩
  have := σ.isPrime hc
  let q := Ideal.Quotient.mk (σ.ideal c)
  have com : triangularAlgebraMul (q ∘ σ.𝒜.P.t) ((σ.𝒜.P.x h).y.map q) ((σ.𝒜.P.x φ).y.map q) =
      triangularAlgebraMul (q ∘ σ.𝒜.P.t) ((σ.𝒜.P.x φ).y.map q) ((σ.𝒜.P.x h).y.map q) := by
    rw [← map_orderMul, ← map_orderMul, (hP v hv).2 h hh]
  have hs : ∀ y : Mat (n + 1) σ.𝒜.A, sub (q ∘ σ.𝒜.P.t) (y.map q) = (sub σ.𝒜.P.t y).map q := fun y => by
    ext i m
    simp [sub, ← map_toMat, apply_ite q]
  have hcol : ∀ y : Mat (n + 1) σ.𝒜.A, col (y.map q) = q ∘ col y := fun y => rfl
  have hd : (sub (q ∘ σ.𝒜.P.t) ((σ.𝒜.P.x φ).y.map q)).det = q d := by
    rw [hs]; exact (q.map_det _).symm
  have hu : (colMat u).map q = colMat (q ∘ u) := by
    ext i l; simp only [colMat, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp
  have hadj : (sub (q ∘ σ.𝒜.P.t) ((σ.𝒜.P.x φ).y.map q)).adjugate.mulVec (col ((σ.𝒜.P.x φ).y.map q)) = q ∘ u := by
    funext i
    rw [hs, hcol, Function.comp_apply, RingHom.map_mulVec, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
    rfl
  rw [mk_comb σ d true _ h₀ h₁, hu]
  refine col_killed (t_last_zero σ c le_rfl) _ _ _ ?_
  have k := sub_mulVec_adj (t_last_zero σ c le_rfl) com
    (by rw [hd]; exact fun e => det_sub_notMem σ hc hφ (Ideal.Quotient.eq_zero_iff_mem.1 e))
  rw [hadj, hd] at k
  exact k

theorem exists_killer_wild {c : ℕ} (hc : c = p ∨ c = 0) {v : F.Prime} (hv : Wild v) :
    Nonempty (Killer σ c fun w => w = v.place) := by
  let up₀ := up v
  obtain ⟨ξ₀, s₀, h₀, k₀⟩ := σ.exists_euler (!up₀)
  let K := σ.𝒜.P.k v
  have hK : IsUni (!up₀) K := σ.isLocPt.uni v
  obtain ⟨hK', i1, i2⟩ := IsUni.uinv σ.𝒜.P.t hK
  have e1 := congrArg El.y i1
  have e2 := congrArg El.y i2
  simp only [groupMul_y_eq_algebraMul, El.one_y] at e1 e2
  let K' := uinv σ.𝒜.P.t K
  have f1 : triangularAlgebraMul σ.𝒜.P.t K' K = 1 := by first | exact e1 | exact e2
  have f2 : triangularAlgebraMul σ.𝒜.P.t K K' = 1 := by first | exact e2 | exact e1
  let a := -triangularAlgebraMul σ.𝒜.P.t (edge (!up₀) K) K'
  obtain ⟨ξ₁, s₁, h₁, k₁⟩ := σ.exists_inner a
  have ha : triangularAlgebraMul σ.𝒜.P.t a K = -edge (!up₀) K := by
    have := smul_orderMul σ.𝒜.P.t (triangularAlgebraMul σ.𝒜.P.t (edge (!up₀) K) K') K (-1 : σ.𝒜.A)
    simp only [neg_smul, one_smul] at this
    rw [this, orderMul_assoc, f1, orderMul_one]
  refine ⟨⟨(1 : σ.𝒜.A) • ξ₀ + ξ₁, 1, isSymmetry_comb σ 1 s₀ s₁, (Ideal.ne_top_iff_one _).1 (ne_top σ hc),
    fun J _ h hh => thin_comb σ 1 _ a h₀ h₁ J h hh, ?_, ?_⟩⟩
  · rintro w rfl h hh
    refine mem_of_map σ ?_
    let q := Ideal.Quotient.mk (σ.ideal c)
    rw [mk_comb σ 1 _ a h₀ h₁, map_one, one_smul]
    have htri : (σ.𝒜.P.loc v h).y.map q ∈ tri (n + 1) _ up₀ := fun i l hl => by
      rw [Matrix.map_apply, σ.isLocPt.tri v hv h hh i l hl, map_zero]
    refine flag_killed (K := K.map q) (K' := K'.map q) (t_last_zero σ c le_rfl) htri ?_ ?_ ?_
    · have hloc : triangularAlgebraMul σ.𝒜.P.t (σ.𝒜.P.x h).y K = triangularAlgebraMul σ.𝒜.P.t K (σ.𝒜.P.loc v h).y := by
        simp only [GPt.loc, unipotentConj, groupMul_y_eq_algebraMul]
        first
          | rw [← orderMul_assoc _ K, ← orderMul_assoc _ K, f2, one_orderMul]
          | rw [← orderMul_assoc, ← orderMul_assoc, f2, one_orderMul]
      rw [← map_orderMul, ← map_orderMul, hloc]
    · rw [← map_orderMul, f2]; exact Matrix.map_one _ (map_zero _) (map_one _)
    · rw [← map_orderMul, ← edge_map, ha]; exact Matrix.map_neg _ (map_neg q) _
  · rintro w rfl -
    refine ⟨congrArg ArtinAllFields.Fld.Prime.place (F.prime_place v).symm, fun i l => ?_⟩
    obtain ⟨β, hβ, eβ⟩ := k₁ v hv
    have e : K.map ((1 : σ.𝒜.A) • ξ₀ + ξ₁) = triangularAlgebraMul σ.𝒜.P.t K β := by
      simp only [K] at ha ⊢
      rw [map_comb, one_smul, k₀ v, eβ, ha, add_neg_cancel_left]
    have hw : K.map ((1 : σ.𝒜.A) • ξ₀ + ξ₁) ∈ tri (n + 1) σ.𝒜.A (!up₀) := fun i l hl => by
      rw [Matrix.map_apply, hK.1 i l hl, map_zero]
    have hd : ∀ i, K.map ((1 : σ.𝒜.A) • ξ₀ + ξ₁) i i = 0 := fun i => by
      rw [Matrix.map_apply, hK.2 i, Derivation.map_one_eq_zero]
    have z := flag_beta hK hK' f1 hw hd hβ e.symm
    rw [F.prime_place v, show ((1 : σ.𝒜.A) • ξ₀ + ξ₁) (K i l) = 0 from congrFun (congrFun z i) l]
    exact zero_mem _

theorem exists_killer_unr {c : ℕ} (hc : c = p ∨ c = 0) {g : F.G} (hg : ¬ IsOfFinOrder (S.toCl g)) :
    Nonempty (Killer σ c fun w => FrobIs S w g) := by
  refine exists_killer_comm σ hc (.inl hg) fun w hw => ⟨fun h => hw.1 (S.isLevel.pPlaces_subset h), fun h hh => ?_⟩
  obtain ⟨hS, φ, hφ, hk⟩ := hw
  let φ' : F.G := ⟨φ, hφ.mem⟩
  have hd : φ ∈ w.D := Place.IsFrob.mem_D hφ
  have e : (σ.𝒜.P.x g).y = (σ.𝒜.P.x φ').y := by
    have e : φ' = g * (g⁻¹ * φ') := by group
    rw [e, σ.isLocPt.mul, groupMul_y_eq_algebraMul, y_of_pKer σ.isLocPt (g := g⁻¹ * φ') (by simpa using hk), orderMul_one]
  rw [e, ← groupMul_y_eq_algebraMul, ← groupMul_y_eq_algebraMul, ← σ.isLocPt.mul, ← σ.isLocPt.mul]
  have e2 : h * φ' = (h * φ' * h⁻¹ * φ'⁻¹) * (φ' * h) := by group
  rw [e2, σ.isLocPt.mul, groupMul_y_eq_algebraMul, y_of_pKer σ.isLocPt (g := h * φ' * h⁻¹ * φ'⁻¹) ?_, one_orderMul]
  exact inertia_le_pKer hS ⟨Place.commutator_mem_I hh hd, SetLike.coe_mem (h * φ' * h⁻¹ * φ'⁻¹)⟩

theorem exists_killer_tame {c : ℕ} (hc : c = p ∨ c = 0) {v : Place p} (hv : v ∈ S) (hp : v ∉ pPlaces p) :
    Nonempty (Killer σ c fun w => w = v) := by
  obtain ⟨φ, hφ⟩ := Place.exists_isFrob _ v
  refine exists_killer_comm σ hc (φ := ⟨φ, hφ.mem⟩) (.inr ⟨v, hv, hp, hφ⟩) fun w hw => ⟨hw ▸ hp, fun h hh => ?_⟩
  subst hw
  rw [← groupMul_y_eq_algebraMul, ← groupMul_y_eq_algebraMul, ← σ.isLocPt.mul, ← σ.isLocPt.mul]
  have hd : w.IsDeep F.G := (σ.Γ.ready.deep w hv).resolve_left hp
  rw [show h * ⟨φ, hφ.mem⟩ = ⟨φ, hφ.mem⟩ * h from Subtype.ext
    (Place.IsDeep.commute hd ⟨hh, h.2⟩ ⟨hφ.mem_D, hφ.mem⟩).eq]

end ArtinAllFieldsProofs.CyclicColumnMatrices
