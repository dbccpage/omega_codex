import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.FundamentalFamily.CocompactChains
import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.FundamentalFamily.SmithSequences
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.FieldFunctoriality
noncomputable section
open scoped Classical
open Function NumberField
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient.F
open Ch Ch.Fn ArtinAllFields.Cx
variable {p N n j m : ℕ} [Fact p.Prime] {K L : Type} [Field K] [Field L] (i : K →+* L) {g : L →+* L} {t u : List (SubspaceFlagVertex K N)} {z : Fun p N L}

theorem mem_arith {γ : GeneralLinearOver K N} : γ ∈ arith N K ↔ ∀ a b, IsIntegral ℤ (γ.val a b) ∧ IsIntegral ℤ (γ⁻¹.val a b) := by
  refine ⟨by rintro ⟨δ, rfl⟩ a b; exact ⟨(δ.val a b).2, (δ⁻¹.val a b).2⟩, fun h => ?_⟩
  let A : Matrix (Fin N) (Fin N) (𝓞 K) := fun a b => ⟨_, (h a b).1⟩
  let B : Matrix (Fin N) (Fin N) (𝓞 K) := fun a b => ⟨_, (h a b).2⟩
  have inj : Injective ((algebraMap (𝓞 K) K).mapMatrix (m := Fin N)) := Matrix.map_injective RingOfIntegers.coe_injective
  exact ⟨⟨A, B, inj (by rw [map_mul, map_one]; exact γ.mul_inv), inj (by rw [map_mul, map_one]; exact γ.inv_mul)⟩, Units.ext rfl⟩

theorem generalLinearEmbeddingMap_arith {γ : GeneralLinearOver K N} : generalLinearEmbeddingMap i γ ∈ arith N L ↔ γ ∈ arith N K := by
  have e x : IsIntegral ℤ (i x) ↔ IsIntegral ℤ x := isIntegral_algHom_iff i.toIntAlgHom i.injective
  rw [mem_arith, mem_arith]
  exact forall₂_congr fun a b => and_congr (e _) (e _)

theorem isNeat_comap_generalLinearEmbeddingMap {Δ : Subgroup (GeneralLinearOver L N)} (nt : IsNeat Δ) : IsNeat (Δ.comap (generalLinearEmbeddingMap i)) where
  arith := by
    change Subgroup.Commensurable _ (arith N K)
    rw [← show (arith N L).comap (generalLinearEmbeddingMap i) = arith N K from Subgroup.ext fun _ => generalLinearEmbeddingMap_arith i]
    exact ⟨Subgroup.IsFiniteRelIndex.comap _ nt.arith.1, Subgroup.IsFiniteRelIndex.comap _ nt.arith.2⟩
  neat γ m n x := by
    have e (γ : GeneralLinearOver K N) : γ.val.mulVec x = x ↔ (generalLinearEmbeddingMap i γ).val.mulVec (i ∘ x) = i ∘ x := by
      simp only [funext_iff, ← i.injective.eq_iff, RingHom.map_mulVec]; rfl
    rw [e, e, map_pow]; exact nt.neat _ m n _

def fr (t : List (SubspaceFlagVertex K N)) : GeneralLinearOver K N := t.headI.g

theorem fr_smul (ne : t ≠ []) (γ : GeneralLinearOver K N) : fr (γ • t) = γ * fr t := by cases t; exacts [(ne rfl).elim, rfl]

theorem fr_map (t : List (SubspaceFlagVertex K N)) : fr (t.map (vertexEmbeddingMap i)) = generalLinearEmbeddingMap i (fr t) := by cases t; exacts [(map_one (generalLinearEmbeddingMap i)).symm, rfl]

def Over (N : ℕ) {A B : Type} [MulAction (GeneralLinearOver K N) A] [MulAction (GeneralLinearOver L N) B] (e : A → B) : Prop := ∀ (γ : GeneralLinearOver K N) v, e (γ • v) = generalLinearEmbeddingMap i γ • e v

variable {i} in
theorem Over.list {A B : Type} [MulAction (GeneralLinearOver K N) A] [MulAction (GeneralLinearOver L N) B] {e : A → B} (h : Over i N e) (γ : GeneralLinearOver K N) (a : List A) :
    (γ • a).map e = generalLinearEmbeddingMap i γ • a.map e := by simp [smul_list, h γ]

theorem map_vertexEmbeddingMap_smul (γ : GeneralLinearOver K N) (t : List (SubspaceFlagVertex K N)) : (γ • t).map (vertexEmbeddingMap i) = generalLinearEmbeddingMap i γ • t.map (vertexEmbeddingMap i) := Over.list (vertexEmbeddingMap_smul i) γ t

theorem map_vertexEmbeddingMap_injective : Injective (List.map (vertexEmbeddingMap (N := N) i)) := (vertexEmbeddingMap_injective i).list_map

theorem exists_preimage_of_smul_map_vertexEmbeddingMap_eq (ne : t ≠ []) {γ : GeneralLinearOver L N} (e : γ • t.map (vertexEmbeddingMap i) = u.map (vertexEmbeddingMap i)) : ∃ δ, generalLinearEmbeddingMap i δ = γ ∧ δ • t = u := by
  have := congrArg fr e
  rw [fr_smul (by simpa), fr_map, fr_map, ← eq_mul_inv_iff_mul_eq, ← map_inv, ← map_mul] at this
  exact ⟨_, this.symm, map_vertexEmbeddingMap_injective i (by rw [map_vertexEmbeddingMap_smul, ← this, e])⟩

variable (p N) in
def pl : Fun p N L →ₗ[ZMod p] Fun p N K := LinearMap.funLeft _ _ (List.map (vertexEmbeddingMap i))

theorem chainRestriction_apply : pl p N i z t = z (t.map (vertexEmbeddingMap i)) := rfl

theorem chainRestriction_mem (h : z ∈ cocompactChains p N L n) : pl p N i z ∈ cocompactChains p N K n := by
  obtain ⟨T, hT⟩ := h.2.fin
  let P (τ : List (SubspaceFlagVertex L N)) (u : List (SubspaceFlagVertex K N)) := ∃ γ ∈ arith N L, γ • τ = u.map (vertexEmbeddingMap i)
  refine ⟨h.1, fun t e => ?_, T.image fun τ => Classical.epsilon (P τ), fun t e => ?_⟩
  · have := h.2.supp _ e
    exact ⟨by simpa using this.1, trivial, mt (bd_vertexEmbeddingMap i t).2 this.2.2⟩
  obtain ⟨γ, m, k⟩ := hT _ e
  obtain ⟨γ', m', k'⟩ := Classical.epsilon_spec (p := P (γ • t.map (vertexEmbeddingMap i))) ⟨t, γ⁻¹, inv_mem m, inv_smul_smul _ _⟩
  rw [← mul_smul] at k'
  obtain ⟨δ, a, b⟩ := exists_preimage_of_smul_map_vertexEmbeddingMap_eq i (by rintro rfl; exact e h.1) k'
  exact ⟨δ, (generalLinearEmbeddingMap_arith i).1 (a ▸ mul_mem m' m), Finset.mem_image.2 ⟨_, k, b.symm⟩⟩

theorem dl_pl_comm_of_support_subset_range (h : z ∈ cocompactChains p N L n) (s : ∀ t ∉ Set.range (List.map (vertexEmbeddingMap i)), z t = 0) : dl p N K (pl p N i z) = pl p N i (dl p N L z) := by
  ext t
  rw [cocompact_boundary_eq_tits_boundary (chainRestriction_mem i h), cocompact_boundary_eq_tits_boundary h, chainRestriction_apply]
  simp only [del, bd_vertexEmbeddingMap, Ne, List.map_eq_nil_iff, bdry_def, ← inc_map (vertexEmbeddingMap_injective i) (t := t), chainRestriction_apply]
  rw [← finsum_mem_range (f := fun u => inc (t.map (vertexEmbeddingMap i)) u • z u) (map_vertexEmbeddingMap_injective i), finsum_mem_def, Set.indicator_eq_self.2]
  exact support_subset_iff'.2 fun u k => by simp [s u k]

theorem inv_of_supp {Q : Type} {F : Q → Q} (hF : F^[p] = id) {x : Q → ZMod p} (h : ∀ q, x q ≠ 0 → x (F q) = x q) (q) : x (F q) = x q := by
  by_cases z : x (F q) = 0
  · grind
  have (r : ℕ) : x (F^[r + 1] q) = x (F q) := by
    induction r with
    | zero => rfl
    | succ r ih => rw [iterate_succ_apply', h _ (ih ▸ z), ih]
  rw [← this (p - 1), Nat.sub_add_cancel (NeZero.pos p), hF, id]

theorem map_iter {A : Type} (F : A → A) (r : ℕ) : (List.map F)^[r] = List.map F^[r] := by
  induction r with
  | zero => simp
  | succ r ih => rw [iterate_succ, ih, List.map_comp_map, iterate_succ]

variable (p N g) in
structure IsFixedFieldEmbedding : Prop where
  pow : (vertexEmbeddingMap (N := N) g)^[p] = id
  bx : ∀ v : SubspaceFlagVertex L N, v ∈ Set.range (vertexEmbeddingMap i) ↔ vertexEmbeddingMap g v = v

theorem map_fix {A : Type} {s : A → A} {a : List A} : a.map s = a ↔ ∀ v ∈ a, s v = v := by
  simpa using List.map_inj_left (f := s) (g := id) (l := a)

namespace IsFixedFieldEmbedding
variable {i} (l : IsFixedFieldEmbedding p N i g)
include l

theorem list_map_vertexEmbeddingMap_pow : (List.map (vertexEmbeddingMap (N := N) g))^[p] = id := by simp [map_iter, l.pow]

theorem list {t : List (SubspaceFlagVertex L N)} : t ∈ Set.range (List.map (vertexEmbeddingMap i)) ↔ t.map (vertexEmbeddingMap g) = t := by
  simp only [Set.range_list_map, l.bx, map_fix, Set.mem_setOf_eq]

theorem fix (t : List (SubspaceFlagVertex K N)) : (t.map (vertexEmbeddingMap i)).map (vertexEmbeddingMap g) = t.map (vertexEmbeddingMap i) := l.list.1 ⟨t, rfl⟩

theorem chainRestriction_chainRestriction (z) : pl p N i (pl p N g z) = pl p N i z := funext fun t => congrArg z (l.fix t)

theorem cx : IsOrderPComplex (dl p N L) (pl p N g) (cocompactChains p N L) where
  pow := LinearMap.ext fun z => funext fun t => by rw [pl, funLeft_pow, l.list_map_vertexEmbeddingMap_pow]; rfl
  act := chainRestriction_mem g
  mem := cocompact_boundary_mem
  dd := cocompact_boundary_boundary
  d_act h := dl_pl_comm_of_support_subset_range g h fun t k => (k (periodicPts_subset_range ⟨p, NeZero.pos p, congrFun l.list_map_vertexEmbeddingMap_pow t⟩)).elim

theorem prim (h : z ∈ cocompactChains p N L n) (k : rho (pl p N g) j z = 0) (e : pl p N i z = 0) : ∃ w ∈ cocompactChains p N L n, rho (pl p N g) (j + 1) w = z :=
  exists_prim (nf := id) l.list_map_vertexEmbeddingMap_pow .id_left _ (fun _ => chainRestriction_mem g) (fun _ h _ => mem_bch_of_support_subset h fun _ e => by simp [e]) h k fun t f => by
    obtain ⟨u, rfl⟩ := (l.list (t := t)).2 f
    exact congrFun e u

theorem lift {z} (h : z ∈ cocompactChains p N K n) : ∃ w ∈ cocompactChains p N L n, pl p N g w = w ∧ pl p N i w = z ∧ pl p N i (dl p N L w) = dl p N K z := by
  obtain ⟨w, a, b⟩ : ∃ w : Fun p N L, pl p N i w = z ∧ ∀ t ∉ Set.range (List.map (vertexEmbeddingMap i)), w t = 0 :=
    ⟨extend (List.map (vertexEmbeddingMap i)) z 0, extend_comp (map_vertexEmbeddingMap_injective i) _ _, fun _ => extend_apply' _ _ _⟩
  have s t (e : w t ≠ 0) : ∃ u, List.map (vertexEmbeddingMap i) u = t ∧ z u ≠ 0 := by
    obtain ⟨u, rfl⟩ := not_imp_comm.1 (b t) e
    exact ⟨u, rfl, a ▸ e⟩
  obtain ⟨T, hT⟩ := h.2.fin
  have m : w ∈ cocompactChains p N L n := by
    refine ⟨(congrFun a []).trans h.1, fun t o => ?_, T.image (List.map (vertexEmbeddingMap i)), fun t o => ?_⟩ <;> obtain ⟨u, rfl, e⟩ := s t o
    · have := h.2.supp _ e
      exact ⟨by simpa using this.1, trivial, mt (bd_vertexEmbeddingMap i u).1 this.2.2⟩
    · obtain ⟨γ, m, k⟩ := hT _ e
      exact ⟨_, (generalLinearEmbeddingMap_arith i).2 m, Finset.mem_image.2 ⟨_, k, map_vertexEmbeddingMap_smul i γ u⟩⟩
  exact ⟨w, m, funext (inv_of_supp l.list_map_vertexEmbeddingMap_pow fun t e => by obtain ⟨u, rfl, -⟩ := s t e; rw [l.fix]), a, by rw [← dl_pl_comm_of_support_subset_range i m b, a]⟩

theorem comm (h : z ∈ cocompactChains p N L n) (k : rho (pl p N g) j z = 0) : dl p N K (pl p N i z) = pl p N i (dl p N L z) := by
  obtain ⟨w, hw, a, b, c⟩ := l.lift (chainRestriction_mem i h)
  obtain ⟨v, hv, e⟩ := l.prim (j := j) (sub_mem hw h) (by rw [map_sub, k, rho_inv a, sub_self]) (by rw [map_sub, b, sub_self])
  rw [← c, ← sub_eq_zero, ← map_sub, ← map_sub, ← e, l.cx.comm hv, rho_kill _ l.chainRestriction_chainRestriction]

theorem tb (h : z ∈ cocompactChains p N L n) (k : rho (pl p N g) j z = 0) (e : pl p N i z ∈ null p N K n) : IsTateBoundary (dl p N L) (pl p N g) (cocompactChains p N L) j n z := by
  obtain ⟨y, hy, e⟩ := e
  obtain ⟨w, hw, a, -, c⟩ := l.lift hy
  obtain ⟨v, hv, e⟩ := l.prim (j := j) (sub_mem h (l.cx.mem hw)) (by rw [map_sub, k, ← l.cx.comm hw, rho_inv a, map_zero, sub_self])
    (by rw [map_sub, c, e, sub_self])
  exact ⟨w, hw, rho_inv a j, v, hv, by rw [e, add_sub_cancel]⟩

theorem top_null [NumberField K] [NumberField L] (lK : Low p N K) (lL : Low p N L) {Δ : Subgroup (GeneralLinearOver L N)} (nt : IsNeat Δ) {c : Fun p N L} (gen : IsGen c)
    (dim : dimX K N + m + 1 = dimX L N) {B} (s : IsSt (dl p N L) (pl p N g) (cocompactChains p N L) (dimX K N) m B) (o : m % 2 = 1)
    (e : pl p N i (dl p N L (B 0)) ∈ null p N K (dimX K N)) : rho (pl p N g) m (B m) ∈ null p N L (dimX L N) := by
  obtain ⟨y, hy, cl, e⟩ := l.cx.climb (fun _ => eq_zero_of_mem_bch_zero) (fun n _ _ => lL.null nt (by omega))
    (fun n lt j x h k cl => l.tb h k (lK.null (isNeat_comap_generalLinearEmbeddingMap i nt) lt (chainRestriction_mem i h) (by rw [l.comm h k, cl, map_zero]))) s (l.tb (l.cx.mem (s.mem 0)) s.inv e)
  rw [← e, rho_mod (j := m) (n := 1) o]
  exact l.cx.line gen.gen (dim ▸ hy) cl

end ArtinAllFields.SphereSpectrum.BrauerQuotient.F.IsFixedFieldEmbedding
