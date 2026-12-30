import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.FundamentalFamily.Restriction
import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.FundamentalFamily.FamilyComplex
noncomputable section
open scoped Classical Pointwise
open Function MulAction
open ArtinSoluble.Z.K (cob_congr cob_map map_cob)
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient.F
open Ch Ch.Fn ArtinAllFields.Cx
variable (p N : ℕ) {n j : ℕ} [Fact p.Prime] {K L 𝒜 ℬ : Type} [Field K] [Field L] [MulAction (GeneralLinearOver L N) 𝒜] [MulAction (GeneralLinearOver K N) ℬ] (i : K →+* L) (g : L →+* L)
  (s : 𝒜 → 𝒜) (e : ℬ → 𝒜)

def pb : (List 𝒜 → Fun p N L) →ₗ[ZMod p] List ℬ → Fun p N K := ⟨⟨fun x a => pl p N i (x (a.map e)), fun _ _ => rfl⟩, fun _ _ => rfl⟩

structure IsSet : Prop where
  neat : AllStabilizersNeat N L 𝒜
  smul : Over g N s
  pow : s^[p] = id

structure IsEmb : Prop where
  inj : Injective e
  smul : Over i N e
  fix : ∀ v, s (e v) = e v

def far : Filter (GeneralLinearOver L N) where
  sets := {U | ∃ T : Finset (GeneralLinearOver L N), ∀ γ ∉ U, ∃ δ, ∃ ε ∈ arith N L, generalLinearEmbeddingMap i δ * γ * ε⁻¹ ∈ T}
  univ_sets := by simp
  sets_of_superset h l := h.imp fun _ h γ k => h γ (mt (l ·) k)
  inter_sets := by
    rintro U V ⟨T, h⟩ ⟨T', h'⟩
    exact ⟨T ∪ T', fun γ k => (not_and_or.1 k).elim (fun k => (h γ k).imp fun _ => .imp fun _ => .imp_right (Finset.mem_union_left _))
      fun k => (h' γ k).imp fun _ => .imp fun _ => .imp_right (Finset.mem_union_right _)⟩

def thin : Submodule (ZMod p) (List ℬ → Fun p N K) where
  carrier := {y | ∀ a : List 𝒜, ∀ᶠ γ in far N i, ∀ b : List ℬ, γ • a = b.map e → y b = 0}
  zero_mem' := by simp
  add_mem' h k a := ((h a).and (k a)).mono fun γ h b m => by simp [h.1 b m, h.2 b m]
  smul_mem' _ _ h a := (h a).mono fun γ h b m => by simp [h b m]

variable {p N i g s e} {x : List 𝒜 → Fun p N L} {y : List ℬ → Fun p N K}

theorem familyPullback_apply (a) : pb p N i e x a = pl p N i (x (a.map e)) := rfl

theorem familyPullback_mem (o : Over i N e) (h : x ∈ fm p N L 𝒜 n) : pb p N i e x ∈ fm p N K ℬ n :=
  ⟨by simp [familyPullback_apply, h.1], fun γ a t => by simp only [familyPullback_apply, chainRestriction_apply, o.list, map_vertexEmbeddingMap_smul, h.2.1 _], fun a => chainRestriction_mem i (by simpa using h.2.2 (a.map e))⟩

theorem coboundary_familyPullback : cob (pb p N i e x) = pb p N i e (cob x) := funext fun a => by rw [familyPullback_apply, cob_map, map_cob]; rfl

theorem familyDifferential_familyPullback (h : ∀ a : List ℬ, dl p N K (pl p N i (x (a.map e))) = pl p N i (dl p N L (x (a.map e)))) :
    dF p N K ℬ (pb p N i e x) = pb p N i e (dF p N L 𝒜 x) := funext fun a => by
  simp only [familyDifferential_apply, coboundary_familyPullback, familyPullback_apply, h, map_smul, map_sub, List.length_map]

theorem rho_at {a : List 𝒜} (h : a.map s = a) : rho (pb p N g s) j x a = rho (pl p N g) j (x a) :=
  map_rho (LinearMap.proj (R := ZMod p) (φ := fun _ => Fun p N L) a) (fun x => by simp [familyPullback_apply, h]) j x

theorem IsEmb.list (E : IsEmb N i s e) (b : List ℬ) : (b.map e).map s = b.map e := by simp [E.fix]

theorem IsEmb.allStabilizersNeat_of_isEmb (E : IsEmb N i s e) (nt : AllStabilizersNeat N L 𝒜) : AllStabilizersNeat N K ℬ := fun v =>
  (congrArg IsNeat (Subgroup.ext fun γ => by simp only [Subgroup.mem_comap, mem_stabilizer_iff, ← E.smul γ, E.inj.eq_iff])).mp (isNeat_comap_generalLinearEmbeddingMap i (nt (e v)))

theorem IsEmb.familyPullback_familyPullback (E : IsEmb N i s e) (l : IsFixedFieldEmbedding p N i g) (x) : pb p N i e (pb p N g s x) = pb p N i e x := funext fun b => by
  simp only [familyPullback_apply, E.list, l.chainRestriction_chainRestriction]

theorem IsEmb.comm (E : IsEmb N i s e) (l : IsFixedFieldEmbedding p N i g) (h : x ∈ fm p N L 𝒜 n) (k : rho (pb p N g s) j x = 0) :
    dF p N K ℬ (pb p N i e x) = pb p N i e (dF p N L 𝒜 x) := familyDifferential_familyPullback fun b => l.comm (j := j) (h.2.2 _) (by rw [← rho_at (E.list b), k]; rfl)

theorem exists_sub {Γ A : Type} [Group Γ] (α : Γ →* Equiv.Perm A) (S : Set A) (st : ∀ γ, ∀ a ∈ S, α γ a ∈ S) :
    ∃ (ℬ : Type) (_ : MulAction Γ ℬ) (e : ℬ → A), Injective e ∧ (∀ γ v, e (γ • v) = α γ (e v)) ∧ (∀ v, e v ∈ S) ∧ ∀ a ∈ S, ∃ v, e v = a :=
  letI := MulAction.compHom A α
  ⟨(⟨S, fun γ _ => st γ _⟩ : SubMulAction Γ A), inferInstance, _, Subtype.val_injective, fun _ _ => rfl, fun v => v.2, fun a h => ⟨⟨a, h⟩, rfl⟩⟩

theorem exists_map {a : List 𝒜} (h : ∀ v ∈ a, ∃ w, e w = v) : ∃ b, List.map e b = a := (Set.range_list_map e).ge h

theorem loc_thin : IsLoc (thin p N i e) where
  len y h a := (h a.length a).mono fun γ h b m => by simp only [show b.length = a.length by simpa using congrArg List.length m.symm, h b m]
  cob y h a := by
    filter_upwards [(SphereSpectrum.PoincareDuality₃.finite_faces a).eventually_all.2 fun c _ => h c] with γ h b m
    obtain rfl := eq_inv_smul_iff.2 m
    exact SphereSpectrum.PoincareDuality₃.cob_eq_zero fun c l len => h (γ⁻¹ • c.map e) ⟨List.map_subset _ (List.map_subset _ l), by simpa using len⟩ c (smul_inv_smul _ _)

theorem pb_mem_thin_of_mem_fm (h : x ∈ fm p N L 𝒜 n) : pb p N i e x ∈ thin p N i e := fun a => by
  obtain ⟨T, hT⟩ := (h.2.2 a).2.fin
  refine ⟨T.image fun t => (fr t)⁻¹, fun γ k => ?_⟩
  simp only [Set.mem_setOf_eq, funext_iff, not_forall] at k
  obtain ⟨b, m, u, k⟩ := k
  rw [familyPullback_apply, chainRestriction_apply, ← m, ← h.2.1 γ⁻¹, inv_smul_smul] at k
  have ne : u ≠ [] := by rintro rfl; exact k (h.2.2 a).1
  obtain ⟨ε, m, k⟩ := hT _ k
  refine ⟨(fr u)⁻¹, ε, m, Finset.mem_image.2 ⟨ε • γ⁻¹ • u.map (vertexEmbeddingMap i), k, ?_⟩⟩
  rw [← mul_smul, fr_smul (by simpa), fr_map, map_inv]; group

theorem thin_all {z} (h : z ∈ thin p N i e) (ne : ∀ v, z [v] ≠ 0) (nil : y [] = 0) : y ∈ thin p N i e := fun a => (h (a.take 1)).mono fun γ h b m => by
  rcases b with _ | ⟨v, b⟩
  · exact nil
  · exact (ne v (h _ (by simpa [smul_list] using congrArg (List.take 1) m))).elim

namespace IsSet
variable (S : IsSet p N g s) (l : IsFixedFieldEmbedding p N i g)
include S l

theorem ppow : (Prod.map (List.map s) (List.map (vertexEmbeddingMap (N := N) g)))^[p] = id := by simp [map_iter, S.pow, l.pow]

theorem lift (E : IsEmb N i s e) (h : y ∈ fm p N K ℬ n) (th : y ∈ thin p N i e) : ∃ x ∈ fm p N L 𝒜 n, pb p N g s x = x ∧ pb p N i e x = y := by
  obtain ⟨x, val, supp⟩ : ∃ x : List 𝒜 → Fun p N L, (∀ (γ : GeneralLinearOver L N) b u, x (γ • List.map e b) (γ • List.map (vertexEmbeddingMap i) u) = y b u) ∧
      ∀ a t, x a t ≠ 0 → ∃ (γ : GeneralLinearOver L N) (b u : _), γ • List.map e b = a ∧ γ • List.map (vertexEmbeddingMap i) u = t := by
    let φ (q : GeneralLinearOver L N × List ℬ × List (SubspaceFlagVertex K N)) := (q.1 • q.2.1.map e, q.1 • q.2.2.map (vertexEmbeddingMap i))
    have : FactorsThrough (fun q => y q.2.1 q.2.2) φ := by
      rintro ⟨γ, b, u⟩ ⟨γ', b', u'⟩ k
      simp only [φ, Prod.mk.injEq] at k ⊢
      rw [← inv_smul_eq_iff (g := γ'), ← inv_smul_eq_iff (g := γ'), ← mul_smul, ← mul_smul] at k
      obtain rfl | ne := eq_or_ne u []
      · rw [show u' = [] from List.map_eq_nil_iff.1 k.2.symm, (h.2.2 _).1, (h.2.2 _).1]
      obtain ⟨δ, d, rfl⟩ := exists_preimage_of_smul_map_vertexEmbeddingMap_eq i ne k.2
      rw [← d, ← E.smul.list] at k
      rw [← E.inj.list_map k.1, h.2.1]
    refine ⟨fun a t => extend φ (fun q => y q.2.1 q.2.2) 0 (a, t), fun γ b u => this.extend_apply _ (γ, b, u), fun a t k => ?_⟩
    obtain ⟨q, k⟩ := not_imp_comm.1 (extend_apply' (f := φ) _ 0 (a, t)) k
    exact ⟨_, _, _, Prod.ext_iff.1 k⟩
  have eq (γ : GeneralLinearOver L N) a t (k : x a t ≠ 0) : x (γ • a) (γ • t) = x a t := by
    obtain ⟨δ, b, u, rfl, rfl⟩ := supp a t k
    simp only [← mul_smul, val]
  have nil : x [] = 0 := funext fun t => by_contra fun k => by
    obtain ⟨γ, b, u, m, rfl⟩ := supp _ t k
    rw [← m, val, show b = [] by simpa [smul_list] using m, h.1] at k; exact k rfl
  have cell a t (k : x a t ≠ 0) : t ≠ [] ∧ t.length = n + a.length - 1 ∧ (tits L N).ok t ∧ ¬ (tits L N).bd t := by
    obtain ⟨δ, b, u, rfl, rfl⟩ := supp a t k
    rw [val] at k
    have := (h.2.2 b).2.supp u k
    have ne : u ≠ [] := by rintro rfl; exact k (h.2.2 b).1
    exact ⟨by simpa [smul_list] using ne, by simpa using this.1, trivial, fun k => this.2.2 ((bd_vertexEmbeddingMap i u).1 ((bd_mv vt).1 k))⟩
  refine ⟨x, ⟨nil, fun γ a t => ?_, fun a => ?_⟩, funext₂ fun a t => inv_of_supp (S.ppow l) (x := uncurry x) (fun ⟨a, t⟩ k => ?_) (a, t),
    funext₂ fun b u => by rw [← val 1, one_smul, one_smul]; rfl⟩
  · have := eq γ⁻¹ (γ • a) (γ • t)
    rw [inv_smul_smul, inv_smul_smul] at this
    exact by_contra fun k => k ((not_imp_comm.1 this (Ne.symm k)).trans (not_imp_comm.1 (eq γ a t) k).symm)
  swap
  · obtain ⟨δ, b, u, rfl, rfl⟩ := supp a t k
    simp only [Prod.map_apply, uncurry_apply_pair, S.smul.list, map_vertexEmbeddingMap_smul, E.list, l.fix, val]
  obtain rfl | ne := eq_or_ne a []
  · exact nil ▸ zero_mem _
  have nt := S.neat.list ne
  obtain ⟨T, hT⟩ := th a
  obtain ⟨C, hC⟩ := exists_cosets nt.arith.1.relIndex_ne_zero
  choose U hU using fun b => ((E.allStabilizersNeat_of_isEmb S.neat).sup h.1 (h.2.2 b)).fin
  obtain ⟨r, hr⟩ := E.inj.list_map.hasLeftInverse
  refine ⟨by_contra fun k => (cell _ _ k).1 rfl, .index vt ⟨fun t k => (cell a t k).2,
    (T * C).biUnion fun κ => (U (r (κ • a))).image fun u => κ⁻¹ • u.map (vertexEmbeddingMap i), fun t k => ?_⟩ nt.arith.2.relIndex_ne_zero⟩
  obtain ⟨γ, b, u, m, rfl⟩ := supp a t k
  rw [← m, val] at k
  replace m := inv_smul_eq_iff.2 m.symm
  obtain ⟨δ, ε, mε, mT⟩ := hT γ⁻¹ fun o => k (congrFun (o b m) u)
  obtain ⟨c, mC, mc⟩ := hC ε mε
  obtain ⟨η, mη, mU⟩ := hU (δ • b) (δ • u) (by rwa [h.2.1])
  rw [mem_stabilizer_iff] at mc mη
  obtain ⟨κ, mκ, eκ⟩ : ∃ κ ∈ T * C, κ • a = (δ • b).map e := ⟨_, Finset.mul_mem_mul mT mC, by
    rw [mul_smul, inv_smul_eq_iff] at mc
    simp only [mul_smul, ← mc, inv_smul_smul, m, E.smul.list]⟩
  refine ⟨κ⁻¹ * generalLinearEmbeddingMap i (η * δ) * γ⁻¹, ?_, Finset.mem_biUnion.2 ⟨κ, mκ, Finset.mem_image.2 ⟨η • δ • u, by rwa [eκ, hr], ?_⟩⟩⟩
  · rw [mem_stabilizer_iff, mul_smul, mul_smul, m, ← E.smul.list, mul_smul, mη, ← eκ, inv_smul_smul]
  · change _ = (κ⁻¹ * generalLinearEmbeddingMap i (η * δ) * γ⁻¹) • γ • u.map (vertexEmbeddingMap i)
    simp only [mul_smul, inv_smul_smul, map_vertexEmbeddingMap_smul, map_mul]

theorem prim (h : x ∈ fm p N L 𝒜 n) (k : rho (pb p N g s) j x = 0) (z : ∀ a t, List.map s a = a → List.map (vertexEmbeddingMap g) t = t → x a t = 0) :
    ∃ w ∈ fm p N L 𝒜 n, rho (pb p N g s) (j + 1) w = x := by
  let c := LinearEquiv.curry (ZMod p) (ZMod p) (List 𝒜) (List (SubspaceFlagVertex L N))
  have e := map_rho c.toLinearMap (σ := LinearMap.funLeft _ _ (Prod.map (List.map s) (List.map (vertexEmbeddingMap g)))) (σ' := pb p N g s) fun _ => rfl
  obtain ⟨w, m, k⟩ := exists_prim (j := j) (nf := fun q : List 𝒜 × List (SubspaceFlagVertex L N) => ((fr q.2)⁻¹ • q.1, (fr q.2)⁻¹ • q.2)) (S.ppow l)
    (fun ⟨a, t⟩ => by simp only [Prod.map_apply, fr_map, S.smul.list, map_vertexEmbeddingMap_smul, map_inv]) ((fm p N L 𝒜 n).comap c.toLinearMap) (fun x h => familyPullback_mem S.smul h)
    (fun x h φ => ⟨funext fun t => mul_eq_zero_of_right _ (congrFun h.1 t), fun γ a t => by
      obtain rfl | ne := eq_or_ne t []
      · exact (mul_eq_zero_of_right _ (h.2.2 _).1).trans (mul_eq_zero_of_right _ (h.2.2 _).1).symm
      · exact congrArg₂ (φ · * ·) (by simp [fr_smul ne, mul_smul]) (h.2.1 γ a t), fun a => mem_bch_of_support_subset (h.2.2 a) fun _ => mul_eq_zero_of_right _⟩)
    (x := uncurry x) h (c.injective ((e j _).trans k)) fun q f => (h.2.1 (fr q.2)⁻¹ q.1 q.2).symm.trans (z _ _ (congrArg Prod.fst f) (congrArg Prod.snd f))
  exact ⟨_, m, by rw [← e, k]; rfl⟩

theorem cx [NumberField L] : IsOrderPComplex (dF p N L 𝒜) (pb p N g s) (fm p N L 𝒜) where
  pow := LinearMap.ext fun x => funext₂ fun a t => by
    have (r : ℕ) q : uncurry ((pb p N g s ^ r) x) q = uncurry x ((Prod.map (List.map s) (List.map (vertexEmbeddingMap g)))^[r] q) := by
      induction r generalizing q with
      | zero => rfl
      | succ r ih => rw [pow_succ']; exact ih (Prod.map _ _ q)
    exact (this p (a, t)).trans (by rw [S.ppow l]; rfl)
  act := familyPullback_mem S.smul
  mem := familyDifferential_mem
  dd := familyDifferential_familyDifferential
  d_act h := familyDifferential_familyPullback fun _ => l.cx.d_act (h.2.2 _)

theorem full : ∃ (ℬ : Type) (_ : MulAction (GeneralLinearOver K N) ℬ) (e : ℬ → 𝒜), IsEmb N i s e ∧
    ∀ x, pb p N i e x = 0 ↔ ∀ a t, List.map s a = a → List.map (vertexEmbeddingMap g) t = t → x a t = 0 := by
  obtain ⟨ℬ, _, e, inj, o, fix, all⟩ := exists_sub ((toPermHom (GeneralLinearOver L N) 𝒜).comp (generalLinearEmbeddingMap i)) {v | s v = v} fun γ v h =>
    (S.smul _ _).trans (congrArg₂ (fun (w : SubspaceFlagVertex L N) (v : 𝒜) => w.g • v) ((l.bx _).1 ⟨.plain γ, rfl⟩) h)
  have E : IsEmb N i s e := ⟨inj, o, fix⟩
  refine ⟨ℬ, _, e, E, fun x => ⟨fun h a t u v => ?_, fun h => funext₂ fun b u => h _ _ (E.list b) (l.fix u)⟩⟩
  obtain ⟨b, rfl⟩ := exists_map fun v m => all v (map_fix.1 u v m)
  obtain ⟨u, rfl⟩ := l.list.2 v
  exact congrFun₂ h b u

end ArtinAllFields.SphereSpectrum.BrauerQuotient.F.IsSet
