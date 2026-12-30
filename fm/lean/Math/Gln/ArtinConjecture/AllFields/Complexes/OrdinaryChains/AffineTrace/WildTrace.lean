import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Trace
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Cx.Adic
open Kron (IsTest IsDist kuhn)
open Topology Filter
variable {p g : ℕ} [hp : Fact p.Prime] {Q : Type} [AddCommGroup Q] [TopologicalSpace Q] {e : Q →+ Fin g → ℚ_[p]} {μ : Set Q → ℤ_[p]} {U : Set Q}

theorem IsCompactOpenAddSubgroup.test [IsTopologicalAddGroup Q] {N : AddSubgroup Q} (c : IsCompactOpenAddSubgroup N) (x : Q) : IsTest .univ ((x + ·) '' N) :=
  ⟨c.1.vadd x, c.2.vadd x, Set.subset_univ _⟩

theorem dist_cosets [IsTopologicalAddGroup Q] [T2Space Q] (d : IsDist .univ μ) {N : AddSubgroup Q} (c : IsCompactOpenAddSubgroup N) (k : IsCompact U) (st : ∀ x ∈ U, ∀ y ∈ N, x + y ∈ U) {r}
    (h : ∀ x ∈ U, μ ((x + ·) '' N) = r) : μ U = (QuotientAddGroup.mk' N '' U).ncard * r := by
  have := QuotientAddGroup.discreteTopology c.2
  obtain ⟨F, hF⟩ := (k.image (f := QuotientAddGroup.mk' N) (QuotientAddGroup.continuous_mk (N := N))).finite_of_discrete.exists_finset_coe
  have co (x) : QuotientAddGroup.mk' N ⁻¹' {QuotientAddGroup.mk' N x} = (x + ·) '' N := by
    ext y; simpa using eq_comm.trans QuotientAddGroup.eq
  have H := d.biUnion (s := F) (U := (QuotientAddGroup.mk' N ⁻¹' {·}))
    (fun y m => by obtain ⟨x, -, rfl⟩ := hF.le m; rw [co]; exact c.test x) (Set.pairwiseDisjoint_fiber _ _)
  rw [Finset.set_biUnion_preimage_singleton, hF, Finset.sum_eq_card_nsmul (b := r) fun y m => by obtain ⟨x, hx, rfl⟩ := hF.le m; rw [co, h x hx]] at H
  rw [← hF, Set.ncard_coe_finset, ← nsmul_eq_mul, ← H]
  exact congrArg μ ((Set.subset_preimage_image _ _).antisymm fun y ⟨x, m, e⟩ => by simpa using st x m (-x + y) (QuotientAddGroup.eq.1 e))

variable (ad : IsAdic p e) {w : Q →+ Q} (cw : Continuous w) (ker : ∀ x, e x = 0 ↔ w x = 0) (ww : ∀ x, w (w x) = w x)
include ad cw ker ww

theorem haar (d : IsDist .univ μ) (tame : ∀ U (x : Q), IsTest .univ U → e x = 0 → μ ((x + ·) '' U) = μ U) {h : Q →+ Q} (ho : IsHomeomorph h) {u}
    (ori : ActsOnOrientationBy e h u) (h1 : ∀ x, h (w x) = w x) (h2 : ∀ x, w (h x) = w x) (t : IsTest .univ U) : u * μ (h '' U) = μ U := by
  have := ad.group; have := ad.t2; have := ad.compact
  obtain ⟨L, co, sw, st⟩ : ∃ L : AddSubgroup Q, IsCompactOpenAddSubgroup L ∧ (∀ x ∈ L, w x ∈ L) ∧ ∀ x ∈ U, ∀ y ∈ L, x + y ∈ U := by
    obtain ⟨V, nh, le⟩ := compact_open_separated_add_right t.compact t.isOpen subset_rfl
    obtain ⟨L, c, s⟩ := AffTr.exists_lattice nh
    exact ⟨(L ⊓ L.comap w cw).1, ⟨c.inter_right (L.comap w cw).isClosed, (L ⊓ L.comap w cw).2⟩,
      fun x m => ⟨m.2, show w (w x) ∈ L by rw [ww]; exact m.2⟩, fun x a y b => le (Set.add_mem_add a (s b.1))⟩
  have key {A B : AddSubgroup Q} (a : IsCompactOpenAddSubgroup A) (b : IsCompactOpenAddSubgroup B) (s : ∀ x ∈ A, w x ∈ A ⊓ B) (x) :
      μ ((x + ·) '' A) = B.relIndex A * μ ((w x + ·) '' (A ⊓ B : AddSubgroup Q)) := by
    have c : IsCompactOpenAddSubgroup (A ⊓ B) := ⟨a.1.inter_right (B.isClosed_of_isOpen b.2), a.2.inter b.2⟩
    have i := A.relIndex_ker (QuotientAddGroup.mk' (A ⊓ B))
    rw [QuotientAddGroup.ker_mk', AddSubgroup.inf_relIndex_left] at i
    rw [i]
    refine dist_cosets (d.image (Homeomorph.addLeft x) (Set.mapsTo_univ _ _)) c a.1 (fun x a y b => A.add_mem a b.1) fun y m => ?_
    have : (w y + ·) '' (A ⊓ B : AddSubgroup Q) = (A ⊓ B : AddSubgroup Q) := vadd_coe_set (s y m)
    rw [← tame _ (x + y - w x - w y) (c.test (w x)) ((ker _).2 (by simp [ww]))]
    conv_rhs => rw [← this]
    simp only [Set.image_image, Homeomorph.coe_addLeft]
    exact congrArg μ (Set.image_congr fun _ _ => by abel)
  have ix : u * L.relIndex (L.map h) = (L.map h).relIndex L := by
    obtain ⟨A, M, hA, m, eq⟩ := ori
    have m : IsCompactOpenAddSubgroup M := ⟨m.1, m.2⟩
    obtain rfl : A = 1 := Matrix.ext_iff_mulVec.2 (ad.quot.1.forall.2 fun x => by
      rw [← hA, Matrix.one_mulVec, ← sub_eq_zero, ← map_sub, ker]; simp [h2])
    have := congrArg (Rat.cast : ℚ → ℚ_[p]) (modulus_eq_of_co_of_isHomeomorph co m ho)
    simp only [md, idx, Rat.cast_div, Rat.cast_natCast] at this
    rw [Matrix.det_one, mul_one] at eq
    refine PadicInt.ext (eq_of_div_eq_one ?_)
    push_cast
    rw [mul_div_assoc, this, ← mul_div_assoc, eq, div_self (by simpa using m.ne (m.map ho).2)]
  have s (x) (m : x ∈ L) : w x ∈ L ⊓ L.map h := ⟨sw x m, _, sw x m, h1 x⟩
  refine sub_eq_zero.1 ((dist_cosets (μ := fun U => u * μ (h '' U) - μ U) (((d.image (ho.homeomorph h) (Set.mapsTo_univ _ _)).const_mul u).sub d) co t.1 st
    fun x _ => ?_).trans (mul_zero _))
  have : h '' ((x + ·) '' L) = (h x + ·) '' L.map h := by simp only [AddSubgroup.coe_map, Set.image_image, map_add]
  rw [this, key co (co.map ho) s, key (co.map ho) co (by rintro _ ⟨x, m, rfl⟩; rw [h2, inf_comm]; exact s x m), ← mul_assoc, ix, h2, inf_comm, sub_self]

variable {H : Type} [Group H] [DistribMulAction H Q] [TopologicalSpace H] [IsTopologicalGroup H] [ContinuousSMul H Q]

theorem exists_wildTrace (χ : H →* ℤ_[p]) (ori : ∀ γ : H, ActsOnOrientationBy e (DistribSMul.toAddMonoidHom Q γ) (χ γ)) (π : H →* H) (cπ : Continuous π)
    (ππ : ∀ γ, π (π γ) = π γ) (h1 : ∀ γ x, π γ • w x = γ • w x) (h2 : ∀ (γ : H) x, w (γ • x) = γ • w x) :
    ∃ tr, IsAffTrace g χ tr ∧ (∀ s U (x : Q), IsTest .univ U → e x = 0 → tr s ((x + ·) '' U) = tr s U) ∧ ∀ s : List _, tr (s.map (Prod.map w π)) = tr s := by
  have := ad.group; have := ad.t2; have := ad.compact
  obtain ⟨C⟩ := AffTr.nonempty_chart ad.quot ad.tame
  obtain ⟨tr, co, ct, un, inv⟩ := AffTr.main C χ ori fun m c hc => by
    let _ := (PadicInt.toZModPow (p := p) m).toAlgebra
    obtain ⟨r, P⟩ := ad.exists_period (R := ZMod (p ^ m)) (Δ := Multiplicative Q) (τ := Multiplicative.toAdd) ⟨m, by rw [← Nat.cast_pow, ZMod.natCast_self]⟩
      ⟨ad.homeo.bijective, fun _ _ => rfl, Multiplicative.toAdd.surjective.denseRange⟩ (MulAction.toPermHom _ Q) (c := c) hc C.L C.test C.std
    refine ⟨r, fun L t a b => (P L (fun j => .ofAdd (t j)) a b).imp fun z k => ⟨k.1, fun x => .trans ?_ (k.2 0 x)⟩⟩
    exact congrArg (kuhn _) (funext fun T => by rw [Finset.prod_map_toList]; exact (add_zero _).symm)
  have wt (a) : w (C.ι a) = C.ι a := by
    by_contra ne
    obtain ⟨L, -, hL⟩ := AffTr.exists_lattice (compl_singleton_mem_nhds (sub_ne_zero.2 ne).symm)
    obtain ⟨m, nd, hm⟩ := ad.tame L (w (C.ι a) - C.ι a) ((ker _).2 (by simp [ww]))
    have c : Continuous fun z : ℤ_[p] => w (C.ι (z • a)) - C.ι (z • a) := by fun_prop
    obtain ⟨k, hk⟩ := (((c.tendsto' 0 0 (by simp)).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      ((PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p])).2 dvd_rfl))).eventually_mem L.mem_nhds_zero).exists
    simp only [Function.comp_apply, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_nsmul, ← smul_sub] at hk
    obtain ⟨u, v, e⟩ := ((hp.out.coprime_iff_not_dvd.2 nd).pow_left k).isCoprime
    refine hL (add_mem (zsmul_mem (K := L) hk u) (zsmul_mem hm v)) ?_
    simp only [← natCast_zsmul, smul_smul, ← add_smul, e, one_smul, Set.mem_singleton_iff]
  refine ⟨fun s => tr (s.map (Prod.map w π)), ⟨⟨⟨co.nil, fun s _ => co.dist _ trivial, fun s U _ => co.supp (s.map (Prod.map w π)) U trivial, ?_⟩, fun s l => co.deg _ (by simpa using l), fun s U a t => ?_⟩,
    fun U _ => ?_, C.t, C.L, C.test, fun _ => vadd_coe_set (C.mem _), .trans ?_ un⟩, fun s => inv _, fun s => by simp [Function.comp_def, Prod.map_def, ww, ππ]⟩
  · rintro _ ⟨⟨x, γ⟩, rfl⟩ s U - t
    have f (x) : (γ * (π γ)⁻¹) • w x = w x := by rw [← h1]; simp [ππ]
    have t1 : IsTest .univ ((w x + π γ • ·) '' U) := t.image ((Homeomorph.smul (π γ)).trans (.addLeft (w x))) (Set.mapsTo_univ _ _)
    rw [← co.sym _ ⟨(w x, π γ), rfl⟩ (s.map _) U trivial t]
    dsimp only
    rw [← haar ad cw ker ww (co.dist _ trivial) (inv _) (by exact isHomeomorph_smul (γ * (π γ)⁻¹)) (ori (γ * (π γ)⁻¹)) f (fun x => (h2 _ x).trans (f x)) t1,
      ← mul_assoc, mul_comm (χ (π γ)), ← map_mul, inv_mul_cancel_right]
    refine congrArg _ (.trans ?_ (inv _ _ (x - w x) (t1.image (Homeomorph.smul (γ * (π γ)⁻¹)) (Set.mapsTo_univ _ _)) ((ker _).2 (by simp [ww]))))
    congr 1
    · simp [h1, h2]
    · simp only [Set.image_image, DistribSMul.toAddMonoidHom_apply, smul_add, f, smul_smul, inv_mul_cancel_right, ← add_assoc, sub_add_cancel]
  · rw [← co.closed (s.map (Prod.map w π)) U trivial t, ArtinSoluble.Z.K.cob_map]
  · simp only [List.map_ofFn]
    exact (ct U).comp (continuous_pi fun i => (cw.prodMap cπ).comp (continuous_apply i))
  · simp only [kuhn, List.map_ofFn, Function.comp_def, Prod.map_apply, map_sum, AffTr.Chart.t, wt, map_one]

end ArtinAllFields.Cx.Adic
