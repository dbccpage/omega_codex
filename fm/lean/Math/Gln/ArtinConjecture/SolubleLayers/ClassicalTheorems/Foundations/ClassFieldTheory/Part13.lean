import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Foundations.ClassFieldTheory.Part12
namespace ComplementsTheory
section
open scoped Classical TensorProduct
open Function
noncomputable section
set_option linter.style.haveILetI false
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace TateCohomologyVanishing
theorem local_zmod {l : ℕ} (hl : l.Prime) (k : ℕ) : IsLocalRing (ZMod (l ^ (k + 1))) := by
  haveI : Fact (1 < l ^ (k + 1)) := ⟨Nat.one_lt_pow k.succ_ne_zero hl.one_lt⟩
  have u : ∀ n : ℤ, ¬ (l : ℤ) ∣ n → IsUnit (n : ZMod (l ^ (k + 1))) := fun n hn => by
    rw [ZMod.coe_int_isUnit_iff_isCoprime]
    push_cast
    exact ((Nat.prime_iff_prime_int.1 hl).coprime_iff_not_dvd.2 hn).pow_left
  refine .of_isUnit_or_isUnit_one_sub_self fun a => ?_
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective a
  by_cases h : (l : ℤ) ∣ n
  · right
    have := u (1 - n) fun h' => (Nat.prime_iff_prime_int.1 hl).not_dvd_one (by
      simpa using dvd_add h' h)
    simpa using this
  · exact Or.inl (u n h)
theorem red_free {l k : ℕ} (hl : l.Prime) (P : Type) [AddCommGroup P]
    [Module (ZMod (l ^ (k + 1))) P] [Module.Free (ZMod (l ^ (k + 1))) P]
    [Module.Finite (ZMod (l ^ (k + 1))) P] :
    ∃ τ : P →+ (Fin (Module.finrank (ZMod (l ^ (k + 1))) P) → ZMod l), Surjective τ ∧
      ∀ p, τ p = 0 ↔ ∃ p', p = l • p' := by
  haveI : Fact (1 < l ^ (k + 1)) := ⟨Nat.one_lt_pow k.succ_ne_zero hl.one_lt⟩
  let b := Module.finBasis (ZMod (l ^ (k + 1))) P
  let c := ZMod.castHom (dvd_pow_self l k.succ_ne_zero) (ZMod l)
  refine ⟨(c.toAddMonoidHom.compLeft _).comp b.equivFun.toLinearMap.toAddMonoidHom, fun v => ?_,
    fun p => ⟨fun h => ?_, ?_⟩⟩
  · choose w hw using fun i => ZMod.castHom_surjective (dvd_pow_self l k.succ_ne_zero) (v i)
    refine ⟨b.equivFun.symm w, funext fun i => ?_⟩
    show c (b.equivFun (b.equivFun.symm w) i) = _
    rw [LinearEquiv.apply_symm_apply, hw]
  · have : ∀ i, ∃ s, b.equivFun p i = l • s := fun i => by
      have h1 : c (b.equivFun p i) = 0 := congrFun h i
      obtain ⟨n, hn⟩ := ZMod.intCast_surjective (b.equivFun p i)
      rw [← hn, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
      obtain ⟨m, rfl⟩ := h1
      exact ⟨m, by rw [← hn]; simp⟩
    choose s hs using this
    refine ⟨b.equivFun.symm s, b.equivFun.injective ?_⟩
    rw [map_nsmul, LinearEquiv.apply_symm_apply]
    exact funext hs
  · rintro ⟨p', rfl⟩
    rw [map_nsmul]
    funext i
    simp
theorem trace_idem {l k : ℕ} (hl : l.Prime) {L V : Type} [AddCommGroup L] [Module.Free ℤ L]
    [Module.Finite ℤ L] [AddCommGroup V] (e : L →ₗ[ℤ] L)
    (he : ∀ x, ∃ y, e (e x) = e x + l ^ (k + 1) • y) (s : L →+ V) (hs : Surjective s)
    (hk : ∀ x, s x = 0 ↔ ∃ y, e x = l • y) :
    ∃ r : ℕ, Nat.card V = l ^ r ∧ ((LinearMap.trace ℤ L e : ℤ) : ZMod (l ^ (k + 1))) = r := by
  haveI : Fact (1 < l ^ (k + 1)) := ⟨Nat.one_lt_pow k.succ_ne_zero hl.one_lt⟩
  haveI := local_zmod hl k
  let R := ZMod (l ^ (k + 1))
  let c : L →ₗ[ℤ] R ⊗[ℤ] L := TensorProduct.mk ℤ R L 1
  have hc : Surjective c := TensorProduct.mk_surjective ℤ L R ZMod.intCast_surjective
  have hq : ∀ n : R ⊗[ℤ] L, l ^ (k + 1) • n = 0 := fun n => by
    rw [← Nat.cast_smul_eq_nsmul R, ZMod.natCast_self, zero_smul]
  have hc0 : ∀ x, c x = 0 → ∃ y, x = l • y := fun x hx => by
    let b := Module.Free.chooseBasis ℤ L
    have : ∀ i, ∃ s, b.equivFun x i = l • s := fun i => by
      have h1 : (b.baseChange R).repr ((1 : R) ⊗ₜ x) i = 0 := by
        rw [show (1 : R) ⊗ₜ[ℤ] x = 0 from hx]; simp
      rw [Module.Basis.baseChange_repr_tmul, zsmul_one, ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
      obtain ⟨m, hm⟩ := h1
      exact ⟨l ^ k * m, by rw [Module.Basis.equivFun_apply, hm]; push_cast; simp; ring⟩
    choose s hs using this
    refine ⟨b.equivFun.symm s, b.equivFun.injective ?_⟩
    rw [map_nsmul, LinearEquiv.apply_symm_apply]
    exact funext hs
  let E := e.baseChange R
  have hE : ∀ x, E (c x) = c (e x) := fun x => rfl
  have hEE : ∀ n, E (E n) = E n := fun n => by
    obtain ⟨x, rfl⟩ := hc n
    obtain ⟨y, hy⟩ := he x
    rw [hE, hE, hy, map_add, map_nsmul, hq, add_zero]
  have hid : IsIdempotentElem E := LinearMap.ext hEE
  have hP := LinearMap.IsIdempotentElem.isProj_range E hid
  haveI : Module.Projective R (LinearMap.range E) := Module.Projective.of_split
    (LinearMap.range E).subtype hP.codRestrict (LinearMap.ext hP.codRestrict_apply_cod)
  let κ : R ⊗[ℤ] L →ₗ[R] LinearMap.ker E := (LinearMap.id - E).codRestrict _ fun n => by
    simp [hEE]
  have hκ : ∀ n : LinearMap.ker E, κ n = n := fun n => Subtype.ext (by
    show n.1 - E n = n.1
    rw [show E n = 0 from n.2, sub_zero])
  haveI : Module.Projective R (LinearMap.ker E) := Module.Projective.of_split
    (LinearMap.ker E).subtype κ (LinearMap.ext hκ)
  haveI : Module.Finite R (LinearMap.ker E) := Module.Finite.of_surjective κ fun n => ⟨_, hκ n⟩
  haveI : Module.Free R (LinearMap.ker E) := Module.free_of_flat_of_isLocalRing
  haveI : Module.Free R (LinearMap.range E) := Module.free_of_flat_of_isLocalRing
  obtain ⟨τ, hτ, hτ0⟩ := red_free (k := k) hl (LinearMap.range E)
  refine ⟨Module.finrank R (LinearMap.range E), ?_, ?_⟩
  · let t := τ.comp (E.rangeRestrict.toAddMonoidHom.comp c.toAddMonoidHom)
    have ht : Surjective t := hτ.comp (E.surjective_rangeRestrict.comp hc)
    have hker : s.ker = t.ker := by
      ext x
      rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, hk]
      show _ ↔ τ (E.rangeRestrict (c x)) = 0
      rw [hτ0]
      constructor
      · rintro ⟨y, hy⟩
        refine ⟨E.rangeRestrict (c y), Subtype.ext ?_⟩
        show E (c x) = l • E (c y)
        rw [← hEE, hE, hy, map_nsmul, map_nsmul]
      · rintro ⟨p, hp⟩
        have h1 : c (e x) = l • p.1 := congrArg Subtype.val hp
        obtain ⟨y, hy⟩ := hc p.1
        obtain ⟨z, hz⟩ := hc0 (e x - l • y) (by rw [map_sub, map_nsmul, hy, h1, sub_self])
        exact ⟨y + z, by rw [smul_add, ← hz]; abel⟩
    have h1 := AddSubgroup.index_ker s
    have h2 := AddSubgroup.index_ker t
    rw [AddMonoidHom.range_eq_top.2 hs, AddSubgroup.card_top] at h1
    rw [AddMonoidHom.range_eq_top.2 ht, AddSubgroup.card_top, Nat.card_fun, Nat.card_zmod,
      Nat.card_fin] at h2
    rw [← h1, hker, h2]
  · rw [← hP.trace, LinearMap.trace_baseChange]; rfl
end TateCohomologyVanishing
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
open Function
noncomputable section
set_option linter.style.haveILetI false
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace TateCohomologyVanishing
variable {Γ : Type} [Group Γ] [Fintype Γ] {l : ℕ} {X Y F : Type} [AddCommGroup X]
  [Module (IntGroupRing Γ) X] [AddCommGroup Y] [Module (IntGroupRing Γ) Y] [AddCommGroup F] [Module (IntGroupRing Γ) F]
def toLin (f : X →+ Y) (h : ∀ (g : Γ) x, f (o g • x) = o g • f x) : X →ₗ[IntGroupRing Γ] Y where
  toFun := f
  map_add' := f.map_add
  map_smul' := fun r x => by
    induction r using MonoidAlgebra.induction_on with
    | of g => exact h g x
    | add a b ha hb => simp only [add_smul, map_add, ha, hb, RingHom.id_apply]
    | smul n a ha => simp only [smul_assoc, map_zsmul, ha, RingHom.id_apply]
def Fix (H : Subgroup Γ) (Y : Type) [AddCommGroup Y] [Module (IntGroupRing Γ) Y] : AddSubgroup Y where
  carrier := {y | ∀ g ∈ H, o g • y = y}
  add_mem' := fun hx hy g hg => by rw [smul_add, hx g hg, hy g hg]
  zero_mem' := fun g _ => smul_zero _
  neg_mem' := fun hx g hg => by rw [smul_neg, hx g hg]
theorem exists_e (hl : l.Prime) (hY : ∀ y : Y, l • y = 0) (h : HigmanCondition Γ Y)
    [Module.Projective (IntGroupRing Γ) F] (s : F →ₗ[IntGroupRing Γ] Y) (hs : Surjective s) (k : ℕ) :
    ∃ e : F →ₗ[IntGroupRing Γ] F, (∀ x, s (e x) = s x) ∧ (∀ x, s x = 0 → ∃ y, e x = l • y) ∧
      ∀ x, ∃ y, e (e x) = e x + l ^ (k + 1) • y := by
  induction k with
  | zero =>
    obtain ⟨s', hs'⟩ := factor (lS Γ l F).mkQ s (Submodule.mkQ_surjective _) fun x hx => by
      obtain ⟨z, rfl⟩ := mem_multiplesSubmodule.1 ((Submodule.Quotient.mk_eq_zero _).1 hx)
      rw [map_nsmul, hY]
    obtain ⟨σ, hσ⟩ := sect hl (lq l) s'.toAddMonoidHom fun y => by
      obtain ⟨x, rfl⟩ := hs y
      exact ⟨_, hs' x⟩
    have hσ : ∀ y, s' (σ y) = y := hσ
    obtain ⟨θ, hθ⟩ := h
    let t : Y →ₗ[IntGroupRing Γ] F ⧸ lS Γ l F := toLin
      { toFun := fun y => ∑ g : Γ, o g • σ (θ (o g⁻¹ • y))
        map_zero' := by simp
        map_add' := fun a b => by simp [Finset.sum_add_distrib] } fun h y => by
      show ∑ k : Γ, _ = o h • ∑ k : Γ, _
      rw [Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulLeft h)]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [← mul_smul, mul_assoc, ← map_mul]
    have ht : ∀ y, s' (t y) = y := fun y => by
      show s' (∑ g : Γ, o g • σ (θ (o g⁻¹ • y))) = y
      simp only [map_sum, map_smul, hσ, hθ]
    obtain ⟨e, he⟩ := Module.projective_lifting_property (lS Γ l F).mkQ (t ∘ₗ s)
      (Submodule.mkQ_surjective _)
    have he : ∀ x, (lS Γ l F).mkQ (e x) = t (s x) := LinearMap.congr_fun he
    have h1 : ∀ x, s (e x) = s x := fun x => by rw [← hs', he, ht]
    have h2 : ∀ x, s x = 0 → ∃ y, e x = l • y := fun x hx => by
      have := he x
      rw [hx, map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_multiplesSubmodule] at this
      exact this.imp fun _ => Eq.symm
    refine ⟨e, h1, h2, fun x => ?_⟩
    obtain ⟨y, hy⟩ := h2 (e x - x) (by rw [map_sub, h1, sub_self])
    exact ⟨y, by rw [zero_add, pow_one, ← hy, map_sub]; abel⟩
  | succ k ih =>
    obtain ⟨e, h1, h2, h3⟩ := ih
    let e : Module.End (IntGroupRing Γ) F := e
    let n : Module.End (IntGroupRing Γ) F := e * e - e
    have hn : ∀ x, ∃ y, n x = l ^ (k + 1) • y := fun x => (h3 x).imp fun y hy => by
      show e (e x) - e x = _
      exact sub_eq_iff_eq_add'.2 hy
    let e' : Module.End (IntGroupRing Γ) F := 3 • (e * e) - 2 • (e * e * e)
    have he' : ∀ x, e' x = 3 • e (e x) - 2 • e (e (e x)) := fun _ => rfl
    have key : e' * e' = e' + n * n * (4 • n - 3 • 1) := by
      simp only [e', n]
      noncomm_ring
    have h1 : ∀ x, s (e x) = s x := h1
    refine ⟨e', fun x => ?_, fun x hx => ?_, fun x => ?_⟩
    · rw [he', map_sub, map_nsmul, map_nsmul, h1, h1, h1, h1, h1]; abel
    · obtain ⟨y, hy⟩ := h2 x hx
      have hy : e x = l • y := hy
      exact ⟨3 • e y - 2 • e (e y), by
        rw [he', hy, map_nsmul, map_nsmul, smul_sub, smul_comm l 3, smul_comm l 2]⟩
    · obtain ⟨y, hy⟩ := hn ((4 • n - 3 • 1 : Module.End (IntGroupRing Γ) F) x)
      obtain ⟨z, hz⟩ := hn y
      refine ⟨l ^ k • z, ?_⟩
      have : e' (e' x) = e' x + n (n ((4 • n - 3 • 1 : Module.End (IntGroupRing Γ) F) x)) :=
        LinearMap.congr_fun key x
      rw [this, hy, map_nsmul, hz, smul_smul, smul_smul]
      congr 2
      ring
theorem char_aux (hl : l.Prime) (hY : ∀ y : Y, l • y = 0) (h : HigmanCondition Γ Y)
    [Module.Projective (IntGroupRing Γ) F] (fr : Module.Free ℤ F) (fi : Module.Finite ℤ F)
    (tf : ∀ x : F, l • x = 0 → x = 0) (s : F →ₗ[IntGroupRing Γ] Y) (hs : Surjective s) (k : ℕ) :
    ∃ χ : Γ → ZMod (l ^ (k + 1)), ∀ H : Subgroup Γ, ∃ r : ℕ, Nat.card (Fix H Y) = l ^ r ∧
      ∑ g : H, χ g = Nat.card H * r := by
  obtain ⟨e, h1, h2, h3⟩ := exists_e hl hY h s hs k
  let ρ : Γ → F →ₗ[ℤ] F := fun g =>
    ((DistribSMul.toAddMonoidHom F (o g)).comp e.toAddMonoidHom).toIntLinearMap
  refine ⟨fun g => (LinearMap.trace ℤ F (ρ g) : ℤ), fun H => ?_⟩
  let L : Submodule ℤ F := (Fix H F).toIntSubmodule
  have tfk : ∀ (j : ℕ) (x : F), l ^ j • x = 0 → x = 0 := fun j => by
    induction j with
    | zero => simp
    | succ j ih => exact fun x hx => tf _ (ih _ (by rwa [pow_succ, mul_smul] at hx))
  have sat : ∀ (j : ℕ) (x : F), l ^ j • x ∈ L → x ∈ L := fun j x hx g hg =>
    sub_eq_zero.1 (tfk j _ (by rw [smul_sub, ← sn, hx g hg, sub_self]))
  have hL : ∀ x ∈ L, e.toAddMonoidHom.toIntLinearMap x ∈ L := fun x hx g hg => by
    show o g • e x = e x
    rw [← map_smul, hx g hg]
  let eL : L →ₗ[ℤ] L := e.toAddMonoidHom.toIntLinearMap.restrict hL
  have heL : ∀ x, (eL x : F) = e x := fun _ => rfl
  let sL : L →+ Fix H Y :=
    { toFun := fun x => ⟨s x, fun g hg => by rw [← map_smul, x.2 g hg]⟩
      map_zero' := Subtype.ext (map_zero s)
      map_add' := fun a b => Subtype.ext (map_add s _ _) }
  obtain ⟨r, hr, htr⟩ := trace_idem (k := k) hl eL (fun x => by
      obtain ⟨y, hy⟩ := h3 x
      have : l ^ (k + 1) • y ∈ L := by
        rw [← sub_eq_iff_eq_add'.2 hy]
        exact L.sub_mem (eL (eL x)).2 (eL x).2
      exact ⟨⟨y, sat _ _ this⟩, Subtype.ext hy⟩) sL (fun y => by
      obtain ⟨b, hb⟩ := (higmanCriterion_of_higmanCondition h H).h0 y y.2
      obtain ⟨x, rfl⟩ := hs b
      exact ⟨⟨SubgroupNormElement H • x, fun g hg => of_smul_normElement_smul hg x⟩, Subtype.ext (by rw [hb, ← map_smul]; rfl)⟩)
    (fun x => ⟨fun hx => by
      obtain ⟨y, hy⟩ := h2 x (congrArg Subtype.val hx)
      have : l ^ 1 • y ∈ L := by rw [pow_one, ← hy]; exact (eL x).2
      exact ⟨⟨y, sat _ _ this⟩, Subtype.ext hy⟩, fun ⟨y, hy⟩ => Subtype.ext (by
      have hy : e x = l • (y : F) := congrArg Subtype.val hy
      show s x = 0
      rw [← h1, hy, map_nsmul, hY])⟩)
  refine ⟨r, hr, ?_⟩
  have hN : ∀ x, (∑ g : H, ρ g) x = SubgroupNormElement H • e x := fun x => by
    rw [LinearMap.sum_apply, nm_smul]; rfl
  have hm : ∀ x, (∑ g : H, ρ g) x ∈ L := fun x g hg => by rw [hN, of_smul_normElement_smul hg]
  have t1 := LinearMap.trace_restrict_eq_of_forall_mem L _ hm
  have t2 : (∑ g : H, ρ g).restrict (fun x _ => hm x) = Nat.card H • eL :=
    LinearMap.ext fun x => Subtype.ext (by
      show (∑ g : H, ρ g) x = Nat.card H • e x
      rw [hN]; exact normElement_smul_of_fixed (eL x).2)
  rw [t2, map_nsmul, map_sum] at t1
  rw [← htr, ← Int.cast_sum, ← t1]
  simp
theorem char_mod (hl : l.Prime) [Finite Y] (hY : ∀ y : Y, l • y = 0) (h : HigmanCondition Γ Y) (k : ℕ) :
    ∃ χ : Γ → ZMod (l ^ (k + 1)), ∀ H : Subgroup Γ, ∃ r : ℕ, Nat.card (Fix H Y) = l ^ r ∧
      ∑ g : H, χ g = Nat.card H * r := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin' (IntGroupRing Γ) Y
  exact char_aux hl hY h (inferInstanceAs (Module.Free ℤ (Fin n → IntGroupRing Γ)))
    (fgZ (Γ := Γ) inferInstance) (fun x hx => funext fun i => intGroupRing_eq_zero_of_nsmul_eq_zero hl.ne_zero _ (congrFun hx i))
    s hs k
theorem sum_zero {A : Type} [AddCommGroup A] (δ : Γ → A)
    (h : ∀ z : Γ, ∑ g : Subgroup.zpowers z, δ g = 0) : ∑ g, δ g = 0 := by
  haveI := Fintype.ofFinite (Subgroup Γ)
  have key : ∀ H : Subgroup Γ, ∑ g with Subgroup.zpowers g = H, δ g = 0 := by
    intro H
    induction H using WellFoundedLT.induction with
    | ind H ih =>
    by_cases hH : ∃ z, Subgroup.zpowers z = H
    · obtain ⟨z, rfl⟩ := hH
      have h1 := h z
      rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ Subgroup.zpowers z)) (by simp) δ,
        ← Finset.sum_fiberwise _ Subgroup.zpowers, Finset.sum_eq_single (Subgroup.zpowers z)] at h1
      · rw [← h1]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun e => ⟨e ▸ Subgroup.mem_zpowers g, e⟩, fun e => e.2⟩
      · intro K _ hK
        by_cases hle : K ≤ Subgroup.zpowers z
        · rw [← ih K (lt_of_le_of_ne hle hK)]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext g
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun e => e.2, fun e => ⟨hle (e ▸ Subgroup.mem_zpowers g), e⟩⟩
        · refine Finset.sum_eq_zero fun g hg => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
          exact absurd (hg.2 ▸ (Subgroup.zpowers_le).2 hg.1) hle
      · simp
    · exact Finset.sum_eq_zero fun g hg => absurd ⟨g, (Finset.mem_filter.1 hg).2⟩ hH
  rw [← Finset.sum_fiberwise _ Subgroup.zpowers]
  exact Finset.sum_eq_zero fun H _ => key H
end TateCohomologyVanishing
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
open Function
noncomputable section
set_option linter.style.haveILetI false
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace TateCohomologyVanishing
variable {Γ : Type} [Group Γ] [Fintype Γ] {l : ℕ} {X M Y Y' : Type} [AddCommGroup X]
  [Module (IntGroupRing Γ) X] [AddCommGroup M] [Module (IntGroupRing Γ) M] [AddCommGroup Y] [Module (IntGroupRing Γ) Y]
  [AddCommGroup Y'] [Module (IntGroupRing Γ) Y']
theorem fix_pow (hl : l.Prime) (hY : ∀ y : Y, l • y = 0) (h : HigmanCondition Γ Y) (Q Z' Z : Subgroup Γ)
    (hQ : IsPGroup l Q) (hZ' : ¬ l ∣ Nat.card Z') (hc : ∀ a ∈ Q, ∀ b ∈ Z', a * b = b * a)
    (hZ : Z = Q ⊔ Z') : Nat.card (Fix Z' Y) = Nat.card (Fix Z Y) ^ Nat.card Q := by
  let a : Q →* AddMonoid.End (Fix Z' Y) :=
    { toFun := fun g =>
        { toFun := fun y => ⟨o (g : Γ) • y.1, fun b hb => by
            rw [oo, ← hc g g.2 b hb, ← oo, y.2 b hb]⟩
          map_zero' := Subtype.ext (smul_zero _)
          map_add' := fun x y => Subtype.ext (smul_add _ _ _) }
      map_one' := AddMonoidHom.ext fun y => Subtype.ext (o1 y.1)
      map_mul' := fun g k => AddMonoidHom.ext fun y => Subtype.ext (oo _ _ y.1).symm }
  obtain ⟨m, hm⟩ := exists_inv hl hZ' hY
  rw [(keyK hl hQ a (fun y => Subtype.ext (hY y)) fun v hv => ?_).2]
  · congr 1
    refine Nat.card_congr
      { toFun := fun y => ⟨y.1.1, fun g hg => ?_⟩
        invFun := fun y => ⟨⟨y.1, fun g hg => y.2 g (hZ ▸ Subgroup.mem_sup_right hg)⟩,
          fun g => Subtype.ext (y.2 g (hZ ▸ Subgroup.mem_sup_left g.2))⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let St : Subgroup Γ :=
      { carrier := {g | o g • y.1.1 = y.1.1}
        mul_mem' := fun {a b} ha hb => by
          show o (a * b) • _ = _
          rw [← oo, hb, ha]
        one_mem' := o1 _
        inv_mem' := fun {a} ha => by
          show o a⁻¹ • _ = _
          conv_lhs => rw [← ha, oo, inv_mul_cancel, o1] }
    have : Q ⊔ Z' ≤ St := sup_le (fun g hg => congrArg Subtype.val (y.2 ⟨g, hg⟩)) y.1.2
    exact this (hZ ▸ hg)
  · obtain ⟨b, hb⟩ := (higmanCriterion_of_higmanCondition h Q).h0 v.1 fun g hg => congrArg Subtype.val (hv ⟨g, hg⟩)
    refine ⟨m • ⟨SubgroupNormElement Z' • b, fun g hg => of_smul_normElement_smul hg b⟩, Subtype.ext ?_⟩
    rw [AddSubgroup.val_finsetSum]
    show _ = ∑ g : Q, o (g : Γ) • m • SubgroupNormElement Z' • b
    rw [← nm_smul, sn, ← hm v.1, ← normElement_smul_of_fixed v.2, hb]
    congr 1
    simp only [nm_smul, Finset.smul_sum, oo]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun q _ => by rw [hc _ q.2 _ z.2]
theorem fix_cyc (hl : l.Prime) [Finite Y] (hY : ∀ y : Y, l • y = 0) (h : HigmanCondition Γ Y)
    (hY' : ∀ y : Y', l • y = 0) (h' : HigmanCondition Γ Y')
    (e : ∀ g : Γ, ¬ l ∣ orderOf g →
      Nat.card (Fix (Subgroup.zpowers g) Y) = Nat.card (Fix (Subgroup.zpowers g) Y')) (z : Γ) :
    Nat.card (Fix (Subgroup.zpowers z) Y) = Nat.card (Fix (Subgroup.zpowers z) Y') := by
  haveI := Fact.mk hl
  obtain ⟨a, m, hm, hz⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos z).ne' l hl.one_lt.ne'
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero l)
  have o1 : orderOf (z ^ m) = l ^ a := by
    rw [orderOf_pow_of_dvd hm0 (hz ▸ dvd_mul_left _ _), hz,
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hm0)]
  have o2 : orderOf (z ^ l ^ a) = m := by
    rw [orderOf_pow_of_dvd (pow_ne_zero _ hl.ne_zero) (hz ▸ dvd_mul_right _ _), hz,
      Nat.mul_div_cancel_left _ (pow_pos hl.pos _)]
  have hQ : IsPGroup l (Subgroup.zpowers (z ^ m)) := IsPGroup.of_card (by rw [Nat.card_zpowers, o1])
  have hZ' : ¬ l ∣ Nat.card (Subgroup.zpowers (z ^ l ^ a)) := by rwa [Nat.card_zpowers, o2]
  have hc : ∀ x ∈ Subgroup.zpowers (z ^ m), ∀ y ∈ Subgroup.zpowers (z ^ l ^ a), x * y = y * x := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact (((Commute.refl z).pow_pow _ _).zpow_zpow _ _).eq
  have hZ : Subgroup.zpowers z = Subgroup.zpowers (z ^ m) ⊔ Subgroup.zpowers (z ^ l ^ a) := by
    refine le_antisymm (Subgroup.zpowers_le.2 ?_) (sup_le
      (Subgroup.zpowers_le.2 (Subgroup.npow_mem_zpowers _ _))
      (Subgroup.zpowers_le.2 (Subgroup.npow_mem_zpowers _ _)))
    obtain ⟨i, j, hij⟩ := Nat.isCoprime_iff_coprime.2
      (((Nat.Prime.coprime_iff_not_dvd hl).2 hm).symm.pow_right a)
    have : z = (z ^ m) ^ i * (z ^ l ^ a) ^ j := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm _ i,
        mul_comm _ j, hij, zpow_one]
    have h2 := Subgroup.mul_mem_sup (Subgroup.zpow_mem_zpowers (z ^ m) i)
      (Subgroup.zpow_mem_zpowers (z ^ l ^ a) j)
    rwa [← this] at h2
  have := e (z ^ l ^ a) (by rwa [o2])
  rw [fix_pow hl hY h _ _ _ hQ hZ' hc hZ, fix_pow hl hY' h' _ _ _ hQ hZ' hc hZ] at this
  exact Nat.pow_left_injective Nat.card_pos.ne' this
theorem fix_top (hl : l.Prime) [Finite Y] [Finite Y'] (hY : ∀ y : Y, l • y = 0) (h : HigmanCondition Γ Y)
    (hY' : ∀ y : Y', l • y = 0) (h' : HigmanCondition Γ Y')
    (e : ∀ g : Γ, ¬ l ∣ orderOf g →
      Nat.card (Fix (Subgroup.zpowers g) Y) = Nat.card (Fix (Subgroup.zpowers g) Y')) :
    Nat.card (Fix (⊤ : Subgroup Γ) Y) = Nat.card (Fix (⊤ : Subgroup Γ) Y') := by
  obtain ⟨r, hr, -⟩ := (char_mod hl hY h 0).choose_spec ⊤
  obtain ⟨r', hr', -⟩ := (char_mod hl hY' h' 0).choose_spec ⊤
  let N := Nat.card (⊤ : Subgroup Γ)
  let k := N * r + N * r'
  obtain ⟨χ, hχ⟩ := char_mod hl hY h k
  obtain ⟨χ', hχ'⟩ := char_mod hl hY' h' k
  have inj := Nat.pow_right_injective hl.two_le
  have h0 := sum_zero (fun g => χ g - χ' g) fun z => by
    obtain ⟨s, hs, h1⟩ := hχ (Subgroup.zpowers z)
    obtain ⟨s', hs', h2⟩ := hχ' (Subgroup.zpowers z)
    have : s = s' := inj (by
      show l ^ s = l ^ s'
      rw [← hs, ← hs', fix_cyc hl hY h hY' h' e])
    rw [Finset.sum_sub_distrib, h1, h2, this, sub_self]
  obtain ⟨s, hs, h1⟩ := hχ ⊤
  obtain ⟨s', hs', h2⟩ := hχ' ⊤
  obtain rfl : r = s := inj (hr.symm.trans hs)
  obtain rfl : r' = s' := inj (hr'.symm.trans hs')
  rw [Finset.sum_sub_distrib, ← Subgroup.topEquiv.toEquiv.sum_comp χ,
    ← Subgroup.topEquiv.toEquiv.sum_comp χ', sub_eq_zero] at h0
  have h3 : ((N * r : ℕ) : ZMod (l ^ (k + 1))) = (N * r' : ℕ) := by
    push_cast
    exact h1.symm.trans (h0.trans h2)
  have hk : k < l ^ (k + 1) := (Nat.lt_succ_self k).trans (Nat.lt_pow_self hl.one_lt)
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
  rw [hr, hr', Nat.eq_of_mul_eq_mul_left Nat.card_pos h3]
def conj (Γ : Type) [Group Γ] (X M : Type) [AddCommGroup X] [Module (IntGroupRing Γ) X] [AddCommGroup M]
    [Module (IntGroupRing Γ) M] : Representation ℤ Γ (X →+ M) where
  toFun g := AddMonoidHom.toIntLinearMap
    { toFun := fun f => (DistribSMul.toAddMonoidHom M (o g)).comp
        (f.comp (DistribSMul.toAddMonoidHom X (o g⁻¹)))
      map_zero' := by ext; simp
      map_add' := fun _ _ => by ext; simp }
  map_one' := by ext f x; simp
  map_mul' g h := by ext f x; simp [oo]
omit [Fintype Γ] in
theorem conj_smul (g : Γ) (f : (conj Γ X M).asModule) (x : X) :
    (conj Γ X M).asModuleEquiv (o g • f) x = o g • (conj Γ X M).asModuleEquiv f (o g⁻¹ • x) := by
  rw [Representation.asModuleEquiv_map_smul, o, Representation.asAlgebraHom_of]; rfl
theorem higmanCondition_conj_asModule (h : HigmanCondition Γ X) : HigmanCondition Γ (conj Γ X M).asModule := by
  obtain ⟨θ, hθ⟩ := h
  let E := (conj Γ X M).asModuleEquiv
  refine ⟨{ toFun := fun f => E.symm ((E f).comp θ)
            map_zero' := by simp
            map_add' := fun a b => by rw [map_add, AddMonoidHom.add_comp, map_add] }, fun f => ?_⟩
  refine E.injective (AddMonoidHom.ext fun x => ?_)
  rw [map_sum, AddMonoidHom.finsetSum_apply]
  conv_rhs => rw [← hθ x, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [conj_smul]
  show o g • E (o g⁻¹ • f) (θ (o g⁻¹ • x)) = _
  rw [conj_smul, oo, mul_inv_cancel, o1, inv_inv]
omit [Fintype Γ] in
theorem fix_conj (S : Subgroup Γ) :
    Nat.card (Fix S (conj Γ X M).asModule) = Nat.card (Eqv S X M) := by
  refine Nat.card_congr ((conj Γ X M).asModuleEquiv.toEquiv.subtypeEquiv fun f =>
    ⟨fun h g hg x => ?_, fun h g hg => (conj Γ X M).asModuleEquiv.injective
      (AddMonoidHom.ext fun x => ?_)⟩)
  · have := conj_smul g f (o g • x)
    rw [h g hg, oo, inv_mul_cancel, o1] at this
    exact this
  · rw [conj_smul]
    refine (h g hg _).symm.trans ?_
    rw [oo, mul_inv_cancel, o1]; rfl
theorem card_lin : Nat.card (X →ₗ[IntGroupRing Γ] M) = Nat.card (Eqv (⊤ : Subgroup Γ) X M) :=
  Nat.card_congr
    { toFun := fun f => ⟨f.toAddMonoidHom, fun g _ x => f.map_smul _ x⟩
      invFun := fun f => toLin f.1 fun g => f.2 g trivial
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
end TateCohomologyVanishing
open TateCohomologyVanishing
theorem cartan : T.Cartan := by
  intro l Γ _ _ X X' M _ _ _ _ _ _ _ _ _ hl _ _ hM hX hX' e
  haveI : Finite (conj Γ X M).asModule := (DFunLike.finite (X →+ M) :)
  haveI : Finite (conj Γ X' M).asModule := (DFunLike.finite (X' →+ M) :)
  rw [card_lin, card_lin, ← fix_conj, ← fix_conj]
  refine fix_top hl (fun f => ?_) (higmanCondition_conj_asModule hX) (fun f => ?_) (higmanCondition_conj_asModule hX') fun g hg => ?_
  · exact (conj Γ X M).asModuleEquiv.injective (AddMonoidHom.ext fun x => by
      rw [map_nsmul, map_zero]; exact hM _)
  · exact (conj Γ X' M).asModuleEquiv.injective (AddMonoidHom.ext fun x => by
      rw [map_nsmul, map_zero]; exact hM _)
  · rw [fix_conj, fix_conj, ← equivariantHomCard_eq_card_zpowers, ← equivariantHomCard_eq_card_zpowers, e g hg]
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingTracePairing
theorem val_smul_add {l : ℕ} [Fact l.Prime] {M : Type} [AddCommGroup M] {m : M} (hm : l • m = 0)
    (a b : ZMod l) : (a + b).val • m = a.val • m + b.val • m := by
  rw [ZMod.val_add, ← add_smul]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) l]
  rw [add_smul ((a.val + b.val) % l), mul_comm, mul_smul, hm, smul_zero, add_zero]
def rk {l : ℕ} [Fact l.Prime] {X M : Type} [AddCommGroup X] [AddCommGroup M]
    (hM : ∀ m : M, l • m = 0) (ξ : X →+ ZMod l) (m : M) : X →+ M :=
  AddMonoidHom.mk' (fun x => (ξ x).val • m) fun a b => by rw [map_add, val_smul_add (hM m)]
structure IsTraceModPrime {l : ℕ} {M : Type} [AddCommGroup M] (T : (M →+ M) →+ ZMod l) : Prop where
  cyc : ∀ u v : M →+ M, T (u.comp v) = T (v.comp u)
  one : ∀ (u : M →+ M) (ξ : M →+ ZMod l) (m : M), (∀ x, u x = (ξ x).val • m) → T u = ξ m
theorem exT {l : ℕ} [Fact l.Prime] (M : Type) [AddCommGroup M] [Finite M]
    (hM : ∀ m : M, l • m = 0) : ∃ T : (M →+ M) →+ ZMod l, IsTraceModPrime T := by
  obtain ⟨_⟩ : Nonempty (Module (ZMod l) M) := ⟨AddCommGroup.zmodModule hM⟩
  have : Module.Finite (ZMod l) M := Module.Finite.of_finite
  refine ⟨(LinearMap.trace (ZMod l) M).toAddMonoidHom.comp
    (AddMonoidHom.toZModLinearMapEquiv l).toAddMonoidHom, fun u v => ?_, fun u ξ m h => ?_⟩
  · exact LinearMap.trace_mul_comm (ZMod l) (u.toZModLinearMap l) (v.toZModLinearMap l)
  · have : u.toZModLinearMap l = (ξ.toZModLinearMap l).smulRight m := by
      ext x
      change u x = ξ x • m
      rw [h, ← Nat.cast_smul_eq_nsmul (ZMod l), ZMod.natCast_zmod_val]
    change LinearMap.trace (ZMod l) M (u.toZModLinearMap l) = _
    rw [this, LinearMap.trace_smulRight]; rfl
theorem sep {l : ℕ} [Fact l.Prime] {X : Type} [AddCommGroup X] (hX : ∀ m : X, l • m = 0) (x : X)
    (h : ∀ ξ : X →+ ZMod l, ξ x = 0) : x = 0 := by
  obtain ⟨_⟩ : Nonempty (Module (ZMod l) X) := ⟨AddCommGroup.zmodModule hX⟩
  exact (Module.forall_dual_apply_eq_zero_iff (ZMod l) x).1 fun φ => h φ.toAddMonoidHom
theorem finHom {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Finite X] [Finite Y] :
    Finite (X →+ Y) := Finite.of_injective _ DFunLike.coe_injective
theorem card_dual {l : ℕ} [Fact l.Prime] {X : Type} [AddCommGroup X] [Finite X]
    (hX : ∀ m : X, l • m = 0) : Nat.card (X →+ ZMod l) = Nat.card X := by
  obtain ⟨_⟩ : Nonempty (Module (ZMod l) X) := ⟨AddCommGroup.zmodModule hX⟩
  have : Module.Finite (ZMod l) X := Module.Finite.of_finite
  rw [Nat.card_congr (AddMonoidHom.toZModLinearMapEquiv l).toEquiv,
    Module.natCard_eq_pow_finrank (K := ZMod l), Module.natCard_eq_pow_finrank (K := ZMod l) (V := X)]
  exact congrArg _ Subspace.dual_finrank_eq
theorem card_eq_card_ker_mul_card_range {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y) :
    Nat.card X = Nat.card f.ker * Nat.card f.range := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker, mul_comm,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]
theorem perp {l : ℕ} [Fact l.Prime] {W U : Type} [AddCommGroup W] [AddCommGroup U] [Finite U]
    (hU : ∀ m : U, l • m = 0) (β : W →+ U →+ ZMod l) :
    Nat.card W ≤ Nat.card β.ker * Nat.card U := by
  have : Finite (U →+ ZMod l) := finHom
  rw [card_eq_card_ker_mul_card_range β, ← card_dual hU]
  exact Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective _ Subtype.val_injective)
section
variable {R : Type} [Ring R] {X Y Z : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y]
  [Module R Y] [AddCommGroup Z] [Module R Z]
theorem lift [Module.Projective R Z] (s : X →ₗ[R] Y) (g : Z →ₗ[R] Y) (h : ∀ z, ∃ x, s x = g z) :
    ∃ t : Z →ₗ[R] X, ∀ z, s (t z) = g z := by
  obtain ⟨t, ht⟩ := Module.projective_lifting_property s.rangeRestrict
    (g.codRestrict (LinearMap.range s) h) s.surjective_rangeRestrict
  exact ⟨t, fun z => congrArg Subtype.val (LinearMap.congr_fun ht z)⟩
theorem fac (s : X →ₗ[R] Y) (hs : Function.Injective s) (g : Z →ₗ[R] Y)
    (h : ∀ z, ∃ x, s x = g z) : ∃ t : Z →ₗ[R] X, ∀ z, s (t z) = g z := by
  choose t ht using h
  exact ⟨⟨⟨t, fun a b => hs (by simp [ht])⟩, fun a b => hs (by simp [ht])⟩, ht⟩
theorem desc (s : X →ₗ[R] Y) (hs : Function.Surjective s) (g : X →ₗ[R] Z)
    (h : ∀ x, s x = 0 → g x = 0) : ∃ t : Y →ₗ[R] Z, ∀ x, t (s x) = g x :=
  ⟨((LinearMap.ker s).liftQ g h) ∘ₗ (s.quotKerEquivOfSurjective hs).symm.toLinearMap, fun x => by
    have : (s.quotKerEquivOfSurjective hs).symm (s x) = Submodule.Quotient.mk x := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, this]; rfl⟩
end
theorem exists_addMonoidHom_lift_of_surjective {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] (s : X →+ Y)
    (hs : Function.Surjective s) (g : X →+ Z) (h : ∀ x, s x = 0 → g x = 0) :
    ∃ t : Y →+ Z, ∀ x, t (s x) = g x := by
  obtain ⟨t, ht⟩ := desc s.toIntLinearMap hs g.toIntLinearMap h
  exact ⟨t.toAddMonoidHom, ht⟩
theorem extA {l : ℕ} [Fact l.Prime] {G M Ω : Type} [AddCommGroup G] [AddCommGroup M]
    [AddCommGroup Ω] (hM : ∀ m : M, l • m = 0) (ε : G →+ M) (hε : Function.Surjective ε)
    (β : ε.ker →+ Ω) (hβ : ∀ n, ∃ ω, l • ω = β n) : ∃ lam : G →+ Ω, ∀ n : ε.ker, lam n = β n := by
  obtain ⟨_⟩ : Nonempty (Module (ZMod l) M) := ⟨AddCommGroup.zmodModule hM⟩
  let b := Module.Basis.ofVectorSpace (ZMod l) M
  choose g hg using fun i => hε (b i)
  have hl : ∀ x : G, l • x ∈ ε.ker := fun x => by rw [AddMonoidHom.mem_ker, map_nsmul, hM]
  choose ω hω using fun i => hβ ⟨l • g i, hl _⟩
  let σ := (Finsupp.linearCombination ℤ g).toAddMonoidHom
  let τ := (Finsupp.linearCombination ℤ ω).toAddMonoidHom
  have e1 : ∀ v, ε (σ v) = Finsupp.linearCombination (ZMod l) b
      (Finsupp.mapRange (fun z : ℤ => (z : ZMod l)) (by simp) v) := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a c ha hc => rw [map_add, map_add, ha, hc, Finsupp.mapRange_add (by simp), map_add]
    | single i z => simp [σ, hg, Int.cast_smul_eq_zsmul]
  have e2 : ∀ v, l • τ v = β ⟨l • σ v, hl _⟩ := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp [show (⟨0, zero_mem _⟩ : ε.ker) = 0 from rfl]
    | add a c ha hc => rw [map_add, smul_add, ha, hc, ← map_add]; congr 1; ext; simp
    | single i z =>
      have : (⟨l • σ (Finsupp.single i z), hl _⟩ : ε.ker) = z • ⟨l • g i, hl _⟩ := by
        ext; simp [σ, smul_comm l z]
      rw [this, map_zsmul, ← hω]; simp [τ, smul_comm l z]
  obtain ⟨t, ht⟩ := exists_addMonoidHom_lift_of_surjective (ε.ker.subtype.coprod σ) (fun x => by
      obtain ⟨v, hv⟩ := Finsupp.mapRange_surjective (α := _) (fun z : ℤ => (z : ZMod l)) (by simp)
        ZMod.intCast_surjective (b.repr (ε x))
      refine ⟨(⟨x - σ v, ?_⟩, v), by simp⟩
      rw [AddMonoidHom.mem_ker, map_sub, e1, hv, b.linearCombination_repr, sub_self])
    (β.coprod τ) (by
      rintro ⟨n, v⟩ h
      simp only [AddMonoidHom.coprod_apply, AddSubgroup.subtype_apply] at h ⊢
      have h1 : ε (σ v) = 0 := by
        have := congrArg ε h
        rwa [map_add, n.2, zero_add, map_zero] at this
      rw [e1] at h1
      have h2 := b.linearIndependent (h1.trans (map_zero _).symm)
      have h3 : ∀ i, (l : ℤ) ∣ v i := fun i =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simpa using DFunLike.congr_fun h2 i)
      obtain ⟨w, rfl⟩ : ∃ w, v = l • w := ⟨v.mapRange (· / l) (by simp), by
        ext i; simp [Int.mul_ediv_cancel' (h3 i)]⟩
      rw [map_nsmul, e2, ← map_add, ← map_zero β]; congr 1; ext; simpa using h)
  exact ⟨t, fun n => by simpa using ht (n, 0)⟩
end GroupRingTracePairing
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingTracePairing
variable {Γ : Type} [Group Γ] {X Y M : Type} [AddCommGroup X] [Module (IntGroupRing Γ) X]
  [AddCommGroup Y] [Module (IntGroupRing Γ) Y] [AddCommGroup M] [Module (IntGroupRing Γ) M]
theorem oo (g h : Γ) (x : X) : o g • o h • x = o (g * h) • x := by rw [map_mul, mul_smul]
theorem o1 (x : X) : o (1 : Γ) • x = x := by rw [map_one, one_smul]
theorem oi (g : Γ) (x : X) : o g • o g⁻¹ • x = x := by rw [oo, mul_inv_cancel, o1]
theorem io (g : Γ) (x : X) : o g⁻¹ • o g • x = x := by rw [oo, inv_mul_cancel, o1]
def mkLin (f : X →+ Y) (h : ∀ (g : Γ) x, f (o g • x) = o g • f x) : X →ₗ[IntGroupRing Γ] Y where
  toFun := f
  map_add' := f.map_add
  map_smul' r x := by
    induction r using MonoidAlgebra.induction_on with
    | of g => exact h g x
    | add a b ha hb => simp only [add_smul, map_add, RingHom.id_apply] at *; rw [ha, hb]
    | smul z a ha => simp only [smul_assoc, map_zsmul, RingHom.id_apply] at *; rw [ha]
def act (X : Type) [AddCommGroup X] [Module (IntGroupRing Γ) X] (g : Γ) : X →+ X :=
  AddMonoidHom.mk' (fun x => o g • x) fun _ _ => smul_add _ _ _
theorem act_apply (g : Γ) (x : X) : act X g x = o g • x := rfl
scoped[ComplementsTheory] attribute [simp] ComplementsTheory.GaloisLiftingCohomology.GaloisCohomology.GroupRingTracePairing.act_apply
variable [Fintype Γ]
def NormOfAddHom (Γ : Type) [Group Γ] [Fintype Γ] {X Y : Type} [AddCommGroup X] [Module (IntGroupRing Γ) X]
    [AddCommGroup Y] [Module (IntGroupRing Γ) Y] (f : X →+ Y) : X →ₗ[IntGroupRing Γ] Y :=
  mkLin (AddMonoidHom.mk' (fun x => ∑ g : Γ, o g • f (o g⁻¹ • x)) fun a b => by
    simp [Finset.sum_add_distrib]) fun h x => by
    simp only [AddMonoidHom.mk'_apply, Finset.smul_sum]
    rw [← Equiv.sum_comp (Equiv.mulLeft h)]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Equiv.coe_mulLeft, oo]
    congr 3; group
theorem Nr_apply (f : X →+ Y) (x : X) : NormOfAddHom Γ f x = ∑ g : Γ, o g • f (o g⁻¹ • x) := rfl
theorem higman_sum_inv_smul {θ : X →+ X} (hθ : ∀ y, ∑ g : Γ, o g • θ (o g⁻¹ • y) = y) (y : X) :
    ∑ g : Γ, o g⁻¹ • θ (o g • y) = y := by
  conv_rhs => rw [← hθ y, ← Equiv.sum_comp (Equiv.inv Γ)]
  simp
structure IsTracePairing {l : ℕ} (T : (M →+ M) →+ ZMod l)
    (B : (X →ₗ[IntGroupRing Γ] M) →+ (M →ₗ[IntGroupRing Γ] X) →+ ZMod l) : Prop where
  r : ∀ f z₀, B f (NormOfAddHom Γ z₀) = T (f.toAddMonoidHom.comp z₀)
  l : ∀ f₀ z, B (NormOfAddHom Γ f₀) z = T (f₀.comp z.toAddMonoidHom)
  s : ∃ θ : X →+ X, ∀ z : M →ₗ[IntGroupRing Γ] X, z = NormOfAddHom Γ (θ.comp z.toAddMonoidHom)
theorem exP {l : ℕ} {T : (M →+ M) →+ ZMod l} (hT : IsTraceModPrime T) (hX : HigmanCondition Γ X) :
    ∃ B : (X →ₗ[IntGroupRing Γ] M) →+ (M →ₗ[IntGroupRing Γ] X) →+ ZMod l, IsTracePairing T B := by
  obtain ⟨θ, hθ⟩ := hX
  refine ⟨AddMonoidHom.mk' (fun f => AddMonoidHom.mk'
    (fun z => T (f.toAddMonoidHom.comp (θ.comp z.toAddMonoidHom))) fun a b => ?_) fun a b => ?_,
    fun f z₀ => ?_, fun f₀ z => ?_, θ, fun z => ?_⟩
  · rw [← map_add]; congr 1; ext; simp
  · ext z; simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
    rw [← map_add]; congr 1
  · simp only [AddMonoidHom.mk'_apply]
    have : f.toAddMonoidHom.comp (θ.comp (NormOfAddHom Γ z₀).toAddMonoidHom) = ∑ g : Γ,
        (f.toAddMonoidHom.comp (θ.comp ((act X g).comp z₀))).comp (act M g⁻¹) := by
      ext x; simp [Nr_apply]
    rw [this, map_sum, Finset.sum_congr rfl fun g _ => hT.cyc _ _, ← map_sum]
    congr 1; ext x
    conv_rhs => rw [AddMonoidHom.comp_apply, ← higman_sum_inv_smul hθ (z₀ x)]
    simp
  · simp only [AddMonoidHom.mk'_apply]
    have : (NormOfAddHom Γ f₀).toAddMonoidHom.comp (θ.comp z.toAddMonoidHom) = ∑ g : Γ,
        (act M g).comp (f₀.comp ((act X g⁻¹).comp (θ.comp z.toAddMonoidHom))) := by
      ext x; simp [Nr_apply]
    rw [this, map_sum, Finset.sum_congr rfl fun g _ => hT.cyc _ _, ← map_sum]
    congr 1; ext x
    conv_rhs => rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, ← higman_sum_inv_smul hθ (z x)]
    simp
  · ext x; rw [Nr_apply]
    conv_lhs => rw [← hθ (z x)]
    simp
variable {l : ℕ} {T : (M →+ M) →+ ZMod l} {B : (X →ₗ[IntGroupRing Γ] M) →+ (M →ₗ[IntGroupRing Γ] X) →+ ZMod l}
theorem IsTracePairing.adj {B' : (Y →ₗ[IntGroupRing Γ] M) →+ (M →ₗ[IntGroupRing Γ] Y) →+ ZMod l} (h : IsTracePairing T B) (h' : IsTracePairing T B')
    (a : X →ₗ[IntGroupRing Γ] Y) (f : Y →ₗ[IntGroupRing Γ] M) (z : M →ₗ[IntGroupRing Γ] X) :
    B (f ∘ₗ a) z = B' f (a ∘ₗ z) := by
  obtain ⟨θ, hθ⟩ := h.s
  have : a ∘ₗ z = NormOfAddHom Γ (a.toAddMonoidHom.comp (θ.comp z.toAddMonoidHom)) := by
    ext x; rw [LinearMap.comp_apply, hθ z, Nr_apply, Nr_apply, ← hθ z]; simp
  rw [this, h'.r]
  conv_lhs => rw [hθ z, h.r]
  rfl
variable [Fact l.Prime]
theorem IsTracePairing.one (hT : IsTraceModPrime T) (h : IsTracePairing T B) (hM : ∀ m : M, l • m = 0) (ξ : X →+ ZMod l) (m : M)
    (z : M →ₗ[IntGroupRing Γ] X) : B (NormOfAddHom Γ (rk hM ξ m)) z = ξ (z m) := by
  rw [h.l]; exact hT.one _ (ξ.comp z.toAddMonoidHom) m fun _ => rfl
theorem IsTracePairing.tracePairing_nondegenerate_right (hT : IsTraceModPrime T) (h : IsTracePairing T B) (hM : ∀ m : M, l • m = 0) (hX : ∀ m : X, l • m = 0)
    (z : M →ₗ[IntGroupRing Γ] X) (hz : ∀ f, B f z = 0) : z = 0 :=
  LinearMap.ext fun m => sep hX _ fun ξ => by rw [← h.one hT hM, hz]
theorem IsTracePairing.tracePairing_nondegenerate_left (hT : IsTraceModPrime T) (h : IsTracePairing T B) (hM : ∀ m : M, l • m = 0) (hX : ∀ m : X, l • m = 0)
    (f : X →ₗ[IntGroupRing Γ] M) (hf : ∀ z, B f z = 0) : f = 0 :=
  LinearMap.ext fun x => sep hM _ fun ξ => by
    rw [← hf (NormOfAddHom Γ (rk hX ξ x)), h.r]
    exact (hT.one _ ξ (f x) fun _ => by simp [rk]).symm
omit [Fintype Γ] in
theorem finite_linearMap_intGroupRing [Finite X] [Finite Y] : Finite (X →ₗ[IntGroupRing Γ] Y) :=
  Finite.of_injective _ DFunLike.coe_injective
theorem card_flip [Finite X] [Finite M] (hM : ∀ m : M, l • m = 0) (hX : ∀ m : X, l • m = 0)
    (hH : HigmanCondition Γ X) : Nat.card (X →ₗ[IntGroupRing Γ] M) = Nat.card (M →ₗ[IntGroupRing Γ] X) := by
  obtain ⟨T, hT⟩ := exT M hM
  obtain ⟨B, h⟩ := exP hT hH
  have : Finite (X →ₗ[IntGroupRing Γ] M) := finite_linearMap_intGroupRing
  have : Finite (M →ₗ[IntGroupRing Γ] X) := finite_linearMap_intGroupRing
  have : Finite ((X →ₗ[IntGroupRing Γ] M) →+ ZMod l) := finHom
  have : Finite ((M →ₗ[IntGroupRing Γ] X) →+ ZMod l) := finHom
  apply le_antisymm
  · rw [← card_dual (l := l) (X := M →ₗ[IntGroupRing Γ] X) fun z => by ext; simp [hX]]
    exact Nat.card_le_card_of_injective B ((injective_iff_map_eq_zero B).2 fun f hf =>
      h.tracePairing_nondegenerate_left hT hM hX f fun z => by rw [hf]; rfl)
  · rw [← card_dual (l := l) (X := X →ₗ[IntGroupRing Γ] M) fun z => by ext; simp [hM]]
    exact Nat.card_le_card_of_injective B.flip ((injective_iff_map_eq_zero B.flip).2 fun z hz =>
      h.tracePairing_nondegenerate_right hT hM hX z fun f => DFunLike.congr_fun hz f)
end GroupRingTracePairing
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingTracePairing
variable {Γ : Type} [Group Γ] [Fintype Γ] {X Y M : Type} [AddCommGroup X] [Module (IntGroupRing Γ) X]
  [AddCommGroup Y] [Module (IntGroupRing Γ) Y] [AddCommGroup M] [Module (IntGroupRing Γ) M]
theorem higman_sum_subgroup_of_higmanCondition (P : Subgroup Γ) (h : HigmanCondition Γ X) : ∃ θ : X →+ X,
    ∀ y, ∑ g ∈ Finset.univ.filter (· ∈ P), o g • θ (o g⁻¹ • y) = y := by
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨S, hS, -⟩ := P.exists_isComplement_right 1
  refine ⟨∑ t : S, (act X (t : Γ)).comp (θ.comp (act X (t : Γ)⁻¹)), fun y => ?_⟩
  conv_rhs => rw [← hθ y, ← Function.Bijective.sum_comp hS, Fintype.sum_prod_type]
  rw [Finset.sum_subtype (p := (· ∈ (P : Set Γ))) _ (by simp)]
  refine Finset.sum_congr (by congr) fun g _ => ?_
  simp [Finset.smul_sum, oo, -map_mul]
theorem nb_of_higmanCondition (P : Subgroup Γ) (h : HigmanCondition Γ X) : TateCohomologyVanishes P X := by
  obtain ⟨θ, hθ⟩ := higman_sum_subgroup_of_higmanCondition P h
  refine ⟨fun a ha => ⟨θ a, ?_⟩, fun a ha => ?_⟩
  · conv_lhs => rw [← hθ a]
    rw [SubgroupNormElement, Finset.sum_smul]
    exact Finset.sum_congr rfl fun g hg => by rw [ha _ (P.inv_mem (by simpa using hg))]
  · have e : ∑ g ∈ Finset.univ.filter (· ∈ P), θ (o g⁻¹ • a) = 0 := by
      rw [← map_sum, ← map_zero θ, ← ha, SubgroupNormElement, Finset.sum_smul]
      congr 1
      exact Finset.sum_bijective (·⁻¹) inv_involutive.bijective (by simp) (by simp)
    rw [← hθ a, ← sub_zero (Finset.sum _ _), ← e, ← Finset.sum_sub_distrib]
    exact sum_mem fun g hg => AddSubgroup.subset_closure ⟨g, by simpa using hg, _, rfl⟩
theorem tateCohomologyVanishes_prod {P : Subgroup Γ} (h : TateCohomologyVanishes P X) (h' : TateCohomologyVanishes P Y) : TateCohomologyVanishes P (X × Y) := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨b, hb⟩ := h.1 a.1 fun g hg => congrArg Prod.fst (ha g hg)
    obtain ⟨c, hc⟩ := h'.1 a.2 fun g hg => congrArg Prod.snd (ha g hg)
    exact ⟨(b, c), Prod.ext hb hc⟩
  · have h1 := h.2 a.1 (congrArg Prod.fst ha)
    have h2 := h'.2 a.2 (congrArg Prod.snd ha)
    have : a = AddMonoidHom.inl X Y a.1 + AddMonoidHom.inr X Y a.2 := by simp
    rw [this]
    refine add_mem ?_ ?_
    · rw [← AddSubgroup.mem_comap]
      refine (AddSubgroup.closure_le _).2 ?_ h1
      rintro _ ⟨g, hg, b, rfl⟩
      exact AddSubgroup.subset_closure ⟨g, hg, (b, 0), by simp⟩
    · rw [← AddSubgroup.mem_comap]
      refine (AddSubgroup.closure_le _).2 ?_ h2
      rintro _ ⟨g, hg, b, rfl⟩
      exact AddSubgroup.subset_closure ⟨g, hg, (0, b), by simp⟩
theorem higmanCondition_regular_intGroupRing : HigmanCondition Γ (IntGroupRing Γ) := by
  refine ⟨AddMonoidHom.mk' (fun x => x.coeff 1 • (1 : IntGroupRing Γ)) fun a b => by simp [add_smul],
    fun y => ?_⟩
  simp only [AddMonoidHom.mk'_apply]
  conv_rhs => rw [← y.sum_coeff_single, Finsupp.sum_fintype _ _ (by simp)]
  refine Finset.sum_congr rfl fun g _ => ?_
  have : (o g⁻¹ • y).coeff 1 = y.coeff g := by simp [o]
  rw [this, smul_comm]
  simp [o, MonoidAlgebra.smul_single]
theorem higmanCondition_fin_pi_intGroupRing (m : ℕ) : HigmanCondition Γ (Fin m → IntGroupRing Γ) := by
  obtain ⟨θ, hθ⟩ := higmanCondition_regular_intGroupRing (Γ := Γ)
  exact ⟨AddMonoidHom.mk' (fun x i => θ (x i)) fun a b => by ext1; simp,
    fun y => funext fun i => by simpa using hθ (y i)⟩
theorem higmanCondition_prod (h : HigmanCondition Γ X) (h' : HigmanCondition Γ Y) : HigmanCondition Γ (X × Y) := by
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨θ', hθ'⟩ := h'
  exact ⟨θ.prodMap θ', fun y => Prod.ext (by simpa [Prod.fst_sum] using hθ y.1)
    (by simpa [Prod.snd_sum] using hθ' y.2)⟩
abbrev Q (Γ : Type) [Group Γ] (l : ℕ) (X : Type) [AddCommGroup X] [Module (IntGroupRing Γ) X] : Type :=
  X ⧸ lS Γ l X
abbrev mq (Γ : Type) [Group Γ] (l : ℕ) (X : Type) [AddCommGroup X] [Module (IntGroupRing Γ) X] :
    X →ₗ[IntGroupRing Γ] Q Γ l X := (lS Γ l X).mkQ
variable {l : ℕ}
omit [Fintype Γ] in
theorem mkModMultiples_eq_zero_iff {x : X} : mq Γ l X x = 0 ↔ ∃ y, l • y = x := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; rfl
omit [Fintype Γ] in
theorem mkModMultiples_surjective : Function.Surjective (mq Γ l X) := Submodule.mkQ_surjective _
omit [Fintype Γ] in
theorem Q_kill (x : Q Γ l X) : l • x = 0 := by
  obtain ⟨x, rfl⟩ := mkModMultiples_surjective x
  rw [← map_nsmul, mkModMultiples_eq_zero_iff]; exact ⟨x, rfl⟩
omit [Fintype Γ] in
theorem descQ {Z : Type} [AddCommGroup Z] (hZ : ∀ z : Z, l • z = 0) (f : X →+ Z) :
    ∃ t : Q Γ l X →+ Z, ∀ x, t (mq Γ l X x) = f x :=
  exists_addMonoidHom_lift_of_surjective (mq Γ l X).toAddMonoidHom mkModMultiples_surjective f fun x hx => by
    obtain ⟨y, rfl⟩ := mkModMultiples_eq_zero_iff.1 hx
    rw [map_nsmul, hZ]
omit [Fintype Γ] in
theorem descQL (hZ : ∀ z : M, l • z = 0) (f : X →ₗ[IntGroupRing Γ] M) :
    ∃ t : Q Γ l X →ₗ[IntGroupRing Γ] M, ∀ x, t (mq Γ l X x) = f x :=
  desc (mq Γ l X) mkModMultiples_surjective f fun x hx => by
    obtain ⟨y, rfl⟩ := mkModMultiples_eq_zero_iff.1 hx
    rw [map_nsmul, hZ]
theorem higmanCondition_quotient_multiples (h : HigmanCondition Γ X) : HigmanCondition Γ (Q Γ l X) := by
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨t, ht⟩ := descQ (Γ := Γ) (l := l) Q_kill ((mq Γ l X).toAddMonoidHom.comp θ)
  refine ⟨t, fun y => ?_⟩
  obtain ⟨y, rfl⟩ := mkModMultiples_surjective y
  conv_rhs => rw [← hθ y, map_sum]
  exact Finset.sum_congr rfl fun g _ => by rw [← (mq Γ l X).map_smul, ht, (mq Γ l X).map_smul]; rfl
theorem fin_Q (hl : l ≠ 0) [Module.Finite (IntGroupRing Γ) X] : Finite (Q Γ l X) := by
  have : Module.Finite ℤ (Q Γ l X) := Module.Finite.trans (IntGroupRing Γ) _
  exact Module.finite_of_fg_torsion _ fun x =>
    ⟨⟨(l : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hl)⟩, by
      simpa [Submonoid.smul_def] using Q_kill x⟩
omit [Fintype Γ] in
theorem pi_intGroupRing_nsmul_cancel {m : ℕ} (hl : l ≠ 0) {x y : Fin m → IntGroupRing Γ} (h : l • x = l • y) : x = y := by
  ext i g
  have := congrArg (fun z : Fin m → IntGroupRing Γ => (z i).coeff g) h
  simp only [Pi.smul_apply, MonoidAlgebra.coeff_smul, Finsupp.smul_apply] at this
  simpa [hl] using this
omit [Fintype Γ] in
theorem equivariantHomCard_modMultiples (hM : ∀ z : M, l • z = 0) (g : Γ) : eg g (Q Γ l X) M = eg g X M := by
  refine Nat.card_eq_of_bijective
    (fun f => ⟨f.1.comp (mq Γ l X).toAddMonoidHom, fun y => by simp [f.2]⟩) ⟨fun a b h => ?_, ?_⟩
  · ext y
    obtain ⟨y, rfl⟩ := mkModMultiples_surjective y
    exact DFunLike.congr_fun (congrArg Subtype.val h) y
  · rintro ⟨f, hf⟩
    obtain ⟨t, ht⟩ := descQ (Γ := Γ) hM f
    refine ⟨⟨t, fun y => ?_⟩, Subtype.ext (AddMonoidHom.ext ht)⟩
    obtain ⟨y, rfl⟩ := mkModMultiples_surjective y
    rw [← map_smul, ht, ht, hf]
omit [Fintype Γ] in
theorem card_Q (hM : ∀ z : M, l • z = 0) :
    Nat.card (Q Γ l X →ₗ[IntGroupRing Γ] M) = Nat.card (X →ₗ[IntGroupRing Γ] M) := by
  refine Nat.card_eq_of_bijective (fun f => f ∘ₗ mq Γ l X) ⟨fun a b h => ?_, fun f => ?_⟩
  · exact (LinearMap.cancel_right mkModMultiples_surjective).1 h
  · obtain ⟨t, ht⟩ := descQL hM f
    exact ⟨t, LinearMap.ext ht⟩
omit [Fintype Γ] in
theorem equivariantHomCard_prod (g : Γ) : eg g (X × Y) M = eg g X M * eg g Y M := by
  unfold eg
  rw [← Nat.card_prod]
  refine (Nat.card_eq_of_bijective
    (fun f => ⟨f.1.1.coprod f.2.1, fun y => by simp [f.1.2, f.2.2]⟩) ⟨fun a b h => ?_, ?_⟩).symm
  · have h := congrArg Subtype.val h
    ext y
    · simpa using DFunLike.congr_fun h (y, 0)
    · simpa using DFunLike.congr_fun h (0, y)
  · rintro ⟨f, hf⟩
    exact ⟨⟨⟨f.comp (.inl _ _), fun y => by simpa using hf (y, 0)⟩,
      ⟨f.comp (.inr _ _), fun y => by simpa using hf (0, y)⟩⟩, Subtype.ext (by simp)⟩
omit [Fintype Γ] in
theorem card_prodL : Nat.card (X × Y →ₗ[IntGroupRing Γ] M) =
    Nat.card (X →ₗ[IntGroupRing Γ] M) * Nat.card (Y →ₗ[IntGroupRing Γ] M) := by
  rw [← Nat.card_prod]; exact (Nat.card_congr (LinearMap.coprodEquiv ℕ).toEquiv).symm
end GroupRingTracePairing
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingTracePairing
variable {Γ : Type} [Group Γ] [Fintype Γ] {𝔅 Cb Kx : Type} [AddCommGroup 𝔅]
  [Module (IntGroupRing Γ) 𝔅] [AddCommGroup Cb] [Module (IntGroupRing Γ) Cb] [AddCommGroup Kx] [Module (IntGroupRing Γ) Kx]
structure Res (l : ℕ) (C : Submodule (IntGroupRing Γ) Cb) (d : Cb →ₗ[IntGroupRing Γ] 𝔅) {m n : ℕ} {A : Type}
    [AddCommGroup A] [Module (IntGroupRing Γ) A] (φ₀ : (Fin m → IntGroupRing Γ) →ₗ[IntGroupRing Γ] 𝔅) (c : A →ₗ[IntGroupRing Γ] C)
    (φ : A →ₗ[IntGroupRing Γ] (Fin m → IntGroupRing Γ)) (π : (Fin n → IntGroupRing Γ) →ₗ[IntGroupRing Γ] A) : Prop where
  sq : ∀ a, d (c a) = φ₀ (φ a)
  inj : ∀ a, c a = 0 → φ a = 0 → a = 0
  ex : ∀ (x : C) f, d x = φ₀ f → ∃ a, c a = x ∧ φ a = f
  onto : ∀ b, ∃ (x : C) (f : Fin m → IntGroupRing Γ), d x - φ₀ f = b
  existsEqAddSmul : ∀ a, ∃ p b, a = π p + l • b
  hig : HigmanCondition Γ (P1 l π)
  fin : Finite (P1 l π)
omit [Fintype Γ] in
theorem P1_kill {P₀ A : Type} [AddCommGroup P₀] [Module (IntGroupRing Γ) P₀] [AddCommGroup A]
    [Module (IntGroupRing Γ) A] {l : ℕ} {π : P₀ →ₗ[IntGroupRing Γ] A} (x : P1 l π) : l • x = 0 := by
  obtain ⟨⟨⟨p, a⟩, h⟩, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have h' : π p = l • a := by simpa [S1, sub_eq_zero] using h
  exact ⟨p, by simp [h']⟩
omit [Fintype Γ] in
theorem add_iso {h : ModuleCat.{0} (IntGroupRing Γ) → ℤ} (hh : Add h) {X Y : Type} [AddCommGroup X]
    [Module (IntGroupRing Γ) X] [AddCommGroup Y] [Module (IntGroupRing Γ) Y] [Module.Finite (IntGroupRing Γ) Y]
    (e : X ≃ₗ[IntGroupRing Γ] Y) : h (ModuleCat.of _ X) = h (ModuleCat.of _ Y) := by
  have := hh.1 (ModuleCat.of _ X) (ModuleCat.of _ Y) (ModuleCat.of _ PUnit) e.toLinearMap 0
    inferInstance e.injective (fun y => by simpa using e.surjective y)
    (fun y => ⟨0, Subsingleton.elim _ _⟩)
  rw [this, hh.2 (ModuleCat.of _ PUnit) inferInstance, add_zero]
theorem count (h2 : T.Cartan) {l m n : ℕ} (hl : l.Prime) {X M : Type} [AddCommGroup X]
    [Module (IntGroupRing Γ) X] [AddCommGroup M] [Module (IntGroupRing Γ) M] [Finite M] [Finite X]
    (hM : ∀ x : M, l • x = 0) (hX : ∀ x : X, l • x = 0) (hH : HigmanCondition Γ X)
    (h : ∀ g : Γ, ¬ l ∣ orderOf g →
      eg g (Fin m → IntGroupRing Γ) M * eg g X M = eg g (Fin n → IntGroupRing Γ) M * eg g (IntGroupRing Γ) M) :
    Nat.card (Q Γ l (Fin m → IntGroupRing Γ) →ₗ[IntGroupRing Γ] M) * Nat.card (X →ₗ[IntGroupRing Γ] M) =
      Nat.card (Q Γ l (Fin n → IntGroupRing Γ) →ₗ[IntGroupRing Γ] M) * Nat.card M := by
  have := fin_Q (Γ := Γ) (X := Fin m → IntGroupRing Γ) hl.ne_zero
  have := fin_Q (Γ := Γ) (X := Fin n → IntGroupRing Γ) hl.ne_zero
  have := fin_Q (Γ := Γ) (X := IntGroupRing Γ) hl.ne_zero
  have e := h2 l Γ (Q Γ l (Fin m → IntGroupRing Γ) × X) (Q Γ l (Fin n → IntGroupRing Γ) × Q Γ l (IntGroupRing Γ)) M hl
    (fun x => Prod.ext (Q_kill _) (hX _)) (fun x => Prod.ext (Q_kill _) (Q_kill _)) hM
    (higmanCondition_prod (higmanCondition_quotient_multiples (higmanCondition_fin_pi_intGroupRing m)) hH) (higmanCondition_prod (higmanCondition_quotient_multiples (higmanCondition_fin_pi_intGroupRing n)) (higmanCondition_quotient_multiples higmanCondition_regular_intGroupRing))
    fun g hg => by rw [equivariantHomCard_prod, equivariantHomCard_prod, equivariantHomCard_modMultiples hM, equivariantHomCard_modMultiples hM, equivariantHomCard_modMultiples hM, h g hg]
  rw [card_prodL, card_prodL, card_Q (X := IntGroupRing Γ) hM,
    Nat.card_congr (LinearMap.ringLmapEquivSelf (IntGroupRing Γ) ℕ M).toEquiv] at e
  exact e
theorem setup (h1 : T.NakayamaRimKernel) (h2 : T.Cartan) (h3 : T.Euler) {l : ℕ} {C : Submodule (IntGroupRing Γ) Cb}
    {d : Cb →ₗ[IntGroupRing Γ] 𝔅} {ι : Kx →ₗ[IntGroupRing Γ] Cb} (hT : Tate l Γ C d ι) (M : Type) [AddCommGroup M]
    [Module (IntGroupRing Γ) M] [Finite M] (hM : ∀ x : M, l • x = 0) :
    ∃ (m n : ℕ) (A : Type) (_ : AddCommGroup A) (_ : Module (IntGroupRing Γ) A)
      (φ₀ : (Fin m → IntGroupRing Γ) →ₗ[IntGroupRing Γ] 𝔅) (c : A →ₗ[IntGroupRing Γ] C) (φ : A →ₗ[IntGroupRing Γ] (Fin m → IntGroupRing Γ))
      (π : (Fin n → IntGroupRing Γ) →ₗ[IntGroupRing Γ] A), Res l C d φ₀ c φ π ∧
      Nat.card (Q Γ l (Fin m → IntGroupRing Γ) →ₗ[IntGroupRing Γ] M) * Nat.card (P1 l π →ₗ[IntGroupRing Γ] M) =
        Nat.card (Q Γ l (Fin n → IntGroupRing Γ) →ₗ[IntGroupRing Γ] M) * Nat.card M := by
  have := hT.fg
  have := hT.fgE
  have hl := hT.prime
  obtain ⟨m, σ, hσ⟩ := Module.Finite.exists_fin' (IntGroupRing Γ) (𝔅 ⧸ C.map d)
  obtain ⟨φ₀, hφ₀⟩ := lift (C.map d).mkQ σ fun z => Submodule.mkQ_surjective _ _
  let dd : (C × (Fin m → IntGroupRing Γ)) →ₗ[IntGroupRing Γ] 𝔅 := (d ∘ₗ C.subtype).coprod (-φ₀)
  have hdd : ∀ x, dd x = d x.1 - φ₀ x.2 := fun x => by simp [dd, sub_eq_add_neg]
  have sdd : Function.Surjective dd := fun b => by
    obtain ⟨f, hf⟩ := hσ ((C.map d).mkQ (-b))
    rw [← hφ₀, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hf
    obtain ⟨x, hx, e⟩ := hf
    exact ⟨(⟨x, hx⟩, f), by rw [hdd]; simp [e]⟩
  obtain ⟨P, nB, nC⟩ := hT.nb
  obtain ⟨A, _, _, c, φ, sq, inj, ex, pd⟩ : ∃ (A : Type) (_ : AddCommGroup A) (_ : Module (IntGroupRing Γ) A)
      (c : A →ₗ[IntGroupRing Γ] C) (φ : A →ₗ[IntGroupRing Γ] (Fin m → IntGroupRing Γ)), (∀ a, d (c a) = φ₀ (φ a)) ∧
      (∀ a b, c a = c b → φ a = φ b → a = b) ∧
      (∀ (x : C) f, d x = φ₀ f → ∃ a, c a = x ∧ φ a = f) ∧ ProjectiveDimensionLeOneAt Γ l A :=
    ⟨LinearMap.ker dd, inferInstance, inferInstance,
      LinearMap.fst _ _ _ ∘ₗ (LinearMap.ker dd).subtype,
      LinearMap.snd _ _ _ ∘ₗ (LinearMap.ker dd).subtype,
      fun a => sub_eq_zero.1 ((hdd _).symm.trans a.2), fun a b h h' => Subtype.ext (Prod.ext h h'),
      fun x f h => ⟨⟨(x, f), (hdd _).trans (sub_eq_zero.2 h)⟩, rfl, rfl⟩,
      h1 l Γ P _ _ dd hl sdd (tateCohomologyVanishes_prod nC (nb_of_higmanCondition _ (higmanCondition_fin_pi_intGroupRing m))) nB⟩
  obtain ⟨j, hj⟩ := fac (c.prod φ)
    (fun a b e => inj _ _ (congrArg Prod.fst e) (congrArg Prod.snd e))
    (((ι ∘ₗ (C.comap ι).subtype).codRestrict C fun e => e.2).prod 0) fun e => by
      obtain ⟨a, h, h'⟩ := ex ⟨ι e, e.2⟩ 0 ((hT.ker e).trans (map_zero _).symm)
      exact ⟨a, Prod.ext h h'⟩
  have cj : ∀ e, (c (j e) : Cb) = ι e := fun e => congrArg (fun x => (x.1 : Cb)) (hj e)
  have φj : ∀ e, φ (j e) = 0 := fun e => congrArg Prod.snd (hj e)
  have dv : ∀ a, φ a = 0 → ∃ e a', φ a' = 0 ∧ a = j e + l • a' := fun a ha => by
    obtain ⟨k, c', hc', h0, e⟩ := hT.divE (c a) (c a).2 (by rw [sq, ha, map_zero])
    obtain ⟨a', h1, h2⟩ := ex ⟨c', hc'⟩ 0 (by simpa using h0)
    refine ⟨⟨k, ?_⟩, a', h2, inj _ _ (Subtype.ext ?_) (by simp [ha, h2, φj])⟩
    · have : ι k = c a - l • c' := by rw [e]; abel
      rw [Submodule.mem_comap, this]
      exact sub_mem (c a).2 (nsmul_mem hc' _)
    · refine e.trans ?_
      rw [map_add, map_nsmul, h1, Submodule.coe_add, cj]; rfl
  have : IsNoetherian (IntGroupRing Γ) (Fin m → IntGroupRing Γ) := isNoetherian_of_tower ℤ inferInstance
  obtain ⟨n₁, σ₁, hσ₁⟩ := Module.Finite.exists_fin' (IntGroupRing Γ) (LinearMap.range φ)
  obtain ⟨τ, hτ⟩ := lift (X := A) φ ((LinearMap.range φ).subtype ∘ₗ σ₁) fun z => (σ₁ z).2
  obtain ⟨n, ρ, hρ⟩ := Module.Finite.exists_fin' (IntGroupRing Γ) ((Fin n₁ → IntGroupRing Γ) × C.comap ι)
  let π := τ.coprod j ∘ₗ ρ
  have modl : ∀ a, ∃ p b, a = π p + l • b := fun a => by
    obtain ⟨z, hz⟩ := hσ₁ ⟨φ a, a, rfl⟩
    obtain ⟨e, a', -, h⟩ := dv (a - τ z) (by rw [map_sub, hτ]; simp [hz])
    obtain ⟨p, hp⟩ := hρ (z, e)
    exact ⟨p, a', by simp only [π, LinearMap.comp_apply, hp, LinearMap.coprod_apply]
                     rw [add_assoc, ← h]; abel⟩
  have hig := pd n π modl
  obtain ⟨fin, eu⟩ := h3 l Γ A (C.comap ι) M m n φ j π hl hM hT.fgE
    (fun a b h => Subtype.ext (hT.inj (by rw [← cj, ← cj, h]))) φj dv
    (fun a e h => by
      have h0 : φ a = 0 := pi_intGroupRing_nsmul_cancel hl.ne_zero (by rw [← map_nsmul, h, φj, smul_zero])
      obtain ⟨k, hk⟩ := hT.tf (c a) e (by rw [sq, h0, map_zero]) (by rw [← cj, ← h, map_nsmul]; rfl)
      exact ⟨⟨k, by rw [Submodule.mem_comap, hk]; exact (c a).2⟩,
        inj _ _ (Subtype.ext ((cj _).trans hk)) (by rw [φj, h0])⟩) modl
    (fun h hh => by
      rw [← hT.euler h hh]
      refine add_iso hh ((Submodule.quotEquivOfEq _ _ ?_).trans (σ.quotKerEquivOfSurjective hσ))
      ext f
      rw [LinearMap.mem_ker, ← hφ₀, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      constructor
      · rintro ⟨a, rfl⟩; exact ⟨c a, (c a).2, sq a⟩
      · rintro ⟨x, hx, e⟩
        obtain ⟨a, -, h⟩ := ex ⟨x, hx⟩ f e
        exact ⟨a, h⟩)
  exact ⟨m, n, A, inferInstance, inferInstance, φ₀, c, φ, π,
    ⟨sq, fun a h h' => inj _ _ (by simp [h]) (by simp [h']), ex, fun b => by
      obtain ⟨x, hx⟩ := sdd b
      exact ⟨x.1, x.2, (hdd x).symm.trans hx⟩, modl, hig, fin⟩,
    count h2 hl hM P1_kill hig eu⟩
end GroupRingTracePairing
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingTracePairing
variable {Γ : Type} [Group Γ]
section
variable {P₀ A : Type} [AddCommGroup P₀] [Module (IntGroupRing Γ) P₀] [AddCommGroup A] [Module (IntGroupRing Γ) A]
  {l : ℕ} {π : P₀ →ₗ[IntGroupRing Γ] A}
theorem mem_S1 {x : P₀ × A} : x ∈ S1 l π ↔ π x.1 = l • x.2 := by simp [S1, sub_eq_zero]
abbrev m1 (l : ℕ) (π : P₀ →ₗ[IntGroupRing Γ] A) : S1 l π →ₗ[IntGroupRing Γ] P1 l π := Submodule.mkQ _
theorem m1_surj : Function.Surjective (m1 l π) := Submodule.mkQ_surjective _
theorem m1_zero {x : S1 l π} : m1 l π x = 0 ↔ ∃ p, l • p = x.1.1 ∧ π p = x.1.2 := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  simp [Prod.ext_iff]
def q1 (l : ℕ) (π : P₀ →ₗ[IntGroupRing Γ] A) : P1 l π →ₗ[IntGroupRing Γ] Q Γ l P₀ :=
  Submodule.liftQ _ (mq Γ l P₀ ∘ₗ LinearMap.fst _ _ _ ∘ₗ (S1 l π).subtype) fun x hx => by
    obtain ⟨p, hp⟩ := hx
    exact mkModMultiples_eq_zero_iff.2 ⟨p, congrArg Prod.fst hp⟩
def qm (l : ℕ) (f : P₀ →ₗ[IntGroupRing Γ] A) : Q Γ l P₀ →ₗ[IntGroupRing Γ] Q Γ l A :=
  Submodule.liftQ _ (mq Γ l A ∘ₗ f) fun x hx => by
    obtain ⟨p, rfl⟩ := hx
    exact mkModMultiples_eq_zero_iff.2 ⟨f p, by simp⟩
theorem quotientMapModMultiples_mk (f : P₀ →ₗ[IntGroupRing Γ] A) (x : P₀) : qm l f (mq Γ l P₀ x) = mq Γ l A (f x) := rfl
end
def post (M : Type) [AddCommGroup M] [Module (IntGroupRing Γ) M] {X Y : Type} [AddCommGroup X]
    [Module (IntGroupRing Γ) X] [AddCommGroup Y] [Module (IntGroupRing Γ) Y] (a : X →ₗ[IntGroupRing Γ] Y) :
    (M →ₗ[IntGroupRing Γ] X) →+ (M →ₗ[IntGroupRing Γ] Y) :=
  AddMonoidHom.mk' (fun z => a ∘ₗ z) fun _ _ => LinearMap.comp_add _ _ _
variable [Fintype Γ] {𝔅 Cb Kx : Type} [AddCommGroup 𝔅]
  [Module (IntGroupRing Γ) 𝔅] [AddCommGroup Cb] [Module (IntGroupRing Γ) Cb] [AddCommGroup Kx] [Module (IntGroupRing Γ) Kx]
  {l : ℕ} {C : Submodule (IntGroupRing Γ) Cb} {d : Cb →ₗ[IntGroupRing Γ] 𝔅} {ι : Kx →ₗ[IntGroupRing Γ] Cb} {m n : ℕ} {A : Type}
  [AddCommGroup A] [Module (IntGroupRing Γ) A] {φ₀ : (Fin m → IntGroupRing Γ) →ₗ[IntGroupRing Γ] 𝔅} {c : A →ₗ[IntGroupRing Γ] C}
  {φ : A →ₗ[IntGroupRing Γ] (Fin m → IntGroupRing Γ)} {π : (Fin n → IntGroupRing Γ) →ₗ[IntGroupRing Γ] A}
  {M : Type} [AddCommGroup M] [Module (IntGroupRing Γ) M]
theorem Res.ext (h : Res l C d φ₀ c φ π) {a b : A} (h1 : (c a : Cb) = c b) (h2 : φ a = φ b) :
    a = b := sub_eq_zero.1 (h.inj _ (by rw [map_sub, sub_eq_zero]; exact Subtype.ext h1)
      (by rw [map_sub, h2, sub_self]))
theorem Res.exists_linearMap_lift_pullback (h : Res l C d φ₀ c φ π) {Z : Type} [AddCommGroup Z] [Module (IntGroupRing Γ) Z]
    (u : Z →ₗ[IntGroupRing Γ] Cb) (v : Z →ₗ[IntGroupRing Γ] (Fin m → IntGroupRing Γ)) (hu : ∀ z, u z ∈ C)
    (e : ∀ z, d (u z) = φ₀ (v z)) : ∃ w : Z →ₗ[IntGroupRing Γ] A, ∀ z, (c (w z) : Cb) = u z ∧ φ (w z) = v z := by
  obtain ⟨w, hw⟩ := fac ((C.subtype ∘ₗ c).prod φ)
    (fun a b e => h.ext (congrArg Prod.fst e) (congrArg Prod.snd e)) (u.prod v) fun z => by
      obtain ⟨a, h1, h2⟩ := h.ex ⟨u z, hu z⟩ (v z) (e z)
      exact ⟨a, Prod.ext (congrArg Subtype.val h1) h2⟩
  exact ⟨w, fun z => ⟨congrArg Prod.fst (hw z), congrArg Prod.snd (hw z)⟩⟩
theorem card_ker_postcomp_eq (hT : Tate l Γ C d ι) (h : Res l C d φ₀ c φ π) (hM : ∀ x : M, l • x = 0) :
    Nat.card (post M (q1 l π)).ker = Nat.card (M →ₗ[IntGroupRing Γ] Kx) ∧
      (Finite M → Finite (M →ₗ[IntGroupRing Γ] Kx)) := by
  have hl := hT.prime.ne_zero
  let K := LinearMap.ker (l • (LinearMap.id : Kx →ₗ[IntGroupRing Γ] Kx))
  have hK : ∀ k : K, l • (k : Kx) = 0 := fun k => k.2
  obtain ⟨w, hw⟩ := h.exists_linearMap_lift_pullback (ι ∘ₗ K.subtype) 0
    (fun k => hT.tfC _ (by simp [← map_nsmul, hK])) (fun k => by simp [hT.ker])
  let e : K →ₗ[IntGroupRing Γ] P1 l π := m1 l π ∘ₗ LinearMap.codRestrict (S1 l π)
    ((0 : K →ₗ[IntGroupRing Γ] _).prod w) fun k => mem_S1.2 (by
      have : l • k = 0 := Subtype.ext (hK k)
      simp [← map_nsmul, this])
  have ei : Function.Injective e := (injective_iff_map_eq_zero e).2 fun k hk => by
    obtain ⟨p, h1, h2⟩ := m1_zero.1 hk
    obtain rfl : p = 0 := pi_intGroupRing_nsmul_cancel hl (h1.trans (smul_zero _).symm)
    have h3 : w k = 0 := h2.symm.trans (map_zero _)
    have := (hw k).1
    rw [h3] at this
    exact Subtype.ext (hT.inj (by simpa using this.symm))
  have es : ∀ x, q1 l π x = 0 → ∃ k, e k = x := fun x hx => by
    obtain ⟨x, rfl⟩ := m1_surj x
    obtain ⟨p, hp⟩ : ∃ p, l • p = x.1.1 := mkModMultiples_eq_zero_iff.1 hx
    have h0 : l • (x.1.2 - π p) = 0 := by rw [smul_sub, ← mem_S1.1 x.2, ← hp, map_nsmul, sub_self]
    have h1 : φ (x.1.2 - π p) = 0 := pi_intGroupRing_nsmul_cancel hl (by rw [← map_nsmul, h0, map_zero, smul_zero])
    have h2 : l • (c (x.1.2 - π p) : Cb) = ι 0 := by
      rw [map_zero, ← Submodule.coe_smul_of_tower, ← map_nsmul, h0, map_zero]; rfl
    obtain ⟨k, hk⟩ := hT.tf _ 0 (by rw [h.sq, h1, map_zero]) h2
    have h3 : k ∈ K := hT.inj (by simpa [hk] using h2)
    refine ⟨⟨k, h3⟩, ?_⟩
    symm; rw [← sub_eq_zero]
    refine (map_sub _ _ _).symm.trans (m1_zero.2 ⟨p, by simpa using hp, ?_⟩)
    have : w ⟨k, h3⟩ = x.1.2 - π p := h.ext ((hw _).1.trans hk) ((hw _).2.trans h1.symm)
    simp [this]
  let F : (M →ₗ[IntGroupRing Γ] Kx) → (post M (q1 l π)).ker := fun x =>
    ⟨e ∘ₗ x.codRestrict K fun y => by simp [K, ← map_nsmul, hM],
      LinearMap.ext fun y => mkModMultiples_eq_zero_iff.2 ⟨0, smul_zero _⟩⟩
  have Fi : Function.Injective F := fun a b hab => LinearMap.ext fun y =>
    congrArg Subtype.val (ei (LinearMap.congr_fun (congrArg Subtype.val hab) y))
  refine ⟨(Nat.card_eq_of_bijective F ⟨Fi, fun z => ?_⟩).symm, fun _ => ?_⟩
  · obtain ⟨t, ht⟩ := fac e ei z.1 fun y => es _ (LinearMap.congr_fun z.2 y)
    exact ⟨K.subtype ∘ₗ t, Subtype.ext (LinearMap.ext ht)⟩
  · have := h.fin
    have : Finite (M →ₗ[IntGroupRing Γ] P1 l π) := finite_linearMap_intGroupRing
    exact Finite.of_injective F Fi
end GroupRingTracePairing
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingTracePairing
variable {Γ : Type} [Group Γ] [Fintype Γ] {𝔅 Cb Kx : Type} [AddCommGroup 𝔅]
  [Module (IntGroupRing Γ) 𝔅] [AddCommGroup Cb] [Module (IntGroupRing Γ) Cb] [AddCommGroup Kx] [Module (IntGroupRing Γ) Kx]
  {l : ℕ} {C : Submodule (IntGroupRing Γ) Cb} {d : Cb →ₗ[IntGroupRing Γ] 𝔅} {ι : Kx →ₗ[IntGroupRing Γ] Cb} {m n : ℕ} {A : Type}
  [AddCommGroup A] [Module (IntGroupRing Γ) A] {φ₀ : (Fin m → IntGroupRing Γ) →ₗ[IntGroupRing Γ] 𝔅} {c : A →ₗ[IntGroupRing Γ] C}
  {φ : A →ₗ[IntGroupRing Γ] (Fin m → IntGroupRing Γ)} {π : (Fin n → IntGroupRing Γ) →ₗ[IntGroupRing Γ] A}
  {M G : Type} [AddCommGroup M] [Module (IntGroupRing Γ) M] [AddCommGroup G] [Module (IntGroupRing Γ) G]
  {H Ω : Type} [Group H] [AddCommGroup Ω] [DistribMulAction H Ω] {p : H →* Γ} {κ : Kx →+ Ω}
  {ε : G →ₗ[IntGroupRing Γ] M}
def Rel (d : Cb →ₗ[IntGroupRing Γ] 𝔅) (ι : Kx →ₗ[IntGroupRing Γ] Cb) (φ₀ : (Fin m → IntGroupRing Γ) →ₗ[IntGroupRing Γ] 𝔅)
    (c : A →ₗ[IntGroupRing Γ] C) (φ : A →ₗ[IntGroupRing Γ] (Fin m → IntGroupRing Γ)) (π : (Fin n → IntGroupRing Γ) →ₗ[IntGroupRing Γ] A)
    (p : H →* Γ) (κ : Kx →+ Ω) (ε : G →ₗ[IntGroupRing Γ] M) (z : M →ₗ[IntGroupRing Γ] Q Γ l (Fin n → IntGroupRing Γ))
    (Φ : H → M →+ Ω) : Prop :=
  ∃ (zt : G →ₗ[IntGroupRing Γ] (Fin n → IntGroupRing Γ)) (f : G →ₗ[IntGroupRing Γ] (Fin m → IntGroupRing Γ)) (y : G →ₗ[IntGroupRing Γ] Cb)
    (lam : G →+ Ω), (∀ g, mq Γ l _ (zt g) = z (ε g)) ∧ (∀ g, l • f g = φ (π (zt g))) ∧
    (∀ g, d (y g) = φ₀ (f g)) ∧
    (∀ g, ε g = 0 → ∃ p₁ b, zt g = l • p₁ ∧ ι b = c (π p₁) - y g ∧ lam g = κ b) ∧
    ∀ h g, Φ h (ε g) = h • lam (o (p h)⁻¹ • g) - lam g
def cob (M Ω : Type) [AddCommGroup M] [Module (IntGroupRing Γ) M] [AddCommGroup Ω] [DistribMulAction H Ω]
    (p : H →* Γ) : (M →+ Ω) →+ (H → M →+ Ω) :=
  AddMonoidHom.mk' (fun μ h => AddMonoidHom.mk' (fun x => h • μ (o (p h)⁻¹ • x) - μ x)
    fun a b => by simp only [smul_add, map_add]; abel) fun a b => by
      ext h x; simp only [AddMonoidHom.mk'_apply, Pi.add_apply, AddMonoidHom.add_apply, smul_add]
      abel
omit [Fintype Γ] in
theorem cob_apply (μ : M →+ Ω) (h : H) (x : M) :
    cob M Ω p μ h x = h • μ (o (p h)⁻¹ • x) - μ x := rfl
variable {z z' : M →ₗ[IntGroupRing Γ] Q Γ l (Fin n → IntGroupRing Γ)} {Φ Φ' : H → M →+ Ω}
omit [Fintype Γ] in
theorem Rel.sub (h : Rel d ι φ₀ c φ π p κ ε z Φ) (h' : Rel d ι φ₀ c φ π p κ ε z' Φ') :
    Rel d ι φ₀ c φ π p κ ε (z - z') (Φ - Φ') := by
  obtain ⟨zt, f, y, lam, a1, a2, a3, a4, a5⟩ := h
  obtain ⟨zt', f', y', lam', b1, b2, b3, b4, b5⟩ := h'
  refine ⟨zt - zt', f - f', y - y', lam - lam', fun g => by
    simp only [LinearMap.sub_apply, map_sub, a1, b1], fun g => by simp [smul_sub, a2, b2],
    fun g => by simp [a3, b3], fun g hg => ?_, fun h g => ?_⟩
  · obtain ⟨q, b, e1, e2, e3⟩ := a4 g hg
    obtain ⟨q', b', e1', e2', e3'⟩ := b4 g hg
    exact ⟨q - q', b - b', by simp [e1, e1', smul_sub, -nsmul_eq_mul],
      by simp [e2, e2']; abel, by simp [e3, e3']⟩
  · simp only [Pi.sub_apply, AddMonoidHom.sub_apply, a5, b5, smul_sub]; abel
omit [Fintype Γ] in
theorem Rel.cob (h : Rel d ι φ₀ c φ π p κ ε z Φ) (μ : M →+ Ω) :
    Rel d ι φ₀ c φ π p κ ε z (Φ + cob M Ω p μ) := by
  obtain ⟨zt, f, y, lam, a1, a2, a3, a4, a5⟩ := h
  refine ⟨zt, f, y, lam + μ.comp ε.toAddMonoidHom, a1, a2, a3, fun g hg => ?_, fun h g => ?_⟩
  · obtain ⟨q, b, e1, e2, e3⟩ := a4 g hg
    exact ⟨q, b, e1, e2, by simp [e3, hg]⟩
  · simp [a5, cob_apply]; abel
omit [Fintype Γ] in
theorem Rel.mem (h : Rel d ι φ₀ c φ π p κ ε z Φ) (hl : l ≠ 0) (hM : ∀ x : M, l • x = 0)
    (hε : Function.Surjective ε) :
    (∀ g h m, Φ (g * h) m = Φ g m + g • Φ h (o (p g)⁻¹ • m)) ∧ (∀ g m, l • Φ g m = 0) ∧
      ∀ x, ∃ (α : Ω) (a : Kx) (q : Fin n → IntGroupRing Γ) (y : Cb), l • α = κ a ∧ ι a = c (π q) - l • y ∧
        (∀ g, p g = 1 → Φ g x = g • α - α) ∧ mq Γ l _ q = z x := by
  obtain ⟨zt, f, y, lam, a1, a2, a3, a4, a5⟩ := h
  refine ⟨fun g h x => ?_, fun g x => by rw [← map_nsmul, hM, map_zero], fun x => ?_⟩
  · obtain ⟨x, rfl⟩ := hε x
    rw [← ε.map_smul, a5, a5, a5, oo, smul_sub, mul_smul g h, map_mul p, mul_inv_rev]; abel
  · obtain ⟨x, rfl⟩ := hε x
    obtain ⟨q, b, e1, e2, e3⟩ := a4 (l • x) (by rw [map_nsmul, hM])
    rw [map_nsmul] at e1 e2 e3
    obtain rfl := pi_intGroupRing_nsmul_cancel hl e1
    exact ⟨lam x, b, _, y x, e3, e2, fun g hg => by rw [a5, hg, inv_one, o1], a1 x⟩
omit [Fintype Γ] in
theorem exists_linear_of_equivariant (hp : Function.Surjective p) (hκ : Function.Injective κ)
    (hκe : ∀ g a, κ (o (p g) • a) = g • κ a)
    (hfix : ∀ ω : Ω, (∀ g, p g = 1 → g • ω = ω) → ω ∈ κ.range) (lam : G →+ Ω)
    (h : ∀ h g, h • lam (o (p h)⁻¹ • g) = lam g) : ∃ b : G →ₗ[IntGroupRing Γ] Kx, ∀ g, κ (b g) = lam g := by
  obtain ⟨b, hb⟩ := fac κ.toIntLinearMap hκ lam.toIntLinearMap fun g =>
    hfix _ fun k hk => by have := h k g; rwa [hk, inv_one, o1] at this
  have hb' : ∀ g, κ (b g) = lam g := hb
  refine ⟨mkLin b.toAddMonoidHom fun γ x => hκ ?_, hb'⟩
  obtain ⟨k, rfl⟩ := hp γ
  rw [hκe, LinearMap.toAddMonoidHom_coe, hb', hb', ← h k, io]
theorem Rel.zero (hT : Tate l Γ C d ι) (hR : Res l C d φ₀ c φ π) (hM : ∀ x : M, l • x = 0)
    (hε : Function.Surjective ε) (hp : Function.Surjective p) (hκ : Function.Injective κ)
    (hκe : ∀ g a, κ (o (p g) • a) = g • κ a)
    (hfix : ∀ ω : Ω, (∀ g, p g = 1 → g • ω = ω) → ω ∈ κ.range)
    (h : Rel d ι φ₀ c φ π p κ ε z 0) : z ∈ (post M (q1 l π)).range := by
  have hl := hT.prime.ne_zero
  obtain ⟨zt, f, y, lam, a1, a2, a3, a4, a5⟩ := h
  obtain ⟨b, hb⟩ := exists_linear_of_equivariant hp hκ hκe hfix lam fun h g => sub_eq_zero.1 (a5 h g).symm
  have k1 : ∀ g, ε g = 0 → ∃ q, zt g = l • q ∧ y g + ι (b g) = c (π q) := fun g hg => by
    obtain ⟨q, b', e1, e2, e3⟩ := a4 g hg
    exact ⟨q, e1, by rw [hκ ((hb g).trans e3), e2]; abel⟩
  have k2 : ∀ g, l • (y g + ι (b g)) = c (π (zt g)) := fun g => by
    obtain ⟨q, e1, e2⟩ := k1 (l • g) (by rw [map_nsmul, hM])
    rw [map_nsmul] at e1
    rw [pi_intGroupRing_nsmul_cancel hl e1, ← e2]; simp
  obtain ⟨w, hw⟩ := hR.exists_linearMap_lift_pullback (y + ι ∘ₗ b) f
    (fun g => hT.tfC _ ((k2 g).symm ▸ (c _).2)) fun g => by simp [hT.ker, a3]
  obtain ⟨t, ht⟩ := desc ε hε (m1 l π ∘ₗ (zt.prod w).codRestrict (S1 l π) fun g => mem_S1.2
    (hR.ext ((k2 g).symm.trans (by simp [hw])) (by simp [hw, ← a2]))) fun g hg => by
      obtain ⟨q, e1, e2⟩ := k1 g hg
      refine m1_zero.2 ⟨q, e1.symm, hR.ext (e2.symm.trans (hw g).1.symm) ?_⟩
      exact (pi_intGroupRing_nsmul_cancel hl (by rw [a2, e1, map_nsmul, map_nsmul])).trans (hw g).2.symm
  refine ⟨t, LinearMap.ext fun x => ?_⟩
  obtain ⟨x, rfl⟩ := hε x
  exact (congrArg (q1 l π) (ht x)).trans (a1 x)
theorem rel_ex [Module.Projective (IntGroupRing Γ) G] (hT : Tate l Γ C d ι) (hR : Res l C d φ₀ c φ π)
    (hM : ∀ x : M, l • x = 0) (hε : Function.Surjective ε)
    (hκe : ∀ g a, κ (o (p g) • a) = g • κ a) (hdiv : ∀ a, ∃ ω : Ω, l • ω = κ a)
    (hz : ∀ x, qm l (φ ∘ₗ π) (z x) = 0) : ∃ Φ, Rel d ι φ₀ c φ π p κ ε z Φ := by
  have hl := hT.prime.ne_zero
  have := Fact.mk hT.prime
  obtain ⟨zt, a1⟩ := lift (mq Γ l _) (z ∘ₗ ε) fun g => mkModMultiples_surjective _
  obtain ⟨f, a2⟩ := lift (l • LinearMap.id) (φ ∘ₗ π ∘ₗ zt) fun g =>
    mkModMultiples_eq_zero_iff.1 ((quotientMapModMultiples_mk (φ ∘ₗ π) (zt g)).symm.trans (by rw [a1]; exact hz _))
  replace a2 : ∀ g, l • f g = φ (π (zt g)) := a2
  obtain ⟨y₀, b1⟩ := lift d (φ₀ ∘ₗ f) fun g => hT.tfB _ ⟨c (π (zt g)), by
    rw [hR.sq, ← a2, map_nsmul]; rfl⟩
  replace b1 : ∀ g, d (y₀ g) = φ₀ (f g) := b1
  obtain ⟨s, hs⟩ := lift (ι.coprod (l • (LinearMap.ker d).subtype))
    (C.subtype ∘ₗ c ∘ₗ π ∘ₗ zt - l • y₀) fun g => by
      obtain ⟨a, c', h1, h2⟩ := hT.div (c (π (zt g)) - l • y₀ g) (by
        rw [map_sub, map_nsmul, b1, hR.sq, ← a2, map_nsmul, sub_self])
      exact ⟨(a, ⟨c', h1⟩), h2.symm⟩
  replace hs : ∀ g, ι (s g).1 + l • ((s g).2 : Cb) = c (π (zt g)) - l • y₀ g := hs
  let y := y₀ + (LinearMap.ker d).subtype ∘ₗ LinearMap.snd _ _ _ ∘ₗ s
  have hy : ∀ g, y g = y₀ g + (s g).2 := fun g => rfl
  have a3 : ∀ g, d (y g) = φ₀ (f g) := fun g => by rw [hy, map_add, b1, (s g).2.2, add_zero]
  obtain ⟨q, hq⟩ := fac (l • LinearMap.id) (fun a b e => pi_intGroupRing_nsmul_cancel hl e)
    (zt ∘ₗ (LinearMap.ker ε).subtype) fun g => mkModMultiples_eq_zero_iff.1 ((a1 _).trans (by
      have : ε g = 0 := g.2
      simp [this]))
  replace hq : ∀ g, l • q g = zt g := hq
  obtain ⟨b, hb⟩ := fac ι hT.inj (C.subtype ∘ₗ c ∘ₗ π ∘ₗ q - y ∘ₗ (LinearMap.ker ε).subtype)
    fun g => by
      refine hT.tf (c (π (q g)) - y g) (s g).1 ?_ ?_
      · rw [map_sub, a3, hR.sq, sub_eq_zero]
        exact congrArg _ (pi_intGroupRing_nsmul_cancel hl (by rw [a2, ← hq, map_nsmul, map_nsmul]))
      · rw [eq_sub_of_add_eq (hs g), ← hq, hy]; simp [smul_sub, sub_sub, -nsmul_eq_mul]
  replace hb : ∀ g, ι (b g) = c (π (q g)) - y g := hb
  obtain ⟨lam, hlam⟩ := extA hM ε.toAddMonoidHom hε (κ.comp (AddMonoidHom.mk'
    (fun g => b ⟨g.1, g.2⟩) fun x y => (map_add b _ _))) fun g => hdiv _
  replace hlam : ∀ g : LinearMap.ker ε, lam g = κ (b g) := fun g => hlam ⟨g.1, g.2⟩
  choose Φ hΦ using fun h : H => exists_addMonoidHom_lift_of_surjective ε.toAddMonoidHom hε (cob G Ω p lam h) fun g hg => by
    have e1 := hlam ⟨g, hg⟩
    have e2 := hlam (o (p h)⁻¹ • ⟨g, hg⟩)
    rw [map_smul] at e2
    rw [cob_apply, sub_eq_zero]
    exact (congrArg (h • ·) e2).trans (by rw [← hκe, oi, e1])
  exact ⟨Φ, zt, f, y, lam, a1, a2, a3,
    fun g hg => ⟨q ⟨g, hg⟩, b ⟨g, hg⟩, (hq ⟨g, hg⟩).symm, hb _, hlam ⟨g, hg⟩⟩, hΦ⟩
end GroupRingTracePairing
end GaloisCohomology
end GaloisLiftingCohomology
end
end
end ComplementsTheory
