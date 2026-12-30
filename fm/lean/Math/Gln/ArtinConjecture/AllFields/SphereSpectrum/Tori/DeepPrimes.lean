import Gln.ArtinConjecture.AllFields.Monodromy.FiniteGeneration
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
noncomputable section
open scoped Classical
namespace ArtinAllFields.SphereSpectrum.DeepPrimeTori
open ArtinSoluble Fld Function Multiplicative
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E}

theorem exists_val {G : Type} [Group G] [TopologicalSpace G] {N : Subgroup G} (c : IsCompact (N : Set G)) (χ : G →ₜ* Multiplicative ℤ_[p]) {x} (m : x ∈ N)
    (u : IsUnit (χ x).toAdd) (a : ℤ_[p]) : ∃ y ∈ N, (χ y).toAdd = a := by
  obtain ⟨a, rfl⟩ := u.dvd (a := a)
  exact PadicInt.denseRange_natCast.induction_on (p := fun a => (χ x).toAdd * a ∈ (toAdd ∘ χ) '' N) a
    ((c.image (continuous_toAdd.comp χ.continuous)).isClosed.preimage (continuous_const_mul _)) fun n => ⟨x ^ n, pow_mem m n, by simp [mul_comm]⟩

theorem closure_dual {G ι : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [Fintype ι] {M : Subgroup G} (c : IsClosed (M : Set G)) {u : ι → G}
    (χ : ι → G →ₜ* Multiplicative ℤ_[p]) (d : ∀ i, χ i (u i) = ofAdd 1 ∧ ∀ j ≠ i, χ i (u j) = 1) (m : ∀ i, u i ∈ M) (inj : ∀ t ∈ M, (∀ i, χ i t = 1) → t = 1) :
    (Subgroup.closure (Set.range u)).topologicalClosure = M := by
  have le := Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le M).2 (Set.range_subset_iff.2 m)) c
  refine le.antisymm fun t h => ?_
  choose y a b using fun i => exists_val (N := (Subgroup.closure (Set.range u)).topologicalClosure ⊓ ⨅ j : {j // i ≠ j}, (χ j.1).toMonoidHom.ker)
    (by rw [Subgroup.coe_inf, Subgroup.coe_iInf]; exact (isClosed_closure.inter (isClosed_iInter fun j : {j // i ≠ j} => isClosed_singleton.preimage (χ j).continuous)).isCompact)
    (χ i) (x := u i) (Subgroup.mem_inf.2 ⟨subset_closure (Subgroup.subset_closure ⟨i, rfl⟩), Subgroup.mem_iInf.2 fun j => (d j).2 i j.2⟩) (by simp [(d i).1]) (χ i t).toAdd
  have k := Subgroup.prod_mem _ (t := .univ) fun i _ => (Subgroup.mem_inf.1 (a i)).1
  rwa [← div_eq_one.1 (inj _ (div_mem (le k) h) fun i => ?_)]
  rw [map_div, map_prod, div_eq_one]
  exact (Fintype.prod_eq_single (f := fun j => χ i (y j)) i fun j n => Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 (a j)).2 ⟨i, n⟩).trans (b i)

theorem deep_equiv {v : F.Prime} (d : v.place.IsDeep F.G) : Nonempty (v.H ≃* Multiplicative (ℤ_[p] × ℤ_[p])) := by
  obtain ⟨τ, a⟩ := Cheb.exists_isTau F.K v.place
  obtain ⟨φ, b⟩ := Place.exists_isFrob F.K v.place
  obtain ⟨f, fa, fb, inj⟩ := Cheb.exists_coords (K := F.K) (q := { w := v.place, τ, φ }) ⟨⟨d.1, a, b⟩, d⟩
  let q : ↥(v.place.D ⊓ F.G) →ₜ* v.H := toCl _ _
  obtain ⟨g, e⟩ : ∃ g : v.H →ₜ* Multiplicative (ℤ_[p] × ℤ_[p]), ∀ x, g (q x) = f x := by
    have : IsFiniteZpModule p (Multiplicative (ℤ_[p] × ℤ_[p])) := inferInstanceAs (IsFiniteZpModule p (Multiplicative ℤ_[p] × Multiplicative ℤ_[p]))
    obtain ⟨g, e⟩ := Cl.exists_lift (S := .univ) (fun _ n => (not_forall.1 (mt IsFiniteZpModule.eq_one n)).imp fun U h => ⟨h, IsFiniteZpModule.exists_pow_mem U⟩) f (by simp)
    exact ⟨g, fun x => by first | exact e x | exact (congrArg g (cl_coe x).symm).trans (e x) | exact DFunLike.congr_fun e x⟩
  have sj : Surjective q := toCl_surjective _ _
  refine ⟨.ofBijective g ⟨(injective_iff_map_eq_one g).2 (sj.forall.2 fun x h => IsFiniteZpModule.eq_one fun U => ?_), fun y => ?_⟩⟩
  · obtain ⟨O, o, k⟩ := isOpen_induced_iff.1 (U.isOpen.preimage (map_continuous q))
    obtain ⟨M, l⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o ((Set.ext_iff.1 k 1).2 (by simp))
    obtain ⟨n, c, m⟩ := inj x (e x ▸ h) M.toOpenSubgroup
    have : q (x ^ n) ∈ U.toSubgroup := (Set.ext_iff.1 k (x ^ n)).1 (l m)
    rw [map_pow, ← QuotientGroup.eq_one_iff] at this
    exact (QuotientGroup.eq_one_iff _).1 (((IsFiniteZpModule.isPGroup U).powEquiv' c).injective (this.trans (one_pow n).symm))
  refine (PadicInt.denseRange_natCast.prodMap PadicInt.denseRange_natCast).induction_on (p := fun y => ofAdd y ∈ Set.range g) y.toAdd
    (isCompact_range g.continuous).isClosed fun n => ⟨q ⟨τ, v.place.I_le_D a.1.1, a.1.2⟩ ^ n.1 * q ⟨φ, b.mem_D, b.mem⟩ ^ n.2, ?_⟩
  rw [map_mul, map_pow, map_pow, e, e, fa _ rfl, fb _ rfl]
  exact toAdd.injective (by simp [Prod.map])

theorem deep_basis {v : F.Prime} (d : v.place.IsDeep F.G) (θ : v.H →ₜ* Multiplicative ℤ_[p]) (h : ∃ ρ, θ ρ = ofAdd 1) :
    ∃ (b : Bool → v.H) (χ : Bool → v.H →ₜ* Multiplicative ℤ_[p]), χ true = θ ∧ (∀ i j, χ i (b j) = if j = i then ofAdd 1 else 1) ∧ ∀ x, (∀ i, χ i x = 1) → x = 1 := by
  obtain ⟨e⟩ := deep_equiv d
  obtain ⟨ρ, h⟩ := h
  have lin (f : ℤ_[p] →+ ℤ_[p]) (a) : f a = a * f 1 :=
    congrFun (PadicInt.denseRange_natCast.equalizer (g := f) (IsFiniteZpModule.continuous f.toMultiplicative) (continuous_mul_const (f 1)) (funext fun n => by simpa using map_nsmul f n 1)) a
  obtain ⟨α, β, k⟩ : ∃ α β, ∀ x, (θ x).toAdd = (e x).toAdd.1 * α + (e x).toAdd.2 * β := by
    let f : ℤ_[p] × ℤ_[p] →+ ℤ_[p] := .mk' (fun x => (θ (e.symm (ofAdd x))).toAdd) fun _ _ => by simp
    refine ⟨f.comp (.inl _ _) 1, f.comp (.inr _ _) 1, fun x => ?_⟩
    rw [← lin, ← lin, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← map_add]; simp [f]
  obtain ⟨ξ, l⟩ : ∃ ξ : v.H →ₜ* Multiplicative ℤ_[p], ∀ x, (ξ x).toAdd = (e ρ).toAdd.1 * (e x).toAdd.2 - (e ρ).toAdd.2 * (e x).toAdd.1 :=
    ⟨⟨.mk' (fun x => ofAdd ((e ρ).toAdd.1 * (e x).toAdd.2 - (e ρ).toAdd.2 * (e x).toAdd.1)) fun x y => toAdd.injective (by simp; ring), IsFiniteZpModule.continuous _⟩, fun _ => rfl⟩
  have one := k ρ
  rw [h, toAdd_ofAdd] at one
  refine ⟨(cond · ρ (e.symm (ofAdd (-β, α)))), (cond · θ ξ), rfl, ?_, fun x z => e.map_eq_one_iff.1 ?_⟩
  · rintro (_ | _) (_ | _) <;> apply toAdd.injective <;> simp [k, l, -EmbeddingLike.apply_eq_iff_eq] <;> grind
  have a : _ = (0 : ℤ_[p]) := (k x).symm.trans (z true)
  have b : _ = (0 : ℤ_[p]) := (l x).symm.trans (z false)
  exact Prod.ext (show (e x).toAdd.1 = 0 by linear_combination (e x).toAdd.1 * one + (e ρ).toAdd.1 * a - β * b)
    (show (e x).toAdd.2 = 0 by linear_combination (e x).toAdd.2 * one + (e ρ).toAdd.2 * a + α * b)

end ArtinAllFields.SphereSpectrum.DeepPrimeTori
