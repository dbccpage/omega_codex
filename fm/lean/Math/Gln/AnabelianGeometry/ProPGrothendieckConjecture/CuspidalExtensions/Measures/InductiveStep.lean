import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Measures.LocallyConstantCurrying

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
section
variable {P R : Type} [Group P] [CommRing R]

private theorem SC_cons (k : P) (l : List P) (Φ : P → R) (g : P) : IteratedDifference₃ (k :: l) Φ g = IteratedDifference₃ l Φ (g * k) - IteratedDifference₃ l Φ g := rfl

private def SC_D (l : List P) : (P → R) →ₗ[R] (P → R) where
  toFun := IteratedDifference₃ l
  map_add' a b := by
    induction l with
    | nil => rfl
    | cons k l ih => funext g; simp only [Pi.add_apply, SC_cons, ih]; abel
  map_smul' a b := by
    induction l with
    | nil => rfl
    | cons k l ih => funext g; simp only [Pi.smul_apply, SC_cons, ih, smul_sub]

private theorem SC_tr (h : P) (Φ : P → R) (l : List P) : ∀ g, IteratedDifference₃ l (fun g => Φ (g * h)) g = IteratedDifference₃ (l.map fun k => h⁻¹ * k * h) Φ (g * h) := by
  induction l with
  | nil => intro g; rfl
  | cons k l ih =>
    intro g
    rw [List.map_cons, SC_cons, SC_cons, ih, ih]
    congr 2
    group

private theorem SC_congr (N : Subgroup P) (Φ Ψ : P → R) (l : List P) (hl : ∀ k ∈ l, k ∈ N) :
    ∀ g, (∀ x ∈ N, Φ (g * x) = Ψ (g * x)) → IteratedDifference₃ l Φ g = IteratedDifference₃ l Ψ g := by
  induction l with
  | nil => intro g h; simpa [IteratedDifference₃] using h 1 N.one_mem
  | cons k l ih =>
    intro g h
    have ih := ih fun k hk => hl k (by simp [hk])
    rw [SC_cons, SC_cons, ih g h, ih (g * k) fun x hx => by rw [mul_assoc]; exact h _ (mul_mem (hl k (by simp)) hx)]

private theorem SC_concat (k : P) (l : List P) (Φ : P → R) : IteratedDifference₃ (l ++ [k]) Φ = IteratedDifference₃ l fun g => Φ (g * k) - Φ g := by
  rw [IteratedDifference₃, List.foldr_append]; rfl

variable [TopologicalSpace P] (R) (N : Subgroup P) (j : ℕ)
private def SC_V : Submodule R (P → R) where
  carrier := {Φ | IsLocallyConstant Φ ∧ ∀ l : List P, l.length = j → (∀ k ∈ l, k ∈ N) → SC_D l Φ = 0}
  add_mem' := fun {a b} ha hb => ⟨ha.1.add hb.1, fun l h h' => by rw [map_add, ha.2 l h h', hb.2 l h h', add_zero]⟩
  zero_mem' := ⟨IsLocallyConstant.zero, fun l _ _ => map_zero _⟩
  smul_mem' := fun r a ha => ⟨ha.1.comp (r • ·), fun l h h' => by rw [map_smul, ha.2 l h h', smul_zero]⟩

variable [Pf P] [N.Normal]
private def SC_r : P →* Module.End R (SC_V R N j) where
  toFun h :=
    { toFun := fun z => ⟨fun g => z.1 (g * h), z.2.1.comp_continuous (f := fun g => g * h) (by fun_prop), fun l h1 h2 => funext fun g => by
        refine (SC_tr h z.1 l g).trans (congrFun (z.2.2 _ (by simpa using h1) ?_) _)
        simp only [List.mem_map]
        rintro _ ⟨k, hk, rfl⟩
        exact Subgroup.Normal.conj_mem' inferInstance k (h2 k hk) h⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun z => Subtype.ext (funext fun g => congrArg z.1 (mul_one g))
  map_mul' a b := LinearMap.ext fun z => Subtype.ext (funext fun g => congrArg z.1 (mul_assoc g a b).symm)

private theorem SC_open (z : SC_V R N j) : IsOpen {x | SC_r R N j x z = z} := by
  have := isLocallyConstant_curry_of_compactSpace (fun x g => z.1 (g * x)) (z.2.1.comp_continuous (f := fun w : P × P => w.2 * w.1) (by fun_prop)) {z.1}
  convert this using 1
  ext x
  exact Subtype.ext_iff
end
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {P F : Type} [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] (A : FilledCuspSurfaceGroup p g n P F)

private instance SC_no : A.N.Normal := MonoidHom.normal_ker _

private theorem SC_c : A.c 1 ∈ A.N := by
  have : A.c 1 ∈ (A.φ.toMonoidHom.ker : Set P) := by
    rw [A.ker]
    exact subset_closure (Subgroup.subset_normalClosure rfl)
  exact this

private def SC_l {j : ℕ} (q : Fin j → P) : List P := List.ofFn fun i => q i * A.c 1 * (q i)⁻¹

private theorem mem_kernel_of_mem_cusp_list {j : ℕ} (q : Fin j → P) : ∀ k ∈ SC_l A q, k ∈ A.N := by
  intro k hk
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hk
  exact (SC_no A).conj_mem _ (SC_c A) _

private def SC_St (R : Type) [CommRing R] (j : ℕ) : Prop := ∀ s : (Fin j → F) → R, IsLocallyConstant s →
  ∃ Φ : P → R, Φ ∈ SC_V R A.N (j + 1) ∧ ∀ x q, SC_D (SC_l A q) Φ x = s (A.φ x • (A.φ ∘ q))

private def HasIteratedDifferenceSymbol {R : Type} [CommRing R] {j : ℕ} (z : SC_V R A.N (j + 1)) (τ : (Fin (j + 1) → F) → R) : Prop :=
  ∀ x (q : Fin j → P), SC_D (SC_l A q) z.1 x = τ (Fin.snoc (α := fun _ => F) (A.φ ∘ q) (A.φ x)⁻¹)

private theorem SC_move {R : Type} [CommRing R] {j : ℕ} {z : SC_V R A.N (j + 1)} {τ} (hz : HasIteratedDifferenceSymbol A z τ) (h : P) :
    HasIteratedDifferenceSymbol A (SC_r R A.N (j + 1) h z) fun t => τ ((A.φ h)⁻¹ • t) := by
  intro x q
  refine (SC_tr h z.1 _ x).trans ?_
  have e : ((SC_l A q).map fun k => h⁻¹ * k * h) = SC_l A fun i => h⁻¹ * q i := by
    rw [SC_l, SC_l, List.map_ofFn]
    congr 1
    funext i
    simp [mul_assoc]
  rw [e]
  refine (hz _ _).trans (congrArg τ (funext fun i => ?_))
  induction i using Fin.lastCases <;> simp

private theorem SC_surj {R : Type} [CommRing R] {j : ℕ} (ih : SC_St A R j) (τ : (Fin (j + 1) → F) → R) (hτ : IsLocallyConstant τ) :
    ∃ z, HasIteratedDifferenceSymbol A z τ := by
  choose! Φ hΦ hs using ih
  let f : F → (Fin j → F) → R := fun x t => τ (Fin.snoc (α := fun _ => F) (x⁻¹ • t) x⁻¹)
  have hf : IsLocallyConstant fun w : F × (Fin j → F) => f w.1 w.2 :=
    hτ.comp_continuous (f := fun w : F × (Fin j → F) => Fin.snoc (α := fun _ => F) (w.1⁻¹ • w.2) w.1⁻¹)
      (Continuous.finSnoc (by fun_prop) (by fun_prop))
  have h1 : ∀ x, IsLocallyConstant (f x) := fun x => hf.comp_continuous (f := fun t => (x, t)) (by fun_prop)
  have h2 : IsLocallyConstant fun x => f (A.φ x) := (isLocallyConstant_curry_of_compactSpace f hf).comp_continuous A.φ.continuous_toFun
  have h3 : ∀ l : List P, (∀ k ∈ l, k ∈ A.N) → ∀ x, SC_D l (fun x => Φ (f (A.φ x)) x) x = SC_D l (Φ (f (A.φ x))) x := fun l hl x =>
    SC_congr A.N _ _ l hl x fun y hy => by
      have : A.φ y = 1 := hy
      simp only [map_mul, this, mul_one]
  refine ⟨⟨fun x => Φ (f (A.φ x)) x, ?_, fun l h h' => funext fun x => ?_⟩, fun x q => ?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [h2.eventually_eq x, (hΦ _ (h1 (A.φ x))).1.eventually_eq x] with y e e'
    rw [e, e']
  · rw [h3 l h', (hΦ _ (h1 _)).2 l h h']
  · rw [h3 _ (mem_kernel_of_mem_cusp_list A q), hs _ (h1 _)]
    simp [f]

private theorem SC_step (hQ : FilledCuspLemma1) (hC : HyperbolicSurfaceCuspLemma) (hS : InfiniteProfiniteGroupLemma) (hZ : SurfaceGroupCoefficientLemma) (k j : ℕ) (ih : SC_St A (ZMod (p ^ k)) j) : SC_St A (ZMod (p ^ k)) (j + 1) := by
  intro s hs
  obtain ⟨S, ha, hb, hc⟩ := hQ p g n P F A
  have := infinite_of_hyperbolic_proPSurfaceGroup hC S A.hyp
  obtain ⟨M, G, hM, hG, ga, gb, gc⟩ := SCa_main hZ A.T k _ (SC_r (ZMod (p ^ k)) A.N (j + 1)) (SC_open _ _ _)
  let τ : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k)) := ⟨fun t => - s ((t (Fin.last j))⁻¹ • Function.update t (Fin.last j) 1),
    (hs.comp_continuous (f := fun t : Fin (j + 1) → F => (t (Fin.last j))⁻¹ • Function.update t (Fin.last j) 1) (by fun_prop)).neg⟩
  let y : (Fin g ⊕ Fin g) ⊕ Fin n → P := Sum.elim (Sum.elim A.T.a A.T.b) fun i => A.T.c i.castSucc (ofAdd 1)
  have hy : ∀ i, y i ∈ G := by
    rintro ((i | i) | i)
    exacts [ga i, gb i, gc i]
  have ey : (fun i => A.φ (y i)) = Sum.elim (Sum.elim S.a S.b) fun i => S.c i (ofAdd 1) := by
    funext i
    rcases i with ((i | i) | i)
    exacts [(ha i).symm, (hb i).symm, (hc i _).symm]
  obtain ⟨ψ, hψ⟩ := hS p F _ (fun i => A.φ (y i)) j k τ S.pro (by
    rw [ey, Set.Sum.elim_range, Set.Sum.elim_range]
    exact (hC p g n F S A.hyp).2.1)
  choose z hz using fun i => SC_surj A ih (ψ i) (ψ i).2
  obtain ⟨o, o1, o2, o3⟩ := hM _ (sum_mem (t := Finset.univ) fun i _ => hG _ (inv_mem (hy i)) (z i))
  set Z := ∑ i, (SC_r (ZMod (p ^ k)) A.N (j + 1) (y i)⁻¹ (z i) - z i) with hZ'
  have s1 : HasIteratedDifferenceSymbol A Z τ := by
    intro x q
    rw [hψ, hZ', Submodule.coe_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_sub, map_sub, Pi.sub_apply, SC_move A (hz i), hz i]
    simp
  have c1 : A.φ (A.c 1) = 1 := SC_c A
  have dif : ∀ m, (fun x => (o (x * m)).1 1 - (o x).1 1) = (o m).1 := fun m => funext fun x => by
    rw [o2]
    change (o x).1 1 + (o m).1 (1 * x) - _ = _
    simp
  refine ⟨fun x => (o x).1 1, ⟨o1.comp fun v => v.1 1, fun l h h' => ?_⟩, fun x q => ?_⟩
  · obtain rfl | ⟨l, m, rfl⟩ := l.eq_nil_or_concat'
    · simp at h
    · refine (SC_concat m l _).trans ?_
      rw [dif]
      exact (o m).2.2 l (by simpa using h) fun k hk => h' k (by simp [hk])
  · set u := q (Fin.last j) with hu
    have e : SC_l A q = SC_l A (fun i => q i.castSucc) ++ [u * A.c 1 * u⁻¹] := by
      rw [SC_l, List.ofFn_succ', List.concat_eq_append]; rfl
    have low : SC_D (SC_l A q) (o u).1 = 0 := (o u).2.2 _ (by simp [SC_l]) (mem_kernel_of_mem_cusp_list A q)
    have e2 : o (u * A.c 1 * u⁻¹) = - SC_r _ A.N (j + 1) (u * A.c 1) Z - (SC_r _ A.N (j + 1) (u * A.c 1 * u⁻¹) (o u) - o u) := by
      have o3' : o (A.c 1) = - SC_r _ A.N (j + 1) (A.c 1) Z := o3
      rw [o2, o2, crossedHom_map_inv₂ (π := MonoidHom.id P) o2, o3', map_neg, map_neg, rep_apply_rep_apply, rep_apply_rep_apply, MonoidHom.id_apply]
      abel
    rw [e] at low ⊢
    have low' : SC_D (SC_l A fun i => q i.castSucc) (SC_r _ A.N (j + 1) (u * A.c 1 * u⁻¹) (o u) - o u).1 = 0 :=
      (SC_concat _ _ _).symm.trans low
    refine (congrFun (SC_concat _ _ _) x).trans ?_
    rw [dif, e2]
    change SC_D _ _ x = _
    rw [Submodule.coe_sub, map_sub, low', sub_zero, Submodule.coe_neg, map_neg, Pi.neg_apply, SC_move A s1]
    change - - s _ = _
    rw [neg_neg]
    refine congrArg s (funext fun i => ?_)
    induction i using Fin.lastCases with
    | last => simp [c1, hu]
    | cast i => simp [c1, Function.update_of_ne (Fin.castSucc_ne_last i), mul_assoc]
end

theorem SC_of : FilledCuspLemma1 → HyperbolicSurfaceCuspLemma → InfiniteProfiniteGroupLemma → SurfaceGroupCoefficientLemma → FilledSurfaceGroupLemmaTwo := by
  intro hQ hC hS hZ p _ g n P F _ _ _ _ _ _ A j k s
  have : SC_St A (ZMod (p ^ k)) j := by
    clear s
    induction j with
    | zero =>
      intro s _
      refine ⟨fun _ => s default, ⟨IsLocallyConstant.const _, fun l h _ => ?_⟩, fun x q => congrArg s (Subsingleton.elim _ _)⟩
      obtain ⟨m, rfl⟩ := List.length_eq_one_iff.1 h
      exact funext fun x => sub_self _
    | succ j ih => exact SC_step A hQ hC hS hZ k j ih
  obtain ⟨Φ, h1, h2⟩ := this s s.2
  exact ⟨Φ, ⟨h1.1, fun l h h' x _ => congrFun (h1.2 l h h') x⟩, fun q => (h2 1 q).trans (by simp)⟩
end ProPGrothendieck.CuspidalExtension
