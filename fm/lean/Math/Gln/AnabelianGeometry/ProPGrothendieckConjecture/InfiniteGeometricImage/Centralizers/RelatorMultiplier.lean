import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Averages
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Cocycles.WeakLimits
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.CocyclesWithGivenValues

noncomputable section
namespace ProPGrothendieck.SO.C
open Filter Topology FreeAbelianGroup Module LinearMap ProPGrothendieck.IR ProPGrothendieck.IR.J2
section
variable {K X V Y : Type} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
theorem trace_eq_add_of_short_exact [Module.Finite K X] [Module.Finite K V] [Module.Finite K Y] (i : X →ₗ[K] V) (q : V →ₗ[K] Y) (hi : Function.Injective i) (hq : Function.Surjective q) (ex : ker q = range i) {a : End K X} {A : End K V} {b : End K Y}
    (h : ∀ x, A (i x) = i (a x)) (k : ∀ x, q (A x) = b (q x)) : trace K V A = trace K X a + trace K Y b := by
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (range_eq_top.2 hq)
  obtain ⟨t, ht⟩ := i.exists_leftInverse_of_injective (ker_eq_bot.2 hi)
  replace hs := LinearMap.congr_fun hs
  replace ht := LinearMap.congr_fun ht
  simp only [comp_apply, id_apply] at hs ht
  have z x : q (i x) = 0 := ex.ge ⟨x, rfl⟩
  have : A = (A ∘ₗ i) ∘ₗ (t ∘ₗ (1 - s ∘ₗ q)) + (A ∘ₗ s) ∘ₗ q := LinearMap.ext fun x => by
    obtain ⟨y, e⟩ : x - s (q x) ∈ range i := ex.le (by simp [hs])
    simp only [LinearMap.add_apply, comp_apply, LinearMap.sub_apply, End.one_apply]
    rw [← e, ht, e, ← map_add, sub_add_cancel]
  rw [this, map_add, trace_comp_comm', trace_comp_comm' q]
  congr 2
  · exact LinearMap.ext fun x => by simp [h, z, ht]
  · exact LinearMap.ext fun x => by simp [k, hs]
theorem trace_eq_trace_restrict_add [Module.Finite K V] [Module.Finite K Y] (f : V →ₗ[K] Y) {A : End K V} {B : End K Y} (h : ∀ x, f (A x) = B (f x)) {S T} (s : S = ker f) (t : T = range f) (m : ∀ x ∈ S, A x ∈ S) (n : ∀ x ∈ T, B x ∈ T) :
    trace K V A = trace K S (A.restrict m) + trace K T (B.restrict n) := by
  subst s t
  exact trace_eq_add_of_short_exact (ker f).subtype f.rangeRestrict Subtype.val_injective f.surjective_rangeRestrict (by simp) (fun _ => rfl) fun x => Subtype.ext (h x)
theorem alternating_sum_trace_eq [Module.Finite K X] [Module.Finite K V] [Module.Finite K Y] (d : X →ₗ[K] V) (e : V →ₗ[K] Y) (ε : Y →ₗ[K] K) {u : X} (u0 : u ≠ 0) (hu : K ∙ u = ker d) (de : ∀ x, e (d x) = 0) (he : ker ε = range e) (hε : ⊤ = range ε)
    (n : finrank K X + finrank K Y = finrank K V + 2) {a : End K X} {b : End K V} {c : End K Y} (au : a u = u) (h : ∀ x, d (a x) = b (d x)) (h' : ∀ x, e (b x) = c (e x)) (h'' : ∀ x, ε (c x) = ε x) :
    trace K X a + trace K Y c = trace K V b + 2 := by
  have n1 := d.finrank_range_add_finrank_ker
  have n2 := e.finrank_range_add_finrank_ker
  have n3 := ε.finrank_range_add_finrank_ker
  rw [← hu, finrank_span_singleton u0] at n1
  rw [← hε, finrank_top, finrank_self, he] at n3
  have ex : range d = ker e := Submodule.eq_of_le_of_finrank_eq (by rintro _ ⟨x, rfl⟩; exact de x) (by omega)
  have m1 : ∀ x ∈ K ∙ u, a x = x := fun x m => by obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 m; rw [map_smul, au]
  have m2 : ∀ x ∈ range d, b x ∈ range d := by rintro _ ⟨x, rfl⟩; exact ⟨_, h x⟩
  have m3 : ∀ x ∈ ker ε, c x ∈ ker ε := fun x m => (h'' x).trans m
  have m0 : ∀ x ∈ K ∙ u, a x ∈ K ∙ u := fun x m => (m1 x m).symm ▸ m
  rw [trace_eq_trace_restrict_add d h hu rfl m0 m2, trace_eq_trace_restrict_add e h' ex he m2 m3, trace_eq_trace_restrict_add ε (B := 1) h'' rfl hε m3 fun _ => id, show a.restrict m0 = 1 from LinearMap.ext fun x => Subtype.ext (m1 _ x.2),
    show (1 : End K K).restrict _ = 1 from rfl, trace_one, trace_one, finrank_span_singleton u0, finrank_top, finrank_self]
  ring
theorem trace_pi_eq_sum_diag [Module.Finite K X] {I : Type} [Fintype I] (A : I → I → End K X) : trace K _ (pi fun i => ∑ j, A i j ∘ₗ proj j : (I → X) →ₗ[K] I → X) = ∑ i, trace K X (A i i) := by
  classical
  rw [show (pi fun i => ∑ j, A i j ∘ₗ proj j : (I → X) →ₗ[K] I → X) = ∑ i, single K (fun _ => X) i ∘ₗ ∑ j, A i j ∘ₗ proj j from LinearMap.ext fun x => _root_.funext fun i => by simp [LinearMap.sum_apply, Pi.single_apply], map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [trace_comp_comm']
  exact congrArg _ (LinearMap.ext fun x => by simp [LinearMap.sum_apply, Pi.single_apply, apply_ite (A i _)])
theorem trace_funLeft_eq_card_fixed {G : Type} [Fintype G] (σ : G → G) : trace K _ (funLeft K K σ) = Nat.card {y // σ y = y} := by
  classical
  rw [trace_eq_matrix_trace K (Pi.basisFun K G), Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_boole]
  exact Finset.sum_congr rfl fun y _ => by simp [toMatrix_apply, Pi.single_apply]
end
section
variable {Γ A M P : Type} [Group Γ] [Ring A] [AddCommGroup M] [Module A M] [AddCommGroup P] {φ : Γ →* A}
theorem exists_cocycle_prod_eq_smul {c : Γ → M} (h : isTwistedCocycle φ c) (S : Subgroup Γ) {n : ℕ} (f : Fin n → Γ) (i : Fin n) (z : ∀ j ≠ i, c (f j) = 0) (m : ∀ j < i, f j ∈ S) : ∃ g ∈ S, c (List.ofFn f).prod = φ g • c (f i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, h]
    induction i using Fin.cases with
    | zero => exact ⟨1, one_mem _, by rw [twistedCocycle_ofFn_prod_eq_zero h _ fun j => z _ j.succ_ne_zero, smul_zero, add_zero, map_one, one_smul]⟩
    | succ i =>
      obtain ⟨g, o, e⟩ := ih (fun j => f j.succ) i (fun j o => z _ (by simpa using o)) fun j o => m _ (by simpa using o)
      exact ⟨f 0 * g, mul_mem (m _ i.succ_pos) o, by rw [e, z _ i.succ_ne_zero.symm, zero_add, map_mul, mul_smul]⟩
theorem invariant_of_kills_relator_derivatives {h : ℕ} {φ : FreeGroup (Fin h ⊕ Fin h) →* A} {D} (hD : tmF D) (L : M →+ P) (k : ∀ ξ : _ → M, L (∑ j, lift φ (D (rel (.of ∘ .inl) (.of ∘ .inr)) j) • ξ j) = 0) (s m) : L (φ s • m) = L m := by
  let S : Subgroup (FreeGroup (Fin h ⊕ Fin h)) := ⟨⟨⟨{s | ∀ m, L (φ s • m) = L m}, fun a b m => by rw [map_mul, mul_smul, a, b]⟩, by simp⟩, fun {s} a m => by rw [← a, smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]⟩
  have : ∀ i : Fin h, .of (.inl i) ∈ S ∧ .of (.inr i) ∈ S := fun i => by
    induction i using WellFoundedLT.induction with | _ i ih => ?_
    have w (t : Fin h ⊕ Fin h) (ht : t = .inl i ∨ t = .inr i) (α : M) : L ((-φ (.of (.inl i)) * (φ (.of (.inr i)) - 1) * φ (.of (.inl i))⁻¹) • (Pi.single t α : Fin h ⊕ Fin h → M) (.inl i) +
        (φ (.of (.inl i) * .of (.inr i) * (.of (.inl i))⁻¹) * (φ (.of (.inl i)) - 1) * φ (.of (.inr i))⁻¹) • (Pi.single t α : Fin h ⊕ Fin h → M) (.inr i)) = 0 := by
      obtain ⟨c, a, b, z⟩ : ∃ c, isTwistedCocycle φ c ∧ (∀ i, c (.of i) = (Pi.single t α : Fin h ⊕ Fin h → M) i) ∧ L (c (rel (.of ∘ .inl) (.of ∘ .inr))) = 0 := ⟨_, (isTwistedCocycle_sum_foxDerivative hD φ _).1, (isTwistedCocycle_sum_foxDerivative hD φ _).2, k _⟩
      obtain ⟨g, o, e⟩ := exists_cocycle_prod_eq_smul a S (fun j => .of (.inl j) * .of (.inr j) * (.of (.inl j))⁻¹ * (.of (.inr j))⁻¹) i (fun j n => (twistedCocycle_commutator a _ _).trans (by rcases ht with rfl | rfl <;> simp [b, n]))
        fun j n => mul_mem (mul_mem (mul_mem (ih j n).1 (ih j n).2) (inv_mem (ih j n).1)) (inv_mem (ih j n).2)
      have := (congrArg L e).symm.trans z
      rwa [o, twistedCocycle_commutator a, b, b] at this
    have s1 : .of (.inl i) * .of (.inr i) * (.of (.inl i))⁻¹ ∈ S := fun α => by
      have := w _ (.inl rfl) α
      rw [Pi.single_eq_same, Pi.single_eq_of_ne (by simp), smul_zero, add_zero, neg_mul, neg_mul, neg_smul, map_neg, neg_eq_zero, mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one, sub_smul, one_smul, map_sub] at this
      exact sub_eq_zero.1 this
    have s2 : .of (.inl i) ∈ S := fun α => by
      have := w _ (.inr rfl) (φ (.of (.inr i)) • α)
      rw [Pi.single_eq_same, Pi.single_eq_of_ne (by simp), smul_zero, zero_add, smul_smul, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one, mul_smul, s1, sub_smul, one_smul, map_sub] at this
      exact sub_eq_zero.1 this
    exact ⟨s2, by simpa [mul_assoc] using mul_mem (mul_mem (inv_mem s2) s1) s2⟩
  refine (show ⊤ ≤ S from FreeGroup.closure_range_of _ ▸ (Subgroup.closure_le _).2 ?_) trivial m
  rintro _ ⟨i | i, rfl⟩
  exacts [(this i).1, (this i).2]
end
variable {p : ℕ} [Fact p.Prime] {Γ E E' κ : Type} [AddCommGroup E] [Module ℂ_[p] E] [AddCommGroup E'] [Module ℂ_[p] E']
variable (p) in
def rmS (f : Γ → E) : (Γ →₀ ℤ_[p]) →+ E := Finsupp.liftAddHom fun s => (toSpanSingleton ℂ_[p] E (f s)).toAddMonoidHom.comp (zC p).toAddMonoidHom
theorem weighted_sum_eq_finsupp_sum (f : Γ → E) (t) : rmS p f t = t.sum fun s c => zC p c • f s := rfl
theorem rmS_single (f : Γ → E) (s c) : rmS p f (.single s c) = zC p c • f s := Finsupp.liftAddHom_apply_single ..
theorem map_rmS (L : E →ₗ[ℂ_[p]] E') (f : Γ → E) (t) : L (rmS p f t) = rmS p (L ∘ f) t := by simp [weighted_sum_eq_finsupp_sum, Finsupp.sum]
theorem exists_tendsto_lift_rmS [Group Γ] (N : Subgroup Γ) [Finite (Γ ⧸ N)] {F : Type} (π : F → Γ) (U : Ultrafilter κ) (a : κ → FreeAbelianGroup F) :
    ∃ t, ∀ f : Γ → ℂ_[p], (∀ y, ∀ n ∈ N, f (y * n) = f y) → Tendsto (fun z => lift (f ∘ π) (a z)) U (𝓝 (rmS p f t)) := by
  classical
  have := Fintype.ofFinite (Γ ⧸ N)
  let b (x : FreeAbelianGroup F) (g : Γ ⧸ N) : ℤ_[p] := lift (fun s => if g = π s then 1 else 0) x
  obtain ⟨t, -, ht⟩ := isCompact_univ.ultrafilter_le_nhds (U.map fun z => b (a z)) (by simp)
  refine ⟨∑ g, .single g.out (t g), fun f h => ?_⟩
  have k x : lift (f ∘ π) x = ∑ g, zC p (b x g) * f g.out := by
    induction x using FreeAbelianGroup.induction_on with
    | zero => simp [b]
    | of s =>
      obtain ⟨n, e⟩ := QuotientGroup.mk_out_eq_mul N (π s)
      simp [b, apply_ite (zC p), e, h _ _ n.2]
    | neg s e => simpa [b, -lift_apply_of] using e
    | add _ _ u v => simpa [b, add_mul, Finset.sum_add_distrib] using congrArg₂ (· + ·) u v
  simp only [k, map_sum, rmS_single, smul_eq_mul]
  exact tendsto_finsetSum _ fun g _ => ((SurfaceActionWeightCriterion.continuous_zC.tendsto _).comp (((continuous_apply g).tendsto t).comp ht)).mul_const _
open TrivSqZeroExt in
theorem relator_multiplier_limit_eq_one [Group Γ] [TopologicalSpace Γ] {h : ℕ} {π : FreeGroup (Fin h ⊕ Fin h) →* Γ} {D} (hD : tmF D) {r} (hr : r = rel (.of ∘ .inl) (.of ∘ .inr)) (P : π r = 1) {U : Filter κ} [U.NeBot] {w : κ → _ → FreeGroup (Fin h ⊕ Fin h)} {m : κ → _} {y : _ → Γ}
    (h1 : ∀ i, Tendsto (fun z => π (w z i)) U (𝓝 (y i))) (h2 : ∀ f : Γ → ℂ_[p], Continuous f → ∀ j, Tendsto (fun z => lift (f ∘ π) (D (FreeGroup.lift (w z) r) j - m z * D r j)) U (𝓝 0))
    {l l' : Γ → ℂ_[p]} (c : Continuous l) (c' : Continuous l') (a : ∀ s t, l (s * t) = l s + l t) (a' : ∀ s t, l' (s * t) = l' s + l' t) {ω} (ω0 : ω ≠ 0)
    (e : ∑ i, (l (π (.of (.inl i))) * l' (π (.of (.inr i))) - l (π (.of (.inr i))) * l' (π (.of (.inl i)))) = ω) (e' : ∑ i, (l (y (.inl i)) * l' (y (.inr i)) - l (y (.inr i)) * l' (y (.inl i))) = ω)
    {t} (ht : Tendsto (fun z => lift ((1 : Γ → ℂ_[p]) ∘ π) (m z)) U (𝓝 t)) : t = 1 := by
  let φ : FreeGroup (Fin h ⊕ Fin h) →* DualNumber ℂ_[p] := ⟨⟨fun s => 1 + inr (l (π s)), TrivSqZeroExt.ext (by simp) (by simpa using a 1 1)⟩, fun s t => TrivSqZeroExt.ext (by simp) (by simp [DualNumber.snd_mul, a, add_comm])⟩
  have f1 b : (lift φ b).fst = lift (1 : FreeGroup (Fin h ⊕ Fin h) →* ℂ_[p]) b := (map_freeAbelianGroup_lift (fstHom ℂ_[p] ℂ_[p] ℂ_[p]) φ b).trans (congrArg (lift · b) (_root_.funext fun s => by simp [φ]))
  have f2 b : (lift φ b).snd = lift (l ∘ π) b := (map_freeAbelianGroup_lift (sndHom ℂ_[p] ℂ_[p]) φ b).trans (congrArg (lift · b) (_root_.funext fun s => by simp [φ]))
  obtain ⟨k, -⟩ := isTwistedCocycle_sum_foxDerivative hD φ fun j => (inl (l' (π (.of j))) : DualNumber ℂ_[p])
  set C := fun s => ∑ j, lift φ (D s j) • (inl (l' (π (.of j))) : DualNumber ℂ_[p]) with hC
  have c1 s : (C s).fst = l' (π s) := by
    rw [show l' (π s) = _ from twistedCocycle_eq_fox_sum hD (φ := (1 : _ →* ℂ_[p])) (c := l' ∘ π) (fun s t => by simp [a']) s]
    simp [hC, fst_sum, f1]
  have c2 (x : _ → FreeGroup (Fin h ⊕ Fin h)) : (C (FreeGroup.lift x r)).snd = ∑ i, (l (π (x (.inl i))) * l' (π (x (.inr i))) - l (π (x (.inr i))) * l' (π (x (.inl i)))) := by
    rw [hr, ProSigmaSurfaceGroups.map_surfaceRel, twistedCocycle_rel k, snd_sum]
    simp [DualNumber.snd_mul, c1, φ]
  have c3 : (C r).snd = ω := by simpa only [e, FreeGroup.lift_of_apply] using c2 .of
  have := (tendsto_finsetSum Finset.univ fun j _ => (h2 l c j).mul_const (l' (π (.of j)))).add (ht.mul_const ω)
  refine mul_right_cancel₀ ω0 (Eq.trans (by simp) ((tendsto_nhds_unique (this.congr fun z => ?_) (tendsto_finsetSum Finset.univ fun i _ => ((((c.tendsto _).comp (h1 (.inl i))).mul ((c'.tendsto _).comp (h1 (.inr i)))).sub
    (((c.tendsto _).comp (h1 (.inr i))).mul ((c'.tendsto _).comp (h1 (.inl i))))))).trans (e'.trans (one_mul _).symm)))
  refine Eq.trans ?_ (c2 (w z))
  have : C (FreeGroup.lift (w z) r) = ∑ j, lift φ (D (FreeGroup.lift (w z) r) j - m z * D r j) * inl (l' (π (.of j))) + lift φ (m z) * C r := by
    simp only [hC, ← liftMonoid_coe, map_sub, map_mul, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc, sub_add_cancel]
  rw [this, snd_add, snd_sum, DualNumber.snd_mul, c1, c3, P, show l' 1 = 0 by simpa using a' 1 1, f1]
  simp only [DualNumber.snd_mul, f2, snd_inl, fst_inl, mul_zero, zero_add, add_zero]
  rfl
end ProPGrothendieck.SO.C
