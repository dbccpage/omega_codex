import Gln.GaussianModel.Arakelov.ThetaMultipliers.Existence.PureExtensions
import Gln.GaussianModel.Arakelov.ThetaMultipliers.Existence.WildFieldSplitting
import Gln.GaussianModel.Arakelov.ThetaMultipliers.Vanishing.CountableConstants

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Theta.Exist
open CategoryTheory RamanujanBound GaussianCohomology GaussianVarieties GaussianVarieties.Heart GaussianVarieties.Heart.Graded GaussianFoundations.Laurent MulOpposite
open GaussianVarieties.Heart.Reg (up)
open GaussianVarieties.Jets (Idx)
open GaussianCohomology.Angles.Exact (evens odds)
open FormsAsCovers.Hall.Angles.Free (Val)

variable {R : Type} [OpField R] [Algebra Qbar R] {r : ℕ} {a a' b t t' : ℤ} {U V W Z : Idx}

variable (b) in
abbrev solutions (d : Matrix W Z (Toric R r)) (t : ℤ) : IdentityRegularModule R r b ⥤ Val R where
  obj M := ⟨.of R (M.x.ker d t), (moduleLength_le_of_injective _ (Submodule.inclusion_injective inf_le_left)).trans_lt FinDim.ne_top.lt_top⟩
  map f := ObjectProperty.homMk (ModuleCat.ofHom ((mapRows f).restrict fun _ => Reg.up_ker f _))
  map_id _ := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun _ => Subtype.ext (on_id _)))
  map_comp _ _ := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun _ => Subtype.ext (on_on ..).symm))

instance (d : Matrix W Z (Toric R r)) : (solutions b d t).Additive := ⟨fun {_ _ f g} => ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.ext fun v =>
  Subtype.ext <| funext fun i => congr($(Reg.up_eq (f + g) (g := up f + up g) fun v => by rw [LinearMap.add_apply, Reg.up_apply, Reg.up_apply, ← map_add]; rfl) (v.1 i))⟩

variable (R r b V) in
abbrev terms (a : ℤ) := solutions b (0 : Matrix V V (Toric R r)) a

variable (b) in
def induced {u : Matrix U W (Toric R r)} {d : Matrix W Z _} (h : (toric R r).Maps a t u) (z : u * d = 0) : terms R r b U a ⟶ solutions b d t where
  app M := ObjectProperty.homMk (ModuleCat.ofHom ((M.x.mat u).restrict fun _ m => ⟨M.x.mat_mem h m.1, (M.x.mat_mul ..).symm.trans (by simp [z])⟩))
  naturality _ _ _ := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun _ => Subtype.ext (Reg.up_mat ..).symm))

def ev : Toric R r →+* Toric R r := (Algebra.TensorProduct.map (even (.id ..)) (.id ..)).toRingHom

theorem mono_eq (m) : mono R m = (1 ⊗ₜ .monomial m 1 : Toric R r) := by simp [mono]

theorem mono_mul (m n) : mono R m * mono R n = mono R (r := r) (m + n) := by simp [mono_eq]

@[simp] theorem mono_smul (m) (c : R) (n) : mono R m * c • mono R n = c • mono R (r := r) (m + n) := by simp [mono_eq, TensorProduct.smul_tmul']

theorem changeCoefficients_mono (c : R) (m) (f : Toric R r) : changeCoefficients (odd (.id ..)) _ f * odds c • mono R m = changeCoefficients (odd (.id ..)) _ (f * c • mono R m) := by
  rw [changeCoefficients_mul, map_smulₛₗ, mono_eq, changeCoefficients_tmul, map_one (odd _)]; rfl

theorem repr_mul (f : Toric R r) (c : R) (m n) : (mono R).repr (f * c • mono R m) n = (mono R).repr (f * mono R m) n * c := by
  induction f using TensorProduct.inductionOn with
  | add => simp [add_mul, *]
  | tmul => simp only [mono_eq, TensorProduct.smul_tmul']; simp [mono, mul_assoc, Algebra.commutes]

theorem repr_ev (f : Toric R r) (m) : (mono R).repr (ev f) m = evens ((mono R).repr f m) := by
  induction f using TensorProduct.inductionOn with
  | add => simp [*]
  | tmul t p => simp [ev, mono, even, evens]

@[simps] def times : (Toric R r)ᵐᵒᵖ →+* Module.End R (Toric R r) := ⟨⟨⟨(.mulRight R <| ev ·.unop), LinearMap.ext (by simp)⟩, fun _ _ => LinearMap.ext (by simp [mul_assoc])⟩,
  by simp, fun _ _ => LinearMap.ext (by simp [mul_add])⟩

variable (R r) in
abbrev one (l : a ≤ b) : IdentityRegularModule R r b := Reg.mk (M := (line R r).twist (-a)) (W := Toric R r) (j := changeCoefficients (odd (.id ..)) _)
  (x := ⟨times, ((freeRankOneAxial R r).deg <| · + -a), fun h k => show _ ∈ (toric R r).deg _ by
    convert (toric R r).mul_mem k (Core.Descent.changeCoefficients_mem (even (.id Qbar R)).toLinearMap h) using 2 <;> first | rfl | ring⟩)
  ⟨isInduced_changeCoefficients .., fun _ => (rise_baseChange ..).symm, fun c (v : Toric R r) => show changeCoefficients _ _ v * ev _ = _ by
    induction v using TensorProduct.inductionOn with
    | add => simp only [map_add, add_mul, smul_add, *]
    | tmul t p => simp [ev, TensorProduct.smul_tmul', (commute_odd (.id Qbar R) t c).eq], fun j (v : Toric R r) => by
      refine .trans (congrArg (changeCoefficients _ _ v * ·) ?_) (changeCoefficients_mul ..).symm; simp [ev]⟩ (regular_line.twist _ (by omega))

set_option maxHeartbeats 400000 in
theorem exists_extend [IsHard (lin R)] [Solvable R] {i : Matrix U V _} {u : Matrix U W _} {d : Matrix W Z _} (hi : (toric R r).Maps a a' i)
    (hu : (toric R r).Maps a t u) (z : u * d = 0) (l : a ≤ b) (l' : a' ≤ b)
    (pure : ∀ {M N : IdentityRegularModule R r b} (m : M ⟶ N) {y y'}, y ∈ rows _ (M.x.deg a') → y' ∈ rows _ (N.x.deg a) → mapRows m y = N.x.mat i y' →
      ∃ w ∈ M.x.ker d t, mapRows m w = N.x.mat u y') : ∃ w : Matrix V W _, (toric R r).Maps a' t w ∧ w * d = 0 ∧ i * w = u := by
  classical
  obtain ⟨Φ⟩ := exists_wild (induced b hi (Matrix.mul_zero (o := V) i)) (induced b hu z) fun m y y' e =>
    have ⟨w, p, q⟩ := pure m y.2.1 y'.2.1 (congrArg Subtype.val e); ⟨⟨w, p⟩, Subtype.ext q⟩
  let S := ((Finsupp.finite_of_degree_le (σ := Fin (r + 1)) (t - a').toNat).subset (t := {m | m.degree = t - a'}) (by grind)).toFinset
  have degree (m : S) : m.1.degree = t - a' := by simpa only [S, Set.Finite.mem_toFinset, Set.mem_ofPred] using m.2
  let co {a} (l : a ≤ b) (k : W) (m) : Module.Dual R ((one R r l).x.ker d t) := ((mono R).coord m ∘ₗ .proj (φ := fun _ => Toric R r) k) ∘ₗ Submodule.subtype _
  let pt {a} (l : a ≤ b) {V : Idx} (g) (v : V) : (freeRankOneAxial R r).deg (g + -a) →ₗ[R] (one R r l).x.ker (0 : Matrix V V _) g :=
    (LinearMap.single R (fun _ => Toric R r) v).restrict fun f h => ⟨fun k _ => by obtain rfl | n := eq_or_ne k v <;> simp [*], by simp⟩
  have unit (a : ℤ) : 1 ∈ (freeRankOneAxial R r).deg (a + -a) := show _ ∈ (toric R r).deg _ by simpa using (toric R r).one_mem
  let φ (x : V × W × S) := Φ.entry (one R r l') (pt l' a' x.1 ⟨1, unit _⟩) (co l' x.2.1 x.2.2)
  have expand (v) (F : (W → Toric R r) →ₗ[R] R) : Φ.entry (one R r l') (pt l' a' v ⟨1, unit _⟩) (F ∘ₗ Submodule.subtype _) =
      ∑ x : W × S, φ (v, x) * Φ.ρ (F (Pi.single x.1 (mono R x.2))) := by
    simp only [φ, ← Φ.right, ← map_sum]; congr 1; ext y
    have : ∑ x : W × S, co l' x.1 x.2 y • Pi.single x.1 (mono R x.2.1) = y.1 := funext fun k => by
      simp only [Finset.sum_apply, Fintype.sum_prod_type_right, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero, Fintype.sum_ite_eq]
      exact (S.sum_coe_sort fun m => (mono R).repr (y.1 k) m • mono R m).trans ((Finsupp.sum_of_support_subset _
        (fun m h => (Set.Finite.mem_toFinset _).2 (mem_line.1 (y.2.1 k trivial) m (by simpa using h))) (fun m c => c • mono R m) (by simp)).symm.trans
          ((mono R).linearCombination_repr _))
    simpa using congr(F $this).symm
  have natural {a} (l : a ≤ b) (v c m) (h : c • mono R m ∈ (toric R r).deg (-a - -a')) (o k n) : Φ.entry (one R r l) (pt l a' v ⟨odds c • mono R m, o⟩) (co l k n) =
      ∑ x : S, φ (v, k, x) * Φ.ρ (if m + x = n then odds c else 0) := by
    have e : up (M := one R r l') (N := one R r l) (Graded.mul _ h) = .mulRight R (odds c • mono R m) :=
      Reg.up_eq _ (changeCoefficients_mono c m)
    have := (Φ.natural (M := one R r l') (N := one R r l) (Graded.mul _ h) (pt l' a' v ⟨1, unit _⟩) (co l k n)).trans
      (expand v (((mono R).coord n ∘ₗ .proj (φ := fun _ => Toric R r) k) ∘ₗ mapRows (M := one R r l') (N := one R r l) (Graded.mul _ h)))
    convert this using 1
    · congr 2; refine Subtype.ext (funext fun w => ?_)
      change Pi.single (M := fun _ => Toric R r) v _ w = up (M := one R r l') (N := one R r l) (Graded.mul _ h) (Pi.single (M := fun _ => Toric R r) v 1 w)
      rw [e]; simp [Pi.single_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single k (by simp +contextual), mapRows, e]
    simp [mono_mul, Finsupp.single_apply, add_comm m]
  have wild (x c) : Commute (Φ.ρ (odds c)) (φ x) := by
    have h (c : R) (g) (e : g = 0) : c • mono R 0 ∈ (freeRankOneAxial R r).deg g := Submodule.smul_mem _ _ (mono_mem (by simp [e]))
    refine ((Φ.left ..).symm.trans (.trans ?_ (natural l' x.1 c 0 (h _ _ (by simp)) (h _ _ (by simp)) x.2.1 x.2.2))).trans ?_
    · rw [← map_smul]; congr 3; exact Subtype.ext (congrArg (odds c • ·) (mono_eq 0).symm)
    · simp [apply_ite]
  have left (v k n f) (h : f ∈ (freeRankOneAxial R r).deg (a' + -a)) : ∀ h, Φ.entry (one R r l) (pt l a' v ⟨f, h⟩) (co l k n) =
      ∑ x : S, Φ.ρ ((mono R).repr (f * mono R x.1) n) * φ (v, k, x) := by
    have e := line_deg (R := R) (r := r) (a := a' + -a)
    replace h := e.le h
    induction h using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨m, -, rfl⟩ := m
      intro h
      simpa [mono_mul, Finsupp.single_apply, apply_ite Φ.ρ] using natural l v 1 m (by rw [one_smul, neg_sub_neg]; exact h) (by simpa) k n
    | zero => intro h; rw [show (⟨0, h⟩ : (freeRankOneAxial R r).deg _) = 0 from rfl]; simp only [map_zero]; simp
    | add f g p q x y => intro h; rw [show (⟨f + g, h⟩ : (freeRankOneAxial R r).deg _) = ⟨f, e.ge p⟩ + ⟨g, e.ge q⟩ from rfl, map_add, map_add, AddMonoidHom.add_apply, x, y]; simp [add_mul, Finset.sum_add_distrib]
    | smul c f p x => intro h; rw [show (⟨c • f, h⟩ : (freeRankOneAxial R r).deg _) = c • ⟨f, e.ge p⟩ from rfl, map_smul, Φ.left, x]; simp [Finset.mul_sum, mul_assoc, smul_mul_assoc]
  have fix (m) : ev (mono R m) = mono R (r := r) m := by simp [mono_eq, ev]
  obtain ⟨ψ, h⟩ := Φ.solves (J := U × W × (Fin (r + 1) →₀ ℕ) ⊕ V × Z × (Fin (r + 1) →₀ ℕ))
    (Sum.elim (fun j x => if x.2.1 = j.2.1 then (mono R).repr (i j.1 x.1 * mono R x.2.2.1) j.2.2 else 0) fun j x => if x.1 = j.1 then 1 else 0)
    (Sum.elim 1 fun j x => (mono R).repr (mono R x.2.2.1 * d x.2.1 j.2.1) j.2.2) (Sum.elim (fun j => (mono R).repr (u j.1 j.2.1) j.2.2) 0) φ wild <| by
    have mat {a} (l : a ≤ b) {U V : Idx} (m : Matrix U V _) (j f k) : (one R r l).x.mat m (Pi.single j f) k = f * ev (m j k) := by
      rw [Probe.mat_apply, Fintype.sum_eq_single j] <;> simp +contextual
    rintro (⟨j, k, n⟩ | ⟨v, k, n⟩)
    · have p (v) : ev (i j v) ∈ (freeRankOneAxial R r).deg (a' + -a) := Core.Descent.changeCoefficients_mem (even (.id Qbar R)).toLinearMap (hi j v)
      have e := Φ.extend (one R r l) (pt l a j ⟨1, unit _⟩) (co l k n)
      rw [show ((induced b hi _).app (one R r l)).hom (pt l a j ⟨1, unit _⟩) = ∑ v, pt l a' v ⟨_, p v⟩ from
        Subtype.ext (funext fun v => (mat l ..).trans (by simp [pt])), map_sum, AddMonoidHom.finsetSum_apply] at e
      refine .trans ?_ (e.trans (congrArg Φ.ρ ((congrArg ((mono R).repr · n) (mat l u j 1 k)).trans (by simp [repr_ev]))))
      simp only [left _ _ _ _ (p _), Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun v _ => by rw [Fintype.sum_eq_single k] <;> simp +contextual [← repr_ev, fix]
    have e := expand v (((mono R).coord n ∘ₗ .proj (φ := fun _ => Toric R r) k) ∘ₗ (one R r l').x.mat d)
    rw [LinearMap.comp_assoc, show (one R r l').x.mat d ∘ₗ Submodule.subtype _ = 0 from LinearMap.ext fun y : (one R r l').x.ker d t => y.2.2, LinearMap.comp_zero, map_zero] at e
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single v (by simp +contextual)]
    refine .trans (Finset.sum_congr rfl fun x _ => .trans ?_ (congrArg (fun f => _ * Φ.ρ ((mono R).repr f n)) (mat l' ..).symm)) (e.symm.trans (by simp))
    simp [← repr_ev, fix]
  refine ⟨.of fun v k => ∑ m : S, ψ (v, k, m) • mono R m.1, fun _ _ => ((freeRankOneAxial R r).deg _).sum_mem fun m _ => Submodule.smul_mem _ _ (mono_mem (degree m)),
    Matrix.ext fun v k => (mono R).ext_elem fun n => ?_, Matrix.ext fun j k => (mono R).ext_elem fun n => ?_⟩
  · simpa [Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type, smul_mul_assoc] using h (.inr (v, k, n))
  simpa [Matrix.mul_apply, Finset.mul_sum, Fintype.sum_prod_type, repr_mul] using h (.inl (j, k, n))

end Arakelov.Theta.Exist
