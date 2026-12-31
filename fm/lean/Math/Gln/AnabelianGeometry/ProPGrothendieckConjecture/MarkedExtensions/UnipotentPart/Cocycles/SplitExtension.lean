import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Foundations.Evaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.Part02

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
section
variable {A M O : Type} [CommRing A] [AddCommGroup M] [Module A M] [Group O] (ρ : O →* Module.End A M)
@[ext] structure SplitExtension (_ : O →* Module.End A M) where
  v : M
  x : O
instance : Mul (SplitExtension ρ) := ⟨fun a b => ⟨a.1 + ρ a.2 b.1, a.2 * b.2⟩⟩
instance : One (SplitExtension ρ) := ⟨⟨0, 1⟩⟩
instance : Inv (SplitExtension ρ) := ⟨fun a => ⟨-ρ a.2⁻¹ a.1, a.2⁻¹⟩⟩
theorem sd_m (a b : SplitExtension ρ) : a * b = ⟨a.1 + ρ a.2 b.1, a.2 * b.2⟩ := rfl
theorem sd_i (a : SplitExtension ρ) : a⁻¹ = ⟨-ρ a.2⁻¹ a.1, a.2⁻¹⟩ := rfl
theorem sd_o : (1 : SplitExtension ρ) = ⟨0, 1⟩ := rfl
instance : Group (SplitExtension ρ) := Group.ofLeftAxioms (fun a b c => by simp [sd_m, add_assoc, mul_assoc]) (fun a => by simp [sd_m, sd_o]) fun a => by simp [sd_m, sd_i, sd_o]
variable {g : ℕ} (x : Fin g ⊕ Fin g → O)
def rl : O := CuspidalExtension.rel (x ∘ .inl) (x ∘ .inr) (1 : Fin 0 → O)
theorem map_surfaceRelator₈ {Q : Type} [Group Q] (φ : O →* Q) : φ (rl x) = rl (φ ∘ x) := (map_cuspidalExtension_rel φ _ _ _).trans (congrArg (CuspidalExtension.rel _ _) (Subsingleton.elim _ _))
def lm (θ : O →* A) : O →* Module.End A A := (Algebra.lsmul A A A).toMonoidHom.comp θ
theorem lm_a (θ : O →* A) (y a) : lm θ y a = θ y * a := rfl
def sdR (v : Fin g ⊕ Fin g → M) : SplitExtension ρ := rl fun i => ⟨v i, x i⟩
theorem sd_nat {M' : Type} [AddCommGroup M'] [Module A M'] (ρ' : O →* Module.End A M') (f : M →+ M') (h : ∀ y m, f (ρ y m) = ρ' y (f m)) (v) : (sdR ρ' x (f ∘ v)).1 = f (sdR ρ x v).1 :=
  (congrArg SplitExtension.v (map_surfaceRelator₈ (fun i => ⟨v i, x i⟩) (MonoidHom.mk' (fun a : SplitExtension ρ => (⟨f a.1, a.2⟩ : SplitExtension ρ')) fun a b => by simp [sd_m, h]))).symm
theorem sd_lin : ∃ f : (_ → M) →ₗ[A] M, ∀ v, (sdR ρ x v).1 = f v := by
  refine ⟨⟨⟨fun v => (sdR ρ x v).1, fun v w => ?_⟩, fun a v => sd_nat ρ x ρ (DistribSMul.toAddMonoidHom M a) (by simp) v⟩, fun _ => rfl⟩
  let σ : O →* Module.End A (M × M) := (LinearMap.prodMapRingHom A M M).toMonoidHom.comp (ρ.prod ρ)
  exact (sd_nat σ x ρ (.fst _ _ + .snd _ _) (fun y m => (map_add (ρ y) _ _).symm) fun i => (v i, w i)).trans
    (congrArg₂ (· + ·) (sd_nat σ x ρ (.fst _ _) (fun _ _ => rfl) _).symm (sd_nat σ x ρ (.snd _ _) (fun _ _ => rfl) _).symm)
theorem sd_mu (θ : O →* A) (v) : (sdR (lm θ) x v).1 = mu (θ ∘ x - 1) v := by
  have k : ∀ (l : List (SplitExtension (lm θ))), (∀ a ∈ l, θ a.2 = 1) → l.prod.1 = (l.map SplitExtension.v).sum := fun l h => by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.prod_cons, sd_m, ih fun b m => h b (.tail _ m)]; simp [h a (.head _), lm_a]
  have u : ∀ y, θ y * θ y⁻¹ = 1 := fun y => by simp [← map_mul]
  rw [sdR, rl, CuspidalExtension.rel, List.ofFn_zero, List.prod_nil, mul_one, k _ (List.forall_mem_ofFn_iff.2 fun i => by
    simp only [Function.comp, sd_m, sd_i, map_mul]; linear_combination (θ (x (.inr i)) * θ (x (.inr i))⁻¹) * u (x (.inl i)) + u (x (.inr i))), List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun i _ => ?_
  have a := u (x (.inl i)); have b := u (x (.inr i))
  simp [sd_m, sd_i, lm_a]
  grind
variable [TopologicalSpace O] {p : ℕ} [Fact p.Prime] (S : CuspidalExtension.ProPSurfaceGroup p g 0 O)
theorem surfaceRelator_generators_eq_one : rl (Sum.elim S.a S.b) = 1 := (congrArg (CuspidalExtension.rel _ _) (Subsingleton.elim _ _)).trans S.one
theorem sd_z {z : O → M} (a : ∀ x y, z (x * y) = z x + ρ x (z y)) : (sdR ρ (Sum.elim S.a S.b) (z ∘ Sum.elim S.a S.b)).1 = 0 :=
  congrArg SplitExtension.v (show sdR ρ (Sum.elim S.a S.b) (z ∘ Sum.elim S.a S.b) = 1 from (map_surfaceRelator₈ (Sum.elim S.a S.b) (MonoidHom.mk' (fun x => (⟨z x, x⟩ : SplitExtension ρ)) fun x y => SplitExtension.ext (a x y) rfl)).symm.trans (by rw [surfaceRelator_generators_eq_one, map_one]))
theorem sd_gen [TopologicalSpace M] [Pf O] [h : Pf (Multiplicative M)] (pp : IsProPGroup₃ p (Multiplicative M)) (c : Continuous fun z : O × M => ρ z.1 z.2) (v) :
    (sdR ρ (Sum.elim S.a S.b) v).1 = 0 ↔ ∃ z, (Continuous z ∧ ∀ x y, z (x * y) = z x + ρ x (z y)) ∧ z ∘ Sum.elim S.a S.b = v := by
  refine ⟨fun e => ?_, by rintro ⟨z, ⟨-, a⟩, rfl⟩; exact sd_z ρ S a⟩
  let q : SplitExtension ρ ≃ Multiplicative M × O := ⟨fun a => (a.1, a.2), fun a => ⟨a.1, a.2⟩, fun _ => rfl, fun _ => rfl⟩
  let _ := q.topologicalSpace
  have c1 : Continuous fun a : SplitExtension ρ => ofAdd a.1 := q.homeomorph.continuous.fst
  have c2 : Continuous fun a : SplitExtension ρ => a.2 := q.homeomorph.continuous.snd
  have : Pf (SplitExtension ρ) :=
    { continuous_mul := continuous_induced_rng.2 ((c1.fst'.mul (c.comp (c2.fst'.prodMk c1.snd'))).prodMk (c2.fst'.mul c2.snd'))
      continuous_inv := continuous_induced_rng.2 ((h.continuous_inv.comp (c.comp (c2.inv.prodMk c1))).prodMk c2.inv)
      toCompactSpace := q.homeomorph.symm.compactSpace
      toTotallyDisconnectedSpace := q.homeomorph.symm.totallyDisconnectedSpace }
  let t : SplitExtension ρ →ₜ* O := ⟨MonoidHom.mk' SplitExtension.x fun _ _ => rfl, c2⟩
  obtain ⟨s, ⟨s1, s2, -⟩, -⟩ := surfaceGroupBasicProperties_holds.2.1 p g 0 O S (SplitExtension ρ) (proP_of_extension_of_proP ⟨MonoidHom.mk' (fun m : Multiplicative M => (⟨m.toAdd, 1⟩ : SplitExtension ρ)) fun a b => by simp [sd_m],
    continuous_induced_rng.2 (Continuous.prodMk_left _)⟩ t S.pro pp (fun y => ⟨⟨0, y⟩, rfl⟩) fun y => ⟨fun h => ⟨y.1, SplitExtension.ext rfl h.symm⟩, by rintro ⟨_, rfl⟩; rfl⟩) _ _ _
    (SplitExtension.ext e ((map_surfaceRelator₈ _ t.toMonoidHom).trans (surfaceRelator_generators_eq_one S)) : sdR ρ (Sum.elim S.a S.b) v = 1)
  have ts : ∀ x, (s x).2 = x := DFunLike.congr_fun ((surfaceGroupBasicProperties_holds.2.1 p g 0 O S O S.pro _ _ _ S.one).unique (y₁ := t.comp s) (y₂ := .id _)
    ⟨fun i => congrArg t (s1 i), fun i => congrArg t (s2 i), fun i => i.elim0⟩ (by simp))
  exact ⟨fun x => (s x).1, ⟨c1.comp s.continuous, fun x y => by simp only [map_mul, sd_m, ts]⟩, funext (Sum.forall.2 ⟨fun i => congrArg SplitExtension.v (s1 i), fun i => congrArg SplitExtension.v (s2 i)⟩)⟩
end
attribute [-simp] Fintype.sum_sum_type
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] {W : FrobeniusGroupData₂ p E} (L : ProfiniteLayer W)
theorem mem_closed_subgroup_of_generators_mem₇ (H : Subgroup L.O) (c : IsClosed (H : Set L.O)) (h : ∀ i, L.z i ∈ H) (x) : x ∈ H := mem_of_isClosed_of_surfaceGeneratorFamily_mem L.S H c (by rintro (i | i | i); exacts [h (.inl i), h (.inr i), i.elim0]) x
theorem cocycle_apply_one_and_inv {O R : Type} [Group O] [TopologicalSpace O] [CommRing R] [TopologicalSpace R] {θ : O →* R} {z} (h : IsContinuousCocycle₃ θ z) : z 1 = 0 ∧ ∀ x, z x⁻¹ = -(θ x⁻¹ * z x) := by
  have : z 1 = 0 := by simpa using h.2 1 1
  exact ⟨this, fun x => eq_neg_of_add_eq_zero_left (by rw [← h.2, inv_mul_cancel, this])⟩
theorem continuousCocycle_ext_generators {R : Type} [CommRing R] [TopologicalSpace R] [T2Space R] {θ : L.O →* R} {z z'} (u : IsContinuousCocycle₃ θ z) (v : IsContinuousCocycle₃ θ z') (e : z ∘ L.z = z' ∘ L.z) : z = z' :=
  funext (mem_closed_subgroup_of_generators_mem₇ L ⟨⟨⟨{x | z x = z' x}, fun {x y} s t => (u.2 x y).trans (by rw [v.2, s, t])⟩, (cocycle_apply_one_and_inv u).1.trans (cocycle_apply_one_and_inv v).1.symm⟩,
    fun {x} s => ((cocycle_apply_one_and_inv u).2 x).trans (by rw [(cocycle_apply_one_and_inv v).2, s])⟩ (isClosed_eq u.1 v.1) (congrFun e))
theorem splitCocycle_holds : CocyclesFromValues := by
  intro p _ E _ _ _ W _ _ L o σ _ θ χ h c c'
  classical
  have := profinite_multiplicative_mvPowerSeries h (σ := σ)
  have := ev_co h (σ := σ)
  have k := fun (θ : L.O →* MvPowerSeries σ o) (c : Continuous θ) v => sd_mu L.z θ v ▸ sd_gen (lm θ) L.S (isProP_multiplicative_mvPowerSeries h) ((c.comp continuous_fst).mul continuous_snd) v
  refine ⟨k θ c, ?_, fun m hm => ?_⟩
  · let P (z : (_ → MvPowerSeries σ o) × L.O) : Prop := (∀ w, IsContinuousCocycle₃ θ w → w z.2 = ∑ i, z.1 i * w (L.z i)) ∧ ∀ w, IsContinuousCocycle₃ (constantCoeff.toMonoidHom.comp θ) w → w z.2 = ∑ i, constantCoeff (z.1 i) * w (L.z i)
    choose J hJ using mem_closed_subgroup_of_generators_mem₇ L ⟨⟨⟨{x | ∃ J, P (J, x)}, fun {x y} s t => s.elim fun J a => t.elim fun J' b => ⟨J + θ x • J', fun w u => by simp [u.2, a.1 w u, b.1 w u, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc],
        fun w u => by simp [u.2, a.2 w u, b.2 w u, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]⟩⟩, 0, fun w u => by simp [(cocycle_apply_one_and_inv u).1], fun w u => by simp [(cocycle_apply_one_and_inv u).1]⟩,
      fun {x} s => s.elim fun J a => ⟨-(θ x⁻¹ • J), fun w u => by simp [(cocycle_apply_one_and_inv u).2, a.1 w u, Finset.mul_sum, mul_assoc], fun w u => by simp [(cocycle_apply_one_and_inv u).2, a.2 w u, Finset.mul_sum, mul_assoc]⟩⟩ (by
        have := WithPiTopology.continuous_constantCoeff (σ := σ) o
        convert isClosedMap_snd_of_compactSpace {z | P z} (by
          simp only [P, Set.ofPred_and, Set.ofPred_forall]
          exact (isClosed_iInter fun w => isClosed_iInter fun u => isClosed_eq (u.1.comp continuous_snd) (by fun_prop)).inter
            (isClosed_iInter fun w => isClosed_iInter fun u => isClosed_eq (u.1.comp continuous_snd) (by fun_prop))) using 1
        ext x; simp) fun i => ⟨Pi.single i 1, fun w _ => by simp [Pi.single_apply], fun w _ => by simp [Pi.single_apply, apply_ite]⟩
    exact ⟨J, fun w u x => (hJ x).1 w u, fun w u x => (hJ x).2 w u⟩
  let R := MvPowerSeries σ o
  let ρ : L.O →* Module.End R (R × R) := ⟨⟨fun x => ((χ x * θ x) • LinearMap.fst R R R + (m x * θ x) • LinearMap.snd R R R).prod (θ x • LinearMap.snd R R R),
    LinearMap.ext fun v => by simp [(cocycle_apply_one_and_inv hm).1]⟩, fun x y => LinearMap.ext fun v => Prod.ext (by simp [hm.2]; ring) (by simp [mul_assoc])⟩
  have r : ∀ x v, ρ x v = (χ x * θ x * v.1 + m x * θ x * v.2, θ x * v.2) := fun _ _ => rfl
  have pf : Pf (Multiplicative (R × R)) := { toCompactSpace := inferInstanceAs (CompactSpace (R × R)), toTotallyDisconnectedSpace := inferInstanceAs (TotallyDisconnectedSpace (Multiplicative R × Multiplicative R)) }
  have : Pf (Multiplicative R × Multiplicative R) := {}
  obtain ⟨f, hf⟩ := sd_lin ρ L.z
  refine ⟨fun i => -(f (Pi.single i (0, 1))).1, fun b hb v => ?_⟩
  have e1 := sd_nat (lm (χ * θ)) L.z ρ (AddMonoidHom.inl R R) (fun y m => show (((χ * θ) y * m, 0) : R × R) = ρ y (m, 0) by simp [r]) v
  have e2 := sd_nat ρ L.z (lm θ) (.snd R R) (fun _ _ => rfl) fun i => (v i, b (L.z i))
  rw [sd_mu, hf] at e1 e2
  have g := sd_gen ρ L.S (h := pf) (proP_of_extension_of_proP (P := Multiplicative R × Multiplicative R) (.inl _ _) (.snd _ _) (isProP_multiplicative_mvPowerSeries h) (isProP_multiplicative_mvPowerSeries h) Prod.snd_surjective fun y =>
    ⟨fun h => ⟨y.1, Prod.ext rfl h.symm⟩, by rintro ⟨_, rfl⟩; rfl⟩) (by have := hm.1; simp only [r]; fun_prop) fun i => (v i, b (L.z i))
  have e3 : (f fun i => (v i, b (L.z i))).1 = mu ((χ * θ) ∘ L.z - 1) v - ∑ i, -(f (Pi.single i (0, 1))).1 * b (L.z i) := by
    rw [show (fun i => (v i, b (L.z i))) = AddMonoidHom.inl R R ∘ v + ∑ i, b (L.z i) • Pi.single i (0, 1) from funext fun i => by simp [Pi.single_apply, Finset.sum_apply], map_add, e1, map_sum f]
    rw [Prod.fst_add, Prod.fst_sum, sub_eq_add_neg (mu _ v), ← Finset.sum_neg_distrib]
    exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => by rw [map_smul]; exact (mul_comm _ _).trans ((neg_neg _).symm.trans (congrArg _ (neg_mul _ _).symm)))
  erw [hf, Prod.ext_iff, and_iff_left (e2.symm.trans ((k θ c _).2 ⟨b, hb, rfl⟩)), e3, sub_eq_zero] at g
  refine g.trans ⟨fun ⟨z, ⟨a, a'⟩, e⟩ => ?_, fun ⟨z, a, a', e⟩ => ⟨fun x => (z x, b x), ⟨a.prodMk hb.1, fun x y =>
    Prod.ext ((a' x y).trans (add_assoc _ _ _)) (hb.2 x y)⟩, funext fun i => Prod.ext (congrFun e i) rfl⟩⟩
  have : ∀ x, (z x).2 = b x := congrFun (continuousCocycle_ext_generators L ⟨a.snd, fun x y => congrArg Prod.snd (a' x y)⟩ hb (funext fun i => congrArg Prod.snd (congrFun e i)))
  exact ⟨fun x => (z x).1, a.fst, fun x y => (congrArg Prod.fst (a' x y)).trans (by rw [r, this, add_assoc]; rfl), funext fun i => congrArg Prod.fst (congrFun e i)⟩
end ProPGrothendieck.MarkedExtensions₂.B
