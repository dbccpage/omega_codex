import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.Segre.ReesAlgebra
import Gln.GaussianModel.Ramanujan.Variety.Koszul.Regularity
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.Kunneth
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.ExternalProduct
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.GradedPieces

namespace ArthurParameters.Spectator

open RamanujanBound Variety Function Module Filter
open scoped TensorProduct

variable {k S S₁ S₂ : Type} [Field k] {r r₁ r₂ q : ℕ} [CommRing S] [Algebra k S] [CommRing S₁] [Algebra k S₁] [CommRing S₂] [Algebra k S₂]
  {F : ℤ → Submodule k S} {j : ℤ}

theorem Rees.good_line {w : S} {𝔅 : (base k 1).Alg} (R : Rees 𝔅 F ![1, w]) (sat : ∀ j f, w * f ∈ F (j + 1) → f ∈ F j)
    (large : ∀ i ≥ j, ∀ f ∈ F (i + 1), ∃ g ∈ F i, f - w * g ∈ F i) : 𝔅.mod.Good j := by
  let T : (base k 1).System (Fin 2) := ⟨(1 : ℤ), fun i => MvPolynomial.X i, X_mem, base_irr.trans_le Ideal.le_radical⟩
  suffices ∀ g ≥ j, ∀ p, 𝔅.mod.KoszulExact T.form p g from
    ((Mod.regular_iff T (ordinary_space k _).polarises).2 fun n => this (j + n • 1) (by simp)).good
  intro g l p c hc z
  have hom (i) (x : 𝔅.B) : R.hom ((T.form i).val • x) = ![1, w] i * R.hom x := by
    rw [Algebra.smul_def, map_mul]; exact congrArg (· * _) (R.hom_coord i)
  have mem (i) {j : ℤ} {x : 𝔅.B} (h : x ∈ 𝔅.deg j) : (T.form i).val • x ∈ 𝔅.deg (j + 1 : ℤ) := 𝔅.mod.smul_mem' (X_mem i) h (add_comm 1 j)
  have m (U : Finset (Fin 2)) {j : ℤ} (e : g + ∑ _ ∈ U, 1 = j) : c U ∈ 𝔅.deg j := e ▸ hc.mem U
  have e : R.hom (c {1}) = w * R.hom (c {0}) := by
    simpa [Koszul.d_apply, Koszul.sign, hom, add_neg_eq_zero, Finset.erase_insert_of_ne, -System.form_val] using congr(R.hom ($z {0, 1}))
  have x := sat g _ (e ▸ R.mem (m {1} (by simp)))
  obtain ⟨a, ha, hb⟩ := large (g + 1) (by omega) _ (R.mem (m {0, 1} (by simp [add_assoc])))
  refine ⟨fun U => if U = ∅ then R.lift g (R.hom (c {0})) else if U = {0} then -R.lift (g + 1) a else R.lift (g + 1) (R.hom (c {0, 1}) - w * a), funext fun U => ?_⟩
  obtain rfl | rfl | rfl | rfl : U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} := by revert U; decide
  · refine R.eq (zero_mem _) (m ∅ rfl) ?_
    simpa [Koszul.d_apply, Koszul.sign, hom, -System.form_val] using congr(R.hom ($z {0})).symm
  · simpa [Koszul.d_apply, Koszul.sign, -System.form_val] using R.eq (mem 0 (R.lift_mem g _)) (m {0} (by simp)) (by rw [hom, R.hom_lift x]; simp)
  · simpa [Koszul.d_apply, Koszul.sign, -System.form_val] using R.eq (mem 1 (R.lift_mem g _)) (m {1} (by simp)) (by rw [hom, R.hom_lift x]; simp [e])
  · simpa [Koszul.d_apply, Koszul.sign, Finset.erase_insert_of_ne, -System.form_val] using
      R.eq (add_mem (mem 0 (R.lift_mem (g + 1) (R.hom (c {0, 1}) - w * a))) (mem 1 (R.lift_mem (g + 1) a))) (m {0, 1} (by simp [add_assoc]))
        (by rw [map_add, hom, hom, R.hom_lift ha, R.hom_lift hb]; simp)

theorem good_of_bijOn {X Y : Variety k} (f : Map Y X) (hf : X.irr.map f.ring ≤ Y.irr.radical) {M : X.Mod} {P : Y.Mod} {F : X.G → Set S} (φ : M →+ S) (ψ : P →+ S)
    (hφ : ∀ g, Set.BijOn φ (M.deg g) (F g)) (hψ : ∀ g, Set.BijOn ψ (P.deg (f.deg g)) (F g))
    (smul : ∀ (a : X.A) m p, ψ p = φ m → ψ (f.ring a • p) = φ (a • m)) {g} (good : P.Good (f.deg g)) : M.Good g := by
  choose v mem e using fun g (m : M.deg g) => (hψ g).2.2 ((hφ g).1 m.2)
  let u₀ := M.addOfParts fun g => .mk' (v g) fun a b => (hψ g).2.1 (mem ..) (add_mem (mem ..) (mem ..)) (by simp [e])
  have H {g m} (h : m ∈ M.deg g) : u₀ m ∈ P.deg (f.deg g) ∧ ψ (u₀ m) = φ m := by rw [Mod.addOfParts_apply _ h]; exact ⟨mem .., e ..⟩
  let u := M.linearOf f.ring u₀ fun g h a ha m hm => (hψ _).2.1 (H (M.smul_mem ha hm)).1 (P.smul_mem' (f.map_mem ha) (H hm).1 (map_add ..).symm)
    ((H (M.smul_mem ha hm)).2.trans (smul _ _ _ (H hm).2).symm)
  have hu (g) : Set.BijOn u (M.deg g) (P.deg (f.deg g)) := ⟨fun _ h => (H h).1,
    fun _ a _ b e => (hφ g).2.1 a b ((H a).2.symm.trans ((congrArg ψ e).trans (H b).2)),
    fun _ h => let ⟨m, a, e⟩ := (hφ g).2.2 ((hψ g).1 h); ⟨m, a, (hψ g).2.1 (H a).1 h ((H a).2.trans e)⟩⟩
  have B (i) := f.mapH_bijOn hf u hu i g
  refine ⟨⟨fun _ => M.toH.map_mem, fun _ a _ b e => (hu g).2.1 a b (good.1.2.1 ((hu g).1 a) ((hu g).1 b) ?_), fun c h => ?_⟩,
    fun i => eq_bot_iff.2 fun c h => (B _).2.1 h (zero_mem _) (((good.2 i).le ((B _).1 h)).trans (map_zero _).symm)⟩
  · rw [← f.mapH_toH, e, f.mapH_toH]
  · obtain ⟨m, a, e⟩ := (good.1.comp (hu g)).2.2 ((B 0).1 h)
    exact ⟨m, a, (B 0).2.1 (M.toH.map_mem a) h ((f.mapH_toH ..).trans e)⟩

theorem Rees.good_tensor {𝔅 : (base k r).Alg} {𝔅₁ : (base k r₁).Alg} {𝔅₂ : (base k r₂).Alg} {F₁ : ℤ → Submodule k S₁} {F₂ : ℤ → Submodule k S₂} {t t₁ t₂}
    (R : Rees 𝔅 (fun j => .map₂ (TensorProduct.mk k _ _) (F₁ j) (F₂ j)) t) (R₁ : Rees 𝔅₁ F₁ t₁) (R₂ : Rees 𝔅₂ F₂ t₂)
    (π : Fin (r + 1) → Option (Fin (r₁ + 1) × Fin (r₂ + 1))) (onto : ∀ x, ∃ i, π i = some x) (ht : ∀ i, t i = (π i).elim 0 fun x => t₁ x.1 ⊗ₜ t₂ x.2)
    (h₁ : 𝔅₁.mod.Good j) (h₂ : 𝔅₂.mod.Good j) : 𝔅.mod.Good j := by
  let X₁ := base k r₁
  let X₂ := base k r₂
  obtain ⟨P, ⟨μ⟩⟩ : ∃ P, Nonempty (IsBox 𝔅₁.mod 𝔅₂.mod P) := 
    ⟨𝔅₁.mod.box 𝔅₂.mod, ⟨Mod.boxEquiv .., Mod.toBox_smul_left _ _, Mod.toBox_smul_right _ _, Mod.toBox_mem _ _⟩⟩
  let v (x : Fin (r₁ + 1) × Fin (r₂ + 1)) := (X₁.fst X₂).ring (MvPolynomial.X x.1) * (X₁.snd X₂).ring (MvPolynomial.X x.2)
  let T : (X₁.prod X₂).System (Fin (r + 1)) := ⟨((1 : ℤ), (1 : ℤ)), fun i => (π i).elim 0 v, fun i => by
    cases π i
    exacts [zero_mem _, (X₁.prod X₂).mul_mem ((X₁.fst X₂).map_mem (X_mem _)) ((X₁.snd X₂).map_mem (X_mem _)) rfl], by
    change X₁.irr.map (X₁.fst X₂).ring * X₂.irr.map (X₁.snd X₂).ring ≤ _
    rw [base_irr, base_irr, Ideal.map_span, Ideal.map_span, Ideal.span_mul_span, Ideal.span_le]
    rintro _ ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, _, ⟨_, ⟨b, rfl⟩, rfl⟩, rfl⟩
    exact Ideal.le_radical (Ideal.subset_span ((onto (a, b)).imp fun i e => congrArg (Option.elim · 0 v) e))⟩
  have d (j : ℤ) : T.map.deg j = (j, j) := Prod.ext (mul_one j) (mul_one j)
  let ψ := TensorProduct.map R₁.hom.toLinearMap R₂.hom.toLinearMap ∘ₗ μ.equiv.symm.toLinearMap
  have hψ (a b) : ψ (μ.equiv (a ⊗ₜ b)) = R₁.hom a ⊗ₜ R₂.hom b := by simp [ψ]
  refine good_of_bijOn T.map ?_ (M := 𝔅.mod) (P := P) R.hom.toAddMonoidHom ψ.toAddMonoidHom R.bijOn (fun (j : ℤ) => ?_) (fun a m p e => ?_) (d j ▸ μ.good h₁ h₂)
  · rw [base_irr, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ((ordinary_space k _).polarises.prod (ordinary_space k _).polarises).irrelevant one_pos (T.map.map_mem (X_mem i))
  · rw [d]
    have e : ψ ∘ₗ (P.deg (j, j)).subtype ∘ₗ (μ.part j j).toLinearMap =
        TensorProduct.mapIncl (F₁ j) (F₂ j) ∘ₗ (TensorProduct.congr (R₁.equiv j) (R₂.equiv j)).toLinearMap :=
      TensorProduct.ext' fun a b => (congrArg ψ (μ.part_tmul a b)).trans (hψ ..)
    let E := (μ.part j j).symm ≪≫ₗ TensorProduct.congr (R₁.equiv j) (R₂.equiv j)
    replace e (x : P.deg (j, j)) : ψ x = TensorProduct.mapIncl (F₁ j) (F₂ j) (E x) :=
      congr(ψ ($((μ.part j j).apply_symm_apply x)).1).symm.trans congr($e ((μ.part j j).symm x))
    rw [← TensorProduct.range_mapIncl]
    exact ⟨fun x h => ⟨_, (e ⟨x, h⟩).symm⟩, fun x a y b h => congrArg Subtype.val <| E.injective <|
      Flat.tensorProduct_mapIncl_injective_of_right _ _ ((e ⟨x, a⟩).symm.trans (h.trans (e ⟨y, b⟩))),
      fun _ ⟨x, h⟩ => ⟨_, (E.symm x).2, (e _).trans (by rw [E.apply_symm_apply, h])⟩⟩
  · have one (i p) : ψ (T.val i • p) = t i * ψ p := by
      rw [ht]
      change ψ ((π i).elim 0 v • p) = _
      obtain _ | x := π i
      · simp
      obtain ⟨p, rfl⟩ := μ.equiv.surjective p
      refine p.inductionOn (fun a b => ?_) (by simp +contextual only [map_add, smul_add, mul_add, implies_true])
      simp only [Option.elim, v]
      rw [mul_smul, ← μ.smul_right, ← μ.smul_left, hψ, hψ, Algebra.TensorProduct.tmul_mul_tmul, ← R₁.hom_coord, ← R₂.hom_coord, ← map_mul, ← map_mul]
      exact congr(R₁.hom $(Algebra.smul_def ..) ⊗ₜ R₂.hom $(Algebra.smul_def ..))
    have (a : MvPolynomial (Fin (r + 1)) k) : ψ (a.aeval T.val • p) = a.aeval t * ψ p := by
      induction a using MvPolynomial.induction_on with
      | C c => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, algebraMap_smul, map_smul, Algebra.smul_def]
      | add a b ha hb => simp only [map_add, add_smul, add_mul, ha, hb]
      | mul_X a i h => rw [mul_comm a, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, mul_smul, one, h, mul_assoc]
    refine (this a).trans (show _ = R.hom (a • m) from ?_)
    rw [Algebra.smul_def, map_mul, R.hom_algebraMap]
    exact congrArg _ e

variable [NeZero q] {w b : S} {𝔖 : (base k 5).Alg}

variable (k q) in
theorem Herm.exists_good : ∃ (𝔅 : (base k 1).Alg) (_ : Rees 𝔅 (Herm.F k q) ![1, Herm.y k q]), ∀ j ≥ (q : ℤ), 𝔅.mod.Good j := by
  obtain ⟨𝔅, ⟨R⟩⟩ := exists_rees (F := Herm.F k q) (t := ![1, Herm.y k q]) (Fin.forall_fin_two.2 ⟨Herm.one_mem zero_le_one, Herm.y_mem⟩)
  exact ⟨𝔅, R, fun j l => R.good_line (fun _ _ => Herm.saturated.1) fun i h _ => Herm.large (le_trans l h)⟩

theorem Rees.good_segre {𝔅 : (base k 2).Alg} (R : Rees 𝔖 (segre q F) (segreCoord k q w b)) (R₁ : Rees 𝔅 F ![1, w, b]) (l : q ≤ j) (h : 𝔅.mod.Good j) :
    𝔖.mod.Good j :=
  let ⟨_, R₂, g⟩ := Herm.exists_good k q
  R.good_tensor R₁ R₂ ![some (0, 0), some (0, 1), some (1, 0), some (1, 1), some (2, 0), some (2, 1)] (by decide) (fun i => by fin_cases i <;> rfl) h (g j l)

theorem Rees.good_curve [SetLike.GradedMonoid F] (R : Rees 𝔖 (segre q F) (segreCoord k q w 0)) (one : 1 ∈ F 1) (hw : w ∈ F 1) (l : q ≤ j)
    (sat : ∀ j f, w * f ∈ F (j + 1) → f ∈ F j) (large : ∀ i ≥ j, ∀ f ∈ F (i + 1), ∃ g ∈ F i, f - w * g ∈ F i) : 𝔖.mod.Good j := by
  obtain ⟨_, R₂, g⟩ := Herm.exists_good k q
  obtain ⟨𝔅, ⟨R₁⟩⟩ := exists_rees (F := F) (t := ![1, w]) (Fin.forall_fin_two.2 ⟨one, hw⟩)
  exact R.good_tensor R₁ R₂ ![some (0, 0), some (0, 1), some (1, 0), some (1, 1), none, none] (by decide)
    (fun i => by fin_cases i <;> simp [segreCoord, Algebra.TensorProduct.one_def]) (R₁.good_line sat large) (g j l)

end ArthurParameters.Spectator
