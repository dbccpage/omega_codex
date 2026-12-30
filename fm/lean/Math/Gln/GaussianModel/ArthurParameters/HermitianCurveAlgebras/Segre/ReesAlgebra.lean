import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.Segre.HermitianCurve

namespace ArthurParameters.Spectator

open RamanujanBound Variety Function Module Filter
open scoped TensorProduct DirectSum

noncomputable section

variable {k S : Type} [Field k] {r q : ℕ} [CommRing S] [Algebra k S] {F : ℤ → Submodule k S} {t : Fin (r + 1) → S} {𝔅 : (base k r).Alg} {j : ℤ}

theorem X_mem (i : Fin (r + 1)) : MvPolynomial.X i ∈ (base k r).deg (1 : ℤ) := MvPolynomial.isWeightedHomogeneous_X k _ i

theorem coord_mem (i : Fin (r + 1)) : coord 𝔅 i ∈ 𝔅.deg (1 : ℤ) := 𝔅.algebraMap_mem (X_mem i)

theorem base_irr : (base k r).irr = Ideal.span (.range fun i => (MvPolynomial.X i : (base k r).A)) :=
  show ∏ _ : Unit, Ideal.span (MvPolynomial.X (R := k) (σ := Fin (r + 1)) '' .univ) = _ by simp

theorem exists_rees [SetLike.GradedMonoid F] (ht : ∀ i, t i ∈ F 1) : ∃ 𝔅 : (base k r).Alg, Nonempty (Rees 𝔅 F t) := by
  let B := ⨁ j, F j
  let of (j : ℤ) : F j →ₗ[k] B := DirectSum.lof k ℤ (fun j => F j) j
  let deg (j : ℤ) := (of j).range
  have monoid : SetLike.GradedMonoid deg := {
    one_mem := LinearMap.mem_range.2 ⟨⟨1, SetLike.one_mem_graded F⟩, rfl⟩
    mul_mem := by rintro i j _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, (DirectSum.of_mul_of (A := fun j => F j) a b).symm⟩ }
  have internal : DirectSum.IsInternal deg := by
    refine isInternal_of_proj (k := k) (M := B) (Submodule.eq_top_iff'.2 fun x => ?_) fun g => ⟨(of g ∘ₗ DirectSum.component k ℤ (fun j => F j) g).toAddMonoidHom, ?_⟩
    · exact DirectSum.induction_on x (zero_mem _) (fun j v => Submodule.mem_iSup_of_mem j (LinearMap.mem_range_self (of j) v)) fun _ _ => add_mem
    · rintro h _ ⟨v, rfl⟩
      obtain rfl | n := eq_or_ne h g
      · exact (congrArg (of h) (DirectSum.component.lof_self k (M := fun j => F j) h v)).trans (ite_eq_left rfl).symm
      · exact (congrArg (of g) (DirectSum.of_eq_of_ne (β := fun j => F j) h g v n.symm)).trans (by simp [n])
  let G : GradedAlgebra deg := gradedOf (k := k) (A := B) ⟨monoid, internal⟩
  let Y : Variety k := { G := ℤ, A := B, deg, irr := ⊥, irr_fg := Submodule.fg_bot, irr_homog := .bot _ }
  let φ := MvPolynomial.aeval (R := k) fun i => of 1 ⟨t i, ht i⟩
  have e (j) (x : F j) : DirectSum.coeAlgHom F (of j x) = x := DirectSum.coeAlgHom_of F j x
  let _ : Algebra (base k r).A B := φ.toRingHom.toAlgebra
  refine ⟨{ B, deg := deg, graded := by exact G, tower := .of_algebraMap_eq fun c => (φ.commutes c).symm
            algebraMap_mem := fun h => by exact aeval_mem (X := Y) (w := fun _ => 1) (.id ℤ) (fun i => ⟨⟨t i, ht i⟩, rfl⟩) h }, ⟨DirectSum.coeAlgHom F, fun j => ⟨?_, ?_, ?_⟩, fun i => ?_⟩⟩
  · rintro _ ⟨x, rfl⟩; exact (congrArg (· ∈ F j) (e j x)).mpr x.2
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h; exact congrArg _ (Subtype.ext ((e j x).symm.trans (h.trans (e j y))))
  · exact fun x h => ⟨_, ⟨⟨x, h⟩, rfl⟩, e ..⟩
  · exact (congrArg (DirectSum.coeAlgHom F) (MvPolynomial.aeval_X _ i : φ _ = _)).trans (e ..)

namespace Rees

variable (R : Rees 𝔅 F t) {x y : 𝔅.B} {f : S}

theorem mem (h : x ∈ 𝔅.deg j) : R.hom x ∈ F j := (R.bijOn j).1 h

theorem eq (hx : x ∈ 𝔅.deg j) (hy : y ∈ 𝔅.deg j) (e : R.hom x = R.hom y) : x = y := (R.bijOn j).2.1 hx hy e

theorem exists_lift (j : ℤ) (f : S) : ∃ x ∈ 𝔅.deg j, f ∈ F j → R.hom x = f := by
  by_cases h : f ∈ F j
  exacts [((R.bijOn j).2.2 h).imp fun _ e => ⟨e.1, fun _ => e.2⟩, ⟨0, zero_mem _, (absurd · h)⟩]

def lift (j : ℤ) (f : S) : 𝔅.B := (R.exists_lift j f).choose

theorem lift_mem (j : ℤ) (f : S) : R.lift j f ∈ 𝔅.deg j := (R.exists_lift j f).choose_spec.1

theorem hom_lift (h : f ∈ F j) : R.hom (R.lift j f) = f := (R.exists_lift j f).choose_spec.2 h

theorem hom_algebraMap (a : (base k r).A) : R.hom (algebraMap _ _ a) = MvPolynomial.aeval (R := k) t a :=
  AlgHom.congr_fun (MvPolynomial.algHom_ext (f := R.hom.comp (IsScalarTower.toAlgHom k (base k r).A 𝔅.B)) (g := MvPolynomial.aeval t)
    fun i => (R.hom_coord i).trans (MvPolynomial.aeval_X ..).symm) a

include R

theorem comm (x y : 𝔅.B) : x * y = y * x := by
  refine 𝔅.mod.induction (P := fun x : 𝔅.B => x * y = y * x) (fun i x hx => ?_) (by simp +contextual [add_mul, mul_add]) x
  refine 𝔅.mod.induction (P := fun y : 𝔅.B => x * y = y * x) (fun j y hy => ?_) (by simp +contextual [add_mul, mul_add]) y
  exact R.eq (SetLike.mul_mem_graded (A := 𝔅.deg) hx hy) (add_comm j i ▸ SetLike.mul_mem_graded (A := 𝔅.deg) hy hx) (by rw [map_mul, map_mul, mul_comm])

theorem eq_bot (h : F j = ⊥) : 𝔅.deg j = ⊥ := eq_bot_iff.2 fun _ m => R.eq m (zero_mem _) ((h.le (R.mem m)).trans (map_zero _).symm)

def equiv (j : ℤ) : 𝔅.deg j ≃ₗ[k] F j := .ofBijective (R.hom.toLinearMap.restrict fun _ => R.mem) (R.bijOn j).bijective

theorem finite (neg : ∀ j < 0, F j = ⊥) (fg : ∀ j, (F j).FG) (large : ∀ᶠ j in atTop, F (j + 1) ≤ ⨆ i, (F j).map (.mulLeft k (t i))) :
    Module.Finite (base k r).A 𝔅.B := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 large
  obtain ⟨s, hs⟩ := Submodule.fg_finset_sup (Finset.Icc 0 n) (fun j : ℤ => 𝔅.deg j) fun j _ =>
    have := Module.Finite.iff_fg.2 (fg j); Module.Finite.iff_fg.1 (.equiv (R.equiv j).symm)
  let W := Submodule.span (base k r).A (s : Set 𝔅.B)
  have low (j : ℤ) (l : j ≤ n) : ∀ x ∈ 𝔅.deg j, x ∈ W := fun x m => by
    obtain h | h := lt_or_ge j 0
    · rw [show x = 0 from (R.eq_bot (neg j h)).le m]; exact zero_mem _
    · exact Submodule.span_le_restrictScalars k _ _ (hs.ge (Finset.le_sup (f := fun j : ℤ => 𝔅.deg j) (Finset.mem_Icc.2 ⟨h, l⟩) m))
  suffices ∀ j : ℤ, ∀ x ∈ 𝔅.deg j, x ∈ W from ⟨s, Submodule.eq_top_iff'.2 (𝔅.mod.induction this fun _ _ => add_mem)⟩
  refine fun j => (le_total j n).elim (low j) fun l => ?_
  induction j, l using Int.leInduction with
  | base => exact low n le_rfl
  | succ j l ih =>
    intro x m
    suffices R.hom x ∈ (𝔅.deg (j + 1 : ℤ) ⊓ W.restrictScalars k).map R.hom.toLinearMap from let ⟨y, h, e⟩ := this; R.eq h.1 m e ▸ h.2
    refine (hn j l).trans (iSup_le fun i => ?_) (R.mem m)
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨_, ⟨𝔅.mod.smul_mem' (X_mem i) (R.lift_mem j f) (add_comm 1 j), W.smul_mem _ (ih _ (R.lift_mem j f))⟩, ?_⟩
    rw [AlgHom.toLinearMap_apply, Algebra.smul_def, map_mul, R.hom_lift hf]
    exact congrArg (· * f) (R.hom_coord i)

end Rees

theorem tmul_mem_segre {f : S} {g} (hf : f ∈ F j) (hg : g ∈ Herm.F k q j) : f ⊗ₜ g ∈ segre q F j := Submodule.apply_mem_map₂ (TensorProduct.mk k _ _) hf hg

instance [SetLike.GradedMonoid F] : SetLike.GradedMonoid (segre q F) where
  one_mem := tmul_mem_segre (SetLike.one_mem_graded _) (SetLike.one_mem_graded _)
  mul_mem i j f g hf hg := (Submodule.map₂_le (r := (segre q F (i + j)).comap (.mulRight k g))).2 (fun a ha b hb =>
    (Submodule.map₂_le (r := (segre q F (i + j)).comap (.mulLeft k (a ⊗ₜ b)))).2 (fun c hc d hd => by
      simpa using tmul_mem_segre (SetLike.mul_mem_graded ha hc) (SetLike.mul_mem_graded hb hd)) hg) hf

theorem segreCoord_mem {w b : S} (one : 1 ∈ F 1) (hw : w ∈ F 1) (hb : b ∈ F 1) (i) : segreCoord k q w b i ∈ segre q F 1 := by
  fin_cases i <;> exact tmul_mem_segre (by assumption) (by first | exact Herm.y_mem | exact Herm.one_mem zero_le_one)

theorem segre_neg (h : j < 0) : segre q F j = ⊥ := by simp [segre, Herm.neg h]

theorem Rees.finite_segre [NeZero q] {w b : S} {𝔅 : (base k 5).Alg} (R : Rees 𝔅 (segre q F) (segreCoord k q w b)) (fg : ∀ j, (F j).FG)
    (large : ∀ᶠ j in atTop, ∀ f ∈ F (j + 1), ∃ g ∈ F j, f - w * g ∈ F j) : Module.Finite (base k 5).A 𝔅.B := by
  refine R.finite (fun _ => segre_neg) (fun j => (fg j).map₂ _ (Herm.fg j)) ?_
  filter_upwards [large, eventually_ge_atTop (q : ℤ)] with j h l
  refine Submodule.map₂_le.2 fun f hf g hg => ?_
  obtain ⟨f', a, a'⟩ := h f hf
  obtain ⟨g', c, c'⟩ := Herm.large l hg
  have (i) {f g} (hf : f ∈ F j) (hg : g ∈ Herm.F k q j) : segreCoord k q w b i * f ⊗ₜ g ∈ ⨆ i, (segre q F j).map (.mulLeft k (segreCoord k q w b i)) :=
    Submodule.mem_iSup_of_mem i ⟨_, tmul_mem_segre hf hg, rfl⟩
  convert add_mem (add_mem (this 0 a' c') (this 1 a' c)) (add_mem (this 2 a c') (this 3 a c)) using 1
  simp [segreCoord, TensorProduct.sub_tmul, TensorProduct.tmul_sub, mul_sub]

end

end ArthurParameters.Spectator
