import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.LocalDensity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Density.Coefficients
noncomputable section
namespace ArtinSoluble.L.CharacterCase.CharacterDensity
open C C.Mix Filter
open PadicHodge (Qp)

def near {X F : Type} [Field F] (R : Subring (X → F)) (x : X) : Subring (X → F) where
  carrier := {f | ∃ m ∈ R, m x ≠ 0 ∧ m * f ∈ R}
  one_mem' := ⟨1, one_mem _, by simp⟩
  zero_mem' := ⟨1, one_mem _, by simp⟩
  neg_mem' := by simp
  mul_mem' := fun ⟨m, a, b, c⟩ ⟨n, d, e, f⟩ => ⟨m * n, mul_mem a d, mul_ne_zero b e, by rw [mul_mul_mul_comm]; exact mul_mem c f⟩
  add_mem' := fun ⟨m, a, b, c⟩ ⟨n, d, e, f⟩ => ⟨m * n, mul_mem a d, mul_ne_zero b e, by convert add_mem (mul_mem d c) (mul_mem a f) using 1; ring⟩

def lim {ι : Type 1} {A : Type} [CommRing A] (l : Filter ι) (R : ι → Subring A) : Subring A where
  carrier := {f | ∀ᶠ i in l, f ∈ R i}
  one_mem' := by simp
  zero_mem' := by simp
  neg_mem' := by simp
  mul_mem' a b := (Eventually.and a b).mono fun _ h => mul_mem h.1 h.2
  add_mem' a b := (Eventually.and a b).mono fun _ h => add_mem h.1 h.2

variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {𝒢 H Q W : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢]
  [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W]
  [CommGroup Q] [TopologicalSpace Q] [IsFiniteZpModule p Q] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H]
  (A : Rec.Ab K 𝒢) {a : ℕ} {s : Bool → Fin a → PadicAbsoluteGaloisGroup₂ p} (φ : 𝒢 →ₜ* H)

variable (W a) in
inductive Gen : (Rec.Char p H × (Fin a → commutator K.fixingSubgroup →₀ Qp p) → 𝕌 p) → Prop
  | const (y : Qp p) : Gen fun _ => Mix.emb y
  | meas (y : Iwasawa W H) : Gen fun x => atPt W x.1 y
  | form (i : Fin a) (h : _) : IsUniversalCharCocycle A h → Gen fun x => Mix.emb (Gal.val (x.2 i) fun g => at₀ (x.1.comp φ) (h g.1))

theorem spread (hp : 7 ≤ p) (hs : IsList K s) (z : P.Roots p) (t : Bool) (q : H →ₜ* Q) (inj : ∀ g, q (φ g) = 1 → IsOfFinOrder g)
    (θ : Rec.Char p H) {k} (hθ : Rec.HasIntegerWeights (Rec.Char.on (θ.comp φ) A.art) k) (hk : ∀ i, 1 ≤ k (Rec.emb K (s t i)))
    {f} (hf : f ∈ Subring.closure {f | Gen W A a φ f})
    (van : ∀ ξ : Rec.Char p Q, IsOfFinOrder ξ → ∀ (e : Fin a → PadicAbsoluteGaloisGroup₂ p → ℂ_[p]) (c : Fin a → commutator K.fixingSubgroup →₀ Qp p),
      (∀ i, Rec.IsExp K z (A.toGal ((θ * ξ.comp q).comp φ)) (s t i) (k (Rec.emb K (s t i))) (e i)) →
      (∀ i l, (c i).sum (fun g x => x • e l g.1.1) = 0) → f (θ * ξ.comp q, c) = 0) (c) : f (θ, c) = 0 := by
  obtain ⟨D, _, _, _, _, π, ji⟩ : ∃ (D : Type) (_ : CommGroup D) (_ : TopologicalSpace D) (_ : IsFiniteZpModule p D) (_ : Fintype D) (π : 𝒢 →ₜ* D),
      Function.Injective ((q.comp φ).prod π) := by
    obtain ⟨n, e, h⟩ := IsFiniteZpModule.exists_equiv (p := p) 𝒢
    refine ⟨CommGroup.torsion 𝒢, inferInstance, inferInstance, inferInstance, .ofFinite _, (ContinuousMonoidHom.fst _ _).comp ⟨e.toMonoidHom, e.continuous⟩,
      (injective_iff_map_eq_one _).2 fun g o => ?_⟩
    exact (congrArg (·.1.1) (e.symm_apply_eq.1 (h ⟨g, inj g (congrArg Prod.fst o)⟩))).trans (congrArg (·.2.1) o)
  set j := (q.comp φ).prod π
  obtain ⟨η, hη, -⟩ := Chars.exists_extend_of_injective ji (θ.comp φ)
  let X := Rec.Char p (Q × D) × (Fin a → commutator K.fixingSubgroup →₀ Qp p)
  let ev (E : Ext p) : MvPolynomial (Fin a × {h // IsUniversalCharCocycle A h}) (Iwasawa E.R (Q × D)) →+* X → 𝕌 p := Pi.ringHom fun x =>
    MvPolynomial.eval₂Hom (atPt E.R x.1).toRingHom fun i => Mix.emb (Gal.val (x.2 i.1) fun g => at₀ (x.1.comp j) (i.2.1 g.1))
  let R := lim (large p W) fun E => (ev E).range
  have mem : ∀ f : _ → 𝕌 p, (∀ᶠ E in large p W, ∃ y, ∀ χ : Rec.Char p (Q × D), atPt E.R χ y = f χ) → (fun x : X => f x.1) ∈ R := fun f h =>
    h.mono fun E ⟨y, e⟩ => ⟨.C y, funext fun x => (MvPolynomial.eval₂_C ..).trans (e _)⟩
  let up (χ : Rec.Char p (Q × D)) := θ * ((χ / η).comp (.inl Q D)).comp q
  obtain ⟨b, bR, b0, br⟩ : ∃ b ∈ R, b (η, c) ≠ 0 ∧ ∀ x, b x = 0 ∨ (up x.1).comp φ = x.1.comp j := by
    have e : ∀ χ : Rec.Char p (Q × D), η⁻¹ * χ.comp (.id _) = χ / η := fun χ => inv_mul_eq_div _ _
    refine ⟨_, mem _ (large_twist η⁻¹ (.id _) (∑ d : D, Iwasawa.of W (1, d))), ?_, fun x => or_iff_not_imp_left.2 fun n => ?_⟩
    · simp only [e, div_self', map_sum, atPt_of]; simp
    simp only [e, map_sum, atPt_of] at n
    have := not_imp_comm.1 (sum_hom_units_eq_zero (Mix.emb.toMonoidHom.comp ((Units.coeHom _).comp ((x.1 / η).comp (.inr Q D)).toMonoidHom))) n
    refine ContinuousMonoidHom.ext fun g => ?_
    have o : (x.1 / η) (1, π g) = 1 := Units.ext (Mix.emb.injective ((DFunLike.congr_fun this (π g)).trans Mix.emb.map_one.symm))
    show θ.comp φ g * (x.1 / η) (q (φ g), 1) = _
    rw [← hη, ← mul_one ((x.1 / η) _), ← o, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
    exact mul_div_cancel (η (j g)) (x.1 (j g))
  obtain ⟨m, -, m0, mR⟩ : (fun x : X => f (up x.1, x.2)) ∈ near R (η, c) := by
    refine (Subring.closure_le (t := (near R (η, c)).comap (Pi.ringHom fun x : X => Pi.evalRingHom (fun _ => 𝕌 p) (up x.1, x.2)))).2 ?_ hf
    have le : ∀ f ∈ R, f ∈ near R (η, c) := fun f h => ⟨1, one_mem _, one_ne_zero, mul_mem (one_mem _) h⟩
    have cs : ∀ y, ‖y‖ ≤ 1 → (fun _ => Mix.emb y) ∈ R := fun y h => mem (fun _ => Mix.emb y)
      ((large_mem W h).mono fun E ⟨r, e⟩ => ⟨_, fun χ => (AlgHom.commutes _ r).trans e⟩)
    rintro _ (y | y | ⟨i, h, co⟩)
    · obtain l | l := le_total ‖y‖ 1
      · exact le _ (cs y l)
      have y0 := norm_pos_iff.1 (one_pos.trans_le l)
      refine ⟨_, cs y⁻¹ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ l), by simpa, ?_⟩
      convert R.one_mem using 1; funext x; show Mix.emb y⁻¹ * Mix.emb y = 1; simp [y0]
    · have := le _ (mem _ (large_twist (θ / η.comp (.comp (.inl Q D) q)) (.comp (.inl Q D) q) y))
      simp only [mul_comm_div] at this; exact this
    · refine ⟨b, bR, b0, ?_⟩
      have : (fun x : X => Mix.emb (Gal.val (x.2 i) fun g => at₀ (x.1.comp j) (h g.1))) ∈ R :=
        show ∀ᶠ E in large p W, _ ∈ (ev E).range from .of_forall fun E => ⟨.X (i, ⟨h, co⟩), funext fun x => MvPolynomial.eval₂_X ..⟩
      convert mul_mem bR this using 1
      exact funext fun x => mul_eq_mul_left_iff.2 ((br x).symm.imp_left fun e => by dsimp only; rw [← e]; rfl)
  obtain ⟨E, Φ, e⟩ := Eventually.exists (f := large p W) (R.mul_mem bR mR)
  have := (congrFun e (η, c)).symm.trans (dense_local A hp hs z t j (fun g o => inj g (congrArg Prod.fst o)) (h := Subtype.val) Subtype.property Φ η
    (by rwa [hη]) hk (fun χ fin x c ex kill F hF => ?_) η c (atPt _ η) (atPt_of _ η))
  · have : f (θ * ((η / η).comp (.inl Q D)).comp q, c) = 0 := (mul_eq_zero_iff_left m0).1 ((mul_eq_zero_iff_left b0).1 this)
    rw [div_self'] at this; rw [← mul_one θ]; exact this
  rw [eq_atPt χ F hF]
  refine (congrFun e (χ, c)).trans (mul_eq_zero.2 ((br _).imp_right fun u => mul_eq_zero_of_right _ (van _ ?_ x c ?_ kill)))
  · exact PointsOnArcs.fin_iff.2 ((PointsOnArcs.fin_iff.1 fin).imp fun n h => ⟨h.1, fun g => h.2 _⟩)
  · rwa [u]

end ArtinSoluble.L.CharacterCase.CharacterDensity
