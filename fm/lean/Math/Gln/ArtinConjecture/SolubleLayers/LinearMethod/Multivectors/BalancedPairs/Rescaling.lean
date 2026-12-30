import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.LocalDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.Analytic
noncomputable section
namespace ArtinSoluble.L.Multivectors.BalancedPairs
open Filter Topology Chars Function
variable {p : ℕ} [Fact p.Prime] {N : ℕ} {C A G V : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
  [Fintype V] {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)]

variable (C) in
theorem exists_sq [CharZero C] [IsAlgClosed C] [FiniteDimensional C A] [IsLocalRing A] (x : Aˣ) : ∃ k : A, k ^ 2 = x := by
  have := IsArtinianRing.of_finite C A
  obtain ⟨c, e⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := C) (K := A ⧸ IsLocalRing.maximalIdeal A)).2 (Ideal.Quotient.mk _ x.1)
  obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
  have c0 : c ≠ 0 := by rintro rfl; exact (x.isUnit.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A))).ne_zero (by simp [← e])
  obtain ⟨r, h, -⟩ := HenselianRing.is_henselian (I := IsLocalRing.maximalIdeal A) _ (Polynomial.monic_X_pow_sub_C x.1 two_ne_zero) (algebraMap C A c)
    (by simp [← Ideal.Quotient.eq_zero_iff_mem, ← e, -IsLocalRing.mem_maximalIdeal])
    (.map _ (by simpa [one_add_one_eq_two, map_ofNat] using (mul_ne_zero two_ne_zero c0).isUnit.map (algebraMap C A)))
  exact ⟨r, by simpa [sub_eq_zero] using h⟩

theorem all_places {δ : Blocks N A K} {z : Multi δ} (alt : Alt z) {a b : V → A} (x y : Position δ)
    (h : ∀ v (z : Multi₁ (δ v)), Alt₁ z → a v * z (x ⟨v, ·⟩) = b v * z (y ⟨v, ·⟩)) : (∏ v, a v) * z x = (∏ v, b v) * z y := by
  have := Classical.decEq V
  let X (v) := ∀ j : Fin N × Fin (half (K v)), Blk.H (δ v j.1)
  let un (B : ∀ v, X v) : Position δ := fun a => B a.1 a.2
  have one (B : ∀ v, X v) (v) : a v * z (un (update B v (x ⟨v, ·⟩))) = b v * z (un (update B v (y ⟨v, ·⟩))) := by
    have up (_ : DecidableEq (Fin N × Fin (half (K v)))) (C : X v) (j m) : un (update B v (update C j m)) = update (un (update B v C)) ⟨v, j⟩ m := by
      refine eq_update_iff.2 ⟨by simp [un], fun ⟨w, i⟩ n => ?_⟩
      obtain rfl | h := eq_or_ne w v
      · simp [un, show i ≠ j by simpa using n]
      · simp [un, h]
    exact h v
      { toFun C := z (un (update B v C))
        map_update_add' := by intros; simp only [up]; exact z.map_update_add ..
        map_update_smul' := by intros; simp only [up]; exact z.map_update_smul .. }
      fun C i j j' n e => alt _ v i j j' n (by simpa [un] using e)
  have all (s : Finset V) : (∏ v ∈ s, a v) * z (un (s.piecewise (fun v j => x ⟨v, j⟩) fun v j => y ⟨v, j⟩)) = (∏ v ∈ s, b v) * z y := by
    induction s using Finset.induction with
    | empty => rw [Finset.piecewise_empty]; rfl
    | insert i s h ih =>
      rw [Finset.piecewise_insert, Finset.prod_insert h, Finset.prod_insert h, mul_right_comm, one, update_eq_self_iff.2 (by simp [h]),
        mul_right_comm, mul_assoc, ih, mul_assoc]
  have := all .univ
  rwa [Finset.piecewise_univ] at this

variable {β : Blocks N A K} {loc : ∀ v, (K v)ˣ →ₜ* G} {z : Chars G C → ∀ δ : Blocks N A K, Multi δ} (b : ∀ v, Chars (K v)ˣ C → C) (y : G) (k : A)

variable (loc z) in
def rescale (χ : Chars G C) (δ : Blocks N A K) : Multi δ := (((∏ v, b v (χ.comp (loc v))) * χ y) • k) • z χ δ

theorem rescale_apply (χ δ x) : rescale loc z b y k χ δ x = ((∏ v, b v (χ.comp (loc v))) * χ y) • k * z χ δ x := rfl

theorem analytic_rescale (h : IsAnalytic β loc z) (hol : ∀ v, Hol (b v)) : IsAnalytic β loc (rescale loc z b y k) where
  alt χ δ x v i j j' n e := by rw [rescale_apply, h.alt χ δ x v i j j' n e, mul_zero]
  chart U af δ m off := (h.chart U af δ m off).imp fun g => And.imp_right fun H s sec => by
    obtain ⟨f, M, ap, e⟩ := H s sec
    choose B hB using fun v => (hol v).bdd (af v)
    refine ⟨fun χ => ((∏ v, b v (χ.comp (loc v))) * χ y) • k * f χ, (∏ v, B v) * ‖k‖ * M, fun X a m =>
      ((((Hol.prod _ fun v _ => (hol v).comp _).mul (.apply y)).smul (.const k)) X a).mul a (ap X a m),
      fun χ m => ⟨norm_mul_le_of_le ?_ (e χ m).1, by simp only [rescale_apply, (e χ m).2, mul_smul_comm]; rfl⟩⟩
    rw [norm_smul, norm_mul, norm_eq_one χ, mul_one, norm_prod]
    gcongr with v
    exact hB v _ (m v)

theorem far_rescale {Fr n} (h : HasFar β loc z Fr n) (ne : ∀ v χ, b v χ ≠ 0) : HasFar β loc (rescale loc z b y k) Fr n := fun v t => by
  classical
  let _ := NormedAlgebra.restrictScalars ℚ_[p] ℂ_[p] C
  obtain ⟨c, h⟩ := h v t
  refine ⟨fun n χ => (Units.mk0 _ (ne v χ)).map (algebraMap C A).toMonoidHom * c n χ, fun G' _ _ _ π E triv isl χ₀ good x₀ => ?_⟩
  obtain ⟨f, ⟨⟨d, hol⟩, bdd⟩, far⟩ := h G' π E triv isl χ₀ good x₀
  have o := ((Edge.OverFun.apply (E := E) (C := C) (π y)).smul (.const (((∏ w ∈ .erase .univ v, b w (χ₀.comp (loc w))) * χ₀ y) • k))).mul
    (g := f) ⟨⟨d, Edge.HolAt.mono hol d.le_succ⟩, bdd⟩
  refine ⟨_, ⟨o.1.elim fun _ h => ⟨_, h⟩, o.2⟩, far.mono fun n δ _ H ζ χ e high x a a' => ?_⟩
  rw [rescale_apply, H ζ χ e high x a a', ← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
  generalize E.θ ζ n * δ = ψ at e
  rw [Finset.prod_congr rfl fun w m => congrArg (b w) (show χ.comp (loc w) = χ₀.comp (loc w) from DFunLike.ext _ _ fun u => by
    simp [e, show π (loc w u) = 1 from congrArg (· u) (triv w (Finset.ne_of_mem_erase m))]), show (χ y : C) = χ₀ y * ψ (π y) by rw [e]; rfl]
  simp [Algebra.smul_def]; ring

end ArtinSoluble.L.Multivectors.BalancedPairs
