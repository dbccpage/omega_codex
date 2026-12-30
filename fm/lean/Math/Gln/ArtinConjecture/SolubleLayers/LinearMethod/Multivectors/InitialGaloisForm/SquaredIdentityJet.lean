import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.InitialGaloisForm.JetHypotheses
noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace ArtinSoluble.L.Multivectors.SeedGaloisForm
open Filter Chars Crys Root Function
variable {p : ℕ} [Fact p.Prime] {C A n : Type} [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fintype n] [DecidableEq n]
  {R : Root p C A} {D : Setting p} (Z : R.Zeta D) (L : R.Level D) {T : Fix.Lev D.K}

theorem holOn_mul {G : Type} [CommGroup G] [TopologicalSpace G] (g : G) {X} {e : Chars G C → C} (h : HolOn X e) :
    HolOn X fun χ => (χ g : C) * e χ := fun U hU χ m =>
  let ⟨_, _, a, b, c, d⟩ := h U hU χ m
  ⟨_, _, (Approx.apply g).mul hU a, b, c, fun ψ m => by rw [← d ψ m, mul_smul_comm]⟩

set_option maxHeartbeats 400000 in
theorem exists_hyp (h : Z.IsTrue) (sub : L.T ⊆ T.S) (good : D.IsGoodModulus T.S) : ∃ (X : Form D T (L.geo.ρ.map L.geo.ι₀)) (e : _),
    Hyp (K := fun v : D.B.PrimesAboveP D.K => v.K) (fun v i => L.site.δ (v, Z.σ v i)) (T.edge D.B) (fun v => Z.𝔏.Bd v.K) (IsJet.r (C := C)) (localToTorus T)
      (fun v => (Z.σ v).symm) (residualVertex L.site) L.site.gap (fun χ => Z.Z.z T.S (χ.comp (Torus.ofCl _ _))) X.B X.row e := by
  have diag (v : D.B.PrimesAboveP D.K) (s i j) : L.geo.ρ.map L.geo.ι₀ (D.B.loc D.K v.emb s) i j = if i = j then (residualVertex L.site (v, i) s : C) else 0 :=
    L.geo.ρ_dec v s i j
  obtain ⟨X, e, hol, ne, nr⟩ := h L T sub good (residualVertex L.site) fun b s => (diag ..).trans (if_pos rfl)
  delta Base.comp at hol ne nr
  have w := Z.wide L sub
  have an := Z.Z.analytic T.S w
  have base : Multivectors.base D.basic 1 Z.η = fun v i => L.site.δ (v, Z.σ v i) := funext₂ fun v i => DFunLike.ext _ _ (Z.η_eq v i)
  obtain ⟨S, le, prim⟩ := Z.prim T
  obtain ⟨s, -, hs⟩ := Z.Z.boundary (Z.wide L (sub.trans le)) fun t => by
    rw [Z.mv.Θ_eq _ (Z.mv.S₀_eq ▸ (Z.wide L (sub.trans le)).sub), Edge.primitive_spec]; exact prim t
  replace hs := (hs T.S le w).2
  rw [base] at an hs
  have hB (i j) : Hol (X.B · i j) := by simp only [Form.B, Matrix.map_apply]; exact X.point.hol_ev _
  have hrow (b s j) : Hol (X.row · b s j) := by simp only [Form.row, Form.u, Matrix.map_apply]; exact X.point.hol_ev _
  have he := holOn_mul (toTorus D.K.toSubgroup T.S Z.Z.y) hol
  refine ⟨X, fun χ => (χ (toTorus _ _ Z.Z.y) : C) * e χ, dense_T Z L sub, fun b => ?_, fun χ => an.alt (χ.comp (Torus.ofCl _ _)),
    fun U hU χ m o x hx => ?_, hB, hrow, fun χ x hx b => ?_, he, fun χ o => mul_ne_zero (Units.ne_zero _) (ne χ o), ?_⟩
  · rw [Equiv.apply_symm_apply]; exact shift_vertex (S := L.site) b
  · obtain ⟨g, a, b, c, k⟩ := an.coset L.site.odd 1 (Torus.ofCl _ _)
      (δ := blk (fun v i => L.site.δ (v, Z.σ v i)) fun v => onUnits (localToTorus T v)) (fun ψ => Kur.blk_eq fun _ _ => (one_mul _).symm) hU m o
    exact ⟨g, a, b, c, (k x hx).congr fun ψ _ => by rw [one_mul (ψ.comp (Torus.ofCl _ _))]⟩
  · obtain ⟨c, k⟩ := X.cocycle hx
    have mul (s t) : X.row χ b (s * t) ⬝ᵥ x = X.row χ b s ⬝ᵥ x + onG (residualVertex L.site b) (localToTorus T b.1) χ s * X.row χ b t ⬝ᵥ x := by
      have := congrFun (k (D.B.loc D.K b.1.emb s) (D.B.loc D.K b.1.emb t)) b.2
      have d : L.geo.ρ.map L.geo.ι₀ (D.B.loc D.K b.1.emb s) = .diagonal _ := Matrix.ext (diag b.1 s)
      beta_reduce at this
      rw [d, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, Matrix.mulVec_diagonal, ← map_mul, smul_eq_mul, ← mul_assoc] at this
      exact this
    exact ⟨(continuous_apply b.2).comp (c.comp (map_continuous (D.B.loc D.K b.1.emb))), by simpa using mul 1 1, mul⟩
  filter_upwards [nr, ((Fix.isHom_ofCl D.B T).tendsto C).eventually (hs.and (eventually_all.2 (Z.mv.val_eq T.S (Z.mv.S₀_eq ▸ w.sub))))]
    with χ ⟨W, a, b⟩ ⟨⟨c, d⟩, k⟩
  have key {s z θ θ' : Bool → A} {y : Bool → C} {P P' e x : C} (c : ∏ t, s t = algebraMap C A P) (d : ∀ t, z t = s t * y t • θ t) (k : ∀ t, θ t = θ' t)
      (b : ∏ t, IsJet.r (C := C) (θ' t) = e * x) (h : P' = P) (one : y true = 1) : ∏ t, IsJet.r (C := C) (z t) = P' * (y false * e * x) := by
    simp only [d, k, map_mul, map_smul, smul_eq_mul, Finset.prod_mul_distrib, b]
    rw [← map_prod, c]; simp [one, h, mul_assoc]
  have := key c d k b (prod_wtPoly L χ) (congrArg Units.val (map_one (χ.comp (toTorus _ _))))
  rw [← Kur.blk_eq (loc' := localToClassGroup D.B D.K T.S) (ψ := χ.comp (Torus.ofCl _ _)) (loc := fun v => onUnits (localToTorus T v)) (χ := χ) fun _ _ => rfl] at this
  refine ⟨W, ?_, ?_⟩
  · exact a
  · exact this

theorem exists_sq (h : Z.IsTrue) (sub : L.T ⊆ T.S) (good : D.IsGoodModulus T.S) {χ} (clean : χ ∈ L.clean) (off : ∀ v i, Blk.Off (Z.δ L χ v i)) {x w}
    (lies : Z.Lies L χ x w) (ind : ∀ b : L.site.β, LinearIndependent C (M := L.site.H b.1 → C) fun j => red C (w ⟨b, j⟩)) :
    ∃ (X : Form D T (L.geo.ρ.map L.geo.ι₀)) (c : ∀ k : Idx D, k.1.1.K.fixingSubgroup →₀ C) (u : _ → C),
      (∀ k, ∀ s ∈ (c k).support, s ∈ commutator k.1.1.K.fixingSubgroup) ∧
      (∀ b, ∀ z ∈ L.site.Z₀ b χ, (∀ j, Finsupp.linearCombination C z (c ⟨b, j⟩) = 0) ↔ z ∈ Submodule.span C (.range fun j => red C (w ⟨b, j⟩))) ∧
      (∀ U, Affinoid U → χ.comp (L.proj T) ∈ U → Reg U (χ.comp (L.proj T)) u) ∧ (χ ∈ L.site.gen → u (χ.comp (L.proj T)) ≠ 0) ∧
      ∀ l, IsTame (T := T) l → ∀ ξ : Disc p C,
        u (χ.comp (L.proj T) * ξ.comp l) * IsJet.r (C := C) (Z.along L l χ ξ x) ^ 2 = X.val (χ.comp (L.proj T) * ξ.comp l) c ^ 2 := by
  obtain ⟨X, e, hyp⟩ := exists_hyp Z L h sub good
  have pr (g) : χ (L.tor g) = χ.comp (L.proj T) (toTorus _ _ g) := congrArg χ (L.proj_apply sub g).symm
  have und (b : PrimeVertex D) (j : Fin (half b.1.K)) :
      Under (IsJet.r (C := C)) (Z.𝔏.Fr b.1.K) (L.site.gap b) (x ⟨b.1, (Z.σ b.1).symm b.2, j⟩) (red C (w ⟨b, j⟩)) := by
    obtain ⟨v, i⟩ := b
    have := under_of (S := L.site) (b := (v, Z.σ v ((Z.σ v).symm i))) (lies.1 ⟨(v, Z.σ v ((Z.σ v).symm i)), j⟩) (lies.2 v ((Z.σ v).symm i) j)
    exact Eq.subst (motive := fun a => Under (IsJet.r (C := C)) (Z.𝔏.Fr v.K) (L.site.gap (v, a)) (x ⟨v, (Z.σ v).symm i, j⟩) (red C (w ⟨(v, a), j⟩)))
      ((Z.σ v).apply_symm_apply i) this
  have main := hyp.main (χ := χ.comp (L.proj T)) (o := L.base) (δ := Z.δ L χ) (Kur.blk_eq fun _ _ => pr _) off
    (θ := fun b g => χ (L.site.π b.1 g) * L.site.ψ₀ b g)
  specialize main (funext₂ fun b g => congrArg (fun a : Cˣ => a.1 * L.site.ψ₀ b g) (pr _))
  specialize main (fun b e => L.site.base_ne χ clean b (Eq.subst (motive := IsOfFinOrder) e.symm .one)) x
  specialize main (fun k : L.site.Slot => red C (w k) :)
  specialize main (fun k : L.site.Slot => red_mem (lies.1 k) :)
  specialize main und
  obtain ⟨c, u, comm, cut, reg, ne, eq⟩ := main ind
  refine ⟨X, c, u, comm, cut, reg, fun gen => ne fun b => ?_, fun l t ξ => ?_⟩
  · refine (wtPoly_vertex_eq_prod (S := L.site) b (localToTorus T b.1) _).trans_ne (Finset.prod_ne_zero_iff.2 fun σ _ => Finset.prod_ne_zero_iff.2 ?_)
    rw [show (χ.comp (L.proj T)).comp (onUnits (localToTorus T b.1)) = χ.comp (onUnits (L.site.π b.1)) from DFunLike.ext _ _ fun _ => (pr _).symm]
    exact Site.GeneralAt.flat (S := L.site) (b := b) (gen.2 b.1) σ
  have := eq (χ.comp (L.proj T) * ξ.comp l) fun v s => left_eq_mul.2 ((congrArg ξ (t v s)).trans (map_one ξ))
  unfold Zeta.along Form.val
  exact this

end ArtinSoluble.L.Multivectors.SeedGaloisForm
