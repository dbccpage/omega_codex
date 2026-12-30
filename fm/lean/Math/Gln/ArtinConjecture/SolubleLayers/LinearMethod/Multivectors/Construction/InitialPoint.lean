import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.InitialGaloisForm.LeadingForm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.InitialGaloisForm.SquaredIdentityJet
noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace ArtinSoluble.L.Multivectors.SeedGaloisForm
open Filter Chars Crys Root Function
variable {p : ℕ} [Fact p.Prime] {C A n : Type} [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fintype n] [DecidableEq n]
  {R : Root p C A} {D : Setting p} (Z : R.Zeta D) {L : R.Level D}

theorem Reg.lead {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {χ : Chars G C} {u} (h : ∀ U, Affinoid U → χ ∈ U → Reg U χ u)
    (l : G →ₜ* Multiplicative ℤ_[p]) : Lead (fun ξ : Disc p C => u (χ * ξ.comp l)) 0 (u χ) := by
  have one : χ * (1 : Disc p C).comp l = χ := by ext; simp
  have mem (ξ) (m : ξ ∈ Disc.half p C) := Set.mul_mem_mul (Set.mem_singleton χ) (Set.mem_image_of_mem (fun ξ : Disc p C => ξ.comp l) m)
  obtain ⟨g, a, b, c⟩ := h _ ((Affinoid.singleton χ).mul (Disc.affinoid.comp l)) (Set.mem_of_eq_of_mem one.symm (mem 1 (by simp [ball])))
  have a := Lead.of_approx (a.affine Disc.affinoid χ l mem)
  have c := Lead.of_approx (c.affine Disc.affinoid χ l mem)
  simp only [Lead, one, pow_zero, inv_one, one_smul] at a c ⊢
  rw [← mul_div_cancel_left₀ (u χ) b]
  exact (c.div a b).congr' ((a.eventually_ne b).mono fun _ => mul_div_cancel_left₀ _)

theorem exists_root {a d : Finset n → C} {u : C} (h : ∀ x y : n → ℤ_[p],
    u * (∑ J, algebraMap ℚ_[p] C (Expansion.mono x y J : ℤ_[p]) * a J) ^ 2 = (∑ J, algebraMap ℚ_[p] C (Expansion.mono x y J : ℤ_[p]) * d J) ^ 2) :
    ∃ s, s ^ 2 = u ∧ ∀ J, s * a J = d J := by
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq u two_pos
  obtain ⟨f, inj, hf⟩ : ∃ f : ℤ_[p] →+* C, Injective f ∧ ∀ x : ℤ_[p], algebraMap ℚ_[p] C x = f x :=
    ⟨(algebraMap ℚ_[p] C).comp PadicInt.Coe.ringHom, (algebraMap ℚ_[p] C).injective.comp Subtype.val_injective, fun _ => rfl⟩
  simp only [hf] at h
  let P (a : Finset n → C) : MvPolynomial n C := ∑ J, Expansion.mono MvPolynomial.X (1 - .X ·) J * .C (a J)
  have e : (MvPolynomial.C s * P a) ^ 2 = P d ^ 2 :=
    MvPolynomial.funext_set (fun _ => .range f) (fun _ => Set.infinite_range_of_injective inj) fun x m => by
      choose y hy using fun i => m i trivial
      simpa [P, Expansion.mono, hy, mul_pow] using h y (1 - y ·)
  have ev (a J) : (P a).eval (fun i => if i ∈ J then 1 else 0) = a J := by
    simp only [P, Expansion.mono, map_sum, map_mul, map_prod, map_sub, map_one, MvPolynomial.eval_X, MvPolynomial.eval_C]
    rw [Fintype.sum_eq_single J, Finset.prod_eq_one (by simp), Finset.prod_eq_one (by simp), one_mul, one_mul]
    intro I ne
    refine mul_eq_zero_of_left ?_ _
    contrapose ne
    simp [Finset.prod_eq_zero_iff, sub_eq_zero] at ne
    grind
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with e | e
  · exact ⟨s, rfl, fun J => by rw [← ev d, ← e, map_mul, ev, MvPolynomial.eval_C]⟩
  · exact ⟨-s, neg_sq s, fun J => by rw [← ev d, ← neg_neg (P d), ← e, map_neg, map_mul, ev, MvPolynomial.eval_C, neg_mul]⟩

theorem indep_of_ne {V Γ : Type} [DecidableEq V] {N} {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)] {δ : Blocks N A K} {z : Multi δ}
    (alt : Alt z) {x : Position δ} (ne : IsJet.r (C := C) (z x) ≠ 0) (v i) (f : Blk.H (δ v i) →ₗ[A] Γ → A) (inj : Injective f)
    {w : Fin (half (K v)) → Γ → A} (e : ∀ j, f (x ⟨v, i, j⟩) = w j) : LinearIndependent C fun j => red C (w j) := by
  obtain ⟨s, s0, hs⟩ := exists_socle (IsJet.r (C := C) (A := A))
  refine Fintype.linearIndependent_iff.2 fun c h j => ?_
  let l : Blk.H (δ v i) →ₗ[A] A := z.toLinearMap x ⟨v, i, j⟩
  have : l (∑ k, (c k • s) • (x ⟨v, i, k⟩ : Blk.H (δ v i))) = l 0 := congrArg l <| inj <| funext fun g => by
    rw [map_sum, f.map_zero]
    simp only [f.map_smul, e]
    simpa [Finset.sum_smul, mul_comm s, hs, mul_smul] using congr($h g • s)
  rw [map_sum, Fintype.sum_eq_single j, l.map_smul, l.map_zero, show l (x ⟨v, i, j⟩) = z x from congrArg z (update_eq_self ..)] at this
  · simpa [mul_comm s, hs, ne, s0] using this
  · intro k n
    rw [l.map_smul, show l (x ⟨v, i, k⟩) = 0 from alt _ v i k j n (by rw [update_self, update_of_ne (by simpa)]), smul_zero]

theorem exists_embedding {S : Site p C A n} (F : S.Frames) {χ} (h : χ ∈ S.gen) (b : S.β) : ∃ f : S.Block b χ →ₗ[A] S.H b.1 → A,
    Injective f ∧ ∀ x w, (F.F b.1).shift (S.shift b χ) x = S.cls b χ w → w ∈ S.Z b χ → f x = w := by
  refine ⟨CrystallineBlocks.rep b χ ∘ₗ (F.F b.1).shift (S.shift b χ), ?_, fun x w e m => by rw [LinearMap.comp_apply, e, CrystallineBlocks.rep_cls h.1 m]⟩
  have a := CrystallineBlocks.rep_injective (b := b) h.1
  have c := (CrystallineBlocks.shift_bijective (b := b) F (h.2 b.1).flat).1
  rw [LinearMap.coe_comp]; exact a.comp c

set_option maxHeartbeats 800000 in
theorem _root_.ArtinSoluble.L.Crys.Root.Zeta.seed (h : Z.IsTrue) : Z.Seed := by
  intro L n _ _ Q lines χ clean off x w d lies lead
  obtain ⟨T, cov, eul, dir⟩ := Z.exists_chart L lines clean
  have e0 := (CrystallineBlocks.isUnit_iff C).1 eul
  have ld (l) (t : IsTame (T := T) l) : Lead (fun ξ => IsJet.r (C := C) (Z.along L l χ ξ x)) (Fintype.card n)
      (∑ J, algebraMap ℚ_[p] C (dirMono Q l J) * (IsJet.r (C := C) (ev R.ι (Z.eul L Q T) χ) * red C d J)) := by
    have e (a : A) (c : Finset n → C) : ∑ J, c J * (IsJet.r (C := C) a * red C d J) = IsJet.r (C := C) (a * ∑ J, c J • d J) := by
      simp [Finset.mul_sum]
    rw [e]; exact (lead T cov l t).map (IsJet.r (C := C) (A := A)).toLinearMap.toContinuousLinearMap
  generalize IsJet.r (C := C) (ev R.ι (Z.eul L Q T) χ) = a at e0 ld
  by_cases ind : ∀ b : L.site.β, LinearIndependent C (M := L.site.H b.1 → C) fun j => red C (w ⟨b, j⟩)
  · obtain ⟨X, c, u, comm, cut, reg, ne, eq⟩ := exists_sq Z L h cov.sub cov.good clean off lies ind
    obtain ⟨g, ⟨t, k, sel, e⟩, acy, lg⟩ := X.lead Z lines cov clean eul (y := fun k => red C (w k)) (fun k => red_mem (lies.1 k)) comm cut
    obtain ⟨s, hs, e'⟩ := exists_root (p := p) (u := u (χ.comp (L.proj T))) (a := (a * red C d ·)) (d := g) fun x y => by
      obtain ⟨l, t, e⟩ := dir x y
      rw [← e, sq, sq]
      exact (((Reg.lead reg l).mul ((ld l t).mul (ld l t))).congr fun ξ _ => by rw [← sq, ← sq]; exact eq l t ξ).unique ((lg l t).mul (lg l t))
    refine ⟨fun gen => ⟨(s * a)⁻¹ * t, k, sel, ?_⟩, fun J _ ac => (CrystallineBlocks.isUnit_iff C).2 fun z => acy J ac (by simp [← e', z])⟩
    rw [mul_smul, ← e, eq_inv_smul_iff₀ (mul_ne_zero (fun z => ne gen (by simp [← hs, z])) e0)]
    exact funext fun J => (mul_assoc ..).trans (e' J)
  refine ⟨fun gen => ?_, fun _ i => (ind fun b => .of_comp (.single C (fun b : L.site.β => L.site.H b.1 → C) b)
    (i.comp (Sigma.mk b) sigma_mk_injective)).elim⟩
  obtain ⟨⟨v, j⟩, dep⟩ := not_forall.1 ind
  obtain ⟨i, rfl⟩ := (Z.σ v).surjective j
  obtain ⟨f, inj, hf⟩ := exists_embedding (Z.frames L) gen (v, Z.σ v i)
  have hf (j) := hf _ _ (lies.2 v i j) (lies.1 ⟨(v, Z.σ v i), j⟩)
  have zero (z : Multi (Z.δ L χ)) (alt : Alt z) : IsJet.r (C := C) (z x) = 0 := by
    by_contra ne
    have := indep_of_ne alt ne v i f inj hf
    exact dep this
  have alt (l ξ) : Alt (Z.along (T := T) L l χ ξ) := (Z.Z.analytic T.S (Z.wide L cov.sub)).alt _ _
  obtain ⟨s, hs, e⟩ := exists_root (p := p) (u := 1) (a := (a * red C d ·)) (d := 0) fun x y => by
    obtain ⟨l, t, e⟩ := dir x y
    rw [← e, ((ld l t).congr fun ξ _ => zero _ (alt l ξ)).unique .zero]; simp
  rw [show red C d = 0 from funext fun J => by simpa [e0, show s ≠ 0 by rintro rfl; simp at hs] using e J]
  exact tied_zero ..

end ArtinSoluble.L.Multivectors.SeedGaloisForm
