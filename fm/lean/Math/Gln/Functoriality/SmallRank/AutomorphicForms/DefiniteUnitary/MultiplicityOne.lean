import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.HyperspecialSubgroup
import Gln.Functoriality.SmallRank.HeckeAlgebras.HeckePolynomials.DoubleCosets
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex cP Split LocalOddUnitary chosenPlaceAbove₂ orb)
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Mat)
open DefiniteUnitaryGroup (act HasNonzeroFixedVector Hyp)
open UnitaryBaseChange.InertHeckeOperators UnitaryBaseChange.AdelicMatching UnitaryBaseChange.LocC
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
namespace DefiniteUnitaryForms₃
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B] {n : ℕ}
  {S : Finset (Pl E)} {F : DefiniteUnitaryGroup.Frame (2 * n + 1) B (UnitaryLift.cA E) S} {Z : Fr E n B}
  {M : Rp (FiniteAdelicUnitaryGroup₃ E B)} {Φ : M.Y →ₗ[ℂ] (GG E B → Fin 1 → ℂ)} {N : Submodule ℂ M.Y}
theorem multOne_of (h : IsFormRealisation M Φ) (hN : IsIrreducibleSubrepresentation M N) (hr : DefiniteUnitaryGroup.SmoothAlgebraicForms (DefiniteUnitaryGroup.RationalPoints B (UnitaryLift.cA E)) (UnitarySimilitudeShimura.tr1 _) = LinearMap.range Φ)
    (hb : ∀ (r : ℕ) (e : Fin r → M.Y →ₗ[ℂ] M.Y), (∀ i x, ∀ y ∈ N, e i (M.π x y) = M.π x (e i y)) →
      (∀ y : Fin r → M.Y, (∀ i, y i ∈ N) → ∑ i, e i (y i) = 0 → y = 0) → r ≤ 1) :
    UnitarySimilitudeShimura.MultOne (UnitaryLift.cA E) (UnitarySimilitudeShimura.tr1 _) (N.map Φ) := by
  intro φ h1 h2 f
  by_contra hf
  let ΦN : N →ₗ[ℂ] (N.map Φ) := (Φ ∘ₗ N.subtype).codRestrict _ fun y => ⟨y.1, y.2, rfl⟩
  obtain ⟨T₀, hT₀⟩ := lift h (φ ∘ₗ ΦN) (fun y => hr ▸ h1 _)
  obtain ⟨T, hT⟩ := LinearMap.exists_extend T₀
  have ΦT : ∀ y (hy : y ∈ N), Φ (T y) = φ ⟨Φ y, ⟨y, hy, rfl⟩⟩ := fun y hy => by
    have e1 : T y = T₀ ⟨y, hy⟩ := LinearMap.congr_fun hT ⟨y, hy⟩
    rw [e1, hT₀]; rfl
  have eqv : ∀ x, ∀ y ∈ N, T (M.π x y) = M.π x (T y) := fun x y hy => h.inj ((ΦT _ (hN.2.1 x y hy)).trans
    ((h2 (finAdelicUnitaryEquiv x) ⟨Φ y, ⟨y, hy, rfl⟩⟩ ⟨Φ (M.π x y), ⟨_, hN.2.1 x y hy, rfl⟩⟩ (h.eqv x y)).trans (by
      rw [h.eqv, ΦT y hy])))
  let Kr : Submodule ℂ M.Y := N ⊓ N.comap T
  rcases hN.2.2 Kr inf_le_left (fun g y hy => ⟨hN.2.1 g y hy.1, by
    change T _ ∈ N
    rw [eqv g y hy.1]; exact hN.2.1 _ _ hy.2⟩) with e | e
  · have := hb 2 ![LinearMap.id, T] (fun i x y hy => by
      fin_cases i
      · rfl
      · exact eqv x y hy) (fun y hy hs => by
      rw [Fin.sum_univ_two] at hs
      have hs' : y 0 + T (y 1) = 0 := hs
      have h3 : T (y 1) ∈ N := by
        rw [eq_neg_of_add_eq_zero_right hs']; exact N.neg_mem (hy 0)
      have h4 : y 1 ∈ Kr := ⟨hy 1, h3⟩
      rw [e, Submodule.mem_bot] at h4
      have h5 : y 0 = 0 := by rwa [h4, map_zero, add_zero] at hs'
      funext i
      fin_cases i
      · exact h5
      · exact h4)
    omega
  · obtain ⟨y, hy, ey⟩ := f.2
    have hyK : y ∈ Kr := e ▸ hy
    apply hf
    have e1 : φ f = Φ (T y) := by
      rw [ΦT y hy]; congr 1; exact Subtype.ext ey.symm
    rw [e1]
    exact ⟨T y, hyK.2, rfl⟩
theorem not_div (D : DefiniteUnitaryGroup.Datum B (2 * n + 1) (UnitaryLift.cA E) S) (hn : 1 ≤ n) {w : Pl E} (ψ : DefiniteUnitaryGroup.Spl B (2 * n + 1) w) : w ∉ S := by
  intro hS
  let a : Fin (2 * n + 1) := ⟨0, by omega⟩
  let b : Fin (2 * n + 1) := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  let m : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (DefiniteUnitaryGroup.Ew E w) := Matrix.single a b 1
  have m0 : m ≠ 0 := fun e => by
    have := congrFun (congrFun e a) b
    simp [m] at this
  have mm : m * m = 0 := by simp [m, Matrix.single_mul_single_of_ne, hab.symm]
  have x0 : ψ.symm m ≠ 0 := fun e => m0 (by simpa using congrArg ψ e)
  have u := D.div w hS _ x0
  have : ψ.symm m * ψ.symm m = 0 := by rw [← map_mul, mm, map_zero]
  exact x0 (u.mul_left_eq_zero.1 this)
theorem sph_of {Pi : AutomorphicRepresentationsGL.Cusp E (Fin (2 * n + 1))} {w : Pl E} (h : IsFormRealisation M Φ) (hN : IsIrreducibleSubrepresentation M N) (hM : IsSmoothAdmissibleUnitarisable M) (hw : w ∉ Z.SB) (hc : cP w ≠ w)
    (hl : IsSplitLocalComponent₂ M N w (Z.pull hw (Pi.loc w))) (ψ : DefiniteUnitaryGroup.Spl B (2 * n + 1) w) {f} (hf : f ∈ N.map Φ) (f0 : f ≠ 0)
    (hK : ∀ u ∈ UnitarySimilitudeShimura.Kw (UnitaryLift.cA E) ψ, act (UnitarySimilitudeShimura.tr1 _) u f = f) : (Pi.loc w).Sph := by
  obtain ⟨y, hy, rfl⟩ := hf
  have y0 : y ≠ 0 := fun e => f0 (by rw [e, map_zero])
  let J : Subgroup (LocalisedAlgebra B w)ˣ := (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))).comap (SimpleTraceFormula.spl ψ)
  have hJ : ∀ k ∈ J, M.π (LocB.jG Z w hc k) y = y := fun k hk => h.inj (by
    rw [h.eqv]
    refine hK _ ⟨(finAdelicUnitaryEquiv_mem_local_iff _ _).2 fun u h1 h2 => LocB.localProj_splitEmbedding_of_ne Z hc k u h1 h2, ?_⟩
    have e1 : DefiniteUnitaryGroup.splitPlaceProjection (UnitaryLift.cA E) ψ (finAdelicUnitaryEquiv (LocB.jG Z w hc k)) = SimpleTraceFormula.spl ψ k := by
      rw [DefiniteUnitaryGroup.splitPlaceProjection, MonoidHom.comp_apply, proj_finAdelicUnitaryEquiv, LocB.localProj_splitEmbedding]; rfl
    rw [e1]
    exact (UnitarySimilitudeShimura.HeckePolynomialTransfer.mem_integralGLSet_iff_mem_integralGL _).2 hk)
  obtain ⟨ρ, o1, u, u0, hu⟩ := exists_occurs_fixes (LocB.localSplitting_unitary_split Z hc) hN hM hy y0 J hJ
  obtain ⟨e, he⟩ := (LocA.occ M N hN (LocB.localSplitting_unitary_split Z hc) hM).2 ρ _ o1 ((LocB.localComponent_unitary_iff_occurs Z M N hc _).1 hl)
  obtain ⟨x, hx⟩ := SimpleTraceFormula.DivisionAlgebraAdeles.skolemNoether_localSplitting (E := E) (B := B) w (n := 2 * n + 1) (by omega) (Z.ψ w hw) ψ
  refine ⟨(Pi.loc w).π x (e u), fun e0 => u0 ?_, fun k hk => ?_⟩
  · have e1 : e u = 0 := by
      have := congrArg ((Pi.loc w).π x⁻¹) e0
      rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, map_zero] at this
    exact e.injective (e1.trans (map_zero e).symm)
  · let a : (LocalisedAlgebra B w)ˣ := Units.map ψ.symm.toRingEquiv.toRingHom.toMonoidHom k
    have ea : SimpleTraceFormula.spl ψ a = k := Units.ext (by simp [SimpleTraceFormula.spl, a])
    have ha : a ∈ J := by
      show SimpleTraceFormula.spl ψ a ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))
      rw [ea]; exact hk
    have h1 : (Pi.loc w).π (Z.gl hw a) (e u) = e u := by
      have := he a u
      rw [hu a ha] at this
      exact this.symm
    have ek : k * x = x * Z.gl hw a := by
      have := hx a
      rw [ea] at this
      rw [this]
      change x * Z.gl hw a * x⁻¹ * x = _
      group
    rw [← Module.End.mul_apply, ← map_mul, ek, map_mul, Module.End.mul_apply, h1]
theorem root_prod {m : ℕ} (c : Fin m → ℂ) {a : ℂ} (h : ((Finset.univ.val.map fun i => X - C (c i)).prod).IsRoot a) :
    ∃ i, a = c i := by
  rw [← Finset.prod_eq_multiset_prod, Polynomial.IsRoot.def, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨i, -, hi⟩ := h
  exact ⟨i, by simpa [sub_eq_zero] using hi⟩
theorem mult1u (H : Hy) : Mult1U := by
  intro E _ _ B _ _ _ _ _ N C S A unr ho h1 D
  obtain ⟨n, rfl⟩ := ho
  obtain rfl : C = UnitaryLift.cA E := adConj_unique _ _
  intro π hc hJ hF
  have hn : 1 ≤ n := by omega
  obtain ⟨F, Z, M, i, MH, I, m, s, P⟩ := pack (S := S) H A unr hn D (zeroAlgebraicWeight (arcOf A D.central D.dim))
  have rz := rz0 (i := i) P.af.1 P.af.2.2
  have hsf := forms_eq_range_weightZeroFormMap P.ff P.af
  have hr : π ≤ LinearMap.range (weightZeroFormMap M i) := hsf ▸ hc.1
  have hN := irreducible_comap_of_isFormRealisation rz hr hc.2
  have emap := map_comap hr
  have tyA : TyA Z M (π.comap (weightZeroFormMap M i)) := fun w hw => by
    obtain ⟨σ, hl⟩ := hJ w (P.fz.sb ▸ hw)
    obtain ⟨ρ, l1, l2⟩ := locG_of_localJacquetLanglandsComponent (n := n) rz hr hl
    exact ⟨ρ, σ, l1, l2⟩
  have sp : IsSphericalAtNonsplitPlaces Z M (π.comap (weightZeroFormMap M i)) := spherical_of_hyperspecial_fixed P.fz rz hN P.hm unr fun w hcw => by
    rw [emap]; exact hF w hcw
  have dn := H.dn H.inp H.up E n B (arcOf A D.central D.dim) Z ∅ (zeroAlgebraicWeight (arcOf A D.central D.dim)).a M MH I _ m s unr hn P.id P.hp
  have bound : ∀ (r : ℕ) (e : Fin r → M.Y →ₗ[ℂ] M.Y), (∀ i' x, ∀ y ∈ π.comap (weightZeroFormMap M i), e i' (M.π x y) = M.π x (e i' y)) →
      (∀ y : Fin r → M.Y, (∀ i', y i' ∈ π.comap (weightZeroFormMap M i)) → ∑ i', e i' (y i') = 0 → y = 0) → r ≤ 1 := fun r e e1 e2 => by
    have b := dn.2.2 _ hN (fun w hw => by simp at hw) tyA sp r e e1 e2
    have b2 := trace_le s P.hp.ss
    have b3 : (m : ℝ) ≤ 2 ^ ((2 * n + 1) * Fintype.card (arcOf A D.central D.dim).I) := by
      exact_mod_cast P.mb rfl
    rw [norm_pow, Complex.norm_ofNat] at b
    have pos : (0 : ℝ) < 2 ^ ((2 * n + 1) * Fintype.card (arcOf A D.central D.dim).I) := by positivity
    have b4 : (r : ℝ) ≤ 1 := le_of_mul_le_mul_left (by linarith) pos
    exact_mod_cast b4
  refine ⟨emap ▸ multOne_of rz hN hsf bound, fun w ψ Hp hcw hP a b ha hb e => ?_⟩
  obtain ⟨w₁, hw₁⟩ := D.ne
  obtain ⟨σ₁, hl₁⟩ := hJ w₁ hw₁
  obtain ⟨ρ₁, l1, l2⟩ := locG_of_localJacquetLanglandsComponent (n := n) rz hr hl₁
  obtain ⟨Pi, rel⟩ := H.up H.inp E n B (arcOf A D.central D.dim) Z ∅ (zeroAlgebraicWeight (arcOf A D.central D.dim)).a M MH I _ m s unr hn P.id P.hp _ hN
    (fun w hw => by simp at hw) (.inr ⟨w₁, P.fz.sb.symm ▸ hw₁, ρ₁, σ₁, l1, l2⟩)
  have hwS := not_div D hn ψ
  have hw : w ∉ Z.SB := P.fz.sb.symm ▸ hwS
  have gl : BaseChangeAndInduction.Glob := H.inp.2.2.2.2.2.2.2.2.2.2.1
  have un : GenericUnramifiedUnlinked := H.inp.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨g1, gen, gp, -, -, -, -, -, -, hsph, -⟩ := gl E _ Pi w (by omega)
  have hs := rel.split w hw hcw
  have cmp := comp_of rz Z hw g1 hs hcw ψ
  rw [emap] at cmp
  have hP' := hP
  obtain ⟨f, hf, f0, hK, -⟩ := hP'
  have sph := sph_of rz hN P.hm hw hcw hs ψ (emap.symm ▸ hf) f0 hK
  obtain ⟨⟨α, hα, -⟩, -⟩ := hsph sph
  have unl := un E w (2 * n + 1) (Pi.loc w) α (by omega) g1 ⟨_, gp.1, gp.2, gen⟩ hα
  have e1 := UnitarySimilitudeShimura.HeckePolynomialTransfer.hpoly_uniq P.ff hc.2 hcw ψ cmp hα hP
  rw [UnitarySimilitudeShimura.HeckePolynomialTransfer.hpoly_cT_eq_prod w ⟨n, rfl⟩ α] at e1
  subst e1
  obtain ⟨i', rfl⟩ := root_prod _ ha
  obtain ⟨j', rfl⟩ := root_prod _ hb
  have q0 : (UnitarySimilitudeShimura.qw w : ℂ) ≠ 0 := by
    rw [UnitarySimilitudeShimura.HeckePolynomialTransfer.residueCard_cast_eq₂]
    exact_mod_cast (SymplecticTransfer.residueCard_pos₃ w).ne'
  have e2 : α i' = (UnitarySimilitudeShimura.qw w : ℂ) * α j' := by
    refine mul_left_cancel₀ (pow_ne_zero ((2 * n + 1 - 1) / 2) q0) ?_
    rw [e]; ring
  exact unl i' j' (by rw [e2, UnitarySimilitudeShimura.HeckePolynomialTransfer.residueCard_cast_eq₂])
end DefiniteUnitaryForms₃
end UnitaryBaseChange
