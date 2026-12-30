import Gln.ArtinConjecture.GaloisFields.PadicGroups.BorelCoinvariants.AdjacentPlaces
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BorelFunctionalGoodOrdering
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGalois.PrincipalSeriesJacquet ArtinGaloisProofs.JacquetOperatorsCommute ArtinGaloisProofs.GenEigenPartAdditive
variable {x : LocalCorrespondence.LF} {n m l : ℕ}

theorem emb_disj (f : Fin m ↪ Fin n) (g : Fin l ↪ Fin n) (h : ∀ a b, f a ≠ g b) (M : GL (Fin m) x.K) (N : GL (Fin l) x.K) :
    (emb f M * emb g N).val = (emb f M).val + (emb g N).val - 1 ∧ emb f M * emb g N = emb g N * emb f M := by
  have z1 : (inc x f)ᵀ * inc x g = 0 := Matrix.ext fun a b => by
    simp [inc, mul_apply, (h a b).symm]
  have z2 : (inc x g)ᵀ * inc x f = 0 := Matrix.ext fun a b => by
    simp [inc, mul_apply, h b a]
  have e1 : inc x f * (M.val - 1) * (inc x f)ᵀ * (inc x g * (N.val - 1) * (inc x g)ᵀ) = 0 := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (inc x f)ᵀ (inc x g), z1]; simp
  have e2 : inc x g * (N.val - 1) * (inc x g)ᵀ * (inc x f * (M.val - 1) * (inc x f)ᵀ) = 0 := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (inc x g)ᵀ (inc x f), z2]; simp
  constructor
  · rw [Units.val_mul, emb_val, emb_val, matrixExtendByIdentity, matrixExtendByIdentity, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, e1]
    simp only [Matrix.one_mul, Matrix.mul_one]; abel
  · refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, emb_val, emb_val, matrixExtendByIdentity, matrixExtendByIdentity, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, e1,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, e2]
    simp only [Matrix.one_mul, Matrix.mul_one]; abel

theorem IsUpperUnitriangularMatrix₅.isUnit {L : Matrix (Fin m) (Fin m) x.K} (h : IsUpperUnitriangularMatrix₅ L) : IsUnit L := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_upperTriangular (M := L) (fun a b hab => h.2 _ _ hab)]
  simp [h.1]

theorem IsIwahoriMatrix₃.mem_integralGL_of_isIwahoriMatrix {g : GL (Fin m) x.K} (h : IsIwahoriMatrix₃ g.val) (h' : Valued.v g.val.det = 1) : g ∈ RamanujanSelberg.KO x.v m := by
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]
  exact SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun a b => Valued.toNormedField.norm_le_one_iff.2 (h.int a b),
    by rw [SymplecticTransfer.norm_of_val x.v (k := 0) (by rw [h']; rfl)]; simp⟩

theorem IsIwahoriMatrix₃.det_one {g : Matrix (Fin m) (Fin m) x.K} (h : IsIwahoriMatrix₃ g) : Valued.v g.det = 1 := by
  rw [Matrix.det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin m)))]
  have h1 : Valued.v (Equiv.Perm.sign (1 : Equiv.Perm (Fin m)) • ∏ a, g ((1 : Equiv.Perm (Fin m)) a) a) = 1 := by
    simp [map_prod, h.diagonalUnit₆]
  rw [Valuation.map_add_eq_of_lt_left, h1]
  rw [h1]
  refine Valuation.map_sum_lt' _ one_pos fun p hp => ?_
  have hp' : p ≠ 1 := (Finset.mem_erase.1 hp).1
  obtain ⟨a, ha⟩ : ∃ a, a < p a := by
    by_contra hne
    push Not at hne
    refine hp' (Equiv.ext fun a => ?_)
    have hs : ∑ b, (p b).val = ∑ b : Fin m, b.val := Equiv.sum_comp p (fun b : Fin m => b.val)
    exact Fin.ext ((Finset.sum_eq_sum_iff_of_le (fun b _ => Fin.le_def.1 (hne b))).1 hs a (Finset.mem_univ a))
  have e : ∀ z : x.K, Valued.v (Equiv.Perm.sign p • z) = Valued.v z := fun z => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with e | e <;> simp [e, Units.smul_def]
  rw [e, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (Finset.prod_le_one' fun b _ => h.int _ _)) (h.low _ _ ha)

variable (σ : LocalCorrespondence.Irr x n) {i : ℕ} (χ : x.K →*₀ ℂ)

def f2 : Fin (n - i) ↪ Fin n :=
  ⟨fun a => ⟨i + a.val, by omega⟩, fun a b h => Fin.ext (by simpa using h)⟩

variable (hi : i ≤ n)

def f1 : Fin i ↪ Fin n := Fin.castLEEmb hi

theorem f1_mono : StrictMono (f1 hi) := fun _ _ h => h
theorem f2_mono : StrictMono (f2 (n := n) (i := i)) := fun a b h => by
  show i + a.val < i + b.val
  exact Nat.add_lt_add_left h i

theorem f1_blk : ListsBlock i (f1 hi) True := fun a =>
  ⟨fun h => ⟨⟨a.val, h.2 trivial⟩, rfl⟩, by rintro ⟨j, rfl⟩; exact iff_true_intro j.isLt⟩

theorem f2_blk : ListsBlock i (f2 (n := n) (i := i)) False := fun a =>
  ⟨fun h => ⟨⟨a.val - i, by have := mt h.1 id; omega⟩, Fin.ext (by have := mt h.1 id; show i + (a.val - i) = a.val; omega)⟩,
    by rintro ⟨j, rfl⟩; exact iff_false_intro (Nat.not_lt.2 (Nat.le_add_right i j.val))⟩

theorem blk_side {f : Fin m ↪ Fin n} {e : Prop} (h : ListsBlock i f e) : Side i f :=
  fun a b => ((h (f a)).2 ⟨a, rfl⟩).trans ((h (f b)).2 ⟨b, rfl⟩).symm

def IsCompactLeviFixed (y : JacquetModuleOfRep σ.π i) : Prop := ∀ k ∈ LeviIntegralPoints₃ x n i, twistedLeviActionOnJacquet σ.π i χ k y = y

variable {σ χ}

theorem IsCompactLeviFixed.block {y : JacquetModuleOfRep σ.π i} (h : IsCompactLeviFixed σ χ y) {f : Fin m ↪ Fin n} (hS : Side i f) {g : GL (Fin m) x.K}
    (hg : g ∈ RamanujanSelberg.KO x.v m) : pB σ i χ hS g y = y :=
  h ⟨emb f g, side_lev i hS g⟩ (Subgroup.mem_subgroupOf.2 (emb_mem_integralGL hg))

include hi in
theorem eq_zero_of_fixed_of_borelQuotient_eq_zero {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) {y : JacquetModuleOfRep σ.π i} (hy : IsCompactLeviFixed σ χ y) (h : jacquetToBorelCoinvariants σ i y = 0) : y = 0 := by
  let S1 := blk_side (f1_blk hi)
  let S2 := blk_side (f2_blk (n := n) (i := i))
  let P1 := pB σ i χ S1
  let P2 := pB σ i χ S2
  have hd : ∀ a b, f1 hi a ≠ f2 (n := n) (i := i) b := fun a b e => by
    have e' : a.val = i + b.val := congrArg Fin.val e
    omega
  have hc : ∀ g1 g2 z, P2 g2 (P1 g1 z) = P1 g1 (P2 g2 z) := fun g1 g2 z => by
    simp only [P1, P2, pB_eq_tauG_emb, ← Module.End.mul_apply, ← map_mul]
    congr 2
    exact Subtype.ext (emb_disj _ _ hd g1 g2).2.symm
  let N := cvU P1
  let Q := quoEnd P2 N fun g => Submodule.span_le.2 <| by
    rintro _ ⟨u, a, hu, rfl⟩
    exact Submodule.subset_span ⟨u, P2 g a, hu, by rw [map_sub, hc]⟩
  have hQ : ∀ g z, Q g (N.mkQ z) = N.mkQ (P2 g z) := fun g z => rfl
  have hsQ : IsUnipotentSmooth Q := fun z => by
    obtain ⟨z, rfl⟩ := N.mkQ_surjective z
    obtain ⟨j, hj⟩ := smooth_pB_of_strictMono σ i χ S2 f2_mono z
    exact ⟨j, fun g hg hb => by rw [hQ, hj g hg hb]⟩
  have hle : LeviUnipotentSpan σ i χ ≤ (cvU Q).comap N.mkQ := Submodule.span_le.2 <| by
    rintro _ ⟨u, a, hu, rfl⟩
    obtain ⟨u1, h1⟩ := IsUpperUnitriangularMatrix₅.isUnit (L := u.1.val.submatrix (f1 hi) (f1 hi))
      ⟨fun a => hu.1 _, fun a b hab => hu.2 _ _ ((f1_mono hi).lt_iff_lt.2 hab)⟩
    obtain ⟨u2, h2⟩ := IsUpperUnitriangularMatrix₅.isUnit (L := u.1.val.submatrix (f2 (n := n) (i := i)) f2)
      ⟨fun a => hu.1 _, fun a b hab => hu.2 _ _ (f2_mono.lt_iff_lt.2 hab)⟩
    have hU1 : IsUpperUnitriangularMatrix₅ u1.val := by rw [h1]; exact ⟨fun a => hu.1 _, fun a b hab => hu.2 _ _ ((f1_mono hi).lt_iff_lt.2 hab)⟩
    have hU2 : IsUpperUnitriangularMatrix₅ u2.val := by rw [h2]; exact ⟨fun a => hu.1 _, fun a b hab => hu.2 _ _ (f2_mono.lt_iff_lt.2 hab)⟩
    have e : u = ⟨emb (f1 hi) u1, side_lev i S1 _⟩ * ⟨emb f2 u2, side_lev i S2 _⟩ := by
      refine Subtype.ext (Units.ext (Matrix.ext fun c d => ?_))
      rw [Subgroup.coe_mul, (emb_disj _ _ hd u1 u2).1, Matrix.sub_apply, Matrix.add_apply]
      by_cases hc1 : ∃ j, f1 hi j = c <;> by_cases hd1 : ∃ j, f1 hi j = d
      · obtain ⟨c, rfl⟩ := hc1; obtain ⟨d, rfl⟩ := hd1
        rw [emb_in, h1, emb_out _ _ _ _ (fun hh => hd c hh.1.choose hh.1.choose_spec.symm), add_sub_cancel_right]
        rfl
      · have hd2 : d.val < i → False := fun hh => hd1 ⟨⟨d, hh⟩, rfl⟩
        have hc2 : c.val < i := by obtain ⟨j, rfl⟩ := hc1; exact j.isLt
        rw [u.2 c d (by tauto), emb_out _ _ _ _ (fun hh => hd1 hh.2),
          emb_out _ _ _ _ (fun hh => hd hc1.choose hh.1.choose (hc1.choose_spec.trans hh.1.choose_spec.symm)),
          one_apply_ne (by rintro rfl; exact hd2 hc2)]
        simp
      · have hc2 : c.val < i → False := fun hh => hc1 ⟨⟨c, hh⟩, rfl⟩
        have hd2 : d.val < i := by obtain ⟨j, rfl⟩ := hd1; exact j.isLt
        rw [u.2 c d (by tauto), emb_out _ _ _ _ (fun hh => hc1 hh.1),
          emb_out _ _ _ _ (fun hh => hd hd1.choose hh.2.choose (hd1.choose_spec.trans hh.2.choose_spec.symm)),
          one_apply_ne (by rintro rfl; exact hc2 hd2)]
        simp
      · obtain ⟨c, rfl⟩ : ∃ j, f2 (n := n) (i := i) j = c :=
          (f2_blk c).1 (iff_false_intro fun hh => hc1 ⟨⟨c, hh⟩, rfl⟩)
        obtain ⟨d, rfl⟩ : ∃ j, f2 (n := n) (i := i) j = d :=
          (f2_blk d).1 (iff_false_intro fun hh => hd1 ⟨⟨d, hh⟩, rfl⟩)
        rw [emb_in, h2, emb_out _ _ _ _ (fun hh => hc1 hh.1), add_sub_cancel_left]
        rfl
    show N.mkQ _ ∈ cvU Q
    have e' : twistedLeviActionOnJacquet σ.π i χ u a - a = (P1 u1 (P2 u2 a) - P2 u2 a) + (P2 u2 a - a) := by
      rw [sub_add_sub_cancel, e, map_mul]; rfl
    rw [e', map_add, show N.mkQ (P1 u1 (P2 u2 a) - P2 u2 a) = 0 from
      (Submodule.Quotient.mk_eq_zero N).2 (Submodule.subset_span ⟨u1, _, hU1, rfl⟩), zero_add, map_sub, ← hQ]
    exact Submodule.subset_span ⟨u2, _, hU2, rfl⟩
  have h0 : N.mkQ y = 0 := eq_zero_of_iwahoriFixed_mem_coinvariantsKer hϖ hsQ (fun g hg => by rw [hQ, hy.block S2 (hg.mem_integralGL_of_isIwahoriMatrix hg.det_one)])
    (hle (mem_NL_of_borelQuotient_eq_zero σ i χ h))
  exact eq_zero_of_iwahoriFixed_mem_coinvariantsKer hϖ (smooth_pB_of_strictMono σ i χ S1 (f1_mono hi)) (fun g hg => hy.block S1 (hg.mem_integralGL_of_isIwahoriMatrix hg.det_one))
    ((Submodule.Quotient.mk_eq_zero N).1 h0)

theorem fx_of_mem_jacquetEigenspace {y : Jac σ i} (hy : y ∈ JacquetModuleEigenspace σ i χ) : IsCompactLeviFixed σ χ y := fun k hk => ArtinGaloisProofs.JacquetOperatorsCommute.fixed_of_mem_jacquetEigenspace σ χ hy k hk

def BlockOperatorOnCoinvariants (σ : LocalCorrespondence.Irr x n) (χ : x.K →*₀ ℂ) (i : ℕ) {m : ℕ} (f : Fin m ↪ Fin n) (r : ℕ) : Module.End ℂ (BorelCoinvariantModule σ) :=
  (SymplecticTransfer.δnh x.v (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m r)) : ℂ) • ∑ S ∈ powersetCard r univ, ((SymplecticTransfer.δnh x.v (LocalHarmonicAnalysis.Sph.ind S) : ℂ))⁻¹ •
    TwistedDiagonalAction σ i χ (Function.extend f (fun a => SymplecticTransfer.unif x.v ^ LocalHarmonicAnalysis.Sph.ind S a) fun _ => 1)

theorem blockOperator_sub_pow_eq_zero_of_genEigenvector [NeZero m] {f : Fin m ↪ Fin n} {e : Prop} (hB : ListsBlock i f e) (hf : StrictMono f) {ϖ : x.Kˣ}
    (hu : RamanujanSelberg.Unif x.v ϖ) {r : ℕ} (hr : r ≤ m) {p : Fin n → Prop} (hin : i ≤ n) (hp : ∀ j, p (f j) ↔ j.val < r)
    (hp' : ∀ a, p a → ∃ j, f j = a) {c : ℂ} {y : Jac σ i} (hy : y ∈ JacquetModuleEigenspace σ i χ)
    (h : GEv (hkQ σ i χ (ArtinGaloisProofs.f43.dg ϖ p)) c y) : ∃ k : ℕ, ((BlockOperatorOnCoinvariants σ χ i f r - c • 1) ^ k) (jacquetToBorelCoinvariants σ i y) = 0 := by
  rw [← ArtinGaloisProofs.f43.genEigenvector_iff_exists_pow]
  let Q : Jac σ i →ₗ[ℂ] BorelCoinvariantModule σ := jacquetToBorelCoinvariants σ i
  refine (ArtinGaloisProofs.f43.genEigenvector_transfer Q (JacquetModuleEigenspace σ i χ) ?_ ?_ ?_ c hy).1 h
  · exact fun v hv h0 => eq_zero_of_fixed_of_borelQuotient_eq_zero hin hu (fx_of_mem_jacquetEigenspace hv) h0
  · intro v hv
    rw [← ArtinGaloisProofs.JacquetOperatorsCommute.jacquetHeckeOperator_eq_hkQ σ χ ⟨ArtinGaloisProofs.f43.dg ϖ p, diag_lev i _⟩ hv]
    exact ArtinGaloisProofs.JacquetOperatorsCommute.jacquetHeckeOperator_mem σ χ _ hv
  · intro v hv
    rw [ArtinGaloisProofs.f43.heckeOnJacquet_eq_leviHeckeOnJacquet hu]
    refine (blockOperator_eq_satake_sum σ χ hB hf hu hr hp hp' (fx_of_mem_jacquetEigenspace hv)).trans ?_
    simp only [BlockOperatorOnCoinvariants, LinearMap.smul_apply, LinearMap.sum_apply]
    rfl

end ArtinGaloisProofs.BorelFunctionalGoodOrdering
