import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.FlagPreservingDerivation.Main
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.FlagPreservingDerivation.Span
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.FlaggedDualDerivations
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA IsLocalRing TrivSqZeroExt

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {E : ImagQuad p} {F : Fld E} {n : ℕ} {S : F.Lev}
  {𝔭 : Ideal (𝒰 O F n)}

set_option maxHeartbeats 4000000 in
theorem exists_flagged_derivation_of_galois (hp : 𝔭.IsPrime) (ge : Cond.all O n {} S ≤ 𝔭)
    (h0 : (p : 𝒰 O F n) ∉ 𝔭) (ht : ∀ j, (uS O F n).t j ∉ 𝔭)
    (s : ∀ v, SpansAt (fun g => ((uS O F n).c v g).y) (Gal.tri n _ (up v.1)) 𝔭)
    {d : 𝕋 O F n →ₗ[O] 𝒰 O F n ⧸ 𝔭} (hw : d (uT O F n).w = 0)
    (hf : ∀ v g, ∃ c : ℕ, c ≠ 0 ∧ (c : 𝒰 O F n ⧸ 𝔭) * d ((uT O F n).f S v g) = 0)
    (hT : ∀ g, data O F n ((uT O F n).T S g) - ((uS O F n).mat g).trace ∈ sols O n S)
    {u₀ : 𝒰 O F n ⧸ 𝔭} (hu₀ : u₀ ≠ 0) {d₀ : 𝒰 O F n →ₗ[O] 𝒰 O F n ⧸ 𝔭}
    (hd₀ : d₀ ∈ Tan (Ideal.Quotient.mkₐ O 𝔭) (sols O n S))
    (ht₀ : ∀ j, d₀ ((uS O F n).t j) = 0) (hdata : ∀ r, d₀ (data O F n r) = u₀ * d r) :
    ∃ u ≠ 0, ∃ d' ∈ Tan (Ideal.Quotient.mkₐ O 𝔭) (Cond.all O n {} S), ∀ r, d' (data O F n r) = u * d r := by
  classical
  haveI := hp
  set P := uS O F n with hPdef
  set q : 𝒰 O F n →+* 𝒰 O F n ⧸ 𝔭 := Ideal.Quotient.mk 𝔭 with hqdef
  set K := FractionRing (𝒰 O F n ⧸ 𝔭)
  set ι : 𝒰 O F n ⧸ 𝔭 →+* K := algebraMap _ _ with hιdef
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  have hιne : ∀ a, a ≠ 0 → ι a ≠ 0 := fun a ha => by rwa [Ne, map_eq_zero_iff ι hι]
  have hmk : ∀ r, Ideal.Quotient.mkₐ O 𝔭 r = q r := fun r => rfl
  have hqs : ∀ r ∈ sols O n S, q r = 0 := fun r hr =>
    Ideal.Quotient.eq_zero_iff_mem.2 (ge (Ideal.mem_sup_left hr))
  have hqeq : ∀ r, Cond.Eqn O ({} : Cond F) P.toLoc r → q r = 0 := fun r hr =>
    Ideal.Quotient.eq_zero_iff_mem.2 (ge (Ideal.mem_sup_right (Ideal.subset_span hr)))
  have hqt : ∀ j, q (P.t j) ≠ 0 := fun j h => ht j (Ideal.Quotient.eq_zero_iff_mem.1 h)
  have hwt : ∀ i k, wt (q ∘ P.t) i k ≠ 0 := fun i k => by
    simp only [wt]
    refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
    split_ifs
    · exact hqt j
    · exact one_ne_zero
  have hδ : ∀ v g i, q (P.δ v g i) ≠ 0 := fun v g i =>
    ((unit_one_add (O' := O) (SCo.loc (LCo.par (PCo.δ v g i)) : SCo F n)).map q).ne_zero
  have hnat : ∀ m : ℕ, m ≠ 0 → (m : 𝒰 O F n ⧸ 𝔭) ≠ 0 := natCast_ne_zero' h0
  haveI : CharZero K := charZero_of_inj_zero fun m hm => by
    by_contra hne
    exact hnat m hne (hι (by rw [map_natCast, map_zero]; exact hm))
  have hdδ : ∀ v g i, data O F n ((uT O F n).δ v g i) = P.δ v g i := fun v g i =>
    congrArg (fun Q : Dat F n (𝒰 O F n) => Q.δ v g i) (map_data (O := O) (F := F) (n := n))
  have hdw : data O F n (uT O F n).w = P.w :=
    congrArg (fun Q : Dat F n (𝒰 O F n) => Q.w) (map_data (O := O) (F := F) (n := n))
  have hdf : ∀ v g, d ((uT O F n).f S v g) = 0 := fun v g => by
    obtain ⟨c, hc, e⟩ := hf v g
    exact (mul_eq_zero.1 e).resolve_left (hnat c hc)
  haveI : IsLocalRing (𝒰 O F n ⧸ 𝔭) := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  haveI : IsLocalRing (TrivSqZeroExt (𝒰 O F n ⧸ 𝔭) (𝒰 O F n ⧸ 𝔭)) := trivSqZeroExt_isLocalRing₂
  haveI : IsLocalHom q := isLocalHom_of_surj q Ideal.Quotient.mk_surjective
  have toPt : ∀ d₁ : 𝒰 O F n →ₗ[O] 𝒰 O F n ⧸ 𝔭, d₁ ∈ Tan (Ideal.Quotient.mkₐ O 𝔭) (sols O n S) →
      ∃ φ : 𝒰 O F n →ₐ[O] TrivSqZeroExt (𝒰 O F n ⧸ 𝔭) (𝒰 O F n ⧸ 𝔭), (∀ r, (φ r).fst = q r) ∧ (∀ r, (φ r).snd = d₁ r) ∧
        IsSol S (P.map φ) := fun d₁ hd₁ => by
    haveI : IsLocalHom (toDual (Ideal.Quotient.mkₐ O 𝔭) d₁ hd₁.1) := ⟨fun a ha =>
      isUnit_of_map_unit q a (by simpa using isUnit_iff_isUnit_fst.1 ha)⟩
    refine ⟨toDual (Ideal.Quotient.mkₐ O 𝔭) d₁ hd₁.1, fun r => toDual_fst _ _ _ r, fun r => toDual_snd _ _ _ r,
      isSol_of_le _ fun r hr => ?_⟩
    rw [RingHom.mem_ker]
    ext
    · rw [toDual_fst, hmk, hqs r hr]; rfl
    · rw [toDual_snd, hd₁.2 r hr]; rfl
  obtain ⟨φ₀, hφf, hφs, hP0⟩ := toPt d₀ hd₀
  have hφt : (fun j => φ₀ (P.t j)) = fun j => inl (q (P.t j)) := funext fun j => by
    ext
    · rw [hφf]; rfl
    · rw [hφs, ht₀]; rfl
  let A : ∀ v : WildPrime F, Dec v.1 → Gal.Mat n (𝒰 O F n ⧸ 𝔭) := fun v g => toMat (q ∘ P.t) ((P.c v g).y.map q)
  let Dm : ∀ v : WildPrime F, Dec v.1 → Gal.Mat n (𝒰 O F n ⧸ 𝔭) := fun v g => toMat (q ∘ P.t) ((P.c v g).y.map d₀)
  let M : ∀ v : WildPrime F, Dec v.1 → Gal.Mat n (TrivSqZeroExt (𝒰 O F n ⧸ 𝔭) (𝒰 O F n ⧸ 𝔭)) :=
    fun v g => toMat (fun j => φ₀ (P.t j)) ((P.c v g).y.map φ₀)
  have hMf : ∀ v g, (M v g).map fst = A v g := fun v g => by
    show (toMat (fun j => φ₀ (P.t j)) ((P.c v g).y.map φ₀)).map fst = toMat (q ∘ P.t) ((P.c v g).y.map q)
    rw [hφt, toMat_fst]
    congr 1; ext a b; exact hφf _
  have hMs : ∀ v g, (M v g).map snd = Dm v g := fun v g => by
    show (toMat (fun j => φ₀ (P.t j)) ((P.c v g).y.map φ₀)).map snd = toMat (q ∘ P.t) ((P.c v g).y.map d₀)
    rw [hφt, toMat_snd]
    congr 1; ext a b; exact hφs _
  have hMmul : ∀ v g h, M v (g * h) = M v g * M v h := fun v g h => by
    have e : ((P.c v (g * h)).y.map φ₀) = triangularAlgebraMul (fun j => φ₀ (P.t j)) ((P.c v g).y.map φ₀) ((P.c v h).y.map φ₀) :=
      congrArg El.y ((hP0.comp v).mul g h)
    show toMat _ _ = toMat _ _ * toMat _ _
    rw [e, toMat_orderMul]
  have hM1 : ∀ v, M v 1 = 1 := fun v => by
    have e : ((P.c v 1).y.map φ₀) = 1 := congrArg El.y (hP0.comp v).one
    show toMat _ _ = 1
    rw [e, toMat_one]
  let ρ : ∀ v : WildPrime F, Dec v.1 →* Gal.Mat n K := fun v =>
    { toFun := fun g => (A v g).map ι
      map_one' := by
        show (A v 1).map ι = 1
        rw [← hMf, hM1, Matrix.map_one _ (by simp) (by simp), Matrix.map_one _ (by simp) (by simp)]
      map_mul' := fun g h => by
        show (A v (g * h)).map ι = (A v g).map ι * (A v h).map ι
        rw [← hMf, ← hMf, ← hMf, hMmul, map_fst_mul, Matrix.map_mul] }
  have hρ : ∀ v g, ρ v g = (A v g).map ι := fun v g => rfl
  have hchr : ∀ v g i, q ((P.c v g).y i i) = q (P.δ v g i) := fun v g i =>
    sub_eq_zero.1 (by rw [← map_sub]; exact hqeq _ (.chr v g i))
  have hρii : ∀ v g i, ρ v g i i = ι (q (P.δ v g i)) := fun v g i => by
    rw [hρ]; simp [A, toMat_apply, hchr]
  let ψ : ∀ v : WildPrime F, Dec v.1 → Fin (n + 1) → K := fun v g i => ι (d₀ (P.δ v g i)) / ι (q (P.δ v g i))
  have hψρ : ∀ v g i, ψ v g i * ρ v g i i = ι (d₀ (P.δ v g i)) := fun v g i => by
    rw [hρii]; exact div_mul_cancel₀ _ (hιne _ (hδ v g i))
  have hψ : ∀ v g h, ψ v (g * h) = ψ v g + ψ v h := fun v g h => by
    funext i
    have e : φ₀ (P.δ v (g * h) i) = φ₀ (P.δ v g i) * φ₀ (P.δ v h i) := ((hP0.chr v i).mul g h)
    have e1 := congrArg fst e
    have e2 := congrArg snd e
    rw [fst_mul', hφf, hφf, hφf] at e1
    rw [snd_mul', hφf, hφf, hφs, hφs, hφs] at e2
    have a1 := hιne _ (hδ v g i)
    have a2 := hιne _ (hδ v h i)
    simp only [ψ, Pi.add_apply, e1, e2, map_mul, map_add]
    rw [div_add_div _ _ a1 a2]
    ring
  have hcoc : ∀ v g h, (Dm v (g * h)).map ι = (Dm v g).map ι * ρ v h + ρ v g * (Dm v h).map ι := fun v g h => by
    have e : (M v (g * h)).map snd = (M v g * M v h).map snd := by rw [hMmul]
    rw [hMs, map_snd_mul, hMf, hMf, hMs, hMs] at e
    rw [e, mmap_add, Matrix.map_mul, Matrix.map_mul]
    exact add_comm _ _
  have htr : ∀ v g, ((Dm v g).map ι).trace = ∑ i, ψ v g i * ρ v g i i := fun v g => by
    simp only [hψρ]
    have hfr : triangularAlgebraMul (fun j => φ₀ (P.t j)) ((P.x g).y.map φ₀) ((P.j v).y.map φ₀) =
        triangularAlgebraMul (fun j => φ₀ (P.t j)) ((P.j v).y.map φ₀) ((P.c v g).y.map φ₀) := congrArg El.y (hP0.frame v g)
    set J := toMat (fun j => φ₀ (P.t j)) ((P.j v).y.map φ₀)
    set X := toMat (fun j => φ₀ (P.t j)) ((P.x g).y.map φ₀)
    have hXJ : X * J = J * M v g := by
      show toMat _ _ * toMat _ _ = toMat _ _ * toMat _ _
      rw [← toMat_orderMul, ← toMat_orderMul, hfr]
    have hJ : IsUnit J.det := by
      have e : J = (toMat P.t (P.j v).y).map φ₀ := (map_toMat P.t φ₀.toRingHom _).symm
      have := (isUnit_det_j (O := O) v).map φ₀.toRingHom
      rw [RingHom.map_det, RingHom.mapMatrix_apply] at this
      rw [e]; exact this
    have htrM : (M v g).trace = X.trace := by
      have e1 : M v g = J⁻¹ * (X * J) := by
        rw [hXJ, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul J hJ, Matrix.one_mul]
      rw [e1, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv J hJ, Matrix.mul_one]
    have hX : X = (P.mat g).map φ₀ := (map_toMat P.t φ₀.toRingHom _).symm
    have hsnd : ((M v g).trace).snd = (Dm v g).trace := by
      rw [← hMs]; simp [Matrix.trace, TrivSqZeroExt.snd_sum]
    have hXs : (X.trace).snd = d₀ (P.mat g).trace := by
      rw [hX, ← hφs]; congr 1; simp [Matrix.trace, map_sum]
    have h1 : (Dm v g).trace = d₀ (P.mat g).trace := by rw [← hsnd, htrM, hXs]
    have h2 : d₀ (P.mat g).trace = d₀ (data O F n ((uT O F n).T S g)) := by
      have := hd₀.2 _ (hT g); rw [map_sub, sub_eq_zero] at this; exact this.symm
    have h3 : d ((uT O F n).T S g) = ∑ i, d ((uT O F n).δ v g i) := by
      have := hdf v g
      simp only [Dat.f, map_sub, map_sum, sub_eq_zero] at this
      exact this
    have h4 : (Dm v g).trace = ∑ i, d₀ (P.δ v g i) := by
      rw [h1, h2, hdata, h3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hdata, hdδ]
    simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, ← map_sum]
    congr 1
    rw [map_sum]; exact h4
  have hflag : ∀ v : WildPrime F, ∃ x : Gal.Mat n K, ∀ g, (Dm v g).map ι + ρ v g * x - x * ρ v g ∈ Gal.tri n K (up v.1) ∧
      ∀ i, ((Dm v g).map ι + ρ v g * x - x * ρ v g) i i = ψ v g i * ρ v g i i := fun v =>
    exists_flag (ρ v) (span_tri P.t ht (fun g => (P.c v g).y) (ρ v) (fun g => rfl)
        (fun g i k hik => Ideal.Quotient.eq_zero_iff_mem.1 (hqeq _ (.tri v g i k hik))) (s v))
      (fun g => (Dm v g).map ι) (hcoc v) (ψ v) (hψ v) (htr v)
  choose x hx using hflag
  haveI : Fintype (WildPrime F) := Fintype.ofFinite _
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (M := nonZeroDivisors (𝒰 O F n ⧸ 𝔭)) (S := K)
    (Finset.univ : Finset (WildPrime F × Fin (n + 1) × Fin (n + 1))) fun z => x z.1 z.2.1 z.2.2 / ι (wt (q ∘ P.t) z.2.1 z.2.2)
  have hb' : ∀ v i k, ∃ y, ι y = (b : 𝒰 O F n ⧸ 𝔭) • (x v i k / ι (wt (q ∘ P.t) i k)) := fun v i k =>
    hb (v, i, k) (Finset.mem_univ _)
  choose Xt hXt using hb'
  set σ : 𝒰 O F n ⧸ 𝔭 := (b : 𝒰 O F n ⧸ 𝔭)
  have hσ : σ ≠ 0 := nonZeroDivisors.coe_ne_zero b
  have hXt' : ∀ v, (toMat (q ∘ P.t) (Matrix.of (Xt v))).map ι = ι σ • x v := fun v => by
    ext i k
    have h1 := hXt v i k
    rw [Algebra.smul_def, ← hιdef] at h1
    have hw := hιne _ (hwt i k)
    show ι (wt (q ∘ P.t) i k * Xt v i k) = ι σ * x v i k
    rw [map_mul, h1, mul_left_comm]
    congr 1
    rw [mul_comm]
    exact div_mul_cancel₀ _ hw
  obtain ⟨D, hD, hDdata, hDt, hDc⟩ := exists_move (O := O) (S := S) (fun r hr => ge (Ideal.mem_sup_left hr))
    (fun v => Matrix.of (Xt v))
  set d' : 𝒰 O F n →ₗ[O] 𝒰 O F n ⧸ 𝔭 := σ • d₀ + D with hd'def
  have hd'T : d' ∈ Tan (Ideal.Quotient.mkₐ O 𝔭) (sols O n S) := add_mem (Submodule.smul_mem _ σ hd₀) hD
  have hd'app : ∀ r, d' r = σ * d₀ r + D r := fun r => rfl
  have hd't : ∀ j, d' (P.t j) = 0 := fun j => by rw [hd'app, ht₀, hDt, mul_zero, add_zero]
  have hd'data : ∀ r, d' (data O F n r) = σ * u₀ * d r := fun r => by
    rw [hd'app, hdata, hDdata, add_zero, mul_assoc]
  have hd'δ : ∀ v g i, d' (P.δ v g i) = σ * d₀ (P.δ v g i) := fun v g i => by
    rw [hd'app, ← hdδ, hDdata, add_zero]
  have hd'w : d' P.w = 0 := by rw [← hdw, hd'data, hw, mul_zero]
  have hmat : ∀ v g, (toMat (q ∘ P.t) ((P.c v g).y.map d')).map ι =
      ι σ • ((Dm v g).map ι + ρ v g * x v - x v * ρ v g) := fun v g => by
    have e : (P.c v g).y.map d' = σ • (P.c v g).y.map d₀ +
        (triangularAlgebraMul (q ∘ P.t) ((P.c v g).y.map q) (Matrix.of (Xt v)) - triangularAlgebraMul (q ∘ P.t) (Matrix.of (Xt v)) ((P.c v g).y.map q)) := by
      ext i k
      rw [Matrix.map_apply, hd'app, hDc]
      rfl
    have lin : ∀ (a : 𝒰 O F n ⧸ 𝔭) (Y Z W : Gal.Mat n (𝒰 O F n ⧸ 𝔭)),
        toMat (q ∘ P.t) (a • Y + (Z - W)) = a • toMat (q ∘ P.t) Y + (toMat (q ∘ P.t) Z - toMat (q ∘ P.t) W) := by
      intro a Y Z W; ext i k; simp [toMat_apply]; ring
    rw [e, lin, toMat_orderMul, toMat_orderMul, mmap_add, mmap_smul, mmap_sub, Matrix.map_mul, Matrix.map_mul, hXt']
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub, add_sub_assoc]
    rfl
  have hmat_ik : ∀ v g i k, ι (wt (q ∘ P.t) i k) * ι (d' ((P.c v g).y i k)) =
      ι σ * ((Dm v g).map ι + ρ v g * x v - x v * ρ v g) i k := fun v g i k => by
    have := congrFun₂ (hmat v g) i k
    rw [Matrix.smul_apply, smul_eq_mul] at this
    rw [← this, Matrix.map_apply, toMat_apply, map_mul, Matrix.map_apply]
  have hd'tri : ∀ v g i k, Out (up v.1) i k → d' ((P.c v g).y i k) = 0 := fun v g i k hik => by
    have := hmat_ik v g i k
    rw [(hx v g).1 i k hik, mul_zero] at this
    exact hι (by rw [map_zero]; exact (mul_eq_zero.1 this).resolve_left (hιne _ (hwt i k)))
  have hd'chr : ∀ v g i, d' ((P.c v g).y i i) = d' (P.δ v g i) := fun v g i => by
    have := hmat_ik v g i i
    rw [(hx v g).2 i, hψρ, wt_self, map_one, one_mul, ← map_mul, ← hd'δ] at this
    exact hι this
  obtain ⟨φ', hφ'f, hφ's, hP'⟩ := toPt d' hd'T
  have hd'tors : ∀ (v : WildPrime F) (g : Dec v.1) (j : Fin n), ↑g ∈ Tors v.1 → d' ((P.c v g).e j) = 0 := fun v g j m => by
    have ha := ((hP'.tors v g m).2 j)
    have hy : (P.c v g).y.map φ' ∈ Gal.tri n _ (up v.1) := fun i k hik => by
      ext
      · rw [Matrix.map_apply, hφ'f]; exact hqeq _ (.tri v g i k hik)
      · rw [Matrix.map_apply, hφ's]; exact hd'tri v g i k hik
    have hdiag : ∀ i, ((P.c v g).y.map φ') i i = 1 := fun i => by
      have h1 : φ' (P.δ v g i) = 1 := (hP'.chr v i).tors g m
      rw [Matrix.map_apply]
      refine Eq.trans ?_ h1
      ext
      · rw [hφ'f, hφ'f, hchr]
      · rw [hφ's, hφ's, hd'chr]
    have hmin := minor_tri (fun j => φ' (P.t j)) hy j
    simp only [hdiag, Finset.prod_const_one] at hmin
    have e : (fun j => φ' (P.t j)) j * φ' ((P.c v g).e j) = 0 := by
      have : ((P.map φ').c v g).a (P.map φ').t j = minor (fun j => φ' (P.t j)) j ((P.c v g).y.map φ') -
          (fun j => φ' (P.t j)) j * φ' ((P.c v g).e j) := rfl
      rw [ha, hmin] at this
      linear_combination this
    have e2 := congrArg snd e
    have htj : φ' (P.t j) = inl (q (P.t j)) := by
      ext
      · rw [hφ'f]; rfl
      · rw [hφ's, hd't]; rfl
    simp only [htj, inl_mul_snd, hφ's, TrivSqZeroExt.snd_zero] at e2
    exact (mul_eq_zero.1 e2).resolve_left (hqt j)
  refine ⟨σ * u₀, mul_ne_zero hσ hu₀, d', ⟨hd'T.1, fun r hr => ?_⟩, hd'data⟩
  have hr' : r ∈ sols O n S ⊔ Cond.ideal O ({} : Cond F) P.toLoc := hr
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hr'
  rw [map_add, hd'T.2 y hy, zero_add]
  have hz' : z ∈ Submodule.span (𝒰 O F n) {r | Cond.Eqn O ({} : Cond F) P.toLoc r} := hz
  clear hz hr hr'
  induction hz' using Submodule.span_induction with
  | mem x hx =>
    cases hx with
    | w => exact hd'w
    | tri v g i k a => exact hd'tri v g i k a
    | chr v g i => rw [map_sub, hd'chr, sub_self]
    | tors v g j a => exact hd'tors v g j a
    | wt v g i h a b => exact absurd a (by simp)
    | zero j a => exact absurd a (by simp)
    | cut v g i k a => obtain ⟨_, h, _⟩ := a; exact absurd h (by simp)
    | half v g i k a b => exact absurd a (by simp)
    | tie v g i k a => exact absurd a (by simp)
    | modp c a b => exact (a : False).elim
  | zero => exact map_zero d'
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul a b hb ih =>
    have hqb : q b = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (ge (Ideal.mem_sup_right hb))
    rw [smul_eq_mul, hd'T.1, ih, mul_zero, zero_add, hmk, hqb, zero_mul]

end ArtinAllFieldsProofs.FlaggedDualDerivations
