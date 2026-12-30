import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesQuotients
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting

open scoped TensorProduct Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PolarisedDeformation PolarisedDeformation.th3

namespace TotallyRealModularity.H.l
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {A : CompleteNoetherianLocalAlgebra E} {a : ℕ}

theorem ex_scale (s : Finset (Ql l)) : ∃ k : ℕ, ∀ e ∈ s, ‖(l : Ql l) ^ k * e‖ ≤ 1 := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (∑ e ∈ s, ‖e‖ + 1) by positivity) (norm_l (l := l))
  refine ⟨k, fun e he => ?_⟩
  have h1 : ‖e‖ ≤ ∑ e ∈ s, ‖e‖ + 1 := by
    have := Finset.single_le_sum (f := fun e : Ql l => ‖e‖) (fun _ _ => norm_nonneg _) he
    linarith
  have h0 : (0 : ℝ) < ∑ e ∈ s, ‖e‖ + 1 := by positivity
  rw [norm_mul, norm_pow]
  rw [lt_div_iff₀ h0] at hk
  calc ‖(l : Ql l)‖ ^ k * ‖e‖ ≤ ‖(l : Ql l)‖ ^ k * (∑ e ∈ s, ‖e‖ + 1) := by gcongr
    _ ≤ 1 := hk.le

theorem sum_left {F : IntermediateField E (Ql l)} {n : ℕ} (b : Module.Basis (Fin n) E F) (x : F) (j : Fin n) :
    ∑ i, ((b i : F) : Ql l) * ((Algebra.leftMulMatrix b x i j : E) : Ql l) = ((x * b j : F) : Ql l) := by
  conv_rhs => rw [← b.sum_repr (x * b j)]
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.leftMulMatrix_eq_repr_mul, IntermediateField.coe_smul, Algebra.smul_def, mul_comm]
  rfl

theorem bar_sum (S : Finset (Ql l × A.R)) (x : Pt A) :
    bar x (∑ p ∈ S, p.1 ⊗ₜ[OE E] p.2) = ∑ p ∈ S, p.1 * x p.2 := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun p _ => by simp [bar]

theorem bar_rat {W : Set (Pt A)} {y : Pt A} (rat : ∀ r, y r ∈ E) (hv : van A W ≤ RingHom.ker y)
    (c : Ql l ⊗[OE E] A.R) (hc : ∀ x ∈ W, bar x c = 0) : bar y c = 0 := by
  classical
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset c
  rw [bar_sum]
  simp only [bar_sum] at hc
  let F : IntermediateField E (Ql l) := IntermediateField.adjoin E ((S.image Prod.fst : Finset (Ql l)) : Set (Ql l))
  have : Algebra.IsAlgebraic E (Ql l) := Algebra.IsAlgebraic.tower_top (K := ℚ_[l]) E
  have fF : FiniteDimensional E F := IntermediateField.finiteDimensional_adjoin
    fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let b := Module.finBasis E F
  have memF : ∀ p ∈ S, p.1 ∈ F := fun p hp => IntermediateField.subset_adjoin _ _
    (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hp))
  let af : Ql l × A.R → F := fun p => if h : p ∈ S then ⟨p.1, memF p h⟩ else 0
  have haf : ∀ p ∈ S, ((af p : F) : Ql l) = p.1 := fun p hp => by simp [af, hp]
  let n := Module.finrank E F
  let Mi : Ql l × A.R → Matrix (Fin n) (Fin n) E := fun p => Algebra.leftMulMatrix b (af p)
  obtain ⟨k, hk⟩ := ex_scale (S.biUnion fun p => Finset.univ.image fun q : Fin n × Fin n => ((Mi p q.1 q.2 : E) : Ql l))
  have hMo : ∀ p ∈ S, ∀ i j, (l : Ql l) ^ k * ((Mi p i j : E) : Ql l) ∈ OE E := fun p hp i j => mem_coefficientRing_iff.2
    ⟨mul_mem (pow_mem (natCast_mem E l) k) (Mi p i j).2,
      hk _ (Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩⟩)⟩
  let Mo : Ql l × A.R → Matrix (Fin n) (Fin n) A.R := fun p i j =>
    if h : p ∈ S then algebraMap (OE E) A.R ⟨_, hMo p h i j⟩ else 0
  let L : Matrix (Fin n) (Fin n) A.R := ∑ p ∈ S, p.2 • Mo p
  have hL : ∀ (x : Pt A) i j, x (L i j) = (l : Ql l) ^ k * ∑ p ∈ S, x p.2 * ((Mi p i j : E) : Ql l) := fun x i j => by
    simp only [L, Matrix.sum_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have e : Mo p i j = algebraMap (OE E) A.R ⟨_, hMo p hp i j⟩ := dif_pos hp
    change x (p.2 * Mo p i j) = _
    rw [map_mul, e, AlgHom.commutes]
    change _ * ((l : Ql l) ^ k * _) = _
    ring
  have hdet : ∀ x : Pt A, x L.det = (L.map x).det := fun x => by
    simpa using RingHom.map_det (x : A.R →+* Ql l) L
  have hD : L.det ∈ van A W := ca1.mem_van.2 fun x hx => by
    rw [hdet, ← Matrix.exists_vecMul_eq_zero_iff]
    obtain ⟨i₀⟩ := b.index_nonempty
    refine ⟨fun i => ((b i : F) : Ql l), fun h => b.ne_zero i₀ (Subtype.ext (congrFun h i₀)), ?_⟩
    funext j
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, hL, Pi.zero_apply]
    have e : ∀ i, ((b i : F) : Ql l) * ((l : Ql l) ^ k * ∑ p ∈ S, x p.2 * ((Mi p i j : E) : Ql l)) =
        (l : Ql l) ^ k * ∑ p ∈ S, x p.2 * (((b i : F) : Ql l) * ((Mi p i j : E) : Ql l)) := fun i => by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    simp only [e]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.mul_sum, Mi, sum_left]
    have e2 : ∑ p ∈ S, x p.2 * ((af p * b j : F) : Ql l) = ((b j : F) : Ql l) * ∑ p ∈ S, p.1 * x p.2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [MulMemClass.coe_mul, haf p hp]
      ring
    rw [e2, hc x hx]
    simp
  by_contra hne
  let α : F := ∑ p ∈ S, (⟨y p.2, rat _⟩ : E) • af p
  have hα : ((α : F) : Ql l) = ∑ p ∈ S, p.1 * y p.2 := by
    rw [AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [IntermediateField.coe_smul, haf p hp, Algebra.smul_def, mul_comm]
    rfl
  have hα0 : (l : F) ^ k * α ≠ 0 := mul_ne_zero (pow_ne_zero _ (fun h => l_ne (l := l) (by simpa using congrArg (fun t : F => (t : Ql l)) h)))
    fun h => hne (by rw [← hα, h]; rfl)
  have hu : IsUnit (Algebra.leftMulMatrix b ((l : F) ^ k * α)) := (IsUnit.mk0 _ hα0).map _
  have hd := ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
  have e3 : L.map y = (Algebra.leftMulMatrix b ((l : F) ^ k * α)).map (algebraMap E (Ql l)) := by
    ext i j
    rw [Matrix.map_apply, hL, Matrix.map_apply]
    have e0 : (l : F) ^ k * α = ((l : E) ^ k) • α := by rw [Algebra.smul_def]; simp
    rw [e0, map_smul, map_sum]
    simp only [map_smul, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, map_mul, map_pow, map_natCast, map_sum]
    rfl
  have e4 : y L.det = 0 := hv hD
  rw [hdet, e3] at e4
  have e5 := RingHom.map_det (algebraMap E (Ql l)) (Algebra.leftMulMatrix b ((l : F) ^ k * α))
  apply hd
  apply (algebraMap E (Ql l)).injective
  rw [e5, map_zero]
  simpa using e4

theorem comp_closed (fd : FiniteDimensional ℚ_[l] E) {I : Ideal A.R} {y : Pt A} (rat : ∀ r, y r ∈ E)
    (hG : IsGeometricallyIrreducibleSet A (Comp A I y)) : V A (van A (Comp A I y)) ⊆ Comp A I y := by
  intro x hx
  have hyC : y ∈ Comp A I y := by
    obtain ⟨w, Z, zI, gz, hy, -⟩ := hG.1
    exact ⟨Z, zI, gz, hy, hy⟩
  have hsub : Comp A I y ⊆ V A I := fun z ⟨Z, zI, _, _, hz⟩ => zI hz
  obtain ⟨W, hW, gW, xW, vW⟩ := ca1.gd fd (ca1.van_prime hG) hx
  have hWI : W ⊆ V A I := fun w hw => (ca1.le_van hsub).trans (hW hw)
  have hy : van A W ≤ RingHom.ker y := vW.trans fun r hr => ca1.mem_van.1 hr y hyC
  let Z₁ : Set (Pt A) := {w | w ∈ V A I ∧ ∀ c, (∀ x ∈ W, bar x c = 0) → bar w c = 0}
  have hWZ : W ⊆ Z₁ := fun w hw => ⟨hWI hw, fun c hc => hc w hw⟩
  refine ⟨Z₁, fun w hw => hw.1, ⟨⟨x, hWZ xW⟩, fun c d h => ?_⟩,
    ⟨hsub hyC, fun c hc => bar_rat rat hy c hc⟩, hWZ xW⟩
  rcases gW.2 c d fun w hw => h w (hWZ hw) with e | e
  · exact .inl fun w hw => hw.2 c e
  · exact .inr fun w hw => hw.2 d e

theorem pt_rat {H : Subgroup G} {ρb : Rep a (kl l)} {ρ : Rep a A.R} (Q : Alg)
    (fd : FiniteDimensional ℚ_[l] E) (g : Good l H) (u : IsUniv E H ρb A ρ) {σ : Rep a (Ol l)}
    (hσ : σ ∈ Lifts H ρb) {x : Pt A} (hx : IsPt H ρ (x : A.R →+* Ql l) σ)
    (hE : ∀ g ∈ H, ∀ i j, (gen σ g).val i j ∈ E) (r : A.R) : x r ∈ E := by
  have : Algebra.IsAlgebraic E (Ql l) := Algebra.IsAlgebraic.tower_top (K := ℚ_[l]) E
  have : IsAlgClosure E (Ql l) := ⟨inferInstance, inferInstance⟩
  have : IsGalois E (Ql l) := ⟨⟩
  have key : ∀ s : Ql l ≃ₐ[E] Ql l, s (x r) = x r := fun s => by
    let x' : Pt A := { (s : Ql l →+* Ql l).comp (x : A.R →+* Ql l) with
      commutes' := fun o => by
        have h := s.commutes (⟨o, (mem_coefficientRing_iff.1 o.2).1⟩ : E)
        change s (x (algebraMap _ _ o)) = _
        rw [x.commutes]
        exact h }
    have h' : IsPt H ρ (x' : A.R →+* Ql l) σ := fun g hg => Units.ext <| by
      ext i j
      have e : x ((ρ g).val i j) = (gen σ g).val i j :=
        congrArg (fun M : GL (Fin a) (Ql l) => M.val i j) (hx g hg)
      change s (x ((ρ g).val i j)) = _
      rw [e]
      exact s.commutes (⟨_, hE g hg i j⟩ : E)
    have e := (regIff Q l a E H ρb A ρ fd g u).1 σ hσ
    have := e.unique h' hx
    exact DFunLike.congr_fun this r
  obtain ⟨e, he⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (x r)).2 key
  rw [← he]
  exact e.2

def CjO (H : Subgroup G) (Rv : CompleteNoetherianLocalAlgebra E) (ρv : Rep a Rv.R) (Ix : Ideal Rv.R) : Prop :=
  ∀ x ∈ V Rv Ix, ∀ (x' : Pt Rv) (β : GL (Fin a) (Ol l)),
    (∀ g ∈ H, push (x' : Rv.R →+* Ql l) ρv g =
      cj (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) β) (push (x : Rv.R →+* Ql l) ρv) g) →
    x' ∈ V Rv Ix

theorem fin_nil' (fd : FiniteDimensional ℚ_[l] E) (hF : C.CopFlat) {H : Subgroup G} {ρb : Rep a (kl l)}
    {Rv : CompleteNoetherianLocalAlgebra E} {ρv : Rep a Rv.R} (hU : IsUniv E H ρb Rv ρv) {Ix : Ideal Rv.R} (hT : QuotientEllTorsionFree Rv Ix)
    (hS : CjO H Rv ρv Ix) {B A : CompleteNoetherianLocalAlgebra E} (w : Rv.R →ₐ[OE E] B.R) (u : B.R →ₐ[OE E] A.R)
    {Z : Set (Pt B)} (hZ : ∀ y ∈ Z, y.comp w ∈ V Rv Ix) (hu : van B Z ≤ RingHom.ker u)
    (z : Rv.R →ₐ[OE E] A.R) (δ : GL (Fin a) A.R) (hδ : PolarisedDeformation.One A δ)
    (hz : ∀ g ∈ H, push (z : Rv.R →+* A.R) ρv g =
      cj δ (push ((u.comp w : Rv.R →ₐ[OE E] A.R) : Rv.R →+* A.R) ρv) g) :
    ∀ i ∈ Ix, IsNilpotent (z i) := by
  classical
  let e := (finProdFinEquiv : Fin a × Fin a ≃ Fin (a * a))
  let Cc := th1.psC Rv (a * a)
  let jC := th1.constPowerSeriesAlgHom Rv (a * a)
  let Xm : Matrix (Fin a) (Fin a) Cc.R := fun i j => MvPowerSeries.X (e (i, j))
  have hX : ∀ i j, Xm i j ∈ maximalIdeal Cc.R := fun i j => th1.X_max _
  have hrr : ∀ i j, LocalLiftingRing.A.rr Cc (Xm i j) = 0 := fun i j => by
    rw [← RingHom.mem_ker, LocalLiftingRing.A.ker_residueMap]; exact hX i j
  obtain ⟨U, hU1⟩ := LocalLiftingRing.A.GL_lift Cc (1 + Xm) 1 fun i j => by
    rw [Matrix.add_apply, map_add, hrr, add_zero, Units.val_one, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hUo : PolarisedDeformation.One Cc U := fun i j => by
    rw [hU1, add_sub_cancel_left]; exact hX i j
  have hl := isLift_conjRep (LocalLiftingRing.A.lift_push (𝔠 := maximalIdeal Cc.R) hU.1 jC fun r hr => LocalLiftingRing.A.map_max _ hr) hUo
  obtain ⟨c, hc, -⟩ := hU.2 Cc _ hl
  let J : Ideal Cc.R := Ix.map jC
  have hJT : QuotientEllTorsionFree Cc J := by
    have := hF l E Unit (fun _ => Rv) (a * a) Cc (fun _ => jC) MvPowerSeries.X (fun _ => Ix) fd
      (th1.cop_ps Rv (a * a)) fun _ => hT
    simpa [loI, J] using this
  have h3 : ∀ i ∈ Ix, c i ∈ J.radical := fun i hi => by
    rw [← Ideal.sInf_minimalPrimes]
    refine Submodule.mem_sInf.2 fun p hp => ?_
    have hlp : (l : Cc.R) ∉ p := fun hl' => by
      obtain ⟨y, hy, hy'⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hp hl'
      exact hy (hJT y hy')
    refine ca1.van_le fd hp.1.1 hlp (fun x hx => (hp.1.2.trans hx : J ≤ _)) (ca1.mem_van.2 fun x hx => ?_)
    have hx0 : x.comp jC ∈ V Rv Ix := fun r hr => hx (Ideal.mem_map_of_mem jC hr)
    let x₀ : Cc.R →+* Ol l := (x : Cc.R →+* Ql l).codRestrict (Ol l).toSubring
      fun r => mem_padicClosureIntegers_iff_norm_le_one₂.2 ((BreuilKisin.deformationRing_hypotheses_holds.a.ptInt l E Cc x fd).1 r)
    have hβ : Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l))
        (Matrix.GeneralLinearGroup.map x₀ U) = Matrix.GeneralLinearGroup.map (x : Cc.R →+* Ql l) U :=
      Units.ext (by ext i j; rfl)
    have := hS _ hx0 (x.comp c) (Matrix.GeneralLinearGroup.map x₀ U) fun g hg => by
      rw [hβ, AlgHom.comp_toRingHom, push_comp, push_cj' _ hc hg]
      rfl
    exact this hi
  obtain ⟨W, ⟨hW1, hW2⟩, -⟩ := (th1.cop_ps Rv (a * a)).up A (fun _ => u.comp w)
    (fun k => (δ.val - 1) (e.symm k).1 (e.symm k).2) fun k => hδ _ _
  have hWU : Matrix.GeneralLinearGroup.map (W : Cc.R →+* A.R) U = δ := Units.ext <| by
    ext i j
    change W (U.val i j) = δ.val i j
    rw [hU1, Matrix.add_apply, map_add]
    change W ((1 : Matrix (Fin a) (Fin a) Cc.R) i j) + W (MvPowerSeries.X (e (i, j))) = _
    rw [hW2, Equiv.symm_apply_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hWc : W.comp c = z := by
    obtain ⟨f, -, hf⟩ := hU.2 A (push (z : Rv.R →+* A.R) ρv)
      (LocalLiftingRing.A.lift_push (𝔠 := maximalIdeal A.R) hU.1 z fun r hr => LocalLiftingRing.A.map_max _ hr)
    refine (hf _ fun g hg => ?_).trans (hf _ fun g hg => rfl).symm
    rw [AlgHom.comp_toRingHom, push_comp, push_cj' _ hc hg, hWU, hz g hg]
    refine congrArg (fun r => cj δ r g) (funext fun g' => ?_)
    rw [← push_comp, ← AlgHom.comp_toRingHom, hW1 ()]
  have hJW : J ≤ RingHom.ker W := Ideal.map_le_iff_le_comap.2 fun r hr => by
    change W (jC r) = 0
    rw [← AlgHom.comp_apply, hW1 ()]
    exact hu (ca1.mem_van.2 fun y hy => hZ y hy hr)
  intro i hi
  obtain ⟨N, hN⟩ := h3 i hi
  refine ⟨N, ?_⟩
  rw [← hWc, AlgHom.comp_apply, ← map_pow]
  exact hJW hN

theorem nil_at' (fd : FiniteDimensional ℚ_[l] E) (hCF : C.CopFlat) {H : Subgroup G}
    {ρb : Rep a (kl l)} {Rv : CompleteNoetherianLocalAlgebra E} {ρv : Rep a Rv.R} (hU : IsUniv E H ρb Rv ρv) {Ix : Ideal Rv.R}
    (hT : QuotientEllTorsionFree Rv Ix) (hS : CjO H Rv ρv Ix) {S : Rep a (Ol l) → Prop}
    (hpt : ∀ (x : Pt Rv) σ, IsPt H ρv (x : Rv.R →+* Ql l) σ → S σ → x ∈ V Rv Ix)
    {A : CompleteNoetherianLocalAlgebra E} {r : Rep a A.R} (hL : Lim H ρb A r S) (z' : Rv.R →ₐ[OE E] A.R)
    {γ : GL (Fin a) A.R} (hγ : PolarisedDeformation.One A γ) (hz : ∀ g ∈ H, push (z' : Rv.R →+* A.R) ρv g = cj γ r g) :
    ∀ i ∈ Ix, IsNilpotent (z' i) := by
  obtain ⟨B, σ, u, γ₁, Z, hσ, hγ₁, hu, hvan, hZ⟩ := hL
  obtain ⟨w, hw, -⟩ := hU.2 B σ hσ
  have hZ' : ∀ y ∈ Z, y.comp w ∈ V Rv Ix := fun y hy => by
    obtain ⟨σ', h1⟩ := ((BreuilKisin.deformationRing_hypotheses_holds.a.ptInt l E B y fd).2.2 a H ρb σ hσ).1
    refine hpt _ σ' (fun g hg => ?_) (hZ y hy σ' h1)
    rw [AlgHom.comp_toRingHom, push_comp]
    change Matrix.GeneralLinearGroup.map _ (push _ ρv g) = _
    rw [hw g hg]; exact h1 g hg
  refine fin_nil' fd hCF hU hT hS w u hZ' hvan z' (γ * γ₁⁻¹) (th1.CongruentToOne.mul hγ (th1.CongruentToOne.inv hγ₁))
    fun g hg => ?_
  have e1 : push ((u.comp w : Rv.R →ₐ[OE E] A.R) : Rv.R →+* A.R) ρv g = cj γ₁ r g := by
    rw [AlgHom.comp_toRingHom, push_comp]
    change Matrix.GeneralLinearGroup.map _ (push _ ρv g) = _
    rw [hw g hg]; exact hu g hg
  rw [hz g hg, cj, cj, e1, cj]
  group

theorem nil_comp (fd : FiniteDimensional ℚ_[l] E) (hCF : C.CopFlat) {K : Fld} {P : Ideal Zb} (t : At l K P)
    {ρb : Rep a (kl l)} {Rv : CompleteNoetherianLocalAlgebra E} {ρv : Rep a Rv.R} (u : IsUniv E (loc K P) ρb Rv ρv) {I : Ideal Rv.R}
    (q : IsQuot (loc K P) Rv ρv (PadicHodge.D.S K K P (eta l a)) I) {R' : Rep a (Ol l)}
    (hR' : R' ∈ Lifts (loc K P) ρb) {y : Pt Rv} (py : IsPt (loc K P) ρv (y : Rv.R →+* Ql l) R')
    (c : PadicHodge.D.cris a l K P R') (d : PadicHodge.D.dR a l K P R' (eta l a))
    (hcl : V Rv (van Rv (Comp Rv I y)) ⊆ Comp Rv I y)
    {A : CompleteNoetherianLocalAlgebra E} {r : Rep a A.R} (hL : Lim (loc K P) ρb A r fun τ => simB PadicHodge.D a l K P τ R')
    (z' : Rv.R →ₐ[OE E] A.R) {γ : GL (Fin a) A.R} (hγ : PolarisedDeformation.One A γ)
    (hz : ∀ g ∈ loc K P, push (z' : Rv.R →+* A.R) ρv g = cj γ r g) :
    ∀ i ∈ van Rv (Comp Rv I y), IsNilpotent (z' i) := by
  have Q := BreuilKisin.deformationRing_hypotheses_holds
  have g := Q.good (l := l) t.1 t.2.1
  have pt : ∀ x : Pt Rv, ∃ σ, IsPt (loc K P) ρv (x : Rv.R →+* Ql l) σ := fun x =>
    ((Q.a.ptInt l E Rv x fd).2.2 a _ ρb ρv u.1).1
  have mem : ∀ (x : Pt Rv) σ, IsPt (loc K P) ρv (x : Rv.R →+* Ql l) σ → simB PadicHodge.D a l K P σ R' →
      x ∈ V Rv (van Rv (Comp Rv I y)) := fun x σ hx s =>
    fun r hr => ca1.mem_van.1 hr x (th2.compL t fd u q (Q.a.pt_lift fd u.1 hx) hR' hx py c d s)
  refine nil_at' fd hCF u (quotientEllTorsionFree_van _) (fun x hx x' β hβ => ?_) mem hL z' hγ hz
  obtain ⟨Z, zI, gz, hy, hxZ⟩ := hcl hx
  obtain ⟨σ, pσ⟩ := pt x
  obtain ⟨σ', pσ'⟩ := pt x'
  have s := Q.symm (Q.of_conn t le_rfl t.1 (th2.conn_of_geometricallyIrreducible Q.a fd g u q zI gz hxZ hy pσ py))
  have e : ∀ g ∈ loc K P, σ' g = β * σ g * β⁻¹ := fun g hg => gen_inj (by
    change gen σ' g = _
    rw [← pσ' g hg, hβ g hg]
    simp only [cj, map_mul, map_inv]
    rw [pσ g hg]
    rfl)
  exact mem x' σ' pσ' (Q.res t.1 le_rfl ⟨β, e⟩ (Iso.refl _ _) s)

end TotallyRealModularity.H.l
