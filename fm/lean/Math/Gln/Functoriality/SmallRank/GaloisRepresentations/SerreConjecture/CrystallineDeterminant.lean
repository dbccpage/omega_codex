import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.PotentiallyCrystallineLift
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.OrdinaryRepresentations
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.DeterminantNormalisations
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.KummerClasses
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.TeichmullerSection
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField PadicHodge PH
noncomputable section
namespace TotallyRealModularity.H.i
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
theorem adm_det {R B : Type} [CommRing R] [CommRing B] [Algebra R (Qp p)] [Algebra R B]
    {σ : PadicHodge.Γ p → B →ₐ[R] B} {H : Subgroup (PadicHodge.Γ p)} {ρ : LRep p n} {T : LRep p 1}
    (e : ∀ g ∈ H, (T g).val 0 0 = (ρ g).val.det) (h : Adm σ H ρ) : Adm σ H T := by
  obtain ⟨A, h⟩ := h
  refine ⟨Matrix.GeneralLinearGroup.scalar _ (Matrix.GeneralLinearGroup.det A), fun g hg => ?_⟩
  have := congrArg Matrix.det (h g hg)
  rw [act, Matrix.det_mul] at this
  erw [← RingHom.map_det, ← AlgHom.map_det] at this
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simpa [act, Matrix.mul_apply, e g hg, Matrix.GeneralLinearGroup.scalar] using this
open PadicHodge.Z PadicHodge.G PadicHodge.W PadicHodge.TriangularMinors Polynomial Matrix in
theorem crystalline_weight_zero_unramified {H : Subgroup (PadicHodge.Γ p)} {ρ : LRep p 1} (hc : Crys H ρ) (hT : ∀ γ, HasHT H ρ γ {0}) {g : PadicHodge.Γ p} (hH : g ∈ H)
    (hg : Deg g 0 0) : (ρ g).val 0 0 = 1 := by
  obtain ⟨W, h6⟩ := IsAdmissibleOver.map (σ := fun g => algClosureTensorMap (σB g)) (σ' := fun g => algClosureTensorMap (σT _ g)) (coeffTensorMap _ (βT ℤ_[p]))
    (fun g => cmap_tmap_eq_tmap_cmap (βT_σ g)) hc.2
  have h1 : ∀ g ∈ H, acT σX ρ g (GeneralLinearGroup.map (C : TT p →+* (TT p)[X]) W).val =
      (GeneralLinearGroup.map (C : TT p →+* (TT p)[X]) W).val := fun g hg => by
    have := congrArg (·.map C) (h6 g hg)
    simp only [acT, Matrix.map_mul, Matrix.map_map, Function.comp_def, ← σX_C] at this
    exact this
  obtain ⟨χ, X, a, b⟩ := ord_core (n := 0) hc.1 hc.1.1 le_rfl (by simpa using hT)
    (GeneralLinearGroup.map (C : TT p →+* (TT p)[X]) W) h1 (fun g hg _ => h1 g hg)
    (Matrix.ext fun i j => by
      fin_cases i; fin_cases j
      simp [NilpotentJordanBlock, Matrix.mul_apply])
  have e := (b g hH).2 0
  rw [a g hH hg] at e
  rw [← TotallyRealModularity.FontaineLaffaille.o.cj1 X, e]; simp
section
variable {l : ℕ} [Fact l.Prime]
def conjEmbedding (γ : PadicHodge.Γ l) (j : Qb →+* Ql l) : Qb →+* Ql l := (γ : Ql l →+* Ql l).comp j
theorem induces_conjEmbedding {j : Qb →+* Ql l} {P : Ideal Zb} (γ : PadicHodge.Γ l) (h : Ind j P) : Ind (conjEmbedding γ j) P := fun x => by
  rw [h x]; simp [conjEmbedding, norm_gal]
theorem res_conjEmbedding (j : Qb →+* Ql l) (γ g : PadicHodge.Γ l) : res (conjEmbedding γ j) g = res j (γ⁻¹ * g * γ) := by
  ext x
  apply j.injective
  apply γ.injective
  have := res_spec (conjEmbedding γ j) g x
  simp only [conjEmbedding, RingHom.comp_apply] at this
  simp only [RingHom.coe_coe] at this
  refine this.trans ?_
  rw [res_spec]
  simp [AlgEquiv.mul_apply]
theorem ht_at {n : ℕ} {j : Qb →+* Ql l} {k : Fld} {P : Ideal Zb} {σ : Rep n (Ol l)} {γ : PadicHodge.Γ l}
    (o : IsOpen (localGaloisComap (l := l) (conjEmbedding γ j) k P : Set (PadicHodge.Γ l))) {M} (d : IsHodgeTateLocal (localGaloisComap j k P) (localPullbackRep j σ)) (h : HasHT (localGaloisComap (conjEmbedding γ j) k P) (localPullbackRep (conjEmbedding γ j) σ) 1 M) :
    HasHT (localGaloisComap j k P) (localPullbackRep j σ) γ M := by
  have := ((local_admissibility_laws l).res n (localGaloisComap j k P) (localGaloisComap (conjEmbedding γ j) k P) (localPullbackRep j σ) (localPullbackRep (conjEmbedding γ j) σ) 1 γ o (fun g hg => by
    simpa [localGaloisComap, res_conjEmbedding] using hg) (fun g _ => by simp [localPullbackRep, res_conjEmbedding])).2.2.2.1 d
  simpa using (this.2 1 M).2 h
theorem crystallineDeterminant_holds : CrystallineDeterminant := by
  intro l _ k P σ fd hP hl hr hc hd g hg
  obtain ⟨j, hj⟩ := (trans l).ex P hP hl
  have c := hc.2 j hj
  have rp := c.1
  set H := localGaloisComap j k P with hH
  set ρ := localPullbackRep j σ with hρ
  let dl : PadicHodge.Γ l → (Qp l)ˣ := fun γ => Matrix.GeneralLinearGroup.det (ρ γ)
  have dv : ∀ γ, (dl γ : Qp l) = (ρ γ).val.det := fun γ => rfl
  have dh : ∀ a ∈ H, ∀ b ∈ H, dl (a * b) = dl a * dl b := fun a ha b hb => by
    simp only [dl, rp.2.1 a ha b hb, map_mul]
  have dc : ContinuousOn (fun γ => (dl γ : Qp l)) H := continuous_id.matrix_det.comp_continuousOn rp.2.2
  let T : LRep l 1 := dgL fun _ => dl
  let τ : LRep l 1 := dgL fun _ g => epsL g * dl g
  have Te : ∀ g ∈ H, (T g).val 0 0 = (ρ g).val.det := fun g _ => by simp [T, dgL, dv]
  have Tr : IsRepL H T := isLocalRep_diagonal_iff.2 ⟨rp.1, fun _ => ⟨dh, dc⟩⟩
  have Tc : Crys H T := ⟨Tr, adm_det Te c.2⟩
  obtain ⟨c2, -, -, sh⟩ := (local_admissibility_laws l).twist 1 H T τ 1 fun g _ => Matrix.ext fun a b => by
    simp [T, τ, dgL, Matrix.diagonal_apply]
  have hdr : IsHodgeTateLocal H ρ := (local_admissibility_laws l).hodgeTateOfDeRham _ _ _ (hd.2 j hj).1
  have ope : ∀ γ : PadicHodge.Γ l, IsOpen (localGaloisComap (l := l) (conjEmbedding γ j) k P : Set (PadicHodge.Γ l)) := fun γ =>
    (hc.2 _ (induces_conjEmbedding γ hj)).1.1
  have hT : ∀ γ, HasHT H τ γ {0} := fun γ n => by
    have w := ht_at (ope γ) hdr (hd.2 _ (induces_conjEmbedding γ hj)).2
    have w2 := LocalCoefficients.Det.ht_det Tr Te hdr w
    have := w2 (n + 1)
    rw [sh, ← this]
    simp [PolarisedDeformation.eta, Multiset.count_singleton]
  obtain ⟨γ, rfl, dg⟩ := TotallyRealModularity.FontaineLaffaille.w.exists_res_eq_of_mem_inertia hP hj hg.1
  have m : γ ∈ H := ⟨Ine_le_Dec P hg.1, hg.2⟩
  have u := crystalline_weight_zero_unramified (c2 Tc) hT m dg
  rw [(trans l).eps j γ]
  simpa [τ, dgL, dv, hρ, localPullbackRep] using u
end
end TotallyRealModularity.H.i
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField PadicHodge PH WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A LocalCoefficients.Gal
noncomputable section
namespace TotallyRealModularity.H.i
structure IsIndexTwoWithRep (D B : Subgroup G) (s : G) : Prop where
  mem : s ∈ D
  ne : s ∉ B
  memOrInvMulMem : ∀ g ∈ D, g ∈ B ∨ s⁻¹ * g ∈ B
theorem IsIndexTwoWithRep.of {D B : Subgroup G} {s : G} (h : IsIndexTwoWithRep D B s) {g : G} (hg : g ∈ D) (n : g ∉ B) : s⁻¹ * g ∈ B :=
  (h.memOrInvMulMem g hg).resolve_left n
theorem IsIndexTwoWithRep.two {D B : Subgroup G} {s : G} (h : IsIndexTwoWithRep D B s) {x y : G} (hx : x ∈ D) (hy : y ∈ D) (nx : x ∉ B) (ny : y ∉ B) :
    x * y ∈ B := by
  have b1 := h.of hx nx
  have b2 := h.of hy ny
  have m : x * s ∈ D := mul_mem hx h.mem
  have g : x * s ∈ B := by
    by_contra c
    have := h.of m c
    exact h.ne (by simpa [mul_assoc] using mul_mem (inv_mem b1) this)
  simpa [mul_assoc] using mul_mem g b2
theorem IsIndexTwoWithRep.conj {D B : Subgroup G} {s : G} (h : IsIndexTwoWithRep D B s) {b : G} (hD : b ∈ D) (hB : b ∈ B) : s⁻¹ * b * s ∈ B := by
  by_contra c
  have m : s⁻¹ * b * s ∈ D := mul_mem (mul_mem (inv_mem h.mem) hD) h.mem
  have := h.two h.mem m h.ne c
  exact h.ne (by simpa [mul_assoc] using mul_mem (inv_mem hB) this)
theorem ex_half {Γ' X : Type} [Group Γ'] [Finite X] (f : Γ' → X) (s : Γ')
    (a : ∀ γ γ', f γ = f γ' → f (γ * s) = f (γ' * s)) (b : ∀ γ, f (γ * s) ≠ f γ) (c : ∀ γ, f (γ * s * s) = f γ) :
    ∃ S : Finset X, (∀ x ∈ S, ∃ γ, f γ = x) ∧ ∀ γ, f γ ∈ S ↔ f (γ * s) ∉ S := by
  have := Fintype.ofFinite X
  obtain ⟨n, ⟨q⟩⟩ := Finite.exists_equiv_fin X
  refine ⟨Finset.univ.filter fun x => ∃ γ, f γ = x ∧ (q x : ℕ) < q (f (γ * s)), fun x hx => ?_, fun γ => ?_⟩
  · obtain ⟨γ, h, -⟩ := (Finset.mem_filter.1 hx).2
    exact ⟨γ, h⟩
  have L : ∀ γ, f γ ∈ Finset.univ.filter (fun x => ∃ γ, f γ = x ∧ (q x : ℕ) < q (f (γ * s))) ↔
      (q (f γ) : ℕ) < q (f (γ * s)) := fun γ => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨γ', e, h⟩ => by rwa [a γ γ' e.symm], fun h => ⟨γ, rfl, h⟩⟩
  rw [L, L, c]
  have : (q (f (γ * s)) : ℕ) ≠ q (f γ) := fun e => b γ (q.injective (Fin.ext e))
  omega
variable {l : ℕ} [Fact l.Prime]
def rk (k : Type) [Field k] [Algebra k Qb] (j : Qb →+* Ql l) : k →+* Ql l := j.comp (algebraMap k Qb)
def InverseEmbeddingProduct {x : Pt} (S : Finset (x.k →+* Ql l)) (t : (x.k →+* Ql l) → PadicHodge.Γ l) (e : x.K →+* Ql l) : x.Kˣ →* (Ql l)ˣ :=
  ∏ τ ∈ S, (Units.map ((t τ : Ql l →+* Ql l).comp e).toMonoidHom)⁻¹
theorem coe_inverseEmbeddingProduct {x : Pt} (S : Finset (x.k →+* Ql l)) (t) (e : x.K →+* Ql l) (u) :
    (InverseEmbeddingProduct S t e u : Ql l) = ∏ τ ∈ S, (t τ (e u))⁻¹ := by
  simp [InverseEmbeddingProduct]
theorem blk_all {x : Pt} {j₀ : Qb →+* Ql l} {e : x.K →+* Ql l} (hl : (l : Zb) ∈ x.P) (h₀ : ClassFieldsTheory.T.Emb x j₀ e)
    (S : Finset (x.k →+* Ql l)) (t) (ht : ∀ τ ∈ S, rk x.k (conjEmbedding (t τ) j₀) = τ) {j} (hj : Ind j x.P) :
    HasBlk x j (fun u => (InverseEmbeddingProduct S t e u : Ql l)) (if rk x.k j ∈ S then 1 else 0) := by
  obtain ⟨γ, hγ⟩ := (trans l).conj x.P j₀ j h₀.1 hj
  have he : ClassFieldsTheory.T.Emb x j ((γ : Ql l →+* Ql l).comp e) :=
    ⟨hj, (ClassFieldsTheory.LT.cont_gal γ).comp h₀.2.1, fun a => by simp [h₀.2.2, hγ]⟩
  have gi : ∀ y, (γ⁻¹ : PadicHodge.Γ l) (γ y) = y := fun y => by rw [← AlgEquiv.mul_apply, inv_mul_cancel]; rfl
  have B : ∀ τ ∈ S, HasBlk x j (fun u => (t τ (e u))⁻¹) (-(if τ = rk x.k j then -1 else 0)) := fun τ hτ => by
    refine HasBlk.inv ?_
    have hr : ∀ b : x.k, τ b = t τ (j₀ b) := fun b => by
      have e2 := RingHom.congr_fun (ht τ hτ) b
      simpa [rk, conjEmbedding] using e2.symm
    have cond : (∀ a, (t τ * γ⁻¹) (((γ : Ql l →+* Ql l).comp e) a) = ((γ : Ql l →+* Ql l).comp e) a) ↔
        τ = rk x.k j := by
      refine ⟨fun q => RingHom.ext fun b => ?_, fun q a => ?_⟩
      · have e3 := q (algebraMap x.k x.K b)
        simp only [RingHom.comp_apply, AlgEquiv.mul_apply, RingHom.coe_coe, h₀.2.2, gi] at e3
        rw [hr b, e3]; exact (hγ _).symm
      · have e1 := dense_ext (f := fun a => t τ (e a)) (g := fun a => γ (e a))
          ((ClassFieldsTheory.LT.cont_gal _).comp h₀.2.1) ((ClassFieldsTheory.LT.cont_gal _).comp h₀.2.1) (fun b => by
            rw [h₀.2.2, ← hr b, q]; exact hγ _) a
        simpa [AlgEquiv.mul_apply, gi] using e1
    have := blk_conj hl he (t τ * γ⁻¹)
    rw [if_congr cond rfl rfl] at this
    convert this using 2 with u
    simp [AlgEquiv.mul_apply]
  have := HasBlk.prod (x := x) (j := j) (s := S) hj (A := fun τ u => if τ ∈ S then (t τ (e u))⁻¹ else 1)
    (h := fun τ => if τ ∈ S then -(if τ = rk x.k j then -1 else 0) else 0) (fun τ => by
      by_cases h : τ ∈ S
      · simpa [h] using B τ h
      · simpa [h] using HasBlk.one hj)
  have e1 : (fun u : x.Kˣ => (InverseEmbeddingProduct S t e u : Ql l)) = fun u : x.Kˣ => ∏ τ ∈ S, if τ ∈ S then (t τ (e u))⁻¹ else 1 :=
    funext fun u => by rw [coe_inverseEmbeddingProduct]; exact Finset.prod_congr rfl fun τ h => by simp [h]
  have e2 : (∑ τ ∈ S, if τ ∈ S then -(if τ = rk x.k j then (-1 : ℤ) else 0) else 0) = if rk x.k j ∈ S then 1 else 0 := by
    rw [Finset.sum_congr rfl (g := fun τ => -(if τ = rk x.k j then (-1 : ℤ) else 0)) fun τ h => by simp [h],
      Finset.sum_neg_distrib, Finset.sum_ite_eq']
    split_ifs <;> simp
  rw [e1, ← e2]
  exact this
theorem norm_chr {H : Subgroup (PadicHodge.Γ l)} (χ : PadicHodge.Γ l → (Ql l)ˣ) (o : IsOpen (H : Set (PadicHodge.Γ l)))
    (hm : ∀ g ∈ H, ∀ h ∈ H, χ (g * h) = χ g * χ h) (ct : ContinuousOn (fun g => (χ g : Ql l)) H) :
    ∀ g ∈ H, ‖(χ g : Ql l)‖ = 1 := by
  have hc : IsCompact (H : Set (PadicHodge.Γ l)) := (H.isClosed_of_isOpen o).isCompact
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn ct
  have le : ∀ g ∈ H, ‖(χ g : Ql l)‖ ≤ 1 := fun g hg => by
    have pw : ∀ m : ℕ, 0 < m → χ (g ^ m) = χ g ^ m := fun m hm' => by
      induction m, hm' using Nat.le_induction with
      | base => simp
      | succ m _ ih => rw [pow_succ, hm _ (H.pow_mem hg m) _ hg, ih, pow_succ]
    by_contra! lt
    obtain ⟨m, hm'⟩ := pow_unbounded_of_one_lt C lt
    have := hC _ (H.pow_mem hg (m + 1))
    rw [pw _ m.succ_pos, Units.val_pow_eq_pow_val, norm_pow] at this
    exact absurd (hm'.trans_le (pow_le_pow_right₀ lt.le m.le_succ)) this.not_gt
  intro g hg
  refine le_antisymm (le g hg) ?_
  have := le g⁻¹ (H.inv_mem hg)
  have e : (χ g⁻¹ : Ql l) * χ g = (χ (g⁻¹ * g) : Ql l) := by rw [hm _ (H.inv_mem hg) _ hg]; simp
  have e1 : (χ 1 : Ql l) = 1 := by
    have := hm 1 H.one_mem 1 H.one_mem
    simpa using this
  rw [inv_mul_cancel, e1] at e
  have := congrArg norm e
  rw [norm_mul, NormOneClass.norm_one] at this
  nlinarith [norm_nonneg (χ g⁻¹ : Ql l), norm_nonneg (χ g : Ql l)]
theorem ex_th {x : Pt} {j₀ : Qb →+* Ql l} {A : x.Kˣ →* (Ql l)ˣ} {h : ℤ} (ι : Ql l ≃+* ℂ) (hj₀ : Ind j₀ x.P)
    (B : HasBlk x j₀ (fun u => (A u : Ql l)) h) : ∃ (θ : G → (Ol l)ˣ) (μ : x.Kˣ →* ℂˣ), TensorProductLifting.IsCh x.D θ ∧ Continuous μ ∧
      (∀ u ∈ CompletionUnits x.v, μ u = 1) ∧ ∀ w : x.W, ((θ w : Ol l) : Ql l) = ι.symm (μ (weilReciprocityMap x w)) * A (weilReciprocityMap x w) := by
  obtain ⟨L, m, Bk⟩ := B
  have rp := Bk.rep
  obtain ⟨o, hL⟩ := isLocalRep_diagonal_iff.1 rp
  have nr := norm_chr L o (hL 0).1 (hL 0).2
  have hI : IsIntegralRepOn (localGaloisComap j₀ x.k x.P) (c1 L) := fun g hg a b => by
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    simp [dgL, nr g hg]
  obtain ⟨σ₁, hσ⟩ := (trans l).push 1 x.P j₀ _ (c1 L) hj₀ rp hI
  let θ : G → (Ol l)ˣ := LocalCoefficients.dt σ₁
  have hθ : ∀ γ ∈ localGaloisComap j₀ x.k x.P, ((θ (res j₀ γ) : Ol l) : Ql l) = L γ := fun γ hγ => by
    rw [LocalCoefficients.Det.dt_coe_eq_det, Matrix.det_fin_one]
    have := congrArg (fun u : GL (Fin 1) (Ql l) => u.val 0 0) (hσ γ hγ)
    simpa [localPullbackRep, dgL] using this
  have rσ : IsRep x.D σ₁ := ((trans l).rep 1 x.P j₀ x.k σ₁ hj₀ x.fd).2 ⟨o, fun a ha b hb => by
      rw [hσ a ha, hσ b hb, hσ _ (mul_mem ha hb)]; exact rp.2.1 a ha b hb,
    rp.2.2.congr fun g hg => by rw [hσ g hg]⟩
  have cθ := LocalCoefficients.Det.isCh_dt_of_isRep rσ
  have W0 : ∀ w : x.W, (w : G) ∈ x.D := fun w => (weil.le x).2 w.2
  let M : x.W →* (Ql l)ˣ := MonoidHom.mk' (fun w => uq l (θ w) * (A (weilReciprocityMap x w))⁻¹) fun a b => by
    have e : θ (a * b) = θ a * θ b := cθ.1 _ (W0 a) _ (W0 b)
    rw [map_mul, Subgroup.coe_mul, e, map_mul, map_mul, mul_inv]
    exact mul_mul_mul_comm _ _ _ _
  have Mv : ∀ w : x.W, ((θ w : Ol l) : Ql l) = M w * A (weilReciprocityMap x w) := fun w => by
    simp [M, coe_integralUnit_inclusion]
  let w₁ : x.W := ⟨Phi x.k x.P, (weil.phi x).1⟩
  have o₁ : od (weilReciprocityMap x w₁) = 1 := by rw [ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity, (weil.phi x).2.1]; rfl
  have key : ∀ w : x.W, M w = M w₁ ^ od (weilReciprocityMap x w) := fun w => by
    set w' : x.W := w * w₁ ^ (-od (weilReciprocityMap x w)) with hw'
    have od0 : od (weilReciprocityMap x w') = 0 := by
      rw [hw', map_mul, map_zpow, completion_ord_mul, completion_ord_zpow, o₁]; ring
    have i : (w' : G) ∈ LocalInertiaGroup x.k x.P := ((weil.ker x _ w'.2).1).1 (by
      have := ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity x w'
      omega)
    obtain ⟨γ, e⟩ := LarsenPink.res_surj x.max hj₀ (W0 w').1
    have dg : Deg γ 0 0 := ((trans l).ine _ j₀ γ hj₀).1 (e ▸ i.1)
    have hγ : γ ∈ localGaloisComap j₀ x.k x.P := by
      change res j₀ γ ∈ x.D
      rw [e]; exact W0 w'
    have e1 := Bk.val γ w' e.symm
    rw [Bk.ine γ hγ dg, mul_one, ← hθ γ hγ, e, Mv] at e1
    have M1 : M w' = 1 := Units.ext (mul_right_cancel₀ (A (weilReciprocityMap x w')).ne_zero (by simpa using e1))
    rw [hw', map_mul, map_zpow, mul_eq_one_iff_eq_inv, zpow_neg, inv_inv] at M1
    exact M1
  let c : ℂˣ := Units.map ι.toRingHom.toMonoidHom (M w₁)
  let μ : x.Kˣ →* ℂˣ := MonoidHom.mk' (fun u => c ^ od u) fun a b => by rw [completion_ord_mul, zpow_add]
  have μ1 : ∀ u ∈ CompletionUnits x.v, μ u = 1 := fun u hu => by
    simp only [μ, MonoidHom.mk'_apply, mem_completionUnits_iff_ord.1 hu, zpow_zero]
  refine ⟨θ, μ, cθ, continuous_of_continuousAt_one μ ?_, μ1, fun w => ?_⟩
  · refine (continuousAt_const (y := (1 : ℂˣ))).congr ?_
    filter_upwards [(isOpen_completionUnits x.v).mem_nhds (one_mem _)] with u hu
    rw [μ1 u hu]
  · rw [Mv, key w]
    congr 1
    have e : μ (weilReciprocityMap x w) = Units.map ι.toRingHom.toMonoidHom (M w₁ ^ od (weilReciprocityMap x w)) := by
      rw [map_zpow]; rfl
    rw [e]
    simp
theorem crystallineCharacterUnramQuadratic_holds : CrystallineCharacterUnramQuadratic := by
  intro l _ k k₂ P s fd le hP hl hs hs' dich
  have := EllipticTateModule.InertiaCyclotomicReciprocity.numberField_intermediateField k₂ fd
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota l
  let x : Pt := AutomorphicRepresentationsGL.ptk k₂ P hP
  obtain ⟨j₀, hj₀⟩ := (trans l).ex P hP hl
  obtain ⟨e, he⟩ := ClassFieldsTheory.LT.exists_emb (y := x) hj₀
  obtain ⟨s₀, hs₀⟩ := LarsenPink.res_surj hP hj₀ hs.1
  have I : IsIndexTwoWithRep (loc k P) (Gal k₂) s := ⟨hs, hs', dich⟩
  let f : PadicHodge.Γ l → (x.k →+* Ql l) := fun γ => rk x.k (conjEmbedding γ j₀)
  have hj₀' : Ind j₀ x.P := hj₀
  have fe : ∀ γ γ', f γ = f γ' ↔ res j₀ (γ⁻¹ * γ') ∈ Gal k₂ := fun γ γ' => by
    have sp : ∀ a, (γ⁻¹ * γ') (j₀ a) = j₀ a ↔ γ (j₀ a) = γ' (j₀ a) := fun a => by
      rw [AlgEquiv.mul_apply]
      exact ⟨fun q => by
        have := congrArg γ q
        exact this.symm.trans (γ.apply_symm_apply _), fun q => by
        rw [← q]; exact γ.symm_apply_apply _⟩
    constructor
    · intro q
      refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun a ha => j₀.injective ?_
      rw [res_spec, sp]
      exact RingHom.congr_fun q ⟨a, ha⟩
    · intro q
      refine RingHom.ext fun b => ?_
      have := (IntermediateField.mem_fixingSubgroup_iff _ _).1 q b b.2
      exact (sp _).1 ((res_spec _ _ _).symm.trans (congrArg j₀ this))
  have D0 : ∀ γ, res j₀ γ ∈ Dec P := LarsenPink.res_dec hj₀
  have l0 : ∀ γ, res j₀ γ ∈ Gal k₂ → res j₀ γ ∈ loc k P := fun γ h =>
    ⟨D0 γ, Gal_anti le h⟩
  obtain ⟨S, hS1, hS⟩ := ex_half f s₀ (fun γ γ' q => by
      have := I.conj (l0 _ ((fe _ _).1 q)) ((fe _ _).1 q)
      rw [fe, show (γ * s₀)⁻¹ * (γ' * s₀) = s₀⁻¹ * (γ⁻¹ * γ') * s₀ by group, map_mul, map_mul, map_inv, hs₀]
      exact this) (fun γ q => hs' (by
      have := (fe _ _).1 q
      rw [show (γ * s₀)⁻¹ * γ = s₀⁻¹ by group, map_inv, hs₀] at this
      simpa using inv_mem this)) (fun γ => by
      rw [fe, show (γ * s₀ * s₀)⁻¹ * γ = (s₀ * s₀)⁻¹ by group, map_inv, map_mul, hs₀]
      exact inv_mem (I.two hs hs hs' hs'))
  choose! t ht using hS1
  have blks := fun {j} hj => blk_all (x := x) hl he S t ht (j := j) hj
  obtain ⟨θ, μ, cθ, cμ, μ1, hθ⟩ := ex_th ι hj₀' (A := InverseEmbeddingProduct S t e) (blks hj₀')
  have c := fun j (hj : Ind j x.P) => core (x := x) hl hj (blks hj) ι cμ cθ hθ
  have r : IsRep (loc k₂ P) (PolarisedDeformation.c1 θ) := isRep_rankOne_iff_isWeilCharacter.2 cθ
  have lc : PadicHodge.Loc l k₂ P (PolarisedDeformation.c1 θ) := ⟨fd, hP, hl, r⟩
  refine ⟨θ, fun j => if rk x.k j ∈ S then 1 else 0, r, ⟨k₂, le_rfl, fd, lc, fun j hj => ?_⟩,
    ⟨lc, fun j hj => (c j hj).2⟩, fun j hj => ?_⟩
  · refine ((weilDeligneProperties_holds l).cris _ _ _ _ _ (c j hj).1).2.2 rfl _ le_rfl (c j hj).1.1.1 fun g hg d => ?_
    have i : res j g ∈ LocalInertiaGroup k₂ P := ⟨((trans l).ine _ j g hj).2 d, hg.2⟩
    have m := (weil.le x).1 i
    rw [subgroupExtendByZero_of_mem₂ _ m]
    ext a b
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0, wdOf_val]
    erw [μ1 _ (show od _ = 0 by
      rw [ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity, ((weil.ker x _ m).1).2 i, neg_zero])]
    simp
  · obtain ⟨γ, hγ⟩ := (trans l).conj P j₀ j hj₀ hj
    have e1 : rk x.k j = f γ := RingHom.ext fun a => hγ _
    have e2 : rk x.k (j.comp (s : Qb →+* Qb)) = f (γ * s₀) := RingHom.ext fun a => by
      change j (s (a : Qb)) = γ (s₀ (j₀ (a : Qb)))
      rw [hγ, ← hs₀, res_spec]
    beta_reduce
    rw [e1, e2]
    by_cases q : f γ ∈ S
    · simp [q, (hS γ).1 q]
    · have : f (γ * s₀) ∈ S := by_contra fun z => q ((hS γ).2 z)
      simp [q, this]
end TotallyRealModularity.H.i
end
end
section
open scoped Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing LocalLiftingRing.B PadicHodge PH
noncomputable section
namespace TotallyRealModularity.H.i
variable {l : ℕ} [Fact l.Prime]
theorem not_scal {F : Fld} {P : Ideal Zb} {ρb : Rep 2 (kl l)} (fF : FiniteDimensional ℚ F) (hP : P.IsMaximal)
    (hfz : EllipticTateModule.IsOpenKernelHom (loc F P) ρb) (hI : Irr (loc F P) ρb) {t : GL (Fin 2) (kl l)} (c : kl l) (hc : t.val = c • 1)
    (hgen : ∀ τ ∈ Ine P ⊓ Gal F, ∃ i : ℕ, ρb τ = t ^ i) : False := by
  obtain ⟨hom, N, fN, hN⟩ := hfz
  have := EllipticTateModule.InertiaCyclotomicReciprocity.numberField_intermediateField F fF
  have : IsAlgClosed (kl l) := ValuationSubring.isAlgClosed_residueField _
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob F P
  have φl := LocalLiftingRing.frob_loc fF hP hφ
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' (ρb φ).val)
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have e1 : (ρb φ).val *ᵥ v = μ • v := by simpa using hv.apply_eq_smul
  refine no_line hI hv.2 fun g hg => ?_
  obtain ⟨a, σ, u, hσ, hu, hu', rfl⟩ := (LocalLiftingRing.unr F P φ fF hP hφ).1 N fN g hg
  have σl : σ ∈ loc F P := ⟨Ine_le_Dec P hσ.1, hσ.2⟩
  obtain ⟨i, hi⟩ := hgen σ hσ
  have pv : ∀ n : ℕ, ((ρb φ) ^ n).val *ᵥ v = μ ^ n • v := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Units.val_mul, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, e1, smul_smul, pow_succ]
  refine ⟨μ ^ a * c ^ i, ?_⟩
  rw [hom _ (mul_mem σl (pow_mem φl a)) _ hu, hom _ σl _ (pow_mem φl a), hN u ⟨hu, hu'⟩, mul_one, hom.pow φl, hi,
    Units.val_mul, ← Matrix.mulVec_mulVec, pv, Units.val_pow_eq_pow_val, hc, Matrix.mulVec_smul, smul_pow, one_pow,
    Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
theorem mono {a b a' b' : kl l} (hab : a ≠ b) {m : GL (Fin 2) (kl l)}
    (h : m.val * !![a, 0; 0, b] = !![a', 0; 0, b'] * m.val) :
    (m.val 0 1 = 0 ∧ m.val 1 0 = 0) ∨ (m.val 0 0 = 0 ∧ m.val 1 1 = 0) := by
  have d : m.val 0 0 * m.val 1 1 - m.val 0 1 * m.val 1 0 ≠ 0 := by
    have := m.det_ne_zero
    rwa [Matrix.det_fin_two] at this
  have e := fun i j => congrFun (congrFun h i) j
  have h00 : m.val 0 0 * a = a' * m.val 0 0 := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using e 0 0
  have h01 : m.val 0 1 * b = a' * m.val 0 1 := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using e 0 1
  have h10 : m.val 1 0 * a = b' * m.val 1 0 := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using e 1 0
  have h11 : m.val 1 1 * b = b' * m.val 1 1 := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using e 1 1
  by_cases c : m.val 0 1 = 0
  · left
    refine ⟨c, ?_⟩
    rw [c, zero_mul, sub_zero] at d
    have n0 := left_ne_zero_of_mul d
    have n1 := right_ne_zero_of_mul d
    have e1 : b' = b := by
      have : m.val 1 1 * (b - b') = 0 := by linear_combination h11
      have := (mul_eq_zero.1 this).resolve_left n1
      linear_combination -this
    have : m.val 1 0 * (a - b) = 0 := by rw [e1] at h10; linear_combination h10
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hab)
  · right
    have e1 : a' = b := by
      have : m.val 0 1 * (b - a') = 0 := by linear_combination h01
      have := (mul_eq_zero.1 this).resolve_left c
      linear_combination -this
    have n0 : m.val 0 0 = 0 := by
      have : m.val 0 0 * (a - b) = 0 := by rw [e1] at h00; linear_combination h00
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hab)
    refine ⟨n0, ?_⟩
    rw [n0, zero_mul, zero_sub, neg_ne_zero] at d
    have n1 := right_ne_zero_of_mul d
    have e2 : b' = a := by
      have : m.val 1 0 * (a - b') = 0 := by linear_combination h10
      have := (mul_eq_zero.1 this).resolve_left n1
      linear_combination -this
    have : m.val 1 1 * (b - a) = 0 := by rw [e2] at h11; linear_combination h11
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hab.symm)
theorem shape {F : Fld} {P : Ideal Zb} {ρb : Rep 2 (kl l)} (fF : FiniteDimensional ℚ F) (hP : P.IsMaximal)
    (hl : (l : Zb) ∈ P) (hfz : EllipticTateModule.IsOpenKernelHom (loc F P) ρb) (hI : Irr (loc F P) ρb) :
    ∃ (k₂ : Fld) (s : G) (Y : GL (Fin 2) (kl l)), F ≤ k₂ ∧ FiniteDimensional ℚ k₂ ∧ IsIndexTwoWithRep (loc F P) (Gal k₂) s ∧
      (∀ g ∈ loc F P, (g ∈ Gal k₂ → (cj Y ρb g).val 0 1 = 0 ∧ (cj Y ρb g).val 1 0 = 0) ∧
        (g ∉ Gal k₂ → (cj Y ρb g).val 0 0 = 0 ∧ (cj Y ρb g).val 1 1 = 0)) ∧ (cj Y ρb s).val 1 0 = 1 := by
  have hom := hfz.1
  obtain ⟨N, fN, hN⟩ := hfz.2
  obtain ⟨s₁, e, ms, he, hse, hgen⟩ := kill hP hl hfz hI
  have : IsAlgClosed (kl l) := ValuationSubring.isAlgClosed_residueField _
  have sl : s₁ ∈ loc F P := ⟨Ine_le_Dec P ms.1, ms.2⟩
  have e0 : (e : kl l) ≠ 0 := fun h => by
    have hp : l.Prime := Fact.out
    exact (Nat.Prime.coprime_iff_not_dvd hp).1 he.symm ((CharP.cast_eq_zero_iff (kl l) l e).1 h)
  have ns : ∀ c : kl l, (ρb s₁).val ≠ c • 1 := fun c hc => not_scal fF hP hfz hI c hc hgen
  obtain ⟨Y, a, b, hab, hY⟩ := diag_of e0 hse ns
  have hM : ∀ x ∈ loc F P, ∀ y ∈ loc F P, cj Y ρb (x * y) = cj Y ρb x * cj Y ρb y := fun x hx y hy => by
    simp only [cj, hom x hx y hy]; group
  have key : ∀ g ∈ loc F P, ((cj Y ρb g).val 0 1 = 0 ∧ (cj Y ρb g).val 1 0 = 0) ∨
      ((cj Y ρb g).val 0 0 = 0 ∧ (cj Y ρb g).val 1 1 = 0) := fun g hg => by
    have tI : g * s₁ * g⁻¹ ∈ Ine P ⊓ Gal F :=
      ⟨conj_mem_inertia₅ hg.1 ms.1, (Gal F).mul_mem ((Gal F).mul_mem hg.2 ms.2) ((Gal F).inv_mem hg.2)⟩
    have tl : g * s₁ * g⁻¹ ∈ loc F P := ⟨Ine_le_Dec P tI.1, tI.2⟩
    obtain ⟨i, hi⟩ := hgen _ tI
    have c1 : cj Y ρb g * cj Y ρb s₁ = cj Y ρb (g * s₁ * g⁻¹) * cj Y ρb g := by
      rw [← hM g hg s₁ sl, ← hM _ tl g hg]; congr 1; group
    have c2 : cj Y ρb (g * s₁ * g⁻¹) = (cj Y ρb s₁) ^ i := by simp only [cj, hi, conj_pow]
    have dv : ∀ i : ℕ, ((cj Y ρb s₁) ^ i).val = !![a ^ i, 0; 0, b ^ i] := fun i => by
      induction i with
      | zero => simp [Matrix.one_fin_two]
      | succ i ih =>
        rw [pow_succ, Units.val_mul, ih]
        change _ * (Y * ρb s₁ * Y⁻¹).val = _
        rw [hY]
        simp [pow_succ]
    refine mono hab (a' := a ^ i) (b' := b ^ i) ?_
    have := congrArg Units.val c1
    rw [Units.val_mul, Units.val_mul, c2, dv] at this
    rw [← this]
    congr 1
    exact hY.symm
  let B₂ : Subgroup G :=
    { carrier := {g | g ∈ loc F P ∧ (cj Y ρb g).val 0 1 = 0 ∧ (cj Y ρb g).val 1 0 = 0}
      one_mem' := ⟨one_mem _, by simp [cj, hom.one], by simp [cj, hom.one]⟩
      mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, by
        rw [hM x hx.1 y hy.1, Units.val_mul, Matrix.mul_apply]
        simp [Fin.sum_univ_two, hx.2.1, hy.2.1], by
        rw [hM x hx.1 y hy.1, Units.val_mul, Matrix.mul_apply]
        simp [Fin.sum_univ_two, hx.2.2, hy.2.2]⟩
      inv_mem' := fun {x} hx => by
        have m := inv_mem hx.1
        have c : cj Y ρb x⁻¹ * cj Y ρb x = 1 := by
          rw [← hM _ m _ hx.1]; simp [cj, hom.one]
        have d : (cj Y ρb x).val 0 0 * (cj Y ρb x).val 1 1 ≠ 0 := by
          have := (cj Y ρb x).det_ne_zero
          rwa [Matrix.det_fin_two, hx.2.1, zero_mul, sub_zero] at this
        have c' := fun i j => congrArg (fun u : GL (Fin 2) (kl l) => u.val i j) c
        refine ⟨m, ?_, ?_⟩
        · have := c' 0 1
          simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hx.2.1] at this
          exact this.resolve_right (right_ne_zero_of_mul d)
        · have := c' 1 0
          simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hx.2.2] at this
          exact this.resolve_right (left_ne_zero_of_mul d) }
  obtain ⟨j, hj⟩ := (trans l).ex P hP hl
  have oU : IsOpen (B₂.comap (res j) : Set (PadicHodge.Γ l)) := by
    refine Subgroup.isOpen_mono (H₁ := localGaloisComap j F P ⊓ (Gal N).comap (res j)) (fun γ hγ => ⟨hγ.1, ?_⟩) ?_
    · have := hN _ ⟨hγ.1, hγ.2⟩
      simp [cj, this]
    · exact (LarsenPink.isOpen_localGaloisSubgroup hj F).inter ((isOpen_Gal N).preimage ((trans l).inj j).2.1)
  obtain ⟨k₂, le, fd, hk⟩ := (trans l).exact P j F hj fF (B₂.comap (res j)) (fun γ hγ => hγ.1) oU
  have mem : ∀ g ∈ loc F P, g ∈ Gal k₂ ↔ g ∈ B₂ := fun g hg => by
    obtain ⟨γ, rfl⟩ := LarsenPink.res_surj hP hj hg.1
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have : γ ∈ localGaloisComap j k₂ P := ⟨hg.1, h⟩
      rw [hk] at this
      exact this
    · have : γ ∈ B₂.comap (res j) := h
      rw [← hk] at this
      exact this.2
  obtain ⟨s, sD, sn⟩ : ∃ s ∈ loc F P, s ∉ Gal k₂ := by
    by_contra c
    push Not at c
    refine no_line hI (v := (Y⁻¹).val *ᵥ ![1, 0]) (fun e => ?_) fun g hg => ?_
    · have := congrArg (Y.val *ᵥ ·) e
      simp only [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact one_ne_zero (congrFun this 0)
    · refine ⟨(cj Y ρb g).val 0 0, ?_⟩
      have d := (mem g hg).1 (c g hg)
      have e1 : (cj Y ρb g).val *ᵥ ![1, 0] = (cj Y ρb g).val 0 0 • ![1, 0] := by
        ext i
        fin_cases i
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, d.2.2]
      rw [← Matrix.mulVec_smul, ← e1, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      congr 1
      simp only [cj, ← Units.val_mul]
      congr 1
      group
  have dg : ∀ g ∈ loc F P, g ∈ Gal k₂ → (cj Y ρb g).val 0 1 = 0 ∧ (cj Y ρb g).val 1 0 = 0 := fun g hg h =>
    ((mem g hg).1 h).2
  have ad : ∀ g ∈ loc F P, g ∉ Gal k₂ → (cj Y ρb g).val 0 0 = 0 ∧ (cj Y ρb g).val 1 1 = 0 := fun g hg h =>
    (key g hg).resolve_left fun d => h ((mem g hg).2 ⟨hg, d⟩)
  have dich : ∀ g ∈ loc F P, g ∈ Gal k₂ ∨ s⁻¹ * g ∈ Gal k₂ := fun g hg => by
    by_contra c
    push Not at c
    have m := mul_mem (inv_mem sD) hg
    have a1 := ad s sD sn
    have a2 := ad _ m c.2
    have e : cj Y ρb g = cj Y ρb s * cj Y ρb (s⁻¹ * g) := by rw [← hM s sD _ m, mul_inv_cancel_left]
    refine c.1 ((mem g hg).2 ⟨hg, ?_, ?_⟩)
    · rw [e, Units.val_mul, Matrix.mul_apply]; simp [Fin.sum_univ_two, a1.1, a2.2]
    · rw [e, Units.val_mul, Matrix.mul_apply]; simp [Fin.sum_univ_two, a1.2, a2.1]
  have m0 : (cj Y ρb s).val 1 0 ≠ 0 := by
    have := (cj Y ρb s).det_ne_zero
    rw [Matrix.det_fin_two, (ad s sD sn).1, zero_mul, zero_sub, neg_ne_zero] at this
    exact right_ne_zero_of_mul this
  set c := ((cj Y ρb s).val 1 0)⁻¹ with hc
  have c0 : c ≠ 0 := inv_ne_zero m0
  let E : GL (Fin 2) (kl l) := ⟨!![1, 0; 0, c], !![1, 0; 0, c⁻¹], by simp [Matrix.one_fin_two, c0], by
    simp [Matrix.one_fin_two, c0]⟩
  have ce : ∀ g, (cj (E * Y) ρb g).val = !![(cj Y ρb g).val 0 0, (cj Y ρb g).val 0 1 * c⁻¹;
      c * (cj Y ρb g).val 1 0, (cj Y ρb g).val 1 1] := fun g => by
    have e1 : cj (E * Y) ρb g = E * cj Y ρb g * E⁻¹ := by simp only [cj]; group
    have e2 : (E⁻¹).val = !![1, 0; 0, c⁻¹] := rfl
    rw [e1, Units.val_mul, Units.val_mul, e2]
    change !![1, 0; 0, c] * _ * _ = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, c0, Matrix.vecMul, dotProduct]
    field_simp
  refine ⟨k₂, s, E * Y, le, fd, ⟨sD, sn, dich⟩, fun g hg => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · simp [ce, dg g hg h]
  · simp [ce, ad g hg h]
  · simp [ce, hc, m0]
end TotallyRealModularity.H.i
end
end
section
open scoped Matrix Pointwise Topology Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open EllipticTateModule.TeichmullerQuadraticTwisting (dg ad diag_mul_diag dg_mul_ad_eq_ad antidiag_mul_diag ad_ad)
noncomputable section
namespace TotallyRealModularity.H.i
variable {l : ℕ} [Fact l.Prime]
local instance : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
section
variable {D B : Subgroup G} {s : G}
theorem IsIndexTwoWithRep.m1 (I : IsIndexTwoWithRep D B s) {x : G} (h : x ∈ D ⊓ B) : s⁻¹ * x * s ∈ D ⊓ B :=
  Subgroup.mem_inf.2 ⟨D.mul_mem (D.mul_mem (D.inv_mem I.mem) h.1) I.mem, I.conj h.1 h.2⟩
theorem IsIndexTwoWithRep.m2 (I : IsIndexTwoWithRep D B s) {x : G} (h : x ∈ D) (n : x ∉ B) : x * s ∈ D ⊓ B :=
  Subgroup.mem_inf.2 ⟨D.mul_mem h I.mem, I.two h I.mem n I.ne⟩
theorem IsIndexTwoWithRep.m3 (I : IsIndexTwoWithRep D B s) {x : G} (h : x ∈ D) (n : x ∉ B) : s⁻¹ * x ∈ D ⊓ B :=
  Subgroup.mem_inf.2 ⟨D.mul_mem (D.inv_mem I.mem) h, I.of h n⟩
def i2 {R : Type} [CommRing R] (B : Subgroup G) (s : G) (t : G → Rˣ) : Rep 2 R := fun g =>
  if g ∈ B then dg (t g) (t (s⁻¹ * g * s)) else ad (t (g * s)) (t (s⁻¹ * g))
theorem i2_hom {R : Type} [CommRing R] {t : G → Rˣ} (I : IsIndexTwoWithRep D B s) (ht : IsHom (D ⊓ B) t) : IsHom D (i2 B s t) := by
  intro g hg h hh
  by_cases a : g ∈ B <;> by_cases b : h ∈ B
  · have gb : g ∈ D ⊓ B := ⟨hg, a⟩
    have hb : h ∈ D ⊓ B := ⟨hh, b⟩
    simp only [i2, if_pos a, if_pos b, if_pos (mul_mem a b), diag_mul_diag]
    rw [ht g gb h hb, show s⁻¹ * (g * h) * s = (s⁻¹ * g * s) * (s⁻¹ * h * s) by group, ht _ (I.m1 gb) _ (I.m1 hb)]
  · have gb : g ∈ D ⊓ B := ⟨hg, a⟩
    have ab : g * h ∉ B := fun c => b (by simpa using mul_mem (inv_mem a) c)
    simp only [i2, if_pos a, if_neg b, if_neg ab, dg_mul_ad_eq_ad]
    rw [show g * h * s = g * (h * s) by group, ht g gb _ (I.m2 hh b),
      show s⁻¹ * (g * h) = (s⁻¹ * g * s) * (s⁻¹ * h) by group, ht _ (I.m1 gb) _ (I.m3 hh b)]
  · have hb : h ∈ D ⊓ B := ⟨hh, b⟩
    have ab : g * h ∉ B := fun c => a (by simpa using mul_mem c (inv_mem b))
    simp only [i2, if_neg a, if_pos b, if_neg ab, antidiag_mul_diag]
    rw [show g * h * s = (g * s) * (s⁻¹ * h * s) by group, ht _ (I.m2 hg a) _ (I.m1 hb),
      show s⁻¹ * (g * h) = (s⁻¹ * g) * h by group, ht _ (I.m3 hg a) _ hb]
  · have ab := I.two hg hh a b
    simp only [i2, if_neg a, if_neg b, if_pos ab, ad_ad]
    rw [show g * h = (g * s) * (s⁻¹ * h) by group, ht _ (I.m2 hg a) _ (I.m3 hh b),
      show s⁻¹ * ((g * s) * (s⁻¹ * h)) * s = (s⁻¹ * g) * (h * s) by group, ht _ (I.m3 hg a) _ (I.m2 hh b)]
theorem rep_of_open {n : ℕ} {ρ : Rep n (Ol l)} (hom : IsHom D ρ) (oB : IsOpen (B : Set G))
    (c : ContinuousOn (fun g => ((gen ρ g).val : Matrix (Fin n) (Fin n) (Ql l))) (D ⊓ B : Subgroup G)) : IsRep D ρ := by
  refine ⟨hom, fun g₀ h₀ => ?_⟩
  have c1 : ContinuousWithinAt (fun g => ((gen ρ g).val : Matrix (Fin n) (Fin n) (Ql l))) D 1 := by
    have := c 1 (one_mem _)
    rw [Subgroup.coe_inf] at this
    exact (continuousWithinAt_inter (oB.mem_nhds (one_mem _))).1 this
  have c2 : ContinuousWithinAt (fun g => ((gen ρ (g₀⁻¹ * g)).val : Matrix (Fin n) (Fin n) (Ql l))) D g₀ := by
    refine ContinuousWithinAt.comp (t := (D : Set G)) (f := fun g => g₀⁻¹ * g) (x := g₀) (by simpa using c1)
      (by fun_prop) fun x hx => mul_mem (inv_mem h₀) hx
  have c3 := c2.const_mul (gen ρ g₀).val
  refine c3.congr (fun g hg => ?_) ?_
  · have e := hom g₀ h₀ _ (mul_mem (inv_mem h₀) hg)
    rw [mul_inv_cancel_left] at e
    have : gen ρ g = gen ρ g₀ * gen ρ (g₀⁻¹ * g) := by simp only [gen]; rw [← map_mul, ← e]
    rw [this, Units.val_mul]
  · simp [gen, hom.one]
theorem i2_rep {t : G → (Ol l)ˣ} (I : IsIndexTwoWithRep D B s) (oB : IsOpen (B : Set G)) (ht : TensorProductLifting.IsCh (D ⊓ B) t) : IsRep D (i2 B s t) := by
  refine rep_of_open (i2_hom I ht.1) oB ?_
  have c2 : TensorProductLifting.IsCh (D ⊓ B) fun g => t (s⁻¹ * g * s) := ⟨fun a ha b hb => by
      beta_reduce
      rw [show s⁻¹ * (a * b) * s = (s⁻¹ * a * s) * (s⁻¹ * b * s) by group, ht.1 _ (I.m1 ha) _ (I.m1 hb)],
    ht.2.comp (by fun_prop) fun g hg => I.m1 hg⟩
  have r : IsRep (D ⊓ B) (TensorProductLifting.dg ![t, fun g => t (s⁻¹ * g * s)]) := TensorProductLifting.isRep_diagonalCharacters_iff.2 fun j => by
    fin_cases j
    · exact ht
    · exact c2
  refine (TensorProductLifting.IsRep.congr r fun g hg => ?_).2
  have e : i2 B s t g = dg (t g) (t (s⁻¹ * g * s)) := if_pos hg.2
  refine Units.ext ?_
  rw [e, TensorProductLifting.diagonalCharacters_val₂]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dg]
theorem i2_red {t : G → (Ol l)ˣ} {A : Rep 2 (kl l)} (I : IsIndexTwoWithRep D B s) (hA : IsHom D A)
    (hd : ∀ g ∈ D, (g ∈ B → (A g).val 0 1 = 0 ∧ (A g).val 1 0 = 0) ∧ (g ∉ B → (A g).val 0 0 = 0 ∧ (A g).val 1 1 = 0))
    (h1 : (A s).val 1 0 = 1) (ht : ∀ g ∈ D ⊓ B, residue (Ol l) (t g) = (A g).val 0 0) {g : G} (hg : g ∈ D) :
    Matrix.GeneralLinearGroup.map (residue (Ol l)) (i2 B s t g) = A g := by
  have s0 := (hd s I.mem).2 I.ne
  have ent : ∀ x y, x ∈ D → y ∈ D → ∀ i j, (A (x * y)).val i j = (A x).val i 0 * (A y).val 0 j + (A x).val i 1 * (A y).val 1 j :=
    fun x y hx hy i j => by rw [hA x hx y hy, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  refine Units.ext ?_
  by_cases b : g ∈ B
  · have gb : g ∈ D ⊓ B := ⟨hg, b⟩
    have c := I.m1 gb
    have e1 := ent g s hg I.mem 1 0
    have e2 := ent s (s⁻¹ * g * s) I.mem c.1 1 0
    rw [show s * (s⁻¹ * g * s) = g * s by group, e1, s0.1, s0.2, h1] at e2
    have d := (hd g hg).1 b
    simp only [i2, if_pos b]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [dg, ht g gb, d.1, d.2]
    rw [ht _ c]
    simpa using e2.symm
  · have c1 := I.m2 hg b
    have c2 := I.m3 hg b
    have e1 := ent g s hg I.mem 0 0
    have e2 := ent s (s⁻¹ * g) I.mem c2.1 1 0
    rw [mul_inv_cancel_left, s0.2, h1] at e2
    rw [s0.1, h1] at e1
    have d := (hd g hg).2 b
    simp only [i2, if_neg b]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ad, d.1, d.2]
    · rw [ht _ c1]; simpa using e1
    · rw [ht _ c2]; simpa using e2.symm
end
section
theorem ex_sq (x : (Ol l)ˣ) (hx : residue (Ol l) x = 1) : ∃ y : (Ol l)ˣ, y ^ 2 = x ∧ residue (Ol l) y = 1 := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq ((x : Ol l) : Ql l) two_pos
  have x0 : ((x : Ol l) : Ql l) ≠ 0 := fun e => x.ne_zero (Subtype.ext e)
  have y0 : y ≠ 0 := fun e => x0 (by rw [← hy, e]; simp)
  have ym : y ∈ Ol l := by
    rcases (Ol l).mem_or_inv_mem y with h | h
    · exact h
    · have : y = ((x : Ol l) : Ql l) * y⁻¹ := by rw [← hy]; field_simp
      rw [this]
      exact mul_mem (x : Ol l).2 h
  let z : Ol l := ⟨y, ym⟩
  have hz : z ^ 2 = x := Subtype.ext hy
  obtain ⟨u, hu⟩ : IsUnit z := (isUnit_pow_iff two_ne_zero).1 (hz ▸ x.isUnit)
  have hu2 : u ^ 2 = x := Units.ext (by rw [Units.val_pow_eq_pow_val, hu, hz])
  have r : (residue (Ol l) u - 1) * (residue (Ol l) u + 1) = 0 := by
    have : residue (Ol l) u ^ 2 = 1 := by rw [← map_pow, ← Units.val_pow_eq_pow_val, hu2, hx]
    linear_combination this
  rcases mul_eq_zero.1 r with h | h
  · exact ⟨u, hu2, sub_eq_zero.1 h⟩
  · refine ⟨-u, by simpa using hu2, ?_⟩
    simp only [Units.val_neg, map_neg]
    linear_combination -h
theorem sq_inj (h2 : l ≠ 2) {y y' : (Ol l)ˣ} (h : y ^ 2 = y' ^ 2) (r : residue (Ol l) y = 1) (r' : residue (Ol l) y' = 1) :
    y = y' := by
  have two : (2 : kl l) ≠ 0 := fun e => by
    have hp : l.Prime := Fact.out
    have := (CharP.cast_eq_zero_iff (kl l) l 2).1 (by exact_mod_cast e)
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
  have e : ((y : Ol l) - y') * ((y : Ol l) + y') = 0 := by
    have := congrArg Units.val h
    simp only [Units.val_pow_eq_pow_val] at this
    linear_combination this
  rcases mul_eq_zero.1 e with c | c
  · exact Units.ext (sub_eq_zero.1 c)
  · exfalso
    have := congrArg (residue (Ol l)) c
    rw [map_add, r, r', map_zero] at this
    exact two (by linear_combination this)
theorem ex_root (h2 : l ≠ 2) {D : Subgroup G} {c : G → (Ol l)ˣ} (hc : TensorProductLifting.IsCh D c) (r : ∀ g ∈ D, residue (Ol l) (c g) = 1) :
    ∃ χ : G → (Ol l)ˣ, TensorProductLifting.IsCh D χ ∧ ∀ g ∈ D, χ g ^ 2 = c g ∧ residue (Ol l) (χ g) = 1 := by
  let χ : G → (Ol l)ˣ := fun g => if h : g ∈ D then (ex_sq (c g) (r g h)).choose else 1
  have hχ : ∀ g ∈ D, χ g ^ 2 = c g ∧ residue (Ol l) (χ g) = 1 := fun g h => by
    simp only [χ, dif_pos h]
    exact (ex_sq (c g) (r g h)).choose_spec
  have hom : IsHom D χ := fun a ha b hb => sq_inj h2 (by
      rw [(hχ _ (mul_mem ha hb)).1, hc.1 a ha b hb, mul_pow, (hχ a ha).1, (hχ b hb).1]) (hχ _ (mul_mem ha hb)).2
    (by simp [(hχ a ha).2, (hχ b hb).2])
  have two : ∀ a ∈ D, ∀ b ∈ D, ‖((χ a : Ol l) : Ql l) - χ b‖ = ‖((c a : Ol l) : Ql l) - c b‖ := fun a ha b hb => by
    have two : (2 : kl l) ≠ 0 := fun e => by
      have hp : l.Prime := Fact.out
      have := (CharP.cast_eq_zero_iff (kl l) l 2).1 (by exact_mod_cast e)
      exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
    obtain ⟨u, hu⟩ : IsUnit ((χ a : Ol l) + χ b) := (residue_ne_zero_iff_isUnit _).1 (by
      rw [map_add, (hχ a ha).2, (hχ b hb).2]
      simpa [one_add_one_eq_two] using two)
    have e : ((c a : Ol l) : Ql l) - c b = (((χ a : Ol l) : Ql l) - χ b) * ((u : Ol l) : Ql l) := by
      rw [hu, ← (hχ a ha).1, ← (hχ b hb).1]
      simp only [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow, AddMemClass.coe_add]
      ring
    rw [e, norm_mul, (LocalLiftingRing.B.unit_norm u).1, mul_one]
  refine ⟨χ, ⟨hom, fun g₀ h₀ => ?_⟩, hχ⟩
  have := hc.2 g₀ h₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero] at this ⊢
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (two x hx g₀ h₀).symm
end
end TotallyRealModularity.H.i
end
end
