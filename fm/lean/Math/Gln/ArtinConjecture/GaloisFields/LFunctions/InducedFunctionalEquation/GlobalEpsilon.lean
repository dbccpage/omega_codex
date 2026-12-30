import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedFunctionalEquation.InducedDimension
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.StandardCharacterTrace
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField ArtinGalois.Par Filter Matrix
open LocalCorrespondence (lf WD)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InductionFunctionalEquation

section glue
variable {x y : LocalCorrespondence.LF}

theorem normPow_zero_eq_one (w : x.W) : LocalCorrespondence.LF.nrm 0 w = 1 := by simp [LocalCorrespondence.LF.nrm]

theorem tr_cast' {n m : ℕ} (h : n = m) (V : WD x n) : (h ▸ V : WD x m).tr = V.tr := by subst h; rfl

theorem ind_cast' {n m k : ℕ} (h : n = m) {e : LocalCorrespondence.Ext x y} {V : WD y k} {U : WD x n}
    (hU : WD.IsInd (fun _ : Unit => e) (fun _ => V) U) : WD.IsInd (fun _ : Unit => e) (fun _ => V) (h ▸ U) := by
  subst h; exact hU

theorem col_eq {N n1 m : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (J : Fin m → Matrix (Fin N) (Fin n1) ℂ)
    (j0 : Matrix (Fin n1) (Fin 1) ℂ) (c : Fin m) :
    A * (Matrix.of fun r c' => (J c' * j0) r 0) * Matrix.single c (0 : Fin 1) (1 : ℂ) = A * J c * j0 := by
  ext r t
  fin_cases t
  simp [Matrix.mul_apply, Matrix.single_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem col_apply {N n1 m : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (J : Fin m → Matrix (Fin N) (Fin n1) ℂ)
    (j0 : Matrix (Fin n1) (Fin 1) ℂ) (r : Fin N) (c : Fin m) :
    (A * (Matrix.of fun r c' => (J c' * j0) r 0)) r c = (A * J c * j0) r 0 := by
  have := congrFun (congrFun (col_eq A J j0 c) r) 0
  rw [← this]
  simp [Matrix.mul_apply, Matrix.single_apply]

theorem glue (e : LocalCorrespondence.Ext x y) (m : ℕ) {n1 : ℕ} (W1 : WD x n1)
    (h1 : WD.IsInd (fun _ : Unit => e) (fun _ => trivialWeilDeligneOfRank y 1) W1) {N : ℕ} (X : WD x N)
    (hX : WD.IsSum (fun _ : Fin m => W1) 0 X) : WD.IsInd (fun _ : Unit => e) (fun _ => trivialWeilDeligneOfRank y m) X := by
  obtain ⟨hn1, j1, hsp1, hj1⟩ := h1
  obtain ⟨hN, J, hspJ, hJ⟩ := hX
  set j0 := j1 ()
  have hρ : ∀ w' w, e.Im w' w → ∀ c, X.ρ w * J c * j0 = J c * j0 := fun w' w hw c => by
    rw [(hJ c).2 w, Pi.zero_apply, normPow_zero_eq_one, one_smul, Matrix.mul_assoc, (hj1 ()).2 w' w hw]; simp [trivialWeilDeligneOfRank, j0]
  have hρ' : ∀ w c, X.ρ w * J c = J c * W1.ρ w := fun w c => by
    rw [(hJ c).2 w, Pi.zero_apply, normPow_zero_eq_one, one_smul]
  have hNN : ∀ c, X.N * J c * j0 = 0 := fun c => by
    rw [(hJ c).1, Matrix.mul_assoc, (hj1 ()).1]; simp [trivialWeilDeligneOfRank]
  have hsp1' : ⨆ w, LinearMap.range (W1.ρ w * j0).mulVecLin = ⊤ := by simpa using hsp1
  refine ⟨by rw [hN]; simp [hn1]; ring, fun _ => Matrix.of fun r c' => (J c' * j0) r 0, ?_,
    fun _ => ⟨?_, fun w' w hw => ?_⟩⟩
  · refine eq_top_iff.2 ?_
    rw [← hspJ]
    refine iSup_le fun c => ?_
    have e1 : LinearMap.range (J c).mulVecLin =
        ⨆ w, LinearMap.range (J c * (W1.ρ w * j0)).mulVecLin := by
      rw [← Submodule.map_top, ← hsp1', Submodule.map_iSup]
      refine iSup_congr fun w => ?_
      rw [← LinearMap.range_comp, ← Matrix.mulVecLin_mul]
    rw [e1]
    refine iSup_le fun w => ?_
    have e2 : J c * (W1.ρ w * j0) = X.ρ w * (Matrix.of fun r c' => (J c' * j0) r 0) *
        Matrix.single c (0 : Fin 1) (1 : ℂ) := by
      rw [col_eq, ← Matrix.mul_assoc, hρ' w c]
    rw [e2, Matrix.mulVecLin_mul]
    refine (LinearMap.range_comp_le_range _ _).trans ?_
    exact le_iSup_of_le () (le_iSup_of_le w le_rfl)
  · ext r c
    rw [col_apply, hNN c]
    simp [trivialWeilDeligneOfRank]
  · ext r c
    rw [col_apply, hρ w' w hw c]
    simp [trivialWeilDeligneOfRank]

end glue

section red
variable {x y : LocalCorrespondence.LF}

theorem triv_tr1 (e : LocalCorrespondence.Ext x y) (m : ℕ) {n1 nm : ℕ} (W1 : WD x n1)
    (h1 : WD.IsInd (fun _ : Unit => e) (fun _ => trivialWeilDeligneOfRank y 1) W1) (Wm : WD x nm)
    (hm : WD.IsInd (fun _ : Unit => e) (fun _ => trivialWeilDeligneOfRank y m) Wm) : ∀ w, Wm.tr w = m * W1.tr w := by
  obtain ⟨X, hX⟩ := WeilDeligneDictionary.exSum x (Fin m) (fun _ => n1) (fun _ => W1) 0
  have hXi := glue e m W1 h1 X hX
  obtain ⟨U, hU⟩ := (WeilDeligneDictionary.ops x).2.2.2.2.2.2 Unit (fun _ => y) (fun _ => e) m (fun _ => trivialWeilDeligneOfRank y m)
  have i1 := (hU (hm.1 ▸ Wm)).1 (ind_cast' hm.1 hm)
  have i2 := (hU (hXi.1 ▸ X)).1 (ind_cast' hXi.1 hXi)
  have t1 : Wm.tr = X.tr := by
    rw [← tr_cast' hm.1 Wm, ← ArtinGaloisProofs.InducedConductorBound.tr_iso i1, ArtinGaloisProofs.InducedConductorBound.tr_iso i2, tr_cast']
  obtain ⟨-, hXt⟩ := ArtinGaloisProofs.e_ranks.tr_sum hX
  intro w
  rw [t1, hXt]
  simp [normPow_zero_eq_one]

theorem trace_ind_trivial_eq_mul {k : ℕ} {y : Fin k → LocalCorrespondence.LF} (e : ∀ i, LocalCorrespondence.Ext x (y i)) (m : ℕ) {nm n1 : ℕ} (Um : WD x nm)
    (hm : WD.IsInd e (fun i => trivialWeilDeligneOfRank (y i) m) Um) (U1 : WD x n1) (h1 : WD.IsInd e (fun i => trivialWeilDeligneOfRank (y i) 1) U1) :
    ∀ w, Um.tr w = m * U1.tr w := by
  choose Wm hWm using fun i => ArtinGaloisProofs.InducedConductorBound.ind_ex (e i) (trivialWeilDeligneOfRank (y i) m)
  choose W1 hW1 using fun i => ArtinGaloisProofs.InducedConductorBound.ind_ex (e i) (trivialWeilDeligneOfRank (y i) 1)
  have a1 := ArtinGaloisProofs.InducedConductorBound.ind_tr e _ Um hm Wm hWm
  have a2 := ArtinGaloisProofs.InducedConductorBound.ind_tr e _ U1 h1 W1 hW1
  intro w
  rw [a1, a2, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => triv_tr1 (e i) m (W1 i) (hW1 i) (Wm i) (hWm i) w

theorem eps_pow {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} (hε : LocalCorrespondence.IsEps a ε) (D : LocalCorrespondence.Ms x) {nm n1 : ℕ} (Um : WD x nm)
    (U1 : WD x n1) (m : ℕ) (ht : ∀ w, Um.tr w = m * U1.tr w) (s : ℂ) :
    ε x D.ψ (Um.tr * LocalCorrespondence.LF.nrm s) = (ε x D.ψ (U1.tr * LocalCorrespondence.LF.nrm s)) ^ m := by
  have h := ArtinGaloisProofs.InducedConductorBound.eps_sum hε D m (fun _ => n1) (fun _ => LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ U1 s) nm (LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ Um s)
    (by
      funext w
      simp only [LocalCorrespondence.LocalFieldBasicFacts.tr_tw, Pi.mul_apply, Finset.sum_apply, ht w, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring)
  simp only [LocalCorrespondence.LocalFieldBasicFacts.tr_tw, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact h

theorem detOn_one {n : ℕ} (S : Submodule ℂ (Fin n → ℂ)) : LocalCorrespondence.detOn (1 : LocalCorrespondence.Mat n) S = 1 := by
  have h : ∀ a ∈ S, (1 : LocalCorrespondence.Mat n).mulVecLin a ∈ S := fun a ha => by simpa using ha
  rw [LocalCorrespondence.detOn, dif_pos h]
  have : (1 : LocalCorrespondence.Mat n).mulVecLin.restrict h = LinearMap.id := LinearMap.ext fun a => Subtype.ext (by simp)
  rw [this, LinearMap.det_id]

theorem ratio_trivialWeilDeligneOfRank (m : ℕ) (Ψ : y.W) {t : ℂ} (ht : t ≠ 0) :
    LocalCorrespondence.detOn (-t • (trivialWeilDeligneOfRank y m).ρ Ψ) (trivialWeilDeligneOfRank y m).inv / LocalCorrespondence.detOn (-t • (trivialWeilDeligneOfRank y m).ρ Ψ) (trivialWeilDeligneOfRank y m).inertiaInvariantsKerMonodromy = 1 := by
  have hN : (trivialWeilDeligneOfRank y m).inertiaInvariantsKerMonodromy = (trivialWeilDeligneOfRank y m).inv := by simp [WD.inertiaInvariantsKerMonodromy, trivialWeilDeligneOfRank]
  rw [hN]
  refine div_self ?_
  have : (trivialWeilDeligneOfRank y m).ρ Ψ = 1 := rfl
  rw [this, ArtinGaloisProofs.InducedConductorBound.det_smul_on _ _ (neg_ne_zero.2 ht), detOn_one, mul_one]
  exact pow_ne_zero _ (neg_ne_zero.2 ht)

end red

theorem epsilon_ind_trivial_eq_pow {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hW : ArtinGalois.EL.WDc) {x : LocalCorrespondence.LF} {k : ℕ}
    {y : Fin k → LocalCorrespondence.LF} (e : ∀ i, LocalCorrespondence.Ext x (y i)) (f : Fin k → ℕ) (hf : ∀ i, 1 ≤ f i)
    (hq : ∀ i, (y i).q = x.q ^ f i) (D : LocalCorrespondence.Ms x) {Φ : x.W} (hΦ : LocalCorrespondence.LF.deg Φ = -1) {Ψ : ∀ i, (y i).W}
    (hΨ : ∀ i, LocalCorrespondence.LF.deg (Ψ i) = -1) (m : ℕ) {nm n1 : ℕ} (Um : WD x nm) (hm : WD.IsInd e (fun i => trivialWeilDeligneOfRank (y i) m) Um)
    (U1 : WD x n1) (h1 : WD.IsInd e (fun i => trivialWeilDeligneOfRank (y i) 1) U1) (s : ℂ) :
    Um.eps ε Φ D.ψ s = (U1.eps ε Φ D.ψ s) ^ m := by
  have r1 := ratio_ind hW e _ Um hm f hf hq hΦ hΨ s
  have r2 := ratio_ind hW e _ U1 h1 f hf hq hΦ hΨ s
  rw [Finset.prod_eq_one fun i _ => ratio_trivialWeilDeligneOfRank (y := y i) m (Ψ i) (ArtinGaloisProofs.e_e22.q_pow (y i) (-s))] at r1
  rw [Finset.prod_eq_one fun i _ => ratio_trivialWeilDeligneOfRank (y := y i) 1 (Ψ i) (ArtinGaloisProofs.e_e22.q_pow (y i) (-s))] at r2
  unfold WD.eps
  rw [r1, r2, mul_one, mul_one]
  exact eps_pow hL.2.1 D Um U1 m (trace_ind_trivial_eq_mul e m Um hm U1 h1) s

theorem epsilon_trivialWeilDeligne_eq_pow {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (y : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms y)
    (m : ℕ) (Ψ : y.W) (s : ℂ) : (trivialWeilDeligneOfRank y m).eps ε Ψ D.ψ s = ((trivialWeilDeligneOfRank y 1).eps ε Ψ D.ψ s) ^ m := by
  unfold WD.eps
  rw [ratio_trivialWeilDeligneOfRank m Ψ (ArtinGaloisProofs.e_e22.q_pow y (-s)), ratio_trivialWeilDeligneOfRank 1 Ψ (ArtinGaloisProofs.e_e22.q_pow y (-s)), mul_one, mul_one]
  exact eps_pow hL.2.1 D _ _ m (fun w => by simp [WD.tr, trivialWeilDeligneOfRank]) s

theorem iso_self {x : LocalCorrespondence.LF} {n : ℕ} (V : WD x n) : V.Iso V := ⟨1, by simp, fun w => by simp⟩

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem loc_v1 {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hStd : ArtinGalois.StandardCharacterTrace.StdTr) (hW : ArtinGalois.EL.WDc)
    {φ' : Fam K} {φ : Fam F} (h : Ind φ' φ) {θ : Fam F} (hθ : Ind (triv K 1) θ)
    {D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (lf v)} {D' : ∀ w : RamanujanSelberg.Pl K, LocalCorrespondence.Ms (lf w)} {Φ : ∀ v : RamanujanSelberg.Pl F, (lf v).W}
    {Φ' : ∀ w : RamanujanSelberg.Pl K, (lf w).W} (hD : StdPsi D) (hD' : StdPsi D') (hΦ : IsGeometricFrobeniusFamily Φ) (hΦ' : IsGeometricFrobeniusFamily Φ')
    (v : RamanujanSelberg.Pl F) (s : ℂ) :
    (φ.fin v).eps ε (Φ v) (D v).ψ s * ∏ w ∈ fib v, (((triv K 1).fin w).eps ε (Φ' w) (D' w).ψ s) ^ φ'.n =
      (∏ w ∈ fib v, (φ'.fin w).eps ε (Φ' w) (D' w).ψ s) * ((θ.fin v).eps ε (Φ v) (D v).ψ s) ^ φ'.n := by
  let ι := {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v}
  have : Finite ι := ArtinGaloisProofs.e_e51.finite_over v
  let _ : Fintype ι := Fintype.ofFinite ι
  let eqv : Fin (Nat.card ι) ≃ ι := (Finite.equivFin ι).symm
  choose e he using fun i => ext_over (eqv i).1 v (eqv i).2
  have hII := h.1 v _ eqv e he
  have hI1 := hθ.1 v _ eqv e he
  have hDi : ∀ i b, (D' (eqv i).1).ψ b = (D v).ψ ((e i).tr b) := fun i =>
    hStd F K D D' hD hD' v (eqv i).1 (e i) (eqv i).2 (he i)
  obtain ⟨Um, hUm⟩ := (WeilDeligneDictionary.ops (lf v)).2.2.2.2.2.2 (Fin (Nat.card ι)) (fun i => lf (eqv i).1) e φ'.n
    (fun i => trivialWeilDeligneOfRank (lf (eqv i).1) φ'.n)
  have hm := (hUm Um).2 (iso_self Um)
  have hf : ∀ i, 1 ≤ (eqv i).1.asIdeal.inertiaDeg (𝓞 F) := fun i => inertia_pos (F := F) _
  have hq : ∀ i, (lf (eqv i).1).q = (lf v).q ^ (eqv i).1.asIdeal.inertiaDeg (𝓞 F) := fun i => q_over _ v (eqv i).2
  have key := eps_loc hL hW e (D v) (fun i => D' (eqv i).1) hDi (fun i => φ'.fin (eqv i).1) (φ.fin v) hII Um hm
    (fun i => (eqv i).1.asIdeal.inertiaDeg (𝓞 F)) hf hq (hΦ v) (fun i => hΦ' _) s
  rw [epsilon_ind_trivial_eq_pow hL hW e _ hf hq (D v) (hΦ v) (fun i => hΦ' _) φ'.n Um hm (θ.fin v) hI1 s] at key
  rw [Finset.prod_congr rfl fun i _ => epsilon_trivialWeilDeligne_eq_pow hL (lf (eqv i).1) (D' (eqv i).1) φ'.n (Φ' (eqv i).1) s] at key
  have c1 : ∀ g : RamanujanSelberg.Pl K → ℂ, ∏ i, g (eqv i).1 = ∏ w ∈ fib v, g w := fun g => by
    rw [Equiv.prod_comp eqv (fun x : ι => g x.1)]
    exact (Finset.prod_subtype (fib v) (fun w => mem_fib) g).symm
  rw [← c1, ← c1]
  exact key

theorem globalEpsilon_eq_globalEpsilon {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hP : ArtinGalois.DeligneLocalConstants.Loc)
    (hStd : ArtinGalois.StandardCharacterTrace.StdTr) (hLent : ArtinGalois.AutomorphicParameterComparison.Lent) (hBr : ArtinGalois.AutomorphicParameterComparison.FamilyOperationsComparison) (hOE : ArtinGalois.E.OpsEx) (hW : ArtinGalois.EL.WDc)
    {φ' : Fam K} {φ : Fam F} (h : Ind φ' φ)
    {D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (lf v)} {D' : ∀ w : RamanujanSelberg.Pl K, LocalCorrespondence.Ms (lf w)} {Φ : ∀ v : RamanujanSelberg.Pl F, (lf v).W}
    {Φ' : ∀ w : RamanujanSelberg.Pl K, (lf w).W} (hD : StdPsi D) (hD' : StdPsi D') (hΦ : IsGeometricFrobeniusFamily Φ) (hΦ' : IsGeometricFrobeniusFamily Φ') (s : ℂ) :
    (∏ᶠ v, (φ.fin v).eps ε (Φ v) (D v).ψ s) * epsilonInfinite φ = (∏ᶠ w, (φ'.fin w).eps ε (Φ' w) (D' w).ψ s) * epsilonInfinite φ' := by
  obtain ⟨θ, hθ⟩ := (hOE a ε r hL F K).2.1 (triv K 1)
  obtain ⟨S1, hS1⟩ := epsSupp hL hP φ hD hΦ
  obtain ⟨S2, hS2⟩ := epsSupp hL hP θ hD hΦ
  obtain ⟨T1, hT1⟩ := epsSupp hL hP φ' hD' hΦ'
  obtain ⟨T2, hT2⟩ := epsSupp hL hP (triv K 1) hD' hΦ'
  set S := S1 ∪ S2 ∪ (T1 ∪ T2).image (fun w => w.under (𝓞 F)) with hS
  have hT : ∀ w ∉ PlacesAboveFinset (K := K) S, w ∉ T1 ∧ w ∉ T2 := fun w hw => by
    refine ⟨fun h' => hw ?_, fun h' => hw ?_⟩ <;>
      exact mem_placesAboveFinset.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp [h'])))
  have eA := finprod_S (fun v => (φ.fin v).eps ε (Φ v) (D v).ψ s) S fun v hv =>
    hS1 v (fun h' => hv (by simp [hS, h'])) s
  have eΘ := finprod_S (fun v => (θ.fin v).eps ε (Φ v) (D v).ψ s) S fun v hv =>
    hS2 v (fun h' => hv (by simp [hS, h'])) s
  have eA' := finprod_S (fun w => (φ'.fin w).eps ε (Φ' w) (D' w).ψ s) (PlacesAboveFinset S) fun w hw => hT1 w (hT w hw).1 s
  have eC := finprod_S (fun w => ((triv K 1).fin w).eps ε (Φ' w) (D' w).ψ s) (PlacesAboveFinset S) fun w hw =>
    hT2 w (hT w hw).2 s
  have hloc : (∏ v ∈ S, (φ.fin v).eps ε (Φ v) (D v).ψ s) *
      (∏ w ∈ PlacesAboveFinset S, ((triv K 1).fin w).eps ε (Φ' w) (D' w).ψ s) ^ φ'.n =
      (∏ w ∈ PlacesAboveFinset S, (φ'.fin w).eps ε (Φ' w) (D' w).ψ s) * (∏ v ∈ S, (θ.fin v).eps ε (Φ v) (D v).ψ s) ^ φ'.n := by
    rw [← Finset.prod_pow, ← Finset.prod_pow, prod_placesAboveFinset, prod_placesAboveFinset, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => loc_v1 hL hStd hW h hθ hD hD' hΦ hΦ' v s
  have hone := epsOne1 hL hP hLent hBr hθ (by rw [ind_dim hθ]; rfl) hD hD' hΦ hΦ' s
  have e2 : epsilonInfinite θ = Complex.I ^ cardComplexPlacesOverReal F K := by
    rw [infiniteEpsilon_of_ind hθ, infiniteEpsilon_trivial, mul_one]
    show Complex.I ^ (1 * cardComplexPlacesOverReal F K) = _
    rw [one_mul]
  rw [infiniteEpsilon_trivial, mul_one, e2, eΘ, eC] at hone
  have hΘ : ∏ v ∈ S, (θ.fin v).eps ε (Φ v) (D v).ψ s ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun v _ => eps_ne hL hP (D v) _ (hΦ v) s
  have key : (∏ v ∈ S, (φ.fin v).eps ε (Φ v) (D v).ψ s) * Complex.I ^ (φ'.n * cardComplexPlacesOverReal F K) =
      ∏ w ∈ PlacesAboveFinset S, (φ'.fin w).eps ε (Φ' w) (D' w).ψ s := by
    apply mul_right_cancel₀ (pow_ne_zero φ'.n hΘ)
    rw [← hone, mul_pow] at hloc
    rw [mul_comm φ'.n (cardComplexPlacesOverReal F K), pow_mul]
    linear_combination hloc
  rw [eA, eA', infiniteEpsilon_of_ind h, ← key]
  ring

end ArtinGaloisProofs.InductionFunctionalEquation
