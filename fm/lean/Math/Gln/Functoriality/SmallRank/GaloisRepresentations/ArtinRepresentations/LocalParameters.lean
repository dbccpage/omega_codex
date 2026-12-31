import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.GaloisCompatibility
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.ArtinCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.RamanujanSelberg
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
section
open scoped Matrix Classical Pointwise NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData NumberField WeilDeligneTheory
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.ArtinLocalParameters₂
variable {F K : TotallyRealSubfield} {R : WeilDeligneTheory.Rest} {n n' : ℕ}
def IsTrivialOnGaloisGroup (ρ : GG F →* WeilDeligneTheory.Mat n ℂ) (M : Fld) : Prop := ∀ g : GG F, g.1 ∈ CharactersWithLocalConditions.Gal M → ρ g = 1
lemma Z_fam {ρ : GG F →* WeilDeligneTheory.Mat n ℂ} {M : Fld} (hM : FiniteDimensional ℚ M) (h : IsTrivialOnGaloisGroup ρ M) (v : TotallyRealFieldFinitePlace F) (t) {g}
    (hg : g ∈ (pt F v).W) : Z (pt F v) (artinLocalParameters F (ch ρ) (.inl v)) t g = ch ρ g := by
  have hW := weil
  let ψ : (pt F v).W →* WeilDeligneTheory.Mat n ℂ := ρ.comp (Subgroup.inclusion fun g hg => ((hW.le _).2 hg).2)
  have : IsSmoothCharacterBounded False (pt F v).k (pt F v).P n (restrictConjCharacter (pt F v).W 1 (ch ρ)) :=
    ⟨ψ, ⟨M, hM, fun g _ hg => h ⟨g, _⟩ hg⟩, False.elim, by
      unfold restrictConjCharacter ch; congr 1; funext g
      rw [inv_one, one_mul, mul_one]; exact subgroupExtendByZero_of_mem₂ _ ((hW.le _).2 g.2).2⟩
  rw [artinLocalParameters, invariant_parameterOfCharacter hW _ this, restrictConjCharacter_of_mem hg, inv_one, one_mul, mul_one]
lemma character_one_eq_dim₂ (ρ : GG F →* WeilDeligneTheory.Mat n ℂ) : ch ρ 1 = n :=
  (subgroupExtendByZero_coe _ (1 : GG F)).trans (by simp)
def cj (F : TotallyRealSubfield) (v : TotallyRealFieldInfinitePlace F) : GG F :=
  ⟨_, conjAt_mem (F.tr.isReal v) (Classical.epsilon_spec (exists_conjAt F.K v))⟩
lemma isConjAt_chosen_conjugation (v : TotallyRealFieldInfinitePlace F) : IsConjAt F.K v (cj F v) := Classical.epsilon_spec (exists_conjAt F.K v)
lemma mem_galoisGroup_of_isConjAt {v : TotallyRealFieldInfinitePlace F} {c : G} (h : IsConjAt F.K v c) (L : TotallyRealSubfield) : c ∈ GG L := by
  obtain ⟨φ, -, h⟩ := h
  have := conj_mem h L 1
  rwa [inv_one, one_mul, mul_one] at this
lemma fam_real (ρ : GG F →* WeilDeligneTheory.Mat n ℂ) (v : TotallyRealFieldInfinitePlace F) (e : Bool) (h : ρ (cj F v) = ((-1 : ℂ) ^ e.toNat) • 1) :
    artinLocalParameters F (ch ρ) (.inr v) = Multiset.replicate n (.inl (e, 0), 0) := by
  have e2 : ch ρ (Classical.epsilon (IsConjAt F.K v)) = (-1 : ℂ) ^ e.toNat * n :=
    (subgroupExtendByZero_coe _ (cj F v)).trans (by rw [h]; simp)
  rw [artinLocalParameters, character_one_eq_dim₂, e2]
  cases e <;> simp
lemma fam_even {ρ : GG F →* WeilDeligneTheory.Mat n ℂ} {L : TotallyRealSubfield} (h : IsTrivialOnGaloisGroup ρ L.K) (v : TotallyRealFieldInfinitePlace F) :
    artinLocalParameters F (ch ρ) (.inr v) = Multiset.replicate n (.inl (false, 0), 0) :=
  fam_real ρ v false (by simpa using h _ (mem_galoisGroup_of_isConjAt (isConjAt_chosen_conjugation v) L))
lemma tensor_replicate_parameter (a b : ℕ) (e e' : Bool) : tenP (l := locR) (Multiset.replicate a (.inl (e, 0), 0))
    (Multiset.replicate b (.inl (e', 0), 0)) = Multiset.replicate (a * b) (.inl (xor e e', 0), 0) := by
  rw [← Multiset.nsmul_singleton, ← Multiset.nsmul_singleton, ← Multiset.nsmul_singleton, tensorParameter_nsmul,
    laws_real.tensorComm₂, tensorParameter_nsmul, smul_smul, mul_comm]
  congr 1
  simp [tenP, locR, RI.realWeilTensorDecomposition, Bool.xor_comm]

lemma artin {L : TotallyRealSubfield} {ρ : GG F →* WeilDeligneTheory.Mat n ℂ} (hρ : IsTrivialOnGaloisGroup ρ L.K) (I : Type) [Fintype I] (m : I → ℤ) (E : I → TotallyRealSubfield)
    (h : ∀ i, F ≤ E i) (χ : ∀ i, GG (E i) →* ℂˣ) (hχ : ∀ i, TrivOn (χ i) L)
    (e : ∀ g : GG F, ∑ i, (m i : ℂ) * indChar _ (chiOf (h i) (χ i)) g = (ρ g).trace) (v) :
    (show ((WeilDeligneTheory.world R).loc F v).Par from artinLocalParameters F (ch ρ) v) + ∑ i, (-m i).toNat • InduceFamily (W := WeilDeligneTheory.world R) (h i) (artinLocalParameters (E i) (characterExtendByZero₃ (χ i))) v
      = ∑ i, (m i).toNat • InduceFamily (W := WeilDeligneTheory.world R) (h i) (artinLocalParameters (E i) (characterExtendByZero₃ (χ i))) v := by
  have hW := weil
  rcases v with v | v
  · refine Z_inj hW (pt F v) (funext fun t => funext fun g => ?_)
    by_cases hg : g ∈ (pt F v).W
    · have := int_sum m _ _ (e ⟨g, ((hW.le _).2 hg).2⟩)
      simp only [← Z_ind_chi (R := R) hW _ (hχ _) t v hg] at this
      rw [map_add, map_sum, map_sum]
      simp only [map_nsmul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
      rw [← this]; congr 1
      exact (Z_fam L.fd hρ v t hg).trans (subgroupExtendByZero_of_mem₂ _ _)
    · rw [Z_not _ _ _ hg, Z_not _ _ _ hg]
  · obtain ⟨φ, -⟩ := exists_ext F.K v.embedding
    obtain ⟨c, hc⟩ := exists_conj φ
    obtain ⟨g, rfl⟩ := exists_infinitePlace_eq φ v
    choose p p1 p2 using fun i => ind_chi_real (R := R) (h i) hc (χ i) g
    have e1 := e 1
    have e2 := e ⟨_, conj_mem hc F g⟩
    rw [map_one] at e1
    rw [hρ _ (conj_mem hc L g)] at e2
    have : (n, 0) + ∑ i, (-m i).toNat • p i = ∑ i, (m i).toNat • p i := sumDiffHom_injective (by
      simp only [map_add, map_sum, map_nsmul, p2]
      ext
      · simpa [Prod.fst_sum, SumDiffHom] using int_sum m _ _ e1
      · simpa [Prod.snd_sum, SumDiffHom] using int_sum m _ _ e2)
    have := congrArg RealParameterOfMultiplicities this
    simp only [map_add, map_sum, map_nsmul] at this
    simp only [p1]
    rw [fam_even hρ]
    simpa [RealParameterOfMultiplicities] using this

lemma tensor_dual_artinParameter {L : TotallyRealSubfield} {ρ : GG F →* WeilDeligneTheory.Mat n ℂ} (hρ : IsTrivialOnGaloisGroup ρ L.K) {σ : GG F →* WeilDeligneTheory.Mat (n * n) ℂ} (hσ : IsTrivialOnGaloisGroup σ L.K)
    (e : ∀ g, (σ g).trace = (ρ g).trace * (ρ g⁻¹).trace) :
    tensorFamily₂ (W := WeilDeligneTheory.world R) (artinLocalParameters F (ch ρ)) (dualFamily₂ (W := WeilDeligneTheory.world R) (artinLocalParameters F (ch ρ))) = artinLocalParameters F (ch σ) := by
  have hW := weil
  funext v
  rcases v with v | v
  · refine Z_inj hW (pt F v) (funext fun t => funext fun g => ?_)
    by_cases hg : g ∈ (pt F v).W
    · have m := ((hW.le _).2 hg).2
      refine (z_tenP hW _ _ _ t g).trans ?_
      rw [dualFamily₂, Z_dual hW, Z_fam L.fd hρ v t hg, Z_fam L.fd hρ v t (inv_mem hg), Z_fam L.fd hσ v t hg,
        ch, ch, subgroupExtendByZero_of_mem₂ _ m, subgroupExtendByZero_of_mem₂ _ m, subgroupExtendByZero_of_mem₂ _ (inv_mem m), e]
      rfl
    · rw [Z_not _ _ _ hg, Z_not _ _ _ hg]
  · rw [tensorFamily₂, dualFamily₂, fam_even hρ, fam_even hσ]
    refine Eq.trans ?_ (tensor_replicate_parameter n n false false)
    congr 1
    simp [dualP, WeilDeligneTheory.world, WeilDeligneTheory.loc, locR, RI.dual]

lemma tensor_character_artinParameter {L : TotallyRealSubfield} {M : Fld} (hM : FiniteDimensional ℚ M) {ρ : GG F →* WeilDeligneTheory.Mat n ℂ} (hρ : IsTrivialOnGaloisGroup ρ L.K)
    {η : GG F →* ℂˣ} (hη : ∀ g : GG F, g.1 ∈ CharactersWithLocalConditions.Gal M → η g = 1) :
    tensorFamily₂ (W := WeilDeligneTheory.world R) (artinLocalParameters F (ch ρ)) (artinLocalParameters F (characterExtendByZero₃ η)) = artinLocalParameters F (ch (twR ((Units.coeHom ℂ).comp η) ρ)) := by
  have hW := weil
  have e1 : characterExtendByZero₃ η = ch (twR ((Units.coeHom ℂ).comp η) (1 : GG F →* WeilDeligneTheory.Mat 1 ℂ)) := by
    unfold characterExtendByZero₃ ch; congr 1; funext g; simp [twistRep_apply₅]
  obtain ⟨N, hN, -, l1, l2⟩ := exists_normal_gal_le_gal L.fd hM
  funext v
  rw [e1]
  rcases v with v | v
  · refine Z_inj hW (pt F v) (funext fun t => funext fun g => ?_)
    by_cases hg : g ∈ (pt F v).W
    · have m := ((hW.le _).2 hg).2
      refine (z_tenP hW _ _ _ t g).trans ?_
      rw [Z_fam L.fd hρ v t hg, Z_fam hM (fun g b => by simp [twistRep_apply₅, hη g b]) v t hg,
        Z_fam hN (fun g b => by simp [twistRep_apply₅, hη g (l2 b), hρ g (l1 b)]) v t hg,
        ch, ch, ch, subgroupExtendByZero_of_mem₂ _ m, subgroupExtendByZero_of_mem₂ _ m, subgroupExtendByZero_of_mem₂ _ m]
      simp [twistRep_apply₅, mul_comm]
    · rw [Z_not _ _ _ hg, Z_not _ _ _ hg]
  · obtain ⟨e, he⟩ : ∃ e : Bool, (η (cj F v) : ℂ) = (-1) ^ e.toNat := by
      rcases mul_self_eq_one_iff.1 (show (η (cj F v) : ℂ) * η (cj F v) = 1 by
        rw [← Units.val_mul, ← map_mul, show cj F v * cj F v = 1 from Subtype.ext (WeilDeligneTheory.F.conj_sq (isConjAt_chosen_conjugation v))]
        simp) with q | q
      exacts [⟨false, by simpa using q⟩, ⟨true, by simpa using q⟩]
    rw [tensorFamily₂, fam_even hρ, fam_real _ v e (by simp [twistRep_apply₅, he]),
      fam_real _ v e (by simp [twistRep_apply₅, he, hρ _ (mem_galoisGroup_of_isConjAt (isConjAt_chosen_conjugation v) L)])]
    simpa using tensor_replicate_parameter n 1 false e
end AutomorphicRepresentationsGL.ArtinLocalParameters₂
end
end
section
open scoped Matrix Classical Pointwise NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData NumberField WeilDeligneTheory Filter
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.ArtinLocalParameters₂
variable {F K : TotallyRealSubfield} {R : WeilDeligneTheory.Rest} {n : ℕ}

theorem brauerG {L : TotallyRealSubfield} (hg : SymmetricPowerDeduction.Gal F L) {ρ : GG F →* WeilDeligneTheory.Mat n ℂ} (hρ : IsTrivialOnGaloisGroup ρ L.K) :
    ∃ (I : Type) (_ : Fintype I) (m : I → ℤ) (E : I → TotallyRealSubfield) (h : ∀ i, F ≤ E i) (χ : ∀ i, GG (E i) →* ℂˣ),
    (∀ i, SymmetricPowerDeduction.Gal (E i) L ∧ TrivOn (χ i) L) ∧
    (∀ g : GG F, ∑ i, (m i : ℂ) * indChar _ (chiOf (h i) (χ i)) g = (ρ g).trace) ∧
    ∃ (T : Type) (_ : Fintype T) (r : T → GG F), Reps ⊤ ((GG L).subgroupOf (GG F)) r ∧
      ((∑ i, m i * (if χ i = 1 then 1 else 0) : ℤ) : ℂ) * Fintype.card T = ∑ t, (ρ (r t)).trace := by
  let N := (GG L).subgroupOf (GG F)
  have : N.Normal := ⟨fun n hn g => hg.2 g g.2 n hn⟩
  have : CompactSpace (GG F) :=
    isCompact_iff_compactSpace.1 ((GG F).isClosed_of_isOpen (GlobalParameters₂.isOpen_absoluteGaloisSubgroup F)).isCompact
  have : Finite (GG F ⧸ N) :=
    N.quotient_finite_of_isOpen ((GlobalParameters₂.isOpen_absoluteGaloisSubgroup L).preimage continuous_subtype_val)
  let ρ' : GG F ⧸ N →* WeilDeligneTheory.Mat n ℂ := QuotientGroup.lift N ρ fun g hg => hρ g hg
  obtain ⟨I, hI, m, H, χ, hsum⟩ := WeilDeligneTheory.brauer (GG F ⧸ N) n ρ'
  let π := QuotientGroup.mk' N
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N
  have k1 : ∀ g : GG F, g.1 ∈ GG L ↔ π g = 1 := fun g => (QuotientGroup.eq_one_iff (N := N) g).symm
  have ex : ∀ i, ∃ E : TotallyRealSubfield, E ≤ L ∧ GG E = ((H i).comap π).map (GG F).subtype := fun i =>
    GlobalParameters₂.exists_fixed L _ fun g hg' => ⟨⟨g, GG_antitone hg.1 hg'⟩, by
      change π _ ∈ H i
      rw [(k1 _).1 hg']; exact one_mem _, rfl⟩
  choose E hE eE using ex
  have le : ∀ i, GG (E i) ≤ GG F := fun i => eE i ▸ Subgroup.map_subtype_le _
  have mem : ∀ i (g : GG F), g.1 ∈ GG (E i) ↔ π g ∈ H i := fun i g => by
    rw [eE]; simp
  let p : ∀ i, GG (E i) →* H i := fun i =>
    (π.comp (Subgroup.inclusion (le i))).codRestrict _ fun g => (mem i _).1 g.2
  have ps : ∀ i, Function.Surjective (p i) := fun i y => by
    obtain ⟨g, e⟩ := hπ y
    exact ⟨⟨g, (mem i g).2 (e ▸ y.2)⟩, Subtype.ext e⟩
  have pk : ∀ i (g : GG (E i)), g.1 ∈ GG L ↔ p i g = 1 := fun i g =>
    (k1 ⟨g, le i g.2⟩).trans ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
  have fin := Fintype.ofFinite (GG F ⧸ N)
  refine ⟨I, hI, m, E, fun i => GlobalParameters₂.le_of_absoluteGaloisSubgroup_le (le i), fun i => (χ i).comp (p i), fun i =>
    ⟨⟨hE i, fun g h => hg.2 g (le i h)⟩, fun g h => by simp [(pk i g).1 h]⟩, fun g => ?_,
    GG F ⧸ N, fin, Quotient.out, ⟨fun _ => trivial, fun s _ => ⟨s, QuotientGroup.eq.1 (Quotient.out_eq _)⟩,
      fun a b e => by rw [← a.out_eq', ← b.out_eq']; exact QuotientGroup.eq.2 e⟩, ?_⟩
  · refine Eq.trans ?_ (hsum (π g))
    exact Finset.sum_congr rfl fun i _ => congrArg _
      (GlobalParameters₂.indChar_comap π hπ (H i) _ (mem i) (χ i) _ (fun _ _ => rfl) g)
  · have h1 := Finset.sum_congr (s₁ := Finset.univ) rfl fun g _ => hsum g
    rw [Finset.sum_comm] at h1
    simp only [← Finset.mul_sum, GlobalParameters₂.sum_indChar] at h1
    have iff : ∀ i, (χ i).comp (p i) = 1 ↔ χ i = 1 := fun i =>
      ⟨fun e => (MonoidHom.cancel_right (ps i)).1 (e.trans (MonoidHom.one_comp _).symm),
        fun e => by rw [e, MonoidHom.one_comp]⟩
    rw [Int.cast_sum, Finset.sum_mul]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h1.trans (Finset.sum_congr rfl fun γ _ => ?_))
    · by_cases e : χ i = 1
      · rw [if_pos e, if_pos ((iff i).2 e)]; simp
      · rw [if_neg e, if_neg (mt (iff i).1 e)]; simp
    · conv_lhs => rw [← γ.out_eq']
      rfl

theorem artin_eq_one_iff (H : Hyp (WeilDeligneTheory.world R)) (A : ArtinMapCompatible R) (hc : Chebotarev) {L : TotallyRealSubfield} (hg : SymmetricPowerDeduction.Gal K L)
    {χ : GG K →* ℂˣ} (h : TrivOn χ L) : R.art χ = R.one K ↔ χ = 1 := by
  have hW := weil
  have key : ∀ v t g, g ∈ (pt K v).W → Z (pt K v) (R.par (R.art χ) (.inl v)) t g = characterExtendByZero₃ χ g ∧
      Z (pt K v) (R.par (R.one K) (.inl v)) t g = 1 := fun v t g hg => by
    obtain ⟨ψ, -, p2, p3, -⟩ := exists_isSmoothCharacterBounded_restrict hW h v
    constructor
    · rw [(A χ L h).2, artinLocalParameters, invariant_parameterOfCharacter hW _ (p2 ▸ p3), restrictConjCharacter_of_mem hg, inv_one, one_mul, mul_one]
    · rw [show R.par (R.one K) (.inl v) = _ from H.af.par_one K (.inl v)]
      refine (congrFun (congrFun (Z_single _ _) t) g).trans ?_
      show (trivialIrreducibleWeilCharacter _ _).1 g * nrm _ _ (0 : ℝ) g * sg 0 t = 1
      simp [trivialIrreducibleWeilCharacter_apply hg]
  refine ⟨fun e => MonoidHom.ext fun g => ?_, fun e => GlobalParameters₂.strong_multiplicity_one₃ H (.of_forall fun v => ?_)⟩
  · obtain ⟨Q, q1, -, -, φ, q3, q4⟩ := hc K.K L.K L.fd hg g g.2 ∅ (by simp)
    obtain ⟨w, u, hu, rfl⟩ := WeilDeligneTheory.exists_pt K q1
    have m := (hW.conj (pt K w) u φ hu).1.1 (mem_weilGroup_of_isFrob q3)
    have := key w 1 _ m
    rw [e, this.2, chx_conj_eq χ hu, characterExtendByZero₃, subgroupExtendByZero_of_mem₂ _ q3.1] at this
    have a := h ((⟨φ, q3.1⟩ : GG K)⁻¹ * g) q4
    rw [map_mul, map_inv, inv_mul_eq_one] at a
    exact a ▸ Units.ext this.1.symm
  · refine Z_inj hW (pt K v) (funext fun t => funext fun g => ?_)
    by_cases hg : g ∈ (pt K v).W
    · refine (key v t g hg).1.trans (Eq.trans ?_ (key v t g hg).2.symm)
      rw [e, characterExtendByZero₃, subgroupExtendByZero_of_mem₂ _ ((hW.le _).2 hg).2]; rfl
    · rw [Z_not _ _ _ hg, Z_not _ _ _ hg]

theorem even (H : Hyp (WeilDeligneTheory.world R)) (A : ArtinMapCompatible R) (hc : Chebotarev) {L : TotallyRealSubfield} (hg : SymmetricPowerDeduction.Gal F L)
    {ρ : GG F →* WeilDeligneTheory.Mat n ℂ} (hρ : IsTrivialOnGaloisGroup ρ L.K) (hi : WeilDeligneTheory.Irred ρ) : ∃ π : R.Cusp F, R.par π = artinLocalParameters F (ch ρ) := by
  have hO := ifOrd H
  obtain ⟨σ, -, -, s1, s2⟩ := exists_fin (kron ρ (dualMatrixRep₅ ρ)) (m := n * n) (by simp)
  have hσ : IsTrivialOnGaloisGroup σ L.K := fun g h => s1 g (by simp [kron, dualMatrixRep₅, hρ g h, hρ g⁻¹ (inv_mem h)])
  replace s2 : ∀ g, (σ g).trace = (ρ g).trace * (ρ g⁻¹).trace := fun g => by
    rw [s2]; simp [kron, dualMatrixRep₅, Matrix.trace_kronecker]
  obtain ⟨I, _, m, E, h, χ, hE, hs, -⟩ := brauerG hg hρ
  obtain ⟨J, _, m', E', h', χ', hE', hs', T, _, r, hr, cnt⟩ := brauerG hg hσ
  have : ((GG L).subgroupOf (GG F)).Normal := ⟨fun n hn g => hg.2 g g.2 n hn⟩
  have ir : IsIrreducibleCharacterWithCoeffsIn (LeftInvariantFunctions ℂ ((GG L).subgroupOf (GG F))) (trc ρ) := ⟨n, ρ, coef_leftInvariantFunctions_iff.2 fun u hu => hρ u hu, hi, rfl⟩
  have o := orth hr ir ir
  rw [if_pos rfl] at o
  have : Nonempty T := ⟨(hr.ex 1 trivial).choose⟩
  have hcnt : ∑ i, m' i * (if χ' i = 1 then 1 else 0) = 1 := by
    apply Int.cast_injective (α := ℂ)
    apply mul_right_cancel₀ (Nat.cast_ne_zero.2 (Fintype.card_ne_zero (α := T)))
    rw [cnt, Int.cast_one, one_mul, ← o]
    exact Finset.sum_congr rfl fun t _ => s2 _
  choose B uB hB using fun i => main_C1 H (h i) (R.art (χ i))
  let X : J → (WeilDeligneTheory.world R).Fam F := fun j => InduceFamily (h' j) (artinLocalParameters (E' j) (characterExtendByZero₃ (χ' j)))
  have oX : ∀ j, Ord (X j) (if χ' j = 1 then 1 else 0) := fun j => by
    have e := (A _ L (hE' j).2).2
    refine hO.ind _ (e ▸ H.af.par_unr (R.art (χ' j))) ?_
    have := hO.rs (K := E' j) (R.art (χ' j)) (R.one _)
    convert this using 1
    · funext v
      rw [tensorFamily₂, dualFamily₂, show (WeilDeligneTheory.world R).par (R.one _) v = _ from H.af.par_one _ v]
      have l := H.lf.laws (E' j) v
      rw [show dualP {(((WeilDeligneTheory.world R).loc (E' j) v).one, (0 : ℝ))} = {(((WeilDeligneTheory.world R).loc (E' j) v).one, 0)} by
        simp [dualP, l.dual_one], l.tensorParameter_one]
      exact (congrFun e v).symm
    · exact if_congr (artin_eq_one_iff H A hc (hE' j).1 (hE' j).2).symm rfl rfl
  refine GlobalParameters₂.cancel (W := WeilDeligneTheory.world R) hO (artinLocalParameters F (ch ρ)) _ (∑ i, (m i).toNat • B i) (∑ i, (-m i).toNat • B i)
    (GlobalParameters₂.unitary_sum _ _ _ uB) (GlobalParameters₂.unitary_sum _ _ _ uB) ?_ ?_ _
    (GlobalParameters₂.ord_sum hO Finset.univ (fun i => (-m' i).toNat) _ _ oX) ?_
  · have k : ∀ i, (WeilDeligneTheory.world R).par (R.art (χ i)) = artinLocalParameters (E i) (characterExtendByZero₃ (χ i)) := fun i => (A _ L (hE i).2).2
    simp only [GlobalParameters₂.isobaricParameter_sum_nsmul, hB, k]
    funext v
    simpa [Finset.sum_apply] using (artin (R := R) hρ I m E h χ (fun i => (hE i).2) hs v).symm
  · intro h0
    obtain ⟨v⟩ : Nonempty (TotallyRealFieldInfinitePlace F) := inferInstance
    have := congrArg Multiset.card ((fam_even hρ v).symm.trans (congrFun h0 (.inr v)))
    exact hi.1.ne' (by simpa using this)
  · have := GlobalParameters₂.ord_sum hO Finset.univ (fun i => (m' i).toNat) _ _ oX
    rw [tensor_dual_artinParameter hρ hσ s2]
    convert this using 1
    · funext v
      simpa [Finset.sum_apply, X] using artin (R := R) hσ J m' E' h' χ' (fun i => (hE' i).2) hs' v
    apply Nat.cast_injective (R := ℤ)
    push_cast
    refine (congrArg _ hcnt.symm).trans (Finset.sum_add_distrib.symm.trans
      (Finset.sum_congr rfl fun i _ => ?_))
    split_ifs <;> omega
end AutomorphicRepresentationsGL.ArtinLocalParameters₂
end
end
