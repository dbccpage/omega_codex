import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.InducedCharacterStatements
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AbelianCharacters.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinInduction.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RanksAndTraces.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.HomSpaces
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedTrace.Main
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionLocalGlobal.PlacesAbovePrime
import Gln.ArtinConjecture.GaloisFields.Assembly.BaseChange.SolvableCase
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AuxiliaryCharacters.InductionIdentities
import Gln.ArtinConjecture.GaloisFields.Assembly.StrongArtinGalois.StrongArtin
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.WeilTraceFamilies
noncomputable section
namespace ArtinSoluble.X.Fr.WeilTraceSum
open NumberField Filter ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf)
open LocalCorrespondence.LF (deg)
open DworkFamily.St (Fld)
open ArtinGalois.FieldTowers (SplitsCompletely)
open ArtinGaloisProofs.CyclicStepCharacters (dat_form family_iso_of_same_form trace_eq_of_family_iso₂ exists_restricted_families_ofForm)
variable {F : Type} [Field F] [NumberField F]

def germ : Dat F →+* Germ (cofinite : Filter (RamanujanSelberg.Pl F)) ({m : ℕ // 0 < m} → ℂ) :=
  (Germ.coeRingHom _).comp ⟨⟨⟨fun a v m => a v m, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩

theorem ae {a b : Dat F} : EqAtAlmostAllPlaces a b ↔ germ a = germ b :=
  ⟨fun h => Germ.coe_eq.2 (h.mono fun _ h => funext fun m => h m m.2), fun h => (Germ.coe_eq.1 h).mono fun _ h m k => congrFun h ⟨m, k⟩⟩

def tr (φ : Fam F) : Tr F := fun v => (φ.fin v).tr

set_option synthInstance.maxHeartbeats 200000 in
def dat : Tr F →+* Germ (cofinite : Filter (RamanujanSelberg.Pl F)) ({m : ℕ // 0 < m} → ℂ) :=
  germ.comp ⟨⟨⟨fun c v m => c v ((Classical.epsilon fun Φ => deg Φ = -1) ^ m), rfl⟩, fun _ _ => by exact rfl⟩, rfl, fun _ _ => by exact rfl⟩

theorem datum_isobaricSum_eq_sum {S : RamanujanSelberg.RealIsobaricSum F} (h : ∀ i, S.x i = 0) : isobaricSumDatum S = ∑ i, cuspFormDatum (S.f i) := by ext v m; simp [isobaricSumDatum, h]

def IsSphericalFormTrace (r : LocalCorrespondence.Rec) (c : Tr ℚ) : Prop := ∃ f φ, Sph f.φ ∧ OfForm r f φ ∧ tr φ = c

theorem disjoint (K k : Fld) [NumberField K] [NumberField k] [IsGalois ℚ k] (h : ∀ p ∈ (discr K).natAbs.primeFactors, SplitsCompletely p k) :
    K.LinearDisjoint k := by
  suffices c : IsCoprime (discr k) (discr K) by
    have one : ∀ E : Fld, E ≤ k → E ≤ K → E = ⊥ := fun E a b => IntermediateField.finrank_eq_one_iff.1 <| by
      let _ := ArtinGalois.alg a; let _ := ArtinGalois.alg b
      have : NumberField E := { to_finiteDimensional := FiniteDimensional.left ℚ E k }
      refine le_antisymm (not_lt.1 fun l => ?_) Module.finrank_pos
      have := abs_discr_gt_two (K := E) l
      rw [Int.isUnit_iff_abs_eq.1 (c.isUnit_of_dvd' (discr_dvd_discr E k) (discr_dvd_discr E K))] at this; omega
    exact (@IntermediateField.LinearDisjoint.of_inf_eq_bot _ _ _ _ _ k K ‹_› _ _ (one _ inf_le_left inf_le_right)).symm
  refine Int.isCoprime_iff_nat_coprime.2 (Nat.coprime_of_dvd fun p hp a b => ?_)
  refine (not_dvd_discr_iff_forall_mem k (𝓞 k) (Nat.prime_iff_prime_int.1 hp)).2 (fun P pr m => ?_) (Int.natCast_dvd.2 a)
  exact Ideal.ramificationIdx_eq_one_iff.1 (h p (by simp [hp, b, discr_ne_zero]) ⟨P, pr, fun e => by simp [e, hp.ne_zero] at m⟩ (by simpa using m)).1

theorem exists_equiv {E : Type} [Field E] [Algebra F E] {K k : IntermediateField F E} [FiniteDimensional F K] (d : K.LinearDisjoint k) :
    ∃ e : TensorProduct F K k ≃ₐ[F] ↥(K ⊔ k), ∀ a b, e (a ⊗ₜ b) = IntermediateField.inclusion le_sup_left a * IntermediateField.inclusion le_sup_right b :=
  ⟨(IntermediateField.linearDisjoint_iff'.1 d).mulMap.trans (Subalgebra.equivOfEq _ _ (K.sup_toSubalgebra_of_left k).symm), fun _ _ => rfl⟩

theorem compositum {K k M : Type} [Field K] [Field k] [Field M] [NumberField K] [NumberField k] [NumberField M] [Algebra K M] [Algebra k M]
    [IsAbelianGalois ℚ k] (e : TensorProduct ℚ K k ≃+* M) (he : ∀ a b, e (a ⊗ₜ b) = algebraMap K M a * algebraMap k M b) (t : ArtinGalois.BaseChangeIntermediate.Towers) :
    SolubleTowers.IsTower K M ∧ ∀ (N : Type) [Field N] (f : K →+* N) (g : k →+* N), ∃! h : M →+* N, h.comp (algebraMap K M) = f ∧ h.comp (algebraMap k M) = g := by
  have ext : ∀ {N : Type} [Field N] (f g : M →+* N), (∀ a, f (algebraMap K M a) = g (algebraMap K M a)) →
      (∀ a, f (algebraMap k M a) = g (algebraMap k M a)) → ∀ z, f z = g z := fun f g a b => e.surjective.forall.2 fun z =>
    z.inductionOn (by simp [he, a, b]) (by simp +contextual)
  refine ⟨?_, fun N _ f g => ?_⟩
  · let q : TensorProduct ℚ K k ≃ₐ[K] M := .ofRingEquiv (f := e) (by simp [he])
    let ρ : (M ≃ₐ[K] M) →* k ≃ₐ[ℚ] k := (AlgEquiv.restrictNormalHom k).comp (.mk' (fun s => s.restrictScalars ℚ) fun _ _ => rfl)
    have hρ : ∀ s a, algebraMap k M (ρ s a) = s (algebraMap k M a) := fun s => (s.restrictScalars ℚ).restrictNormal_commutes k
    have inj : Function.Injective ρ := fun s t h => AlgEquiv.ext (ext (s : M →+* M) t (by simp) (by simp [← hρ, h]))
    have : IsGalois K M := .of_card_aut_eq_finrank _ _ <| by
      rw [← q.toLinearEquiv.finrank_eq, Module.finrank_baseChange, ← IsGalois.card_aut_eq_finrank]
      refine Nat.card_eq_of_bijective ρ ⟨inj, fun s => ⟨q.autCongr (Algebra.TensorProduct.congr .refl s), AlgEquiv.ext fun a => (algebraMap k M).injective ?_⟩⟩
      rw [hρ]; simp [show ∀ a, algebraMap k M a = q (1 ⊗ₜ a) by simp [q, he]]
    exact (t K M M).2 (open IsMulCommutative in solvable_of_solvable_injective inj)
  · have := f.charZero_iff f.injective |>.1 inferInstance
    have h := fun a b => congrArg (Algebra.TensorProduct.productMap f.toRatAlgHom g.toRatAlgHom) (e.symm_apply_eq.2 (he a b).symm)
    exact existsUnique_of_exists_of_unique ⟨(Algebra.TensorProduct.productMap f.toRatAlgHom g.toRatAlgHom).toRingHom.comp e.symm.toRingHom,
      RingHom.ext fun a => by simpa using h a 1, RingHom.ext fun a => by simpa using h 1 a⟩
      fun u v a b => RingHom.ext (ext u v (RingHom.congr_fun (a.1.trans b.1.symm)) (RingHom.congr_fun (a.2.trans b.2.symm)))

variable (B : ArtinGalois.BaseChangeIntermediate.Base)
include B

theorem auto_ind {K k M : Type} [Field K] [Field k] [Field M] [NumberField K] [NumberField k] [NumberField M] [Algebra K M] [Algebra k M]
    (t : SolubleTowers.IsTower K M) (t' : SolubleTowers.IsTower ℚ k) (h : ∀ f : RamanujanSelberg.Form M, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum k, WeakInd f S) {σ : RamanujanSelberg.Form K} (s : Sph σ.φ)
    (ok : ArtinGalois.E.HasTowerBaseChanges σ) : Auto (ind ℚ (res M (cuspFormDatum σ))) := by
  obtain ⟨o, c, o1⟩ := (B.tw K).2.2
  obtain ⟨S, hS, e, -⟩ := ok σ ⟨s, o, c.1, c.2.1, by simp [ae, ae.1 o1]⟩ M t
  obtain ⟨A, hA, e'⟩ := ((B.solC ℚ k (.inr (ArtinGaloisProofs.StrongArtinGaloisFamilies.admissible_of_tr ℚ))).1 t').2 _ (ArtinGaloisProofs.SolvableBaseChangeClauses.sum_auto (fun i => ind k (cuspFormDatum (S.f i))) fun i =>
    (h _ (hS.2 i)).imp fun T w => have u := (B.dict k M).2.2.1 _ _ w; ⟨u, ae.2 (ae.1 (((B.dict k M).1 _ _ (hS.2 i) u).1 w)).symm⟩)
  rw [← ArtinGaloisProofs.SolvableBaseChangeClauses.ind_sum, ArtinGaloisProofs.e_chars.ind_ind] at e'
  refine ⟨A, hA, ?_⟩
  rw [ae, ← ae.1 (ArtinGaloisProofs.SolvableBaseChangeClauses.ae_ind (F := ℚ) e), ← ae.1 e', datum_isobaricSum_eq_sum hS.1]; congr 2; ext; simp

theorem exists_field (a01 : ArtinGalois.FieldTowers.A01') {L K : Fld} [NumberField K] (h : ArtinGalois.FieldTowers.InducibilityHypothesisPrimeRank L K) {σ : RamanujanSelberg.Form K} (s : Sph σ.φ) (ok : ArtinGalois.E.HasTowerBaseChanges σ) (P : Finset ℕ) :
    ∃ (k : Fld) (_ : NumberField k), IsAbelianGalois ℚ k ∧ (∀ p ∈ P, p.Prime → SplitsCompletely p k) ∧ Auto (ind ℚ (cuspFormDatum σ) * ind ℚ (1 : Dat k)) := by
  obtain ⟨c, k, _, _, _, _, S, bf, _, ab, sp, H⟩ := h (P ∪ (discr K).natAbs.primeFactors)
  have : IsMulCommutative (k ≃ₐ[ℚ] k) := ⟨⟨ab⟩⟩
  have : IsAbelianGalois ℚ k := {}
  refine ⟨k, ‹_›, this, fun p m => sp p (Finset.mem_union_left _ m), ?_⟩
  obtain ⟨e, he⟩ := exists_equiv (disjoint K k fun p m => sp p (Finset.mem_union_right _ m) (Nat.prime_of_mem_primeFactors m))
  let _ := ArtinGalois.alg (le_sup_left : K ≤ K ⊔ k); let _ := ArtinGalois.alg S.le2; let _ := ArtinGalois.alg S.le1; let _ := ArtinGalois.alg (S.le1.trans S.le2)
  obtain ⟨t, u⟩ := compositum (K := K) (k := k) (M := ↥(K ⊔ k)) e.toRingEquiv he B.towers
  obtain ⟨A, hA, eA⟩ := auto_ind B t ((B.towers ℚ c k).1 (open IsMulCommutative in CommGroup.isNilpotent)) (a01 c k _ _ S bf H) s ok
  have m := (B.mackey ℚ K k).2 ⟨1, fun _ => K ⊔ k, fun _ => ‹_›, fun _ => ArtinGalois.alg le_sup_left, fun _ => ArtinGalois.alg S.le2, by simp, fun N _ f g _ =>
    let ⟨h, a, b⟩ := u N f g; ⟨⟨0, h⟩, a, fun q k => Sigma.ext (Subsingleton.elim ..) (heq_of_eq (b q.2 k))⟩⟩ (cuspFormDatum σ)
  replace m : EqAtAlmostAllPlaces (res k (ind ℚ (cuspFormDatum σ))) (ind k (res ↥(K ⊔ k) (cuspFormDatum σ))) := ae.2 ((ae.1 m).trans (congrArg _ (Fin.sum_univ_one _)))
  refine ⟨A, hA, ?_⟩
  rw [ae, ← ae.1 eA, ← ArtinGaloisProofs.e_chars.ind_ind (K := k) (res _ _), ← ae.1 (ArtinGaloisProofs.SolvableBaseChangeClauses.ae_ind (F := ℚ) m), ← one_mul (res k _), mul_comm, ← ae]
  exact .of_forall fun v m l => ((B.adj ℚ k).2.2.2.1 _ _ v m l).symm

variable (M : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (O : ArtinGalois.E.Ops) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (L : LocalCorrespondence.IsLocalLanglandsData a ε r) {f g : RamanujanSelberg.Form F} {φ ψ η : Fam F}
include M O L

theorem dat_eq {b} (h : HasDat φ b) : dat (tr φ) = germ b := ae.1 <| h.mono fun v h m => h _ m <| by
  have ex : ∀ x : LocalCorrespondence.LF, ∃ Φ : x.W, deg Φ = -1 := fun x => (M.llc.2.1.1 x).2.2
  rw [ArtinGaloisProofs.CyclicStepCharacters.deg_pow, Classical.epsilon_spec (ex _), mul_neg_one]

theorem dat_tr (h : OfForm r f φ) : dat (tr φ) = germ (cuspFormDatum f) := dat_eq B M O L (dat_form L M.comp O.1 h)

theorem exists_fam (s : Sph f.φ) : ∃ φ, OfForm r f φ :=
  (M.comp a ε r L F (single f) fun _ => s).1.imp fun φ => ((O.1 a ε r L F F).2.2.2.2.2 f φ).1

theorem tr_eq (h : OfForm r f φ) (k : OfForm r g ψ) (s : Sph g.φ) : ArtinGalois.Pair.Near f g ↔ tr φ = tr ψ :=
  ⟨fun n => funext (trace_eq_of_family_iso₂ (family_iso_of_same_form L M.comp O.1 k ((B.nearPar a ε r L F f φ h).1 g s n))), fun e => ae.2 (by rw [← dat_tr B M O L h, e, dat_tr B M O L k])⟩

theorem weilTrace_tensor (h : IsTensorFamily₃ φ ψ η) : tr η = tr φ * tr ψ := funext fun v => (ArtinGalois.FamilyRanksAndTraces.nRanks_holds M.llc).2.2.2.1 _ _ _ _ _ _ _ (h.1 v)

theorem tr_sum {S} (h : OfSum r S φ) (u : ∀ i, S.x i = 0) : ∃ θ : _ → Fam F, (∀ i, OfForm r (S.f i) (θ i)) ∧ ∑ i, tr (θ i) = tr φ :=
  h.imp fun θ h => ⟨h.1, by ext v w; simp [tr, ((ArtinGalois.FamilyRanksAndTraces.nRanks_holds M.llc).2.2.1 _ _ _ _ _ _ _ (h.2.1 v)).2, u, LocalCorrespondence.LF.nrm]⟩

theorem twist (h : OfForm r f φ) (k : OfForm r g ψ) (s : Sph f.φ) (c : ArtinGalois.InducedDatumApproximation.FinChar g) : ∃ f η, Sph f.φ ∧ OfForm r f η ∧ tr η = tr φ * tr ψ := by
  obtain ⟨u, s, -, e⟩ := (B.tw F).1 f g s c.2.1 c.1
  obtain ⟨η, t⟩ := ((O.1 a ε r L F F).1 φ ψ).1
  exact ⟨u, η, s, (M.compTw a ε r L F f u φ η h s).2 g ψ c.1 k t e, weilTrace_tensor B M O L t⟩

theorem tr_one (h : OfForm r f φ) (e : dat (tr φ) = 1) : tr φ = 1 := by
  obtain ⟨o, c, o1⟩ := (B.tw F).2.2
  obtain ⟨ψ, k⟩ := exists_fam B M O L c.2.1
  rw [ae, map_one] at o1
  obtain ⟨u, η, s, l, t⟩ := twist B M O L k k c.2.1 c
  rw [(tr_eq B M O L l k c.2.1).1 (ae.2 (by rw [← dat_tr B M O L l, t, map_mul, dat_tr B M O L k, o1, one_mul]))] at t
  rw [(tr_eq B M O L h k c.2.1).1 (ae.2 (by rw [← dat_tr B M O L h, e, o1]))]
  ext v w
  exact (mul_eq_left₀ ((trace_det (k.1.symm.trans c.1) _).trans_ne (((Group.isUnit w).map (ψ.fin v).ρ).map Matrix.detMonoidHom).ne_zero)).1 (congrFun₂ t v w).symm

theorem minkowski {f : RamanujanSelberg.Form ℚ} {φ} (h : OfForm r f φ) (c : ArtinGalois.InducedDatumApproximation.FinChar f) (u : ∀ v, IsUnramifiedTraceAt (tr φ) v) : tr φ = 1 := by
  obtain ⟨m, m0, e⟩ := c.2.2
  obtain ⟨g, ψ, -, k, t⟩ : IsSphericalFormTrace r (tr φ ^ m) := Nat.le_induction (P := fun m _ => IsSphericalFormTrace r (tr φ ^ m)) ⟨f, φ, c.2.1, h, (pow_one _).symm⟩
    (fun n _ ⟨g, ψ, s, k, e⟩ => by rw [pow_succ, ← e]; exact twist B M O L k h s c) m m0
  rw [tr_one B M O L k (by rw [t, map_pow, dat_tr B M O L h, ← map_pow, ae.1 e, map_one])] at t
  exact eq_one_of_ur L.1 f (fun v w g => ((M.compOne a ε r L ℚ f φ c.1 h).1 v w g).trans
    (congrArg (· * _) (trace_det (h.1.symm.trans c.1) _).symm)) m0 t.symm u

theorem split {k : Fld} [NumberField k] {f : RamanujanSelberg.Form ℚ} {φ} (h : OfForm r f φ) (c : ArtinGalois.InducedDatumApproximation.FinChar f) (e : EqAtAlmostAllPlaces (res k (cuspFormDatum f)) 1) {v : RamanujanSelberg.Pl ℚ} {p : ℕ}
    (m : (p : 𝓞 ℚ) ∈ v.asIdeal) (sp : SplitsCompletely p k) : tr φ v = 1 := by
  obtain ⟨g, x⟩ := M.norm ℚ k f c.1 c.2.1
  obtain ⟨ψ, θ, h', rs, l⟩ := exists_restricted_families_ofForm L O.1 x
  have one := tr_one B M O L l (by rw [dat_eq B M O L (((O.2.1 a ε r L ℚ k).2.1 _ _ rs).2.2.2 _ (dat_form L M.comp O.1 h')), ae.1 e, map_one])
  obtain ⟨u, rfl⟩ : ∃ u : RamanujanSelberg.Pl k, u.under (𝓞 ℚ) = v := by
    obtain ⟨Q, _, o⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 k) v.asIdeal
    exact ⟨⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩, IsDedekindDomain.HeightOneSpectrum.ext o.over.symm⟩
  obtain ⟨e1, f1⟩ := sp u (by rw [← map_natCast (algebraMap (𝓞 ℚ) (𝓞 k))]; exact m)
  rw [Ideal.ramificationIdx_tower (u.asIdeal.under (𝓞 ℚ)) u.asIdeal, mul_eq_one] at e1
  rw [Ideal.inertiaDeg_tower (u.asIdeal.under (𝓞 ℚ)) u.asIdeal, mul_eq_one] at f1
  obtain ⟨⟨e, o⟩, d⟩ := ArtinGalois.AbelianUnramifiedComparison.nDeg_holds M.llc ℚ k u
  rw [(tr_eq B M O L h h' c.2.1).1 (ae.2 rfl)]
  obtain ⟨n, U, _, _, _, _, _⟩ := θ
  obtain ⟨(rfl : ψ.n = n), rs⟩ := rs
  exact tr_of_res (U := U u) ((d e o).1.trans (mul_eq_one.2 ⟨e1.2, f1.2⟩)) (by apply rs.1; exact o) (congrFun one u)

theorem indep (A A' : Multiset (Tr ℚ)) (h : ∀ c ∈ A + A', IsSphericalFormTrace r c) (e : dat A.sum = dat A'.sum) : A = A' := by
  classical
  letI : DecidableEq (Tr ℚ) := Classical.decEq _
  let q := (A + A').toFinset.equivFin.symm
  choose f φ s k t using fun i => h (q i) (Multiset.mem_toFinset.1 (q i).2)
  have sum : ∀ C ≤ A + A', dat C.sum = germ (∑ i, C.count (q i).1 • cuspFormDatum (f i)) := fun C l => by
    rw [Finset.sum_multiset_count_of_subset C _ (Multiset.toFinset_subset.2 (Multiset.subset_of_le l)), ← Finset.sum_coe_sort, ← q.sum_comp]
    simp only [map_sum, map_nsmul, ← dat_tr B M O L (k _), t]
  rw [sum A le_self_add, sum A' le_add_self, ← ae] at e
  have := B.smo ℚ _ f (fun i => A.count (q i).1 - A'.count (q i).1) s (e.mono fun v h m l => by simpa [sub_mul, sub_eq_zero] using h m l)
  ext c
  by_cases m : c ∈ (A + A').toFinset
  · simp only [fun i j => tr_eq B M O L (k i) (k j) (s j), t, Subtype.val_inj, q.apply_eq_iff_eq, Finset.sum_filter] at this
    simpa [sub_eq_zero] using this (q.symm ⟨c, m⟩)
  · simp at m; simp [m]

theorem exists_one {n} {α : Fin n → RamanujanSelberg.Form ℚ} {χ : Fin n → Fam ℚ} (h : ∀ i, OfForm r (α i) (χ i))
    (c : ∀ i, ArtinGalois.InducedDatumApproximation.FinChar (α i) ∧ EqAtAlmostAllPlaces (res F (cuspFormDatum (α i))) 1) (j : Fin n) (e : dat (∑ i, tr (χ i)) = germ (ind ℚ (1 : Dat F))) : ∃ i, tr (χ i) = 1 := by
  have mem := Multiset.mem_map_of_mem (fun i => tr (χ i)) (Finset.mem_univ_val j)
  rw [indep B M O L (Finset.univ.val.map fun i => tr (χ i)) (Finset.univ.val.map fun i => tr (χ i) * tr (χ j))] at mem
  · obtain ⟨i, -, e⟩ := Multiset.mem_map.1 mem
    obtain ⟨m, m0, p⟩ := (c j).1.2.2
    rw [ae, map_pow, map_one, ← dat_tr B M O L (h j)] at p
    exact ⟨i, tr_one B M O L (h i) ((IsUnit.of_pow_eq_one p m0.ne').mul_eq_right.1 (by rw [← map_mul, e]))⟩
  · simp only [Multiset.mem_add, Multiset.mem_map]
    rintro _ (⟨i, -, rfl⟩ | ⟨i, -, rfl⟩)
    exacts [⟨_, _, (c i).1.2.1, h i, rfl⟩, twist B M O L (h i) (h j) (c i).1.2.1 (c j).1]
  rw [Finset.sum_map_val, Finset.sum_map_val, ← Finset.sum_mul, map_mul, e, dat_tr B M O L (h j), ← map_mul]
  refine (ae.1 (ArtinGaloisProofs.SolvableBaseChangeClauses.ae_ind (F := ℚ) (c j).2)).symm.trans (ae.1 (.of_forall fun v m l => ?_))
  rw [← one_mul (res F _)]; exact (B.adj ℚ F).2.2.2.1 _ _ v m l

omit B M O L in
theorem IsSphericalFormTrace.good {c} (h : IsSphericalFormTrace r c) : Good c := by obtain ⟨f, φ, -, h, rfl⟩ := h; exact good_tr φ.fin (f.pos.trans_eq h.1) φ.unr

theorem main (a123 : ArtinGalois.E.UnramifiedParameterMatch) (a01 : ArtinGalois.FieldTowers.A01') : ArtinGalois.E.SingleFormBaseChange := fun L₀ K _ _ _ _ hyp σ s ok => by
  classical
  obtain ⟨φ, hφ⟩ := exists_fam B M O L s
  obtain ⟨φ₀, i₀⟩ := (O.1 a ε r L ℚ K).2.1 φ
  have d₀ := ((O.2.1 a ε r L ℚ K).1 _ _ i₀).2.2.2 _ (dat_form L M.comp O.1 hφ)
  obtain ⟨U, hU, eU⟩ := core (D := dat) (C := IsSphericalFormTrace r) (t := tr φ₀) (fun _ => IsSphericalFormTrace.good) (indep B M O L) φ₀.unr (fun v h => tr_unr (not_not.1 h)) fun P fin => by
    choose ℓ pr mem using fun v : RamanujanSelberg.Pl ℚ => show ∃ p : ℕ, p.Prime ∧ (p : 𝓞 ℚ) ∈ v.asIdeal from
      ⟨_, CharP.prime_ringChar (𝓞 ℚ ⧸ v.asIdeal), Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_natCast]; exact ringChar.Nat.cast_ringChar)⟩
    obtain ⟨k, _, ab, sp, A, hA, eA⟩ := exists_field B a01 hyp s ok (fin.toFinset.image ℓ)
    have R := ArtinGalois.FamilyRanksAndTraces.nRanks_holds M.llc
    obtain ⟨o, α, o1, -, eo, ch, inj, -, ex⟩ := ArtinGaloisProofs.CyclicStepCharacters.step M B O
      (ArtinGalois.ArtinFamilyInduction.artinInductionReduction_holds M.llc (ArtinGalois.InducedFamilyCharacter.nIndTr_holds M.llc) R (ArtinGalois.EL.weilRepFirstReduction_holds M.llc)) R ℚ k ab
    obtain ⟨c, θ, hc, iθ, sθ⟩ := ex a ε r L
    obtain ⟨η, ten⟩ := ((O.1 a ε r L ℚ k).1 φ₀ θ).1
    obtain ⟨⟨X, sX⟩, cX⟩ := M.comp a ε r L ℚ A hA.2
    have keep := O.2.1 a ε r L ℚ k
    have dθ := (keep.1 _ _ iθ).2.2.2 _ (dat_form L M.comp O.1 hc)
    have dX := (cX X sX).2.1
    have dη := (keep.2.2.1 _ _ _ ten).2.2 _ _ d₀ dθ
    have e : EqAtAlmostAllPlaces (isobaricSumDatum A) (ind ℚ (cuspFormDatum σ) * ind ℚ (cuspFormDatum o)) := by rw [ae, ← ae.1 eA, map_mul, map_mul, ae.1 (ArtinGaloisProofs.SolvableBaseChangeClauses.ae_ind (F := ℚ) eo)]
    have loc := a123 a ε r L K k σ A φ φ₀ θ η X o c hφ i₀ o1 eo hc iθ ten hA sX ((keep.2.2.2.2.2 _ _ _ _ dX dη).2 ⟨ArtinGaloisProofs.e_e51.n_eq_of_dat M _ _ _ _ dX dη e, e⟩)
    obtain ⟨u, hu, su⟩ := tr_sum B M O L sX hA.1
    obtain ⟨χ, hχ, sχ⟩ := tr_sum B M O L sθ fun _ => rfl
    obtain ⟨j, one⟩ : ∃ j, tr (χ j) = 1 := exists_one B M O L hχ ch ⟨0, Module.finrank_pos⟩
      (by rw [sχ, dat_eq B M O L dθ, ae.1 (ArtinGaloisProofs.SolvableBaseChangeClauses.ae_ind (F := ℚ) eo)])
    refine ⟨Finset.univ.val.map fun i => tr (u i), Finset.univ.val.map fun i => tr (χ i),
      Multiset.forall_mem_map_iff.2 fun i _ => ⟨_, _, hA.2 i, hu i, rfl⟩,
      Multiset.forall_mem_map_iff.2 fun i _ => ⟨⟨_, _, (ch i).1.2.1, hχ i, rfl⟩, fun _ ⟨_, _, s, h, e⟩ => e ▸ twist B M O L h (hχ i) s (ch i).1,
        minkowski B M O L (hχ i) (ch i).1, fun v m => split B M O L (hχ i) (ch i).1 (ch i).2 (mem v) (sp _ (Finset.mem_image_of_mem _ (fin.mem_toFinset.2 m)) (pr v))⟩,
      Multiset.mem_map.2 ⟨j, Finset.mem_univ j, one⟩, Finset.univ.nodup.map fun i j e => inj i j ((tr_eq B M O L (hχ i) (hχ j) (ch j).1.2.1).2 e), ?_, fun v h => ?_⟩ <;>
      rw [Finset.sum_map_val, Finset.sum_map_val, su, sχ, ← weilTrace_tensor B M O L ten]
    · rw [dat_eq B M O L dX, dat_eq B M O L dη, ae.1 e]
    · exact loc v (not_not.1 h)
  choose f ψ sf k t using fun i : Fin U.toList.length => hU U.toList[i.1] (Multiset.mem_toList.1 (List.getElem_mem _))
  refine ⟨⟨_, f, fun _ => 0⟩, ((B.dict ℚ K).1 σ _ s ⟨fun _ => rfl, sf⟩).2 ?_⟩
  rw [ae, datum_isobaricSum_eq_sum fun _ => rfl, ← dat_eq B M O L d₀, map_sum]
  simp only [← dat_tr B M O L (k _), t]
  rw [← map_sum, Fin.sum_univ_getElem, Multiset.sum_toList]
  exact ae.1 (φ₀.unr.mono fun v h _ _ => congrFun (eU v (not_not.2 h)) _)

end WeilTraceSum

theorem singleFormBaseChangeReduction_holds : ArtinGalois.LocalConstantInductionReductions.SingleFormBaseChangeReduction := fun _ M B O => let ⟨_, _, _, L⟩ := M.llc.2.2.1; WeilTraceSum.main B M O L

end ArtinSoluble.X.Fr
