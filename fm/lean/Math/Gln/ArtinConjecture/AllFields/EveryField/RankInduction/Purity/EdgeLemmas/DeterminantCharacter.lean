import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.Numbering
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Determinant.SolutionDeterminant
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Determinant.IdeleCompletion
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas.DeterminantCharacter
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function Polynomial
open scoped ArtinAllFields.EF.RankInduction₂.Fr
open Pat (OO ultraLimitHom StageIndex₂)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {W A B R : Type} [CommRing W] [IsScal p W] [CommRing A] [CommRing B] [CommRing R]

theorem res_map [Nontrivial R] (f : B →+* R) {Q : B[X]} (m : Q.Monic) (P) : f (Q.resultant P) = (Q.map f).resultant (P.map f) := by
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le (natDegree_map_le (p := P) (f := f))
  rw [← resultant_map_map, e, resultant_add_right_deg _ _ _ _ _ le_rfl]; simp [m.leadingCoeff, m.natDegree_map]

theorem det_map (f : B →+* R) (M : Mat n B) (P : B[X]) : f (aeval M P).det = (aeval (M.map f) (P.map f)).det := by
  rw [f.map_det, map_aeval_eq_aeval_map (φ := f) (by ext; simp [Matrix.algebraMap_matrix_apply, apply_ite f])]; rfl

theorem res_charpoly (P : B[X]) : ∀ M : Mat n B, M.charpoly.resultant P = (aeval M P).det := by
  refine induction_of_Splits_of_injective_of_surjective P (fun {B} _ P => ∀ M : Mat n B, M.charpoly.resultant P = (aeval M P).det) ?_ ?_ ?_
  · intro K _ P s M
    induction s using Submonoid.closure_induction with
    | one => simp
    | mul P Q _ _ a b =>
      by_cases z : P * Q = 0; · simp [z]
      rw [natDegree_mul (left_ne_zero_of_mul z) (right_ne_zero_of_mul z), resultant_mul_right _ _ _ _ le_rfl, a, b]; simp
    | mem _ m =>
      obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := m
      · simp [Algebra.algebraMap_eq_smul_one]
      rw [natDegree_X_add_C, resultant_X_add_C_right _ _ _ le_rfl, Matrix.eval_charpoly, M.charpoly_natDegree_eq_dim, ← Matrix.det_neg, neg_sub, map_neg,
        sub_neg_eq_add, map_add, aeval_X, aeval_C]; rfl
  · intro B R _ _ f inj P h M
    refine inj ((subsingleton_or_nontrivial R).elim (·.elim _ _) fun _ => ?_)
    rw [res_map f M.charpoly_monic, det_map, ← Matrix.charpoly_map, h]
  · intro B R _ _ f su P h M
    refine (subsingleton_or_nontrivial R).elim (·.elim _ _) fun _ => ?_
    obtain ⟨P, rfl⟩ := map_surjective f su P
    obtain ⟨M, rfl⟩ : ∃ N : Mat n _, N.map f = M := su.comp_left.comp_left M
    rw [Matrix.charpoly_map, ← res_map f M.charpoly_monic, h, det_map]

theorem resultant_rootPoly_eq_prod_eval [Nontrivial B] (x : Fin (n + 1) → B) (P : B[X]) : (NumberedRoots.rt x).resultant P = ∏ i, P.eval (x i - 1) := by
  rw [NumberedRoots.rt, resultant_prod_left _ _ _ _ (by simp only [leadingCoeff_X_sub_C]; simp) le_rfl]
  simp only [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ le_rfl]

def nm (P : RankInduction₂.Dat D.K n B) (v : Sh.Tame S) (s : Bool) : B := (P.Q ⟨v.1.1, v.2⟩).resultant (1 + bif s then RankInduction₂.poly (P.η ⟨v.1.1, v.2⟩) else X)

theorem monic_Q [Nontrivial B] (P : RankInduction₂.Dat D.K n B) (v) : (P.Q v).IsMonicOfDegree (n + 1) := NumberedRoots.monic_qOf _
theorem map_heckeData_norm [Nontrivial R] (f : B →+* R) (P : RankInduction₂.Dat D.K n B) (v : Sh.Tame S) (s) : f (nm P v s) = nm (P.map f) v s := by
  have := f.domain_nontrivial
  rw [nm, nm, res_map f (monic_Q _ _).monic, Summands₂.Q_map, Summands₂.η_map]; exact congrArg (fun q : R[X] => ((P.Q _).map f).resultant q) (by cases s <;> simp)

structure IsDet (P : RankInduction₂.Dat D.K n B) (χ : S.H →* B) : Prop where
  wild : ∀ (v : WildPrime D.K) (g : Dec v.1), χ (S.loc v.1.place g.1) = ∏ i, P.δ v g i
  tame : ∀ v s, χ (NumberedRoots.gen v s) = nm P v s

theorem IsDet.unique (dp : S.IsDeep) [IsNoetherianRing A] [Algebra A R] {P : RankInduction₂.Dat D.K n R} {χ ψ : S.H →* R} (a : IsDet P χ) (b : IsDet P ψ) (c : IsCont A χ) (d : IsCont A ψ) :
    ∀ h, χ h = ψ h :=
  NumberedRoots.mem_of_gens dp (χ.eqLocus ψ) (c.isClosed_eq d) (fun v g => (a.1 v g).trans (b.1 v g).symm) fun v s => (a.2 v s).trans (b.2 v s).symm

theorem cont_of_finite {T Λ : Type} [TopologicalSpace T] [CommRing Λ] [IsLocalRing Λ] [IsLocalRing A] [IsCNL B] [Algebra A B] [Module.Finite A B] [Algebra Λ R]
    (l : A →+* Λ) (_ : IsLocalHom l) (u : B →+* R) (e : ∀ a, u (algebraMap A B a) = algebraMap Λ R (l a)) {h : T → B} (c : IsCont B h) : IsCont Λ fun t => u (h t) := by
  obtain ⟨k, le⟩ : ∃ k : ℕ, maximalIdeal B ^ k ≤ (maximalIdeal A).map (algebraMap A B) := Ideal.exists_pow_le_of_le_radical_of_fg (by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨le, pr⟩ => (eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := A) P ?_)).ge
    rw [← (maximalIdeal.isMaximal A).eq_of_le Ideal.IsPrime.ne_top' (Ideal.le_comap_of_map_le le)]; infer_instance) (IsNoetherian.noetherian _)
  replace c : IsCont A h := isCont_iff_of_finite.2 fun m t => (isCont_self_iff.1 c (k * m) t).mono fun _ x => by
    rw [pow_mul] at x
    rw [Ideal.smul_top_eq_map, ringJacobson_eq_maximalIdeal, Ideal.map_pow]; exact Ideal.pow_right_mono le m x
  algebraize [l, (algebraMap Λ R).comp l]
  exact (c.map (AlgHom.toLinearMap (R := A) ⟨u, e⟩)).extend (IsCont.jacobson_le l)

theorem exists_cl [IsCNL B] (hp : (p : B) ∈ maximalIdeal B) (d : D.K.G →* Bˣ) (c : IsCont B fun g => (d g).1) (sm : ∀ g, (d g).1 - 1 ∈ maximalIdeal B)
    (un : ∀ g ∈ inertiaOff D.K.G S.set, d g = 1) : ∃ χ : S.LevelClassGroup →* B, ∀ g, χ (S.toCl g) = d g := by
  refine ⟨QuotientGroup.lift _ ((Units.coeHom B).comp d) fun g m => (IsHausdorff.eq_iff_smodEq (I := maximalIdeal B)).2 fun r => ?_, fun _ => rfl⟩
  let f := (Units.map (Ideal.Quotient.mk (maximalIdeal B ^ r)).toMonoidHom).comp d
  have k {g} : g ∈ f.ker ↔ (d g).1 - 1 ∈ maximalIdeal B ^ r := Units.ext_iff.trans Ideal.Quotient.eq
  simpa [SModEq.sub_mem] using k.1 (Subgroup.mem_sInf.1 m f.ker ⟨f.ker.isOpen_of_mem_nhds ((isCont_char_iff.1 c r).mono fun _ => k.2),
    Abelianization.commutator_subset_ker f, ⟨r, fun g => k.2 (by simpa using Iwasawa.pow_pow_sub_one_mem hp (sm g) r)⟩, fun w o g i => k.2 (by simp [un g ⟨w, o, i⟩])⟩)

theorem exists_global [IsCNL B] (hp : (p : B) ∈ maximalIdeal B) {P : Sol D.K n B} (h : IsSol S P) (m : ∀ a, P.co a ∈ maximalIdeal B)
    (tr : ∀ v g, (P.c v g).y ∈ tri n B (up v.1)) (dg : ∀ v g i, (P.c v g).y i i = P.δ v g i) : ∃ χ : S.H →* B, IsDet P.dat χ ∧ IsCont B χ ∧ ∀ a ∈ S.U, χ a = 1 := by
  have one {y : Mat n B} (m : ∀ i k, (y - 1) i k ∈ maximalIdeal B) : residue B (toMat P.t y).det = 1 := by
    have : y.map (residue B) = (1 : Mat n B).map (residue B) := Matrix.ext fun i k => Ideal.Quotient.eq.2 (m i k)
    rw [RingHom.map_det, RingHom.mapMatrix_apply, map_toMat, this]; simp
  have sm (g) : (P.mat g).det - 1 ∈ maximalIdeal B := Ideal.Quotient.eq.1 (one fun i k => m (.x g (.y i k)))
  let d : D.K.G →* B := ⟨⟨fun g => (P.mat g).det, by rw [Sol.mat, h.rep.one]; simp⟩, fun _ _ => by simp [Sol.mat, h.rep.mul, toMat_orderMul]⟩
  obtain ⟨χ, e⟩ := exists_cl (S := S) hp d.toHomUnits (IsCont.det (f := P.mat) fun i k => .mul (.const _)
    (((h.rep.cont (.y i k)).add (.const ((1 : Mat n B) i k))).congr fun _ => sub_add_cancel _ _)) sm
    fun g i => Units.ext (show (P.mat g).det = 1 by simp [Sol.mat, h.unr g i])
  have loc {v} (m : v ∈ S.primes) {g} (k : g ∈ Dec v) : χ (S.art (S.loc v.place g)) = (P.mat g).det := by rw [S.artin_loc (S.mem_primes.1 m) g k, e]; rfl
  refine ⟨χ.comp S.art.toMonoidHom, ⟨fun v g => (loc (v.2.mem S) g.2).trans ?_, fun v s => ?_⟩, LocusDeterminant.isCont hp _ fun a => ?_, fun a u => (congrArg χ u).trans χ.map_one⟩
  · have u : IsUnit (toMat P.t (P.j v).y).det := by rw [← residue_ne_zero_iff_isUnit, one fun i k => m (.j v (.y i k))]; exact one_ne_zero
    have := congrArg (fun x => (toMat P.t x.y).det) (h.frame v g)
    simp only [groupMul_y_eq_algebraMul, toMat_orderMul, Matrix.det_mul] at this
    rw [Sol.mat, u.mul_right_cancel (this.trans (mul_comm ..)), Matrix.det_eq_sign_charpoly_coeff, charpoly_tri _ (tr v g), ← Matrix.charpoly_diagonal,
      ← Matrix.det_eq_sign_charpoly_coeff, Matrix.det_diagonal]
    simp only [dg]; rfl
  · rw [nm, Summands₂.Q_dat, res_charpoly]
    cases s
    · exact (loc v.1.2 (frob_mem _)).trans (by simp)
    refine (loc v.1.2 (tau_mem v.2)).trans (congrArg Matrix.det ?_)
    rw [Sol.mat, h.chart ⟨v.1.1, v.2⟩, ← Ot.mat_of]
    simp only [orderPolyShift, map_add, map_sum, map_smul, Ot.of_opow, map_pow, map_sub]
    simp [RankInduction₂.poly, Algebra.smul_def, Sol.mat, Sol.dat]
  · obtain ⟨g, k⟩ := toCl_surjective _ _ (S.art a)
    exact (congrArg (· - 1 ∈ maximalIdeal B) ((congrArg χ k).symm.trans (e g))).mpr (sm g)

theorem isCNL_ser (O τ : Type) [CommRing O] [IsCNL O] [Finite τ] : IsCNL (Ser O τ) :=
  let ⟨e, _⟩ := Ser.exists_equiv (O := O) (σ := τ); isCNL_of_surjective_of_nontrivial e.symm.toRingHom e.symm.surjective
theorem p_ser (τ : Type) : (p : Ser W τ) ∈ maximalIdeal _ := Ser.mem_max_iff.2 (by rw [map_natCast]; exact IsScal.p_mem)

theorem enlarge {O σ τ ι : Type} [CommRing O] [IsCNL O] (j : Ser O τ →ₐ[O] Ser O σ) (x : ι → Ser O σ) (m : ∀ i, x i ∈ maximalIdeal _) :
    ∃ (c : Ser O (τ ⊕ ι) →ₐ[O] Ser O σ) (l : Ser O τ →ₐ[O] Ser O (τ ⊕ ι)) (r : Ser O ι →ₐ[O] Ser O (τ ⊕ ι)), c.comp l = j ∧ ∀ i, c (r (Ser.X O i)) = x i := by
  obtain ⟨c, hc⟩ := AnalyticLocalRing.ex (O := O) (Sum.elim (fun k => j (Ser.X O k)) x) (Sum.rec (fun k u => Ser.X_mem k (.of_map j _ u)) m)
  obtain ⟨l, hl⟩ := AnalyticLocalRing.ex (O := O) (fun k => Ser.X O (.inl k : τ ⊕ ι)) fun _ => Ser.X_mem _
  obtain ⟨r, hr⟩ := AnalyticLocalRing.ex (O := O) (fun k => Ser.X O (.inr k : τ ⊕ ι)) fun _ => Ser.X_mem _
  exact ⟨c, l, r, Ser.hom_ext _ _ (by simp [hc, hl]), by simp [hc, hr]⟩

theorem nm_sub_one_mem_maximalIdeal (v : Sh.Tame S) (s) : nm (uT W D.K n) v s - 1 ∈ maximalIdeal _ := by
  have q (v) : ((uT W D.K n).map (Ser.const W).toRingHom).Q v = NumberedRoots.rt (1 : Fin (n + 1) → W) := by simp [RankInduction₂.Dat.Q, NumberedRoots.rt, RankInduction₂.poly, uT, RankInduction₂.Dat.of, SerAux.const_X]
  have : (Ser.const W).toRingHom (nm (uT W D.K n) v s) = 1 := by
    rw [map_heckeData_norm, nm, q, resultant_rootPoly_eq_prod_eval]; cases s <;> simp [RankInduction₂.poly, uT, RankInduction₂.Dat.of, SerAux.const_X]
  rw [Ser.mem_max_iff, map_sub, map_one, show Ser.const W _ = _ from this, sub_self]; exact zero_mem _

theorem exists_univ (dp : S.IsDeep) {τ : Type} [Finite τ] (j : Ser W τ →ₐ[W] 𝕋 W D.K n) (δ : Fin (n + 1) → S.H →* Ser W τ) (sm : ∀ i a, ¬ IsUnit (δ i a - 1))
    (hδ : ∀ (v : WildPrime D.K) (g : Dec v.1) i, j (δ i (S.loc v.1.place g.1)) - (uT W D.K n).δ v g i ∈ rel₀ W n S)
    [Nontrivial R] (g : 𝕋 W D.K n →+* R) (ker : hecke (RankInduction₂.Cond.all W n {} S) ≤ RingHom.ker g) :
    ∃ (τ : Type) (_ : Finite τ) (c : Ser W τ →ₐ[W] 𝕋 W D.K n) (Ω : S.H →* Ser W τ), IsCont (Ser W τ) Ω ∧
      IsDet ((uT W D.K n).map g) ((g.comp c.toRingHom).toMonoidHom.comp Ω) ∧ ∀ a ∈ S.U, g (c (Ω a)) = 1 := by
  obtain ⟨τ, _, c, Ω, co, det⟩ : ∃ (τ : Type) (_ : Finite τ) (c : Ser W τ →ₐ[W] 𝕋 W D.K n) (Ω : S.H →* Ser W τ), IsCont (Ser W τ) Ω ∧
      ∀ {R : Type} [CommRing R] [Nontrivial R] (g : _ →+* R), rel₀ W n S ≤ RingHom.ker g → IsDet ((uT W D.K n).map g) ((g.comp c.toRingHom).toMonoidHom.comp Ω) := by
    obtain ⟨c, l, r, rfl, hr⟩ := enlarge j _ fun x : Sh.Tame S × Bool => nm_sub_one_mem_maximalIdeal x.1 x.2
    have := isCNL_ser W (τ ⊕ Sh.Tame S × Bool)
    obtain ⟨Ω, s, w, t⟩ := NumberedRoots.exists_chr dp (p_ser _) (∏ i, (l.toRingHom.toMonoidHom.comp (δ i)).toHomUnits)
      (LocusDeterminant.mem_small.1 (prod_mem fun i _ => LocusDeterminant.mem_small.2 fun a u => sm i a (.of_map l _ (by rwa [map_sub, map_one]))))
      (fun v s => r (Ser.X W (v, s))) fun _ _ u => Ser.X_mem _ (.of_map r _ u)
    refine ⟨_, inferInstance, c, (Units.coeHom _).comp Ω, LocusDeterminant.isCont (p_ser _) _ s, fun g k => ⟨fun v a => ?_, fun v s => by simp [t, hr, map_heckeData_norm g]⟩⟩
    have := w (S.loc v.1.place a.1)
    rw [NumberedRoots.wildProjection_loc] at this
    simp [this, ← fun i => (RingHom.sub_mem_ker_iff g).1 (k (hδ v a i))]
  obtain ⟨B, _, _, _, f, _, k⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Algebra W B) (_ : IsCNL B) (f : 𝒰 W D.K n →ₐ[W] B), IsLocalHom f ∧ RingHom.ker f = RankInduction₂.Cond.all W n {} S :=
    have ne : RankInduction₂.Cond.all W n {} S ≠ ⊤ := fun e => RingHom.ker_ne_top g (top_unique fun _ _ => ker (e.ge trivial))
    have := Ideal.Quotient.nontrivial_iff.2 ne
    have := FlaggedLoci.noeth (show sols W n S ≤ RankInduction₂.Cond.all W n {} S from le_sup_left) inferInstance
    ⟨_, _, _, Ser.isCompleteNoetherianLocal_series_quotient ne, Ideal.Quotient.mkₐ W _, FlaggedLoci.local_mk _, Ideal.mk_ker⟩
  have sol := (sols_le_ker f).1 (le_sup_left.trans k.ge)
  have loc := RankInduction₂.Rep.local_comp f (data W D.K n)
  have dat : (uT W D.K n).map (f.comp (data W D.K n)).toRingHom = ((uS W D.K n).map f).dat :=
    (congrArg (·.map f) map_data).trans (Sol.dat_map _ f.toRingHom).symm
  have rel := (rel₀_le_ker (S := S) (f.comp (data W D.K n))).2
    ((congrArg (fun P : RankInduction₂.Dat D.K n B => (∀ v i, RankInduction₂.IsChar fun g => P.δ v g i) ∧ ∀ v : TamePrime D.K, v.1 ∉ S.primes → ∀ i, P.η v i = 0) dat).mpr
      ⟨sol.chr, fun v m => congrFun (sol.η_zero v m)⟩)
  have eqn {r} (h : RankInduction₂.Cond.Eqn W {} (uS W D.K n).toLoc r) : r ∈ RingHom.ker f := k.ge (Ideal.mem_sup_right h.mem)
  obtain ⟨χ, a, b, u⟩ := exists_global (fun u => p_ser (W := W) _ (.of_map f _ (by rwa [map_natCast]))) sol
    (fun a u => RankInduction₂.Rep.universalSolution_coord_mem_maximalIdeal a (.of_map f _ (by rwa [RankInduction₂.Rep.sol_co_map] at u))) (fun v g i k o => eqn (.tri v g i k o))
    fun v g i => (RingHom.sub_mem_ker_iff f).1 (eqn (.chr v g i))
  rw [← dat] at a
  have : IsLocalHom ((f.comp (data W D.K n)).comp c).toRingHom := ⟨fun x u => .of_map c x (loc.1 _ u)⟩
  refine ⟨τ, ‹_›, c, Ω, co, det g fun r m => ker (k.le (rel m)), fun h m => ?_⟩
  have := ((det _ rel).unique dp a (co.localHom ((f.comp (data W D.K n)).comp c).toRingHom) b h).trans (u h m)
  rw [← g.map_one, ← RingHom.sub_mem_ker_iff]
  exact ker (k.le (by simpa [sub_eq_zero] using this))

theorem global_of_finite (dp : S.IsDeep) {σ τ ι : Type} [Finite τ] [Finite ι] (g : Ser W σ →+* R) (c : Ser W τ →ₐ[W] Ser W σ) (j : Ser W ι →ₐ[W] Ser W σ)
    [IsLocalRing A] [IsCNL B] [Algebra A B] [Module.Finite A B] (e : A →+* Ser W ι) (_ : IsLocalHom e) (f : B →+* R) (ov : ∀ a, f (algebraMap A B a) = g (j (e a)))
    {Ω : S.H →* Ser W τ} {χ : S.H →* B} (co : IsCont (Ser W τ) Ω) (sm : ∀ a, χ a - 1 ∈ maximalIdeal B) {P : RankInduction₂.Dat D.K n R}
    (a : IsDet P ((g.comp c.toRingHom).toMonoidHom.comp Ω)) (b : IsDet P (f.toMonoidHom.comp χ)) : ∀ h, f (χ h) = g (c (Ω h)) := by
  obtain ⟨u, l, r, rfl, hr⟩ := enlarge c (fun i => j (Ser.X W i)) fun k u => Ser.X_mem k (.of_map j _ u)
  obtain rfl := Ser.hom_ext (u.comp r) j hr
  have := isCNL_ser W (τ ⊕ ι)
  have := isCNL_ser W τ
  let _ := (g.comp u.toRingHom).toAlgebra
  have hp : (p : B) ∈ maximalIdeal B := by
    rw [← map_natCast (algebraMap A B)]
    exact (eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := A) (maximalIdeal B))).ge fun u => p_ser (W := W) ι (map_natCast e p ▸ u.map e)
  exact b.unique (A := Ser W (τ ⊕ ι)) dp a (cont_of_finite (r.toRingHom.comp e) ⟨fun x u => .of_map e x (.of_map r _ u)⟩ f ov (LocusDeterminant.isCont hp χ sm))
    (cont_of_finite l.toRingHom ⟨fun x u => .of_map l x u⟩ (g.comp (u.comp l).toRingHom) (fun _ => rfl) co)

theorem frame_disc (𝔣 : RankInduction₂.Frame W n S) : ∃ (j : Ser (OO W) (Fin 𝔣.r) →ₐ[OO W] 𝕋 (OO W) D.K n) (e : 𝔣.Λ →+* Ser (OO W) (Fin 𝔣.r)),
    IsLocalHom e ∧ ∀ a, j (e a) = 𝔣.ι (RankInduction₂.Fr.const _ a) :=
  let ⟨e, h⟩ := RankInduction₂.Fr.frame_equiv 𝔣
  ⟨_, e.toRingHom.comp (RankInduction₂.Fr.const _), ⟨fun x u => (RankInduction₂.Fr.local_const _).1 x ((NumberedRoots.local_equiv e).1 _ u)⟩, fun _ => (h _).symm⟩

theorem det_split {C : Cut n} {P : RankInduction₂.Dat D.K n B} {P₁ P₂} {g : B →+* R} (eq : ∀ r, C.Eqn P P₁ P₂ r → r ∈ RingHom.ker g) {L : Type} [Field L] (k : R →+* L) [IsLocalHom k]
    {y : Sh.Datum (n + 1) A S} (nb : y.Numbered) {f : A →+* R} (disc : IsUnit (f y.disc))
    (δ : ∀ (v : WildPrime D.K) (a : Dec v.1) i, f (y.δ i (S.loc v.1.place a.1)) = g (P.δ v a i)) (η : ∀ v i, f (y.η v i) = g (P.η ⟨v.1.1, v.2⟩ i))
    (s : ∀ v i, f (y.s v i) = g (NumberedRoots.sP n (P.Q ⟨v.1.1, v.2⟩) i))
    (sp : ∀ v : Sh.Tame S, ((P₁.Q ⟨v.1.1, v.2⟩).map g).map k = NumberedRoots.rt fun i : Fin (C.k + 1) => k (f (y.δ (sh C.c i) v.φ)))
    {χ : S.H →* R} (hχ : ∀ a, χ a = ∏ i : Fin (C.k' + 1), f (y.δ (sh C.c' i) a)) : IsDet (P₂.map g) χ := by
  have := k.domain_nontrivial
  have := g.domain_nontrivial
  refine ⟨fun v a => (hχ _).trans (Finset.prod_congr rfl fun i _ => (δ v a _).trans ((RingHom.sub_mem_ker_iff g).1 (eq _ (.δ' v a i)))), fun v t => ?_⟩
  specialize η v; specialize s v; specialize sp v
  rw [hχ, nm, Summands₂.Q_map, Summands₂.η_map]
  generalize (⟨v.1.1, v.2⟩ : TamePrime D.K) = u at η s sp
  obtain ⟨x, hx⟩ : ∃ x : Fin (n + 1) → R, ∀ i, f (y.δ i v.φ) = x i := ⟨_, fun _ => rfl⟩
  have ap {i j} (ne : i ≠ j) : IsUnit (x i - x j) := by
    simp only [Sh.Datum.disc, Sh.disc, map_prod, IsUnit.prod_iff] at disc
    simpa only [map_sub, hx] using disc v (by simp) (i, j) (by simpa)
  have q : (P₁.Q u).map g * (P₂.Q u).map g = NumberedRoots.rt x := by
    rw [← NumberedRoots.eq_of_sP_eq_of_isMonicOfDegree (Summands₂.Q_map g P u ▸ monic_Q (P.map g) u) (NumberedRoots.isMonicOfDegree_rt x) (funext fun i => by simp [← NumberedRoots.map_auxCoefficient, ← s, nb.s, NumberedRoots.sP_rt_eq_esym, Sh.esym, hx]), ← Polynomial.map_mul]
    ext i; rw [coeff_map, coeff_map, eq_comm, ← RingHom.sub_mem_ker_iff, ← coeff_sub]; exact eq _ (.Q u i)
  obtain ⟨l, l', dj⟩ : C.c + C.k ≤ n ∧ C.c' + C.k' ≤ n ∧ (C.c + C.k < C.c' ∨ C.c' + C.k' < C.c) := by
    have := C.sum; unfold Cut.c Cut.c'; cases C.first <;> simp only [cond_true, cond_false] <;> omega
  have root (i : Fin (C.k' + 1)) : ((P₂.Q u).map g).eval (x (sh C.c' i) - 1) = 0 := by
    refine (IsUnit.of_map k (((P₁.Q u).map g).eval (x (sh C.c' i) - 1)) ?_).mul_right_eq_zero.1 ?_
    · rw [← eval_map_apply, sp, NumberedRoots.rt, eval_prod]
      refine IsUnit.prod_univ_iff.2 fun j => ?_
      simpa [hx] using (ap (i := sh C.c' i) (j := sh C.c j) (Fin.ne_of_val_ne (by rw [FlaggedLoci.sh_val i l', FlaggedLoci.sh_val j l]; omega))).map k
    · rw [← eval_mul, q, NumberedRoots.rt, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ (sh C.c' i)) (by simp)
  have m := Summands₂.Q_map g P₂ u ▸ monic_Q (P₂.map g) u
  have m' := NumberedRoots.isMonicOfDegree_rt fun i : Fin (C.k' + 1) => x (sh C.c' i)
  rw [eq_of_monic_of_dvd_of_natDegree_le m'.monic m.monic (Fintype.prod_dvd_of_coprime (fun i j ne => isCoprime_X_sub_C_of_isUnit_sub (by
    rw [sub_sub_sub_cancel_right]; exact ap (Fin.ne_of_val_ne (by rw [FlaggedLoci.sh_val i l', FlaggedLoci.sh_val j l']; omega)))) fun i => dvd_iff_isRoot.2 (root i))
    (m.natDegree_eq.trans m'.natDegree_eq.symm).le, resultant_rootPoly_eq_prod_eval]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases t
  · simp [NumberedRoots.gen, hx]
  have mo := monic_Q P₂ u
  have := eval₂_modByMonic_eq_self_of_root (p := RankInduction₂.poly (P.η u)) ((eval_map g _).symm.trans (root i))
  rw [eval₂_eq_sum_range' g ((natDegree_modByMonic_lt _ mo.monic fun e => by simpa [e] using mo.natDegree_eq).trans_eq mo.natDegree_eq), Finset.sum_range] at this
  simp only [fun i => (RingHom.sub_mem_ker_iff g).1 (eq _ (.η' u i))] at this
  simpa [NumberedRoots.gen, nb.τ, NumberedRoots.map_poly, η, hx, RankInduction₂.poly, eval_map, eval₂_finsetSum] using this.symm

end ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas.DeterminantCharacter
