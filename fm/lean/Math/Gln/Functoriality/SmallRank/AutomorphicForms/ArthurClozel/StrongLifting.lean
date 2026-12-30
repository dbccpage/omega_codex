import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FieldIsomorphismTransport
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.CentralCharacter
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
open NumberField Matrix
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL.ArthurClozelStrongLifting
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem tw_tw (π : Cusp K (Fin n)) (z z' : ℂ) : (π.twAbs z).twAbs z' = π.twAbs (z + z') := Subtype.ext (by
  rw [Cusp.twAbs_val, Cusp.twAbs_val, Cusp.twAbs_val, ← Submodule.map_comp]
  congr 1; ext f g; simp [mulFn, Complex.cpow_add _ _ (idelicNorm_ne_zero _)]; ring)
theorem tw_zero (π : Cusp K (Fin n)) : π.twAbs 0 = π := Subtype.ext (by
  rw [Cusp.twAbs_val]
  exact (congrArg (fun f => Submodule.map f _) (LinearMap.ext fun f => funext fun g => by simp [mulFn])).trans
    (Submodule.map_id _))
theorem tw_neg (π : Cusp K (Fin n)) (x : ℝ) : (π.twAbs x).twAbs (-x : ℝ) = π := by simp [tw_tw, tw_zero]
theorem tw_neg' (π : Cusp K (Fin n)) (x : ℝ) : (π.twAbs (-x : ℝ)).twAbs x = π := by simp [tw_tw, tw_zero]
theorem tw_comm (π : Cusp K (Fin n)) (η : Hecke K) (z : ℂ) : (π.twAbs z).tw η = (π.tw η).twAbs z := Subtype.ext (by
  rw [Cusp.twAbs_val, Cusp.tw_val, Cusp.tw_val, Cusp.twAbs_val, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1; ext f g; simp [mulFn]; ring)
theorem cusp_conj_val (π : Cusp K (Fin n)) (σ : K ≃+* K) : (π.cj σ).1 = π.1.map (LinearMap.funLeft ℂ ℂ (cjG σ)) :=
  (isConj_iff σ).1 (π.isConj_cusp_conj σ)
theorem cusp_conj_twAbs (π : Cusp K (Fin n)) (σ : K ≃+* K) (z : ℂ) : (π.twAbs z).cj σ = (π.cj σ).twAbs z := Subtype.ext (by
  rw [cusp_conj_val, Cusp.twAbs_val, Cusp.twAbs_val, cusp_conj_val, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1; ext f g; simp [mulFn, LinearMap.funLeft_apply, adelicDet_adelicTransport, idelicNorm_ideleTransport])
theorem unitary_cj_of_unitary {π : Cusp K (Fin n)} (h : π.Unitary) (σ : K ≃+* K) : (π.cj σ).Unitary :=
  h.imp fun s h => ⟨h.1, fun φ hφ t g => by
    rw [cusp_conj_val] at hφ
    obtain ⟨ψ, hψ, rfl⟩ := hφ
    simp [LinearMap.funLeft_apply, adelicTransport_mul, adelicTransport_adelicScalar, ideleTransport_archIdele, h.2 ψ hψ]⟩
theorem conj_symm (π : Cusp K (Fin n)) (σ : K ≃+* K) : IsConj σ π (π.cj σ.symm) := (isConj_iff σ).2 (by
  rw [cusp_conj_val, ← Submodule.map_comp]
  exact ((congrArg (fun f => Submodule.map f _) (LinearMap.ext fun f => funext fun g => by
    simp [LinearMap.funLeft_apply, adelicTransport_symm_apply])).trans (Submodule.map_id _)).symm)
variable (B : Bas)
include B
theorem realParameter_conj (π : Cusp K (Fin n)) (σ : K ≃+* K) (w : RP K) : (π.cj σ).parR (rpE σ w) = π.parR w := by
  let Θ := (cjE σ : GA K (Fin n) ≃ₜ* GA K (Fin n)).toMulEquiv.toMonoidHom
  have hV : ∀ φ ∈ π.1, φ ∘ Θ ∈ (π.cj σ).1 := fun φ h => (cusp_conj_val π σ).ge ⟨φ, h, rfl⟩
  obtain ⟨β, a, ε, a1, a2, a3, a4⟩ := (((B.locInf K n π).1 w).1 _).2 rfl
  refine ((((B.locInf K n (π.cj σ)).1 (rpE σ w)).1 _).1 ⟨β, a, ε, a1, a2, a3, Loc.maps_aut (MonoidHom.id _)
    (fun _ => rfl) (fun _ h => h) (fun X => ⟨X, fun _ => rfl⟩) Θ (cjE σ).surjective (fun g => ?_) hV
    (fun _ h => h) (fun _ h => h) a4⟩).symm
  refine Prod.ext (Prod.ext (funext fun w' => ?_) (funext fun w' => map_one (GeneralLinearGroup.map (tau σ w'))))
    (map_one (GeneralLinearGroup.map (afH σ)))
  show Pi.mulSingle (M := fun _ => GL (Fin n) ℝ) (rpE σ w) g (rpE σ w') =
    Pi.mulSingle (M := fun _ => GL (Fin n) ℝ) w g w'
  simp [Pi.mulSingle_apply]
theorem parR_tw (π : Cusp K (Fin n)) (x : ℝ) (w : RP K) :
    (π.twAbs x).parR w = (π.parR w).map fun a => (a.1, a.2 + x) := by
  rw [Cusp.twAbs_eq, ((B.locInf K n π).1 w).2.2.2.1 _ false 0 x fun y => ?_]
  · simp only [tenP, Multiset.singleton_bind]
    rw [← Multiset.bind_singleton]
    refine Multiset.bind_congr fun a _ => ?_
    obtain ⟨a | a, t⟩ := a <;> simp [locR, SymmetricPowerDeduction.RI.realWeilTensorDecomposition]
  · show ((abI _ : ℝ) : ℂ) ^ (x : ℂ) = _
    simp [abI, adelicDet, jR, chR, Pi.mulSingle_apply, apply_ite, Finset.prod_ite_eq']
end
theorem restrictParameter_shift (x y : Pt) (s : G) (c : ℝ) (φ : Par x) : resP x y s (shift c φ) = shift c (resP x y s φ) := by
  unfold resP SymmetricPowerDeduction.Loc.shift
  rw [Multiset.bind_map, Multiset.map_bind]
  exact Multiset.bind_congr fun a _ => (Multiset.map_map (fun a : (locOf y).Irr × ℝ => (a.1, a.2 + c))
    (fun c : (locOf y).Irr => (c, a.2)) (restrictIndecomposable x y s a.1)).symm
theorem multiset_map_finset_sum₂₁ {I α β : Type} (s : Finset I) (T : I → Multiset α) (f : α → β) :
    (∑ i ∈ s, T i).map f = ∑ i ∈ s, (T i).map f := map_sum (Multiset.mapAddMonoidHom f) T s
theorem ae_ex {p : Ideal Zb → Prop} (h : ForAlmostAllPrimes₂ p) : ∃ P : Ideal Zb, ∃ _ : P.IsMaximal, p P := by
  obtain ⟨S, hS⟩ := h
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (S.sup id + 1)
  obtain ⟨P, hP, hpP⟩ := Ideal.exists_le_maximal (Ideal.span {(p : Zb)}) (by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact fun hu => (Nat.prime_iff_prime_int.1 hpp).not_isUnit
      ((isUnit_map_iff (algebraMap ℤ Zb) (p : ℤ)).1 (by simpa using hu)))
  refine ⟨P, hP, hS P hP fun q hq hqp m => hP.ne_top ((Ideal.eq_top_iff_one _).2 ?_)⟩
  have : q < p := (Finset.le_sup (f := id) hq).trans_lt hp
  obtain ⟨a, b, e⟩ := Nat.Coprime.cast (R := Zb) ((Nat.coprime_primes hqp hpp).2 this.ne)
  exact e ▸ P.add_mem (P.mul_mem_left _ m) (P.mul_mem_left _ (hpP (Ideal.mem_span_singleton_self _)))
theorem nrm_sat (B : Bas) (H : LocalLanglandsGL) (W : WeilGroupTheorems) {n : ℕ} (x : Pt) {π : Cusp x.k (Fin n)} (u : π.Unitary)
    (h : Unr (π.par x)) : ‖(sat (π.par x)).prod‖ = 1 := by
  obtain ⟨ω, c⟩ := π.exists_cc
  have L := B.locF _ n π x.v
  rw [show (sat (π.par x)).prod = _ from prod_sat W.weil H x L.1.1 (L.2.2.2.2.2.1 ω c) h, Hecke.loc_eq]
  refine ω.unitary_iff.1 (u.imp fun s h => ⟨h.1, fun φ hφ t g => ?_⟩) _
  obtain ⟨ψ, hψ, y, h0⟩ := π.exists_ne
  rw [ω.isChar.isCentralCharacter_of_isChar φ hφ, mul_right_cancel₀ h0 ((c ψ hψ _ y).symm.trans (h.2 ψ hψ t y))]
variable (K : GaloisRepresentationFacts) (B : Bas) {k k' : Fld} [NumberField k] [NumberField k'] {n m d : ℕ}
include K B
theorem isStrongLifting_twAbs {h : k ≤ k'} {π : Cusp k (Fin n)} {Pi : Fin d → Cusp k' (Fin m)} (s : IsStrongLifting h π Pi) (x : ℝ) :
    IsStrongLifting h (π.twAbs x) fun j => (Pi j).twAbs x := by
  refine ⟨fun P hP => ?_, fun φ => ?_, fun w' w e => ?_⟩
  · refine (congrArg _ ((K.parOps n (ptk k P hP) π).2.2.1 x)).trans ((restrictParameter_shift _ _ _ _ _).trans ?_)
    rw [s.1 P hP]
    exact (multiset_map_finset_sum₂₁ _ _ _).trans (Finset.sum_congr rfl fun j _ => ((K.parOps m (ptk k' P hP) (Pi j)).2.2.1 x).symm)
  · rw [((K.wtOps k n π).1 _).2.2.2.2.1, s.2.1, multiset_map_finset_sum₂₁]
    exact Finset.sum_congr rfl fun j _ => (((K.wtOps k' m _).1 _).2.2.2.2.1 _).symm
  · rw [parR_tw B, s.2.2 w' w e, multiset_map_finset_sum₂₁]
    exact Finset.sum_congr rfl fun j _ => (parR_tw B _ _ _).symm
omit K B in
theorem isStrongBaseChange_iff_isStrongLifting {h : k ≤ k'} {π : Cusp k (Fin n)} {π' : Cusp k' (Fin n)} : IsStrongBaseChange h π π' ↔ IsStrongLifting h π ![π'] := by
  simp only [IsStrongBaseChange, IsStrongLifting, Fin.sum_univ_one, Matrix.cons_val_zero, eq_comm]
theorem isStrongBaseChange_twAbs {h : k ≤ k'} {π : Cusp k (Fin n)} {π' : Cusp k' (Fin n)} (s : IsStrongBaseChange h π π') (x : ℝ) :
    IsStrongBaseChange h (π.twAbs x) (π'.twAbs x) := by
  have := isStrongLifting_twAbs K B (isStrongBaseChange_iff_isStrongLifting.1 s) x
  rw [isStrongBaseChange_iff_isStrongLifting]; convert this using 1; ext j; fin_cases j; rfl
omit K B in
theorem aux1 {T : Multiset ℂ} {f : ℕ} (f0 : 0 < f) (h : ‖(T.map (· ^ f)).prod‖ = 1) : ‖T.prod‖ = 1 := by
  rwa [Multiset.prod_map_pow, Multiset.map_id', norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) f0.ne'] at h
omit K B in
theorem aux2 {T : Multiset ℂ} {q : ℕ} {x : ℝ} (q1 : 1 < q) (c : T.card ≠ 0) (h : ‖T.prod‖ = 1)
    (h' : ‖(T.map (· * (q : ℂ) ^ (-(x : ℂ)))).prod‖ = 1) : x = 0 := by
  rw [Multiset.prod_map_mul, Multiset.map_id', Multiset.map_const', Multiset.prod_replicate,
    norm_mul, h, one_mul, norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) c,
    Complex.norm_natCast_cpow_of_pos (zero_lt_one.trans q1)] at h'
  have q' : (1 : ℝ) < q := by exact_mod_cast q1
  simpa using (Real.rpow_right_inj (zero_lt_one.trans q') q'.ne').1 (h'.trans (Real.rpow_zero _).symm)
theorem unitary_of_isStrongBaseChange (H : LocalLanglandsGL) (W : WeilGroupTheorems) {h : k ≤ k'} {π : Cusp k (Fin n)} {π' : Cusp k' (Fin n)} (hn : 0 < n)
    (s : IsStrongBaseChange h π π') (u : π'.Unitary) : π.Unitary := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨x, u₀⟩ := π.exists_unitary
  obtain ⟨P, hP, a, b⟩ := ae_ex ((K.satGal.1 n ⟨k, inferInstance, π⟩).and (K.satGal.1 n ⟨k', inferInstance, π'⟩))
  have a1 : Unr (π.par (ptk k P hP)) := (K.parOps n (ptk k P hP) π).2.2.2.2.2.1.1 (a hP).1
  have b1 : Unr (π'.par (ptk k' P hP)) := (K.parOps n (ptk k' P hP) π').2.2.2.2.2.1.1 (b hP).1
  have e1 := nrm_sat B H W (ptk k' P hP) u b1
  have e0 := (K.parOps n (ptk k P hP) π).2.2.1 x
  have e2 := nrm_sat B H W (ptk k P hP) u₀ ((congrArg Unr e0).mpr (unr_shift.2 a1))
  have q := (W.weil.phi (ptk k P hP)).2.2.1
  have c := (a hP).2.2.1
  rw [FC.sat, dif_pos hP, twistedParam_eq_shift K, sat_shift' W.weil, Multiset.card_map] at c
  obtain ⟨-, f, f0, e3, -⟩ := W.weil.sub (ptk k P hP) (ptk k' P hP) ⟨h, rfl⟩
  have hf : 0 < relativeResidueDegree₂ k k' P := by
    rwa [relativeResidueDegree₂, show GaloisComparison.qq k' P = GaloisComparison.qq k P ^ f from e3, Nat.log_pow (show 1 < GaloisComparison.qq k P from q)]
  have e4 := (congrArg sat (s.1 P hP)).trans ((satRes W).1 (ptk k P hP) (ptk k' P hP) _ ⟨h, rfl⟩ a1).2
  have e5 := (congrArg sat e0).trans (sat_shift' W.weil x _)
  have := aux2 q (c.trans_ne hn.ne') (aux1 hf ((congrArg (fun T => ‖T.prod‖) e4).symm.trans e1))
    ((congrArg (fun T => ‖T.prod‖) e5).symm.trans e2)
  rwa [this, Complex.ofReal_zero, tw_zero] at u₀
theorem cyclicBaseChangeStrong_of_weak (H : LocalLanglandsGL) (W : WeilGroupTheorems) (A : CyclicBaseChangeWeak) (S : WeakLiftingIsStrong) : ArthurClozelCyclicBaseChange := fun k k' _ _ d s σ η C hd => by
  have A := A k k' d s σ η C hd
  have S := S k k' d s σ η C hd
  have S1 : ∀ n (π : Cusp k (Fin n)) (π' : Cusp k' (Fin n)), 0 < n → π.Unitary → π'.Unitary → IsWeakLifting π ![π'] →
      IsStrongBaseChange C.le π π' := fun n π π' hn u u' w =>
    isStrongBaseChange_iff_isStrongLifting.2 (S n n 1 π _ hn (by simp) u (fun j => by fin_cases j; exact u') w)
  refine ⟨fun n π hn ne => ?_, fun n π' hn e => ?_, fun m π' hm ne => ?_⟩
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨x, u⟩ := π.exists_unitary
    obtain ⟨ρ, u', w, e⟩ := A.1 n _ hn u fun h => ne (by rw [← tw_neg (π.tw η) x, ← tw_comm, h, tw_neg])
    exact ⟨ρ.twAbs (-x : ℝ), tw_neg π x ▸ isStrongBaseChange_twAbs K B (S1 _ _ _ hn u u' w) (-x), by rw [cusp_conj_twAbs, e]⟩
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨x, u⟩ := π'.exists_unitary
    obtain ⟨⟨ρ, u', w⟩, un⟩ := A.2.1 n _ hn u (by rw [cusp_conj_twAbs, e])
    refine ⟨⟨ρ.twAbs (-x : ℝ), tw_neg π' x ▸ isStrongBaseChange_twAbs K B (S1 _ _ _ hn u' u w) (-x)⟩, fun π₁ π₂ s1 s2 => ?_⟩
    have t1 := isStrongBaseChange_twAbs K B s1 x
    have t2 := isStrongBaseChange_twAbs K B s2 x
    obtain ⟨i, hi⟩ := un _ _ (unitary_of_isStrongBaseChange K B H W hn t1 u) (unitary_of_isStrongBaseChange K B H W hn t2 u)
      ⟨∅, fun P hP _ => (isStrongBaseChange_iff_isStrongLifting.1 t1).1 P hP⟩ ⟨∅, fun P hP _ => (isStrongBaseChange_iff_isStrongLifting.1 t2).1 P hP⟩
    refine ⟨i, ?_⟩
    rw [← tw_neg π₂ x, hi]
    clear hi
    induction i with
    | zero => exact tw_neg _ _
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, tw_comm]
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    obtain ⟨x, u⟩ := π'.exists_unitary
    obtain ⟨ρ, u', w, e⟩ := A.2.2 m _ hm u fun h => ne (by rw [← tw_neg (π'.cj σ) x, ← cusp_conj_twAbs, h, tw_neg])
    have L := isStrongLifting_twAbs K B (S _ m d ρ _ hm rfl u' (fun j => unitary_cj_of_unitary u _) w) (-x)
    simp only [← cusp_conj_twAbs, tw_neg] at L
    have τp : ∀ (i : ℕ) a, ((σ ^ i : _ ≃+* _) a : Qb) = (s ^ i) a := fun i => by
      induction i with
      | zero => exact fun _ => rfl
      | succ i ih => intro a; rw [pow_succ, pow_succ, RingAut.mul_apply, ih, C.res]; rfl
    refine ⟨ρ.twAbs (-x : ℝ), ⟨fun P hP hQ => ?_, fun φ => ?_, fun w w' h1 h2 => ?_⟩, by rw [tw_comm, e]⟩
    · rw [L.1 P hP, Finset.sum_range]
      exact Finset.sum_congr rfl fun j _ => (K.parOps m (ptk k' _ (hQ j)) π').2.2.2.2.2.2 (ptk k' P hP) _
        (σ ^ j.val : k' ≃+* k') _ (smul_inv_smul _ _).symm (τp j) (conj_symm π' _)
    · rw [L.2.1, Finset.sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← ((K.wtOps k' m π').1 _).2.2.2.2.2 (σ ^ j.val : k' ≃+* k').symm]
      congr 1
      exact RingHom.ext fun a => congrArg φ ((σ ^ j.val : k' ≃+* k').apply_symm_apply a).symm
    · rw [L.2.2 (w' 0) w h2, Finset.sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← realParameter_conj B π' (σ ^ j.val : k' ≃+* k').symm]
      congr 1
      refine Subtype.ext ?_
      show _ = (w' j).1.comap _
      rw [h1 j, ← InfinitePlace.comap_comp]; simp; rfl
end AutomorphicRepresentationsGL.ArthurClozelStrongLifting
