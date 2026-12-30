import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFlagComparison
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Multiplicities.Semicontinuity
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OperatorPushforward
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.Interpolation₂
open CategoryTheory HomologicalComplex Filter Sh
open ArtinAllFields.Cx (Af Pl)
variable {k A H ι : Type} {κ κ' : Type*} [Field k] [CommRing A] [AddCommGroup H] [Module k H] {d : ℤ}

theorem exists_eig [FiniteDimensional k H] {T : ι → Module.End k H} {t : ι → k} (c : ∀ a b, Commute (T a) (T b)) {ℓ : H →ₗ[k] k} (M : Submodule k H)
    (st : ∀ a, ∀ v ∈ M, T a v ∈ M ∧ ℓ (T a v) = t a * ℓ v) {h} (m : h ∈ M) : ∃ v ∈ M, ℓ v = ℓ h ∧ v ∈ HomotopyMultiplicities.eig T t := by
  induction M using WellFoundedLT.induction generalizing h with | _ M ih
  by_cases e : h ∈ HomotopyMultiplicities.eig T t
  · exact ⟨h, m, rfl, e⟩
  obtain ⟨a, e⟩ := not_forall.1 (mt HomotopyMultiplicities.mem_eig.2 e)
  have s (v) (m : v ∈ M) : (T a - t a • 1) v ∈ M ∧ ℓ ((T a - t a • 1) v) = 0 := ⟨M.sub_mem (st a v m).1 (M.smul_mem _ m), by simp [(st a v m).2]⟩
  replace c (b) : Commute (T a - t a • 1) (T b) := (c a b).sub_left ((Commute.one_left _).smul_left _)
  generalize T a - t a • 1 = f at e s c
  obtain ⟨n, hn⟩ := WellFoundedLT.antitone_chain_condition (f := fun n => M.map (f ^ n))
    (antitone_nat_of_succ_le fun n _ ⟨v, m, e⟩ => ⟨f v, (s v m).1, by rwa [pow_succ] at e⟩)
  obtain ⟨v, hv, q⟩ := (hn (n + 1) n.le_succ).le ⟨h, m, rfl⟩
  obtain ⟨w, a, b, z⟩ := ih (M ⊓ (f ^ n).ker) (inf_lt_left.2 fun l => e ⟨n, l m⟩) (fun b v m => ⟨⟨(st b v m.1).1,
    (LinearMap.congr_fun ((c b).pow_left n) v).trans ((congrArg (T b) m.2).trans (map_zero _))⟩, (st b v m.1).2⟩) (h := h - f v)
    ⟨M.sub_mem m (s v hv).1, by simp [← q, pow_succ]⟩
  exact ⟨w, a.1, by simp [b, (s v hv).2], z⟩

def IsCo (Y : ArtinAllFields.OperatorCalculus.Cx A) (d : ℤ) (op : κ → (Y ⟶ Y)) (val : κ → A) : Prop := ∃ (v : Y.X d) (ℓ : Y.X d →ₗ[A] A),
  (Y.d d (d + 1)).hom v = 0 ∧ ℓ ∘ₗ (Y.d (d - 1) d).hom = 0 ∧ ∀ T, ℓ (((op T).f d).hom v) = val T

def CycleWithEigenfunctional (Y : ArtinAllFields.OperatorCalculus.Cx k) (d : ℤ) (op : κ → (Y ⟶ Y)) (val : κ → k) : Prop := ∃ (v : Y.homology d) (ℓ : Y.homology d →ₗ[k] k),
  ∀ T, ℓ ((homologyMap (op T) d).hom v) = val T

section
variable {Y Y' : ArtinAllFields.OperatorCalculus.Cx k} {op : κ → (Y ⟶ Y)} {val : κ → k}
theorem IsCo.hCo (h : IsCo Y d op val) : CycleWithEigenfunctional Y d op val := by
  obtain ⟨v, ℓ, a, b, e⟩ := h
  obtain ⟨-, su, r, q⟩ := HomotopyMultiplicities.pres d Y
  obtain ⟨v, rfl⟩ := r.ge a
  obtain ⟨l, hl⟩ : ℓ ∘ₗ (Y.iCycles d).hom ∈ (Y.homologyπ d).hom.dualMap.range := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, ← q, Submodule.mem_dualAnnihilator]
    rintro _ ⟨w, rfl⟩
    exact congr(ℓ ($(Y.toCycles_i (d - 1) d).hom w)).trans congr($b w)
  exact ⟨(Y.homologyπ d).hom v, l, fun T => congr(l ($(homologyπ_naturality (op T) d).hom v)).trans
    (congr($hl ((cyclesMap (op T) d).hom v)).trans (congr(ℓ ($(cyclesMap_i (op T) d).hom v)).trans (e T)))⟩

theorem CycleWithEigenfunctional.pull (h : CycleWithEigenfunctional Y d op val) {f : Y' ⟶ Y} (e : IsHomotopyEquivalence f) {op' : κ' → (Y' ⟶ Y')} (s : κ' → κ) (c : Carries f op' fun T => op (s T)) :
    CycleWithEigenfunctional Y' d op' fun T => val (s T) := by
  obtain ⟨e, rfl⟩ := e
  obtain ⟨v, ℓ, h⟩ := h
  obtain ⟨v, rfl⟩ := (ModuleCat.epi_iff_surjective (homologyMap e.hom d)).1 inferInstance v
  refine ⟨v, ℓ ∘ₗ (homologyMap e.hom d).hom, fun T => .trans ?_ (h _)⟩
  have := congr(ℓ ((homologyMap $(c T) d).hom v))
  rwa [homologyMap_comp, homologyMap_comp] at this

theorem CycleWithEigenfunctional.htpy (h : CycleWithEigenfunctional Y d op val) {T T'} (e : ArtinAllFields.OperatorCalculus.Htpy (op T) (op T')) : val T = val T' := by
  obtain ⟨v, ℓ, h⟩ := h
  rw [← h, ← h, e.some.homologyMap_eq]
end

theorem IsCo.tens {Y : ArtinAllFields.OperatorCalculus.Cx A} {op : κ → (Y ⟶ Y)} {val} (h : IsCo Y d op val) (x : A →+* k) :
    IsCo ((ArtinAllFields.OperatorCalculus.tens x).cx.obj Y) d (fun T => (ArtinAllFields.OperatorCalculus.tens x).cx.map (op T)) fun T => x (val T) := by
  obtain ⟨v, ℓ, a, b, e⟩ := h
  let := x.toAlgebra
  refine ⟨(1 : k) ⊗ₜ[A] v, (Algebra.linearMap A k ∘ₗ ℓ).liftBaseChange k, (congrArg ((1 : k) ⊗ₜ[A] ·) a).trans (TensorProduct.tmul_zero _ _), ?_,
    fun T => (one_mul _).trans (congrArg x (e T))⟩
  change (Algebra.linearMap A k ∘ₗ ℓ).liftBaseChange k ∘ₗ (Y.d (d - 1) d).hom.baseChange k = 0
  ext w
  exact (one_mul _).trans (congr(x ($b w)).trans x.map_zero)

theorem isCo_pi {R : ι → Type} [∀ i, CommRing (R i)] {κ : ι → Type 1} {Y : ∀ i, ArtinAllFields.OperatorCalculus.Cx (R i)} {op : ∀ i, κ i → (Y i ⟶ Y i)} {val : ∀ i, κ i → R i}
    (h : ∀ i, IsCo (Y i) d (op i) (val i)) : IsCo (ArtinAllFields.OperatorCalculus.pi Y) d (fun T : ∀ i, κ i => ArtinAllFields.OperatorCalculus.piMap fun i => op i (T i)) fun T i => val i (T i) := by
  choose v ℓ a b e using h
  exact ⟨v, ⟨⟨fun w i => ℓ i (w i), fun _ _ => funext fun i => (ℓ i).map_add _ _⟩, fun _ _ => funext fun i => (ℓ i).map_smul _ _⟩, funext a,
    LinearMap.ext fun w => funext fun i => congr($(b i) (w i)), fun T => funext fun i => e i _⟩

theorem CycleWithEigenfunctional.scalar {M : Type 1} [Monoid M] {Y : ArtinAllFields.OperatorCalculus.Cx k} {op : M → (Y ⟶ Y)} {val} (h : CycleWithEigenfunctional Y d op val) (_ : FiniteDimensional k (Y.homology d))
    (mul : ∀ a b, op (a * b) = op b ≫ op a) {T : ι → M} {t : ι → k} {Z θ θ'} (c : ∀ a b, Commute (T a) (T b))
    (z : ∀ a, ArtinAllFields.OperatorCalculus.Htpy (op (Z * T a)) (op (T a * Z))) (acts : ∀ c ∈ genEig Y (fun a => op (T a)) t d, (homologyMap (op Z) d).hom c = θ • c)
    (e : ∀ w : List ι, val (w.map T).prod = (w.map t).prod ∧ val ((w.map T).prod * Z) = (w.map t).prod * θ') : θ = θ' := by
  let ρ : M →ₙ* Module.End k (Y.homology d) := ⟨fun a => (homologyMap (op a) d).hom, fun a b => by rw [mul, homologyMap_comp]; rfl⟩
  obtain ⟨v, ℓ, h : ∀ a, ℓ (ρ a v) = _⟩ := h
  replace z (a) : ρ (Z * T a) = ρ (T a * Z) := congr($((z a).some.homologyMap_eq d).hom)
  change ∀ c ∈ HomotopyMultiplicities.eig (fun a => ρ (T a)) t, ρ Z c = _ at acts
  clear_value ρ
  replace z (w : List ι) : ρ (Z * (w.map T).prod) = ρ ((w.map T).prod * Z) := by
    induction w with
    | nil => simp
    | cons a w ih => rw [List.map_cons, List.prod_cons, ← mul_assoc, map_mul, z, ← map_mul, mul_assoc, map_mul, ih, ← map_mul, mul_assoc]
  have m (a b) : ρ a (ρ b v) = ρ (a * b) v := by rw [map_mul]; rfl
  let N := Submodule.span k (.range fun w : List ι => ρ (w.map T).prod v)
  have on {a s} (q : ∀ w : List ι, ℓ (ρ (a * (w.map T).prod) v) = s * (w.map t).prod) {u} (hu : u ∈ N) : ℓ (ρ a u) = s * ℓ u :=
    LinearMap.eqOn_span (f := ℓ ∘ₗ ρ a) (g := s • ℓ) (Set.forall_mem_range.2 fun w => by
      rw [LinearMap.comp_apply, m, q, LinearMap.smul_apply, h, (e w).1, smul_eq_mul]) hu
  obtain ⟨u, a, b, q⟩ := exists_eig (T := fun a => ρ (T a)) (t := t) (ℓ := ℓ) (fun a b => (c a b).map ρ) N (fun a u hu =>
    ⟨(Submodule.span_le (p := N.comap (ρ (T a)))).2 (Set.range_subset_iff.2 fun w => Submodule.subset_span ⟨a :: w, (m _ _).symm⟩) hu,
      on (fun w => (h _).trans (e (a :: w)).1) hu⟩) (Submodule.subset_span ⟨[], rfl⟩)
  replace b : ℓ u = 1 := b.trans ((h _).trans (e []).1)
  simpa [acts u q, b] using on (a := Z) (s := θ') (fun w => by rw [z, h, (e w).2, mul_comm]) a

variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) {S : F.Lev} {R R' : ℕ → Type} [∀ j, CommRing (R j)]
  [∀ j, Algebra ℤ_[p] (R j)] [∀ j, CommRing (R' j)] [∀ j, Algebra ℤ_[p] (R' j)] {y : Datum N (StageRingProduct R) S} {V : Set F.Prime}

variable (V) in
def Stage [Algebra ℤ_[p] A] (L : Set (Pl D.K)) (χ : Fin N → (Af D.K)ˣ →* Aˣ) (d : ℤ) (T : Oper N A D.X L) (t : F.Prime → ℕ → A) (θ : A) : Prop :=
  ∃ val, IsCo (functionChainComplex D.X L (D.X.principalSeriesAt A L χ) ∅) d (fun T : Oper N A D.X L => T.on _ _) val ∧
    ∀ w : List (F.Prime × ℕ), (∀ a ∈ w, a.1 ∈ V ∧ D.pl a.1 0 ∉ L) → ∀ b,
      val ((w.map fun a => Oper.hecke D.X L (D.pl a.1 0) a.2).prod * cond b T 1) = (w.map fun a => t a.1 a.2).prod * cond b θ 1

theorem sharp_congr {z : Datum N (StageRingProduct R) S} (ok : y.Ok) (ok' : z.Ok) (δ : ∀ k a, y.δ k (D.toH S a) = z.δ k (D.toH S a)) (η : y.η = z.η) (s : y.s = z.s) :
    (D.sharp y).obj (D.ordWild y) = (D.sharp z).obj (D.ordWild z) := by
  have : D.ordWild y = D.ordWild z := funext fun i => by
    have : D.X.wt (ArtinAllFields.Cx.wild p _) (D.stageCharacter₂ y i) = D.X.wt (ArtinAllFields.Cx.wild p _) (D.stageCharacter₂ z i) := Finset.prod_congr rfl fun k _ => MonoidHom.ext fun t => by
      simp only [MonoidHom.comp_apply, MonoidHom.inv_apply, MonoidHom.mul_apply, D.stageCharacter_part_wild ok, D.stageCharacter_part_wild ok', Datum.at_, Datum.map, δ]
    unfold Num.ordWild ps psRel; erw [this]
  rw [this]
  generalize D.ordWild z = V
  cases y; cases z; cases η; cases s; rfl

variable (ok : y.Ok) (hV : ∀ v ∈ V, ∀ m, D.pl v m = D.pl v 0) {T : D.Ops N S R}
  (cen : ∀ v k, ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, (T i * Oper.hecke _ _ v k - Oper.hecke _ _ v k * T i).Null) {t : F.Prime → Polynomial k} {θ : k} {x : StageRingProduct R →+* k}
  (acts : ∀ c ∈ D.heckePart V (D.sop ⊥ x y) t d, (homologyMap (D.sop ⊥ x y T) d).hom c = θ • c)
include ok hV cen acts

theorem scalar_eq (ae : FactorsThroughGerm x) {val θ'} (h : CycleWithEigenfunctional (D.borelChartComplex ⊥ x y) d (D.sop ⊥ x y) val) (e : ∀ w : List (F.Prime × ℕ), (∀ a ∈ w, a.1 ∈ V ∧ a.1 ∉ S.primes) → ∀ b,
    val ((w.map fun a => D.hecke N S R a.1 a.2).prod * cond b T 1) = (w.map fun a => (t a.1).coeff a.2).prod * cond b θ' 1) : θ = θ' := by
  obtain ⟨r, hr⟩ := (Num.IsFin.ord (D := D) (y := y)).betti ok ae (.inl rfl)
  refine h.scalar (HomotopyMultiplicities.finite_homology hr (by simp) d).1 (fun a b => congr(NatTrans.app $(patchOp_mul D.X (D.lev S) x _ ⊥ a b) _))
    (T := fun a : (V \ S.primes : Set _) × ℕ => D.hecke N S R a.1 a.2)
    (fun a b => funext fun i => ExactFreeChains.hecke_comm (D.isLev S _) ..) (fun a => patchOp_htpy _ _ _ _ _ _ _ ae ?_ _) acts fun w => ?_
  · simpa only [Pi.mul_apply, Num.hecke, hV _ a.1.2.1] using cen (D.pl a.1 0) a.2
  have := e (w.map fun a : (V \ S.primes : Set _) × ℕ => (a.1.1, a.2)) (List.forall_mem_map.2 fun a _ => a.1.2)
  simpa only [Bool.forall_bool, cond_true, cond_false, mul_one, List.map_map, Function.comp_def] using this

set_option maxHeartbeats 1000000 in
theorem limit_eq (φ : ∀ i : StageIndex₂, R i.1 →+* R' i.1) {z : Datum N (StageRingProduct R') S} (ok' : z.Ok) (nb : z.Numbered)
    (same : (D.sharp (y.map (sqMap φ))).obj (D.ordWild (y.map (sqMap φ))) = (D.sharp z).obj (D.ordWild z))
    {x' : StageRingProduct R' →+* k} (ae : FactorsThroughGerm x') (hx : x = x'.comp (sqMap φ)) (disc : x' z.disc ≠ 0) {T' : D.Ops N S R'} (null : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ((T i).push (φ i) _ - T' i).Null)
    (t' : F.Prime → ℕ → StageRingProduct R') (ht : ∀ v ∈ V, v ∉ S.primes → ∀ k, x' (t' v k) = (t v).coeff k) (θ' : StageRingProduct R')
    (st : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, Stage D V (D.lev S i.2) (D.stageCharacter₂ z i) d (T' i) (t' · · i) (θ' i)) : θ = x' θ' := by
  subst hx
  have := ok'.ring
  have pick {X : StageIndex₂ → Type 1} {P Q : ∀ i, X i → Prop} (h : ∀ᶠ i in StageUltrafilter₃, ∃ x, P i x ∧ Q i x) (z : ∀ i, ∃ x, P i x) :
      ∃ x : ∀ i, X i, (∀ i, P i (x i)) ∧ ∀ᶠ i in StageUltrafilter₃, Q i (x i) := by
    choose x a b using fun i => show ∃ x, P i x ∧ ((∃ x, P i x ∧ Q i x) → Q i x) from (em _).elim (·.imp fun _ h => ⟨h.1, fun _ => h.2⟩)
      fun n : ¬ ∃ x, P i x ∧ Q i x => (z i).imp fun _ h => ⟨h, n.elim⟩
    exact ⟨x, a, h.mono b⟩
  obtain ⟨val, co, e⟩ := pick st fun i => ⟨0, 0, 0, map_zero _, rfl, fun _ => rfl⟩
  have h : CycleWithEigenfunctional (D.patchedFlagComplex x' ⊥ z) d (fun T => D.patchedOperatorEnd x' ⊥ T z) fun T => x' fun i => val i (T i) := ((isCo_pi co).tens x').hCo
  obtain ⟨c, l, car, iso⟩ := D.compare_ord ok' ae (.inl rfl) nb
  replace h := h.pull (iso.isHomotopyEquivalence_of_isog_of_isUnit (disc.isUnit.pow _)) (fun T => T) car
  rw [← same] at h
  obtain ⟨c, l, car, iso⟩ := D.change_sharp φ ok ae (.inl rfl) .ord fun i => (D.nonempty_baseChange_ordWild φ ok i).some
  refine scalar_eq D ok hV cen acts (fun a z => ae _ (z.mono fun i e => (congrArg (φ i) e).trans (map_zero _)))
    (h.pull (iso.isHomotopyEquivalence_of_isog_of_isUnit (by simp)) (D.push S φ) car) fun w hw b => ?_
  have off : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ a ∈ w, a.1 ∈ V ∧ D.pl a.1 0 ∉ D.lev S i.2 := (eventually_all_finite w.finite_toSet).2 fun a m =>
    Pat.eventually_stageUltrafilter_iff.2 <| .of_forall fun _ => (D.mem_lev S a.1).mono fun n e => ⟨(hw a m).1, hV _ (hw a m).1 n ▸ mt e.1 (hw a m).2⟩
  refine (h.htpy (T' := fun i => (w.map fun a => Oper.hecke D.X _ (D.pl a.1 0) a.2).prod * cond b (T' i) 1) (patchOp_htpy _ _ _ _ _ _ _ ae ?_ _)).trans
    (.trans (b := x' ((w.map fun a => t' a.1 a.2).prod * cond b θ' 1)) ((RingHom.sub_mem_ker_iff x').1 (ae _ ?_)) ?_)
  · filter_upwards [off, null] with i off null
    change (Oper.pushHom (φ i) le_rfl (_ * _) - _).Null
    rw [map_mul, Pi.list_prod_apply, map_list_prod, List.map_map, List.map_map,
      List.map_congr_left (g := fun a : F.Prime × ℕ => Oper.hecke D.X _ (D.pl a.1 0) a.2) fun a m => ?_, ← mul_sub, ← mul_one (_ * _)]
    · refine Oper.Null.sandwich ?_ _ _
      cases b
      · simpa only [cond_false, Pi.one_apply, map_one, sub_self] using Oper.null_zero
      · exact null
    · simp only [Function.comp, Num.hecke, hV _ (hw a m).1]
      exact Oper.push_hecke (φ i) le_rfl (D.isLev S _) (D.isLev S _) _ (off a m).2 _
  · filter_upwards [off, e] with i off e
    refine sub_eq_zero.2 ((e w off b).trans ?_)
    rw [Pi.mul_apply, Pi.list_prod_apply, List.map_map]; cases b <;> rfl
  · rw [map_mul, map_list_prod, List.map_map]
    exact congrArg₂ (List.prod · * ·) (List.map_congr_left fun a m => ht _ (hw a m).1 (hw a m).2 _) (by cases b <;> simp)

end ArtinAllFields.EF.MC.Interpolation₂
