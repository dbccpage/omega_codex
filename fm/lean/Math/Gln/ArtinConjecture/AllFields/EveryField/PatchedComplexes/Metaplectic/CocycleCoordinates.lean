import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Metaplectic.SemilocalCocycle
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Metaplectic.LocalComponents
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Metaplectic.TameExtension
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.Meta.MetaplecticWeights
open Ch _root_.ArtinAllFields.Cx Lc IdeleCharacterComponents Function Filter Topology
open ArtinSoluble.Z.K.Ad (val)
variable {q n N : ℕ} {K : Type} [Field K] [NumberField K] {σ : K} (S : Set (Pl K))

scoped instance instNontriviallyNormedFieldAdicCompletionRingOfIntegers (v : Pl K) : NontriviallyNormedField (v.adicCompletion K) where
  non_trivial := let ⟨a, ne, lt⟩ := ArtinSoluble.Z.K.Ad.exists_small v one_pos
    ⟨_, ((one_lt_inv₀ (norm_pos_iff.2 ((map_ne_zero (algebraMap K (v.adicCompletion K))).2 (by simpa)))).2 lt).trans_eq (norm_inv _).symm⟩

abbrev CompletionAt (v : S) : Type := v.1.adicCompletion K
def pr : GA K N →* ∀ v, GL (Fin N) (CompletionAt S v) := MonoidHom.pi fun v => evG v.1

variable {S}
theorem projection_rat_eq_completionEmbedding (γ : GeneralLinearOver K N) : pr S (rat γ) = io (CompletionAt S) γ := funext fun v => evalGL_rat v.1 γ

theorem dense_FS (fin : S.Finite) : DenseRange fun (x : K) v => algebraMap K (CompletionAt S v) x :=
  DenseRange.comp (g := fun (x : Af K) (v : S) => ev v.1 x) (Surjective.denseRange fun y =>
    ⟨⟨fun v => if h : v ∈ S then y ⟨v, h⟩ else 0, fin.eventually_cofinite_notMem.mono fun v n => by simp [n]⟩, funext fun v => dif_pos v.2⟩)
    ArtinSoluble.Z.K.Ad.denseRange_algebraMap (continuous_pi fun v => ArtinSoluble.Z.K.Ad.continuous_ev v.1)

theorem sq_pos (ne : q ≠ 0) (v : Pl K) : 0 < ‖(q : v.adicCompletion K)‖ ^ 2 :=
  pow_pos (norm_pos_iff.2 (by rwa [← map_natCast (algebraMap K _), map_ne_zero, Nat.cast_ne_zero])) 2

theorem levi_one {R : Type} [CommRing R] (x : GL (Fin 1) R) : levi (1, x) = dg (Pi.mulSingle (.last n) x.det) := by
  apply block_ext <;> simp [Matrix.one_apply, Matrix.diagonal_apply, (Fin.castSucc_ne_last _).symm]

theorem diag_mem {t : Fin N → (Af K)ˣ} (h : ∀ i, IsSUnit S (t i)) : part Sᶜ (diag t) ∈ cong 1 K N := by
  have k (t : Fin N → (Af K)ˣ) (h : ∀ i, IsSUnit S (t i)) (i j) : (part Sᶜ (diag t)).val i j ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K := fun v => by
    rw [part_diag, val_diag, Matrix.diagonal_apply, apply_ite (val v), valuation_part]
    split_ifs with _ m
    exacts [(h i v m).le, le_rfl, by simp]
  exact mem_cong_one.2 ⟨k t h, by simpa only [map_inv] using k t⁻¹ fun i v m => by rw [Pi.inv_apply, map_units_inv, h i v m, inv_one]⟩

theorem exists_near {ι : Type} [Fintype ι] [Nonempty ι] {F : ι → Type} [∀ v, NontriviallyNormedField (F v)] [∀ v, IsUltrametricDist (F v)] [∀ v, Algebra K (F v)]
    [∀ v, CompleteSpace (F v)] (pos : ∀ v, 0 < ‖(q : F v)‖ ^ 2) (d : DenseRange fun (x : K) v => algebraMap K (F v) x)
    {f : (∀ v, GL (Fin (n + 1)) (F v)) → ZMod q} (c : Continuous f) (a : ∀ v, GL (Fin n) (F v)) :
    ∃ γ : GeneralLinearOver K n, f (io F (levi (γ, 1))) = f (fun v => levi (a v, 1)) ∧ ∀ v, ∃ s, s ^ q = (a v).det / (io F γ v).det := by
  have c1 : Continuous fun (x : ∀ v, GL (Fin n) (F v)) v => levi (x v, 1) := by fun_prop
  have c2 : Continuous fun (x : ∀ v, GL (Fin n) (F v)) v => (a v).det / (x v).det := by simp only [div_eq_mul_inv]; fun_prop
  obtain ⟨γ, e, m⟩ := (denseRange_glEmbedding d).mem_nhds ((ev_eq c (c1.tendsto a)).and (((isOpen_powerSubgroup pos).preimage c2).eventually_mem fun v _ => ⟨1, by simp⟩))
  exact ⟨γ, .trans (congrArg f (funext fun v => (map_levi _ _).trans (by rw [map_one]; rfl))) e, fun v => m v trivial⟩

theorem exists_plain (rec : Recip K) (h : Ok q σ S) (ne : S.Nonempty) (w : Pl K → Fin (n + 1) → ℤ) (hw : ∀ v i, w v i = w v (.last n) → i = .last n) :
    ∃ k : GeneralLinearOver K (n + 1) → GA K (n + 1) → ZMod q, (∀ γ γ' a, k (γ * γ') a = k γ (rat γ' * a) + k γ' a) ∧ (∀ γ, IsLocallyConstant (k γ)) ∧
      (∀ u ∈ cong 1 K (n + 1), ∀ γ a, k γ (a * part Sᶜ u) = k γ a) ∧
      (∀ y, (∀ v ∈ S, ∃ t, InJ q (w v) t (evG v y).val ∨ InJ q (w v) t (evG v y)⁻¹.val) → ∀ γ a, k γ (a * part S y) = k γ a) ∧
      ∀ (A : Type) [AddCommGroup A] (f : ZMod q →+ A) (u : GeneralLinearOver K 1) (ψ : (Af K)ˣ →* Multiplicative A), (∀ x, ψ x ^ q = 1) → IsSUnit S (princ u.det) → IsClassFn S ψ →
        (∀ v ∉ S, f (lg q σ v u.det) = (ψ (unif v)).toAdd) → ∀ a : GA K n × GA K 1, f (k (levi (1, u)) (levi a)) = (ψ a.1.det).toAdd := by
  have fin := h.lev.finite
  have := fin.fintype
  have := ne.to_subtype
  have pos (v : S) := sq_pos h.odd.pos.ne' v.1
  obtain ⟨φ, T⟩ := exists_tame h n
  have van {x} (m : x ∈ (pw (CompletionAt S) q).comap (iu (CompletionAt S))) (y) : sym q σ S x y = 0 := rec q σ S h x y fun v k => evalUnits_princ v x ▸ m ⟨v, k⟩ trivial
  obtain ⟨κ, mul, ct, one, last, inv⟩ := exists_kappa (F := CompletionAt S) pos (dense_FS fin) h.odd (c := fun x y => φ x (rat y))
    ⟨fun x y z => by rw [T.mul, map_mul]; ring, fun x => by rw [map_one, T.one]⟩ T.last
    (fun s t m => by rw [← sub_eq_zero, T.comm, van (prod_mem fun i _ => m i), Finset.sum_eq_zero fun i _ => van (m i) _, sub_zero]) (w ·.1) (hw ·.1)
  refine ⟨fun γ a => φ γ a - κ γ (pr S a), fun γ γ' a => by simp only [T.mul, mul, (pr S).map_mul, projection_rat_eq_completionEmbedding]; ring, fun γ => .sub ?_ ?_,
    fun u m γ a => congrArg₂ _ (T.right _ _ _ (part_mem_cong _ (part_mem_cong _ m))) (congrArg _ (funext fun v => ?_)),
    fun y m γ a => congrArg₂ _ (T.right _ _ _ (by simp [part_part])) ?_, fun A _ f u ψ kill su cl res a => ?_⟩
  · refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
    have t : Tendsto (fun x : GA K (n + 1) => part Sᶜ (a⁻¹ * x)) (𝓝 a) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact (t.eventually_mem ((isOpen_cong (p := 1)).mem_nhds (Subgroup.one_mem _))).mono fun x m => by simpa using T.right γ a _ m
  · exact (IsLocallyConstant.iff_continuous _).2 ((ct γ).comp (continuous_pi fun v => continuous_evalGL v.1))
  · change evG v.1 _ = evG v.1 _; simp
  · rw [(pr S).map_mul, show pr S (part S y) = pr S y from funext fun v => (evalGL_part S v.1 y).trans (if_pos v.2)]
    exact inv _ (fun v => m v.1 v.2) _ _
  have off (a : GA K n × GA K 1) : f (φ (levi (1, u)) (levi a)) = (ψ (part Sᶜ a.1.det)).toAdd := by
    rw [levi_one, T.unit _ su, sum_parts fin cl, f.map_finsum_mem' ((finite_val a.1.det).subset fun v m e => m.2 (by simp only [ordAt_zero.2 e, zero_smul]))]
    exact finsum_mem_congr rfl fun v m => by rw [map_zsmul, res v m, part_unr cl m]
  replace last (x : GA K 1) (γ a) : κ γ (a * pr S (levi (1, x))) = κ γ a := by
    refine .trans (congrArg (fun y => κ γ (a * y)) (funext fun v => ?_)) (last (fun v => (evG v.1 x).det) γ a)
    refine (evalGL_levi v.1 _).trans ?_
    rw [map_one, levi_one]
    exact congrArg dg (funext fun i => by by_cases e : i = .last n <;> simp [e])
  obtain ⟨γ, e, m⟩ := exists_near (F := CompletionAt S) pos (dense_FS fin) (ct (levi (1, u))) (pr S a.1)
  have e1 : κ (levi (1, u)) (pr S (levi a)) = κ (levi (1, u)) (io (CompletionAt S) (levi (γ, 1))) := by
    rw [e, ← last a.2⁻¹, ← (pr S).map_mul, ← map_mul]
    exact congrArg _ (funext fun v => (evalGL_levi v.1 _).trans (by simp; rfl))
  have e2 : κ (levi (1, u)) (io (CompletionAt S) (levi (γ, 1))) = φ (levi (1, u)) (rat (levi (γ, 1))) := by
    have a := mul (levi (1, u)) (levi (γ, 1)) 1
    have b := mul (levi (γ, 1)) (levi (1, u)) 1
    have c := T.right (levi (γ, 1)) 1 (rat (levi (1, u))) (by
      rw [levi_one, rat, map_diagonalGL₅]
      refine diag_mem fun i => ?_
      rw [Pi.mulSingle_apply]; split_ifs; exacts [su, fun _ _ => by simp])
    have d := last (rat u) (levi (γ, 1)) 1
    have o := one u.det
    rw [← levi_one] at o
    rw [← projection_rat_eq_completionEmbedding] at b
    rw [rat_levi, map_one] at b c
    simp only [← levi.map_mul, Prod.mk_mul_mk, one_mul, mul_one, T.one] at a b c d
    linear_combination b - a - c + d + o
  have e3 : ψ (part S a.1.det) = ψ (part S (rat γ).det) := Multiplicative.toAdd.injective <| by
    rw [sum_parts fin cl S, sum_parts fin cl S]
    refine finsum_mem_congr rfl fun v k => ?_
    obtain ⟨s, e⟩ := m ⟨v, k⟩
    obtain ⟨s, rfl⟩ := ideleComponent_surjective v s
    rw [← projection_rat_eq_completionEmbedding, eq_div_iff_mul_eq'] at e
    rw [part_congr (y := s ^ q * (rat γ).det) (by rw [map_mul, map_pow, evalUnits_det, evalUnits_det]; exact e.symm), map_mul, map_mul, map_pow, map_pow, kill, one_mul]
  have e4 : ψ (rat γ).det = 1 := by rw [rat, Matrix.GeneralLinearGroup.map_det]; exact cls_princ cl _
  rw [← part_mul_compl S (rat γ).det, map_mul, ← e3] at e4
  rw [map_sub, e1, e2, rat_levi, off, off, ← toAdd_div, eq_inv_of_mul_eq_one_right e4, div_inv_eq_mul, mul_comm, ← map_mul, part_mul_compl]

end ArtinAllFields.EF.Sh.Meta.MetaplecticWeights
