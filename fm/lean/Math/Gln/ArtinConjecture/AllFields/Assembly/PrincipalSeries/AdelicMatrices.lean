import Gln.ArtinConjecture.AllFields.Assembly.Induction.FlagsLatticesDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Defs
import Gln.ArtinConjecture.AllFields.IwahoriLevel.IwahoriSubgroup
import Gln.ArtinConjecture.AllFields.IwahoriLevel.Completions
noncomputable section
open scoped Classical Pointwise
open ArithmeticGroupCohomology (localToAdelicGL localComponentGL)
open AdelicSymplecticBasics (Fv)
namespace ArtinAllFields.Top.PrincipalSeries₂
open Cx
variable {N : ℕ}

section Local
variable {F : Type} [NormedField F]

def Tri (b : GL (Fin N) F) (t : Fin N → Fˣ) : Prop := (∀ i j, j < i → b.val i j = 0) ∧ ∀ i, b.val i i = t i

theorem val_diag (t : Fin N → Fˣ) : (Loc.diag t).val = Matrix.diagonal fun i => (t i).val := rfl

theorem tri_iff {b : GL (Fin N) F} {t} : Tri b t ↔ ∀ i j, j ≤ i → b.val i j = (Loc.diag t).val i j := by
  refine ⟨fun h i j l => ?_, fun h => ⟨fun i j l => ?_, fun i => ?_⟩⟩
  · rcases l.eq_or_lt with rfl | l
    · simp [val_diag, h.2]
    · simp [val_diag, h.1 i j l, l.ne']
  · simp [h i j l.le, val_diag, l.ne']
  · simp [h i i le_rfl, val_diag]

theorem tri_one : Tri (1 : GL (Fin N) F) fun _ => 1 := ⟨fun _ _ l => Matrix.one_apply_ne l.ne', Matrix.one_apply_eq⟩

theorem Tri.inv {b : GL (Fin N) F} {t} (h : Tri b t) : Tri b⁻¹ t⁻¹ := by
  have := b.invertible
  have k (i j) (l : j < i) : b⁻¹.val i j = 0 := by
    rw [Matrix.coe_units_inv]; exact Matrix.blockTriangular_inv_of_blockTriangular (b := id) (fun i j => h.1 i j) l
  refine ⟨k, fun i => Units.eq_inv_of_mul_eq_one_right ?_⟩
  have e := congr_fun₂ b.inv_mul i i
  rwa [Matrix.mul_apply, Fintype.sum_eq_single i, h.2, Matrix.one_apply_eq] at e
  intro j ne
  rcases ne.lt_or_gt with l | l
  · rw [k _ _ l, zero_mul]
  · rw [h.1 _ _ l, mul_zero]

theorem diag_mem {t : Fin N → Fˣ} (h : ∀ i, ‖(t i).val‖ = 1) : Loc.diag t ∈ Loc.maxCompact (Fin N) F :=
  Subgroup.subset_closure fun i j => by
    rw [← map_inv, val_diag, val_diag]
    by_cases e : i = j <;> simp [e, h]

theorem val_perm (w : Equiv.Perm (Fin N)) (i j) : (Loc.perm w : GL _ F).val i j = if i = w j then 1 else 0 := rfl

theorem exists_tri [IsUltrametricDist F] [ProperSpace F] (hU : Loc.IsTame (Loc.units F)) (g : GL (Fin N) F) :
    ∃ b t, Tri b t ∧ g * b ∈ Loc.maxCompact (Fin N) F := by
  obtain ⟨a, ha, _, ⟨t, w, rfl⟩, n, hn, rfl⟩ := Loc.iwasawa hU g
  have e : Loc.diag t * Loc.perm w = Loc.perm w * Loc.diag (t ∘ w) := by
    ext i j
    by_cases e : i = w j <;> simp [val_diag, val_perm, e]
  have k : Tri (Loc.diag (t ∘ w) * n) (t ∘ w) := ⟨fun i j l => by simp [val_diag, hn.1 i j l], fun i => by simp [val_diag, hn.2]⟩
  have m : Loc.perm w ∈ Loc.maxCompact (Fin N) F := Subgroup.subset_closure fun i j => by
    rw [← map_inv, val_perm, val_perm]; split_ifs <;> simp
  exact ⟨_, _, k.inv, by rw [e]; simpa [mul_assoc] using mul_mem (Loc.iwahori_le_maxCompact hU ha) m⟩
end Local

variable {K : Type} [Field K] [NumberField K] {v w : Pl K} {T : Set (Pl K)}

def cu (v : Pl K) : (Af K)ˣ →* (Fv K v)ˣ := Units.map (ev v).toMonoidHom

theorem unitComponent_val₂ (x : (Af K)ˣ) : (cu v x).val = ev v x.val := rfl
theorem cmp_val (g : GA K N) (i j) : (localComponentGL v g).val i j = ev v (g.val i j) := rfl

theorem unitComponent_ext {x y : (Af K)ˣ} (h : ∀ v, cu v x = cu v y) : x = y := Units.ext (ArtinSoluble.Z.K.Ad.ev_ext fun v => congrArg Units.val (h v))

theorem cmp_ext {x y : GA K N} (h : ∀ v : Pl K, localComponentGL v x = localComponentGL v y) : x = y :=
  Units.ext (Matrix.ext fun i j => ArtinSoluble.Z.K.Ad.ev_ext fun v => by rw [← cmp_val, h, cmp_val])

theorem cmp_mix (a b : GA K N) : localComponentGL v (mix T (a, b)) = if v ∈ T then localComponentGL v a else localComponentGL v b := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  by_cases h : v ∈ T <;> simp [cmp_val, val_mix, ArtinSoluble.Z.K.Ad.ev_idem, h]

theorem cmp_part (a : GA K N) : localComponentGL v (part T a) = if v ∈ T then localComponentGL v a else 1 := (cmp_mix a 1).trans (by rw [map_one])

theorem unitComponent_part (a : (Af K)ˣ) : cu v (part T a) = if v ∈ T then cu v a else 1 := by
  refine Units.ext ?_
  by_cases h : v ∈ T <;> simp [unitComponent_val₂, part, val_mix, ArtinSoluble.Z.K.Ad.ev_idem, h]

theorem cmp_loc_self {ι : Type} [Fintype ι] [DecidableEq ι] (g : GL ι (Fv K v)) : localComponentGL v (localToAdelicGL v g) = g :=
  Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self _ _ _)

theorem cmp_loc_ne {ι : Type} [Fintype ι] [DecidableEq ι] (h : w ≠ v) (g : GL ι (Fv K v)) : localComponentGL w (localToAdelicGL v g) = 1 :=
  Eq.trans (b := localComponentGL w 1) (Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_ne h _ _)) (localComponentGL w).map_one

theorem cmp_diag (t : Fin N → (Af K)ˣ) : localComponentGL v (diag t) = Loc.diag fun i => cu v (t i) :=
  Units.ext (Matrix.diagonal_map (map_zero (ev v)))

theorem part_mul_compl (T : Set (Pl K)) (a : GA K N) : part T a * part Tᶜ a = a :=
  cmp_ext fun v => by by_cases h : v ∈ T <;> simp [cmp_part, h]

theorem exists_cmp (S : Finset (Pl K)) (b : ∀ v : Pl K, GL (Fin N) (Fv K v)) : ∃ h : GA K N, ∀ v, localComponentGL v h = if v ∈ S then b v else 1 := by
  induction S using Finset.induction with
  | empty => exact ⟨1, by simp⟩
  | insert w S n ih =>
    obtain ⟨h, e⟩ := ih
    refine ⟨localToAdelicGL w (b w) * h, fun v => ?_⟩
    rcases eq_or_ne v w with rfl | c
    · simp [cmp_loc_self, e, n]
    · simp [cmp_loc_ne c, e, c]

theorem continuous_mix : Continuous (mix T : GA K N × GA K N → GA K N) :=
  Continuous.of_coeHom_comp (((Units.continuous_val.comp continuous_fst).const_smul (idem T)).add
    ((Units.continuous_val.comp continuous_snd).const_smul (idem Tᶜ)))

theorem continuous_part : Continuous (part T : GA K N → GA K N) := continuous_mix.comp (continuous_id.prodMk continuous_const)

theorem continuous_nat {p} (X : Side p K) : Continuous (X.nat : GA K N → GA K N) :=
  continuous_mix.comp ((Continuous.of_coeHom_comp (f := contra) Units.continuous_coe_inv.matrix_transpose).prodMk continuous_id)

variable (K N) in
def MaximalCompactSubgroup : Subgroup (GA K N) := (Matrix.GeneralLinearGroup.map (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K).subtype).range

theorem mem_maximalCompactSubgroup_iff {g : GA K N} : g ∈ MaximalCompactSubgroup N K ↔ ∀ v : Pl K, localComponentGL v g ∈ Loc.maxCompact (Fin N) (Fv K v) := by
  simp only [Loc.mem_maxCompact, Loc.IwahoriCompletions.norm_le_one]
  constructor
  · rintro ⟨g, rfl⟩ v i j
    exact ⟨(g.val i j).2 v, (g⁻¹.val i j).2 v⟩
  · intro h
    have inj : Function.Injective ((ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K).subtype.mapMatrix (m := Fin N)) := Matrix.map_injective Subtype.val_injective
    refine ⟨⟨.of fun i j => ⟨g.val i j, fun v => (h v i j).1⟩, .of fun i j => ⟨g⁻¹.val i j, fun v => (h v i j).2⟩, inj ?_, inj ?_⟩, Units.ext rfl⟩ <;>
      rw [map_mul, map_one]
    exacts [g.mul_inv, g.inv_mul]

theorem isCompact_maximalCompactSubgroup : IsCompact (MaximalCompactSubgroup N K : Set (GA K N)) := by
  have : CompactSpace (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K) := isCompact_iff_compactSpace.1 ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles
  have : CompactSpace (Matrix (Fin N) (Fin N) (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K)) := inferInstanceAs (CompactSpace (_ → _ → _))
  exact isCompact_range (Continuous.units_map _ (continuous_id.matrix_map continuous_subtype_val))

theorem cong_le (p : ℕ) : cong p K N ≤ MaximalCompactSubgroup N K := Subgroup.map_le_range _ _

theorem mem_cong {p : ℕ} (hp : p ≠ 0) {g : GA K N} (h : g ∈ MaximalCompactSubgroup N K) (e : ∀ v ∈ wild p K, localComponentGL v g = 1) : g ∈ cong p K N := by
  obtain ⟨g, rfl⟩ := h
  have k (x : ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K) (z : ∀ v ∈ wild p K, ev v x.1 = 0) : (p : ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K) ∣ x := by
    refine ⟨⟨algebraMap K _ (p : K)⁻¹ * x.1, fun v => ?_⟩, Subtype.ext ?_⟩
    · rw [map_mul]
      by_cases c : v ∈ wild p K
      · simp [ArtinSoluble.Z.K.Ad.val_eq x.1, z v c]
      · have : v.valuation K p = 1 := by
          simpa using (v.valuation_of_algebraMap (K := K) (p : NumberField.RingOfIntegers K)).trans (v.intValuation_eq_one_iff.2 c)
        rw [ArtinSoluble.Z.K.Ad.val_alg, map_inv₀, this, inv_one, one_mul]; exact x.2 v
    · change x.1 = p * (_ * _)
      rw [← mul_assoc, ← map_natCast (algebraMap K (Af K)), ← map_mul, mul_inv_cancel₀ (by simpa), map_one, one_mul]
  refine ⟨g, MonoidHom.mem_ker.2 (Eq.trans (Units.ext (Matrix.ext fun i j => ?_)) (map_one (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk _)))), rfl⟩
  refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (k _ fun v c => (map_sub _ _ _).trans (sub_eq_zero.2 ?_)))
  exact congrArg (fun x : GL (Fin N) (Fv K v) => x.val i j)
    ((e v c).trans ((localComponentGL v).comp (Matrix.GeneralLinearGroup.map (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K).subtype)).map_one.symm)

theorem part_single (g : GA K N) : part {v} g = localToAdelicGL v (localComponentGL v g) := cmp_ext fun w => by
  rcases eq_or_ne w v with rfl | c
  · simp [cmp_loc_self, cmp_part]
  · simp [cmp_loc_ne c, cmp_part, c]

theorem loc_mem {g} (h : g ∈ Loc.maxCompact (Fin N) (Fv K v)) : localToAdelicGL v g ∈ MaximalCompactSubgroup N K := mem_maximalCompactSubgroup_iff.2 fun w => by
  rcases eq_or_ne w v with rfl | c
  · rwa [cmp_loc_self]
  · simp [cmp_loc_ne c]

theorem map_cong_one (v : Pl K) : (cong 1 K N).map (part {v}) = (Loc.maxCompact (Fin N) (Fv K v)).map (localToAdelicGL v) := by
  refine le_antisymm ?_ ?_ <;> rintro _ ⟨g, h, rfl⟩
  · exact ⟨_, mem_maximalCompactSubgroup_iff.1 (cong_le 1 h) v, (part_single g).symm⟩
  · exact ⟨_, mem_cong one_ne_zero (loc_mem h) fun w c => (w.isPrime.one_notMem (by simpa [wild] using c)).elim,
      by rw [part_single, cmp_loc_self]⟩

theorem finsum_orbit {G G' M : Type} [Group G] [Group G'] [AddCommGroup M] {j : G →* G'} (inj : Function.Injective j) {J : Subgroup G} (g : G)
    (f : G' → M) (hf : ∀ k ∈ J, ∀ a, f (a * j k) = f a) :
    ∑ᶠ y ∈ MulAction.orbit J (g : G ⧸ J), f (j y.out) = ∑ᶠ x ∈ MulAction.orbit (J.map j) (j g : G' ⧸ J.map j), f x.out := by
  have e (a b : G) : (j a : G' ⧸ J.map j) = j b ↔ (a : G ⧸ J) = b := by
    rw [QuotientGroup.eq, QuotientGroup.eq, ← map_inv, ← map_mul, Subgroup.mem_map_iff_mem inj]
  have s (k : J) : (j (k • (g : G ⧸ J)).out : G' ⧸ J.map j) = (j k * j g : G') := by rw [← map_mul, e]; exact Quotient.out_eq _
  refine finsum_mem_eq_of_bijOn (fun y => (j y.out : G' ⧸ J.map j)) ⟨?_, fun a _ b _ h => by simpa using (e _ _).1 h, ?_⟩ fun y _ => ?_
  · rintro _ ⟨k, rfl⟩; exact ⟨⟨_, k, k.2, rfl⟩, (s k).symm⟩
  · rintro _ ⟨⟨_, k, h, rfl⟩, rfl⟩; exact ⟨_, ⟨⟨k, h⟩, rfl⟩, s _⟩
  · obtain ⟨⟨_, k, h, rfl⟩, e⟩ := QuotientGroup.mk_out_eq_mul (J.map j) (j y.out)
    rw [e, hf k h]

theorem hecke_eq {M : Type} [AddCommGroup M] (i : Fin N) {f : GA K N → M}
    (hf : ∀ k ∈ Loc.maxCompact (Fin N) (Fv K v), ∀ a, f (a * localToAdelicGL v k) = f a) : hecke v i f = heckeT v (i + 1) f := by
  have u : Loc.IsUniformizer (cu v (unif v)) := Loc.isUniformizer_of_valued v <| by
    rw [unif, unitComponent_part, if_pos (Set.mem_singleton v)]
    refine (ArtinSoluble.Z.K.Ad.val_alg _).trans (Classical.epsilon_spec (p := fun x : Kˣ => v.valuation K x = WithZero.exp (-1)) ?_)
    obtain ⟨x, h⟩ := v.valuation_exists_uniformizer K
    exact ⟨.mk0 x fun e => WithZero.exp_ne_zero (h.symm.trans (by simp [e])), h⟩
  have u' : Loc.IsUniformizer (Classical.epsilon (Loc.IsUniformizer (F := Fv K v))) := Classical.epsilon_spec (Loc.exists_isUniformizer v)
  have e : (diag fun j : Fin N => if j.1 < i + 1 then (unif v)⁻¹ else 1) = localToAdelicGL v (Loc.diag (Loc.onSet (cu v (unif v)) (Finset.Iic i)))⁻¹ := by
    refine cmp_ext fun w => ?_
    rcases eq_or_ne w v with rfl | c
    · rw [cmp_loc_self, cmp_diag, ← map_inv]
      refine congrArg _ (funext fun j => ?_)
      by_cases l : j ≤ i <;> simp [Loc.onSet, Nat.lt_succ_iff, l]
    · rw [cmp_loc_ne c, cmp_diag, ← Loc.diag.map_one]
      refine congrArg _ (funext fun j => ?_)
      split_ifs <;> simp [unif, unitComponent_part, c]
  have q : (((Loc.diag (Loc.onSet (Classical.epsilon Loc.IsUniformizer) (Finset.Iic i)))⁻¹ : GL (Fin N) (Fv K v)) :
      GL (Fin N) (Fv K v) ⧸ Loc.maxCompact (Fin N) (Fv K v)) = ((Loc.diag (Loc.onSet (cu v (unif v)) (Finset.Iic i)))⁻¹ : GL _ _) := by
    rw [QuotientGroup.eq, inv_inv, ← map_inv, ← map_mul]
    refine diag_mem fun j => ?_
    by_cases l : j ≤ i <;> simp [Loc.onSet, l, le_antisymm (u.2 _ u'.1) (u'.2 _ u.1)]
  funext a
  have key {G G' : Type} [Group G] [Group G'] {j : G →* G'} (inj : Function.Injective j) {J : Subgroup G} {J' : Subgroup G'}
      (hJ : J' = J.map j) (g : G) (φ : G' → M) (hφ : ∀ k ∈ J, ∀ a, φ (a * j k) = φ a) :
      ∑ᶠ y ∈ MulAction.orbit J (g : G ⧸ J), φ (j y.out) = ∑ᶠ x ∈ MulAction.orbit J' (j g : G' ⧸ J'), φ x.out := by
    subst hJ; exact finsum_orbit inj g φ hφ
  rw [hecke, heckeT, if_pos (show i.1 + 1 ≤ N from i.2), e, q]
  exact key (Function.LeftInverse.injective cmp_loc_self) (map_cong_one v) _ (fun x => f (a * x)) fun k h x => by simp only [← mul_assoc, hf k h]

end ArtinAllFields.Top.PrincipalSeries₂
