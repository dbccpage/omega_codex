import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Layers.ChangeOfCoefficients
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.LayerDefs
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.TruncatedHomology
noncomputable section
namespace ArtinAllFields.Tr.IwasawaLayers
open ArtinSoluble Iwasawa IsLocalRing Function Classical

section
variable {A X : Type} [CommRing A] [AddCommGroup X] [Module A X]
open LinearMap in
theorem artinian_of_nil (s : Finset A) (nil : ∀ a ∈ s, ∀ x : X, ∃ n : ℕ, a ^ n • x = 0) (M : Submodule A X) [IsArtinian A M]
    (h : ∀ x, (∀ a ∈ s, a • x = 0) → x ∈ M) : IsArtinian A X := by
  induction s using Finset.induction generalizing X with
  | empty => exact isArtinian_of_surjective _ M.subtype fun x => ⟨⟨x, h x (by simp)⟩, rfl⟩
  | insert a s _ ih =>
    simp only [Finset.forall_mem_insert] at nil h
    let Z := ker (lsmul A X a)
    have : IsArtinian A (M.comap Z.subtype) :=
      isArtinian_of_injective (Z.subtype.submoduleComap M) fun _ _ e => Subtype.ext (Subtype.ext (congrArg (·.1) e :))
    have := ih (X := Z) (fun b m x => (nil.2 b m x).imp fun _ => Subtype.ext) (M.comap Z.subtype)
      fun x H => h x ⟨x.2, fun b m => congrArg Subtype.val (H b m)⟩
    refine monotone_stabilizes_iff_artinian.1 fun f => ?_
    let N (k) : Submodule A X := f k
    let B (i k : ℕ) := ((N k).map (lsmul A X (a ^ i))).comap Z.subtype
    have anti {i i' k k'} (hi : i ≤ i') (hk : k ≤ k') : B i' k' ≤ B i k := Submodule.comap_mono (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨a ^ (i' - i) • x, (N k).smul_mem _ ((show N k' ≤ N k from f.mono hk) hx), by simp [smul_smul, pow_sub_mul_pow a hi]⟩)
    obtain ⟨_, ⟨⟨i₀, k₀⟩, rfl⟩, min⟩ := IsArtinian.set_has_minimal _ (Set.range_nonempty (uncurry B))
    have far {i k} (hi : i₀ ≤ i) (hk : k₀ ≤ k) : B i k = B i₀ k₀ := (anti hi hk).eq_of_not_lt (min _ ⟨(i, k), rfl⟩)
    choose t ht using fun i => IsArtinian.monotone_stabilizes (R := A) (M := Z) ⟨B i, fun _ _ => anti le_rfl⟩
    obtain ⟨k, h0, hk⟩ : ∃ k, k₀ ≤ k ∧ ∀ i < i₀, t i ≤ k :=
      ⟨k₀ ⊔ (Finset.range i₀).sup t, le_sup_left, fun i h => le_sup_of_le_right (Finset.le_sup (by simpa))⟩
    refine ⟨k, fun m le => (f.mono le).antisymm (show N k ≤ N m from fun x hx => ?_)⟩
    have eq (i) : B i k = B i m := (le_or_gt i₀ i).elim (fun h => (far h h0).trans (far h (h0.trans le)).symm)
      fun h => (ht i k (hk i h)).symm.trans (ht i m ((hk i h).trans le))
    obtain ⟨n, hn⟩ := nil.1 x
    induction n generalizing x with
    | zero => rw [pow_zero, one_smul] at hn; simp [hn]
    | succ n ih =>
      obtain ⟨y, hy, e⟩ := (eq n).le (x := ⟨a ^ n • x, by rwa [pow_succ', mul_smul] at hn⟩) ⟨x, hx, rfl⟩
      exact ((N m).sub_mem_iff_left hy).1 (ih _ (sub_mem hx ((show N m ≤ N k from f.mono le) hy)) (by rw [smul_sub]; exact sub_eq_zero.2 e.symm))

def periods {G R : Type} [Group G] (f : G → R) : Subgroup G where
  carrier := {g | ∀ x, f (g * x) = f x}
  one_mem' := by simp
  mul_mem' a b x := by rw [mul_assoc, a, b]
  inv_mem' a x := by rw [← a, mul_inv_cancel_left]

theorem dvd_sum {G : Type} [CommGroup G] [Fintype G] {f : G → A} {g : G} (h : g ∈ periods f) : (orderOf g : A) ∣ ∑ x, f x := by
  obtain ⟨T, c, -⟩ := (periods f).exists_isComplement_right 1
  rw [← Function.Bijective.sum_comp c, Fintype.sum_congr _ (fun x => f x.2) fun x => x.1.2 _, Fintype.sum_prod_type]
  simpa using (Nat.cast_dvd_cast (α := A) ((periods f).orderOf_dvd_natCard h)).mul_right _
end

variable {p j : ℕ} [Fact p.Prime] {W R Γ : Type} [CommRing W] [PComplete p W] [CommRing R] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]
  {φ : W →+* R} {L s : Set Γ} {E : ModuleCat.{0} (Iwasawa W Γ)}

theorem reg_aug (hj : (p : W) ^ j = 0) (π : Γ →ₜ* Multiplicative ℤ_[p]) (hs : ∀ g ∈ s, π g = 1) {g : Γ} (hg : π g ≠ 1) :
    Reg (augIdeal W s) (of W g - 1) := fun x hx => mem_augIdeal_iff.2 fun U hU => by
  obtain ⟨a, ha⟩ := IsFiniteZpModule.pow_mem U g
  have pp : p.Prime := Fact.out
  obtain ⟨V', hV⟩ := not_forall.1 (mt (IsFiniteZpModule.eq_one (g := π ((g ^ p ^ a) ^ p ^ j))) fun e => hg (by
    simpa [pp.ne_zero] using congrArg Multiplicative.toAdd e))
  obtain ⟨V, le, sV, hV⟩ : ∃ V ≤ U, s ⊆ V ∧ (g ^ p ^ a) ^ p ^ j ∉ V := ⟨U ⊓ V'.comap π.toMonoidHom π.continuous, inf_le_left,
    fun g m => ⟨hU m, show π g ∈ V' from hs g m ▸ V'.one_mem⟩, fun h => hV h.2⟩
  have inv := mem_augIdeal_iff.1 (Ideal.mem_of_dvd _ (mul_dvd_mul_right (sub_one_dvd_pow_sub_one _ (p ^ a)) x) hx) V sV
  rw [← map_pow, sub_one_mul, map_sub, sub_eq_zero, map_mul, proj_of] at inv
  generalize g ^ p ^ a = h at ha hV inv
  let _ := Fintype.ofFinite (Γ ⧸ V.toSubgroup)
  let q := QuotientGroup.map V.toSubgroup U.toSubgroup (.id Γ) le
  have sum (y : Level W V) (u) : (transition W le y).coeff u = ∑ v, y.coeff v * if q v = u then 1 else 0 := by
    induction y using Level.induction with
    | add _ _ a b => simp only [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, a, b, add_mul, Finset.sum_add_distrib]
    | single g w => rw [Fintype.sum_eq_single (g : Γ ⧸ V.toSubgroup) fun v ne => by simp [ne]]; simp [show q g = g from rfl, Finsupp.single_apply]
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.1 (IsFiniteZpModule.isPGroup V) h
  have : (orderOf (h : Γ ⧸ V.toSubgroup) : W) = 0 := by
    rw [hk, Nat.cast_pow]
    exact pow_eq_zero_of_le (le_of_not_ge fun le => hV ((QuotientGroup.eq_one_iff (N := V.toSubgroup) _).1
      (orderOf_dvd_iff_pow_eq_one.1 (hk ▸ pow_dvd_pow p le : orderOf (h : Γ ⧸ V.toSubgroup) ∣ _)))) hj
  ext u
  rw [← transition_proj le, sum]
  refine zero_dvd_iff.1 (this.symm.dvd.trans (dvd_sum fun v => ?_))
  rw [q.map_mul, show q h = 1 from (QuotientGroup.eq_one_iff _).2 ha, one_mul]
  congr 1
  conv_lhs => rw [← inv]
  simp

variable (hφ : IsTrunc φ p j)
include hφ

theorem pow_zero' : (p : R) ^ j = 0 := by simpa using hφ.ker.ge (Ideal.mem_span_singleton_self _)
theorem sup_eq (s : Set Γ) : .span {(p : Iwasawa W Γ) ^ j} ⊔ augIdeal W s = (augIdeal R s).comap (mapCoeff Γ φ) := by
  rw [← map_aug φ, Ideal.comap_map_of_surjective' _ (mapCoeff_surjective hφ.surjective), ker_mapCoeff _ (hφ.ker ▸ Submodule.fg_span_singleton _), hφ.ker]
  simp [Ideal.map_span, sup_comm]

theorem reg_sup (π : Γ →ₜ* Multiplicative ℤ_[p]) (hs : ∀ g ∈ s, π g = 1) {g : Γ} (hg : π g ≠ 1) :
    Reg (.span {(p : Iwasawa W Γ) ^ j} ⊔ augIdeal W s) (of W g - 1) := by
  have : PComplete p R := .of_isNilpotent ⟨j, pow_zero' hφ⟩
  rw [sup_eq hφ]
  exact fun x h => reg_aug (pow_zero' hφ) π hs hg _ (by simpa using h)

theorem seq_free {r : ℕ} {u : Fin r → Γ} (hu : IsFreeFamily p u) : Seq (.span {(p : Iwasawa W Γ) ^ j}) (.ofFn fun i => of W (u i) - 1) := by
  induction r with
  | zero => simp [Seq]
  | succ r ih =>
    rw [List.ofFn_succ', List.concat_eq_append, seq_append, ofList_aug]
    obtain ⟨π, a, b⟩ := hu (.last r)
    exact ⟨ih fun i => (hu i.castSucc).imp fun _ h => ⟨h.1, fun k ne => h.2 _ (by simpa)⟩,
      reg_sup hφ π (Set.forall_mem_range.2 fun i => b _ (by simp)) (by simp [a]), trivial⟩

omit hφ

variable (φ L) in
structure Model (e : E →+ (Γ → R)) : Prop where
  inj : Injective e
  range : ∀ f, f ∈ Set.range e ↔ ∃ U : OpenSubgroup Γ, L ⊆ U ∧ ∀ g ∈ U, ∀ x, f (g * x) = f x
  alg : ∀ w v x, e (algebraMap W (Iwasawa W Γ) w • v) x = φ w * e v x
  of : ∀ g v x, e (of W g • v) x = e v (g * x)

include p

theorem exists_model (h : IsFunctions φ L E) : ∃ e : E →+ _, Model φ L e := by
  obtain ⟨e, inj, r, H⟩ := h
  refine ⟨e, inj, fun f => ?_, fun w v x => by simpa using H w 1 x v, fun g v x => by simpa using H 1 g x v⟩
  rw [r]
  refine ⟨fun ⟨c, l⟩ => ⟨⟨periods f, ?_⟩, l, fun _ h => h⟩, fun ⟨U, l, h⟩ => ⟨(IsLocallyConstant.iff_exists_open _).2 fun x =>
    ⟨_, U.isOpen.preimage (continuous_mul_const x⁻¹), by simp, fun y m => by simpa using h _ m x⟩, fun g m => h g (l m)⟩⟩
  have := (isClosedMap_fst_of_compactSpace _ (((c.comp_continuous continuous_mul).sub (c.comp_continuous continuous_snd)).isOpen_fiber 0).isClosed_compl).isOpen_compl
  convert this using 1; ext; simp [periods, sub_eq_zero]

namespace Model
variable {e : E →+ (Γ → R)} (m : Model φ L e)
include m hφ

theorem exists_ind {U : OpenSubgroup Γ} (hU : L ⊆ U) : ∃ v : E, (∀ x, e v x = if x ∈ U then 1 else 0) ∧
    (∀ a, a • v = 0 ↔ a ∈ .span {(p : Iwasawa W Γ) ^ j} ⊔ augIdeal W (U : Set Γ)) ∧
    ∀ y, (∀ g ∈ U, ∀ x, e y (g * x) = e y x) → ∃ a : Iwasawa W Γ, a • v = y := by
  have : PComplete p R := .of_isNilpotent ⟨j, pow_zero' hφ⟩
  obtain ⟨v, hv⟩ := (m.range fun x => if x ∈ U then 1 else 0).2 ⟨U, hU, fun g h x => by simp [mul_mem_cancel_left h]⟩
  have kill : augIdeal W (U : Set Γ) ≤ Ideal.torsionOf _ _ v := augIdeal_le.2 fun g h => (Ideal.mem_torsionOf_iff ..).2
    (m.inj (funext fun x => by simp [sub_smul, m.of, hv, mul_mem_cancel_left (SetLike.mem_coe.1 h)]))
  have key (a : Iwasawa W Γ) (x) : e (a • v) x = (proj U (mapCoeff Γ φ a)).coeff (↑x)⁻¹ := by
    rw [coeff_proj_mapCoeff]
    suffices ∃ b, proj U b = proj U a ∧ e (b • v) x = φ ((proj U a).coeff (↑x)⁻¹) by
      obtain ⟨b, h, H⟩ := this
      have : (b - a) • v = 0 := kill (x := b - a) ((ker_proj U).le (by simp [h]))
      rwa [sub_eq_zero.1 ((sub_smul ..).symm.trans this)] at H
    induction proj U a using Level.induction with
    | add _ _ a b => obtain ⟨a, rfl, ha⟩ := a; obtain ⟨b, rfl, hb⟩ := b; exact ⟨a + b, by simp [add_smul, ha, hb]⟩
    | single g w =>
      refine ⟨algebraMap _ _ w * Iwasawa.of W g, by simp, ?_⟩
      rw [mul_smul, m.alg, m.of, hv]
      simp [Finsupp.single_apply, apply_ite φ, eq_inv_iff_mul_eq_one, ← QuotientGroup.mk_mul]
  refine ⟨v, congrFun hv, fun a => ?_, fun y hy => ?_⟩
  · rw [sup_eq hφ, ← ker_proj, Ideal.mem_comap, RingHom.mem_ker]
    refine ⟨fun h => ?_, fun h => m.inj (funext fun x => by rw [key, h]; simp)⟩
    ext x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    simpa [h] using (key a x⁻¹).symm
  · refine ((proj_surjective U).comp (mapCoeff_surjective hφ.surjective)
      (.ofCoeff (Finsupp.equivFunOnFinite.symm fun q => e y q⁻¹.out))).imp fun a ha => m.inj (funext fun x => ?_)
    obtain ⟨g, hg⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup x
    rw [key, show proj U (mapCoeff Γ φ a) = _ from ha]
    simpa [hg, mul_comm] using hy g g.2 x

variable [IsLocalRing W] [IsNoetherianRing W] (max : maximalIdeal W = .span {(p : W)})
include max

theorem kills : Kills (fun n => augIdeal W L ⊔ maximalIdeal _ ^ n) E := fun y => by
  obtain ⟨U, hU, inv⟩ := (m.range _).1 ⟨y, rfl⟩
  obtain ⟨v, -, ann, gen⟩ := m.exists_ind hφ hU
  obtain ⟨b, rfl⟩ := gen y inv
  set K := .span {(p : Iwasawa W Γ) ^ j} ⊔ augIdeal W (U : Set Γ)
  have hp : ↑p ∈ K.radical := ⟨j, Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)⟩
  have hg (g) (h : g ∈ U) : Iwasawa.of W g - 1 ∈ K := Ideal.mem_sup_right (of_sub_one_mem_augIdeal h)
  have : maximalIdeal _ ≤ K.radical := maximalIdeal_eq.le.trans (sup_le (by simpa [max, Ideal.map_span]) (augIdeal_le.2 fun g _ =>
    let ⟨n, h⟩ := IsFiniteZpModule.pow_mem U g
    K.radical_idem.le (sub_one_mem_radical_of_pow Fact.out hp (n := n) (Ideal.le_radical (by simpa using hg _ h)))))
  exact (Ideal.exists_pow_le_of_le_radical_of_fg this (IsNoetherian.noetherian _)).imp fun n le a ha => by
    rw [smul_comm, (ann a).2 (sup_le (augIdeal_le.2 fun g h => hg g (hU h)) le ha), smul_zero]

theorem nil {a : Iwasawa W Γ} (h : a ∈ maximalIdeal _) (x : E) : ∃ n : ℕ, a ^ n • x = 0 :=
  (m.kills hφ max x).imp fun n H => H _ (Ideal.mem_sup_right (Ideal.pow_mem_pow h n))

theorem artinian : IsArtinian (Iwasawa W Γ) E := by
  obtain ⟨s, hs⟩ : (maximalIdeal (Iwasawa W Γ)).FG := IsNoetherian.noetherian _
  obtain ⟨v, -, -, gen⟩ := m.exists_ind hφ (U := ⊤) (by simp)
  let M := Submodule.torsionBySet (Iwasawa W Γ) E (maximalIdeal (Iwasawa W Γ))
  have : Module.Finite (Iwasawa W Γ) M := .of_fg ((Submodule.fg_span_singleton v).of_le fun y hy => Submodule.mem_span_singleton.2 (gen y fun g _ x => by
    have := (Submodule.mem_torsionBySet_iff _ _).1 hy ⟨_, of_mem_max g⟩
    rw [sub_smul, one_smul, sub_eq_zero] at this
    rw [← m.of, this]))
  let _ := Ideal.Quotient.field (maximalIdeal (Iwasawa W Γ))
  have : Module.Finite (_ ⧸ maximalIdeal (Iwasawa W Γ)) M := .of_restrictScalars_finite (Iwasawa W Γ) _ _
  have : IsArtinian (Iwasawa W Γ) M := isArtinian_of_surjective_algebraMap (R := _ ⧸ maximalIdeal (Iwasawa W Γ)) Ideal.Quotient.mk_surjective
  exact artinian_of_nil s (fun a h => m.nil hφ max (hs ▸ Ideal.subset_span h)) M fun x h =>
    (Submodule.mem_torsionBySet_iff _ _).2 fun a => (Ideal.span_le (I := Ideal.torsionOf _ _ x)).2 h (hs.ge a.2)

end Model
end ArtinAllFields.Tr.IwasawaLayers
