import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.WeightSupport
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.IntegralTensorModel
noncomputable section
namespace ArtinSoluble.X.ChangeOfWeight₂
open ArtinGalois.Fam ArtinGaloisProofs.NormalizedDiagonalPreservesLattice Filter Topology
open ArtinGaloisProofs.LatticeIntegralStability (IsIntegralUnitOver)
variable {L : Type} [NontriviallyNormedField L] {n m m₀ r k : ℕ} {l : Fin n} {e : ℤ} {O : Subring L}

def mk : ((Fin m → Fin n) → L) →ₗ[L] TensorPowerDetModel L n m := Fintype.linearCombination L StandardTensor
@[simp] theorem co_mk (d) (f : (Fin m → Fin n) → L) : co d (mk f) = f d := by simp [mk, Fintype.linearCombination_apply, co_Et]
theorem co_ext {x y : TensorPowerDetModel L n m} (h : ∀ d, co d x = co d y) : x = y := by rw [expand x, expand y]; simp only [h]

theorem closed {S : Submodule L (TensorPowerDetModel L n m)} (f : L → (Fin m → Fin n) → L) (c : Continuous f) (h : ∀ᶠ t in 𝓝[≠] 0, mk (f t) ∈ S) : mk (f 0) ∈ S :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S _).1 fun φ m => tendsto_nhds_unique
    ((((φ ∘ₗ mk).continuous_on_pi.comp c).tendsto 0).mono_left nhdsWithin_le_nhds)
    (tendsto_nhds_of_eventually_eq (h.mono fun _ => (Submodule.mem_dualAnnihilator φ).1 m _))

def sl (J : Fin r → Fin n) : TensorPowerDetModel L n (m + r) →ₗ[L] TensorPowerDetModel L n m := mk ∘ₗ .pi fun I => co (Fin.append I J)
variable (l r) in
def up : TensorPowerDetModel L n m →ₗ[L] TensorPowerDetModel L n (m + r) := mk ∘ₗ .pi fun d => if (fun q => d (.natAdd m q)) = fun _ => l then co fun q => d (.castAdd r q) else 0
variable (k l e) in
def zt (t : L) : TensorPowerDetModel L n m →ₗ[L] TensorPowerDetModel L n m := mk ∘ₗ .pi fun d => t ^ (wt k l d - e).toNat • co d
theorem co_sl (I J) (x : TensorPowerDetModel L n (m + r)) : co I (sl J x) = co (Fin.append I J) x := co_mk ..
theorem coord_torusContraction (d t) (x : TensorPowerDetModel L n m) : co d (zt k l e t x) = t ^ (wt k l d - e).toNat * co d x := co_mk ..
theorem sl_ext {x y : TensorPowerDetModel L n (m + r)} (h : ∀ J, sl J x = sl J y) : x = y :=
  co_ext fun d => by rw [← Fin.append_castAdd_natAdd (f := d), ← co_sl, h, co_sl]
theorem sl_up (J) (x : TensorPowerDetModel L n m) : sl J (up r l x) = if J = fun _ => l then x else 0 := co_ext fun I => by split_ifs with h <;> simp [co_sl, up, h]

theorem sl_rep (J g) (x : TensorPowerDetModel L n (m + r)) : sl J (tensorPowerDetRep L n _ k g x) = ∑ K, (∏ q, g.1 (J q) (K q)) • tensorPowerDetRep L n m k g (sl K x) := co_ext fun I => by
  simp only [co_sl, co_rep, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  rw [← (Fin.appendEquiv m r).sum_comp, Fintype.sum_prod_type_right]
  refine Fintype.sum_congr _ _ fun a => Fintype.sum_congr _ _ fun b => ?_
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.prod_univ_add, Fin.append_left, Fin.append_right]; ring

theorem prod_single {A : Type} [CommRing A] (s : A) (K : Fin r → Fin n) : (∏ q, if K q = l then s else 0) = if K = fun _ => l then s ^ r else 0 := by
  simp [Fintype.prod_ite_zero, funext_iff]

variable (O) in
def Lat (S : Submodule L (TensorPowerDetModel L n m)) : Submodule O (TensorPowerDetModel L n m) := .span O {x | x ∈ S ∧ x ∈ TensorPowerLattice L n m O}
variable {S : Submodule L (TensorPowerDetModel L n m)} {x : TensorPowerDetModel L n m} {g : GL (Fin n) L}
theorem mem_lat : x ∈ Lat O S ↔ x ∈ S ∧ ∀ d, co d x ∈ O :=
  (SetLike.ext_iff.1 (S.restrictScalars O ⊓ TensorPowerLattice L n m O).span_eq x).trans (and_congr_right' ⟨co_int, int_co⟩)

variable (k l e S) in
structure Ok : Prop where
  stab : ∀ g, ∀ x ∈ S, tensorPowerDetRep L n m k g x ∈ S
  supp : ∀ x ∈ S, ∀ d, co d x ≠ 0 → e ≤ wt k l d

section
variable (h : Ok k l e S)
include h
theorem Ok.act (i : IsIntegralUnitOver O g) (hx : x ∈ Lat O S) : tensorPowerDetRep L n m k g x ∈ Lat O S :=
  Submodule.subset_span ⟨h.stab g x (mem_lat.1 hx).1, ArtinGaloisProofs.LatticeIntegralStability.tensorPowerLattice_act i (int_co (mem_lat.1 hx).2)⟩

theorem Ok.torusContraction_eq {t} (t0 : t ≠ 0) (hg : g.1 = DiagonalWithOneAt l t) (hx : x ∈ S) : (t ^ e)⁻¹ • tensorPowerDetRep L n m k g x = zt k l e t x := co_ext fun d => by
  rw [map_smul, co_diag k l t0 g hg, coord_torusContraction, smul_eq_mul, ← mul_assoc, mul_eq_mul_right_iff, or_iff_not_imp_right]
  intro n
  rw [← zpow_natCast, Int.toNat_sub_of_le (h.supp x hx d n), zpow_sub₀ t0, div_eq_inv_mul]

theorem Ok.torusContraction_mem (t) (hx : x ∈ S) : zt k l e t x ∈ S := by
  have key (t) (t0 : t ≠ 0) : zt k l e t x ∈ S :=
    h.torusContraction_eq (g := .mkOfDetNeZero _ ((det_diagonal_eq_pow_pred l t).trans_ne (pow_ne_zero _ t0))) t0 rfl hx ▸ S.smul_mem _ (h.stab _ x hx)
  obtain rfl | t0 := eq_or_ne t 0
  exacts [closed (fun t d => t ^ (wt k l d - e).toNat * co d x) (by fun_prop) (eventually_nhdsWithin_of_forall key), key t t0]

theorem Ok.zt_mem_lattice (t : O) (hx : x ∈ Lat O S) : zt k l e t.1 x ∈ Lat O S :=
  mem_lat.2 ⟨h.torusContraction_mem _ (mem_lat.1 hx).1, fun d => by rw [coord_torusContraction]; exact mul_mem (pow_mem t.2 _) ((mem_lat.1 hx).2 d)⟩

theorem Ok.torusContraction_sub_mem {t : O} {I : Ideal O} (mI : t ∈ I) (t0 : t.1 ≠ 0) (hg : g.1 = DiagonalWithOneAt l t.1) (hx : x ∈ Lat O S) :
    (t.1 ^ e)⁻¹ • tensorPowerDetRep L n m k g x - zt k l e 0 x ∈ I • Lat O S := by
  rw [mem_lat] at hx
  rw [h.torusContraction_eq t0 hg hx.1, ← smul_inv_smul₀ t0 (_ - zt k l e 0 x)]
  refine Submodule.smul_mem_smul mI (mem_lat.2 ⟨S.smul_mem _ (S.sub_mem (h.torusContraction_mem _ hx.1) (h.torusContraction_mem _ hx.1)), fun d => ?_⟩)
  rw [map_smul, map_sub, coord_torusContraction, coord_torusContraction]
  cases (wt k l d - e).toNat with
  | zero => simp
  | succ j => simpa only [pow_succ', zero_mul, sub_zero, mul_assoc, smul_eq_mul, inv_mul_cancel_left₀ t0] using mul_mem (pow_mem t.2 j) (hx.2 d)
end

structure Pair (O : Subring L) (l : Fin n) (e : ℤ) (r k k₀ : ℕ) (S : Submodule L (TensorPowerDetModel L n m)) (S₀ : Submodule L (TensorPowerDetModel L n m₀))
    (α : TensorPowerDetModel L n m →ₗ[L] TensorPowerDetModel L n m₀) : Prop where
  lat : ∀ x ∈ Lat O S, α x ∈ Lat O S₀
  act : ∀ {g} (i : IsIntegralUnitOver O g) (I : Ideal O) (s : O), (r ≠ 0 → ∀ j, ⟨_, i.1 l j⟩ - (if j = l then s else 0) ∈ I) → ∀ x ∈ Lat O S,
    α (tensorPowerDetRep L n m k g x) - s ^ r • tensorPowerDetRep L n m₀ k₀ g (α x) ∈ I • Lat O S₀
  dm : ∀ {g : GL (Fin n) L} {t}, g.1 = DiagonalWithOneAt l t → ∀ x, α (tensorPowerDetRep L n m k g x) = tensorPowerDetRep L n m₀ k₀ g (α x)
  inv : ∀ {g : GL (Fin n) L} (t : O) (I : Ideal O), t.1 ≠ 0 → g.1 = DiagonalWithOneAt l t.1 → (r ≠ 0 → t ∈ I) → ∃ β : TensorPowerDetModel L n m₀ →ₗ[L] TensorPowerDetModel L n m, (∀ y ∈ Lat O S₀, β y ∈ Lat O S) ∧
    (∀ x ∈ Lat O S, (t.1 ^ e)⁻¹ • tensorPowerDetRep L n m k g x - β (α x) ∈ I • Lat O S) ∧ ∀ y ∈ Lat O S₀, (t.1 ^ e)⁻¹ • tensorPowerDetRep L n m₀ k₀ g y - α (β y) ∈ I • Lat O S₀

theorem Ok.pair_id (h : Ok k l e S) : Pair O l e 0 k k S S .id :=
  ⟨fun _ => id, by simp, fun _ _ => rfl, fun t I t0 hg _ => ⟨_, fun _ => h.zt_mem_lattice t, and_self_iff.2 fun x m => by simp [h.torusContraction_eq t0 hg (mem_lat.1 m).1]⟩⟩

theorem orbit_mem (h : ∀ g : GL (Fin n) L, g.1 l l ≠ 0 → tensorPowerDetRep L n m k g x ∈ S) : tensorPowerDetRep L n m k g x ∈ S := by
  let f (A : Matrix (Fin n) (Fin n) L) (d : Fin m → Fin n) := ∑ d', (∏ q, A (d q) (d' q)) * co d' x
  have e (g) : tensorPowerDetRep L n m k g x ∈ S ↔ mk (f g.1) ∈ S := by
    rw [show tensorPowerDetRep L n m k g x = g.1.det ^ (-k : ℤ) • mk (f g.1) from co_ext fun d => by rw [co_rep, map_smul, co_mk]; rfl]
    exact S.smul_mem_iff (zpow_ne_zero _ g.det_ne_zero)
  have c : Continuous fun t : L => g.1 + t • 1 := by fun_prop
  have := closed (S := S) (fun t => f (g.1 + t • 1)) (continuous_pi fun d => continuous_finset_sum _ fun _ _ =>
      (continuous_finset_prod _ fun _ _ => c.matrix_elem _ _).mul continuous_const) (by
    filter_upwards [nhdsWithin_le_nhds ((c.matrix_det.tendsto 0).eventually_ne (b₂ := 0) (by simpa using g.det_ne_zero)),
      nhdsNE_le_cofinite 0 (eventually_cofinite_ne (-g.1 l l))] with t d ne
    exact (e (.mkOfDetNeZero _ d)).1 (h _ fun z => ne (eq_neg_of_add_eq_zero_right (by simpa using z))))
  rwa [zero_smul, add_zero, ← e] at this

theorem Ok.pair (h : Ok k l e S) {T : Submodule L (TensorPowerDetModel L n (m + r))} (hT : Ok k l e T) (r0 : r ≠ 0) (hx : x ∈ S)
    (gen : S ≤ .span L (.range (tensorPowerDetRep L n m k · x))) (eT : T = .span L (.range (tensorPowerDetRep L n _ k · (up r l x)))) : Pair O l e r k k T S (sl fun _ => l) := by
  have into (J) : T ≤ S.comap (sl J) := eT ▸ Submodule.span_le.2 (Set.range_subset_iff.2 fun g => by
    rw [SetLike.mem_coe, Submodule.mem_comap, sl_rep]
    exact S.sum_mem fun K _ => S.smul_mem _ (h.stab _ _ (by rw [sl_up]; split_ifs <;> simp [hx])))
  have onto : S ≤ T.map (sl fun _ => l) := gen.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun _ => orbit_mem (l := l) fun g ne =>
    (Submodule.smul_mem_iff _ (pow_ne_zero r ne)).1 ⟨_, eT.ge (Submodule.subset_span ⟨g, rfl⟩), by simp [sl_rep, sl_up, apply_ite]⟩))
  have lat (J y) (m : y ∈ Lat O T) : sl J y ∈ Lat O S := mem_lat.2 ⟨into J (mem_lat.1 m).1, fun d => co_sl d J y ▸ (mem_lat.1 m).2 _⟩
  have key {y} (m : y ∈ T) : up r l (zt k l e 0 (sl (fun _ => l) y)) = zt k l e 0 y := sl_ext fun J => co_ext fun I => by
    have w : wt k l (Fin.append I J) = wt k l I + (Finset.univ.filter (J · ≠ l)).card := by
      simp only [wt, Finset.card_filter, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Nat.cast_add]; ring
    rw [sl_up, co_sl, coord_torusContraction, w, ← co_sl]
    split_ifs with n
    · simp [n, coord_torusContraction]
    rw [map_zero, zero_eq_mul, or_iff_not_imp_right]
    refine fun ne => zero_pow ?_
    have := h.supp _ (into J m) I ne
    have : 0 < (Finset.univ.filter (J · ≠ l)).card := Finset.card_pos.2 ((Function.ne_iff.1 n).imp (by simp))
    omega
  refine ⟨lat _, fun {g} i I s c y m => ?_, fun {g t} hg y => ?_, fun {g} t I t0 hg mI => ⟨up r l ∘ₗ zt k l e 0, fun y m => mem_lat.2 ⟨?_, fun d => ?_⟩, fun y m => ?_, fun y m => ?_⟩⟩
  · have := Submodule.sum_mem (I • Lat O S) (t := .univ) fun (K : Fin r → Fin n) _ => Submodule.smul_mem_smul (r := ∏ q, ⟨_, i.1 l (K q)⟩ - ∏ q : Fin r, if K q = l then s else 0)
      (Ideal.Quotient.eq.1 (by rw [map_prod, map_prod]; exact Fintype.prod_congr _ _ fun q => Ideal.Quotient.eq.2 (c r0 _))) (h.act i (lat K y m))
    simp only [sub_smul, Finset.sum_sub_distrib, prod_single, ite_smul, zero_smul, Fintype.sum_ite_eq'] at this
    convert this using 2
    exact (sl_rep ..).trans (Fintype.sum_congr _ _ fun K => congrArg (· • tensorPowerDetRep L n _ k g (sl K y)) (map_prod O.subtype (fun q => ⟨_, i.1 l (K q)⟩) _).symm)
  · have e (j) : g.1 l j = if j = l then 1 else 0 := by simp [hg, DiagonalWithOneAt, Matrix.diagonal_apply, eq_comm]
    simp only [sl_rep, e, prod_single, ite_smul, zero_smul, Fintype.sum_ite_eq', one_pow, one_smul]
  · obtain ⟨z, mz, rfl⟩ := onto (mem_lat.1 m).1
    rw [LinearMap.comp_apply, key mz]; exact hT.torusContraction_mem _ mz
  · simp only [up, LinearMap.comp_apply, co_mk, LinearMap.pi_apply]
    split_ifs
    exacts [(mem_lat.1 (h.zt_mem_lattice 0 m)).2 _, O.zero_mem]
  · rw [LinearMap.comp_apply, key (mem_lat.1 m).1]; exact hT.torusContraction_sub_mem (mI r0) t0 hg m
  · rw [LinearMap.comp_apply, sl_up, if_pos rfl]; exact h.torusContraction_sub_mem (mI r0) t0 hg m
end ArtinSoluble.X.ChangeOfWeight₂
