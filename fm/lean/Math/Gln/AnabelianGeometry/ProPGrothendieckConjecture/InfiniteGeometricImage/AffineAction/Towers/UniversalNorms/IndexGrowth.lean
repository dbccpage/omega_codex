import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.WreathProduct
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Part02

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Filter Topology ProPGrothendieck.IR ProPGrothendieck.SO.C
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F]
def divisibilityLevel (p : ℕ) [Fact p.Prime] (U : Subgroup F) (n : ℕ) : Subgroup F where
  carrier := {y | y ∈ U ∧ ∀ l : F → ℤ_[p], IsZeroExtendedHom U l → (p : ℤ_[p]) ^ n ∣ l y}
  mul_mem' := fun {a b} ha hb => ⟨U.mul_mem ha.1 hb.1, fun l o => o.2.2 a ha.1 b hb.1 ▸ (ha.2 l o).add (hb.2 l o)⟩
  one_mem' := ⟨U.one_mem, fun l o => by rw [show l 1 = 0 by simpa using o.2.2 1 U.one_mem 1 U.one_mem]; exact dvd_zero _⟩
  inv_mem' := fun {a} ha => ⟨U.inv_mem ha.1, fun l o => by
    have z : l 1 = 0 := by simpa using o.2.2 1 U.one_mem 1 U.one_mem
    rw [eq_neg_of_add_eq_zero_left ((o.2.2 _ (U.inv_mem ha.1) _ ha.1).symm.trans ((congrArg l (inv_mul_cancel a)).trans z))]; exact (ha.2 l o).neg_right⟩
theorem toZModPow_eq_zero_iff_pow_dvd₂ (n : ℕ) (a : ℤ_[p]) : PadicInt.toZModPow n a = 0 ↔ (p : ℤ_[p]) ^ n ∣ a := by rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
variable [IsTopologicalGroup F] [CompactSpace F] [TotallyDisconnectedSpace F]
theorem divisibilityLevel_characteristic_open [Finite {f : F → ZMod p // IsZeroExtendedHom ⊤ f}] (pr : AbsoluteGrothendieck.SecondMomentDistributions.ProP p F) {U : Subgroup F} (cr : IsOpenCharacteristicSubgroup U) (n : ℕ) : IsOpenCharacteristicSubgroup (divisibilityLevel p U n) := by
  obtain ⟨z, hz⟩ := dp_gen pr
  obtain ⟨G, g1, g2, g3⟩ := VirtuallySolubleAction.exists_finite_topological_generators hz cr.1
  have := g1.to_subtype
  let M := Submodule.span ℤ_[p] {l : F → ℤ_[p] | IsZeroExtendedHom U l}
  have : Module.Finite ℤ_[p] M := .of_injective ((LinearMap.funLeft ℤ_[p] ℤ_[p] ((↑) : G → F)).domRestrict M) ((injective_iff_map_eq_zero _).2 fun l o => Subtype.ext (funext fun y => by
    have h := Ho_of_mem_span l.2
    have h1 : l.1 1 = 0 := by simpa using h.2.2 1 U.one_mem 1 U.one_mem
    exact (em (y ∈ U)).elim (fun m => (g3 ⟨⟨⟨{y | y ∈ U ∧ l.1 y = 0}, fun {a b} s t => ⟨mul_mem s.1 t.1, by rw [h.2.2 a s.1 b t.1, s.2, t.2, add_zero]⟩⟩, U.one_mem, h1⟩,
      fun {a} s => ⟨inv_mem s.1, by simpa [s.2, h1] using (h.2.2 a s.1 _ (inv_mem s.1)).symm⟩⟩ ((U.isClosed_of_isOpen cr.1).inter (isClosed_eq h.1 continuous_const))
      (fun g m => ⟨g2 m, congrFun o ⟨g, m⟩⟩) m).2) (h.2.1 y)))
  obtain ⟨d, s, hs⟩ := Module.Finite.exists_fin (R := ℤ_[p]) (M := M)
  refine ⟨?_, fun k ck y m => ⟨cr.2 k ck y m.1, fun l o => m.2 _ (isForm_comp_of_isOpenInvariant o ck (Ke_of_Cr cr ck))⟩⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let φ : F → Fin d → ZMod (p ^ n) := fun y i => PadicInt.toZModPow n ((s i).1 y)
  rw [show ((divisibilityLevel p U n : Subgroup F) : Set F) = (U : Set F) ∩ φ ⁻¹' {0} from Set.ext fun y => and_congr_right fun _ => ⟨fun h => funext fun i => (toZModPow_eq_zero_iff_pow_dvd₂ _ _).2 (h _ (Ho_of_mem_span (s i).2)), fun h l o => by
    obtain ⟨a, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hs.ge (Submodule.mem_top (x := ⟨l, Submodule.subset_span o⟩)))
    rw [show l y = ∑ i, a i * (s i).1 y by simpa using (congrFun (congrArg Subtype.val e) y).symm]
    exact Finset.dvd_sum fun i _ => ((toZModPow_eq_zero_iff_pow_dvd₂ _ _).1 (congrFun h i)).mul_left _⟩]
  exact cr.1.inter ((isOpen_discrete _).preimage (continuous_pi fun i => (ProPGrothendieck.SurfaceGroupOuterActions.A.continuous_toZModPow_reduction n).comp (Ho_of_mem_span (s i).2).1))
theorem pow_dvd_index_divisibilityLevel {I : Type} [Fintype I] {x : I → F} (hF : AbsoluteGrothendieck.SecondMomentDistributions.ProP p F) (fr : HyperbolicCurves.njF p x) {i j : I} (ij : i ≠ j) (a n r : ℕ) (hr : r ≤ p ^ a) (cr : IsOpenCharacteristicSubgroup (divisibilityLevel p (⊤ : Subgroup F) a)) :
    p ^ (n * r) ∣ (divisibilityLevel p (divisibilityLevel p (⊤ : Subgroup F) a) n).index := by
  set U := divisibilityLevel p (⊤ : Subgroup F) a with hU
  have := normal_of_Cr cr
  have ad {l : F → ℤ_[p]} (o : IsZeroExtendedHom ⊤ l) y z := o.2.2 y trivial z trivial
  have z1 {l : F → ℤ_[p]} (o : IsZeroExtendedHom ⊤ l) : l 1 = 0 := by simpa using ad o 1 1
  have lp {l : F → ℤ_[p]} (o : IsZeroExtendedHom ⊤ l) (g : F) (k : ℕ) : l (g ^ k) = k * l g := k.rec (by simp [z1 o]) fun k q => by rw [pow_succ, ad o, q]; push_cast; ring
  have li {l : F → ℤ_[p]} (o : IsZeroExtendedHom ⊤ l) (g : F) : l g⁻¹ = -l g := eq_neg_of_add_eq_zero_left ((ad o _ _).symm.trans ((congrArg l (inv_mul_cancel g)).trans (z1 o)))
  choose d d1 d2 d3 using fun i => w1_ex (O := ⊤) hF fr isOpen_univ fun k _ => if i = k then 1 else 0
  have L i : IsZeroExtendedHom ⊤ (d i · 1) := ⟨(continuous_apply _).comp (d1 i), by simp, fun u _ v _ => (d2 ..).trans (congrArg _ (congrArg _ (QuotientGroup.subsingleton_quotient_top.elim _ _)))⟩
  obtain ⟨D, D1, D2, D3⟩ := w1_ex (O := U) hF fr cr.1 fun k γ => if (k, γ) = (j, 1) then 1 else 0
  have D0 γ : D 1 γ = 0 := by simpa using D2 1 1 γ
  have A (k : ℕ) : ∀ γ, D (x i ^ k) γ = 0 := k.rec (by simpa using D0) fun k q γ => by rw [pow_succ, D2, q, D3]; simp [ij]
  have Ai (k : ℕ) γ : D (x i ^ k)⁻¹ γ = 0 := by
    have := D2 (x i ^ k)⁻¹ (x i ^ k) γ
    rw [inv_mul_cancel, D0, A, add_zero] at this
    exact this.symm
  have B (t : ℕ) : ∀ γ, D (x j ^ t) γ = ∑ u ∈ Finset.range t, if γ * ((x j ^ u : F) : F ⧸ U) = 1 then 1 else 0 := t.rec (by simpa using D0) fun t q γ => by
    rw [pow_succ, D2, q, D3, Finset.sum_range_succ]; congr 1
    exact if_congr (by rw [Prod.mk.injEq]; exact and_iff_right rfl) rfl rfl
  have key (k m u : ℕ) (hk : k < p ^ a) (hm : m < p ^ a) (hu : u < p ^ a) : ((x i ^ m : F) : F ⧸ U)⁻¹ * ((x i ^ k : F) : F ⧸ U) * ((x j ^ u : F) : F ⧸ U) = 1 ↔ k = m ∧ u = 0 := by
    rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
    refine ⟨fun h => ?_, fun ⟨h, h'⟩ => by simp [h, h']⟩
    have e (t : I) : d t ((x i ^ m)⁻¹ * x i ^ k * x j ^ u) 1 = ((((k : ℤ) - m) * (if t = i then 1 else 0) + (u - 0 : ℤ) * (if t = j then 1 else 0) : ℤ) : ℤ_[p]) := by
      rw [ad (L t), ad (L t), li (L t), lp (L t), lp (L t), lp (L t), d3, d3]; push_cast; ring
    have c (b b' : ℕ) (hb : b < p ^ a) (hb' : b' < p ^ a) (o : (p : ℤ_[p]) ^ a ∣ (((b : ℤ) - b' : ℤ) : ℤ_[p])) : b = b' :=
      ((Nat.modEq_iff_dvd.2 (by simpa using (PadicInt.pow_p_dvd_int_iff a _).1 o)).eq_of_lt_of_lt hb' hb).symm
    have ei := h.2 _ (L i)
    have ej := h.2 _ (L j)
    rw [e] at ei ej
    exact ⟨c k m hk hm (by simpa [ij] using ei), c u 0 hu (pow_pos hp.out.pos a) (by simpa [ij.symm] using ej)⟩
  have mU {y : F} (m : y ∈ U) : ((y : F) : F ⧸ U) = 1 := (QuotientGroup.eq_one_iff y).2 m
  let γ (m : Fin r) : F ⧸ U := ((x i ^ m.1 : F) : F ⧸ U)⁻¹
  have yU (k : ℕ) : x i ^ k * x j ^ p ^ a * (x i ^ k)⁻¹ ∈ U := Subgroup.Normal.conj_mem ‹_› _ (show x j ^ p ^ a ∈ U from ⟨trivial, fun l o => by rw [lp o]; exact Dvd.intro _ (by push_cast; rfl)⟩) _
  have Dy (k m : Fin r) : D (x i ^ k.1 * x j ^ p ^ a * (x i ^ k.1)⁻¹) (γ m) = if k = m then 1 else 0 := by
    rw [mul_assoc, D2, A, zero_add, D2, Ai, add_zero, B, Finset.sum_congr rfl fun u hu => if_congr (key k.1 m.1 u (k.2.trans_le hr) (m.2.trans_le hr) (Finset.mem_range.1 hu)) rfl rfl]
    by_cases e : k = m
    · simp [e, pow_pos hp.out.pos a]
    · simp [e, Fin.val_inj]
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let Φ : U →* Multiplicative (Fin r → ZMod (p ^ n)) := .mk' (fun y => .ofAdd fun m => PadicInt.toZModPow n (D y.1 (γ m))) fun u v => congrArg Multiplicative.ofAdd (funext fun m => by
    simp [D2, mU u.2])
  have su : Function.Surjective Φ := fun w => by
    have g (m : Fin r) (c : ZMod (p ^ n)) : Multiplicative.ofAdd (Pi.single m c) ∈ Φ.range := by
      have : Multiplicative.ofAdd (Pi.single m (1 : ZMod (p ^ n))) ∈ Φ.range := ⟨⟨_, yU m.1⟩, congrArg Multiplicative.ofAdd (funext fun m' => by
        simp only [Dy, Pi.single_apply, eq_comm (a := m)]; split_ifs <;> simp)⟩
      have := Φ.range.pow_mem this c.val
      rwa [← ofAdd_nsmul, ← Pi.single_smul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val] at this
    have : ∀ T : Finset (Fin r), Multiplicative.ofAdd (∑ m ∈ T, Pi.single m (w.toAdd m)) ∈ Φ.range := fun T => by
      induction T using Finset.induction_on with
      | empty => simp
      | insert m T hm ih => rw [Finset.sum_insert hm, ofAdd_add]; exact Φ.range.mul_mem (g _ _) ih
    have := this Finset.univ
    rwa [Finset.univ_sum_single] at this
  have le : divisibilityLevel p U n ≤ Φ.ker.map U.subtype := fun y hy => ⟨⟨y, hy.1⟩, congrArg Multiplicative.ofAdd (funext fun m => (toZModPow_eq_zero_iff_pow_dvd₂ _ _).2 (by
    have := hy.2 (Set.indicator U (D · (γ m))) ⟨IsClopen.continuous_indicator ⟨U.isClosed_of_isOpen cr.1, cr.1⟩ ((continuous_apply _).comp D1), fun y m => Set.indicator_of_notMem m _, fun u hu v hv => by
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hv, Set.indicator_of_mem (U.mul_mem hu hv), D2, mU hu, mul_one]⟩
    rwa [Set.indicator_of_mem hy.1] at this)), rfl⟩
  refine .trans ?_ (Subgroup.index_dvd_of_le le)
  rw [Subgroup.index_map_subtype, Subgroup.index_ker, MonoidHom.range_eq_top.2 su]
  rw [show Nat.card (⊤ : Subgroup (Multiplicative (Fin r → ZMod (p ^ n)))) = p ^ (n * r) by simp [pow_mul]]
  exact Dvd.intro _ rfl
end ProPGrothendieck.SO.A.B
