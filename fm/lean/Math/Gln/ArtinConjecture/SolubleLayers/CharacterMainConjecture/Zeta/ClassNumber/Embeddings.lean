import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ClassNumber.LimitClassFieldTheory
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ClassNumber.Dense
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Presentation
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.HodgeTateWeights
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Weights
noncomputable section
namespace ArtinSoluble.C.Zeta.TateFactorsClassNumber
open Z Filter Topology Function
open PadicHodge (Γ Qp)
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {T : Set (Place p)} {T' : ℕ → Set QPlace}
  {F : ℕ → IntermediateField ℚ Qb} [∀ m, NumberField (F m)] (hF : IsFieldSeq K.toSubgroup fun m => grp (F m))
variable {g σ : ℕ → GQ}

variable (B) in
abbrev wq (g : ℕ → GQ) : ℕ → QPlace := fun m => B.inducedPlace (g m)

variable (B) in
def dA (a : 𝔾 p) : Γ p →ₜ* 𝔾 p :=
  ⟨.mk' (decAt B a) (by simp [decAt, mul_assoc]), (continuous_const.mul (B.dec 1).continuous).mul continuous_const⟩

variable (B K) in
def CompletionGaloisGroup (g : ℕ → GQ) : Subgroup (Γ p) := K.toSubgroup.comap (dA B (ofSeq p g)).toMonoidHom

theorem mem_localSubgroup_iff {s} : s ∈ CompletionGaloisGroup B K g ↔ decAt B (ofSeq p g) s ∈ K.toSubgroup := .rfl
theorem isOpen_localSubgroup : IsOpen (CompletionGaloisGroup B K g : Set (Γ p)) := K.isOpen.preimage (dA B _).continuous

instance : Fintype (Γ p ⧸ CompletionGaloisGroup B K g) := @Fintype.ofFinite _ (Subgroup.quotient_finite_of_isOpen _ isOpen_localSubgroup)

theorem ofSeq_loc {s : ℕ → Γ p} {a} (h : Tendsto s NatHyperfilter (𝓝 a)) : (ofSeq p fun m => B.loc (g m) (s m)) = decAt B (ofSeq p g) a := by
  have := Place.ofAbsGaloisRat_toGQ_of_mem_decomposition (v := B.inducedPlace 1)
    (ofSeq_mem_D (p := p) (.of_forall fun m => (B.mem_D_inducedPlace 1).2 ⟨s m, rfl⟩))
  rw [toAbsGaloisRat_ofSeq, ulim_eq_of_tendsto (x := fun m => B.loc 1 (s m)) (a := B.loc 1 a) (((B.locHom 1).continuous.tendsto a).comp h)] at this
  rw [decAt, B.dec_apply, this, ← map_inv, ← map_mul, ← map_mul]
  exact congrArg _ (funext fun m => by simpa using B.loc_mul_left 1 (g m) (s m))

variable (B g) in
include hF in
theorem locGrp_eq : ∀ᶠ m in NatHyperfilter, locGrp B (F m) (g m) = CompletionGaloisGroup B K g := by
  have key (s : ℕ → Γ p) : (∀ᶠ m in NatHyperfilter, s m ∈ locGrp B (F m) (g m)) ↔ ∀ᶠ m in NatHyperfilter, s m ∈ CompletionGaloisGroup B K g := by
    refine (hF fun m => B.loc (g m) (s m)).symm.trans ?_
    rw [ofSeq_loc (tendsto_ultralimit s), ← mem_localSubgroup_iff]
    exact ⟨fun h => tendsto_ultralimit s (isOpen_localSubgroup.mem_nhds h), (Subgroup.isClosed_of_isOpen _ isOpen_localSubgroup).mem_of_tendsto (tendsto_ultralimit s)⟩
  have a : ∀ᶠ m in NatHyperfilter, ∀ s ∈ locGrp B (F m) (g m), s ∈ CompletionGaloisGroup B K g := los_eventually_forall fun s => (key s).1
  have b : ∀ᶠ m in NatHyperfilter, ∀ s ∈ CompletionGaloisGroup B K g, s ∈ locGrp B (F m) (g m) := los_eventually_forall fun s => (key s).2
  filter_upwards [a, b] with m a b using le_antisymm a b

def TendsToLocalUnit (x : ∀ m, (F m)ˣ) (u : units (CompletionGaloisGroup B K g)) : Prop := Tendsto (fun m => em B (F m) (g m) (x m)) NatHyperfilter (𝓝 u.1.1)

variable {x y : ∀ m, (F m)ˣ} {u v : units (CompletionGaloisGroup B K g)}

theorem TendsToLocalUnit.near (h : TendsToLocalUnit x u) {δ : ℝ} (k : 0 < δ) : ∀ᶠ m in NatHyperfilter, ‖em B (F m) (g m) (x m) - u.1.1‖ < δ := by
  simpa only [dist_eq_norm] using Metric.tendsto_nhds.1 h δ k

theorem TendsToLocalUnit.norm (h : TendsToLocalUnit x u) : ∀ᶠ m in NatHyperfilter, ‖em B (F m) (g m) (x m)‖ = 1 := by
  simpa using Tendsto.eventually h ((IsUltrametricDist.isOpen_sphere (0 : Qp p) one_ne_zero).eventually_mem (by simpa using u.2.1))

theorem TendsToLocalUnit.div (h : TendsToLocalUnit x u) (k : TendsToLocalUnit y v) : TendsToLocalUnit (x / y) (u / v) := by
  simpa [TendsToLocalUnit, Pi.div_def] using Tendsto.div h k v.1.ne_zero

theorem norm_gal (s : Γ p) (y : Qp p) : ‖s y‖ = ‖y‖ := (spectralNorm_eq_of_equiv s y).symm

theorem TendsToLocalUnit.log (h : TendsToLocalUnit x u) (s : Γ p) : Tendsto (fun m => P.padicLogarithm (s (em B (F m) (g m) (x m)))) NatHyperfilter (𝓝 (P.padicLogarithm (s u.1.1))) :=
  (P.continuousAt_padicLogarithm ((norm_gal s _).trans u.2.1)).tendsto.comp
    (((AddMonoidHomClass.isometry_of_norm s (norm_gal s)).continuous.tendsto _).comp h)

variable (B K) in
def cs (g : ℕ → GQ) (s : Γ p) : 𝔾 p ⧸ K.toSubgroup := ↑(ofSeq p g * decAt B (ofSeq p g) s)

theorem cs_eq {s t : Γ p} : cs B K g s = cs B K g t ↔ (s : Γ p ⧸ CompletionGaloisGroup B K g) = t := by
  simp only [cs, QuotientGroup.eq, mem_localSubgroup_iff]; simp [decAt, mul_assoc]

def lf (l : K.toSubgroup →ₜ* Multiplicative ℤ_[p]) (a : 𝔾 p) : Qp p := (l (Lines.inK _ a)).toAdd • 1

theorem toSubgroup_coe_eq (a : K.toSubgroup) : Lines.inK K.toSubgroup a.1 = a := dif_pos a.2

theorem wt_cs (l : K.toSubgroup →ₜ* Multiplicative ℤ_[p]) {a : 𝔾 p} {s} (h : cs B K g s = a) :
    P.wtHom (lf l ∘ decAt B a) 1 = P.wtHom (lf l ∘ decAt B (ofSeq p g)) s := by
  obtain ⟨k, rfl⟩ : ∃ k : K.toSubgroup, ofSeq p g * decAt B (ofSeq p g) s * k = a := ⟨⟨_, QuotientGroup.eq.1 h⟩, mul_inv_cancel_left ..⟩
  have c x : lf l (k.1⁻¹ * x * k) = lf l x := by
    by_cases h : x ∈ K.toSubgroup
    · lift x to K.toSubgroup using h
      change lf l (k⁻¹ * x * k).1 = _
      simp only [lf, toSubgroup_coe_eq, map_mul, map_inv, inv_mul_cancel_comm]
    · rw [lf, lf, Lines.inK, Lines.inK, dif_neg h, dif_neg]
      rwa [Subgroup.mul_mem_cancel_right _ k.2, Subgroup.mul_mem_cancel_left _ (inv_mem k.2)]
  conv_rhs => rw [← one_mul s, ← P.wtHom_conj]
  congr 1; ext t
  exact Eq.trans (congrArg (lf l) (by simp [decAt, mul_assoc])) (c _)

include hF

theorem exists_tendsToLocalUnit (h : ∀ᶠ m in NatHyperfilter, ord (pl (F m) (wq B g m)) (x m) = 0) : ∃ u : units (CompletionGaloisGroup B K g), TendsToLocalUnit x u := by
  obtain ⟨_, ⟨u, rfl⟩, k⟩ := (isCompact_units (H := CompletionGaloisGroup B K g) isOpen_localSubgroup).ultrafilter_le_nhds' (NatHyperfilter.map fun m => em B (F m) (g m) (x m))
    (((locGrp_eq B hF g).and h).mono fun m h => exists_unit h.1 (norm_em_eq.2 h.2))
  exact ⟨u, k⟩

theorem exists_tn' (u : units (CompletionGaloisGroup B K g)) : ∃ x : ∀ m, (F m)ˣ, TendsToLocalUnit x u := by
  have : ∀ᶠ m in NatHyperfilter, ∃ x : (F m)ˣ, dist (em B (F m) (g m) x) u.1.1 ≤ 1 / (m + 1 : ℝ) := by
    filter_upwards [locGrp_eq B hF g] with m e
    obtain ⟨_, ⟨a, b⟩, y, rfl⟩ := mem_closure_iff_nhds.1 (mem_closure B (F m) (g m) fun s hs => u.2.2 s (e ▸ hs)) _
      ((eventually_ne_nhds u.1.ne_zero).and (Metric.closedBall_mem_nhds _ (Nat.one_div_pos_of_nat (n := m))))
    exact ⟨.mk0 y (by simpa using a), b⟩
  exact (skolem.1 this).imp fun x h => tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) h
    (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop))

variable {A : Type} [CommGroup A] [Finite A] [TopologicalSpace A] [DiscreteTopology A]

theorem smooth_seq (b : units (CompletionGaloisGroup B K g) →* A) : ∃ r : ∀ m, (F m)ˣ →* A, (∀ᶠ m in NatHyperfilter, SmoothAt (pl (F m) (wq B g m)) (r m)) ∧
    ∀ x u, TendsToLocalUnit x u → ∀ᶠ m in NatHyperfilter, r m (x m) = b u := by
  obtain ⟨r, hr⟩ := skolem.1 ((locGrp_eq B hF g).mono fun m e => exists_smooth isOpen_localSubgroup e b)
  obtain ⟨δ, δ0, k⟩ := exists_root (H := CompletionGaloisGroup B K g) isOpen_localSubgroup (Nat.card_pos (α := A)).ne'
  refine ⟨r, hr.mono fun _ h => h.1, fun x u h => ?_⟩
  filter_upwards [hr, h.near δ0, h.norm, locGrp_eq B hF g] with m hr near n e
  obtain ⟨v, hv⟩ := exists_unit e n
  obtain ⟨w, hw⟩ := k (v / u) (by simpa [div_sub_one, hv, u.2.1])
  rw [hr.2 _ v hv, ← div_eq_one, ← map_div, ← hw, map_pow, pow_card_eq_one']

theorem exists_unitChar (l : DD K (wq B g) →ₜ* A) : ∃ b : units (CompletionGaloisGroup B K g) →* A, ∀ x u, TendsToLocalUnit x u → l (sy hF _ x) = b u := by
  have key {x y} {u : units (CompletionGaloisGroup B K g)} (h : TendsToLocalUnit x u) (h' : TendsToLocalUnit y u) : sequenceSymbolHom hF l x = sequenceSymbolHom hF l y := by
    obtain ⟨r, hr, e⟩ := loc_seq hF l
    obtain ⟨δ, δ0, k⟩ := exists_root (H := CompletionGaloisGroup B K g) isOpen_localSubgroup (Nat.card_pos (α := A)).ne'
    replace h := h.div h'
    rw [div_self'] at h
    obtain ⟨m, hr, e, near, n, E⟩ := (hr.and ((e (x / y)).and ((h.near δ0).and (h.norm.and (locGrp_eq B hF g))))).exists
    obtain ⟨v, hv⟩ := exists_unit E n
    obtain ⟨w, rfl⟩ := k v (hv ▸ near)
    rw [← div_eq_one, ← map_div]; exact e.symm.trans (smooth_pow E hr hv)
  choose s hs using exists_tn' (B := B) (g := g) hF
  exact ⟨.ofMapDiv (fun u => sequenceSymbolHom hF l (s u)) fun u v => (key (hs _) ((hs u).div (hs v))).trans (map_div ..), fun x u h => key h (hs u)⟩

theorem TendsToLocalUnit.wt (h : TendsToLocalUnit x u) (l : K.toSubgroup →ₜ* Multiplicative ℤ_[p]) : (l (up (sy hF (wq B g) x))).toAdd • (1 : Qp p) =
    ∑ s : Γ p ⧸ CompletionGaloisGroup B K g, P.wtHom (lf l ∘ decAt B (ofSeq p g)) s.out * P.padicLogarithm (s.out u.1.1) := by
  have e s (hs : s ∈ CompletionGaloisGroup B K g) : (lf l ∘ decAt B (ofSeq p g)) s = (l ⟨dA B (ofSeq p g) s, hs⟩).toAdd • 1 := by
    rw [← toSubgroup_coe_eq ⟨dA B (ofSeq p g) s, hs⟩]; rfl
  generalize lf l ∘ decAt B (ofSeq p g) = φ at e
  have hom : P.IsHom (CompletionGaloisGroup B K g) φ := by
    refine ⟨fun a ha b hb => ?_, continuousOn_iff_continuous_restrict.2 (Continuous.congr ?_ fun s => (e s.1 s.2).symm)⟩
    · rw [e a ha, e b hb, e _ (mul_mem ha hb), ← add_smul, ← toAdd_mul, ← map_mul]; congr 4; exact map_mul ..
    · simp only [← Algebra.algebraMap_eq_smul_one]
      exact ((continuous_algebraMap ℚ_[p] (Qp p)).comp continuous_subtype_val).comp
        (l.continuous.comp (((dA B _).continuous.comp continuous_subtype_val).subtype_mk _))
  choose s hs using fun m => (B.mem_D_inducedPlace (g m)).1 ((isArt (F m)).mem _ (x m)).1
  have E : (sy hF (wq B g) x).1 = decAt B (ofSeq p g) (ulim s) := by rw [← ofSeq_loc (tendsto_ultralimit s), funext hs]; rfl
  have mem : ulim s ∈ CompletionGaloisGroup B K g := mem_localSubgroup_iff.2 (E ▸ (sy hF (wq B g) x).2.2)
  rw [show up (sy hF (wq B g) x) = ⟨dA B (ofSeq p g) (ulim s), mem⟩ from Subtype.ext E, ← e _ mem]
  refine tendsto_nhds_unique_of_eventuallyEq ((hom.2 _ mem).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_ultralimit s, ?_⟩))
    (tendsto_finsetSum _ fun s _ => (h.log s.out).const_mul _) ?_ <;> filter_upwards [locGrp_eq B hF g, h.norm] with m k n
  · exact k.le (show B.loc _ _ ∈ grp (F m) from hs m ▸ ((isArt (F m)).mem _ (x m)).2)
  · have := apply_artin_eq_finsum_weight_log (F m) B (g m) (extend (B.loc (g m)) φ 0)
    rw [extend_comp (B.loc_injective _), show (grp (F m)).comap _ = _ from k] at this
    have := this hom (x m) (norm_em_eq.1 n)
    rwa [← hs, (B.loc_injective _).extend_apply, finsum_eq_sum_of_fintype] at this

theorem coset_iff : (ofSeq p g : 𝔾 p ⧸ K.toSubgroup) = ofSeq p σ ↔ ∀ᶠ m in NatHyperfilter, (g m)⁻¹ * σ m ∈ grp (F m) := by
  rw [QuotientGroup.eq, ← map_inv, ← map_mul]; exact hF _

theorem cs_iff {s : ℕ → Γ p} {a} (h : Tendsto s NatHyperfilter (𝓝 a)) :
    cs B K g a = ofSeq p σ ↔ ∀ᶠ m in NatHyperfilter, ∃ k ∈ grp (F m), σ m = g m * B.loc (g m) (s m) * k := by
  rw [cs, ← ofSeq_loc h, ← map_mul, coset_iff hF]
  simp only [← inv_mul_eq_iff_eq_mul, exists_eq_right', Pi.mul_apply]

theorem em_cs {s} (h : cs B K g s = ofSeq p σ) : ∀ᶠ m in NatHyperfilter, ∀ x, em B (F m) (σ m) x = s (em B (F m) (g m) x) := by
  filter_upwards [(cs_iff hF tendsto_const_nhds).1 h] with m ⟨k, hk, e⟩ x
  change B.emb _ x = s (B.emb _ x)
  rw [e, B.emb_mul, B.emb_mul, B.emb_loc, show k x = x from hk x]

theorem exists_cs : (∃ s, cs B K g s = ofSeq p σ) ↔ ∀ᶠ m in NatHyperfilter, pl (F m) (wq B σ m) = pl (F m) (wq B g m) := by
  have e m : pl (F m) (wq B σ m) = pl (F m) (wq B g m) ↔ ∃ s, ∃ k ∈ grp (F m), σ m = g m * B.loc (g m) s * k := by
    have a (k : GQ) : k • B.inducedPlace (σ m) = B.inducedPlace (σ m * k⁻¹) := by rw [B.inducedPlace_mul, inv_inv]
    simp only [place_eq_iff_exists_smul, wq, a, B.inducedPlace_eq_iff, mul_inv_eq_iff_eq_mul]
    exact ⟨fun ⟨k, h, s, e⟩ => ⟨s, k, h, e⟩, fun ⟨s, k, h, e⟩ => ⟨k, h, s, e⟩⟩
  simp only [e]
  rw [skolem]
  exact ⟨fun ⟨s, h⟩ => ⟨_, (cs_iff hF tendsto_const_nhds).1 h⟩, fun ⟨s, h⟩ => ⟨_, (cs_iff hF (tendsto_ultralimit s)).2 h⟩⟩

end ArtinSoluble.C.Zeta.TateFactorsClassNumber
