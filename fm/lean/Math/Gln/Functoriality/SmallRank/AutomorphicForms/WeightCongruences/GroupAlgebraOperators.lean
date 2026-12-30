import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.FixedVectorsLocalComponents
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.HeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.AbstractCongruence
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.ParabolicSubgroups
section
open scoped Matrix Classical
open WeilDeligneTheory (Mat)
noncomputable section
namespace UnitarySimilitudeShimura.Cl
variable {Γ V W : Type} [Group Γ] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ Γ V) (ρ' : Representation ℂ Γ W)
def GroupAlgebraPairImage (H : Subgroup Γ) : Subalgebra ℂ (Module.End ℂ V × Module.End ℂ W) :=
  Algebra.adjoin ℂ ((fun g => (ρ g, ρ' g)) '' H)
variable {ρ ρ'} {H : Subgroup Γ}
theorem GroupAlgebraPairImage.gen {g} (h : g ∈ H) : (ρ g, ρ' g) ∈ GroupAlgebraPairImage ρ ρ' H := Algebra.subset_adjoin ⟨g, h, rfl⟩
theorem GroupAlgebraPairImage.mono {H' : Subgroup Γ} (h : H ≤ H') : GroupAlgebraPairImage ρ ρ' H ≤ GroupAlgebraPairImage ρ ρ' H' := Algebra.adjoin_mono (Set.image_mono h)
theorem GroupAlgebraPairImage.st {e} (he : e ∈ GroupAlgebraPairImage ρ ρ' H) (Q : Submodule ℂ (V × W))
    (hQ : ∀ g ∈ H, ∀ x ∈ Q, (ρ g x.1, ρ' g x.2) ∈ Q) : ∀ x ∈ Q, (e.1 x.1, e.2 x.2) ∈ Q := by
  induction he using Algebra.adjoin_induction with
  | mem e he => obtain ⟨g, hg, rfl⟩ := he; exact hQ g hg
  | algebraMap c => exact fun x hx => Q.smul_mem c hx
  | add e e' _ _ h h' => exact fun x hx => Q.add_mem (h x hx) (h' x hx)
  | mul e e' _ _ h h' => exact fun x hx => h _ (h' x hx)
theorem GroupAlgebraPairImage.st1 {e} (he : e ∈ GroupAlgebraPairImage ρ ρ' H) {π : Submodule ℂ V} (h : ∀ g ∈ H, ∀ x ∈ π, ρ g x ∈ π) {x} (hx : x ∈ π) :
    e.1 x ∈ π := (GroupAlgebraPairImage.st he (π.prod ⊤) (fun g hg x hx => ⟨h g hg _ hx.1, trivial⟩) (x, 0) ⟨hx, trivial⟩).1
theorem GroupAlgebraPairImage.st2 {e} (he : e ∈ GroupAlgebraPairImage ρ ρ' H) {π : Submodule ℂ W} (h : ∀ g ∈ H, ∀ x ∈ π, ρ' g x ∈ π) {x} (hx : x ∈ π) :
    e.2 x ∈ π := (GroupAlgebraPairImage.st he (Submodule.prod ⊤ π) (fun g hg x hx => ⟨trivial, h g hg _ hx.2⟩) (0, x) ⟨trivial, hx⟩).2
theorem GroupAlgebraPairImage.int {e} (he : e ∈ GroupAlgebraPairImage ρ ρ' H) (c : V →ₗ[ℂ] W) (h : ∀ g ∈ H, ∀ x, c (ρ g x) = ρ' g (c x)) (x) :
    c (e.1 x) = e.2 (c x) :=
  ((LinearMap.mem_graph_iff _ _).1 (GroupAlgebraPairImage.st he c.graph (fun g hg x hx => (LinearMap.mem_graph_iff _ _).2 (by
    rw [LinearMap.mem_graph_iff] at hx; simp only [h g hg, hx])) (x, c x) (by simp))).symm

variable {d : ℕ} (K J : Subgroup Γ) [Fintype (K ⧸ J.subgroupOf K)] (r : Γ →* Mat d ℂ)
def jj (ρ' : Representation ℂ Γ W) (u : W) (b : Fin d) : (Fin d → ℂ) →ₗ[ℂ] W where
  toFun y := ∑ q : K ⧸ J.subgroupOf K, (r (q.out⁻¹ : K) *ᵥ y) b • ρ' (q.out : K) u
  map_add' y y' := by simp [Matrix.mulVec_add, add_smul, Finset.sum_add_distrib]
  map_smul' c y := by simp [Matrix.mulVec_smul, Finset.smul_sum, smul_smul]
theorem jj_equivariant (hr : ∀ g ∈ J, r g = 1) {u : W} (hu : ∀ g ∈ J, ρ' g u = u) (b) {g} (hg : g ∈ K) (y) :
    jj K J r ρ' u b (r g *ᵥ y) = ρ' g (jj K J r ρ' u b y) := by
  have := LocalHeckeLift.fs_left (U := J.subgroupOf K) (⟨g, hg⟩ : K)
    (f := fun x : K => (r (x⁻¹ : K) *ᵥ (r g *ᵥ y)) b • ρ' x u) fun x k hk => by
      have h1 : r (k⁻¹ : K) = 1 := hr _ (inv_mem hk)
      simp only [mul_inv_rev, Subgroup.coe_mul, map_mul, h1, one_mul, Module.End.mul_apply, hu k hk]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at this
  refine this.symm.trans ?_
  simp only [jj, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Subgroup.coe_mul, map_mul ρ', Module.End.mul_apply]; simp [← map_mul]
def MatrixCoeffOperatorPair (ρ : Representation ℂ Γ V) (ρ' : Representation ℂ Γ W) (a b : Fin d) : Module.End ℂ V × Module.End ℂ W :=
  ∑ q : K ⧸ J.subgroupOf K, r (q.out⁻¹ : K) b a • (ρ (q.out : K), ρ' (q.out : K))
theorem EE_mem_Pr (a b) : MatrixCoeffOperatorPair K J r ρ ρ' a b ∈ GroupAlgebraPairImage ρ ρ' K :=
  Subalgebra.sum_mem _ fun q _ => Subalgebra.smul_mem _ (GroupAlgebraPairImage.gen q.out.2) _
theorem matrixCoeffOperatorPair_snd_apply (a b u) : (MatrixCoeffOperatorPair K J r ρ ρ' a b).2 u = jj K J r ρ' u b (Pi.single a 1) := by
  simp [MatrixCoeffOperatorPair, jj, Prod.snd_sum, LinearMap.sum_apply]
theorem matrixCoeffOperatorPair_fst_apply (a b u) : (MatrixCoeffOperatorPair K J r ρ ρ' a b).1 u = jj K J r ρ u b (Pi.single a 1) := by
  simp [MatrixCoeffOperatorPair, jj, Prod.fst_sum, LinearMap.sum_apply]
theorem exists_EE_apply_ne_zero (j : (Fin d → ℂ) →ₗ[ℂ] V) (hj : Function.Injective j)
    (he : ∀ g ∈ K, ∀ y, j (r g *ᵥ y) = ρ g (j y)) (b : Fin d) :
    ∃ a, (MatrixCoeffOperatorPair K J r ρ ρ' a b).1 (j (Pi.single b 1)) ≠ 0 := by
  by_contra! h
  have h1 : ∀ a, ∑ q : K ⧸ J.subgroupOf K, r (q.out⁻¹ : K) b a * r (q.out : K) a b = 0 := fun a => by
    have := h a
    simp only [matrixCoeffOperatorPair_fst_apply, jj, LinearMap.coe_mk, AddHom.coe_mk, ← he _ (Subtype.prop _), ← map_smul, ← map_sum] at this
    have := congrFun ((map_eq_zero_iff j hj).1 this) a
    simpa using this
  have h2 := Finset.sum_eq_zero (s := Finset.univ) fun a _ => h1 a
  rw [Finset.sum_comm] at h2
  simp only [← Matrix.mul_apply, ← map_mul] at h2
  simp at h2

theorem typeOp (hr : ∀ g ∈ J, r g = 1) {π : Submodule ℂ V} (h : DefiniteUnitaryGroup.Irr ρ π) (A A' : Subgroup Γ) (hK : K ≤ A)
    (dec : ∀ g, ∃ a ∈ A, ∃ a' ∈ A', g = a' * a) (cm : ∀ a ∈ A, ∀ a' ∈ A', a * a' = a' * a) (hd : 0 < d)
    (j : (Fin d → ℂ) →ₗ[ℂ] V) (hj : Function.Injective j) (hπ : ∀ y, j y ∈ π)
    (he : ∀ g ∈ K, ∀ y, j (r g *ᵥ y) = ρ g (j y)) {v} (hv : v ∈ π) (v0 : v ≠ 0) :
    ∃ e ∈ GroupAlgebraPairImage ρ ρ' A, e.1 v ≠ 0 ∧ ∀ π' : Submodule ℂ W, (∀ g, ∀ x ∈ π', ρ' g x ∈ π') →
      (∀ x ∈ π', ∀ g ∈ J, ρ' g x = x) → ∀ u ∈ π', e.2 u ≠ 0 → ∃ j' : (Fin d → ℂ) →ₗ[ℂ] W, j' ≠ 0 ∧
        (∀ y, j' y ∈ π') ∧ ∀ g ∈ K, ∀ y, j' (r g *ᵥ y) = ρ' g (j' y) := by
  obtain ⟨a, ha⟩ := exists_EE_apply_ne_zero (ρ' := ρ') K J r j hj he ⟨0, hd⟩
  set E := MatrixCoeffOperatorPair K J r ρ ρ' a ⟨0, hd⟩ with hE
  have c : ∀ a' ∈ A', ∀ z, E.1 (ρ a' z) = ρ a' (E.1 z) := fun a' h' z =>
    (GroupAlgebraPairImage.int (ρ' := ρ) (EE_mem_Pr K J r a ⟨0, hd⟩) (ρ a') (fun g hg x => by
      rw [← Module.End.mul_apply, ← map_mul, ← cm g (hK hg) a' h', map_mul, Module.End.mul_apply]) z).symm.trans
      (by rw [matrixCoeffOperatorPair_fst_apply, matrixCoeffOperatorPair_fst_apply]) |>.symm.trans (by rw [matrixCoeffOperatorPair_snd_apply, matrixCoeffOperatorPair_fst_apply]) |>.symm
  let Z : Submodule ℂ V := π ⊓ ⨅ x ∈ A, LinearMap.ker (E.1 * ρ x)
  have mZ : ∀ z, z ∈ Z ↔ z ∈ π ∧ ∀ x ∈ A, E.1 (ρ x z) = 0 := fun z => by simp [Z]
  rcases h.2.2 Z inf_le_left (fun g z hz => (mZ _).2 ⟨h.2.1 g z hz.1, fun x hx => by
    obtain ⟨b, hb, b', hb', rfl⟩ := dec g
    rw [← Module.End.mul_apply (ρ x), ← map_mul, ← mul_assoc, cm x hx b' hb', mul_assoc, map_mul,
      Module.End.mul_apply, c b' hb', ((mZ z).1 hz).2 _ (mul_mem hx hb), map_zero]⟩) with e | e
  · have : ¬ ∀ x ∈ A, E.1 (ρ x v) = 0 := fun h' => v0 ((Submodule.eq_bot_iff _).1 e v ((mZ v).2 ⟨hv, h'⟩))
    push Not at this
    obtain ⟨x, hx, hx'⟩ := this
    refine ⟨E * (ρ x, ρ' x), mul_mem (GroupAlgebraPairImage.mono hK (EE_mem_Pr K J r _ _)) (GroupAlgebraPairImage.gen hx), hx', fun π' s f u hu u0 =>
      ⟨jj K J r ρ' (ρ' x u) ⟨0, hd⟩, fun e0 => u0 ?_, fun y => ?_, fun g hg y =>
        jj_equivariant K J r hr (f _ (s _ _ hu)) _ hg y⟩⟩
    · change E.2 (ρ' x u) = 0
      rw [matrixCoeffOperatorPair_snd_apply, e0]; rfl
    · exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (s _ _ (s _ _ hu))
  · exact absurd (by simpa using ((mZ _).1 (e ▸ hπ (Pi.single ⟨0, hd⟩ 1))).2 1 (one_mem _)) ha

omit [Fintype (K ⧸ J.subgroupOf K)] in
theorem word {I : Type} (S : Finset I) {π : Submodule ℂ V} (hπ : ∀ g, ∀ x ∈ π, ρ g x ∈ π) (PP : Set (Submodule ℂ W))
    (hP : ∀ π' ∈ PP, ∀ g, ∀ x ∈ π', ρ' g x ∈ π') (P : I → Submodule ℂ W → Prop)
    (h : ∀ s ∈ S, ∀ v ∈ π, v ≠ 0 → ∃ e ∈ GroupAlgebraPairImage ρ ρ' H, e.1 v ≠ 0 ∧ ∀ π' ∈ PP, ∀ u ∈ π', e.2 u ≠ 0 → P s π')
    {v} (hv : v ∈ π) (v0 : v ≠ 0) :
    ∃ e ∈ GroupAlgebraPairImage ρ ρ' H, e.1 v ≠ 0 ∧ ∀ π' ∈ PP, ∀ u ∈ π', e.2 u ≠ 0 → ∀ s ∈ S, P s π' := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, v0, by simp⟩
  | insert s S _ ih =>
    obtain ⟨e, he, e0, h1⟩ := ih fun t ht => h t (Finset.mem_insert_of_mem ht)
    obtain ⟨e', he', e0', h1'⟩ := h s (Finset.mem_insert_self _ _) _ (GroupAlgebraPairImage.st1 he (fun g _ => hπ g) hv) e0
    refine ⟨e' * e, mul_mem he' he, e0', fun π' hp u hu u0 t ht => ?_⟩
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact h1' π' hp _ (GroupAlgebraPairImage.st2 he (fun g _ => hP π' hp g) hu) u0
    · exact h1 π' hp u hu (fun e => u0 (by change e'.2 _ = 0; rw [e, map_zero])) t ht
end UnitarySimilitudeShimura.Cl
end
end
section
open scoped Matrix Classical Topology
open AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace UnitarySimilitudeShimura.Cl
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {Γ κ : Type} [Group Γ] [Fintype κ] [DecidableEq κ]
theorem act_trivial_apply₂ (g : Γ) (f : Γ → κ → ℂ) (x : Γ) : act (1 : Γ →* Matrix κ κ ℂ) g f x = f (x * g) :=
  Matrix.one_mulVec _
theorem hasOperatorNormLe_one_act_trivial (g : Γ) : HasOperatorNormLe₂ ι 1 (act (1 : Γ →* Matrix κ κ ℂ) g) := fun f r hf x y => by
  rw [act_trivial_apply₂, one_mul]; exact hf _ _
theorem GroupAlgebraPairImage.ctr {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ Γ V} {H : Subgroup Γ} {e}
    (he : e ∈ GroupAlgebraPairImage ρ (act (1 : Γ →* Matrix κ κ ℂ)) H) : ∃ c, 0 < c ∧ HasOperatorNormLe₂ ι c e.2 := by
  induction he using Algebra.adjoin_induction with
  | mem e he => obtain ⟨g, hg, rfl⟩ := he; exact ⟨1, one_pos, hasOperatorNormLe_one_act_trivial g⟩
  | algebraMap c => exact ⟨‖ι.symm c‖ + 1, by positivity, (HasOperatorNormLe₂.scal c).mono (by linarith)⟩
  | add e e' _ _ h h' =>
    obtain ⟨c, c0, h⟩ := h
    obtain ⟨c', c0', h'⟩ := h'
    exact ⟨c + c', by positivity, (h.mono (by linarith)).add (h'.mono (by linarith))⟩
  | mul e e' _ _ h h' =>
    obtain ⟨c, c0, h⟩ := h
    obtain ⟨c', c0', h'⟩ := h'
    exact ⟨c * c', by positivity, h.mul h'⟩
def stab {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Γ V) (x : V) : Subgroup Γ where
  carrier := {g | ρ g x = x}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *; rw [map_mul, Module.End.mul_apply, hb, ha]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at *
    conv_lhs => rw [← ha, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
theorem stab_val {τ : Γ →* Matrix κ κ ℂ} {F : Γ → κ → ℂ} {u} (h : u ∈ stab (act τ) F) (x) :
    F (x * u) = τ u⁻¹ *ᵥ F x := by
  have := congrFun (inv_mem h : act τ u⁻¹ F = F) (x * u)
  change τ u⁻¹ *ᵥ F (x * u * u⁻¹) = _ at this
  rw [← this, mul_inv_cancel_right]
variable (ι) in
def CongruenceStabiliser (h : Γ → κ → ℂ) (ε : ℝ) (h0 : 0 ≤ ε) : Subgroup Γ where
  carrier := {u | Bd ι (fun x => h (x * u) - h x) ε}
  one_mem' := fun x y => by simpa using h0
  mul_mem' {a b} ha hb x y := by
    have := Bd.add (f := fun x => h (x * a * b) - h (x * a)) (fun x => hb (x * a)) ha x y
    simpa [mul_assoc] using this
  inv_mem' {a} ha x y := by
    have := ha (x * a⁻¹) y
    simp only [inv_mul_cancel_right, Pi.sub_apply, map_sub] at this ⊢
    rwa [norm_sub_rev]

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ] {Δ K : Subgroup Γ} {τ : Γ →* Matrix κ κ ℂ}
theorem exists_adic_bound_of_mem_forms (Ko : IsOpen (K : Set Γ)) (Kc : IsCompact (K : Set Γ))
    (fc : ∀ J : Subgroup Γ, IsOpen (J : Set Γ) → ∃ X : Finset Γ, ∀ x, ∃ γ ∈ Δ, ∃ a ∈ X, ∃ k ∈ J, x = γ * a * k)
    (hτ : ∀ a b, Continuous fun g => ι.symm (τ g a b)) {F} (hF : F ∈ SmoothAlgebraicForms Δ τ) : ∃ r, 0 < r ∧ Bd ι F r := by
  obtain ⟨X, hX⟩ := fc (stab (act τ) F ⊓ K) ((isOpen_stabilizer_of_mem_SF hF).inter Ko)
  have c : Continuous fun k : Γ => fun p : X × κ => ι.symm ((τ k⁻¹ *ᵥ F p.1) p.2) := continuous_pi fun p => by
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    exact continuous_finsetSum _ fun z _ => ((hτ _ _).comp continuous_inv).mul continuous_const
  obtain ⟨r, r0, hr⟩ := (Kc.image c).isBounded.exists_pos_norm_le
  refine ⟨r, r0, fun x y => ?_⟩
  obtain ⟨γ, h1, a, h2, k, h3, rfl⟩ := hX x
  rw [stab_val h3.1, smoothAlgebraicForms_left_invariant hF γ h1]
  exact (norm_le_pi_norm _ ((⟨a, h2⟩, y) : X × κ)).trans (hr _ ⟨k, h3.2, rfl⟩)
theorem isOpen_Ue (hτ : ∀ a b, Continuous fun g => ι.symm (τ g a b)) {F} (hF : F ∈ SmoothAlgebraicForms Δ τ) {r} (hr : Bd ι F r)
    {ε} (h0 : 0 < ε) : IsOpen (CongruenceStabiliser ι F ε h0.le : Set Γ) := by
  have c : Continuous fun u : Γ => ∑ a, ∑ b, ‖ι.symm (τ u⁻¹ a b) - ι.symm ((1 : Matrix κ κ ℂ) a b)‖ * r :=
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      (((hτ _ _).comp continuous_inv).sub continuous_const).norm.mul continuous_const
  refine Subgroup.isOpen_of_mem_nhds (g := 1) _ (Filter.mem_of_superset (Filter.inter_mem
    ((isOpen_stabilizer_of_mem_SF hF).mem_nhds (by simp)) ((isOpen_lt c continuous_const (g := fun _ => ε)).mem_nhds
      (by simpa using h0))) fun u hu x y => ?_)
  have r0 : 0 ≤ r := (norm_nonneg _).trans (hr x y)
  have e : F (x * u) - F x = (τ u⁻¹ - 1) *ᵥ F x := by
    rw [stab_val hu.1, Matrix.sub_mulVec, Matrix.one_mulVec]
  refine le_trans ?_ (le_trans (Finset.single_le_sum (f := fun a => ∑ b, ‖ι.symm (τ u⁻¹ a b) -
    ι.symm ((1 : Matrix κ κ ℂ) a b)‖ * r) (fun a _ => by positivity) (Finset.mem_univ y)) (le_of_lt hu.2))
  simp only [e, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.sub_apply, map_sub]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hr _ _) (norm_nonneg _)
omit [IsTopologicalGroup Γ] in
theorem approx {h : Γ → κ → ℂ} (hl : ∀ γ ∈ Δ, ∀ x, h (γ * x) = h x) {ε h0} (Ko : IsOpen (K : Set Γ))
    (Kc : IsCompact (K : Set Γ)) (hK : K ≤ CongruenceStabiliser ι h ε h0) :
    ∃ h' ∈ SmoothAlgebraicForms Δ (1 : Γ →* Matrix κ κ ℂ), h' ∈ Iso' (act (1 : Γ →* Matrix κ κ ℂ)) K 1 ∧ Bd ι (h - h') ε := by
  have e : ∀ u ∈ K, act (1 : Γ →* Matrix κ κ ℂ) u (fun x => h (DoubleCoset.mk Δ K x).out) =
      fun x => h (DoubleCoset.mk Δ K x).out := fun u hu => funext fun x => by
    rw [act_trivial_apply₂, (CompatibilityTheory.DoubleCoset.eq Δ K x (x * u)).2 ⟨1, one_mem _, u, hu, by simp⟩]
  refine ⟨fun x => h (DoubleCoset.mk Δ K x).out, Submodule.subset_span ⟨fun γ hγ x => ?_, K, Ko, Kc, e⟩,
    mem_iso1.2 e, fun x y => ?_⟩
  · exact congrArg (fun q => h (Quotient.out q))
      ((CompatibilityTheory.DoubleCoset.eq Δ K x (γ * x)).2 ⟨γ, hγ, 1, one_mem _, by simp⟩).symm
  · obtain ⟨γ, u, hγ, hu, e⟩ := CompatibilityTheory.DoubleCoset.mk_out_eq_mul Δ K x
    have := hK hu x y
    simp only [Pi.sub_apply, map_sub] at this ⊢
    rwa [e, mul_assoc, hl γ hγ, norm_sub_rev]
end UnitarySimilitudeShimura.Cl
end
end
section
open scoped Matrix Classical Topology
open AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace UnitarySimilitudeShimura.Cl
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {Γ κ : Type} [Group Γ] [Fintype κ] [DecidableEq κ]
def co (a : κ) : (Γ → κ → ℂ) →ₗ[ℂ] (Γ → Fin 1 → ℂ) where
  toFun F x _ := F x a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
abbrev o1 (Γ : Type) [Group Γ] : Γ →* Matrix (Fin 1) (Fin 1) ℂ := 1
theorem co_act {τ : Γ →* Matrix κ κ ℂ} {g} (h : τ g = 1) (a : κ) (F) : co a (act τ g F) = act (o1 Γ) g (co a F) := by
  funext x y
  rw [act_trivial_apply₂]
  change (τ g *ᵥ F (x * g)) a = F (x * g) a
  rw [h, Matrix.one_mulVec]

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ] {Δ K : Subgroup Γ} {τ : Γ →* Matrix κ κ ℂ}
theorem core (Ko : IsOpen (K : Set Γ)) (Kc : IsCompact (K : Set Γ))
    (fc : ∀ J : Subgroup Γ, IsOpen (J : Set Γ) → ∃ X : Finset Γ, ∀ x, ∃ γ ∈ Δ, ∃ a ∈ X, ∃ k ∈ J, x = γ * a * k)
    (hτ : ∀ a b, Continuous fun g => ι.symm (τ g a b)) {F} (hF : F ∈ SmoothAlgebraicForms Δ τ) {H : Subgroup Γ}
    (hH : ∀ g ∈ H, τ g = 1) (U₀ : Set Γ) (hU : ∀ g ∈ U₀, g ∈ K ∧ τ g = 1 ∧ act τ g F = F)
    {I : Type} (JJ : I → Finset Γ) (hJ : ∀ i, ∀ g ∈ JJ i, τ g = 1) {e} (he : e ∈ GroupAlgebraPairImage (act τ) (act (o1 Γ)) H)
    (e0 : e.1 F ≠ 0) (t : I → ℂ) (ht : ∀ i, ∑ a ∈ JJ i, act τ a (e.1 F) = t i • e.1 F)
    (cr : SmoothAlgebraicForms Δ (o1 Γ) ≤ sSup {ρ | Const Δ (o1 Γ) ρ}) (P : Submodule ℂ (Γ → Fin 1 → ℂ) → (I → ℂ) → Prop)
    (up : ∀ ρ, Const Δ (o1 Γ) ρ → ∀ u ∈ ρ, (∀ g ∈ U₀, act (o1 Γ) g u = u) → e.2 u ≠ 0 →
      ∃ t : I → ℂ, (∀ i, ∑ a ∈ JJ i, act (o1 Γ) a (e.2 u) = t i • e.2 u) ∧ P ρ t) :
    ∃ α : I → Ol l, (∀ i, ι (α i) = t i) ∧ ∀ m : ℕ, ∃ (n : ℕ) (b : Fin n → I → Ol l)
      (ρ : Fin n → Submodule ℂ (Γ → Fin 1 → ℂ)),
      (∀ Q, (∀ j, MvPolynomial.eval (b j) Q = 0) → (l : Ol l) ^ m ∣ MvPolynomial.eval α Q) ∧
      ∀ j, P (ρ j) fun i => ι (b j i) := by
  obtain ⟨x₀, hx⟩ := Function.ne_iff.1 e0
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hx
  obtain ⟨c, c0, hc⟩ := GroupAlgebraPairImage.ctr (ι := ι) he
  obtain ⟨r, r0, hr⟩ := exists_adic_bound_of_mem_forms Ko Kc fc hτ hF
  have ef : co a (e.1 F) = e.2 (co a F) := GroupAlgebraPairImage.int he _ (fun g hg => co_act (hH g hg) a) F
  let T : I → Module.End ℂ (Γ → Fin 1 → ℂ) := fun i => ∑ g ∈ JJ i, act (o1 Γ) g
  have hT : ∀ i, HasOperatorNormLe₂ ι 1 (T i) := fun i => HasOperatorNormLe₂.sum one_pos.le _ _ fun g _ => hasOperatorNormLe_one_act_trivial g
  have f0 : e.2 (co a F) x₀ 0 ≠ 0 := by rw [← ef]; exact ha
  have Tf : ∀ i, T i (e.2 (co a F)) = t i • e.2 (co a F) := fun i => by
    rw [← ef, ← map_smul, ← ht, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun g hg => (co_act (hJ i g hg) a _).symm
  have bf : Bd ι (e.2 (co a F)) (c * r) := hc _ _ fun x _ => hr x a
  let α : I → Ol l := fun i => ⟨ι.symm (t i), int_eig (hT i) bf (fun h => f0 (by rw [h]; rfl)) (Tf i)⟩
  have hα : ∀ i, ι (α i) = t i := fun i => ι.apply_symm_apply _
  refine ⟨α, hα, fun m => ?_⟩
  set δ := ‖(l : Ql l) ^ m‖ * ‖ι.symm (e.2 (co a F) x₀ 0)‖
  have δ0 : 0 < δ / c := div_pos (mul_pos (norm_pos_iff.2 (pow_ne_zero _ (Nat.cast_ne_zero.2
    (Fact.out : l.Prime).ne_zero))) (norm_pos_iff.2 (by simpa using f0))) c0
  let U := K ⊓ CongruenceStabiliser ι F (δ / c) δ0.le
  have Uo : IsOpen (U : Set Γ) := Ko.inter (isOpen_Ue hτ hF hr δ0)
  have Uc : IsCompact (U : Set Γ) := Kc.of_isClosed_subset (U.isClosed_of_isOpen Uo) Set.inter_subset_left
  obtain ⟨h', h1, h2, h3⟩ := approx (Δ := Δ) (h := co a F) (h0 := δ0.le)
    (fun γ hγ x => funext fun _ => congrFun (smoothAlgebraicForms_left_invariant hF γ hγ x) a) Uo Uc fun u hu x _ => hu.2 x a
  have h4 := split_sup _ (fun π h => h.2.2.1) (fun π h f hf => isOpen_stabilizer_of_mem_SF (h.1 hf)) U Uc 1 isOpen_setOf_one_hom_eq_one (cr h1) h2
  have h5 : e.2 h' ∈ Submodule.span ℂ {y | ∃ (ρ : Submodule ℂ (Γ → Fin 1 → ℂ)) (b : I → Ol l),
      (∀ i, T i y = ι (b i) • y) ∧ P ρ fun i => ι (b i)} := by
    refine Submodule.mem_comap.1 ((Submodule.span_le.2 ?_ : Submodule.span ℂ _ ≤ Submodule.comap e.2 _) h4)
    rintro u ⟨u1, ρ, hρ, u2⟩
    by_cases u0 : e.2 u = 0
    · exact Submodule.mem_comap.2 (by rw [u0]; exact zero_mem _)
    obtain ⟨s, s1, s2⟩ := up ρ hρ u u2 (fun g hg => mem_iso1.1 u1 g ⟨(hU g hg).1, fun x y => by
      have := congrFun (hU g hg).2.2 x
      change τ g *ᵥ F (x * g) = _ at this
      rw [(hU g hg).2.1, Matrix.one_mulVec] at this
      simpa [this] using δ0.le⟩) u0
    obtain ⟨r', -, hr'⟩ := exists_adic_bound_of_mem_forms (ι := ι) Ko Kc fc (fun a b => continuous_const (y := ι.symm ((1 : Matrix (Fin 1) (Fin 1) ℂ) a b)))
      (hρ.1 u2)
    have s3 : ∀ i, T i (e.2 u) = s i • e.2 u := fun i => by rw [← s1, LinearMap.sum_apply]
    exact Submodule.subset_span ⟨ρ, fun i => ⟨ι.symm (s i), int_eig (hT i) (hc _ _ hr') u0 (s3 i)⟩,
      by simpa using s3, by simpa using s2⟩
  obtain ⟨n, cf, y, hy⟩ := Submodule.mem_span_set'.1 h5
  choose ρ b hb hP using fun j => (y j).2
  refine ⟨n, b, ρ, cong (ι := ι) T hT (fun i => by rw [hα, Tf]) m (fun j => cf j • (y j).1) b
    (fun j i => by rw [map_smul, hb, smul_comm]) f0 ?_, hP⟩
  have := hc _ _ h3
  rwa [map_sub, ← hy, mul_div_cancel₀ _ c0.ne'] at this
end UnitarySimilitudeShimura.Cl
end
end
section
open scoped Classical
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace HeckeOperatorPowers
variable {Γ : Type} [Group Γ] {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {ρ : Γ →* Module.End ℂ V} {ρ' : Γ →* Module.End ℂ V'} {K K₁ K₂ : Subgroup Γ}

theorem hecke_map_of_linear_intertwiner (T : V →ₗ[ℂ] V') (hT : ∀ g x, T (ρ g x) = ρ' g (T x)) {φ : Γ → ℤ} (hφ : HFn K φ) (x : V) :
    T (hk K ρ φ x) = hk K ρ' φ (T x) := by
  rw [Hk.hk_eq hφ, Hk.hk_eq hφ, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  simp only [LinearMap.smul_apply, map_zsmul, hT]

theorem map_hk_pow_of_intertwining (T : V →ₗ[ℂ] V') (hT : ∀ g x, T (ρ g x) = ρ' g (T x)) {φ : Γ → ℤ} (hφ : HFn K φ) (k : ℕ) (x : V) :
    T ((hk K ρ φ ^ k) x) = (hk K ρ' φ ^ k) (T x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, hecke_map_of_linear_intertwiner T hT hφ]

theorem hk_pow_mem_fixK {φ : Γ → ℤ} (hφ : HFn K φ) (k : ℕ) {x : V} (hx : x ∈ subgroupFixedVectors K ρ) : (hk K ρ φ ^ k) x ∈ subgroupFixedVectors K ρ := by
  induction k generalizing x with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ, Module.End.mul_apply]; exact ih (Hk.heckeOperator_mem_fixedVectors₃ hφ hx)

structure GroupAlgebraOperatorPair (K₁ K₂ : Subgroup Γ) (B : Γ → ℤ) : Prop where
  l : ∀ a ∈ K₁, ∀ g, B (a * g) = B g
  r : ∀ a ∈ K₂, ∀ g, B (g * a) = B g
  f : {δ : Γ ⧸ K₂ | B δ.out ≠ 0}.Finite

def PowCompKernel (U A : Module.End ℂ V) : Submodule ℂ V where
  carrier := {x | ∃ s : ℕ, (U ^ s) (A x) = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s + t, ?_⟩
    have h1 : (U ^ (s + t)) (A a) = 0 := by rw [add_comm, pow_add, Module.End.mul_apply, hs, map_zero]
    have h2 : (U ^ (s + t)) (A b) = 0 := by rw [pow_add, Module.End.mul_apply, ht, map_zero]
    rw [map_add, map_add, h1, h2, add_zero]
  smul_mem' := by
    rintro c a ⟨s, hs⟩
    exact ⟨s, by rw [map_smul, map_smul, hs, smul_zero]⟩

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ]

theorem gen_avg (h1 : IsCompact (K₁ : Set Γ)) (h2 : IsOpen (K₂ : Set Γ)) (hs : Smooth (ρ : Representation ℂ Γ V))
    {x : V} (hx : x ∈ subgroupFixedVectors K₂ ρ) (g : Γ) : ∃ B, GroupAlgebraOperatorPair K₁ K₂ B ∧ hk K₂ ρ B x ∈ subgroupFixedVectors K₁ ρ ∧
      ∃ c : ℂ, ej (J := K₁) hs h1 (ρ g x) = c • hk K₂ ρ B x := by
  have : DiscreteTopology (Γ ⧸ K₂) := QuotientGroup.discreteTopology h2
  set S : Set (Γ ⧸ K₂) := (fun a => ((a * g : Γ) : Γ ⧸ K₂)) '' K₁ with hSd
  have hS : S.Finite := (h1.image (continuous_quotient_mk'.comp (continuous_mul_right g))).finite_of_discrete
  have st : ∀ a ∈ K₁, ∀ δ ∈ S, a • δ ∈ S := by
    rintro a ha _ ⟨a', ha', rfl⟩
    exact ⟨a * a', mul_mem ha ha', by simp only [mul_assoc]; rfl⟩
  let B : Γ → ℤ := fun y => if (y : Γ ⧸ K₂) ∈ S then 1 else 0
  have Bo : ∀ δ : Γ ⧸ K₂, B δ.out = if δ ∈ S then 1 else 0 := fun δ => by simp only [B, QuotientGroup.out_eq']
  have LB : GroupAlgebraOperatorPair K₁ K₂ B := by
    refine ⟨fun a ha y => ?_, fun a ha y => ?_, hS.subset fun δ h => ?_⟩
    · have e : ((a * y : Γ) : Γ ⧸ K₂) = a • (y : Γ ⧸ K₂) := rfl
      have i1 := st a ha (y : Γ ⧸ K₂)
      have i2 := st a⁻¹ (inv_mem ha) (a • (y : Γ ⧸ K₂))
      rw [inv_smul_smul] at i2
      simp only [B, e]
      exact if_congr ⟨i2, i1⟩ rfl rfl
    · simp only [B, QuotientGroup.mk_mul_of_mem y ha]
    · by_contra e
      exact h (by rw [Bo, if_neg e])
  have hk1 : hk K₂ ρ B x = ∑ δ ∈ hS.toFinset, ρ δ.out x := by
    rw [Hk.hk_apply_eq_sum_of_support_subset B hS.toFinset fun δ h => by rw [Bo, if_neg (by simpa using h)]]
    refine Finset.sum_congr rfl fun δ h => ?_
    rw [Bo, if_pos (by simpa using h), one_smul]
  have hf : hk K₂ ρ B x ∈ subgroupFixedVectors K₁ ρ := by
    refine Hk.mem_subgroupFixedVectors₂.2 fun a ha => ?_
    rw [hk1, map_sum]
    refine Finset.sum_nbij' (a • ·) (a⁻¹ • ·) (fun δ h => ?_) (fun δ h => ?_) (fun δ _ => by simp)
      (fun δ _ => by simp) fun δ _ => ?_
    · simpa using st a ha δ (by simpa using h)
    · simpa using st a⁻¹ (inv_mem ha) δ (by simpa using h)
    · rw [← Module.End.mul_apply, ← map_mul]
      exact HS.rho_eq (by rw [QuotientGroup.out_eq', ← Hk.smul_mk', QuotientGroup.out_eq']) hx
  refine ⟨B, LB, hf, ((hS.toFinset.card : ℂ))⁻¹, ?_⟩
  have hc : (hS.toFinset.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2
    ⟨_, hS.mem_toFinset.2 ⟨1, one_mem _, rfl⟩⟩)
  have e1 := ej_eq_self_of_mem_fx (J := K₁) hs h1 (x := hk K₂ ρ B x) fun a ha => Hk.mem_subgroupFixedVectors₂.1 hf a ha
  rw [← e1, hk1, map_sum, Finset.sum_congr rfl (g := fun _ => ej (J := K₁) hs h1 (ρ g x)) fun δ h => ?_,
    Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul]
  obtain ⟨a, ha, e⟩ := (hS.mem_toFinset.1 h)
  have : ρ δ.out x = ρ (a * g) x := HS.rho_eq (by rw [QuotientGroup.out_eq']; exact e.symm) hx
  rw [this, map_mul, Module.End.mul_apply]
  exact ej_apply_translate hs h1 ha _

theorem gen_all (h1 : IsCompact (K₁ : Set Γ)) (h2 : IsOpen (K₂ : Set Γ)) (hs : Smooth (ρ : Representation ℂ Γ V))
    (hi : Irred (ρ : Representation ℂ Γ V)) {x : V} (hx : x ∈ subgroupFixedVectors K₂ ρ) (x0 : x ≠ 0) (P : Submodule ℂ V)
    (hP : ∀ B, GroupAlgebraOperatorPair K₁ K₂ B → hk K₂ ρ B x ∈ subgroupFixedVectors K₁ ρ → hk K₂ ρ B x ∈ P) {f : V} (hf : f ∈ subgroupFixedVectors K₁ ρ) : f ∈ P := by
  have hg : gen (ρ : Representation ℂ Γ V) {x} ≤ P.comap (ej (J := K₁) hs h1) := gen_le' fun g y hy => by
    obtain rfl : y = x := hy
    obtain ⟨B, LB, hB, c, e⟩ := gen_avg (K₁ := K₁) h1 h2 hs hx g
    rw [Submodule.mem_comap, e]
    exact P.smul_mem _ (hP B LB hB)
  have := hg (by rw [irr_gen hi x0]; trivial : f ∈ gen (ρ : Representation ℂ Γ V) {x})
  rwa [Submodule.mem_comap, ej_eq_self_of_mem_fx (J := K₁) hs h1 (x := f) fun a ha => Hk.mem_subgroupFixedVectors₂.1 hf a ha] at this
end HeckeOperatorPowers
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace HeckeOperatorPowers
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {K₁ K₂ : Subgroup Γ}
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

structure IsAdmissibleRepresentation (ρ : Γ →* Module.End ℂ V) : Prop where
  sm : Smooth (ρ : Representation ℂ Γ V)
  fd : ∀ J : Subgroup Γ, IsOpen (J : Set Γ) → IsCompact (J : Set Γ) → FiniteDimensional ℂ (subgroupFixedVectors J ρ)

theorem IsAdmissibleRepresentation.of_inj {ρ : Γ →* Module.End ℂ V} {ρ' : Γ →* Module.End ℂ V'} (h : IsAdmissibleRepresentation ρ)
    (sm : Smooth (ρ' : Representation ℂ Γ V')) (ι : V' →ₗ[ℂ] V) (hι : Function.Injective ι)
    (hi : ∀ g y, ι (ρ' g y) = ρ g (ι y)) : IsAdmissibleRepresentation ρ' := ⟨sm, fun J o c => by
  have := h.fd J o c
  let f : subgroupFixedVectors J ρ' →ₗ[ℂ] subgroupFixedVectors J ρ := ι.restrict fun x hx => Hk.mem_subgroupFixedVectors₂.2 fun a ha => by
    rw [← hi, Hk.mem_subgroupFixedVectors₂.1 hx a ha]
  exact FiniteDimensional.of_injective f fun a b e => Subtype.ext (hι (congrArg Subtype.val e))⟩

theorem nil_of (h1 : IsCompact (K₁ : Set Γ)) (o1 : IsOpen (K₁ : Set Γ)) (h2 : IsCompact (K₂ : Set Γ)) {φ : Γ → ℤ}
    (hφ : HFn K₁ φ) (core : ∀ σ : Rp Γ, σ.Good → subgroupFixedVectors K₂ σ.π = ⊥ → ∀ x ∈ subgroupFixedVectors K₁ σ.π, ∃ k : ℕ, (hk K₁ σ.π φ ^ k) x = 0) :
    ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Γ →* Module.End ℂ V), IsAdmissibleRepresentation ρ → subgroupFixedVectors K₂ ρ = ⊥ →
      Module.finrank ℂ (subgroupFixedVectors K₁ ρ) ≤ n → ∀ x ∈ subgroupFixedVectors K₁ ρ, ∃ k : ℕ, (hk K₁ ρ φ ^ k) x = 0 := by
  intro n
  induction n with
  | zero =>
    intro V _ _ ρ ha hK hn x hx
    have := ha.fd K₁ o1 h1
    have e : subgroupFixedVectors K₁ ρ = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    rw [e] at hx
    exact ⟨0, by simp [(Submodule.mem_bot ℂ).1 hx]⟩
  | succ n ih =>
    intro V _ _ ρ ha hK hn x hx
    have fdY := ha.fd K₁ o1 h1
    by_cases hY : subgroupFixedVectors K₁ ρ = ⊥
    · rw [hY] at hx
      exact ⟨0, by simp [(Submodule.mem_bot ℂ).1 hx]⟩
    obtain ⟨B, hB⟩ := (Submodule.fg_iff_finiteDimensional (subgroupFixedVectors K₁ ρ)).2 fdY
    let π : Representation ℂ Γ V := ρ
    let V1 := gen π (B : Set V)
    have hV1 : Inv π V1 := gen_inv _
    have hYV : subgroupFixedVectors K₁ ρ ≤ V1 := hB ▸ Submodule.span_le.2 fun b hb => mem_gen' hb
    have hBY : ∀ b ∈ B, b ∈ subgroupFixedVectors K₁ ρ := fun b hb => hB ▸ Submodule.subset_span hb
    let τ := sub π V1 hV1
    have hs : Smooth π := ha.sm
    have hsτ : Smooth τ := smooth_sub hs hV1
    let S' : Finset V1 := B.attach.image fun b => ⟨b.1, mem_gen' b.2⟩
    have e2 : gen τ (S' : Set V1) = ⊤ := Submodule.map_injective_of_injective V1.injective_subtype (by
      rw [(eqOn_val hV1).gen, Submodule.map_top, Submodule.range_subtype]
      congr 1
      ext y
      simp only [S', Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and, Submodule.subtype_apply]
      exact ⟨fun ⟨_, ⟨b, rfl⟩, e⟩ => e ▸ b.2, fun h => ⟨_, ⟨⟨y, h⟩, rfl⟩, rfl⟩⟩)
    have fg : IsFinitelyGeneratedRep τ := ⟨S', e2⟩
    have nt : Nontrivial V1 := by
      obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 hY
      exact ⟨⟨⟨y, hYV hy⟩, 0, fun e => y0 (congrArg Subtype.val e)⟩⟩
    obtain ⟨A, hA, hi⟩ := exists_max fg
    let qτ := quo τ A hA
    have hsq : Smooth qτ := smooth_quo hsτ hA
    let σ : Rp Γ := ⟨V1 ⧸ A, qτ⟩
    have iq : EqOn τ qτ ⊤ A.mkQ := eqOn_mkQ hA
    have hσK : subgroupFixedVectors K₂ σ.π = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun y hy => ?_
      obtain ⟨v1, rfl⟩ := A.mkQ_surjective y
      have e := iq.ej hsτ h2 hsq v1
      rw [ej_eq_self_of_mem_fx hsq h2 (x := A.mkQ v1) fun a ha' => Hk.mem_subgroupFixedVectors₂.1 hy a ha'] at e
      have f1 : ((ej hsτ h2 v1 : V1) : V) ∈ subgroupFixedVectors K₂ ρ := Hk.mem_subgroupFixedVectors₂.2 fun a ha' =>
        congrArg Subtype.val (ej_mem_fx hsτ h2 v1 a ha')
      rw [hK] at f1
      have : ej hsτ h2 v1 = 0 := Subtype.ext ((Submodule.mem_bot ℂ).1 f1)
      rw [← e, this, map_zero]
    let ρA := sub τ A hA
    have hsA : Smooth ρA := smooth_sub hsτ hA
    let ι : A →ₗ[ℂ] V := V1.subtype ∘ₗ A.subtype
    have hι : Function.Injective ι := V1.injective_subtype.comp A.injective_subtype
    have i1 : ∀ g y, ι (ρA g y) = ρ g (ι y) := fun _ _ => rfl
    have admA : IsAdmissibleRepresentation (ρA : Γ →* Module.End ℂ A) := ha.of_inj hsA ι hι i1
    have hKA : subgroupFixedVectors K₂ (ρA : Γ →* Module.End ℂ A) = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun y hy => hι ?_
      have : ι y ∈ subgroupFixedVectors K₂ ρ := Hk.mem_subgroupFixedVectors₂.2 fun a ha' => by rw [← i1, Hk.mem_subgroupFixedVectors₂.1 hy a ha']
      rw [hK] at this
      rw [(Submodule.mem_bot ℂ).1 this, map_zero]
    have lt : Module.finrank ℂ (subgroupFixedVectors K₁ (ρA : Γ →* Module.End ℂ A)) ≤ n := by
      have fA := admA.fd K₁ o1 h1
      set R := (subgroupFixedVectors K₁ (ρA : Γ →* Module.End ℂ A)).map ι with hR
      have e1 : Module.finrank ℂ (subgroupFixedVectors K₁ (ρA : Γ →* Module.End ℂ A)) = Module.finrank ℂ R :=
        (Submodule.equivMapOfInjective ι hι _).finrank_eq
      have le : R ≤ subgroupFixedVectors K₁ ρ := by
        rintro _ ⟨y, hy, rfl⟩
        exact Hk.mem_subgroupFixedVectors₂.2 fun a ha' => by rw [← i1, Hk.mem_subgroupFixedVectors₂.1 hy a ha']
      have ne : R ≠ subgroupFixedVectors K₁ ρ := fun e => by
        have top : A = ⊤ := by
          refine eq_top_iff.2 ?_
          have : gen τ (S' : Set V1) ≤ A := gen_le hA fun s hs' => by
            obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hs'
            have : b.1 ∈ R := e ▸ hBY b.1 b.2
            obtain ⟨y, -, ey⟩ := this
            have : y.1 = ⟨b.1, mem_gen' b.2⟩ := Subtype.ext ey
            rw [← this]; exact y.2
          rwa [e2] at this
        have := hi.1
        exact not_subsingleton (V1 ⧸ A) (Submodule.Quotient.subsingleton_iff.2 top)
      have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le ne)
      omega
    let x1 : V1 := ⟨x, hYV hx⟩
    have xf : x1 ∈ subgroupFixedVectors K₁ (τ : Γ →* Module.End ℂ V1) := Hk.mem_subgroupFixedVectors₂.2 fun a ha' =>
      Subtype.ext (Hk.mem_subgroupFixedVectors₂.1 hx a ha')
    have xq : A.mkQ x1 ∈ subgroupFixedVectors K₁ σ.π := Hk.mem_subgroupFixedVectors₂.2 fun a ha' => by
      show qτ a (A.mkQ x1) = _
      rw [← iq a x1 trivial, Hk.mem_subgroupFixedVectors₂.1 xf a ha']
    obtain ⟨k, hk1⟩ := core σ ⟨hsq, hi⟩ hσK _ xq
    have w0 := map_hk_pow_of_intertwining (ρ := (τ : Γ →* Module.End ℂ V1)) (ρ' := σ.π) A.mkQ (fun g y => iq g y trivial) hφ k x1
    rw [hk1] at w0
    have wA : (hk K₁ (τ : Γ →* Module.End ℂ V1) φ ^ k) x1 ∈ A := by
      rwa [← Submodule.ker_mkQ A, LinearMap.mem_ker]
    let a : A := ⟨_, wA⟩
    have af : a ∈ subgroupFixedVectors K₁ (ρA : Γ →* Module.End ℂ A) := Hk.mem_subgroupFixedVectors₂.2 fun b hb =>
      Subtype.ext (Hk.mem_subgroupFixedVectors₂.1 (hk_pow_mem_fixK hφ k xf) b hb)
    obtain ⟨k', hk2⟩ := ih A ρA admA hKA lt a af
    refine ⟨k' + k, ?_⟩
    have e3 := map_hk_pow_of_intertwining (ρ := (τ : Γ →* Module.End ℂ V1)) (ρ' := ρ) V1.subtype (fun _ _ => rfl) hφ k x1
    have e4 := map_hk_pow_of_intertwining (ρ := (ρA : Γ →* Module.End ℂ A)) (ρ' := ρ) ι i1 hφ k' a
    rw [hk2, map_zero] at e4
    have e5 : ι a = V1.subtype ((hk K₁ (τ : Γ →* Module.End ℂ V1) φ ^ k) x1) := rfl
    rw [pow_add, Module.End.mul_apply]
    have e6 : V1.subtype x1 = x := rfl
    rw [← e6, ← e3, ← e5, ← e4]
end HeckeOperatorPowers
end UnitarySimilitudeShimura
end
end
