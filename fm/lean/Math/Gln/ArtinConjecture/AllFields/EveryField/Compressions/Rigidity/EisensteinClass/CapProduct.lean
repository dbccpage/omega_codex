import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.EisensteinClass.DualNumbers
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.PoleLemma.Norm
noncomputable section
open scoped Classical TensorProduct DualNumber Pointwise
namespace ArtinAllFields.EF.Rat.CompressionRigidity.EisensteinClass
open Ch _root_.ArtinAllFields.Cx ArtinAllFields.Zeta Filter Topology
variable {p n N q : ℕ} [Fact p.Prime] {K R W M P : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module R P] (X : Side p K) {S : Set (Pl K)} [Algebra ℤ_[p] R] (c : ZMod q →+* R) (τ : Chr q K)

def chi : (Af K)ˣ →* R[ε]ˣ := MonoidHom.toHomUnits ⟨⟨fun x => 1 + .inr (c (τ x).toAdd), by simp⟩, fun _ _ => by ext <;> simp [add_comm]⟩

variable (S) in
def lg (a : GA K 1) : R := c (τ (part S (X.cls a))).toAdd

theorem logHom_mul (a b) : lg X S c τ (a * b) = lg X S c τ a + lg X S c τ b := by simp [lg]
theorem logHom_inv (a) : lg X S c τ a⁻¹ = -lg X S c τ a := by simp [lg]
theorem chi_inv (x) : ↑(chi c τ x)⁻¹ = (1 + .inr (-c (τ x).toAdd) : R[ε]) := by rw [← map_inv, chi, MonoidHom.coe_toHomUnits]; simp
theorem eps_inl (T) (x : (Af K)ˣ) : (eps p T R[ε] x).1 = .inl (eps p T R x).1 := rfl

theorem dualNumber_smul_iff {W' : Type} [AddCommGroup W'] [Module R[ε] W'] (w : W' ≃ₗ[R[ε]] DualNumberModule W) {ψ} {f : GA K N → W'} {x y} {z : R[ε]} {r} (h : z.fst = r ∧ z.snd = (ψ y - ψ x) * r) :
    f x = z • f y ↔ fa w f x = r • fa w f y ∧ fb w ψ f x = r • fb w ψ f y := by
  simp only [eq_iff w (ψ x), map_smul, DualNumberModule.a_smul, DualNumberModule.b_smul, h, fa, fb]
  exact and_congr .rfl (Eq.congr_right (by module))

variable (R) in
def self : R[ε] ≃ₗ[R[ε]] DualNumberModule R := ⟨⟨⟨fun x => .mk x.fst x.snd, fun _ _ => rfl⟩, fun _ _ => by ext <;> simp⟩, id, fun _ => rfl, fun _ => rfl⟩

variable (sm : IsLocallyConstant (τ ∘ part S))

include sm in
theorem isCoefficientDeformation_one : IsCoefficientDeformation X (self R) (lg X S c τ) (X.one S 1) (X.one S (chi c τ)) := by
  refine isCoefficientDeformation_sys (fun u _ a => by simp [lg, Lc.cls_part, part_part, show ∀ x : (Af K)ˣ, part (∅ : Set (Pl K)) x = 1 from fun _ => Lc.idele_ext (by simp)]) (((sm.comp_continuous (Lc.continuous_cls X (N := 1))).eventually_eq 1).mono fun x e a => ?_) (fun b f => ?_) _
  · simp only [Function.comp, map_one] at e; simp [lg, e]
  rw [End.mem_flagged_rank_one_iff, End.mem_flagged_rank_one_iff, End.mem_flagged_rank_one_iff]
  simp only [← forall_and]
  exact forall₂_congr fun a t => dualNumber_smul_iff _ (by simp [End.chr, chi_inv, lg, Lc.cls_part, part_part])

def dualNumberSubmodule (π : Submodule R (GA K N → W)) : Submodule R[ε] (GA K N → DualNumberModule W) where
  carrier := {f | (fun a => DualNumberModule.a (f a)) ∈ π ∧ (fun a => DualNumberModule.b (f a)) ∈ π}
  zero_mem' := ⟨π.zero_mem, π.zero_mem⟩
  add_mem' a b := ⟨π.add_mem a.1 b.1, π.add_mem a.2 b.2⟩
  smul_mem' r _ a := ⟨π.smul_mem r.fst a.1, π.add_mem (π.smul_mem r.fst a.2) (π.smul_mem r.snd a.1)⟩

theorem mem_dualNumberSubmodule {π : Submodule R (GA K N → W)} {f} (r : R) : f ∈ dualNumberSubmodule π ↔ (fun a => DualNumberModule.a (f a)) ∈ π ∧ (fun a => DualNumberModule.b (f a) + r • DualNumberModule.a (f a)) ∈ π :=
  and_congr_right fun h => (π.add_mem_iff_left (π.smul_mem r h)).symm

theorem ind_iff (π : Submodule R (GA K n → W)) (ψ : GA K (n + 1) → R) (h₁ : ∀ a w, ψ (a * part S (rad true w)) = ψ a) (h₂ : ∀ a h, ψ (a * part S (levi (1, h))) = ψ a + lg X S c τ h)
    (h₃ : ∀ a g, ψ (a * part S (levi (g, 1))) = ψ a) (f) :
    f ∈ X.ind S (dualNumberSubmodule π) (chi c τ) ↔ fa (.refl R[ε] _) f ∈ X.ind S π 1 ∧ fb (.refl R[ε] _) ψ f ∈ X.ind S π 1 := by
  have and {a b c a' b' c' : Prop} (h : a ↔ b ∧ c) (k : a' ↔ b' ∧ c') := (h.and k).trans and_and_and_comm
  refine (forall_congr' fun a => and ?_ (and ?_ ?_)).trans forall_and
  · exact (forall_congr' fun w => by simp only [fb, h₁]; exact eq_iff _ _).trans forall_and
  · refine (forall_congr' fun h => dualNumber_smul_iff _ ?_).trans forall_and
    simp only [MonoidHom.inv_apply, MonoidHom.mul_apply, mul_inv, Units.val_mul, chi_inv, MonoidHom.pow_apply, h₂]
    simp only [← map_pow, ← map_inv, eps_inl]
    simp [lg]
  · rw [mem_dualNumberSubmodule (ψ a)]
    simp only [eps_inl]
    simp [fa, fb, h₃, smul_comm (ψ a)]

variable [NeZero q] (un : ∀ t, ∃ g : GA K 1, IsSUnit ∅ g.det ∧ τ (part S (X.cls g)) = t)
include sm un

theorem exists_dfm_dualNumber_sys (fin : S.Finite) (π : Submodule R (GA K n → W)) (A) :
    ∃ φ, IsCoefficientDeformation X (.refl R[ε] _) φ (X.sys (coef S (cong p K _) (X.ind S π 1)) A) (X.sys (coef S (cong p K _) (X.ind S (dualNumberSubmodule π) (chi c τ))) A) := by
  let s : (Af K)ˣ →* GA K 1 := Units.map (Matrix.scalar (Fin 1) (α := Af K)).toMonoidHom
  have sd (h : GA K 1) : s h.det = h := Units.ext (Matrix.ext fun i j => by simp [s, Subsingleton.elim i 0, Subsingleton.elim j 0])
  have ds x : (s x).det = x := Units.ext (by simp [s])
  have cs : Continuous s := Continuous.units_map _ (continuous_pi fun _ => continuous_id).matrix_diagonal
  clear_value s
  have ps x : s (part S x) = part S (s x) := by rw [← sd (part S (s x)), Lc.det_part, ds]
  obtain ⟨u, near, ud, us⟩ := Pol.IsTheta.exists_triv (p := p) (n := n) (S := S) (θ := τ.comp ((part S).comp (X.cls.comp s)))
    ⟨fin, sm.comp_continuous ((Lc.continuous_cls X).comp cs), by simp [ps, Lc.cls_part, part_part], fun t => (un t).elim fun g h =>
      ⟨g.det, fun v _ => (Valued.toNormedField.norm_le_one_iff.2 (h.1 v id).le).antisymm (Valued.toNormedField.one_le_norm_iff.2 (h.1 v id).ge), by simp [sd, h.2]⟩⟩
  refine ⟨fun a => c (u a).toAdd, isCoefficientDeformation_sys (fun _ m a => by rw [us _ _ (Pol.part_compl_mem_stb m)]) (near.mono fun _ e a => by rw [e]) (fun b f => .trans (forall_congr' fun x => ?_) forall_and) A⟩
  have e (a g : GA K (n + 1)) : b * (x * part S (a * part S g)) = b * (x * part S a) * part S g := by simp [part_part, mul_assoc]
  refine ind_iff X c τ π (fun a => c (u (b * (x * part S a))).toAdd) (fun a w => ?_) (fun a h => ?_) (fun a g => ?_) _
  · rw [e, us _ (part S _) (Pol.part_mem_stb_of_last_row (Fin.lastCases (by simp) (by simp)))]
  · rw [e, ← Pol.dU_det_eq_part_levi, ud]; simp [sd, lg]
  · rw [e, us _ (part S _) (Pol.part_mem_stb_of_last_row (Fin.lastCases (by simp) (by simp)))]

variable {X} (H : Hyp n R X S) (Z : Module.End R H.low.Ch)

def VanishesInOneEnd (i : ℤ) (ω : (X.one S (1 : (Af K)ˣ →* Rˣ)).Ch) : Prop := ∃ e : H.low.Ch →ₗ[R] (H.edge 1 false).Ch, IsHom i e ∧
  (∃ h : _ →ₗ[R] _, ∀ x, inc _ (H.high 1 {false}) (e x) = d (h x) + h (d x)) ∧ ∃ h : _ →ₗ[R] _, ∀ x, H.endMap 1 false (e x) = d (h x) + h (d x) + Z x ⊗ₜ ω

variable {H Z}

set_option maxHeartbeats 1000000 in
theorem exists_cap (ok : H.Ok 1) (all : H.𝓘.all = ∅) (hZ : Deg 0 Z) : ∃ C : Module.End R (X.one S (1 : (Af K)ˣ →* Rˣ)).Ch, (∀ x, d (C x) = -C (d x)) ∧
    (∀ ℓ s, C (RankOneChains.gen X S 1 ℓ s) = (lg X S c τ (X.emb s.headI.g) - lg X S c τ (X.emb s.tail.headI.g)) • RankOneChains.gen X S 1 ℓ s.tail) ∧ ∀ i ω, VanishesInOneEnd H Z (i + 1) ω → VanishesInOneEnd H Z i (C ω) := by
  have ok' : X.IsStep S (dualNumberSubmodule H.π) (chi c τ) H.𝓘 := ⟨⟨ok.lev, ok.nil.map (TrivSqZeroExt.inlHom R R),
    fun _ => .desc _ Units.val (sm.comp fun t => (1 + TrivSqZeroExt.inr (R := R) (c t.toAdd) : R[ε])) Units.val_injective⟩, ok.pos, ok.proper, .inr all⟩
  obtain ⟨φ, hH⟩ := exists_dfm_dualNumber_sys X c τ sm un ok.lev.1 H.π (X.allow S (step n H.𝓘 {false}))
  have hE := hH.rel (X.allow S (step n H.𝓘 ∅))
  have hB := isCoefficientDeformation_one X c τ sm
  have hA : IsCoefficientDeformation X (.refl R[ε] _) 0 H.low (X.low S (dualNumberSubmodule H.π) H.𝓘) :=
    isCoefficientDeformation_sys (fun _ _ _ => rfl) (.of_forall fun _ _ => rfl) (fun _ _ => (forall_congr' fun _ => mem_dualNumberSubmodule 0).trans forall_and) _
  obtain ⟨⟨γ⟩, ⟨σ⟩, ⟨β⟩⟩ := And.intro hH.split (And.intro hE.split hB.split)
  refine ⟨β.C, β.d_C hB, fun ℓ s => ?_, fun i ω ⟨e, he, ⟨a, ha⟩, b, hb⟩ => ?_⟩
  · have m : RankOneChains.delta X S (1 : (Af K)ˣ →* Rˣ) ℓ ∈ (X.one S (1 : (Af K)ˣ →* Rˣ)).sub s := Lat.ind_mem ℓ
    exact (β.C_of s _ m).trans (of_smul (Ψ := X.one S (1 : (Af K)ˣ →* Rˣ)) (s := s.tail) m _ fun x => by simp only [Pi.mul_apply, smul_eq_mul, Pi.sub_apply, hd, logHom_mul, logHom_inv]; ring)
  obtain ⟨k, hk⟩ := exists_natural hE hA hB σ β (H.endMap 1 false) (X.endMap S false (dualNumberSubmodule H.π) (chi c τ) H.𝓘 {false}) (ok'.isEquiv false).1.comm
    (ok'.endMap_change ok (Set.mem_singleton _) (rd (.refl R[ε] _)) (fun _ m => m.1) fun _ => by simp [dualNumberFst₂, chi])
  have M : (H.edge 1 false).IsMap (H.high 1 {false}) id id id :=
    ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ m => m.1, fun _ _ _ _ m => by rwa [List.map_id]⟩
  have cm x : inc _ (H.high 1 {false}) (σ.C x) = γ.C (inc _ (H.high 1 {false}) x) := by
    induction x using Sys.Ch.ind with
    | add _ _ a b => simp only [map_add, a, b]
    | of s f m =>
      rw [σ.C_of s f m, M.map_of m, List.map_id, id, γ.C_of s f m.1]
      by_cases ne : s.tail = []; · simp only [ne, of_nil, map_zero]
      rw [M.map_of (hE.cap_mem m ne), List.map_id, id]
  have dT t : d (TensorProduct.map (sg H.low) β.C t) = -TensorProduct.map (sg H.low) β.C (d t) := by
    induction t with
    | zero => simp only [map_zero, neg_zero]
    | add _ _ a b => simp only [map_add, a, b, neg_add]
    | tmul x y => simp only [TensorProduct.map_tmul, d_tmul_leibniz hA.v hB.v.isDifferentialGraded₂, map_add, d_sign₂ hA.v, β.d_C hB, TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_add]
  have sZ : ∀ x, sg _ (Z (sg _ x)) = Z x := hA.v.isDifferentialGraded₂.induct (fun i x m => by rw [sign_eq_negOnePow_smul m, map_zsmul, map_zsmul, sign_eq_negOnePow_smul (hZ m), add_zero, smul_smul, Int.units_coe_mul_self, one_smul])
    fun _ _ a b => by simp only [map_add, a, b]
  refine ⟨σ.C ∘ₗ e ∘ₗ sg _, ⟨fun j x m => ?_, fun x => ?_⟩, ⟨-γ.C ∘ₗ a ∘ₗ sg _, fun x => ?_⟩, (k ∘ₗ e - TensorProduct.map (sg H.low) β.C ∘ₗ b) ∘ₗ sg _, fun x => ?_⟩
  · rw [show j + i = j + (i + 1) + -1 by ring]; exact hE.deg σ (he.deg (by rw [sign_eq_negOnePow_smul m]; exact zsmul_mem m _))
  · simp only [LinearMap.comp_apply, σ.d_C hE, he.comm, d_sign₂ hA.v, map_neg, neg_neg]
  · simp only [LinearMap.comp_apply, LinearMap.neg_apply, cm, ha, γ.d_C hH, d_sign₂ hA.v, map_neg, neg_neg, map_add]
  · simp only [LinearMap.comp_apply, LinearMap.sub_apply, hk, hb, dT, he.comm, d_sign₂ hA.v, map_neg, map_add, map_sub, TensorProduct.map_tmul, sZ]; abel

end ArtinAllFields.EF.Rat.CompressionRigidity.EisensteinClass
