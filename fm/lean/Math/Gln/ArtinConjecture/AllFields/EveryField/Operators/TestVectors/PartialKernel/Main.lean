import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.PartialKernel.TensorAction
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.PartialKernel.BoundaryTwistMeasure
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.PartialKernel.BoxDistributions
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.ThetaOperator
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Cocycle
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Eigenvalues.Basic
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
open Matrix Topology Function Filter
namespace ArtinAllFields.EF.Op.TestVectors₂.PartialKernel
open Ch ArtinAllFields.Cx Lc
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad)
open ArtinSoluble.C.Rec (Pole)
open IsLocalRing (maximalIdeal)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} [NeZero N]
  [Fact (7 ≤ p)] {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ] [Algebra (Witt p) Λ]
  {A A' : Type} [CommRing A] [Algebra Λ A] [CommRing A'] [Algebra Λ A']
  {𝔰 : Stage Q K F} {u : P} {S : Set (Pl K)}

theorem part_eq (T : Set (Pl K)) (x : (Af K)ˣ) : part T x = ArtinSoluble.L.Op.part T x := Units.ext <| by
  first
  | change idem T * x.val + idem Tᶜ * 1 = idem T * x.val + (1 - idem T) * 1
  | change idem T * x.val + idem Tᶜ * 1 = 1 + idem T * (x.val - 1)
  | change idem T * x.val + idem Tᶜ * 1 = idem T * (x.val - 1) + 1
  linear_combination idem_add_compl T

variable (𝔰) in
def psi (ψ : (Af K)ˣ →* Aˣ) (v : P) : (𝒦 v)ˣ →* Aˣ := ψ.comp (𝔰.X.inc v).toMonoidHom

variable (τ₀ : Off Λ 𝔰 A u)

def nu (v : P) : Set (GL (Fin N) (𝒦 v)) → Pole p ((F v).Idx N) → A := if h : v = u then 0 else ms (τ₀.bd v h).choose (F v) 𝔰.s (psi 𝔰 τ₀.ψ v)

theorem isSetMeasure_nu (v) : IsSetMeasure Λ (nu (N := N) τ₀ v) := by
  rw [nu]; split_ifs with h
  exacts [⟨fun _ => .zero, fun _ => .zero (by simp)⟩, isSetMeasure_ms _ _ (τ₀.bd v h).choose_spec]

theorem nul_cofinite_nu (b : Box 𝒦 N S) (v) : TendsToZeroInFinite Λ cofinite (nu τ₀ v (b.U v)) := (isSetMeasure_nu τ₀ v).tendsToZeroCofinite (b.hU v)

def val (b : Box 𝒦 N S) : Dual F N →+ bdd Λ A (Pole p ((F u).Idx N)) :=
  .mk' (fun D => ⟨_, bdd_tn_update_del (nul_cofinite_nu τ₀ b) D u⟩) fun _ _ => Subtype.ext (funext fun a => tensorValue_add (nul_cofinite_update_del (nul_cofinite_nu τ₀ b) u a) _ _)

theorem val_apply (b : Box 𝒦 N S) (D a) : (val τ₀ b D).1 a = tn Λ D (update (fun v => nu τ₀ v (b.U v)) u (del a)) := rfl

theorem val_act {b c : Box 𝒦 N S} {γ : GeneralLinearOver K N × GeneralLinearOver K N} (e : ∀ v ≠ u, (ra 𝔰 v γ.2 * · * (ra 𝔰 v γ.1)⁻¹) ⁻¹' c.U v = b.U v) (D) :
    val τ₀ c (𝔰.act γ D) = τ₀.χ (γ.2.det / γ.1.det) • rep N Λ (F u) (psi 𝔰 τ₀.ψ u) (ra 𝔰 u γ.1, ra 𝔰 u γ.2) (val τ₀ b D) := by
  have ch : τ₀.χ (γ.2.det / γ.1.det) = (∏ v, (psi 𝔰 τ₀.ψ v (ra 𝔰 v γ.2 * (ra 𝔰 v γ.1)⁻¹).det)⁻¹ : Aˣ) := by
    simp only [← div_eq_mul_inv, ← map_div, Finset.prod_inv_distrib, psi, MonoidHom.comp_apply, ← map_prod]
    refine congrArg (fun x => (τ₀.ψ x)⁻¹.val) (.trans ?_ (ArtinSoluble.L.Op.ZetaEigenvalues.prod_inc (X := 𝔰.X) (rat (γ.2 / γ.1))).symm)
    rw [show (ArtinSoluble.L.Op.tame p K)ᶜ = wild p K from compl_compl _, show (rat (γ.2 / γ.1)).det = princ (γ.2 / γ.1).det from GeneralLinearGroup.map_det _ _]
    exact part_eq _ _
  rw [rep_apply, smul_smul, ch, ← Units.val_mul, Fintype.prod_eq_mul_prod_compl u, inv_mul_cancel_comm]
  ext a
  have n := (nul_cofinite_mx (F u) (ra 𝔰 u γ.2) (ra 𝔰 u γ.1)⁻¹ a).map (Algebra.linearMap Λ A)
  have k := tn_update_eq_fs_mul_tn_del (nul_cofinite_nu τ₀ b) D n
  simp only [Algebra.linearMap_apply, ← Algebra.smul_def, ← val_apply] at k n
  rw [val_apply, tensorValue_act (nul_cofinite_update_del (nul_cofinite_nu τ₀ c) u a), Submodule.coe_smul, Pi.smul_apply, opr_apply_eq_fs_mx_smul, ← k, smul_eq_mul, tn, tn,
    ← fs_mul ((nul_cofinite_prod_poleAt ((forall_update_iff (fun v => nu τ₀ v (b.U v)) fun _ => TendsToZeroInFinite Λ cofinite).2 ⟨n, fun v _ => nul_cofinite_nu τ₀ b v⟩)).smul _)]
  congr 1; ext α
  rw [mul_smul_comm, prod_update_poleAt, mul_left_comm, Fintype.prod_eq_mul_prod_compl u, Units.coe_prod, ← Finset.prod_mul_distrib]
  refine congrArg _ (congrArg₂ _ ?_ (Finset.prod_congr rfl fun v m => ?_))
  · rw [update_self, fs_single a] <;> simp +contextual [del, Algebra.smul_def, ra]
  · have h : v ≠ u := by simpa using m
    rw [update_of_ne h, nu, dif_neg h, ← e v h]
    exact fs_smul_ms_eq_det_inv_mul_ms_preimage _ _ (χ := psi 𝔰 τ₀.ψ v) (τ₀.bd v h).choose_spec (c.hU v) _ _ _

variable (S) in
def IsPartialKernelDistribution (t : List (MatrixSiteVertex k K N)) (c : Set (Mat K N N) → bdd Λ A (Pole p ((F u).Idx N))) : Prop :=
  Kron.IsDist (invOn N S) c ∧ ∀ b : Box 𝒦 N S, c (𝔰.box b.Y b.U) = (if 1 ∈ b.U u then val τ₀ b else 0) (𝔰.J N t b.Y)

variable (hS : 𝔰.IsModulus S)
include hS

theorem wild_le : wild p K ⊆ S := fun v m => hS.lt.1 (show _ ∈ v.asIdeal by rw [Nat.cast_mul]; exact v.asIdeal.mul_mem_right _ m)
theorem dom_le : invOn N S ⊆ dom p 𝔰.j K N := fun _ h => ⟨fun v m => h v (hS.lt.1 m), (Set.exists_of_ssubset hS.lt).imp fun v k => ⟨k.2, h v k.1⟩⟩

theorem exists_c (t : List (MatrixSiteVertex k K N)) : ∃ c, IsPartialKernelDistribution S τ₀ t c := by
  refine Kron.exists_dist _ _ (fun b => test_box 𝔰 b.hY b.hU) (box_inter 𝔰) (box_cover 𝔰 (wild_le hS)) fun s n rel => ?_
  ext a
  obtain ⟨m, M, e⟩ : ∃ m : ∀ v, Set (GL (Fin N) (𝒦 v)) → Pole p ((F v).Idx N) → A, (∀ v, IsSetMeasure Λ (m v)) ∧
      ∀ (b : Box 𝒦 N S) D, ((if 1 ∈ b.U u then val τ₀ b else 0) D).1 a = tn Λ D fun v => m v (b.U v) := by
    refine ⟨update (nu τ₀) u fun U α => U.indicator (fun _ => del a α) 1, (forall_update_iff (nu τ₀) fun _ => IsSetMeasure Λ).2
      ⟨⟨fun α U V _ _ d => congrFun (Set.indicator_union_of_disjoint d _) 1, fun _ => .zero ((eventually_cofinite_ne a).mono fun α h => by simp [del, h])⟩,
        fun v _ => isSetMeasure_nu τ₀ v⟩, fun b D => ?_⟩
    rw [funext (apply_update (fun v (m : _ → Pole p ((F v).Idx N) → A) => m (b.U v)) (nu τ₀) u _)]
    split_ifs with h <;> simp [val_apply, tn, prod_update_poleAt, h]
  have z (b : Box 𝒦 N S) := (nul_cofinite_prod_poleAt fun v => (M v).tendsToZeroCofinite (b.hU v)).smul fun α => algebraMap _ Λ (𝔰.J N t b.Y α)
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, e]
  simp only [zsmul_eq_mul, tn, ← fs_mul (z _)]
  rw [← fs_sum fun b => (z b).const_mul _]
  refine (congrArg (fs Λ) (funext fun α => ?_)).trans fs_zero
  simp only [Algebra.smul_def]
  exact box_rel 𝔰 (J := fun Y => algebraMap Λ A (algebraMap _ Λ (𝔰.J N t Y α))) (fun Y Z a b d => by simp [((𝔰.isJ N).dist t).mono (dom_le hS) Y Z a b d])
    (fun Y h k => by simp [(𝔰.isJ N).supp t Y (h.mono (dom_le hS)) fun y m => k y m.1]) (fun v => (M v).dist _) rel

variable {τ₀} {L : At N (GL (Fin N) (𝒦 u)) {𝔰.X.pl u}} (hL : L.loc = GeneralLinearGroup.map (𝔰.X.π u)) {c : Ker N N K (bdd Λ A (Pole p ((F u).Idx N)))}
  (hc : ∀ s, IsPartialKernelDistribution S τ₀ (s.map (filteredMapsVertex k)) (c s))
include hL hc

theorem isPart : ∃ ρ, IsPart S L (rep N Λ (F u) (psi 𝔰 τ₀.ψ u)) c τ₀.χ ρ := by
  have ex {M : Type} [AddCommGroup M] [Module A M] (r : Representation A (GeneralLinearOver K N × GeneralLinearOver K N) M) :
      ∃ ρ : Representation ℤ (GeneralLinearOver K N × GeneralLinearOver K N) M, ∀ γ D, ρ γ D = τ₀.χ (γ.2.det / γ.1.det) • r γ D :=
    ⟨⟨⟨fun γ => (τ₀.χ (γ.2.det / γ.1.det) • r γ).restrictScalars ℤ, by ext; simp⟩, fun _ _ => by ext; simp [mul_div_mul_comm, smul_smul]⟩, fun _ _ => rfl⟩
  obtain ⟨ρ, hρ⟩ := ex ((rep N Λ (F u) (psi 𝔰 τ₀.ψ u)).comp ((ra 𝔰 u).prodMap (ra 𝔰 u)))
  have le := wild_le hS
  have dm (b : Box 𝒦 N S) := b.hY.mono (dom_le hS)
  refine ⟨ρ, ⟨⟨fun s => (hc s).1, fun s G Y sh ne t => box_ext 𝔰 le (hc s).1 .zero t fun b => ?_,
    fun γ s Y t => box_ext 𝔰 le ((hc _).1.image (moveHomeo _ γ) fun _ => (move_invOn γ).2) ((hc s).1.map (ρ γ).toAddMonoidHom) t fun b => ?_⟩,
    fun s Y t => box_ext 𝔰 le (Kron.IsDist.cob fun s _ => (hc s).1) .zero t fun b => ?_⟩, fun γ D => ?_⟩
  · rw [(hc s).2, (𝔰.isJ N).supp _ _ (dm b) fun y m => (ne (finrank_of_supp hS (b.hY.3 m.1) m.2 sh)).elim, map_zero]
  · obtain ⟨b', e, eY, eu, ev⟩ := move_box 𝔰 u b γ
    refine (congrArg _ e).trans ?_
    rw [(hc _).2, (hc _).2, eY, eu, map_toMV_movePairVertex, (𝔰.isJ N).sym _ _ _ (dm b)]
    split_ifs; exacts [(val_act τ₀ ev _).trans (hρ _ _).symm, (map_zero _).symm]
  · have (f : Dual F N →+ bdd Λ A (Pole p ((F u).Idx N))) (J : List (MatrixSiteVertex k K N) → Dual F N) :
        ArtinSoluble.Z.K.cob (fun s => f (J (s.map (filteredMapsVertex k)))) s = f (ArtinSoluble.Z.K.cob J (s.map (filteredMapsVertex k))) := by
      induction s generalizing J with
      | nil => simp [ArtinSoluble.Z.K.cob]
      | cons v s ih => simp [ArtinSoluble.Z.K.cob, ← ih]
    simp only [(hc _).2]
    exact (this _ (𝔰.J N · b.Y)).trans ((congrArg _ ((𝔰.isJ N).closed _ _ (dm b))).trans (map_zero _))
  · rw [hρ, smul_smul, ← map_mul, div_mul_div_cancel, div_self', map_one, one_smul, hL]; rfl

theorem isSplit [Algebra A A'] [IsScalarTower Λ A A'] (τ : 𝔰.Twist Λ A') (e : ∀ x, τ.ψ x = algebraMap A A' (τ₀.ψ x)) {c₀} (pre : τ.IsPre c₀) :
    ∃ m, IsSplit S L (rep N Λ (F u) (psi 𝔰 τ₀.ψ u)) c (fun s => c₀ (s.map (filteredMapsVertex k))) m ∧
      ∀ U D, Kron.IsTest .univ U → FSum Λ (fun α => D.1 α • ms (τ.𝔟 u) (F u) 𝔰.s (psi 𝔰 τ.ψ u) U α) (m U D) := by
  have M (v) := isSetMeasure_ms (N := N) (F v) 𝔰.s (χ := psi 𝔰 τ.ψ v) (τ.unit v)
  have bd (D : bdd Λ A (Pole p ((F u).Idx N))) : Bdd Λ fun α => algebraMap A A' (D.1 α) := Bdd.map D.2 (IsScalarTower.toAlgHom Λ A A').toLinearMap
  have (U) (t : Kron.IsTest .univ U) : ∃ m : bdd Λ A (Pole p ((F u).Idx N)) →ₗ[A] A', ∀ D, m D = fs Λ fun α => ms (τ.𝔟 u) (F u) 𝔰.s (psi 𝔰 τ.ψ u) U α * algebraMap A A' (D.1 α) := by
    have n (D) := ((M u).tendsToZeroCofinite t).mul (bd D)
    refine ⟨⟨⟨fun D => fs Λ fun α => ms (τ.𝔟 u) (F u) 𝔰.s (psi 𝔰 τ.ψ u) U α * algebraMap A A' (D.1 α), fun D D' => ?_⟩, fun a D => ?_⟩, fun _ => rfl⟩
    · rw [← fs_add (n _) (n _)]; simp [mul_add]
    · dsimp only; rw [Algebra.smul_def (A := A'), ← fs_mul (n _)]; simp [mul_left_comm]
  choose! m hm using this
  refine ⟨m, ⟨fun U V a b d => LinearMap.ext fun D => ?_, fun g U D t => ?_, fun s Y U hY t => ?_⟩, fun U D t => ?_⟩
  · rw [LinearMap.add_apply, hm _ a, hm _ b, hm _ (a.union b), ← fs_add (((M u).tendsToZeroCofinite a).mul (bd D)) (((M u).tendsToZeroCofinite b).mul (bd D))]
    exact congrArg _ (funext fun α => (congrArg (· * _) ((M u).dist α U V a b d)).trans (add_mul ..))
  · let h := (Homeomorph.mulLeft g.2).trans (.mulRight g.1⁻¹)
    rw [hm _ t, hm ((g.2 * · * g.1⁻¹) ⁻¹' U) ⟨h.isCompact_preimage.2 t.1, t.2.preimage h.continuous, Set.subset_univ _⟩, rep_apply, ← map_smul]
    have this (D : bdd Λ A (Pole p ((F u).Idx N))) (α) : algebraMap A A' ((operatorDatum Λ A (F u) g.2 g.1⁻¹ D).1 α) = fs Λ fun β => mx Λ (F u) g.2 g.1⁻¹ α β • algebraMap A A' (D.1 β) :=
      (fs_map ((nul_cofinite_mx _ _ _ α).smul_bdd D.2) (IsScalarTower.toAlgHom Λ A A').toLinearMap).symm.trans (by simp only [map_smul]; rfl)
    simp only [this]
    rw [fs_assoc ((M u).tendsToZeroCofinite t) (nul_cofinite_mx _ _ _) (bd _)]
    congr 1; ext β
    simp only [mx]
    rw [fs_smul_ms_eq_det_inv_mul_ms_preimage _ _ (χ := psi 𝔰 τ.ψ u) (τ.unit u) t, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul (algebraMap A A'), mul_mul_mul_comm, Units.inv_mul_of_eq, one_mul]
    exact e _
  · have d : Kron.IsDist (invOn N S) (c₀ (s.map (filteredMapsVertex k))) := (isCoc_plain hS pre.1).dist s
    refine box_ext 𝔰 (wild_le hS) (dist_at hL (wild_le hS) d t) ((hc s).1.map (m U).toAddMonoidHom) hY fun b => ?_
    rw [at_box hL, (hc s).2]
    split_ifs; swap; simp [d.empty]
    refine (fs_eq (pre.box _ _ _ (b.hY.mono (dom_le hS)) ((forall_update_iff b.U fun _ => Kron.IsTest .univ).2 ⟨t, fun v _ => b.hU v⟩))).symm.trans (.trans ?_ (hm U t _).symm)
    change tn Λ _ (fun v => ms (τ.𝔟 v) (F v) 𝔰.s (psi 𝔰 τ.ψ v) (update b.U u U v)) = _
    rw [funext (apply_update (fun v => ms (τ.𝔟 v) (F v) 𝔰.s (psi 𝔰 τ.ψ v)) b.U u U), tn_update_eq_fs_mul_tn_del (fun v => (M v).tendsToZeroCofinite (b.hU v)) _ ((M u).tendsToZeroCofinite t)]
    refine congrArg _ (funext fun a => congrArg _ (.symm ((map_tensorValue (nul_cofinite_update_del (nul_cofinite_nu τ₀ b) u a) (IsScalarTower.toAlgHom Λ A A') _).trans (congrArg _ (funext₂ fun v α => ?_)))))
    obtain rfl | h := eq_or_ne v u; simp [del]
    rw [update_of_ne h, update_of_ne h, nu, dif_neg h]
    exact map_setMeasure _ _ (τ₀.bd v h).choose_spec (τ.unit v) _ (fun _ => (e _).symm) (b.hU v) α
  · simp only [hm U t, Algebra.smul_def, Algebra.commutes]; exact (((M u).tendsToZeroCofinite t).mul (bd D)).fsum

end ArtinAllFields.EF.Op.TestVectors₂.PartialKernel
